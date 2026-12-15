"""Look up a reading module or recover and hash its original source, offline."""
import argparse
import csv
from dataclasses import dataclass
import gzip
import hashlib
from pathlib import Path
import re
import sys

from inventory import IMPORT

ROOT = Path(__file__).resolve().parents[1]
EDITION = ROOT / "Edition"
CODE = re.compile(rb"[vw][0-9]{6}")
WORD = re.compile(rb"[A-Za-z_][A-Za-z_0-9]*")
# "open private ... from" can span lines and list several modules.
MODULE = re.compile(rb"[PQR]\.[a-zA-Z0-9_.]+")
PRIVATE_FROM = re.compile(
    rb"(\bopen\s+private\s+(?:[\w.']+\s+)+?from\s+)("
    + MODULE.pattern + rb"(?:\s+" + MODULE.pattern + rb")*)"
)
HEADER = b"/- Reading edition\n"
END = b"\n-/\n\n"


def require(condition, reason):
    if not condition:
        raise ValueError(reason)


def tables(folder):
    for path in sorted((EDITION / folder).glob("*.tsv")):
        with path.open(encoding="utf-8") as stream:
            yield from csv.DictReader(stream, delimiter="\t", quoting=csv.QUOTE_NONE)


def dictionary():
    """Read backwards. Two scopes can give one original spelling different names."""
    inverse = {}
    for row in tables("Names"):
        old, name = row["original"].encode(), row["reading"].encode()
        require(CODE.fullmatch(old), f"Invalid original name {old}")
        require(re.fullmatch(rb"[a-zA-Z][a-zA-Z0-9_]*", name) and not CODE.search(name),
                f"Invalid reading {name}")
        require(name not in inverse, f"Repeated reading {name}")
        inverse[name] = old
    return inverse


def restore_names(body, inverse, aliases=None):
    def lookup(name):
        if aliases and name in aliases:
            return aliases[name]
        return inverse.get(name)

    def undo(match):
        name = match[0]
        if original := lookup(name):
            return original
        # A parent structure or a reassociated lemma can have a module-local name.
        if name.startswith(b"to") and (parent := lookup(name[2:])):
            return b"to" + parent
        if name.endswith(b"_assoc") and (lemma := lookup(name[:-6])):
            return lemma + b"_assoc"
        return name
    return WORD.sub(undo, body)


def adjust_indents(body, changes, reverse=False):
    """Preserve column alignment where changing an inline name moves a block."""
    if not changes:
        return body
    rows = body.split(b"\n")
    for n, old, new in changes:
        if reverse:
            old, new = new, old
        require(1 <= n <= len(rows) and 0 <= old <= 10000 and 0 <= new <= 10000,
                f"Invalid layout edit on line {n}")
        text = rows[n - 1].lstrip(b" ")
        require(len(rows[n - 1]) - len(text) == old, f"Unexpected indentation on line {n}")
        rows[n - 1] = b" " * new + text
    return b"\n".join(rows)


def undo_spacing(body, edits):
    """Restore wrapped lines, trailing spaces and final blank lines."""
    if not edits:
        return body
    lines = body.split(b"\n")
    for kind, number, size in edits:
        require(1 <= number <= len(lines) and 0 <= size <= 10000,
                f"Invalid spacing edit on line {number}")
        if kind == "n":
            require(number == len(lines) and not lines[-1], "Expected a final newline")
            lines.extend([b""] * size)
        elif kind == "b":
            require(number < len(lines) and lines[number].startswith(b" " * size),
                    f"Missing continuation after line {number}")
            lines[number - 1] += b" " + lines.pop(number)[size:]
        else:
            require(kind in ("t", "T"), f"Unknown spacing operation {kind}")
            lines[number - 1] += (b" " if kind == "t" else b"\t") * size
    return b"\n".join(lines)


@dataclass(frozen=True)
class Module:
    projects: tuple
    original: str
    reading: str
    changes: tuple
    aliases: tuple = ()
    spacing: tuple = ()

    @property
    def path(self):
        return EDITION / (self.reading.replace(".", "/") + ".lean")


def inventory():
    with gzip.open(ROOT / "data/source-files.tsv.gz", "rt") as stream:
        return {(r["project"], r["module"]): r["sha256"]
                for r in csv.DictReader(stream, delimiter="\t")}


class Library:
    def __init__(self):
        self.hashes = inventory()
        self.inverse = dictionary()
        self.by_source = {}
        self.by_name = {}
        for row in tables("Index"):
            projects = tuple(row["projects"].split())
            old, new = row["original"], row["reading"]
            changes, spacing = [], []
            for edit in row["layout"].split():
                if edit == "-":
                    continue
                first, second, third = edit.split(":")
                if first in ("b", "t", "T", "n"):
                    spacing.append((first, int(second), int(third)))
                else:
                    changes.append((int(first), int(second), int(third)))
            aliases = []
            for pair in row["locals"].split():
                if pair == "-":
                    continue
                code, _, name = pair.encode().partition(b":")
                require(CODE.fullmatch(code) and WORD.fullmatch(name) and not CODE.search(name),
                        f"Invalid local name {pair} in {new}")
                aliases.append((name, code))
            require(len(dict(aliases)) == len({code for _, code in aliases}) == len(aliases),
                    f"Repeated local name in {new}")
            require(projects and re.fullmatch(r"[A-Za-z][\w.]*", new, re.ASCII)
                    and ".." not in new, f"Invalid module {new}")
            module = Module(projects, old, new, tuple(changes), tuple(aliases), tuple(spacing))
            for project in projects:
                key = project, old
                require(key in self.hashes and key not in self.by_source, f"Unexpected source {key}")
                require(self.hashes[key] == self.hashes[projects[0], old], f"Mixed sources in {new}")
                self.by_source[key] = module
            require(new not in self.by_name, f"Duplicate reading module {new}")
            self.by_name[new] = module

    def lookup(self, project, original):
        key = project, original
        require(key in self.hashes, f"Unknown source {project} {original}")
        require(key in self.by_source, f"No reading draft yet for {project} {original}")
        return self.by_source[key]

    def recover(self, module, graph=None):
        body = module.path.read_bytes()
        if body.startswith(HEADER):
            text, sep, body = body[len(HEADER):].partition(END)
            require(sep and b"-/" not in text and b"/-" not in text, f"Bad header {module.reading}")
        require(not CODE.search(body), f"Coded name remains in {module.reading}")

        imports = []

        def original_name(raw):
            name = raw.decode()
            require(name in self.by_name, f"{module.reading} imports missing module {name}")
            ref = self.by_name[name]
            for project in module.projects:
                require(self.by_source.get((project, ref.original)) is ref,
                        f"{module.reading} uses the wrong version of {name} in {project}")
            return ref.original.encode()

        def undo_import(match):
            if match[2] == b"Mathlib" or match[2].startswith(b"Mathlib."):
                return match[0]
            name = original_name(match[2])
            imports.append(name.decode())
            return match[1] + name

        body = IMPORT.sub(undo_import, body)
        if b"private" in body:
            body = PRIVATE_FROM.sub(
                lambda m: m[1] + MODULE.sub(lambda ref: original_name(ref[0]), m[2]), body
            )
        if graph is not None:
            for project in module.projects:
                key = project, module.original
                require(tuple((project, m) for m in imports) == graph[key],
                        f"Import inventory mismatch for {key}")
        body = undo_spacing(body, module.spacing)
        body = adjust_indents(body, module.changes, reverse=True)
        body = restore_names(body, self.inverse, dict(module.aliases))
        expected = self.hashes[module.projects[0], module.original]
        require(hashlib.sha256(body).hexdigest() == expected, f"Original hash mismatch in {module.reading}")
        return body

    def reading_lines(self, module, number):
        """Locate a one-based archive line after the summary and any line wraps."""
        original = self.recover(module)
        count = original.count(b"\n") + int(bool(original) and not original.endswith(b"\n"))
        require(1 <= number <= count, f"Source line must be between 1 and {count}")
        draft = module.path.read_bytes()
        start = number
        if draft.startswith(HEADER):
            header, end, _ = draft.partition(END)
            start += (header + end).count(b"\n")
        length = 1
        for kind, line, _ in module.spacing:
            if kind == "b":
                if line < number:
                    start += 1
                elif line == number:
                    length += 1
        rows = draft.removesuffix(b"\n").split(b"\n")
        require(start <= len(rows), "The original trailing blank line was omitted in the draft")
        return start, rows[start - 1:start - 1 + length]

    def wrap_counts(self):
        """Count actual continuation edits once per reading module and original line."""
        modules = lines = breaks = 0
        for module in self.by_name.values():
            wrapped = [n for kind, n, _ in module.spacing if kind == "b"]
            if wrapped:
                modules += 1
                lines += len(set(wrapped))
                breaks += len(wrapped)
        return modules, lines, breaks

    def verify(self, graph=None):
        expected = {m.path for m in self.by_name.values()}
        require(len(expected) == len(self.by_name), "Overlapping reading paths")
        require(expected == set(EDITION.rglob("*.lean")), "Lean files differ from the index")
        for module in self.by_name.values():
            self.recover(module, graph)
        print(f"Recovered {len(self.by_source):,}/{len(self.hashes):,} original files "
              f"from {len(self.by_name):,} reading modules")
        print(f"{len(set(self.inverse.values())):,} original spellings, {len(self.inverse):,} readings")
        modules, lines, breaks = self.wrap_counts()
        print(f"Wrapped {lines:,} source lines in {modules:,} reading modules "
              f"with {breaks:,} continuation lines")


def main():
    parser = argparse.ArgumentParser(description=__doc__)
    options = parser.add_mutually_exclusive_group(required=True)
    options.add_argument("--verify", action="store_true", help="verify every indexed source digest")
    options.add_argument("--find", nargs=2, metavar=("PROJECT", "MODULE"), help="locate a reading")
    options.add_argument("--restore", nargs=2, metavar=("PROJECT", "MODULE"), help="print the original Lean")
    options.add_argument("--line", nargs=3, metavar=("PROJECT", "MODULE", "LINE"),
                         help="show the reading corresponding to a line in the original source")
    args = parser.parse_args()
    try:
        library = Library()
        if args.verify:
            library.verify()
        elif args.find:
            print(library.lookup(*args.find).path)
        elif args.line:
            project, name, number = args.line
            module = library.lookup(project, name)
            start, rows = library.reading_lines(module, int(number))
            print(f"{module.path}:{start}")
            for row in rows:
                print(row.decode("utf-8"))
        else:
            sys.stdout.buffer.write(library.recover(library.lookup(*args.restore)))
    except (ValueError, OSError) as exc:
        parser.error(str(exc))


if __name__ == "__main__":
    main()
