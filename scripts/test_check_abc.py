"""Run with python3 -m unittest discover -s scripts."""
from pathlib import Path
from tempfile import TemporaryDirectory
import unittest
from unittest.mock import patch

import check_abc


class WeightedCountTest(unittest.TestCase):
    def setUp(self):
        folder = TemporaryDirectory()
        self.addCleanup(folder.cleanup)
        root = Path(folder.name).resolve()
        self.enterContext(patch.object(check_abc, "ROOT", root))
        self.enterContext(patch.object(check_abc, "WEIGHT_MODULES", ("P.M00001",)))
        (root / "data").mkdir()
        self.table = root / "data/weighted-count.tsv"
        (root / "Draft.lean").write_text(
            "/-!\nnamespace Example\n-/\nnamespace Reading\nsection\nend\n"
            "private noncomputable def Coord.step := 1\nend Reading\n"
        )
        self.source = ("namespace A.B\nnamespace Inner\nsection Aux\nend Aux\n"
                       "private noncomputable def step := 1\nend Inner\nend A.B\n")

    def pairs(self, **changes):
        row = dict(project="project-11", source_module="P.M00001", source_line="5",
                   source_name="A.B.Inner.step", kind="def", reading_name="Reading.Coord.step",
                   reading_file="Draft.lean", reading_line="7")
        row.update(changes)
        self.table.write_text("\t".join(row) + "\n" + "\t".join(row.values()) + "\n")
        return check_abc.declaration_pairs(lambda _: self.source)

    def test_structure_declaration(self):
        source = 'namespace A\nstructure P : Prop where\n  ok : True\nend A\n'
        self.assertEqual(check_abc.declarations('Source.lean', source), {'2': ('structure', 'A.P')})

    def test_namespaces_and_sections(self):
        self.assertEqual(self.pairs(), ["(`A.B.Inner.step, `Reading.Coord.step)"])

    def test_wrong_namespace_with_matching_suffix(self):
        with self.assertRaisesRegex(SystemExit, r"P.M00001:5: .*found def A.B.Inner.step"):
            self.pairs(source_name="A.B.Other.step")
        with self.assertRaisesRegex(SystemExit, r"Draft.lean:7: .*found def Reading.Coord.step"):
            self.pairs(reading_name="Other.Coord.step")

    def test_invalid_lines(self):
        for column in ["source_line", "reading_line"]:
            for line in ["0", "-1", "-2", "", "seven", "2", "999"]:
                with self.subTest(column=column, line=line), self.assertRaisesRegex(
                    SystemExit, "positive declaration line|no declaration"
                ):
                    self.pairs(**{column: line})

    def test_non_project_file(self):
        for file in ("../Other.lean", "data/weighted-count.tsv"):
            with self.subTest(file=file), self.assertRaisesRegex(SystemExit, "project Lean file"):
                self.pairs(reading_file=file)

    def test_mismatched_end(self):
        self.source = self.source.replace("end Aux", "end Inner")
        with self.assertRaisesRegex(SystemExit, "P.M00001:4: unmatched end Inner"):
            self.pairs()

    def test_partial_map_checks_names_and_allows_unmapped_declarations(self):
        self.pairs()
        partial = self.table.with_name("elimination.tsv")
        partial.write_text(self.table.read_text())
        source = self.source + "theorem other : True := trivial\n"
        pairs = check_abc.checked_pairs(lambda _: source, partial.name)
        self.assertEqual(pairs, ["(`A.B.Inner.step, `Reading.Coord.step)"])
        partial.write_text(partial.read_text().replace("A.B.Inner.step", "Other.Inner.step"))
        with self.assertRaisesRegex(SystemExit, "found def A.B.Inner.step"):
            check_abc.checked_pairs(lambda _: source, partial.name)

    def test_partial_map_rejects_repeated_sources(self):
        self.pairs()
        partial = self.table.with_name("elimination.tsv")
        partial.write_text(self.table.read_text() + self.table.read_text().splitlines(True)[1])
        with self.assertRaisesRegex(SystemExit, "Repeated source"):
            check_abc.checked_pairs(lambda _: self.source, partial.name)
