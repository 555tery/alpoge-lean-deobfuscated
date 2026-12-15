"""Run with python3 -m unittest discover -s scripts."""
from hashlib import sha256
from pathlib import Path
from tempfile import TemporaryDirectory
import unittest
from unittest.mock import patch

import edition
import routes


class RecoveryTest(unittest.TestCase):
    def setUp(self):
        folder = TemporaryDirectory()
        self.addCleanup(folder.cleanup)
        self.enterContext(patch.object(edition, "EDITION", Path(folder.name)))
        self.source = b"public import P.M00011\nexample := by\n  exact w000123\n"
        self.module = edition.Module(("a", "b"), "P.M00012", "P.Step", ((3, 2, 4),),
                                     ((b"hLocal", b"w000123"),))
        self.module.path.parent.mkdir()
        self.draft = (b"/- Reading edition\nA local step.\n-/\n\n"
                      b"public import P.Base\nexample := by\n    exact hLocal\n")
        self.module.path.write_bytes(self.draft)
        base = edition.Module(("a", "b"), "P.M00011", "P.Base", ())
        self.lib = edition.Library.__new__(edition.Library)
        self.lib.hashes = {("a", "P.M00012"): sha256(self.source).hexdigest()}
        self.lib.inverse = {b"hLocal": b"w999999"}
        self.lib.by_name = {"P.Base": base}
        self.lib.by_source = {(p, base.original): base for p in base.projects}

    def test_counts_only_installed_wraps_once_per_module_and_line(self):
        changes = (("b", 7, 2), ("b", 7, 2), ("b", 8, 4), ("t", 9, 1))
        self.lib.by_name["P.Step"] = edition.Module(("a", "b"), "P.M00012", "P.Step", (), spacing=changes)
        self.lib.by_name["P.End"] = edition.Module(("a",), "P.M00013", "P.End", (), spacing=(("b", 7, 2),))
        self.assertEqual(self.lib.wrap_counts(), (2, 3, 4))

    def test_final_blank_lines_before_trailing_spaces(self):
        edits = (("n", 2, 2), ("t", 2, 1))
        self.assertEqual(edition.undo_spacing(b"theorem\n", edits), b"theorem\n \n\n")
        with self.assertRaisesRegex(ValueError, "final newline"):
            edition.undo_spacing(b"theorem", (("n", 1, 2),))

    def test_local_override_and_alignment(self):
        self.assertEqual(self.lib.recover(self.module), self.source)

    def test_indexed_imports_must_match_the_source(self):
        with self.assertRaisesRegex(ValueError, "Import inventory"):
            self.lib.recover(self.module, {("a", self.module.original): ()})

    def test_private_sources_are_references_not_additional_imports(self):
        source = self.source + b"open private w000123 from\n  P.M00011 P.M00013 in\n"
        other = edition.Module(("a", "b"), "P.M00013", "P.X.Other", ())
        self.lib.by_name[other.reading] = other
        for project in other.projects:
            self.lib.by_source[project, other.original] = other
        self.lib.hashes["a", self.module.original] = sha256(source).hexdigest()
        self.module.path.write_bytes(self.draft + b"open private hLocal from\n  P.Base P.X.Other in\n")
        graph = {(p, self.module.original): ((p, "P.M00011"),) for p in self.module.projects}
        self.assertEqual(self.lib.recover(self.module, graph), source)

    def test_wrong_variant_even_when_import_spelling_matches(self):
        self.lib.by_source["b", "P.M00011"] = edition.Module(("b",), "P.M00011", "P.Other", ())
        with self.assertRaisesRegex(ValueError, "wrong version"):
            self.lib.recover(self.module)

    def test_multiple_wraps_and_trailing_spaces(self):
        body = b"f\n  x\n    y\ng\n  z\n"
        edits = (("b", 1, 2), ("b", 1, 4), ("t", 1, 1), ("b", 2, 2))
        self.assertEqual(edition.undo_spacing(body, edits), b"f x y \ng z\n")
        with self.assertRaisesRegex(ValueError, "continuation"):
            edition.undo_spacing(body, (("b", 1, 7),))

    def test_source_lines_with_header_and_wraps(self):
        module = edition.Module(self.module.projects, self.module.original, self.module.reading,
                                self.module.changes, self.module.aliases, (("b", 2, 2), ("b", 2, 4)))
        module.path.write_bytes(self.draft.replace(b"example := by", b"example\n  :=\n    by"))
        self.assertEqual(self.lib.reading_lines(module, 2), (6, [b"example", b"  :=", b"    by"]))
        self.assertEqual(self.lib.reading_lines(module, 3), (9, [b"    exact hLocal"]))
        with self.assertRaisesRegex(ValueError, "between 1 and 3"):
            self.lib.reading_lines(module, 4)

    def test_changed_proof(self):
        self.module.path.write_bytes(self.draft.replace(b"exact", b"apply"))
        with self.assertRaisesRegex(ValueError, "hash mismatch"):
            self.lib.recover(self.module)

    def test_remaining_code(self):
        self.module.path.write_bytes(self.draft.replace(b"hLocal", b"w000123"))
        with self.assertRaisesRegex(ValueError, "Coded name"):
            self.lib.recover(self.module)

    def test_generated_identifiers_and_token_boundaries(self):
        inverse = {b"Parent": b"v000001", b"add_comm_step": b"w000002"}
        text = b"x.toParent add_comm_step_assoc hParent Parent' ParentX"
        recovered = b"x.tov000001 w000002_assoc hParent v000001' ParentX"
        self.assertEqual(edition.restore_names(text, inverse), recovered)

    def test_generated_identifiers_follow_local_aliases_after_exact_matches(self):
        inverse = {b"Parent": b"v000001", b"toSpecial": b"w000005"}
        aliases = {b"Parent": b"v000002", b"step": b"w000003", b"Special": b"v000004"}
        text = b"x.toParent step_assoc toSpecial step_assoc_extra toUnknown"
        recovered = b"x.tov000002 w000003_assoc w000005 step_assoc_extra toUnknown"
        self.assertEqual(edition.restore_names(text, inverse, aliases), recovered)


class ImportPathTest(unittest.TestCase):
    def test_shortest_route_ignores_long_detour_and_unrelated_target(self):
        a, b, c, d, z = [("p", k) for k in "ABCDZ"]
        graph = {a: [b, d], b: [c], c: [d], d: [], z: [d]}
        self.assertEqual(routes.route(graph, "p", "A", "D"), [a, d])
        with self.assertRaisesRegex(ValueError, "No import path"):
            routes.route(graph, "p", "A", "Z")
