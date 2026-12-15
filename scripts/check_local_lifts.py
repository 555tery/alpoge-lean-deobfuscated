"""Replay the original project 11 lift and projection proofs and compare their assembly inputs."""
import argparse
from pathlib import Path
import re
import subprocess
import sys

from check_abc import CHECK_PAIRS, ROOT, checked_pairs, coordinate_definitions, integration_proof, original


# Matrix actions, subspace lattices, endomorphisms and the length valuation.
# Preserve the order of dependencies and scope each module's local notation.
LATTICE_MODULES = (
    "P.M64373", "P.M52415", "P.M80787", "P.M03434", "P.M63154", "P.M31575",
    "P.M06216", "P.M19394", "P.M56427", "P.M84607", "P.M47759", "P.M60539",
    "P.M51352", "P.M01175", "P.M54777", "P.M49428", "P.M96151",
)


PROJECTION_MODULES = ("P.M10111", "P.M34782", "P.M76710")


LOCAL_BOUNDS = (
    ("P.M83101", "LiftWeightBounds"),
    ("P.M16142", "LiftThresholdBounds"),
    ("P.M28370", "CoordinateKernel"),
    ("P.M43350", "BoxKernel"),
    ("P.M76110", "RelativeUpperBound"),
    ("P.M68730", "RelativeLowerBound"),
    ("P.M55470", "CellTrace"),
)


def bound_pairs(source):
    return checked_pairs(source, "local-bounds.tsv", [module for module, _ in LOCAL_BOUNDS])


def projection_source(module, text):
    """Adjust five tactic lines for the standalone import context. Preserve every statement."""
    # Lean can choose different paths to the additive group of the operator ring.
    # Spell out the cancellations and let erw unfold the two paths at the other sites.
    changes = {
        "P.M10111": {
            203: ("; noncomm_ring", "; rw [mul_sub, sub_mul, sub_add_sub_cancel]"),
        },
        "P.M34782": {
            115: ("rw [h0, add_zero, hT, add_sub_cancel_right]",
                  "rw [h0, add_zero, hT]\n    erw [add_sub_cancel_right]"),
            128: ("noncomm_ring", "erw [sub_mul, sub_right_comm, sub_add_cancel]"),
            336: ("rw [w192256, w524900, ← Finset.sum_sub_distrib]",
                  "rw [w192256, w524900]\n  erw [← Finset.sum_sub_distrib]"),
            400: ("; noncomm_ring", "; rw [mul_sub, sub_mul, sub_add_sub_cancel]"),
        },
    }
    lines = text.splitlines(keepends=True)
    for number, (old, new) in changes.get(module, {}).items():
        if lines[number - 1].count(old) != 1:
            raise ValueError(f"Unexpected tactic at {module}:{number}")
        lines[number - 1] = lines[number - 1].replace(old, new)
    return "".join(lines)


def projection_bound_source(text):
    """Keep P.M79791's private indicator formula separate from the one in P.M76110."""
    # Lean normally distinguishes these helpers by their module. In a single stdin
    # replay they have the same private name. Rename the declaration and its only use.
    pattern = r"\bw843908\b"
    lines = [i for i, line in enumerate(text.splitlines(), 1) if re.search(pattern, line)]
    if lines != [91, 266] or "private theorem w843908 " not in text:
        raise ValueError("Unexpected private indicator formula in P.M79791")
    return re.sub(pattern, "w843908_projection", text)


def trace_dependencies(source):
    """Recover the original subquotient and the induced cell projections for P.M55470."""
    return [
        # The valuation on a subquotient and the trace of a subspace.
        source("P.M76425", (13, 18), (54, 55), close="end w924590\nend w357961"),
        source("P.M87874", (10, 14), (22, 27), (66, 66), (68, 71), (91, 93)),
        source("P.M31633", (10, 13), (40, 41), (47, 48), (54, 69), (76, 77), (80, 81),
               (115, 122), (128, 134)),
        source("P.M29268", (7, 13), (40, 79), close="end w357961.w179441"),
        source("P.M24813", (9, 13), (28, 49), (56, 60), (128, 129), (167, 167),
               (174, 179), (191, 194), (201, 203)),
        source("P.M21307", (9, 26), (34, 35), (70, 70), close="end w357961.w179441"),
        source("P.M53795", (11, 18), (59, 60), (63, 65), (92, 92), close="end w322504\nend w357961"),
        source("P.M35010", (9, 30), close="end w219305\nend w357961"),
        # An operator stabilizing both endpoints acts on the subquotient.
        source("P.M10939", (10, 125)),
        source("P.M32817", (9, 15), (157, 158), (163, 186)),
        source("P.M79861", (8, 35), (50, 53), (60, 71), (74, 74),
               close="end w357961.w560388.w779380.w769042"),
        # The measurable cell algebra, its projections and the integer grid labels.
        source("P.M07586", (7, 17), (29, 31), (36, 44), (54, 57), (92, 105), (168, 170)),
        source("P.M54727", (8, 80)),
        source("P.M09775", (10, 17), (68, 76), (80, 82)),
        source("P.M31764", (8, 12), (65, 66), (83, 85), (89, 91), (101, 101), (165, 167)),
        source("P.M17319", (11, 30), close="end w207321\nend w357961.w560388.w779380"),
    ]


def comparisons(directory):
    def source(module, *ranges, close=""):
        text = original(directory, module, *ranges)
        if module == "P.M79791":
            text = projection_bound_source(text)
        if module in PROJECTION_MODULES:
            text = projection_source(module, text)
        text = re.sub(r"^(?:module|(?:public )?import [\w.]+|@\[expose\] public section|"
                      r"noncomputable section)\n", "", text, flags=re.M)
        return f"-- {module}\nsection\n{text}\n{close}\nend"

    parts = [
        "import Mathlib.Data.Matrix.ColumnRowPartitioned\nimport Mathlib.MeasureTheory.Function.Floor\n"
        "import RationalAbc\nimport Lean\nnoncomputable section",
        coordinate_definitions(directory),
        original(directory, "P.M13756", (16, 16), (18, 20), (334, 334)),
    ]
    for module in LATTICE_MODULES:
        if module == "P.M31575":
            # The two functoriality proofs for subquotients are unrelated to length.
            parts.append(source(module, (7, 254), (283, 290)))
        else:
            parts.append(source(module))

    pairs = checked_pairs(lambda module: original(directory, module),
                          "coefficient-projections.tsv", PROJECTION_MODULES)
    bounds = bound_pairs(lambda module: original(directory, module))
    parts.extend([
        source("P.M96269", (9, 42), (51, 51), (66, 68), close="end w322504\nend w357961"),
        source("P.M25147", (11, 27), (29, 35), (41, 46), (131, 134), close="end w420018\nend w357961"),
        source("P.M32817", (9, 123), close="end w420888\nend w357961.w560388.w779380"),
        "open w357961",
        source("P.M31764", (8, 40), (59, 59), (63, 82), (85, 85), (89, 90), (93, 95),
               (101, 101), (165, 167)),
        source("P.M29448", (12, 19), (84, 84)),
        source("P.M41727", (11, 35), (104, 104), (172, 172)),
        source("P.M56484", (7, 9), (15, 17), (121, 121)),
        source("P.M62496", (7, 10), (14, 14), (18, 25), (34, 34), (44, 53), (69, 69)),
        "open scoped NNReal BigOperators\nopen w357961.w560388.w779380 w357961.w560388.w846893",
        # Include both interpretations of the original lattice expression.
        "open w357961.w560388 (w689164)",
        source("P.M35199", (3, 6), (33, 46)),
        source("P.M38138", (8, 8), (13, 13), (48, 50), close="end w439130.G"),
        source("P.M67108", (18, 18), (25, 31), (52, 52), (99, 99)),
        source("P.M31216", (10, 15), (19, 29), (42, 53), (60, 154)),
        source("P.M52671", (11, 17), close="end w357961.w560388.w779380"),
        # Coordinate measurability, fixed cells, and length under an injective map.
        source("P.M59107", (8, 46), close="end w478944\nend w357961.w560388.w779380"),
        source("P.M92652", (8, 12), (35, 38), (153, 154),
               close="end w357961.w560388.w779380.w602720"),
        source("P.M89801", (7, 44), (65, 67),
               close="end w079728\nend w357961.w560388.w779380.w602720"),
        *trace_dependencies(source),
        # Images under sums, scalars and idempotents in the one-coordinate kernel proof.
        source("P.M18542", (10, 20), close="end v747052\nend w357961"),
        source("P.M50951", (7, 27), (37, 40), (56, 60), (81, 93), (99, 100), (110, 112)),
        source("P.M50206", (7, 37), (47, 53), (61, 66), (77, 77)),
        # Dual weight of a monomial at the constant vector 1.
        source("P.M19143", (10, 18), (102, 102)),
        source("P.M57609", (3, 8), (17, 20), (27, 97), (104, 114), (130, 130)),
        source("P.M59360", (7, 10), (16, 22), (27, 30),
               close="end w357961.w560388.w846893.w458571"),
        *(source(module) for module, _ in LOCAL_BOUNDS),
        *(integration_proof(file) + "\nend" for _, file in LOCAL_BOUNDS),
        CHECK_PAIRS.replace("PAIRS", ",\n    ".join(bounds)),
        # Replay the construction before P.M79791, which has its own private w173951.
        "section",
        "attribute [local instance 2000] AddGroup.toSubNegMonoid AddCommGroup.toAddGroup "
        "NonUnitalNonAssocRing.toAddCommGroup",
        "set_option maxHeartbeats 1200000",
        *(source(module) for module in PROJECTION_MODULES),
        "end",
        *(integration_proof(file) + "\nend" for file in
          ("GridBlocks", "ProjectionFactors", "CoefficientProjections")),
        CHECK_PAIRS.replace("PAIRS", ",\n    ".join(pairs)),
        source("P.M76083"),
        source("P.M45432"),
        source("P.M83716"),
        source("P.M79791"),
        integration_proof("GridShifts"),
        integration_proof("LiftWordBounds"),
        integration_proof("LocalArithmetic"),
        integration_proof("LowWeightProjection"),
        """
run_cmd do
  let allowed := [``propext, ``Classical.choice, ``Quot.sound]
  for decl in [``RationalAbcReading.Original.constructCoefficientProjections,
      ``RationalAbcReading.Original.monomialShiftAndUnits,
      ``RationalAbcReading.Original.liftLengthBounds,
      ``RationalAbcReading.Original.liftWeightBounds,
      ``RationalAbcReading.Original.liftThresholdBounds,
      ``RationalAbcReading.Original.coordinateKernelBound,
      ``RationalAbcReading.Original.boxKernelLowerBound,
      ``RationalAbcReading.Original.upperRelativeBound,
      ``RationalAbcReading.Original.lowerRelativeBound,
      ``RationalAbcReading.Original.traceOfCellSets,
      ``RationalAbcReading.Original.liftWordBounds,
      ``RationalAbcReading.Original.lowWeightProjectionVanishes] do
    let axioms ← Lean.collectAxioms decl
    unless axioms.all allowed.contains do
      throwError "{decl} depends on unexpected axioms {axioms}"
    Lean.logInfo m!"{decl} uses {axioms}"
""",
        CHECK_PAIRS.replace("PAIRS", """
    (`w439130.w873140.w227058, `RationalAbcReading.Original.monomialShiftAndUnits),
    (`w439130.w873140.w923424, `RationalAbcReading.Original.liftLengthBounds),
    (`w439130.w873140.w725146, `RationalAbcReading.Original.distance_sup_le),
    (`w439130.w873140.w191230, `RationalAbcReading.Original.distance_inf_le),
    (`w439130.w873140.w385863, `RationalAbcReading.Original.distance_eq_relative_of_le),
    (`w439130.w873140.w203591, `RationalAbcReading.Original.liftWordBounds),
    (`w439130.w873140.w133101, `RationalAbcReading.Original.lowWeightProjectionVanishes)"""),
    ])
    return "\n".join(parts)


def main():
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("directory", type=Path, help="directory containing Arithmetic parts 10 and 11")
    args = parser.parse_args()
    code = comparisons(args.directory)
    subprocess.run(["lake", "build", "RationalAbc", "Mathlib.Data.Matrix.ColumnRowPartitioned",
                    "Mathlib.MeasureTheory.Function.Floor"],
                   cwd=ROOT, check=True)
    subprocess.run(["lake", "env", "lean", "--stdin"], input=code, encoding="utf-8",
                   cwd=ROOT, check=True)
    print("Matched the coefficient construction and the original local lift estimates.")


if __name__ == "__main__":
    try:
        main()
    except subprocess.CalledProcessError as error:
        sys.exit(error.returncode)
