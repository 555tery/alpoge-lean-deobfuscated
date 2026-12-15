"""Replay the original project 11 lift and projection proofs and compare their assembly inputs."""
import argparse
from pathlib import Path
import re
import subprocess
import sys

from check_abc import CHECK_PAIRS, ROOT, coordinate_definitions, integration_proof, original


# Matrix actions, subspace lattices, endomorphisms and the length valuation.
# Preserve the order of dependencies and scope each module's local notation.
LATTICE_MODULES = (
    "P.M64373", "P.M52415", "P.M80787", "P.M03434", "P.M63154", "P.M31575",
    "P.M06216", "P.M19394", "P.M56427", "P.M84607", "P.M47759", "P.M60539",
    "P.M51352", "P.M01175", "P.M54777", "P.M49428", "P.M96151",
)


def comparisons(directory):
    def source(module, *ranges, close=""):
        text = original(directory, module, *ranges)
        text = re.sub(r"^(?:module|(?:public )?import [\w.]+|@\[expose\] public section|"
                      r"noncomputable section)\n", "", text, flags=re.M)
        return f"-- {module}\nsection\n{text}\n{close}\nend"

    parts = [
        "import Mathlib.Data.Matrix.ColumnRowPartitioned\nimport RationalAbc\nimport Lean\nnoncomputable section",
        coordinate_definitions(directory),
        original(directory, "P.M13756", (16, 16), (18, 20), (334, 334)),
    ]
    for module in LATTICE_MODULES:
        if module == "P.M31575":
            # The two functoriality proofs for subquotients are unrelated to length.
            parts.append(source(module, (7, 254), (283, 290)))
        else:
            parts.append(source(module))

    parts.extend([
        source("P.M96269", (9, 42), close="end w322504\nend w357961"),
        source("P.M25147", (11, 27), (131, 131), close="end w420018\nend w357961"),
        source("P.M32817", (9, 28), close="end w420888\nend w357961.w560388.w779380"),
        "open w357961",
        source("P.M31764", (8, 40), (59, 59), (63, 82), (85, 85), (89, 90), (93, 95),
               (101, 101), (165, 167)),
        source("P.M29448", (12, 19), (84, 84)),
        source("P.M41727", (11, 34), (104, 104), (172, 172)),
        source("P.M56484", (7, 9), (15, 17), (121, 121)),
        source("P.M62496", (7, 10), (14, 14), (18, 25), (34, 34), (44, 53), (69, 69)),
        "open scoped NNReal BigOperators\nopen w357961.w560388.w779380 w357961.w560388.w846893",
        # Include both interpretations of the original lattice expression.
        "open w357961.w560388 (w689164)",
        source("P.M35199", (3, 6), (33, 46)),
        source("P.M38138", (8, 8), (13, 13), (48, 50), close="end w439130.G"),
        source("P.M67108", (18, 18), (25, 26), (29, 31), (52, 52), (99, 99)),
        source("P.M31216", (10, 15), (19, 29), (42, 53), (60, 126), (131, 154)),
        source("P.M57609", (3, 8), (27, 30), (33, 41), (51, 55), (71, 75), (91, 97),
               (110, 110), (130, 130)),
        source("P.M59360", (7, 10), (16, 22), (27, 30),
               close="end w357961.w560388.w846893.w458571"),
        source("P.M76083"),
        source("P.M45432"),
        source("P.M79791"),
        integration_proof("GridShifts"),
        integration_proof("LocalArithmetic"),
        integration_proof("LowWeightProjection"),
        CHECK_PAIRS.replace("PAIRS", """
    (`w439130.w873140.w227058, `RationalAbcReading.Original.monomialShiftAndUnits),
    (`w439130.w873140.w923424, `RationalAbcReading.Original.liftLengthBounds),
    (`w439130.w873140.w133101, `RationalAbcReading.Original.lowWeightProjectionVanishes)"""),
    ])
    return "\n".join(parts)


def main():
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("directory", type=Path, help="directory containing Arithmetic parts 10 and 11")
    args = parser.parse_args()
    code = comparisons(args.directory)
    subprocess.run(["lake", "build", "RationalAbc", "Mathlib.Data.Matrix.ColumnRowPartitioned"],
                   cwd=ROOT, check=True)
    subprocess.run(["lake", "env", "lean", "--stdin"], input=code, encoding="utf-8",
                   cwd=ROOT, check=True)
    print("Matched the grid shift, lift length and low-weight projection inputs to the original local estimate.")


if __name__ == "__main__":
    try:
        main()
    except subprocess.CalledProcessError as error:
        sys.exit(error.returncode)
