"""Build and audit EffectiveRoth, optionally comparing the original project 11 statements."""
import argparse
from functools import cache
from pathlib import Path
import re
import subprocess
import sys

import inventory

ROOT = Path(__file__).resolve().parents[1]

THEOREMS = [
    "one_le_formNorm",
    "simpleAdmissible_15_3",
    "cubic_example",
    "eval_homogenize",
    "cast_eval_homogenize",
    "homogenize_eq_sum_monomials",
    "coeff_homogenize",
    "formNorm_homogenize",
    "isHomogeneous_homogenize",
    "map_homogenize",
    "binaryPolyEquiv_monomial",
    "squarefree_homogenize",
    "isSquarefreeForm_homogenize",
    "eval_homogenize_ne_zero",
    "one_le_polyNorm_of_irreducible",
    "eval_map_eq_sum",
    "abs_root_le_polyNorm",
    "abs_pow_sub_pow_le",
    "abs_eval_sub_eval_le",
    "abs_eval_homogenize_le",
    "liouville_approximation_bound",
    "log_factor_le",
    "exists_coprime_fraction",
    "rpow_le_of_log_mul_le",
    "rpow_lt_of_log_mul_lt",
    "rothBoundAt_of_coprime_close",
    "coprime_close_of_binaryFormFamily",
    "simpleAdmissible_paramN",
    "roth_family_of_binary_form_family",
    "evalForm_coordChange",
    "isSquarefreeForm_coordChange",
    "formNorm_coordChange_le",
    "isCoprime_shear",
    "formNorm_shear_le",
    "exists_shear_nonvanishing",
    "normalize_coprime_point",
    "log_cutoff_transfer",
    "binary_form_of_positive_inputs",
    "ValueBounds.weighted_prime_contradiction",
    "ValueBounds.weighted_form_lower_bound",
    "PointWeights.polynomialBound_valueRelation",
    "PointWeights.polynomialBound_stageFactor",
    "PointWeights.stage_zero_weight_bounds",
    "PointWeights.stage_one_weight_bounds",
    "PrimeContradiction.positive_input_bound",
    "good_reduction_via_resultants",
    "witt_isAdicComplete",
    "exists_witt_root_of_simple_root",
    "squarefree_dehomogenizeBinary",
    "witt_linear_factorization",
    "binary_form_decompositions",
    "admissible_binary_parameters",
    "primrec_natLog2",
    "computable_roth_cutoffs",
    "effective_roth_of_binary_form_family",
    "effective_roth_of_positive_input_family",
    "effective_roth_of_selection_and_witness",
]

AUDIT = (
    "open EffectiveRothReading\n\n"
    "run_cmd do\n"
    "  let allowed := [``propext, ``Classical.choice, ``Quot.sound]\n"
    "  for decl in ["
    + ", ".join(f"``EffectiveRothReading.{name}" for name in THEOREMS)
    + "] do\n"
    "    let axioms ← Lean.collectAxioms decl\n"
    "    let unexpected := axioms.filter fun ax => !allowed.contains ax\n"
    "    unless unexpected.isEmpty do\n"
    '      throwError "{decl} depends on unexpected axioms {unexpected}"\n'
    '    Lean.logInfo m!"{decl} uses {axioms}"\n'
)

DEFINITION_RFL_CHECKS = """
section
open EffectiveRothReading

-- P.M97282, P.M21204, P.M10391, P.M45653, Statements.EffectiveRoth definitions
example : @w439130.v447140.w206100 = @evalForm := rfl
example : @w439130.v447140.w859874 = @formNorm := rfl
example : @w439130.v447140.v804937 = @polyNorm := rfl
example : @w439130.v447140.w696871 = @maxCoord := rfl
example : @w439130.v447140.w000119 = @IsSquarefreeForm := rfl
example : @w439130.v447140.w123670 = @BinaryFormBound := rfl
example : @w439130.v447140.w433496 = @SimpleAdmissible := rfl
example : @w439130.v447140.w322954 = @BinaryFormFamilyBound := rfl
example : @w439130.v447140.w901609 = @RothBoundAt := rfl
example : @w439130.v447140.w483595 = @QualitativeRoth := rfl
example : @w439130.v447140.w006371 = @RothBoundFamily := rfl
example : @w439130.v447140.w459539 = @PositiveInputBound := rfl
example : @w439130.v447140.w283155 = @scaledCutoff := rfl
example : @w439130.v447140.w836684 = @shearCutoff := rfl
example : @w439130.v447140.w591814 = @paramN := rfl
example : @w439130.v447140.w149115 = @paramT := rfl
example : @w439130.v447140.w246411 = @rothCutoff := rfl
example : @w439130.v447140.w886195 = @paramE := rfl
example : @w403962.w926509.w909624 = @elimBound := rfl
example : @w439130.v447140.w356611 = @paramK := rfl
example : @w403962.w926509.w885794 = @paramH := rfl
example : @w403962.w926509.w002529 = @witnessLevel := rfl
example : @w403962.w926509.w716925 = @witnessCutoff := rfl
example : @w439130.v447140.w053542 = @GoodWitnessParams := rfl
example : @w439130.v447140.w053542 = @PointWeights.GoodParams := rfl
example : @w403962.w926509.w055882 = @WitnessConstraints := rfl
example : @w439130.v447140.wt = @ValueBounds.weightVec := rfl
example : @w439130.v447140.w136728 = @ValueBounds.weightedMaxCoord := rfl
example : @w439130.v447140.w417255 = @ValueBounds.weightedSlack := rfl
example : @w439130.v447140.w192940 = @ValueBounds.valueRelation := rfl
example : @w439130.v447140.w041377 = @ValueBounds.encodedPoint := rfl
example : @w439130.v447140.w793855 = @PointWeights.stageFactor := rfl
example : @w439130.v447140.w540466 = @PrimeContradiction.stageExponent := rfl
example : @w439130.v447140.w209927 = @PrimeContradiction.stageWeight := rfl
example : @w439130.v447140.w231272 = @ShearExtension := rfl
example : @w439130.v447140.w829334 = @BinaryToRothReduction := rfl
example : @w403962.w926509.w943374 = @publicRothCutoff := rfl
example : @EffectiveRoth.ExplicitBounds.RothTheorem.rothExplicitThreshold = @publicRothCutoff := rfl
example : EffectiveRoth.Statement = EffectiveRothStatement := rfl

-- P.M40701 definitions
example : @w403962.w965034.w946152 = @homogenize := rfl
example : @w403962.w965034.w766725 = @binaryPolyEquiv := rfl

-- Top-level reduction produces exact public Statements.EffectiveRoth.Statement
example (C : ℕ → ℕ → ℕ → ℕ) (hC : BinaryFormFamilyBound C)
    (hBound : ∀ d n : ℕ, 2 ≤ d → rothCutoff C d n ≤ publicRothCutoff d n) :
    EffectiveRoth.Statement :=
  effective_roth_of_binary_form_family C hC hBound

-- Specializing w546622 to SimpleAdmissible matches coprime_close_of_binaryFormFamily
example : @w403962.w926509.w546622 w439130.v447140.w433496 =
    @w403962.w926509.w546622 w439130.v447140.w433496 := rfl

-- New theorem type comparisons against original project 11 specifications
example : @w439130.v447140.w307991 = @PrimeContradiction.nonvanishingAtPrime := rfl
example : @w439130.v447140.w428036 = @PrimeContradiction.NonvanishingWitness := rfl
example : w439130.v447140.w155979 = PrimeContradiction.PositiveInputFromPrimeSelection := rfl
example : w439130.v447140.w155979 := PrimeContradiction.positive_input_bound
example : w439130.v447140.w829290 := by
  intro a b δ n k K J₀ Q e μ ha hab hδ hG hN hC Φ ⟨h1, h2, h3, h4, h5, h6, h7⟩
  exact ValueBounds.weighted_form_lower_bound a b δ n k K J₀ Q e μ ha hab hδ hG
    (fun Ψ ⟨g1, g2, g3, g4, g5, g6, g7⟩ => hN Ψ ⟨g1, g2, g3, g4, g5, g6, g7⟩)
    hC Φ ⟨h1, h2, h3, h4, h5, h6, h7⟩
example : w403962.w926509.w370235 := good_reduction_via_resultants
example : w403962.w926509.w633102 := binary_form_decompositions
example : w403962.w926509.w956053 := admissible_binary_parameters
example : w403962.w926509.w548495 := computable_roth_cutoffs

end
"""

PAIRS = [
    # Definitions
    ("w439130.v447140.w206100", "EffectiveRothReading.evalForm"),
    ("w439130.v447140.w859874", "EffectiveRothReading.formNorm"),
    ("w439130.v447140.v804937", "EffectiveRothReading.polyNorm"),
    ("w439130.v447140.w696871", "EffectiveRothReading.maxCoord"),
    ("w439130.v447140.w000119", "EffectiveRothReading.IsSquarefreeForm"),
    ("w439130.v447140.w123670", "EffectiveRothReading.BinaryFormBound"),
    ("w439130.v447140.w433496", "EffectiveRothReading.SimpleAdmissible"),
    ("w439130.v447140.w322954", "EffectiveRothReading.BinaryFormFamilyBound"),
    ("w439130.v447140.w901609", "EffectiveRothReading.RothBoundAt"),
    ("w439130.v447140.w483595", "EffectiveRothReading.QualitativeRoth"),
    ("w439130.v447140.w006371", "EffectiveRothReading.RothBoundFamily"),
    ("w439130.v447140.w459539", "EffectiveRothReading.PositiveInputBound"),
    ("w439130.v447140.w836684", "EffectiveRothReading.shearCutoff"),
    ("w439130.v447140.w591814", "EffectiveRothReading.paramN"),
    ("w439130.v447140.w149115", "EffectiveRothReading.paramT"),
    ("w439130.v447140.w246411", "EffectiveRothReading.rothCutoff"),
    ("w439130.v447140.w231272", "EffectiveRothReading.ShearExtension"),
    ("w439130.v447140.w829334", "EffectiveRothReading.BinaryToRothReduction"),
    ("w403962.w926509.w943374", "EffectiveRothReading.publicRothCutoff"),
    ("EffectiveRoth.ExplicitBounds.RothTheorem.rothExplicitThreshold", "EffectiveRothReading.publicRothCutoff"),
    ("EffectiveRoth.Statement", "EffectiveRothReading.EffectiveRothStatement"),
    ("w403962.w965034.w946152", "EffectiveRothReading.homogenize"),
    ("w403962.w965034.w766725", "EffectiveRothReading.binaryPolyEquiv"),
    # P.M94612 & P.M21204 theorems
    ("w403962.w965034.w981920", "EffectiveRothReading.one_le_formNorm"),
    ("w439130.v447140.w787997", "EffectiveRothReading.simpleAdmissible_15_3"),
    ("w439130.v447140.w449142", "EffectiveRothReading.cubic_example"),
    # P.M40701 theorems
    ("w403962.w965034.w624964", "EffectiveRothReading.eval_homogenize"),
    ("w403962.w965034.w422515", "EffectiveRothReading.cast_eval_homogenize"),
    ("w403962.w965034.w323738", "EffectiveRothReading.homogenize_eq_sum_monomials"),
    ("w403962.w965034.w124793", "EffectiveRothReading.coeff_homogenize"),
    ("w403962.w965034.w909631", "EffectiveRothReading.formNorm_homogenize"),
    ("w403962.w965034.w797842", "EffectiveRothReading.isHomogeneous_homogenize"),
    ("w403962.w965034.w440354", "EffectiveRothReading.map_homogenize"),
    ("w403962.w965034.w422030", "EffectiveRothReading.binaryPolyEquiv_monomial"),
    ("w403962.w965034.w241449", "EffectiveRothReading.squarefree_homogenize"),
    ("w403962.w965034.w069626", "EffectiveRothReading.eval_homogenize_ne_zero"),
    ("w403962.w965034.w729142", "EffectiveRothReading.eval_map_eq_sum"),
    ("w403962.w965034.w529157", "EffectiveRothReading.abs_root_le_polyNorm"),
    ("w403962.w965034.v848100", "EffectiveRothReading.abs_pow_sub_pow_le"),
    ("w403962.w965034.w312723", "EffectiveRothReading.abs_eval_sub_eval_le"),
    # P.M13979 theorems
    ("w403962.w926509.w607951", "EffectiveRothReading.abs_eval_homogenize_le"),
    ("w403962.w926509.w264667", "EffectiveRothReading.liouville_approximation_bound"),
    # P.M16800 theorems
    ("w403962.w926509.w187646", "EffectiveRothReading.log_factor_le"),
    ("w403962.w926509.w046792", "EffectiveRothReading.exists_coprime_fraction"),
    ("w403962.w926509.w616865", "EffectiveRothReading.rpow_le_of_log_mul_le"),
    ("w403962.w926509.w631060", "EffectiveRothReading.rpow_lt_of_log_mul_lt"),
    ("w403962.w926509.w958552", "EffectiveRothReading.rothBoundAt_of_coprime_close"),
    ("w403962.w926509.w015259", "EffectiveRothReading.simpleAdmissible_paramN"),
    ("w403962.w926509.w730895", "EffectiveRothReading.roth_family_of_binary_form_family"),
    # P.M11173 theorems
    ("w403962.w926509.w819138", "EffectiveRothReading.normalize_coprime_point"),
    ("w403962.w926509.w278640", "EffectiveRothReading.log_cutoff_transfer"),
    ("w403962.w926509.w952621", "EffectiveRothReading.binary_form_of_positive_inputs"),
    # New definitions (P.M10391, P.M74725, P.M75506, P.M05058)
    ("w439130.v447140.w283155", "EffectiveRothReading.scaledCutoff"),
    ("w439130.v447140.w886195", "EffectiveRothReading.paramE"),
    ("w403962.w926509.w909624", "EffectiveRothReading.elimBound"),
    ("w439130.v447140.w356611", "EffectiveRothReading.paramK"),
    ("w403962.w926509.w885794", "EffectiveRothReading.paramH"),
    ("w403962.w926509.w002529", "EffectiveRothReading.witnessLevel"),
    ("w403962.w926509.w716925", "EffectiveRothReading.witnessCutoff"),
    ("w439130.v447140.w053542", "EffectiveRothReading.GoodWitnessParams"),
    ("w403962.w926509.w055882", "EffectiveRothReading.WitnessConstraints"),
    ("w439130.v447140.wt", "EffectiveRothReading.ValueBounds.weightVec"),
    ("w439130.v447140.w136728", "EffectiveRothReading.ValueBounds.weightedMaxCoord"),
    ("w439130.v447140.w417255", "EffectiveRothReading.ValueBounds.weightedSlack"),
    ("w439130.v447140.w192940", "EffectiveRothReading.ValueBounds.valueRelation"),
    ("w439130.v447140.w041377", "EffectiveRothReading.ValueBounds.encodedPoint"),
    ("w439130.v447140.w793855", "EffectiveRothReading.PointWeights.stageFactor"),
    ("w439130.v447140.w540466", "EffectiveRothReading.PrimeContradiction.stageExponent"),
    ("w439130.v447140.w209927", "EffectiveRothReading.PrimeContradiction.stageWeight"),
    # P.M45235 & P.M42982 theorems
    ("w403962.w926509.w553206", "EffectiveRothReading.primrec_natLog2"),
    ("w403962.w926509.w741881", "EffectiveRothReading.computable_roth_cutoffs"),
    ("w403962.w926509.w491325", "EffectiveRothReading.witt_linear_factorization"),
]

CHECK_PAIRS = """
open Lean Meta in
set_option maxHeartbeats 8000000 in
run_meta do
  let names : Array (Name × Name) := #[PAIRS]
  let mut definitions : Nat := 0
  for (a, b) in names do
    let source ← getConstInfo a
    let reading ← getConstInfo b
    let params := source.levelParams.map Level.param
    let ty := reading.type.instantiateLevelParams reading.levelParams params
    unless ← isDefEq source.type ty do
      throwError "Different types for {a} and {b}"
    if source.isDefinition then
      definitions := definitions + 1
      unless ← isDefEq (mkConst a params) (mkConst b params) do
        throwError "Different values for {a} and {b}"
  -- Also check w546622 specialized at w433496 matches coprime_close_of_binaryFormFamily
  let w546622_ty ← inferType (mkApp (mkConst `w403962.w926509.w546622) (mkConst `w439130.v447140.w433496))
  let coprime_info ← getConstInfo `EffectiveRothReading.coprime_close_of_binaryFormFamily
  unless ← isDefEq w546622_ty coprime_info.type do
    throwError "Different types for w546622 SimpleAdmissible and coprime_close_of_binaryFormFamily"
  logInfo m!"Matched {names.size + 1} declaration types and {definitions} definitions"
"""


@cache
def project_sources(directory):
    """Load project 11 once, with one sequential pass over each of the two archives."""
    rows = (row for row in inventory.indexed_rows() if row["project"] == "project-11")
    return {row["module"]: source for row, source in inventory.verified_sources(directory, rows)}


@cache
def read_source(directory, module):
    try:
        return project_sources(directory)[module].decode("utf-8")
    except KeyError:
        raise SystemExit(f"Unknown module project-11 {module}") from None


def original(directory, module, *ranges):
    """Select inclusive source lines."""
    source = read_source(directory, module)
    if not ranges:
        return source
    lines = source.splitlines(keepends=True)
    return "".join("".join(lines[start - 1:end]) for start, end in ranges)


def strip_imports(text):
    return re.sub(r"^(?:import [\w.]+\n)+", "", text, flags=re.M)


def comparisons(directory):
    """Replay original project-11 Effective Roth declarations and compare with EffectiveRothReading."""
    # Shared RationalAbc Witt/prime-selection aliases already verified by scripts/check_abc.py.
    witt_aliases = """
noncomputable section
namespace v896959
end v896959
namespace w439130
abbrev v023688 := RationalAbcReading.integerLogHeight
namespace v447140
abbrev v285448 := RationalAbcReading.PrimeSelection RationalAbcReading.WeightedPoint.terminalVanishing
end v447140
end w439130
namespace w357961.w560388.w846893
namespace w080701
abbrev w702044 (p : ℕ) [Fact p.Prime] := RationalAbcReading.Certificates.PrimeFieldClosure p
end w080701
abbrev null (p : ℕ) (K : Type) [Field K] {ι κ φ : Type} :=
  @RationalAbcReading.WeightedPoint.nullFiltration p K _ ι κ φ
abbrev ev {p : ℕ} {ι : Type} (K : Type) [CommRing K] (dep : ι → ℕ)
    {S : Type} [CommRing S] [Algebra K S] :=
  @RationalAbcReading.WeightedCount.Support.evalWitt p ι K _ dep S _ _
abbrev w317477 (p : ℕ) {ι : Type} (dep : ι → ℕ) (K : Type) [CommRing K] :=
  RationalAbcReading.WeightedCount.Support.wittVariables p dep K
abbrev w199037 (p : ℕ) {ι : Type} (dep : ι → ℕ) (K : Type) [Field K] :=
  RationalAbcReading.Certificates.liftForm p dep K
abbrev w664217 (p : ℕ) [Fact p.Prime] (K : Type) [CommRing K] {ι : Type} :=
  @RationalAbcReading.WeightedPoint.integerWittPoint p _ K _ ι
end w357961.w560388.w846893
end
"""
    m97282 = strip_imports(original(directory, "P.M97282")) + "\nend\nend\n"
    m21204 = strip_imports(original(directory, "P.M21204")) + "\nend\nend\n"
    m94612 = strip_imports(original(directory, "P.M94612")) + "\nend\n"
    m05058_bridge = "\n".join([
        "noncomputable section",
        "namespace w439130.v447140",
        "open w357961 w357961.w560388.w846893 MvPolynomial",
        original(directory, "P.M05058", (23, 45), (51, 57)),
        "end w439130.v447140",
        "end",
    ])
    m10391_params = "\n".join([
        "noncomputable section",
        "namespace w439130.v447140",
        "open w357961 w357961.w560388.w846893 MvPolynomial",
        original(directory, "P.M10391", (8, 28), (36, 94)),
        "end w439130.v447140",
        "end",
    ])
    m74725 = strip_imports(original(directory, "P.M74725")) + "\nend\n"
    m75506_specs = "\n".join([
        "noncomputable section",
        "namespace w403962.w926509",
        "open w439130 w439130.v447140",
        "open w357961 w357961.w560388.w846893 MvPolynomial",
        original(directory, "P.M75506", (38, 42), (92, 97), (122, 125), (134, 138)),
        "end w403962.w926509",
        "end",
    ])
    m40701 = strip_imports(original(directory, "P.M40701")) + "\nend\nend\n"
    m13979 = strip_imports(original(directory, "P.M13979")) + "\nend\nend\n"
    m16800 = strip_imports(original(directory, "P.M16800")) + "\nend\nend\n"
    m69746 = strip_imports(original(directory, "P.M69746")) + "\nend\nend\n"
    m38082 = strip_imports(original(directory, "P.M38082")) + "\nend\nend\n"
    # P.M69746 and P.M11173 both define a file-private helper `w199718` in `w403962.w926509`.
    m11173 = re.sub(
        r"\bw199718\b",
        "w199718_m11173",
        strip_imports(original(directory, "P.M11173")),
    ) + "\nend\nend\n"
    m19983 = strip_imports(original(directory, "P.M19983")) + "\nend\n"
    m45235 = strip_imports(original(directory, "P.M45235")) + "\nend\nend\n"
    m95651 = strip_imports(original(directory, "P.M95651")) + "\nend\nend\n"
    m29167 = strip_imports(original(directory, "P.M29167")) + "\nend\nend\n"
    m42982 = strip_imports(original(directory, "P.M42982")) + "\nend\nend\n"
    m45653_cutoff = "\n".join([
        original(directory, "P.M45653", (3, 8)),
        "end w403962.w926509",
    ])
    stmt = strip_imports(original(directory, "Statements.EffectiveRoth"))
    pair_literals = ",\n    ".join(f"(`{a}, `{b})" for a, b in PAIRS)
    return "\n".join([
        witt_aliases,
        m97282,
        m21204,
        m94612,
        m05058_bridge,
        m10391_params,
        m74725,
        m75506_specs,
        m40701,
        m13979,
        m16800,
        m69746,
        m38082,
        m11173,
        m19983,
        m45235,
        m95651,
        m29167,
        m42982,
        m45653_cutoff,
        stmt,
        DEFINITION_RFL_CHECKS,
        CHECK_PAIRS.replace("PAIRS", pair_literals),
    ])


def main():
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("directory", nargs="?", type=Path,
                        help="directory containing Arithmetic parts 10 and 11")
    args = parser.parse_args()
    imports = "import EffectiveRoth\nimport Lean.Util.CollectAxioms\n"
    if args.directory:
        imports += "import Mathlib.Computability.Partrec\n"
    code = imports + AUDIT
    if args.directory:
        code += comparisons(args.directory)
    subprocess.run(["lake", "build", "EffectiveRoth"], cwd=ROOT, check=True)
    subprocess.run(["lake", "env", "lean", "--stdin"], input=code, encoding="utf-8",
                   cwd=ROOT, check=True)
    if args.directory:
        print("Replayed the selected project 11 excerpts and compared the listed Effective Roth "
              "declarations. The top-level reduction still requires two-stage prime selection, "
              "the nonvanishing witness family, and the cutoff comparison.")
    else:
        print("Source comparisons skipped. Pass the directory containing archives 10 and 11.")


if __name__ == "__main__":
    try:
        main()
    except subprocess.CalledProcessError as error:
        sys.exit(error.returncode)
