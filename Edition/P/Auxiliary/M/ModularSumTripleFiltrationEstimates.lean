/- Reading edition
Constructs filtrations from two coordinates and their modular sum, computes their norms
and pairings, and bounds the three-point construction for odd moduli.
-/

module

public import P.Auxiliary.G.GluedFiltrationAndEntropyBounds
public import P.Auxiliary.T.ThreePointNormAndFourVertexInequality
public import P.AdditionalResults.N.NineModuleAggregateImport
public import P.Auxiliary.T.ThreePointMatricesAndReductionBounds
import P.Auxiliary.O.OddModulusTripleNormBound
import P.Auxiliary.C.ConeGenerationAndReduction

@[expose] public section

open Filter Topology Asymptotics MeasureTheory
open scoped NNReal BigOperators
noncomputable section

namespace AuxiliaryTheory.EffectiveMixedShimuraModelForm
open MetricCone

def natCoordinate (q l : ℕ) : SampleDomain → ℕ := fun ω => ω (PrimeCoordinates.digitIndex q l)
def flipFirstBlock {K : Type} [Field K] (W : EquivariantModel K) (l : ℝ≥0) (q l₁ l₂ : ℕ) : Fin 3 → W.M.F :=
  ![component2 W l (natCoordinate q l₁), component2 W l fun ω => (natCoordinate q l₁ ω + natCoordinate q l₂ ω) % q,
      component2 W l (natCoordinate q l₂)]
def scaledPairFiltration {K : Type} [Field K] (W : EquivariantModel K) (l : ℝ≥0) (q l₁ l₂ : ℕ) : W.M.F :=
  component2 W (3 / 2 * l) (PrimeCoordinates.pair2 (natCoordinate q l₁) (natCoordinate q l₂))

def modularSumTriple (q l₁ l₂ : ℕ) : Fin 3 → SampleDomain → ℕ := ![natCoordinate q l₁, fun ω =>
    (natCoordinate q l₁ ω + natCoordinate q l₂ ω) % q, natCoordinate q l₂]
def coordinatePairSupport (q l₁ l₂ : ℕ) : Finset CoordSlot := {PrimeCoordinates.digitIndex q l₁, PrimeCoordinates.digitIndex q l₂}
section EncodesPermutation
variable {q l₁ l₂ : ℕ} {l : ℝ≥0}
theorem triple_eq_shiftedStep {K : Type} [Field K] (W : EquivariantModel K) (v : Fin 3) : flipFirstBlock W l q l₁ l₂ v =
    component2 W l (modularSumTriple q l₁ l₂ v) := by
  fin_cases v <;> rfl
theorem pair_dependsOn_support : DependsOn (PrimeCoordinates.pair2 (natCoordinate q l₁) (natCoordinate q l₂))
    (coordinatePairSupport q l₁ l₂ : Set CoordSlot) := fun ω ω' h => by
  simp only [PrimeCoordinates.pair2, natCoordinate, h (PrimeCoordinates.digitIndex q l₁)
      (by simp [coordinatePairSupport]), h (PrimeCoordinates.digitIndex q l₂) (by simp [coordinatePairSupport])]
theorem triple_dependsOn_support (v : Fin 3) : DependsOn (modularSumTriple q l₁ l₂ v) (coordinatePairSupport q l₁ l₂ :
    Set CoordSlot) := fun ω ω' h => by
  obtain ⟨h₁, h₂⟩ := Prod.mk.inj (pair_dependsOn_support h)
  fin_cases v <;> simp [modularSumTriple, h₁, h₂]

theorem reduce_triple_filtration {A : ArithmeticModel} (P : Nat.Primes) (v : Fin 3) :
    A.restrictValue P (flipFirstBlock A.toEquivariantModel l q l₁ l₂ v) = flipFirstBlock (A.res P) l q l₁ l₂ v := by
  rw [triple_eq_shiftedStep, triple_eq_shiftedStep, reduceFiltration_rvFiltration P ⟨_, triple_dependsOn_support v⟩]
theorem reduce_scaledPairFiltration {A : ArithmeticModel} (P : Nat.Primes) :
    A.restrictValue P (scaledPairFiltration A.toEquivariantModel l q l₁ l₂) = scaledPairFiltration (A.res P) l q l₁ l₂ :=
  reduceFiltration_rvFiltration P ⟨_, pair_dependsOn_support⟩

private theorem natCoordinate_eq_val (hq : 2 ≤ q) (a : ℕ) : natCoordinate q a = fun ω =>
    (PrimeCoordinates.coord2 q a ω).val := funext fun ω => by
  have lt : (ω (PrimeCoordinates.digitIndex q a) : ℕ) < q - 2 + 2 := (ω (PrimeCoordinates.digitIndex q a)).2
  exact (ZMod.val_cast_of_lt (lt.trans_eq (Nat.sub_add_cancel hq))).symm
private theorem nondegenerate_coord_pair [NeZero q] (hq : 2 ≤ q) (h : l₁ ≠ l₂) : Uniform2 (PrimeCoordinates.pair2
    (PrimeCoordinates.coord2 q l₁) (PrimeCoordinates.coord2 q l₂)) :=
  TripleFiltration.nondegenerate_surjective_add_map (PrimeCoordinates.nondegenerate_coord_family hq ⟨![l₁,
      l₂], by simp [h]⟩) (fun w => (w 0, w 1)) (fun _ _ => rfl)
    fun c => ⟨![c.1, c.2], rfl⟩

variable {K : Type} [Field K] (W : EquivariantModel K)
private theorem shiftedStep_comp_injective {Γ Δ : Type} (Z : SampleDomain → Γ) {f : Γ → Δ} (hf : Function.Injective f) :
    component2 W l (fun ω => f (Z ω)) = component2 W l Z :=
  congrArg (l • ·) (PrimeCoordinates.partitionElement_eq_of_refines (fun _ _ e => congrArg f e) fun _ _ e => hf e)
private theorem triple_eq_zmod_steps [NeZero q] (hq : 2 ≤ q) : flipFirstBlock W l q l₁ l₂ =
    ![component2 W l (PrimeCoordinates.coord2 q l₁), component2 W l (PrimeCoordinates.coord2 q l₁ +
        PrimeCoordinates.coord2 q l₂), component2 W l (PrimeCoordinates.coord2 q l₂)] := by
  simp only [flipFirstBlock, natCoordinate_eq_val hq, ← ZMod.val_add, shiftedStep_comp_injective W _ (ZMod.val_injective q)]
  rfl
private theorem scaledPairFiltration_eq_zmod_step [NeZero q] (hq : 2 ≤ q) :
    scaledPairFiltration W l q l₁ l₂ = component2 W (3 / 2 * l) (PrimeCoordinates.pair2 (PrimeCoordinates.coord2 q l₁)
        (PrimeCoordinates.coord2 q l₂)) := by
  rw [scaledPairFiltration, natCoordinate_eq_val hq, natCoordinate_eq_val hq]
  exact shiftedStep_comp_injective W (PrimeCoordinates.pair2 (PrimeCoordinates.coord2 q l₁)
      (PrimeCoordinates.coord2 q l₂)) ((ZMod.val_injective q).prodMap (ZMod.val_injective q))
end EncodesPermutation

theorem triple_pair_norms_and_gram {K : Type} [Field K] (W : EquivariantModel K) (l : ℝ≥0) {q l₁ l₂ : ℕ} (hq : 2 ≤ q) (h : l₁ ≠ l₂) :
    MetricCone.norm2 (scaledPairFiltration W l q l₁ l₂) ^ 2 = 9 / 2 * (l ^ 2 * Real.log q) ∧
    ∀ v, MetricCone.norm2 (flipFirstBlock W l q l₁ l₂ v) ^ 2 = l ^ 2 * Real.log q ∧
      MetricCone.pairing2 (flipFirstBlock W l q l₁ l₂ v) (scaledPairFiltration W l q l₁ l₂) = 3 / 2 * (l ^ 2 * Real.log q) := by
  have : NeZero q := ⟨by omega⟩
  have hFieldAux := nondegenerate_coord_pair hq h
  have nested : ∀ {Z : SampleDomain → ZMod q}, Uniform2 Z → PrimeCoordinates.determinedBy Z (PrimeCoordinates.pair2
      (PrimeCoordinates.coord2 q l₁) (PrimeCoordinates.coord2 q l₂)) →
      MetricCone.norm2 (component2 W l Z) ^ 2 = l ^ 2 * Real.log q ∧
        MetricCone.pairing2 (component2 W l Z) (scaledPairFiltration W l q l₁ l₂) = 3 / 2 * (l ^ 2 * Real.log q) := fun hInput fn => by
    rw [scaledPairFiltration_eq_zmod_step W hq, MetricCone.inner_comm, gram_rvFiltration_of_factors W _ _ hFieldAux.1 fn,
        hInput.H, ZMod.card]
    exact ⟨TripleFiltration.norm_shifted_step_sq W l hInput, by push_cast; ring⟩
  refine ⟨?_, fun v => ?_⟩
  · rw [scaledPairFiltration_eq_zmod_step W hq, norm_sq_rvFiltration W _ hFieldAux.1, hFieldAux.H, Fintype.card_prod,
      ZMod.card, Nat.cast_mul,
      Real.log_mul (NeZero.ne _) (NeZero.ne _)]
    push_cast
    ring
  · rw [triple_eq_zmod_steps W hq]
    fin_cases v
    · exact nested (PrimeCoordinates.nondegenerate_pair_iff.1 hFieldAux).1 fun _ _ e => congrArg Prod.fst e
    · exact nested (TripleFiltration.nondegenerate_pair_add_left hFieldAux) fun _ _ e => congrArg (fun a => a.1 + a.2) e
    · exact nested (PrimeCoordinates.nondegenerate_pair_iff.1 hFieldAux).2.1 fun _ _ e => congrArg Prod.snd e
theorem dist_approx_triple_le {K : Type} [Field K] (W : EquivariantModel K) {l : ℝ≥0} {q l₁ l₂ ρ : ℕ} (hq : 2 ≤ q) (h : l₁ ≠ l₂)
    (hρ : 0 < ρ) (v : Fin 3) :
    dist (adjustFiltration ρ (flipFirstBlock W l q l₁ l₂ v)) (flipFirstBlock W l q l₁ l₂ v) ≤ 2 + 2 * (l ^ 2 * Real.log q) / ρ := by
  have loc : Loc (modularSumTriple q l₁ l₂ v) := ⟨_, triple_dependsOn_support v⟩
  rw [← ((triple_pair_norms_and_gram W l hq h).2 v).1, triple_eq_shiftedStep, norm_sq_rvFiltration _ _ loc, dist_comm]
  exact dist_rvFiltration_discretize_le _ l loc hρ
theorem triple_norm_sq_le_of_odd {K : Type} [Field K] [Infinite K] [CharP K 2] [PerfectRing K 2] (W : EquivariantModel K) (l : ℝ≥0)
    {q l₁ l₂ : ℕ} (hq : 3 ≤ q) (ho : Odd q) (h : l₁ ≠ l₂) (s : OnePoint K) :
    MetricCone.norm2 (perfectFieldFiltration 2 (zeroOneInfinity K) (flipFirstBlock W l q l₁ l₂) s) ^ 2 ≤ 9 /
        2 * (l ^ 2 * Real.log q) := by
  have : NeZero q := ⟨by omega⟩
  rw [triple_eq_zmod_steps W (by omega), TripleFiltration.norm_eval_eq_norm_triple 2 W.mass]
  exact TripleFiltration.triple_norm_sq_le_nine_halves W l (by omega) ho (nondegenerate_coord_pair (by omega) h)
theorem approx_triple_norm_le_of_odd {A : ArithmeticModel} {d : DegreeTheory A} {C} (hA : d.DegreeEstimates C)
    (l : ℝ≥0) {q l₁ l₂ ρ : ℕ} (hq : 3 ≤ q)
    (ho : Odd q) (h : l₁ ≠ l₂) (hρ : 0 < ρ) :
    MetricCone.norm2 (genericFiberOrZero A.mass (zeroOneInfinity ℚ) (fun v =>
        adjustFiltration ρ (flipFirstBlock A.toEquivariantModel l q l₁ l₂ v)) (0, 1)) ≤
      √(9 / 2 * (l ^ 2 * Real.log q)) + 3 * (2 + 2 * (l ^ 2 * Real.log q) / ρ) := by
  let P : Nat.Primes := ⟨2, Nat.prime_two⟩
  have red := norm_gluedFiber_le_charP hA (y := fun v => adjustFiltration ρ (flipFirstBlock A.toEquivariantModel l q l₁ l₂ v))
    (fun v => triple_eq_shiftedStep A.toEquivariantModel v ▸ isFiniteBasic_discretize_rvFiltration hA ⟨_,
        triple_dependsOn_support v⟩) (fun v => isIntegerStep_discretize ρ _) P
  simp only [reduceFiltration_discretize, reduce_triple_filtration] at red
  have hMassEstimate := (dist_and_norm_charPGlued_le (A.res P).mass P standardThreePoints_injective (fun v =>
      adjustFiltration ρ (flipFirstBlock (A.res P) l q l₁ l₂ v))
    (flipFirstBlock (A.res P) l q l₁ l₂) (0 : algClosureZMod P)).1.trans
    (Finset.sum_le_card_nsmul _ _ _ fun v _ => dist_approx_triple_le (A.res P) (by omega) h hρ v)
  rw [Finset.card_univ, Fintype.card_fin, nsmul_eq_mul, Nat.cast_ofNat] at hMassEstimate
  have hLeSqrt := Real.le_sqrt_of_sq_le (triple_norm_sq_le_of_odd (K := AlgebraicClosure (ZMod 2))
      (A.res P) l hq ho h (0 : algClosureZMod P))
  exact red.trans ((dist_triangle _ _ 0).trans ((add_le_add hMassEstimate hLeSqrt).trans_eq (add_comm _ _)))

end AuxiliaryTheory.EffectiveMixedShimuraModelForm
