/- Reading edition
Compares Gram pairings before and after independent coordinate shifts to bound a
combination of prime power parameters by distance and entropy errors.
-/

module

public import P.Auxiliary.M.ModularSumTripleFiltrationEstimates
import P.Auxiliary.U.UniformCoordinateZetaGeometry
import P.PrimeCoordinates.S.SignedDigitSplittingAndCancellation

@[expose] public section

open Filter Topology Asymptotics MeasureTheory
open scoped NNReal BigOperators
noncomputable section

namespace AuxiliaryTheory.EffectiveMixedShimuraModelForm
open MetricCone UniformCoordinates

variable {p : ℕ} [Fact p.Prime] [NeZero p] {W : PrimeCoordinates.ResidueClosureModel p} {n : ℕ} {ζ : PrimePowerCombination W n} {κ κ₁ : ℝ} {l : ℝ≥0}
def zetaSumTriple (ζ : PrimePowerCombination W n) (E : Fin 2 → SampleDomain → ZMod (p ^ n)) (v : Fin 3) : W.M.F :=
  ζ (fun _ : Unit => ![E 0, E 0 + E 1, E 1] v) fun q => top n 1 q.2
def weightedPairCombination (ζ : PrimePowerCombination W n) (E : Fin 2 → SampleDomain → ZMod (p ^ n)) : W.M.F := ζ E fun q => top n (![2, 1] q.1) q.2

omit [NeZero p] in
private theorem three_forms_eq_zeta_triple (E : Fin 2 → SampleDomain → ZMod (p ^ n)) :
    zetaSumTriple ζ E = ![zeta ζ (E 0), zeta ζ fun ω => E 0 ω + E 1 ω, zeta ζ (E 1)] := by
  funext v
  fin_cases v <;> rfl
omit [NeZero p] in
private theorem weighted_pair_eq_top_weights (E : Fin 2 → SampleDomain → ZMod (p ^ n)) : weightedPairCombination ζ E = ζ E (effective_height_results n ![2, 1]) := rfl
private theorem weighted_pair_norm_sq (h : PrimePowerCombinationLaws ζ κ κ₁ l) {E : Fin 2 → SampleDomain → ZMod (p ^ n)} (hE : Uniform2 fun ω α => E α ω) :
    MetricCone.norm2 (weightedPairCombination ζ E) ^ 2 = 5 * (n * κ) := by
  rw [← inner_self, weighted_pair_eq_top_weights, gram_zeta_top_weights h hE]
  norm_num

theorem weighted_pair_of_combination_laws (h : PrimePowerCombinationLaws ζ κ κ₁ l) {E : Fin 2 → SampleDomain → ZMod (p ^ n)} (hE : Uniform2 fun ω α => E α ω) :
    let hP := perfectFieldFiltration p (zeroOneInfinity _) (zetaSumTriple ζ E) (0 : AlgebraicClosure (ZMod p))
    dist hP (weightedPairCombination ζ E) ^ 2 ≤ 5 * (n * κ) - MetricCone.norm2 hP ^ 2 := by
  intro hP
  have three := norm_sq_threePoint_le_gram_add W.mass p (zeta ζ (E 0)) (zeta ζ fun ω => E 0 ω + E 1 ω) (zeta ζ (E 1))
  have split : weightedPairCombination ζ E = zeta ζ (E 0) ⊞₂ (zeta ζ (E 0) ⊞₂ zeta ζ (E 1)) := by
    rw [zeta_pair_sum h hE, ← zeta_single_top_weight h hE, ← h.add E _ _ hE, ← block_top_add, weighted_pair_eq_top_weights]
    congr 2
    funext α
    fin_cases α <;> norm_num
  rw [zeta_sum_shear h (nondegenerate_fin_two_iff_pair.1 hE), ← three_forms_eq_zeta_triple] at three
  have pairedRowProduct := inner_box_left_of_compatible hP (zeta ζ (E 0)) (zeta ζ (E 0) ⊞₂ zeta ζ (E 1))
  rw [← split, inner_comm hP (zeta ζ _), inner_comm hP (_ ⊞₂ _)] at pairedRowProduct
  rw [dist_sq_eq_norm_sq_sub_inner, weighted_pair_norm_sq h hE]
  linarith

section FiniteFieldPairings
variable (h : PrimePowerCombinationLaws ζ κ κ₁ l) {E : Fin 2 → SampleDomain → ZMod (p ^ n)} (hE : Uniform2 fun ω α => E α ω)
  {q l₁ l₂ : ℕ} (hq : 2 ≤ q) (hi : Indep (fun ω α => E α ω) (PrimeCoordinates.pair2 (natCoordinate q l₁) (natCoordinate q l₂)))

private def coordinateForms (q l₁ l₂ : ℕ) : Fin 3 → SampleDomain → ℕ := ![natCoordinate q l₁, fun ω => natCoordinate q l₁ ω + natCoordinate q l₂ ω, natCoordinate q l₂]
private theorem coordinateForms_depend_on_pair (v : Fin 3) : PrimeCoordinates.determinedBy (coordinateForms q l₁ l₂ v) (PrimeCoordinates.pair2 (natCoordinate q l₁) (natCoordinate q l₂)) := fun ω ω' e => by
  obtain ⟨e₁, e₂⟩ := Prod.mk.inj e
  fin_cases v <;> simp [coordinateForms, e₁, e₂]
private def shift (E : Fin 2 → SampleDomain → ZMod (p ^ n)) (q l₁ l₂ : ℕ) (α : Fin 2) (ω : SampleDomain) : ZMod (p ^ n) :=
  E α ω + ![(natCoordinate q l₁ ω : ZMod (p ^ n)), natCoordinate q l₂ ω] α

omit [NeZero p] in
include hq hi in
private theorem coordinate_shift_dist_sum_le (z : Fin 3 → W.M.F) :
    ∑ v, dist (z v ⊞₂ component2 W l (coordinateForms q l₁ l₂ v)) (z v ⊞₂ flipFirstBlock W l q l₁ l₂ v) ≤ l * √(Real.log 2) := by
  have loc : Loc fun ω => natCoordinate q l₁ ω + natCoordinate q l₂ ω := hi.2.1.of_determined (coordinateForms_depend_on_pair 1)
  have carry : dist (PrimeCoordinates.partitionValue W fun ω => natCoordinate q l₁ ω + natCoordinate q l₂ ω) (PrimeCoordinates.partitionValue W fun ω => (natCoordinate q l₁ ω + natCoordinate q l₂ ω) % q) ≤
      √(Real.log 2) := by
    refine Real.le_sqrt_of_sq_le ((PrimeCoordinates.dist_sq_partitionElement_of_coarser loc fun _ _ e => congrArg (· % q) e).trans_le (entropy_sub_mod_le_log_two loc ?_))
    intro ω
    linarith [raw_coord_lt hq l₁ ω, raw_coord_lt hq l₂ ω]
  have one := dist_box_eq_of_compatible (z 1) (component2 W l (coordinateForms q l₁ l₂ 1)) (z 1) (flipFirstBlock W l q l₁ l₂ 1)
  rw [dist_self, zero_add] at one
  rw [Fin.sum_univ_three, show flipFirstBlock W l q l₁ l₂ 0 = component2 W l (coordinateForms q l₁ l₂ 0) from rfl,
    show flipFirstBlock W l q l₁ l₂ 2 = component2 W l (coordinateForms q l₁ l₂ 2) from rfl, dist_self, dist_self, zero_add, add_zero]
  exact one.trans ((MetricCone.dist_smul_smul l _ _).trans_le (mul_le_mul_of_nonneg_left carry l.2))

include h hE hi in
private theorem shifted_form_fixed_of_rename {g : finiteRenamingGroup} (hg : ∀ α, rename2 g (E α) = shift E q l₁ l₂ α)
    (hW : rename2 g (PrimeCoordinates.pair2 (natCoordinate q l₁) (natCoordinate q l₂)) = PrimeCoordinates.pair2 (natCoordinate q l₁) (natCoordinate q l₂)) (v : Fin 3) :
    g • (zetaSumTriple ζ E v ⊞₂ component2 W l (coordinateForms q l₁ l₂ v)) = zetaSumTriple ζ E v ⊞₂ component2 W l (coordinateForms q l₁ l₂ v) := by
  obtain ⟨u₀, u₁, -⟩ := PrimeCoordinates.nondegenerate_pair_iff.1 (nondegenerate_fin_two_iff_pair.1 hE)
  have u : ∀ v, Uniform2 (![E 0, E 0 + E 1, E 1] v) := fun v => by
    fin_cases v
    exacts [u₀, (PrimeCoordinates.nondegenerate_pair_iff.1 (nondegenerate_pair_add_left (nondegenerate_fin_two_iff_pair.1 hE))).1, u₁]
  have ind : Indep (![E 0, E 0 + E 1, E 1] v) (coordinateForms q l₁ l₂ v) := hi.mono (fun ω ω' e => by
    fin_cases v <;> simp [congrFun e 0, congrFun e 1]) (coordinateForms_depend_on_pair v)
  have move : rename2 g (![E 0, E 0 + E 1, E 1] v) = fun ω => ![E 0, E 0 + E 1, E 1] v ω + coordinateForms q l₁ l₂ v ω := by
    funext ω
    have h₀ := congrFun (hg 0) ω
    have h₁ := congrFun (hg 1) ω
    simp only [Function.comp_apply, shift] at h₀ h₁
    fin_cases v <;> simp [coordinateForms, h₀, h₁, add_add_add_comm]
  rw [PrimeCoordinates.smul_box2, (shiftedStep_generated_fixed l ind.2.1).2.mono (coordinateForms_depend_on_pair v) g hW]
  exact (congrArg (· ⊞₂ _) ((smul_zeta_eq_zeta_rename h (u v) g).trans (congrArg _ move))).trans (zeta_add_independent_shift h (u v) ind Nat.cast)

omit [Fact p.Prime] in
include hE hi in
private theorem shift_nondegenerate_and_indep : (Uniform2 fun ω α => shift E q l₁ l₂ α ω) ∧
    Indep (fun ω α => shift E q l₁ l₂ α ω) (PrimeCoordinates.pair2 (natCoordinate q l₁) (natCoordinate q l₂)) :=
  hi.shearMatrix hE fun w => Equiv.addRight ![(w.1 : ZMod (p ^ n)), w.2]

include h hE hq hi in
private theorem shifted_pair_dist_le {δ : ℝ}
    (hδ : dist (perfectFieldFiltration p (zeroOneInfinity _) (fun v => zetaSumTriple ζ E v ⊞₂ flipFirstBlock W l q l₁ l₂ v) (0 : AlgebraicClosure (ZMod p)))
      (weightedPairCombination ζ E ⊞₂ scaledPairFiltration W l q l₁ l₂) ≤ δ) :
    dist (weightedPairCombination ζ (shift E q l₁ l₂) ⊞₂ scaledPairFiltration W l q l₁ l₂) (weightedPairCombination ζ E ⊞₂ scaledPairFiltration W l q l₁ l₂) ≤
      2 * δ + 2 * l * √(Real.log 2) := by
  obtain ⟨g, hg, hW⟩ := PrimeCoordinates.exists_renaming_conditional_perm hE hi fun w => Equiv.addRight ![(w.1 : ZMod (p ^ n)), w.2]
  have hg' : ∀ α, rename2 g (E α) = shift E q l₁ l₂ α := fun α => funext fun ω => congrFun (congrFun hg ω) α
  set h₀ := perfectFieldFiltration p (zeroOneInfinity _) (fun v => zetaSumTriple ζ E v ⊞₂ component2 W l (coordinateForms q l₁ l₂ v)) (0 : AlgebraicClosure (ZMod p)) with hh₀
  have fix : g • h₀ = h₀ := by
    rw [hh₀, smul_charPGlued p W g standardThreePoints_injective]
    simp only [shifted_form_fixed_of_rename h hE hi hg' hW]
  have move : g • (weightedPairCombination ζ E ⊞₂ scaledPairFiltration W l q l₁ l₂) = weightedPairCombination ζ (shift E q l₁ l₂) ⊞₂ scaledPairFiltration W l q l₁ l₂ := by
    rw [PrimeCoordinates.smul_box2, scaledPairFiltration, (shiftedStep_generated_fixed _ hi.2.1).2 g hW, weighted_pair_eq_top_weights, h.hEquivariant E _ g hE, funext hg', weighted_pair_eq_top_weights]
  have controlled_approx_of_same_point : dist h₀ (weightedPairCombination ζ E ⊞₂ scaledPairFiltration W l q l₁ l₂) ≤ l * √(Real.log 2) + δ := (dist_triangle _ _ _).trans
    (add_le_add ((dist_and_norm_charPGlued_le W.mass p standardThreePoints_injective _ _ _).1.trans (coordinate_shift_dist_sum_le hq hi _)) hδ)
  have hApproxBound2 : dist h₀ (g • (weightedPairCombination ζ E ⊞₂ scaledPairFiltration W l q l₁ l₂)) = dist h₀ (weightedPairCombination ζ E ⊞₂ scaledPairFiltration W l q l₁ l₂) := by
    rw [← _root_.dist_smul g h₀ (_ ⊞₂ _), fix]
  rw [← move]
  linarith [dist_triangle_left (g • (weightedPairCombination ζ E ⊞₂ scaledPairFiltration W l q l₁ l₂)) (weightedPairCombination ζ E ⊞₂ scaledPairFiltration W l q l₁ l₂) h₀]

include h hE hi in
private theorem gram_first_weighted_pair : MetricCone.pairing2 (zeta ζ (E 0)) (weightedPairCombination ζ E ⊞₂ scaledPairFiltration W l q l₁ l₂) = 2 * (n * κ) := by
  have := gram_add_generated_fixed h hE hi (zero_generated_fixed _) (shiftedStep_generated_fixed (3 / 2 * l) hi.2.1) (effective_height_results n (Pi.single 0 1)) (effective_height_results n ![2, 1])
  rw [box_zero, gram_zeta_top_weights h hE, zeta_single_top_weight h hE] at this
  simpa using! this

include h hE in
private theorem gram_independent_shift_le {Δ : Type} {A : SampleDomain → ZMod (p ^ n)} {Z : SampleDomain → Δ} (hA : Uniform2 A) (hIndep79 : Indep A Z)
    (hi : Indep (fun ω α => E α ω) (PrimeCoordinates.pair2 A Z)) (c : ℝ≥0) :
    MetricCone.pairing2 (zeta ζ fun ω => A ω + E 0 ω) (weightedPairCombination ζ E ⊞₂ component2 W c (PrimeCoordinates.pair2 A Z)) ≤ c * (n * κ₁) := by
  have u₀ : Uniform2 (E 0) := (PrimeCoordinates.nondegenerate_pair_iff.1 (nondegenerate_fin_two_iff_pair.1 hE)).1
  have u : Uniform2 (PrimeCoordinates.pair2 A (E 0)) := PrimeCoordinates.nondegenerate_pair_iff.2
    ⟨hA, u₀, hi.symm.mono (fun _ _ e => congrArg Prod.fst e) fun _ _ e => congrFun e 0⟩
  have hFixPair : PrimeCoordinates.IsGeneratedFixed W (PrimeCoordinates.pair2 A Z) (zeta ζ A) := zeta_generated_fixed_of_determined h hA fun _ _ e => congrArg Prod.fst e
  have fL : PrimeCoordinates.IsGeneratedFixed W (PrimeCoordinates.pair2 A Z) (component2 W c (PrimeCoordinates.pair2 A Z)) := shiftedStep_generated_fixed c hi.2.1
  have distBound2 := dist_box_eq_of_compatible (zeta ζ fun ω => A ω + E 0 ω) (zeta ζ (E 0)) (weightedPairCombination ζ E ⊞₂ component2 W c (PrimeCoordinates.pair2 A Z)) (zeta ζ (E 0))
  rw [dist_self, add_zero, zeta_sum_shear h u, box_comm (zeta ζ A), ← zeta_single_top_weight h hE, weighted_pair_eq_top_weights, add_zeta_generated_fixed h hE hi fL] at distBound2
  have sq := pow_le_pow_left₀ dist_nonneg distBound2 2
  rw [h.prod E _ _ _ _ _ hE hi hFixPair fL, h.add E _ _ hE, box_comm (ζ E _), dist_self_box, dist_sq_eq_norm_sq_sub_inner, dist_sq_eq_norm_sq_sub_inner,
    gram_zeta_pair_step h hA hIndep79, norm_from_zero_zeta_sq h hA, norm_from_zero_zeta_sq h (PrimeCoordinates.nondegenerate_pair_iff.1 (nondegenerate_pair_add_left u)).1,
    ← inner_self (_ ⊞₂ _), gram_add_generated_fixed h hE hi fL fL, inner_self, inner_self] at sq
  rw [weighted_pair_eq_top_weights]
  linarith

include h hE hq hi in
private theorem gram_shifted_first_le (hl : l₁ ≠ l₂) {ε : ℝ} (hε : (p : ℝ) ^ n ≤ ε * q) (hε' : ε ≤ 1 / 2) :
    MetricCone.pairing2 (zeta ζ (shift E q l₁ l₂ 0)) (weightedPairCombination ζ E ⊞₂ scaledPairFiltration W l q l₁ l₂) ≤ 3 / 2 * l * (n * κ₁) +
      30 * l * √(Real.binEntropy ε + 3 * ε * Real.log q) * (√(n * κ) + l * √(Real.log q)) := by
  have q0 : (0 : ℝ) < q := by positivity
  have hN : ((p ^ n : ℕ) : ℝ) ≤ q := by push_cast; linarith [mul_le_mul_of_nonneg_right hε' q0.le]
  have hLogNonneg48 : 0 ≤ Real.log q := Real.log_natCast_nonneg q
  obtain ⟨Y, hYPowMulLe, hA, hIndep79, hY, controlled_approx_of_same_point⟩ := exists_nearby_uniform_residue (N := p ^ n) hq hl (by exact_mod_cast hN) hi
  replace controlled_approx_of_same_point := controlled_approx_of_same_point.trans ((div_le_iff₀ q0).2 ((Nat.cast_pow p n).trans_le hε))
  set η := √(Real.binEntropy ε + 3 * ε * Real.log q)
  have conditionalEntropy_le_error_bound : ∀ {H π a : ℝ}, H ≤ Real.binEntropy π + π * a → 0 ≤ π → π ≤ ε → 0 ≤ a → a ≤ 3 * Real.log q →
      √H ≤ η := fun hH h0 hπ ha ha' =>
    Real.sqrt_le_sqrt (hH.trans ((bin_entropy_add_mul_mono h0 hπ hε' ha ha').trans_eq (by ring)))
  have back : PrimeCoordinates.determinedBy (PrimeCoordinates.pair2 Y (natCoordinate q l₂))
      (PrimeCoordinates.pair2 (fun ω => (Y ω : ZMod (p ^ n))) (PrimeCoordinates.pair2 (fun ω => Y ω / p ^ n) (natCoordinate q l₂))) := fun ω ω' e => by
    simp only [PrimeCoordinates.pair2, Prod.mk.injEq, ZMod.natCast_eq_natCast_iff'] at e ⊢
    exact ⟨by rw [← Nat.div_add_mod (Y ω) (p ^ n), e.1, e.2.1, Nat.div_add_mod], e.2.2⟩
  have hDet5 : PrimeCoordinates.determinedBy (PrimeCoordinates.pair2 (fun ω => (Y ω : ZMod (p ^ n))) (PrimeCoordinates.pair2 (fun ω => Y ω / p ^ n) (natCoordinate q l₂)))
      (PrimeCoordinates.pair2 Y (natCoordinate q l₂)) := fun ω ω' e => by
    simp only [PrimeCoordinates.pair2, Prod.mk.injEq] at e ⊢
    simp only [e.1, e.2, and_self]
  have exact := gram_independent_shift_le h hE hA hIndep79 (hY.mono (fun _ _ e => e) hDet5) (3 / 2 * l)
  rw [show component2 W _ _ = component2 W _ (PrimeCoordinates.pair2 Y (natCoordinate q l₂)) from congrArg (_ • ·) (PrimeCoordinates.partitionElement_eq_of_refines hDet5 back)] at exact
  have hSndNondegenerate : Uniform2 (shift E q l₁ l₂ 0) := (PrimeCoordinates.nondegenerate_pair_iff.1 (nondegenerate_fin_two_iff_pair.1 (shift_nondegenerate_and_indep hE hi).1)).1
  have hNondegenerateSum : Uniform2 fun ω => (Y ω : ZMod (p ^ n)) + E 0 ω := (PrimeCoordinates.nondegenerate_pair_iff.1 (nondegenerate_pair_add_left (PrimeCoordinates.nondegenerate_pair_iff.2
    ⟨hA, (PrimeCoordinates.nondegenerate_pair_iff.1 (nondegenerate_fin_two_iff_pair.1 hE)).1, hY.symm.mono (fun _ _ e => congrArg Prod.fst (hDet5 _ _ e))
      fun _ _ e => congrFun e 0⟩))).1
  have hxBound3 : dist (zeta ζ (shift E q l₁ l₂ 0)) (zeta ζ fun ω => (Y ω : ZMod (p ^ n)) + E 0 ω) ≤ 4 * l * η := by
    refine (dist_zeta_le_entropy h hSndNondegenerate hNondegenerateSum).trans (mul_le_mul_of_nonneg_left (conditionalEntropy_le_error_bound
      (PrimeCoordinates.entropy_le_fano_const ((hSndNondegenerate.1.pair2 hNondegenerateSum.1).comp fun x => x.1 - x.2) 0) (prob_nonneg _)
      ((prob_mono fun ω hω e => hω ?_).trans controlled_approx_of_same_point) (Real.log_natCast_nonneg _) ?_) (by positivity))
    · rw [ZMod.card]
      linarith [Real.log_le_log (by exact_mod_cast NeZero.pos (p ^ n)) hN]
    · simp [shift, e, add_comm]
  have unmatched_card_bound_of_mixing : ∀ {Z : SampleDomain → ℕ}, (∀ ω, Z ω < q) → (Set.range (PrimeCoordinates.pair2 Z (natCoordinate q l₂))).ncard ≤ q ^ 2 := fun hDataZ => by
    refine (Set.ncard_le_ncard (t := ↑(Finset.range q ×ˢ Finset.range q)) ?_).trans_eq (by simp [sq])
    rintro _ ⟨ω, rfl⟩
    simp [hDataZ ω, raw_coord_lt hq]
  have log_sq_le_rpow3 : Real.log (q ^ 2 : ℕ) ≤ 3 * Real.log q := by
    rw [Nat.cast_pow, Real.log_pow]
    push_cast
    linarith
  have logDetDefect : dist (scaledPairFiltration W l q l₁ l₂) (component2 W (3 / 2 * l) (PrimeCoordinates.pair2 Y (natCoordinate q l₂))) ≤ 3 * l * η := by
    have h₁ := conditionalEntropy_le_error_bound (PrimeCoordinates.entropy_pair_sub_le_fano hi.2.1 hY.2.1 (unmatched_card_bound_of_mixing (raw_coord_lt hq l₁))) (prob_nonneg _)
      ((prob_mono fun ω hω e => hω (Prod.ext e rfl)).trans controlled_approx_of_same_point) (Real.log_natCast_nonneg _) log_sq_le_rpow3
    have h₂ := conditionalEntropy_le_error_bound (PrimeCoordinates.entropy_pair_sub_le_fano hY.2.1 hi.2.1 (unmatched_card_bound_of_mixing hYPowMulLe)) (prob_nonneg _)
      ((prob_mono fun ω hω e => hω (Prod.ext e.symm rfl)).trans controlled_approx_of_same_point) (Real.log_natCast_nonneg _) log_sq_le_rpow3
    have swap := PrimeCoordinates.entropy_le_of_measurable (hY.2.1.pair2 hi.2.1) (Z' := PrimeCoordinates.pair2 (PrimeCoordinates.pair2 (natCoordinate q l₁) (natCoordinate q l₂)) (PrimeCoordinates.pair2 Y (natCoordinate q l₂)))
      fun _ _ e => congrArg Prod.swap e
    replace h₂ := (Real.sqrt_le_sqrt (sub_le_sub_right swap _)).trans h₂
    refine (dist_rvFiltration_le W _ hi.2.1 hY.2.1).trans
      ((mul_le_mul_of_nonneg_left (add_le_add h₁ h₂) (NNReal.coe_nonneg _)).trans_eq ?_)
    push_cast
    ring
  have hNormBound : MetricCone.norm2 (weightedPairCombination ζ E ⊞₂ scaledPairFiltration W l q l₁ l₂) ≤ 3 * (√(n * κ) + l * √(Real.log q)) := by
    have hNKappaNonneg : 0 ≤ n * κ := norm_from_zero_zeta_sq h hSndNondegenerate ▸ sq_nonneg _
    have h₁ : MetricCone.norm2 (weightedPairCombination ζ E) ≤ 3 * √(n * κ) := abs_le_of_sq_le_sq' (by
      rw [weighted_pair_norm_sq h hE, mul_pow, Real.sq_sqrt hNKappaNonneg]; linarith) (by positivity) |>.2
    have h₂ : MetricCone.norm2 (scaledPairFiltration W l q l₁ l₂) ≤ 3 * (l * √(Real.log q)) := abs_le_of_sq_le_sq' (by
      rw [(triple_pair_norms_and_gram W l hq hl).1, mul_pow, mul_pow, Real.sq_sqrt hLogNonneg48]
      linarith [mul_nonneg (sq_nonneg (l : ℝ)) hLogNonneg48]) (by positivity) |>.2
    have h₃ := dist_box_eq_of_compatible (weightedPairCombination ζ E) (scaledPairFiltration W l q l₁ l₂) 0 0
    rw [box_zero] at h₃
    exact h₃.trans ((add_le_add h₁ h₂).trans_eq (by ring))
  have c₁ := inner_sub_le_norm_mul_dist (weightedPairCombination ζ E ⊞₂ scaledPairFiltration W l q l₁ l₂) (zeta ζ (shift E q l₁ l₂ 0))
    (zeta ζ fun ω => (Y ω : ZMod (p ^ n)) + E 0 ω)
  have c₂ := inner_sub_le_norm_mul_dist (zeta ζ fun ω => (Y ω : ZMod (p ^ n)) + E 0 ω) (weightedPairCombination ζ E ⊞₂ scaledPairFiltration W l q l₁ l₂)
    (weightedPairCombination ζ E ⊞₂ component2 W (3 / 2 * l) (PrimeCoordinates.pair2 Y (natCoordinate q l₂)))
  have dp := dist_box_eq_of_compatible (weightedPairCombination ζ E) (scaledPairFiltration W l q l₁ l₂) (weightedPairCombination ζ E) (component2 W (3 / 2 * l) (PrimeCoordinates.pair2 Y (natCoordinate q l₂)))
  rw [dist_self, zero_add] at dp
  rw [inner_comm (_ ⊞₂ _), inner_comm (_ ⊞₂ _)] at c₁
  rw [norm_zeta_eq_sqrt h hNondegenerateSum] at c₂
  replace c₁ := c₁.trans (mul_le_mul hNormBound hxBound3 dist_nonneg (by positivity))
  replace c₂ := c₂.trans (mul_le_mul_of_nonneg_left (dp.trans logDetDefect) (Real.sqrt_nonneg _))
  have pos₁ : 0 ≤ l * η * √(n * κ) := by positivity
  have pos₂ : 0 ≤ l * η * (l * √(Real.log q)) := by positivity
  push_cast at exact
  linarith

end FiniteFieldPairings

theorem prime_power_shift_inequality (h : PrimePowerCombinationLaws ζ κ κ₁ l) {E : Fin 2 → SampleDomain → ZMod (p ^ n)} (hE : Uniform2 fun ω α => E α ω)
    {q l₁ l₂ : ℕ} (hq : 2 ≤ q) (hl : l₁ ≠ l₂) (hi : Indep (fun ω α => E α ω) (PrimeCoordinates.pair2 (natCoordinate q l₁) (natCoordinate q l₂)))
    {ε δ : ℝ} (hε : (p : ℝ) ^ n ≤ ε * q) (hε' : ε ≤ 1 / 2)
    (hδ : dist (perfectFieldFiltration p (zeroOneInfinity _) (fun v => zetaSumTriple ζ E v ⊞₂ flipFirstBlock W l q l₁ l₂ v) (0 : AlgebraicClosure (ZMod p)))
      (weightedPairCombination ζ E ⊞₂ scaledPairFiltration W l q l₁ l₂) ≤ δ) :
    2 * (n * κ) - 3 / 2 * l * (n * κ₁) ≤ √(n * κ) * (2 * δ + 2 * l * √(Real.log 2)) +
      30 * l * √(Real.binEntropy ε + 3 * ε * Real.log q) * (√(n * κ) + l * √(Real.log q)) := by
  obtain ⟨hEPrime, hi'⟩ := shift_nondegenerate_and_indep hE hi
  have distBound2 := inner_sub_le_norm_mul_dist (zeta ζ (shift E q l₁ l₂ 0)) (weightedPairCombination ζ (shift E q l₁ l₂) ⊞₂ scaledPairFiltration W l q l₁ l₂)
    (weightedPairCombination ζ E ⊞₂ scaledPairFiltration W l q l₁ l₂)
  rw [gram_first_weighted_pair h hEPrime hi', norm_zeta_eq_sqrt h (PrimeCoordinates.nondegenerate_pair_iff.1 (nondegenerate_fin_two_iff_pair.1 hEPrime)).1] at distBound2
  linarith [gram_shifted_first_le h hE hq hi hl hε hε',
    mul_le_mul_of_nonneg_left (shifted_pair_dist_le h hE hq hi hδ) (Real.sqrt_nonneg (n * κ))]

end AuxiliaryTheory.EffectiveMixedShimuraModelForm
