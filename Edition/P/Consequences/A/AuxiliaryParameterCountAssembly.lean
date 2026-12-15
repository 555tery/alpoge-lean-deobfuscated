/- Reading edition
Combines quotient size bounds, growth properties and degree compatibility estimates for
the basis and its derivatives to bound the total count of auxiliary parameters and
exceptional points in terms of iterated growth functions.
-/

module
public import P.Consequences.P.ParameterBoundsForDerivationEstimates

@[expose] public section

noncomputable section
namespace ArithmeticResults.Curves2.QuotientSizeBounds
open NumberField Module Polynomial IntermediateField ArithmeticCore.V ArithmeticCore.V.Vojta StatementData
    ArithmeticResults.RelativeHeightBounds ArithmeticResults.Curves2 Finset

set_option maxHeartbeats 2000000 in
open Classical in
theorem auxiliary_parameter_count_bound (hbl : GrowthClosureProperties) (hQuot3 : PolynomialBoundProperties)
    (hgEq : EvaluationRatioDerivativeProperties) {G G' : ℕ → ℕ}
    (hIndexJ : IteratedLift 1 G G') (hrep : FunctionArithmeticAndValueBounds G) {F K : Type} [Field F]
        [NumberField F] [Field K] [Algebra F K]
    {𝓑 : IntegralBasisData F K} {P₀ : F[X][X]} {y : K} {g k : ℕ} {H₀ H : ℝ} {M : Type} [Fintype M] [DecidableEq M]
    (P : IndependentCurveCopies 𝓑.D (𝓑.Index2 ⊕ M)) (j : 𝓑.Index2 ↪ M) (o : M) (a₀ a₁ : 𝓑.Index2) (hAtomCount2 :
        BoundedSmoothModel 𝓑 P₀ y g H₀)
    (hIterAux3 : H₀ ≤ H) (hM : Fintype.card M ≤ g) (ho : o ∉ Set.range j) (ha : a₀ ≠ a₁) (hg2 : 2 ≤ g)
    (hInitialHeightNonneg : 0 ≤ H₀) (hH : 0 ≤ H) (hgLe : g ≤ G^[99] g)
    {n₁ : ℕ} {Φ₁ : Fin n₁ → K} {offData : Finset P.L} {B₁ : Set (points2 F K)} (hn₁ : n₁ + offData.card ≤ G^[99] g)
    (hΦ₁ : ∀ f, DegreeCompatible F 𝓑.t y (G^[99] g) (G^[99] g * (1 + H₀)) (Φ₁ f))
    (hCurveMem : ∀ u ∈ offData, u ≠ 0 ∧ QuotOfSize2 (G^[99] g) (fun p : M × Fin n₁ => P.x (.inr p.1) (Φ₁ p.2)) u)
    (hB₁ : B₁.encard ≤ G^[99] g)
    {n₂ : ℕ} {Φ₂ : Fin n₂ → K} {Λ : Finset K} {rightIndices : Finset P.L} {Sc : Finset F} {N : ℕ}
    {B₂ : Set (points2 F K)} (hn₂ : n₂ + rightIndices.card ≤ G^[99] (g + k))
    (hΦ₂ : ∀ f, DegreeCompatible F 𝓑.t y (G^[99] (g + k)) (G^[99] (g + k) * (1 + H)) (Φ₂ f)) (hLambdaCont : Λ.card ≤ G^[99] g)
    (hLambdaMem3 : ∀ u ∈ rightIndices, u ≠ 0 ∧ QuotOfSize2 (G^[99] (g + k)) (fun p : M × Fin n₂ => P.x (.inr p.1) (Φ₂ p.2)) u)
    (hScCard : Sc.card ≤ G^[99] g) (hScSpec : ∀ s ∈ Sc, s ≠ 0 ∧ ht s ≤ G^[99] g * (1 + H)) (hNBound : 0 < N)
    (hN : N ≤ 2 ^ G^[99] (g + k)) (hB₂ : B₂.encard ≤ G^[99] g)
    {candidates : Finset K} {S₀ : Finset F} {B₃ : Set (points2 F K)} (hCandCard : candidates.card + S₀.card ≤ G^[99] g)
    (hCandidatesMem : ∀ u ∈ candidates, 𝓑.D u ≠ 0 ∧ DegreeCompatible F 𝓑.t y (G^[99] g) (G^[99] g * (1 + H₀)) u)
    (hSZero : ∀ s ∈ S₀, s ≠ 0 ∧ ht s ≤ G^[99] g * (1 + H₀)) (hBoundG : B₃.encard ≤ G^[99] g)
    {coverSet : Finset K} {IsIrreducibleClosed : Finset F} (hCoverCard3 : coverSet.card + IsIrreducibleClosed.card ≤ G g)
    (hDerivCompat4 : ∀ u ∈ coverSet, 𝓑.D u ≠ 0 ∧ DegreeCompatible F 𝓑.t y (G g) (G g * (1 + H₀)) u)
    (hSApply : ∀ c ∈ IsIrreducibleClosed, c ≠ 0 ∧ ht c ≤ G g * (1 + H₀))
    {exceptSet : K → Set (points2 F K)} (hBAux9 : ∀ f ∈ Λ, (exceptSet f).encard ≤ G (G^[99] g))
    {Ξ targetFiltration : M → Finset P.L} (hT : Basic2 (P.pd ∘ Sum.inr) Ξ) (hT' : Basic2 (P.pd ∘ Sum.inr) targetFiltration)
    (hdiff : ∀ i l, l ≠ i → P.x (.inr i) 𝓑.t - P.x (.inr l) 𝓑.t ∈ Ξ i ∪ targetFiltration i)
    (otherObjective Ψ : Finset K) (hTransform2 : otherObjective = (candidates ∪ insert 𝓑.t coverSet) ∪
        (candidates ∪ insert 𝓑.t coverSet).image 𝓑.D)
    (hΨ : Ψ = (Finset.univ.image 𝓑.s ∪ Finset.univ.image fun a => 𝓑.D (𝓑.s a)) ∪ otherObjective)
    (Φ : Fin (n₁ + n₂ + Ψ.card) → K) (hPhiSpec2 : ∀ f, Φ (Fin.castAdd Ψ.card (Fin.castAdd n₂ f)) = Φ₁ f)
    (hPhiMap4 : ∀ f, Φ (Fin.castAdd Ψ.card (Fin.natAdd n₁ f)) = Φ₂ f)
    (hPhiNatAdd : ∀ f (hf : f ∈ Ψ), Φ (Fin.natAdd (n₁ + n₂) (Ψ.equivFin ⟨f, hf⟩)) = f)
    (hFourLePhi : ∀ f, Φ (Fin.natAdd (n₁ + n₂) f) = (Ψ.equivFin.symm f : K))
    (U 𝒰 : Finset P.L) (S : Finset F) (B : Set (points2 F K))
    (hU : U = ((Finset.univ ×ˢ otherObjective).image fun p : M × K => P.x (.inr p.1) p.2) ∪
      ((Finset.univ.filter fun p : M × M => p.1 ≠ p.2).image fun p =>
        P.x (.inr p.1) 𝓑.t - P.x (.inr p.2) 𝓑.t) ∪ {1, (Matrix.of fun b c => mul_vec_eq_of_cm_fixed_torsion P (.inr (j c)) b).det} ∪
      ((Finset.univ.filter fun i => i ∉ insert o (Set.range j)).image fun i => ratio_const_of_sq_eq P j o a₀ a₁ i) ∪
      ((Finset.univ.filter fun i => i ∉ insert o (Set.range j)).image fun i =>
        P.pd (.inr i) (ratio_const_of_sq_eq P j o a₀ a₁ i)) ∪
      ((Finset.univ.filter fun i => i ∉ insert o (Set.range j)).image fun i => normalizedFactor2 P j o a₀ a₁ i) ∪
      ((Finset.univ ×ˢ Finset.univ.filter fun i => i ∉ Set.range j).image fun p : 𝓑.Index2 × M =>
        normalizedEvaluation P j p.1 p.2))
    (h𝒰 : 𝒰 = offData ∪ rightIndices ∪ U) (hS : S = Sc ∪ IsIrreducibleClosed ∪ S₀ ∪ {(N : F)})
    (hB : B = B₁ ∪ B₂ ∪ B₃ ∪ ⋃ f ∈ Λ, exceptSet f) :
    n₁ + n₂ + Ψ.card + 𝒰.card + S.card ≤ G' (g + k) ∧
      (∀ f, DegreeCompatible F 𝓑.t y (G' (g + k)) (G' (g + k) * (1 + H)) (Φ f)) ∧
      (∀ u ∈ 𝒰, u ≠ 0 ∧ QuotOfSize2 (G' (g + k)) (fun p : M × Fin (n₁ + n₂ + Ψ.card) => P.x (.inr p.1) (Φ p.2)) u) ∧
      (∀ c ∈ S, c ≠ 0 ∧ ht c ≤ G' (g + k) * (1 + H)) ∧ B.encard ≤ G' g := by
  set auxSet : Finset K := insert 𝓑.t coverSet with hAuxSet
  set dt : P.L := (Matrix.of fun b c => mul_vec_eq_of_cm_fixed_torsion P (.inr (j c)) b).det with hdt
  have hDNeZero4 : ∀ u ∈ auxSet, 𝓑.D u ≠ 0 := fun u hu => by
    rcases Finset.mem_insert.1 hu with rfl | hu
    · rw [𝓑.hTrans4]; exact one_ne_zero
    · exact (hDerivCompat4 u hu).1
  obtain ⟨hTi, hIterLe13, hIterLeShift, hgAux5, hIterPos3, h2g, hTTen, hGrowthAux17⟩ := iterate_growth_bounds hbl hIndexJ g k
  obtain ⟨hlt, -, -, -, hBounded2, -⟩ := hbl G hIndexJ.1
  have hGLeIter2 : G g ≤ G^[110] g := hIterLe13 1 (by norm_num) g le_rfl
  have hGGLeIter : G (G g) ≤ G^[110] g := hIterLe13 2 (by norm_num) g le_rfl
  have hShortIterLe : G^[99] g ≤ G^[110] g := hIterLe13 99 (by norm_num) g le_rfl
  have hGShortIterLe : G (G^[99] g) ≤ G^[110] g := by
    have := hIterLe13 100 (by norm_num) g le_rfl
    rwa [Function.iterate_succ_apply'] at this
  have hShortIterSumLe : G^[99] (g + k) ≤ G^[110] (g + k) := hTi 99 (by norm_num) (g + k) le_rfl
  have hgSuccLeIter : g + 1 ≤ G^[110] g := by omega
  have hT1 : 1 ≤ G^[110] (g + k) := by omega
  have hOneLeIter : 1 ≤ G^[110] g := by omega
  have hTBound : N ≤ G^[110] (g + k) := by
    have h2 : 2 ^ G^[99] (g + k) ≤ G^[99 + 1] (g + k) := (hBounded2 99 (g + k) _ _ le_rfl le_rfl).2.2.2.1
    exact hN.trans (h2.trans (hTi 100 (by norm_num) (g + k) le_rfl))
  have hIndexCardLe2 : Fintype.card 𝓑.Index2 ≤ g := hAtomCount2.card_le
  have hMg : Fintype.card M ≤ g := hM
  have hgLtTwoPow : g < 2 ^ g := by
    exact Nat.lt_two_pow_self
  have hIndexBound20 : Fintype.card 𝓑.Index2 + 10 ≤ G^[110] (g + k) := by
    have h1 : 1 ≤ 2 ^ g := Nat.one_le_two_pow
    omega
  have hUpperBound : G^[110] (g + k) ^ 2 ≤ G^[110] (g + k) ^ 10 := Nat.pow_le_pow_right hT1 (by norm_num)
  have hLeSq : G^[110] (g + k) ≤ G^[110] (g + k) ^ 2 := Nat.le_self_pow (by norm_num) _
  have hSqLeTenth : G^[110] g ^ 2 ≤ G^[110] g ^ 10 := Nat.pow_le_pow_right hOneLeIter (by norm_num)
  have hTwoSqLeGPrime : 2 * G^[110] (g + k) ^ 2 ≤ G' (g + k) := by linarith
  have hLeGrowth : G^[110] (g + k) ≤ G' (g + k) := by linarith
  have hQuotSizeLe : quotSizeBound (Fintype.card 𝓑.Index2) ≤ G' (g + k) := by
    have := Nat.pow_le_pow_left hIndexBound20 10
    unfold quotSizeBound
    linarith
  have hTRpow : (1 : ℝ) ≤ G^[110] (g + k) := by exact_mod_cast hT1
  have hGSpec16 : ((G g : ℕ) : ℝ) ≤ G^[110] (g + k) := by exact_mod_cast hGLeIter2.trans hIterLeShift
  have hGGLeReal : ((G (G g) : ℕ) : ℝ) ≤ G^[110] (g + k) := by exact_mod_cast hGGLeIter.trans hIterLeShift
  have hShortIterLeReal : ((G^[99] g : ℕ) : ℝ) ≤ G^[110] (g + k) := by exact_mod_cast hShortIterLe.trans hIterLeShift
  have hGShortIterLeReal : ((G (G^[99] g) : ℕ) : ℝ) ≤ G^[110] (g + k) := by exact_mod_cast hGShortIterLe.trans hIterLeShift
  have hShortIterSumLeReal : ((G^[99] (g + k) : ℕ) : ℝ) ≤ G^[110] (g + k) := by exact_mod_cast hShortIterSumLe
  have hgLeG : g ≤ G g := (hlt g).le
  have hGOne : (1 : ℝ) ≤ G g := by exact_mod_cast (show 1 ≤ G g by have := hlt g; omega)
  have hOneLeShortIter : (1 : ℝ) ≤ G^[99] g := by exact_mod_cast (show 1 ≤ G^[99] g by omega)
  have hHeightLeG2 : H₀ ≤ G g * (1 + H₀) := by nlinarith
  have hHeightLeShortIter : H₀ ≤ G^[99] g * (1 + H₀) := by nlinarith
  have hForms := degree_compatible_coord_basis_and_deriv hrep hlt hAtomCount2 hg2
  have hPsiDegreeCompatible : ∀ f ∈ Ψ, DegreeCompatible F 𝓑.t y (G' (g + k)) (G' (g + k) * (1 + H)) f := by
    intro f hf
    have up : ∀ {a : ℕ} {b : ℝ}, DegreeCompatible F 𝓑.t y a b f → a ≤ G^[110] (g + k) →
        b ≤ G^[110] (g + k) * (1 + G^[110] (g + k) * (1 + H)) →
          DegreeCompatible F 𝓑.t y (G' (g + k)) (G' (g + k) * (1 + H)) f :=
      fun h ha hb => degree_compatible_of_bounds h ha hb hTwoSqLeGPrime hH
    simp only [hΨ, hTransform2, Finset.mem_union, Finset.mem_image, Finset.mem_univ, true_and] at hf
    rcases hf with (⟨a, rfl⟩ | ⟨a, rfl⟩) | ((hu | hu) | ⟨u, hu, rfl⟩)
    · exact up (hForms.2 a).1 (hGLeIter2.trans hIterLeShift)
        (affine_bound_le_nested (by positivity) hGSpec16 hTRpow hInitialHeightNonneg hIterAux3)
    · exact up (hForms.2 a).2 (hGGLeIter.trans hIterLeShift)
        (nested_affine_bound (by positivity) hGGLeReal (by positivity) hGSpec16 hInitialHeightNonneg hIterAux3)
    · exact up (hCandidatesMem f hu).2 (hShortIterLe.trans hIterLeShift)
        (affine_bound_le_nested (by positivity) hShortIterLeReal hTRpow hInitialHeightNonneg hIterAux3)
    · rcases Finset.mem_insert.1 hu with rfl | hu
      · exact up hForms.1 (by omega)
          (le_trans (by linarith) (affine_bound_le_nested zero_le_one hTRpow hTRpow hInitialHeightNonneg hIterAux3))
      · exact up (hDerivCompat4 f hu).2 (hGLeIter2.trans hIterLeShift)
          (affine_bound_le_nested (by positivity) hGSpec16 hTRpow hInitialHeightNonneg hIterAux3)
    · rcases hu with hu | hu
      · exact up (derivative_compatible_and_value_bound hrep hAtomCount2 hgLe hHeightLeShortIter
          (hCandidatesMem u hu).2).1 (hGShortIterLe.trans hIterLeShift)
          (nested_affine_bound (by positivity) hGShortIterLeReal (by positivity) hShortIterLeReal hInitialHeightNonneg hIterAux3)
      · rcases Finset.mem_insert.1 hu with rfl | hu
        · exact up (derivative_compatible_and_value_bound hrep hAtomCount2 le_rfl le_rfl hForms.1).1 (hGLeIter2.trans hIterLeShift)
            (affine_bound_le_nested (by positivity) hGSpec16 hTRpow hInitialHeightNonneg hIterAux3)
        · exact up (derivative_compatible_and_value_bound hrep hAtomCount2 hgLeG hHeightLeG2 (hDerivCompat4 u hu).2).1
            (hGGLeIter.trans hIterLeShift)
            (nested_affine_bound (by positivity) hGGLeReal (by positivity) hGSpec16 hInitialHeightNonneg hIterAux3)
  have hSMem6 : ∀ b, 𝓑.s b ∈ Ψ := fun b => by
    rw [hΨ]
    exact Finset.mem_union_left _ (Finset.mem_union_left _ (Finset.mem_image_of_mem _ (Finset.mem_univ b)))
  have hDsMemPsi : ∀ b, 𝓑.D (𝓑.s b) ∈ Ψ := fun b => by
    rw [hΨ]
    exact Finset.mem_union_left _ (Finset.mem_union_right _
      (Finset.mem_image_of_mem (fun a => 𝓑.D (𝓑.s a)) (Finset.mem_univ b)))
  have hAuxSubPsi : ∀ f ∈ otherObjective, f ∈ Ψ := fun f hf => by
    rw [hΨ]
    exact Finset.mem_union_right _ hf
  have htMemPsi : 𝓑.t ∈ Ψ := hAuxSubPsi _ (by
    rw [hTransform2]
    exact Finset.mem_union_left _ (Finset.mem_union_right _ (Finset.mem_insert_self _ _)))
  have hEvalNeZero23 : ∀ f ∈ otherObjective, f ≠ 0 := by
    intro f hf
    rw [hTransform2] at hf
    rcases Finset.mem_union.1 hf with hf | hf
    · intro h0
      rcases Finset.mem_union.1 hf with hf | hf
      · exact (hCandidatesMem f hf).1 (by rw [h0, map_zero])
      · exact hDNeZero4 f hf (by rw [h0, map_zero])
    · obtain ⟨u, hu, rfl⟩ := Finset.mem_image.1 hf
      rcases Finset.mem_union.1 hu with hu | hu
      · exact (hCandidatesMem u hu).1
      · exact hDNeZero4 u hu
  have hq : ∀ {u : P.L}, QuotOfSize2 2 (fun p : M × Fin (n₁ + n₂ + Ψ.card) => P.x (.inr p.1) (Φ p.2)) u →
      QuotOfSize2 (G' (g + k)) (fun p : M × Fin (n₁ + n₂ + Ψ.card) => P.x (.inr p.1) (Φ p.2)) u :=
    fun h => quot_of_size_mono hQuot3 (by omega) _ h
  have hPsiQuotSize : ∀ i f (hf : f ∈ Ψ),
      QuotOfSize2 2 (fun p : M × Fin (n₁ + n₂ + Ψ.card) => P.x (.inr p.1) (Φ p.2)) (P.x (.inr i) f) := by
    intro i f hf
    have h := (quot_of_size_basic hQuot3 (fun p : M × Fin (n₁ + n₂ + Ψ.card) => P.x (.inr p.1) (Φ p.2))
      (i, Fin.natAdd (n₁ + n₂) (Ψ.equivFin ⟨f, hf⟩)) (i, Fin.natAdd (n₁ + n₂) (Ψ.equivFin ⟨f, hf⟩))).1
    simp only [hPhiNatAdd] at h
    exact h
  have hqt : ∀ i l, QuotOfSize2 2 (fun p : M × Fin (n₁ + n₂ + Ψ.card) => P.x (.inr p.1) (Φ p.2))
      (P.x (.inr i) 𝓑.t - P.x (.inr l) 𝓑.t) := by
    intro i l
    have h := (quot_of_size_basic hQuot3 (fun p : M × Fin (n₁ + n₂ + Ψ.card) => P.x (.inr p.1) (Φ p.2))
      (i, Fin.natAdd (n₁ + n₂) (Ψ.equivFin ⟨_, htMemPsi⟩)) (l, Fin.natAdd (n₁ + n₂) (Ψ.equivFin ⟨_, htMemPsi⟩))).2.1
    simp only [hPhiNatAdd] at h
    exact h
  have hGrowthBound8 := hgEq F K hAtomCount2.saturated_of_lift_base 𝓑 M P j
  have hDt2 : dt ≠ 0 := by
    intro h0
    have hinv : (Matrix.of fun b c => mul_vec_eq_of_cm_fixed_torsion P (.inr (j c)) b)⁻¹ = 0 :=
      Matrix.nonsing_inv_apply_not_isUnit _
        (by rw [show (Matrix.of fun b c => mul_vec_eq_of_cm_fixed_torsion P (.inr (j c)) b).det = 0 from h0]; exact not_isUnit_zero)
    apply hGrowthBound8.1 a₀ o ho
    simp only [normalizedEvaluation, inverseEvaluationEntry, hinv, Matrix.zero_apply, zero_mul, Finset.sum_const_zero]
  have hRelation25 := residue_ratio_quot_of_size hQuot3 P j o a₀ a₁ Φ
    (fun b => Fin.natAdd (n₁ + n₂) (Ψ.equivFin ⟨_, hSMem6 b⟩))
    (fun b => Fin.natAdd (n₁ + n₂) (Ψ.equivFin ⟨_, hDsMemPsi b⟩)) (fun b => hPhiNatAdd _ _) (fun b => hPhiNatAdd _ _) ho hDt2
    hGrowthBound8.1
  have hnr : ∀ i, i ∉ insert o (Set.range j) → i ∉ Set.range j := fun i hi h => hi (Set.mem_insert_of_mem _ h)
  refine ⟨?_, ?_, ?_, ?_, ?_⟩
  ·
    have hAuxSetCard : auxSet.card ≤ coverSet.card + 1 := Finset.card_insert_le _ _
    have hAuxMapCard : otherObjective.card ≤ 2 * (candidates.card + auxSet.card) := by
      rw [hTransform2]
      have h1 := Finset.card_union_le candidates auxSet
      have h2 : ((candidates ∪ auxSet).image 𝓑.D).card ≤ (candidates ∪ auxSet).card := Finset.card_image_le
      have h3 := Finset.card_union_le (candidates ∪ auxSet) ((candidates ∪ auxSet).image 𝓑.D)
      omega
    have hPsiSpec15 : Ψ.card ≤ 2 * Fintype.card 𝓑.Index2 + otherObjective.card := by
      rw [hΨ]
      have h1 : (Finset.univ.image 𝓑.s).card ≤ Fintype.card 𝓑.Index2 :=
        Finset.card_image_le.trans (by rw [Finset.card_univ])
      have h2 : (Finset.univ.image fun a => 𝓑.D (𝓑.s a)).card ≤ Fintype.card 𝓑.Index2 :=
        Finset.card_image_le.trans (by rw [Finset.card_univ])
      have h3 := Finset.card_union_le (Finset.univ.image 𝓑.s) (Finset.univ.image fun a => 𝓑.D (𝓑.s a))
      have h4 := Finset.card_union_le (Finset.univ.image 𝓑.s ∪ Finset.univ.image fun a => 𝓑.D (𝓑.s a)) otherObjective
      omega
    have hUc : U.card ≤ Fintype.card M * otherObjective.card + Fintype.card M * Fintype.card M + 2 +
        Fintype.card M + Fintype.card M + Fintype.card M + Fintype.card 𝓑.Index2 * Fintype.card M := by
      have c1 : ((Finset.univ ×ˢ otherObjective).image fun p : M × K => P.x (.inr p.1) p.2).card ≤
          Fintype.card M * otherObjective.card :=
        Finset.card_image_le.trans (by rw [Finset.card_product, Finset.card_univ])
      have c2 : ((Finset.univ.filter fun p : M × M => p.1 ≠ p.2).image fun p =>
          P.x (.inr p.1) 𝓑.t - P.x (.inr p.2) 𝓑.t).card ≤ Fintype.card M * Fintype.card M :=
        Finset.card_image_le.trans ((Finset.card_filter_le _ _).trans
          (by rw [Finset.card_univ, Fintype.card_prod]))
      have finiteness_branch_of_auxiliary_results : ({1, dt} : Finset P.L).card ≤ 2 := Finset.card_le_two
      have slotLabels : ∀ φ : M → P.L,
          ((Finset.univ.filter fun i => i ∉ insert o (Set.range j)).image φ).card ≤ Fintype.card M :=
        fun φ => Finset.card_image_le.trans ((Finset.card_filter_le _ _).trans (by rw [Finset.card_univ]))
      have hLowerBound6 : ((Finset.univ ×ˢ Finset.univ.filter fun i => i ∉ Set.range j).image
          fun p : 𝓑.Index2 × M => normalizedEvaluation P j p.1 p.2).card ≤ Fintype.card 𝓑.Index2 * Fintype.card M :=
        Finset.card_image_le.trans (by
          rw [Finset.card_product, Finset.card_univ]
          exact Nat.mul_le_mul_left _ ((Finset.card_filter_le _ _).trans (by rw [Finset.card_univ])))
      rw [hU]
      refine (Finset.card_union_le _ _).trans (Nat.add_le_add ?_ hLowerBound6)
      refine (Finset.card_union_le _ _).trans (Nat.add_le_add ?_ (slotLabels _))
      refine (Finset.card_union_le _ _).trans (Nat.add_le_add ?_ (slotLabels _))
      refine (Finset.card_union_le _ _).trans (Nat.add_le_add ?_ (slotLabels _))
      refine (Finset.card_union_le _ _).trans (Nat.add_le_add ?_ finiteness_branch_of_auxiliary_results)
      exact (Finset.card_union_le _ _).trans (Nat.add_le_add c1 c2)
    have hUnionCard2 : 𝒰.card ≤ offData.card + rightIndices.card + U.card := by
      rw [h𝒰]
      exact (Finset.card_union_le _ _).trans (Nat.add_le_add_right (Finset.card_union_le _ _) _)
    have hSc : S.card ≤ Sc.card + IsIrreducibleClosed.card + S₀.card + 1 := by
      rw [hS]
      refine (Finset.card_union_le _ _).trans (Nat.add_le_add ?_ (Finset.card_singleton _).le)
      exact (Finset.card_union_le _ _).trans (Nat.add_le_add_right (Finset.card_union_le _ _) _)
    have hGIter : Fintype.card M * otherObjective.card ≤ G^[110] (g + k) * (6 * G^[110] (g + k)) :=
      Nat.mul_le_mul (by omega) (by omega)
    have hMSq : Fintype.card M * Fintype.card M ≤ G^[110] (g + k) * G^[110] (g + k) :=
      Nat.mul_le_mul (by omega) (by omega)
    have hIM : Fintype.card 𝓑.Index2 * Fintype.card M ≤ G^[110] (g + k) * G^[110] (g + k) :=
      Nat.mul_le_mul (by omega) (by omega)
    have hsq : G^[110] (g + k) * G^[110] (g + k) = G^[110] (g + k) ^ 2 := (sq _).symm
    nlinarith
  ·
    intro f
    induction f using Fin.addCases with
    | left f₁₂ =>
      induction f₁₂ using Fin.addCases with
      | left f₁ =>
        rw [hPhiSpec2]
        exact degree_compatible_of_bounds (hΦ₁ f₁) (hShortIterLe.trans hIterLeShift) (affine_bound_le_nested
            (by positivity) hShortIterLeReal hTRpow hInitialHeightNonneg hIterAux3) hTwoSqLeGPrime hH
      | right f₂ =>
        rw [hPhiMap4]
        exact degree_compatible_of_bounds (hΦ₂ f₂) hShortIterSumLe (affine_bound_le_nested
            (by positivity) hShortIterSumLeReal hTRpow hH le_rfl) hTwoSqLeGPrime hH
    | right f₃ =>
      have e : Φ (Fin.natAdd (n₁ + n₂) f₃) = (Ψ.equivFin.symm f₃ : K) := hFourLePhi f₃
      rw [e]
      exact hPsiDegreeCompatible _ (Ψ.equivFin.symm f₃).2
  ·
    intro u hu
    rw [h𝒰] at hu
    rcases Finset.mem_union.1 hu with hu | hu
    · rcases Finset.mem_union.1 hu with hu | hu
      · refine ⟨(hCurveMem u hu).1, quot_of_size_mono hQuot3 (show G^[99] g ≤ G' (g + k) by omega) _
          (quot_of_size_of_reindex hQuot3 _ _ (fun p => (p.1, Fin.castAdd Ψ.card (Fin.castAdd n₂ p.2)))
            (fun p => by simp only [hPhiSpec2]) (hCurveMem u hu).2)⟩
      · refine ⟨(hLambdaMem3 u hu).1, quot_of_size_mono hQuot3 (show G^[99] (g + k) ≤ G' (g + k) by omega) _
          (quot_of_size_of_reindex hQuot3 _ _ (fun p => (p.1, Fin.castAdd Ψ.card (Fin.natAdd n₁ p.2)))
            (fun p => by simp only [hPhiMap4]) (hLambdaMem3 u hu).2)⟩
    · rw [hU] at hu
      have hqf := fun {v : P.L} (h : QuotOfSize2 (quotSizeBound (Fintype.card 𝓑.Index2))
          (fun p : M × Fin (n₁ + n₂ + Ψ.card) => P.x (.inr p.1) (Φ p.2)) v) =>
        quot_of_size_mono hQuot3 hQuotSizeLe _ h
      rcases Finset.mem_union.1 hu with hu | h7
      · rcases Finset.mem_union.1 hu with hu | h6
        · rcases Finset.mem_union.1 hu with hu | h5
          · rcases Finset.mem_union.1 hu with hu | h4
            · rcases Finset.mem_union.1 hu with hu | h3
              · rcases Finset.mem_union.1 hu with h1 | h2
                · obtain ⟨⟨i, f⟩, hp, rfl⟩ := Finset.mem_image.1 h1
                  have hf := (Finset.mem_product.1 hp).2
                  exact ⟨(map_ne_zero (P.x (.inr i))).2 (hEvalNeZero23 f hf), hq (hPsiQuotSize i f (hAuxSubPsi f hf))⟩
                · obtain ⟨⟨i, l⟩, hp, rfl⟩ := Finset.mem_image.1 h2
                  have hIL : i ≠ l := (Finset.mem_filter.1 hp).2
                  refine ⟨fun h0 => ?_, hq (hqt i l)⟩
                  have hmem := hdiff i l (Ne.symm hIL)
                  rcases Finset.mem_union.1 hmem with hm | hm
                  · exact (hT.choose_spec.2 i _ hm).1 (by rw [h0, map_zero])
                  · exact (hT'.choose_spec.2 i _ hm).1 (by rw [h0, map_zero])
              · rcases Finset.mem_insert.1 h3 with rfl | h3
                · exact ⟨one_ne_zero, hq (quot_of_size_basic hQuot3 _ (o, Fin.natAdd (n₁ + n₂)
                    (Ψ.equivFin ⟨_, htMemPsi⟩)) (o, Fin.natAdd (n₁ + n₂) (Ψ.equivFin ⟨_, htMemPsi⟩))).2.2⟩
                · rw [Finset.mem_singleton.1 h3]
                  exact ⟨hDt2, hqf hRelation25.1⟩
            · obtain ⟨i, hi, rfl⟩ := Finset.mem_image.1 h4
              have hi' := (Finset.mem_filter.1 hi).2
              refine ⟨?_, hqf (hRelation25.2.2 i hi').1⟩
              simp only [ratio_const_of_sq_eq]
              exact div_ne_zero (div_ne_zero (hGrowthBound8.1 _ _ (hnr i hi')) (hGrowthBound8.1 _ _ ho))
                (div_ne_zero (hGrowthBound8.1 _ _ (hnr i hi')) (hGrowthBound8.1 _ _ ho))
          · obtain ⟨i, hi, rfl⟩ := Finset.mem_image.1 h5
            have hi' := (Finset.mem_filter.1 hi).2
            refine ⟨fun h0 => ?_, hqf (hRelation25.2.2 i hi').2.1⟩
            apply (hGrowthBound8.2 o ho a₀ a₁ ha i hi').1
            simp only [normalizedFactor2, h0, zero_div]
        · obtain ⟨i, hi, rfl⟩ := Finset.mem_image.1 h6
          have hi' := (Finset.mem_filter.1 hi).2
          exact ⟨(hGrowthBound8.2 o ho a₀ a₁ ha i hi').1, hqf (hRelation25.2.2 i hi').2.2⟩
      · obtain ⟨⟨a, i⟩, hp, rfl⟩ := Finset.mem_image.1 h7
        have hi' := (Finset.mem_filter.1 (Finset.mem_product.1 hp).2).2
        exact ⟨hGrowthBound8.1 a i hi', hqf (hRelation25.2.1 a i hi')⟩
  ·
    intro c hc
    rw [hS] at hc
    have hIterLeGPrimeReal : ((G^[110] (g + k) : ℕ) : ℝ) ≤ G' (g + k) := by exact_mod_cast hLeGrowth
    have hOneH : (1 : ℝ) ≤ 1 + H := by linarith
    rcases Finset.mem_union.1 hc with hc | hc
    · rcases Finset.mem_union.1 hc with hc | hc
      · rcases Finset.mem_union.1 hc with hc | hc
        · exact ⟨(hScSpec c hc).1, (hScSpec c hc).2.trans
            (mul_le_mul_of_nonneg_right (hShortIterLeReal.trans hIterLeGPrimeReal) (by linarith))⟩
        · exact ⟨(hSApply c hc).1, (hSApply c hc).2.trans
            (mul_le_mul (hGSpec16.trans hIterLeGPrimeReal) (by linarith) (by linarith) (by positivity))⟩
      · exact ⟨(hSZero c hc).1, (hSZero c hc).2.trans
          (mul_le_mul (hShortIterLeReal.trans hIterLeGPrimeReal) (by linarith) (by linarith) (by positivity))⟩
    · rw [Finset.mem_singleton.1 hc]
      refine ⟨Nat.cast_ne_zero.2 (by omega), (ht_nat_cast_le12 N).trans ?_⟩
      have hNLeReal : (N : ℝ) ≤ G' (g + k) := by exact_mod_cast hTBound.trans hLeGrowth
      have : (0 : ℝ) ≤ G' (g + k) := by positivity
      nlinarith
  ·
    have hEstimate20 : G^[99] g + G^[99] g + G^[99] g + Λ.card * G (G^[99] g) ≤ G' g := by
      have hm : Λ.card * G (G^[99] g) ≤ G^[110] g * G^[110] g :=
        Nat.mul_le_mul (by omega) hGShortIterLe
      have hsq : G^[110] g * G^[110] g = G^[110] g ^ 2 := (sq _).symm
      have hSqBound9 : G^[110] g ≤ G^[110] g ^ 2 := Nat.le_self_pow (by norm_num) _
      nlinarith
    have hBe : B.encard ≤ ((G^[99] g + G^[99] g + G^[99] g + Λ.card * G (G^[99] g) : ℕ) : ℕ∞) := by
      rw [hB]
      push_cast
      refine (Set.encard_union_le _ _).trans (add_le_add ((Set.encard_union_le _ _).trans
        (add_le_add ((Set.encard_union_le _ _).trans (add_le_add hB₁ hB₂)) hBoundG)) ?_)
      refine (Finset.set_encard_biUnion_le Λ exceptSet).trans ?_
      refine (Finset.sum_le_sum fun f hf => hBAux9 f hf).trans ?_
      rw [Finset.sum_const, nsmul_eq_mul]
    exact hBe.trans (by exact_mod_cast hEstimate20)

end ArithmeticResults.Curves2.QuotientSizeBounds
