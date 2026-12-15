/- Reading edition
Derives the non-divisorial separation statement from growth and lifting hypotheses, using
bounded log-Jacobian sizes, monotonicity of algebraic size, and the criterion that x·y⁻¹
lies in O exactly when v(x) ≤ v(y).
-/

import P.Vojta.G.GrowthIterationAndJumpClosure
import P.Vojta.B.BoundedIntegerPolynomialClosure
import P.Arithmetic.D.DegreeBoundFromInvertedCoordinate
import P.Arithmetic.V.ValuativeTracePolynomiality
import P.Arithmetic.I.InvertingIndependentCoordinates
import P.GeometricBounds.D.DivisorialLogJacobianPipelineSpec

noncomputable section

namespace ArithmeticCore.MilnorWood2.CombinedExplicitBoundsForm

open MvPolynomial Module ArithmeticCore.V ArithmeticCore.V.Vojta
open MvPolynomial Module ArithmeticCore.V ArithmeticCore.V.Vojta

namespace derive_non_divisorial_separation

theorem alg_of_size_mono2 {ι L : Type} [CommRing L] {y : ι → L} {x : L} {g g' : ℕ} (h : g ≤ g')
    (hx : AlgOfSize2 g y x) : AlgOfSize2 g' y x := by
  obtain ⟨H, hH, hB, hz⟩ := hx
  exact ⟨H, hH, (polynomial_bound_properties2 (Option ι) PUnit g g' H H).1 h hB, hz⟩

abbrev toIndependentParameterField14 {d : ℕ} (X : DifferentialFieldPresentation d) : IndependentParameterField where
  K := X.K
  τ := Fin X.n
  y := X.τ
  indep := X.basis.1

theorem dimension_le_of_graded_family {d s : ℕ} (X : DifferentialFieldPresentation d) (hy : X.StructuralData s X.y) : X.n ≤ s := by
  have hinj : Function.Injective X.T := X.basis.1.injective.of_comp
  have := Fintype.card_le_of_injective X.T hinj
  simp only [Fintype.card_fin] at this
  exact this.trans hy.1

theorem log_jacobian_parameters_ne_zero {d : ℕ} (X : DifferentialFieldPresentation d) : placeVolumeSum X.D X.τ ≠ 0 := by
  have hM : (Matrix.of fun a i => X.D a (X.τ i) / X.τ i) =
      Matrix.diagonal fun i => (X.τ i)⁻¹ := by
    ext a i
    rw [Matrix.of_apply, Matrix.diagonal_apply,
      show X.D a (X.τ i) = if a = i then 1 else 0 from X.dual a i]
    split_ifs with h
    · subst h; rw [one_div]
    · rw [zero_div]
  unfold placeVolumeSum
  rw [hM, Matrix.det_diagonal]
  exact Finset.prod_ne_zero_iff.2 fun i _ => inv_ne_zero (X.basis.1.ne_zero i)

theorem mul_inv_mem_iff_valuation_le {K : Type} [Field K] (O : ValuationSubring K) {x y : K} (hy : y ≠ 0) :
    x * y⁻¹ ∈ O ↔ O.valuation x ≤ O.valuation y := by
  rw [← O.valuation_le_one_iff, map_mul, map_inv₀]
  have hWitness : O.valuation y ≠ 0 := (Valuation.ne_zero_iff _).2 hy
  constructor
  · intro h
    calc O.valuation x = O.valuation x * (O.valuation y)⁻¹ * O.valuation y := by
          rw [inv_mul_cancel_right₀ hWitness]
      _ ≤ 1 * O.valuation y := mul_le_mul_left h _
      _ = O.valuation y := one_mul _
  · intro h
    calc O.valuation x * (O.valuation y)⁻¹ ≤ O.valuation y * (O.valuation y)⁻¹ :=
          mul_le_mul_left h _
      _ = 1 := mul_inv_cancel₀ hWitness

variable {G : ℕ → ℕ}

theorem alg_of_size_log_jacobian7 (hG : Good G) (hL : Size2.BoxEstimates G) {d s : ℕ} (X : DifferentialFieldPresentation d)
    (hy : X.StructuralData s X.y) (u : Fin X.n → X.K) (hu : ∀ i, AlgOfSize2 (G s) X.τ (u i)) :
    AlgOfSize2 (G^[4] s) X.τ (placeVolumeSum X.D u) := by
  obtain ⟨family_identities, hR, -, -, -, -, -, hD, -⟩ := hL
  have hn : X.n ≤ s := dimension_le_of_graded_family X hy
  have hn1 : X.n ≤ G s := hn.trans (hG.lowerTail s).le
  have hc : ∀ j i, AlgOfSize2 (G s) X.τ (X.D j (X.τ i)) := by
    intro j i
    have hk := (family_identities (toIndependentParameterField14 X) s (X.y 0) (X.y 0) (hy.2 0) (hy.2 0)).2.2.2.2.2
    rw [show X.D j (X.τ i) = if j = i then 1 else 0 from X.dual j i]
    split_ifs
    · simpa using hk 1 (by simpa using Nat.one_le_two_pow)
    · simpa using hk 0 (by simp)
  have hDerivative : ∀ j i, AlgOfSize2 (G (G s)) X.τ (X.D j (u i)) := fun j i =>
    hD (toIndependentParameterField14 X) (G s) (X.D j) (u i)
      ⟨by show Fintype.card (Fin X.n) ≤ _; simpa using hn1,
        by show Fintype.card (Fin X.n) ≤ _; simpa using hn1, fun l => hc j l⟩ (hu i)
  have hEntryBound : ∀ j i, AlgOfSize2 (G (G (G s))) X.τ (X.D j (u i) / u i) := fun j i => by
    have h1 := (family_identities (toIndependentParameterField14 X) (G s) (u i) (u i) (hu i) (hu i)).2.2.2.1
    have h2 := (family_identities (toIndependentParameterField14 X) (G (G s)) (X.D j (u i)) (u i)⁻¹ (hDerivative j i)
      (alg_of_size_mono2 (le_refl _) h1)).2.1
    rw [div_eq_mul_inv]
    exact h2
  have hn3 : X.n ≤ G (G (G s)) := hn.trans (hG.le_growth_iterate 3 s)
  exact (hR (toIndependentParameterField14 X) (G (G (G s))) (Fin X.n)).2 (Matrix.of fun a i => X.D a (u i) / u i)
    (by simpa using hn3) (fun a i => hEntryBound a i)

end derive_non_divisorial_separation

theorem derive_non_divisorial_separation : DeriveNonDivisorialSeparation := by
  classical
  have mono := @derive_non_divisorial_separation.alg_of_size_mono2
  have mem_iff := @derive_non_divisorial_separation.mul_inv_mem_iff_valuation_le
  intro G G' hGG' hL hC hSAux5 hPBound2 s d m N X e b hy he hm hb
  have hG : Good G := hGG'.1
  have hL' := hL
  obtain ⟨family_identities, hR, -⟩ := hL'
  have hn : X.n ≤ s := derive_non_divisorial_separation.dimension_le_of_graded_family X hy
  obtain ⟨valSub, hComapOver, hNoLe⟩ : ∃ O, IsDivisorial2 X.n O ∧ ∀ u, ¬ X.Le O m b u := by
    unfold DifferentialFieldPresentation.HasDivisorialBound at hb
    push_neg at hb
    exact hb
  obtain ⟨hfin, hcard⟩ := hC (derive_non_divisorial_separation.toIndependentParameterField14 X) (G s)
    (by show Fintype.card (Fin X.n) ≤ _; simpa using hn.trans (hG.lowerTail s).le)
  obtain ⟨Frame2, hFApplied, hFrameSpec⟩ : ∃ Frame2 : Finset (Fin X.n → X.K),
      (∀ u, u ∈ Frame2 ↔ ∀ i, AlgOfSize2 (G s) X.τ (u i)) ∧ Frame2.card ≤ G^[3] s := by
    refine ⟨Fintype.piFinset fun _ => hfin.toFinset, fun u => ?_, ?_⟩
    · simp only [Fintype.mem_piFinset, Set.Finite.mem_toFinset]
      rfl
    · rw [Fintype.card_piFinset_const, ← Set.ncard_eq_toFinset_card _ hfin]
      exact hG.twice_pow_le (i := 2) hcard (hn.trans (hG.le_growth_iterate 2 s))
  have hy0 := family_identities (derive_non_divisorial_separation.toIndependentParameterField14 X) s (X.y 0) (X.y 0) (hy.2 0) (hy.2 0)
  have hTauLe5 : ∀ i, AlgOfSize2 (G s) X.τ (X.τ i) := fun i => hy0.2.2.2.2.1 i
  have hTauMem8 : X.τ ∈ Frame2 := (hFApplied _).2 hTauLe5
  obtain ⟨u₀, hAux4, hmax⟩ := Frame2.exists_max_image (fun u => valSub.valuation (placeVolumeSum X.D u))
    ⟨_, hTauMem8⟩
  set J := placeVolumeSum X.D u₀ with hIndexJ
  have hJNonneg : J ≠ 0 := by
    intro h0
    have h1 := hmax _ hTauMem8
    rw [h0, map_zero] at h1
    exact derive_non_divisorial_separation.log_jacobian_parameters_ne_zero X
      ((Valuation.zero_iff _).1 (le_antisymm h1 zero_le))
  have hJs : AlgOfSize2 (G^[4] s) X.τ J :=
    derive_non_divisorial_separation.alg_of_size_log_jacobian7 hG hL X hy u₀ ((hFApplied _).1 hAux4)
  have hls : AlgOfSize2 (G^[5] s) X.τ (J ^ m)⁻¹ := by
    have hXm : Bounded2 (G^[4] s) (MvPolynomial.X 0 ^ m : MvPolynomial (Fin 1) ℤ) := by
      have h1 :=
        (polynomial_bound_properties2 (Fin 1) PUnit 1 1 (MvPolynomial.X 0) (MvPolynomial.X 0)).2.2.2.2.2.2.2.1
        ((polynomial_bound_properties2 (Fin 1) PUnit 1 1 (MvPolynomial.X 0) (MvPolynomial.X 0)).2.2.1 0) m
      exact (polynomial_bound_properties2 (Fin 1) PUnit _ _ (MvPolynomial.X 0 ^ m) 0).1
        (by rw [mul_one]; exact hm.trans (hG.le_growth_iterate 4 s)) h1
    have h1 : Bounded2 (G^[4] s) (1 : MvPolynomial (Fin 1) ℤ) := by
      have := (polynomial_bound_properties2 (Fin 1) PUnit (G^[4] s) 0 0 0).2.2.2.1 1 (Nat.one_le_two_pow)
      simpa using this
    have := (hR (derive_non_divisorial_separation.toIndependentParameterField14 X) (G^[4] s) (Fin 1)).1 (fun _ => J) (J ^ m)⁻¹
      (fun _ => hJs) ⟨1, MvPolynomial.X 0 ^ m, h1, hXm, by simp [pow_ne_zero _ hJNonneg],
        by simp [pow_ne_zero _ hJNonneg]⟩
    exact this
  let t : Fin X.n → X.K := fun i => if X.τ i ∈ valSub then X.τ i else (X.τ i)⁻¹
  let wf : {u // u ∈ Frame2} ⊕ Fin X.n → X.K := Sum.elim (fun u => placeVolumeSum X.D u.1 * J⁻¹) t
  let eqv := Fintype.equivFin ({u // u ∈ Frame2} ⊕ Fin X.n)
  let w : Fin (Fintype.card ({u // u ∈ Frame2} ⊕ Fin X.n)) → X.K := wf ∘ eqv.symm
  have hwf : ∀ c, ∃ k, w k = wf c := fun c => ⟨eqv c, by simp [w]⟩
  have hQ : ∀ q : ℚ, (q : X.K) ∈ valSub := fun q => by simpa using hComapOver.1 q
  have hcont : ContainsRationalsAndCoordinates valSub w := by
    refine ⟨hQ, fun k => ?_⟩
    show wf (eqv.symm k) ∈ valSub
    rcases eqv.symm k with u | i
    · exact (mem_iff valSub hJNonneg).2 (hmax _ u.2)
    · show (if X.τ i ∈ valSub then X.τ i else (X.τ i)⁻¹) ∈ valSub
      split_ifs with h
      · exact h
      · exact (valSub.mem_or_inv_mem (X.τ i)).resolve_left h
  have hgen : ∀ i, X.τ i ∈ gen w := by
    intro i
    obtain ⟨k, hk⟩ := hwf (Sum.inr i)
    have ht : t i ∈ gen w := IntermediateField.subset_adjoin _ _ ⟨k, hk⟩
    by_cases h : X.τ i ∈ valSub
    · rwa [show t i = X.τ i by simp only [t, h, ↓reduceIte]] at ht
    · rw [show t i = (X.τ i)⁻¹ by simp only [t, h, ↓reduceIte]] at ht
      have := inv_mem ht
      rwa [inv_inv] at this
  have hsize : X.StructuralData (G^[6] s) w := by
    refine ⟨?_, fun k => ?_⟩
    · rw [Fintype.card_sum, Fintype.card_coe, Fintype.card_fin]
      exact hG.up (hG.val_add_le (hG.up hFrameSpec (by norm_num)) (hn.trans (hG.le_growth_iterate 3 s)))
        (by norm_num)
    · show AlgOfSize2 _ X.τ (wf (eqv.symm k))
      rcases eqv.symm k with u | i
      · have h1 := derive_non_divisorial_separation.alg_of_size_log_jacobian7 hG hL X hy u.1 ((hFApplied _).1 u.2)
        have h2 := (family_identities (derive_non_divisorial_separation.toIndependentParameterField14 X) (G^[4] s) J J hJs hJs).2.2.2.1
        exact (family_identities (derive_non_divisorial_separation.toIndependentParameterField14 X) (G^[5] s) _ _
          (mono (hG.iterate_growth_le_tower (by norm_num) le_rfl) h1) h2).2.1
      · have h2 := (family_identities (derive_non_divisorial_separation.toIndependentParameterField14 X) (G s) _ _ (hTauLe5 i) (hTauLe5 i)).2.2.2.1
        show AlgOfSize2 _ X.τ (if X.τ i ∈ valSub then X.τ i else (X.τ i)⁻¹)
        split_ifs
        · exact mono (hG.iterate_growth_le_tower (i := 1) (by norm_num) le_rfl) (hTauLe5 i)
        · exact mono (hG.iterate_growth_le_tower (i := 2) (by norm_num) le_rfl) h2
  have hBoundE2 : X.StructuralData (G^[6] s) X.y :=
    ⟨hy.1.trans (hG.le_growth_iterate 6 s), fun i => mono (hG.le_growth_iterate 6 s) (hy.2 i)⟩
  have hbl : b * (J ^ m)⁻¹ ∉ valSub := fun h =>
    hNoLe u₀ ((mem_iff valSub (pow_ne_zero _ hJNonneg)).1 h |>.trans_eq (map_pow _ _ _))
  obtain ⟨O', hUpper, hcont', hCoeffAux15⟩ := hPBound2 (G^[6] s) d _ X w _ valSub hBoundE2 hsize hgen hcont hbl
  have h7 : G (G^[6] s) ≤ G' s := hGG'.le (i := 7) (le_of_eq rfl) (by norm_num)
  refine ⟨O', (J ^ m)⁻¹, ?_, mono (hGG'.le le_rfl (by norm_num)) hls, hCoeffAux15, ?_⟩
  · obtain ⟨z, hz, hzs, hind⟩ := hUpper
    exact ⟨z, hz, fun i => mono h7 (hzs i), hind⟩
  · rintro f ⟨hfe, hRankLogLe⟩
    obtain ⟨u, hu, hle⟩ := hSAux5 s d m N X e hy he hm f hfe hRankLogLe O' hcont'.1
    obtain ⟨k, hk⟩ := hwf (Sum.inl ⟨u, (hFApplied _).2 hu.2⟩)
    have hwAux7 := hcont'.2 k
    rw [hk] at hwAux7
    have hJPow := (mem_iff O' hJNonneg).1 hwAux7
    refine (mem_iff O' (pow_ne_zero _ hJNonneg)).2 ?_
    rw [map_pow]
    exact hle.trans (pow_le_pow_left' hJPow m)

end ArithmeticCore.MilnorWood2.CombinedExplicitBoundsForm
