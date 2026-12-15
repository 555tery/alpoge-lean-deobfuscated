/- Reading edition
Proves quotient covolume and slope inheritance for adelic subspaces and, by induction on
dimension, bounds the average log covolume of bilinear images by combined slopes plus ε.
-/

import P.Arithmetic.A.AdelicGeometryStatementsOverScaledPoints
import P.Arithmetic.N.NegLogAndOrthonormalSpanLemmas

noncomputable section

namespace ArithmeticCore.ValuedFunctionFields.BilinearSlopeBounds

open Module
open scoped NNReal

section Linear

variable {Ω V V' : Type} [Field Ω] [AddCommGroup V] [Module Ω V] [AddCommGroup V'] [Module Ω V']

theorem finrank_map_add_finrank_inf_ker3 (h : V →ₗ[Ω] V') (W : Submodule Ω V) [FiniteDimensional Ω W] :
    finrank Ω (W.map h) + finrank Ω (W ⊓ LinearMap.ker h : Submodule Ω V) = finrank Ω W := by
  have h1 := (h.domRestrict W).finrank_range_add_finrank_ker
  rw [LinearMap.range_domRestrict, LinearMap.ker_domRestrict] at h1
  have h2 : (LinearMap.ker h).comap W.subtype = (W ⊓ LinearMap.ker h).comap W.subtype := by
    ext x
    simp
  rw [h2, LinearEquiv.finrank_eq (Submodule.comapSubtypeEquivOfLe inf_le_left)] at h1
  exact h1

theorem norm_pos_of_mem_ne_zero {b : Valuation Ω ℝ≥0} {ν : V → ℝ≥0} {W : Submodule Ω V} (h : HasOrthogonalBasis b ν W) {v : V}
    (hWitness : v ∈ W) (h0 : v ≠ 0) : 0 < ν v := by
  obtain ⟨r, e, hs, he⟩ := h
  obtain ⟨a, rfl⟩ := IsOrthonormal2.mem_span_of v (by rw [hs]; exact hWitness)
  rw [he, pos_iff_ne_zero]
  intro hz
  apply h0
  refine Finset.sum_eq_zero fun i _ => ?_
  have hi := (Finset.le_sup (f := fun j => b (a j)) (Finset.mem_univ i)).trans hz.le
  rw [(Valuation.zero_iff b).mp (le_antisymm hi (by positivity)), zero_smul]

theorem quotient_norm_apply_le (ν : V → ℝ≥0) (f : V →ₗ[Ω] V') (W : Submodule Ω V) {v : V} (hWitness : v ∈ W) :
    quotientNorm2 ν f W (f v) ≤ ν v :=
  csInf_le (OrderBot.bddBelow _) ⟨v, hWitness, rfl, rfl⟩

theorem quotient_norm_eq_of_preimage_subset (ν : V → ℝ≥0) (f : V →ₗ[Ω] V') {W Y : Submodule Ω V} (hY : Y ≤ W)
    {X : Submodule Ω V'} (hYX : ∀ v ∈ W, f v ∈ X → v ∈ Y) {y : V'} (hy : y ∈ X) :
    quotientNorm2 ν f W y = quotientNorm2 ν f Y y := by
  unfold quotientNorm2
  congr 1
  ext s
  constructor
  · rintro ⟨v, hWitness, hfv, rfl⟩
    exact ⟨v, hYX v hWitness (hfv ▸ hy), hfv, rfl⟩
  · rintro ⟨v, hWitness, hfv, rfl⟩
    exact ⟨v, hY hWitness, hfv, rfl⟩

end Linear

theorem neg_mul_le_of_forall_pos {c F X : ℝ} (hF : 0 ≤ F) (h : ∀ ε : ℝ, 0 < ε → -((c + ε) * F) ≤ X) :
    -(c * F) ≤ X := by
  by_contra hlt
  rw [not_le] at hlt
  have hδ : 0 < -(c * F) - X := by linarith
  have h1 := h ((-(c * F) - X) / (F + 1)) (by positivity)
  have h2 : (-(c * F) - X) / (F + 1) * F < -(c * F) - X := by
    rw [div_mul_eq_mul_div, div_lt_iff₀ (by positivity)]
    nlinarith
  linarith

section UniformGrowthWitnessExistence

variable {L Ω : Type} [Field L] [Field Ω] [Algebra L Ω] {t : Ω}

theorem finiteDimensional_of_galois_orthonormal {V : Type} [AddCommGroup V] [Module Ω V] {ν : NormalizedPlace L t → V → ℝ≥0}
    {W : Submodule Ω V} (h : HasGaloisOrthonormalBasis ν W) : FiniteDimensional Ω W := by
  obtain ⟨-, N, r, e, hs, -, -⟩ := h
  rw [← hs]
  exact FiniteDimensional.span_of_finite Ω (Set.finite_range e)

theorem degree_bot6 (hM : ScaledPointStructure) (hb : FunctionFieldBase L t) {V : Type} [AddCommGroup V] [Module Ω V]
    (ν : NormalizedPlace L t → V → ℝ≥0) : avgLogCovolume ν (⊥ : Submodule Ω V) = 0 := by
  have h := ((hM L Ω t hb).product 1 one_ne_zero).2
  have h1 : (fun b : NormalizedPlace L t => size2 (b.1 1)) = fun _ => (0 : ℝ) := by
    funext b
    simp [size2]
  have h2 : (fun b : NormalizedPlace L t => size2 (determinantNorm Ω (ν b) (base_proof (⊥ : Submodule Ω V)))) = fun _ => 0 := by
    funext b
    have : IsEmpty (Fin (finrank Ω (⊥ : Submodule Ω V))) := by
      rw [finrank_bot]
      infer_instance
    simp [determinantNorm, size2]
  unfold avgLogCovolume
  rw [h2]
  rw [h1] at h
  exact h

theorem quotient_orthonormal_covolume (hQ : AdelicDegreeOfImage) (hb : FunctionFieldBase L t) {V : Type} [AddCommGroup V] [Module Ω V]
    (ν : NormalizedPlace L t → V → ℝ≥0) {U S : Submodule Ω V} (hU : HasGaloisOrthonormalBasis ν U) (hS : S ≤ U) :
    HasGaloisOrthonormalBasis (fun b => quotientNorm2 (ν b) S.mkQ U) (U.map S.mkQ) ∧
      avgLogCovolume (fun b => quotientNorm2 (ν b) S.mkQ U) (U.map S.mkQ) = avgLogCovolume ν U - avgLogCovolume ν S ∧
      (finrank Ω (U.map S.mkQ) : ℝ) = finrank Ω U - finrank Ω S := by
  have hq := hQ L Ω t hb V (V ⧸ S) V ν S.mkQ U hU
  have hk : U ⊓ LinearMap.ker S.mkQ = S := by
    rw [Submodule.ker_mkQ]
    exact inf_eq_right.mpr hS
  have := finiteDimensional_of_galois_orthonormal hU
  have hr := finrank_map_add_finrank_inf_ker3 S.mkQ U
  rw [hk] at hq hr
  refine ⟨hq.1, hq.2, ?_⟩
  rw [← hr]
  push_cast
  ring

theorem slope_bounded_quotient (hQ : AdelicDegreeOfImage) (hD : AdelicSubspaceRestricts) (hb : FunctionFieldBase L t) {V : Type} [AddCommGroup V]
    [Module Ω V] (ν : NormalizedPlace L t → V → ℝ≥0) {W S : Submodule Ω V} {a : ℝ} (hW : HasGaloisOrthonormalBasis ν W)
    (hS : S ≤ W) (hn : IsSlopeBounded ν W a) : IsSlopeBounded (fun b => quotientNorm2 (ν b) S.mkQ W) (W.map S.mkQ) a := by
  unfold IsSlopeBounded
  intro X hX
  have hYW : W ⊓ X.comap S.mkQ ≤ W := inf_le_left
  have hExpansion2 : S ≤ W ⊓ X.comap S.mkQ := by
    refine le_inf hS fun x hx => ?_
    show S.mkQ x ∈ X
    rw [Submodule.mkQ_apply, (Submodule.Quotient.mk_eq_zero S).mpr hx]
    exact X.zero_mem
  have hYX : (W ⊓ X.comap S.mkQ).map S.mkQ = X := by
    apply le_antisymm
    · rw [Submodule.map_le_iff_le_comap]
      exact inf_le_right
    · intro x hx
      obtain ⟨w, hw, rfl⟩ := hX hx
      exact Submodule.mem_map_of_mem ⟨hw, hx⟩
  have hY : HasGaloisOrthonormalBasis ν (W ⊓ X.comap S.mkQ) := hD L Ω t hb V V V ν W _ hW hYW
  obtain ⟨-, h1, d1⟩ := quotient_orthonormal_covolume hQ hb ν hW hS
  obtain ⟨-, h2, d2⟩ := quotient_orthonormal_covolume hQ hb ν hY hExpansion2
  have hc : avgLogCovolume (fun b => quotientNorm2 (ν b) S.mkQ W) X =
      avgLogCovolume (fun b => quotientNorm2 (ν b) S.mkQ (W ⊓ X.comap S.mkQ)) X :=
    degree_congr fun b y hy => quotient_norm_eq_of_preimage_subset (ν b) S.mkQ hYW (fun v hWitness hfv => ⟨hWitness, hfv⟩) hy
  rw [hYX] at h2 d2
  rw [hc, h1, h2, d1, d2]
  have := hn _ hYW
  linarith

theorem bilinear_image_slope_bound (hN : NormScalingInvarianceAll) (hM : ScaledPointStructure) (hD : AdelicSubspaceRestricts) (hL : AdelicDegreeOfLine) (hQ : AdelicDegreeOfImage)
    (hEval3 : AdelicImageDegreeBound) (hS : ExistsVectorNearAverage) (hb : FunctionFieldBase L t) {V' : Type} [AddCommGroup V'] [Module Ω V']
    (ν' : NormalizedPlace L t → V' → ℝ≥0) (W' : Submodule Ω V') (a a' ε : ℝ) (hε : 0 < ε)
    (hW' : HasGaloisOrthonormalBasis ν' W') (hn' : IsSlopeBounded ν' W' a') :
    ∀ (n : ℕ) (V V'' : Type) [AddCommGroup V] [Module Ω V] [AddCommGroup V''] [Module Ω V'']
      (ν : NormalizedPlace L t → V → ℝ≥0) (extendedNorm : NormalizedPlace L t → V'' → ℝ≥0) (g : V →ₗ[Ω] V' →ₗ[Ω] V'')
      (W : Submodule Ω V), finrank Ω W = n → HasGaloisOrthonormalBasis ν W → IsSlopeBounded ν W a →
      HasGaloisOrthonormalBasis extendedNorm (Submodule.map₂ g W W') →
      (∀ b, ∀ v ∈ W, ∀ v' ∈ W', extendedNorm b (g v v') ≤ ν b v * ν' b v') →
      -((a + a' + ε) * finrank Ω (Submodule.map₂ g W W')) ≤ avgLogCovolume extendedNorm (Submodule.map₂ g W W') := by
  have := finiteDimensional_of_galois_orthonormal hW'
  intro n
  induction n with
  | zero =>
    intro V V'' _ _ _ _ ν extendedNorm g W hr hW hn hU hg
    have := finiteDimensional_of_galois_orthonormal hW
    have : W = ⊥ := Submodule.finrank_eq_zero.mp hr
    subst this
    rw [Submodule.map₂_bot_left, degree_bot6 hM hb, finrank_bot]
    simp
  | succ n ih =>
    intro V V'' _ _ _ _ ν extendedNorm g W hr hW hn hU hg
    have := finiteDimensional_of_galois_orthonormal hW
    have hWNeZero : W ≠ ⊥ := by
      intro h
      rw [h, finrank_bot] at hr
      exact Nat.succ_ne_zero n hr.symm
    obtain ⟨v, hW2, hNz2, hMulAux⟩ := hS L Ω t hb V V V ν W ε hW hWNeZero hε
    have hFactor : -a ≤ avgLogCovolume ν W / finrank Ω W := by
      have h0 := hn ⊥ bot_le
      rw [degree_bot6 hM hb, finrank_bot] at h0
      have hpos : (0 : ℝ) < finrank Ω W := by
        rw [hr]
        positivity
      rw [le_div_iff₀ hpos]
      push_cast at h0
      linarith
    have hDistBound17 : -a - ε ≤ vectorDegree ν v := by linarith
    have hMapAux15 : W'.map (g v) ≤ Submodule.map₂ g W W' := by
      rw [Submodule.map_le_iff_le_comap]
      intro x hx
      exact Submodule.apply_mem_map₂ g hW2 hx
    have hA₁ : HasGaloisOrthonormalBasis extendedNorm (W'.map (g v)) := hD L Ω t hb V'' V'' V'' extendedNorm _ _ hU hMapAux15
    have hSAux := hL L Ω t hb V V V ν W v hW hW2 hNz2
    have hMapEq12 := hEval3 L Ω t hb V' V'' V' ν' extendedNorm (g v) W' (fun b => ν b v) hW' hA₁
      (fun b => norm_pos_of_mem_ne_zero (hW.1 b) hW2 hNz2) hSAux.1 (fun b v' hv' => hg b v hW2 v' hv')
    have hr₁ := finrank_map_add_finrank_inf_ker3 (g v) W'
    have hn₁ := hn' (W' ⊓ LinearMap.ker (g v)) inf_le_left
    have hDegreeAux : -((a + a' + ε) * finrank Ω (W'.map (g v))) ≤ avgLogCovolume extendedNorm (W'.map (g v)) := by
      have e1 : (finrank Ω W' : ℝ) - finrank Ω (W' ⊓ LinearMap.ker (g v) : Submodule Ω V') =
          finrank Ω (W'.map (g v)) := by
        rw [← hr₁]
        push_cast
        ring
      rw [e1] at hn₁
      have hVEq : vectorDegree ν v = mean2 fun b => size2 (ν b v) := rfl
      rw [← hVEq] at hMapEq12
      have hf : (0 : ℝ) ≤ finrank Ω (W'.map (g v)) := Nat.cast_nonneg _
      nlinarith
    obtain ⟨P, hP⟩ := W'.subtype.exists_leftInverse_of_injective (Submodule.ker_subtype W')
    have hPBound2 : ∀ v' ∈ W', (P v' : V') = v' := by
      intro v' hv'
      have h1 := LinearMap.congr_fun hP ⟨v', hv'⟩
      simp only [LinearMap.comp_apply, Submodule.subtype_apply, LinearMap.id_apply] at h1
      rw [h1]
    obtain ⟨g', hg'⟩ : ∃ g' : (V ⧸ (Ω ∙ v)) →ₗ[Ω] V' →ₗ[Ω] (V'' ⧸ W'.map (g v)),
        ∀ w v', g' ((Ω ∙ v).mkQ w) v' = (W'.map (g v)).mkQ (g w (P v')) := by
      refine ⟨(Ω ∙ v).liftQ ((g.compl₂ (W'.subtype ∘ₗ P)).compr₂ (W'.map (g v)).mkQ) ?_,
        fun w v' => rfl⟩
      rw [Submodule.span_singleton_le_iff_mem, LinearMap.mem_ker]
      refine LinearMap.ext fun v' => ?_
      simp only [LinearMap.compr₂_apply, LinearMap.compl₂_apply, LinearMap.comp_apply,
        Submodule.subtype_apply, Submodule.mkQ_apply, LinearMap.zero_apply,
        Submodule.Quotient.mk_eq_zero]
      exact Submodule.mem_map_of_mem (P v').2
    have hgPrimeSpec3 : ∀ w, ∀ v' ∈ W', g' ((Ω ∙ v).mkQ w) v' = (W'.map (g v)).mkQ (g w v') := by
      intro w v' hv'
      rw [hg', hPBound2 v' hv']
    have hMapQuotientEq : Submodule.map₂ g' (W.map (Ω ∙ v).mkQ) W' =
        (Submodule.map₂ g W W').map (W'.map (g v)).mkQ := by
      apply le_antisymm
      · rw [Submodule.map₂_le]
        intro x hx v' hv'
        obtain ⟨w, hw, rfl⟩ := hx
        rw [hgPrimeSpec3 w v' hv']
        exact Submodule.mem_map_of_mem (Submodule.apply_mem_map₂ g hw hv')
      · rw [Submodule.map_le_iff_le_comap, Submodule.map₂_le]
        intro w hw v' hv'
        show (W'.map (g v)).mkQ (g w v') ∈ Submodule.map₂ g' (W.map (Ω ∙ v).mkQ) W'
        rw [← hgPrimeSpec3 w v' hv']
        exact Submodule.apply_mem_map₂ g' (Submodule.mem_map_of_mem hw) hv'
    have hSumBound2 : Ω ∙ v ≤ W := (Submodule.span_singleton_le_iff_mem v W).mpr hW2
    obtain ⟨hAW, -, wirtingerDbar⟩ := quotient_orthonormal_covolume hQ hb ν hW hSumBound2
    obtain ⟨hAU, hBU, hMem9⟩ := quotient_orthonormal_covolume hQ hb extendedNorm hU hMapAux15
    have hQuotientFinrank : finrank Ω (W.map (Ω ∙ v).mkQ) = n := by
      have h1 : (finrank Ω (W.map (Ω ∙ v).mkQ) : ℝ) = n := by
        rw [wirtingerDbar, hr, finrank_span_singleton hNz2]
        push_cast
        ring
      exact_mod_cast h1
    have hQuotientBound2 := slope_bounded_quotient hQ hD hb ν hW hSumBound2 hn
    have hbound : ∀ b, ∀ x ∈ W.map (Ω ∙ v).mkQ, ∀ v' ∈ W',
        quotientNorm2 (extendedNorm b) (W'.map (g v)).mkQ (Submodule.map₂ g W W') (g' x v') ≤
          quotientNorm2 (ν b) (Ω ∙ v).mkQ W x * ν' b v' := by
      intro b x hx v' hv'
      obtain ⟨w, hw, hfw, hMapSpec8⟩ :=
        ((hN Ω V (V ⧸ (Ω ∙ v)) b.1).quotient2 (ν b) (Ω ∙ v).mkQ W (hW.1 b)).2 x hx
      rw [← hMapSpec8, ← hfw, hgPrimeSpec3 w v' hv']
      exact (quotient_norm_apply_le _ _ _ (Submodule.apply_mem_map₂ g hw hv')).trans (hg b w hw v' hv')
    rw [← hMapQuotientEq] at hAU hBU hMem9
    have hIH2 := ih (V ⧸ (Ω ∙ v)) (V'' ⧸ W'.map (g v)) (fun b => quotientNorm2 (ν b) (Ω ∙ v).mkQ W)
      (fun b => quotientNorm2 (extendedNorm b) (W'.map (g v)).mkQ (Submodule.map₂ g W W')) g'
      (W.map (Ω ∙ v).mkQ) hQuotientFinrank hAW hQuotientBound2 hAU hbound
    rw [hBU, hMem9] at hIH2
    linarith

end UniformGrowthWitnessExistence

end ArithmeticCore.ValuedFunctionFields.BilinearSlopeBounds

namespace ArithmeticCore.ValuedFunctionFields

open Module BilinearSlopeBounds

theorem bilinear_slope_step_holds : BilinearSlopeStep := by
  intro hN hM hD _ hL hQ hEval3 _ hS L Ω _ _ _ t hb V V' V'' _ _ _ _ _ _ ν ν' extendedNorm f W W' a a' hW hW'
    hU hf hn hn'
  unfold IsSlopeBounded
  intro U' hU'
  obtain ⟨hYPowMulLeQ, hqAux, hrq⟩ := quotient_orthonormal_covolume hQ hb extendedNorm hU hU'
  rw [Submodule.map_map₂] at hYPowMulLeQ hqAux hrq
  rw [← hrq, ← hqAux]
  refine neg_mul_le_of_forall_pos (Nat.cast_nonneg _) fun ε hε => ?_
  refine bilinear_image_slope_bound hN hM hD hL hQ hEval3 hS hb ν' W' a a' ε hε hW' hn' _ V (V'' ⧸ U') ν _
    (f.compr₂ U'.mkQ) W rfl hW hn hYPowMulLeQ fun b v hWitness v' hv' => ?_
  rw [LinearMap.compr₂_apply]
  exact (quotient_norm_apply_le _ _ _ (Submodule.apply_mem_map₂ f hWitness hv')).trans (hf b v hWitness v' hv')

end ArithmeticCore.ValuedFunctionFields
