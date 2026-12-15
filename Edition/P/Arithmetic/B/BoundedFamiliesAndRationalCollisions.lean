/- Reading edition
Combines Taylor homomorphisms and algebraic residue results in the bounded family
reduction, showing that a distinct rational function solution forces noninjectivity on
rational points.
-/

module
public import P.Arithmetic.R.RationalPolynomialBijectionReductions

@[expose] public section

noncomputable section
namespace ArithmeticCore.Deduction2.RationalValues2
open Polynomial IntermediateField

namespace BoundedFamilyReduction

def bivariateBaseChange (K : Type) [CommRing K] [Algebra ℚ K] : BivariateRatPolynomial →+* K[X][X] :=
  mapRingHom (mapRingHom (algebraMap ℚ K))

@[simp] theorem saturatedMap_C_X (K : Type) [CommRing K] [Algebra ℚ K] : bivariateBaseChange K (C X) = C X := by
  simp [bivariateBaseChange]

@[simp] theorem saturatedMap_X (K : Type) [CommRing K] [Algebra ℚ K] : bivariateBaseChange K X = X := by
  simp [bivariateBaseChange]

theorem binaryPolynomial_ringHom_ext {A : Type*} [Semiring A] {u v : BivariateRatPolynomial →+* A} (h₁ : u (C X) = v (C X))
    (h₂ : u X = v X) : u = v := by
  have hC : u.comp C = v.comp C :=
    Polynomial.ringHom_ext (fun a => RingHom.congr_fun
      (RingHom.ext_rat ((u.comp C).comp C) ((v.comp C).comp C)) a) h₁
  exact Polynomial.ringHom_ext (fun p => RingHom.congr_fun hC p) h₂

theorem aevalAeval_saturatedMap_eq {K A : Type} [Field K] [Algebra ℚ K] [CommRing A] [Algebra K A]
    (w : BivariateRatPolynomial →+* A) (a b : A) (ha : w (C X) = a) (hb : w X = b) (g : BivariateRatPolynomial) :
    aevalAeval a b (bivariateBaseChange K g) = w g :=
  RingHom.congr_fun (binaryPolynomial_ringHom_ext (u := (aevalAeval a b : K[X][X] →ₐ[K] A).toRingHom.comp (bivariateBaseChange K))
    (v := w) (by simp [ha]) (by simp [hb])) g

theorem evalEval_saturatedMap_eq {K : Type} [CommRing K] [Algebra ℚ K] (w : BivariateRatPolynomial →+* K) (a b : K)
    (ha : w (C X) = a) (hb : w X = b) (g : BivariateRatPolynomial) : (bivariateBaseChange K g).evalEval a b = w g :=
  RingHom.congr_fun (binaryPolynomial_ringHom_ext (u := (evalEvalRingHom a b).comp (bivariateBaseChange K)) (v := w)
    (by simp [ha]) (by simp [hb])) g

theorem mem_of_isAlgebraic {K Ω : Type} [Field K] [Field Ω] [Algebra K Ω]
    (O : ValuationSubring Ω) (hO : ∀ c : K, algebraMap K Ω c ∈ O) {z : Ω}
    (hz : IsAlgebraic K z) : z ∈ O := by
  obtain ⟨p, hm, hp⟩ := hz.isIntegral
  let g : K →+* O := (algebraMap K Ω).codRestrict O hO
  have hg : (algebraMap O Ω).comp g = algebraMap K Ω := RingHom.ext fun _ => rfl
  have hint : IsIntegral O z := ⟨p.map g, hm.map g, by rw [eval₂_map, hg]; exact hp⟩
  have hWitness : O.valuation.Integers O :=
    ⟨Subtype.val_injective, fun x => (O.valuation_le_one_iff x).2 x.2,
      fun {x} h => ⟨⟨x, (O.valuation_le_one_iff x).1 h⟩, rfl⟩⟩
  exact (O.valuation_le_one_iff z).1 (hWitness.mem_of_integral hint)

theorem exists_derivation_change_module {K : Type} [Field K] [CharZero K] (m m' : Module ℚ K)
    (D : @Derivation ℚ K K _ _ _ _ _ m) :
    ∃ D' : @Derivation ℚ K K _ _ _ _ _ m', ∀ z, D' z = D z := by
  obtain rfl : m = m' := Subsingleton.elim _ _
  exact ⟨D, fun _ => rfl⟩

theorem taylor_eq_C_add_X_of_deriv_one {K : Type} [Field K] [CharZero K] (D : Derivation ℚ K K)
    (τ : K →+* PowerSeries K) (hτ : ∀ z n, PowerSeries.coeff n (τ z) = D^[n] z / n.factorial)
    {x : K} (hx : D x = 1) : τ x = PowerSeries.C x + PowerSeries.X := by
  ext m
  rw [hτ]
  rcases m with _ | _ | m
  · simp
  · simp [hx]
  · rw [Function.iterate_succ_apply, hx, Function.iterate_succ_apply, D.map_one_eq_zero,
      Function.iterate_fixed (map_zero D)]
    simp [PowerSeries.coeff_X]

theorem taylor_eq_C_of_deriv_zero {K : Type} [Field K] [CharZero K] (D : Derivation ℚ K K)
    (τ : K →+* PowerSeries K) (hτ : ∀ z n, PowerSeries.coeff n (τ z) = D^[n] z / n.factorial)
    {t : K} (ht : D t = 0) : τ t = PowerSeries.C t := by
  ext m
  rw [hτ]
  rcases m with _ | m
  · simp
  · rw [Function.iterate_succ_apply, ht, Function.iterate_fixed (map_zero D)]
    simp

theorem exists_rat_evalEval_ne_zero {g : BivariateRatPolynomial} (hg : g ≠ 0) : ∃ a b : ℚ, g.evalEval a b ≠ 0 := by
  by_contra! h
  apply hg
  ext m : 1
  apply Polynomial.funext
  intro a
  have h0 : g.map (evalRingHom a) = 0 := Polynomial.funext fun b => by
    rw [map_evalRingHom_eval, h, eval_zero]
  have := congrArg (fun p => p.coeff m) h0
  simpa [coeff_map] using this

theorem exists_common_denominator_pair (x' y' : E) :
    ∃ p q r : BivariateRatPolynomial, r ≠ 0 ∧ ι p = x' * ι r ∧ ι q = y' * ι r := by
  obtain ⟨p₁, r₁, hr₁, rfl⟩ := IsFractionRing.div_surjective (A := BivariateRatPolynomial) x'
  obtain ⟨q₁, r₂, hr₂, rfl⟩ := IsFractionRing.div_surjective (A := BivariateRatPolynomial) y'
  have h₁ : algebraMap BivariateRatPolynomial E r₁ ≠ 0 := IsFractionRing.to_map_ne_zero_of_mem_nonZeroDivisors hr₁
  have h₂ : algebraMap BivariateRatPolynomial E r₂ ≠ 0 := IsFractionRing.to_map_ne_zero_of_mem_nonZeroDivisors hr₂
  refine ⟨p₁ * r₂, q₁ * r₁, r₁ * r₂,
    mul_ne_zero (nonZeroDivisors.ne_zero hr₁) (nonZeroDivisors.ne_zero hr₂), ?_, ?_⟩ <;>
  · simp only [ι, map_mul]
    field_simp

theorem not_injective_of_distinct_solution (f : BivariateRatPolynomial) {x' y' : E} (h : (bivariateBaseChange E f).evalEval x' y' = ι f)
    (hNonzero : (x', y') ≠ (ι (C X), ι X)) : ¬ Function.Injective (ev f) := by
  obtain ⟨p, q, r, hr, hp, hq⟩ := exists_common_denominator_pair x' y'
  have hIota7 : ι r ≠ 0 := fun h0 => hr (IsFractionRing.injective BivariateRatPolynomial E (h0.trans (map_zero _).symm))
  have hDist8 : r * (p - C X * r) ≠ 0 ∨ r * (q - X * r) ≠ 0 := by
    by_contra! h0
    rcases h0 with ⟨h₁, h₂⟩
    rw [mul_eq_zero, sub_eq_zero] at h₁ h₂
    apply hNonzero
    have e₁ : x' = ι (C X) := by
      rcases h₁ with h₁ | h₁
      · exact absurd h₁ hr
      · apply mul_right_cancel₀ hIota7
        rw [← hp, h₁]
        simp [ι]
    have e₂ : y' = ι X := by
      rcases h₂ with h₂ | h₂
      · exact absurd h₂ hr
      · apply mul_right_cancel₀ hIota7
        rw [← hq, h₂]
        simp [ι]
    rw [e₁, e₂]
  obtain ⟨a, b, hra, hab⟩ : ∃ a b : ℚ, r.evalEval a b ≠ 0 ∧
      ((p - C X * r).evalEval a b ≠ 0 ∨ (q - X * r).evalEval a b ≠ 0) := by
    rcases hDist8 with h0 | h0
    · obtain ⟨a, b, h1⟩ := exists_rat_evalEval_ne_zero h0
      rw [evalEval_mul, mul_ne_zero_iff] at h1
      exact ⟨a, b, h1.1, Or.inl h1.2⟩
    · obtain ⟨a, b, h1⟩ := exists_rat_evalEval_ne_zero h0
      rw [evalEval_mul, mul_ne_zero_iff] at h1
      exact ⟨a, b, h1.1, Or.inr h1.2⟩
  let M : Submonoid BivariateRatPolynomial := Submonoid.powers r
  let L := Localization M
  have hMapInjective4 : Function.Injective (algebraMap BivariateRatPolynomial L) :=
    IsLocalization.injective L (powers_le_nonZeroDivisors_of_noZeroDivisors hr)
  have hg4 : ∀ s : M, IsUnit (algebraMap BivariateRatPolynomial E s) := fun s => by
    obtain ⟨m, hm⟩ := s.2
    rw [← hm, map_pow]
    exact (IsUnit.mk0 _ hIota7).pow m
  have hUnitEval : ∀ s : M, IsUnit (evalEvalRingHom a b s) := fun s => by
    obtain ⟨m, hm⟩ := s.2
    rw [← hm, map_pow]
    exact (IsUnit.mk0 _ hra).pow m
  let ψ : L →+* E := IsLocalization.lift (M := M) (S := L) hg4
  let σ : L →+* ℚ := IsLocalization.lift (M := M) (S := L) hUnitEval
  have hPsiInjective : Function.Injective ψ :=
    (IsLocalization.lift_injective_iff hg4).2 fun u v =>
      hMapInjective4.eq_iff.trans (IsFractionRing.injective BivariateRatPolynomial E).eq_iff.symm
  let X' : L := IsLocalization.mk' L p (⟨r, Submonoid.mem_powers r⟩ : M)
  let Y' : L := IsLocalization.mk' L q (⟨r, Submonoid.mem_powers r⟩ : M)
  have hPsiX : ψ X' = x' := (IsLocalization.lift_mk'_spec _ _ _ _).2 (by rw [mul_comm]; exact hp)
  have hPsiImage2 : ψ Y' = y' := (IsLocalization.lift_mk'_spec _ _ _ _).2 (by rw [mul_comm]; exact hq)
  have hSigmaX2 : σ X' = p.evalEval a b / r.evalEval a b :=
    (IsLocalization.lift_mk'_spec _ _ _ _).2 (by simp [mul_div_cancel₀ _ hra])
  have hSigmaY2 : σ Y' = q.evalEval a b / r.evalEval a b :=
    (IsLocalization.lift_mk'_spec _ _ _ _).2 (by simp [mul_div_cancel₀ _ hra])
  have hL : (bivariateBaseChange L f).evalEval X' Y' = algebraMap BivariateRatPolynomial L f := by
    apply hPsiInjective
    have h1 := evalEval_saturatedMap_eq (K := E) (ψ.comp ((evalEvalRingHom X' Y').comp (bivariateBaseChange L))) x' y'
      (by simp [hPsiX]) (by simp [hPsiImage2]) f
    rw [IsLocalization.lift_eq]
    exact h1.symm.trans h
  have h1 : f.evalEval (σ X') (σ Y') = σ ((bivariateBaseChange L f).evalEval X' Y') :=
    RingHom.congr_fun (binaryPolynomial_ringHom_ext (u := evalEvalRingHom (σ X') (σ Y'))
      (v := σ.comp ((evalEvalRingHom X' Y').comp (bivariateBaseChange L))) (by simp) (by simp)) f
  have h2 : σ (algebraMap BivariateRatPolynomial L f) = f.evalEval a b := IsLocalization.lift_eq hUnitEval f
  have hVal2 : ev f (σ X', σ Y') = ev f (a, b) := by
    change f.evalEval (σ X') (σ Y') = f.evalEval a b
    rw [h1, hL, h2]
  intro hinj
  have h3 := Prod.ext_iff.1 (hinj hVal2)
  simp only [hSigmaX2, hSigmaY2] at h3
  rw [div_eq_iff hra, div_eq_iff hra] at h3
  rcases hab with h4 | h4
  · apply h4
    simp [evalEval_C, h3.1]
  · apply h4
    simp [h3.2]

end BoundedFamilyReduction

open BoundedFamilyReduction in
theorem bounded_family_reduction2 : BoundedFamilyReduction := by
  intro hRefinement auxiliary_alternative hPR hQR hCore2 hLP f φ hm hC hBControl
  obtain ⟨hli, ⟨i₀, hi₀⟩, hUpperEstimate⟩ := hBControl
  have hd : 1 ≤ f.natDegree := Nat.one_le_iff_ne_zero.2 fun h0 => (h0 ▸ i₀).elim0
  obtain ⟨n, hn⟩ : ∃ n, f.natDegree = n + 1 := ⟨f.natDegree - 1, by omega⟩
  obtain ⟨D₀, hWitness31, -, hRefinedSpec⟩ := hRefinement f hd hC
  obtain ⟨D, hD⟩ := exists_derivation_change_module (K := E) _ Algebra.toModule D₀
  have hCoeff2 : D (ι (C X)) = 1 := by rw [hD, hWitness31]
  have hAuxiliary2 : ∀ z, D z = 0 ↔ z ∈ ℚ⟮ι f⟯ := fun z => by rw [hD, hRefinedSpec]
  let φ' : Fin (n + 1) → BivariateRatPolynomial := fun i => φ (Fin.cast hn.symm i)
  have hLinIndep : LinearIndependent ℚ⟮ι f⟯ fun i => ι (φ' i) :=
    hli.comp (Fin.cast hn.symm) (Fin.cast_injective _)
  obtain ⟨c, hc₁, hc₂, hc₃⟩ := auxiliary_alternative E D ℚ⟮ι f⟯ n (fun i => ι (φ' i)) hAuxiliary2 hLinIndep
  obtain ⟨τ, hτ⟩ := hCore2 E D
  have hTauEstimate := taylor_eq_C_add_X_of_deriv_one D τ hτ hCoeff2
  have hTauAux14 : τ (ι f) = PowerSeries.C (ι f) :=
    taylor_eq_C_of_deriv_zero D τ hτ ((hAuxiliary2 _).2 (mem_adjoin_simple_self ℚ (ι f)))
  have hTauSize : ∀ g : BivariateRatPolynomial, aevalAeval (τ (ι (C X))) (τ (ι X)) (bivariateBaseChange E g) = τ (ι g) := fun g =>
    aevalAeval_saturatedMap_eq (τ.comp (algebraMap BivariateRatPolynomial E)) _ _ rfl rfl g
  have hη : PowerSeries.constantCoeff (τ (ι X)) = ι X := by
    rw [← PowerSeries.coeff_zero_eq_constantCoeff_apply, hτ]
    simp
  let F : E[X][X] := bivariateBaseChange E f - C (C (ι f))
  let Φ : E[X][X] := ∑ i, C (C (c i)) * bivariateBaseChange E (φ' i)
  have hMul1 : (bivariateBaseChange E f).Monic := hm.map _
  have hDegreeFormula2 : (bivariateBaseChange E f).natDegree = n + 1 := by
    rw [← hn]
    exact hm.natDegree_map _
  have hDegLt : F.natDegree = n + 1 := by
    rw [natDegree_sub_eq_left_of_natDegree_lt (by rw [natDegree_C, hDegreeFormula2]; omega), hDegreeFormula2]
  have hFAux2 : F.Monic := hMul1.sub_of_left (degree_C_le.trans_lt (by
    rw [degree_eq_natDegree hMul1.ne_zero, hDegreeFormula2]
    exact_mod_cast Nat.succ_pos n))
  have hF0 : aevalAeval (PowerSeries.C (ι (C X)) + PowerSeries.X) (τ (ι X)) F = 0 := by
    rw [← hTauEstimate]
    simp only [F, map_sub, hTauSize, hTauAux14, aevalAeval_C, aeval_C, PowerSeries.algebraMap_eq, sub_self]
  have hDerivative : (derivative F).evalEval (ι (C X)) (PowerSeries.constantCoeff (τ (ι X))) ≠ 0 := by
    have h1 : derivative F = bivariateBaseChange E (derivative f) := by
      simp [F, bivariateBaseChange, derivative_map]
    rw [hη, h1, evalEval_saturatedMap_eq (algebraMap BivariateRatPolynomial E) (ι (C X)) (ι X) rfl rfl]
    intro h0
    have h2 := derivative_eq_zero.1
      (IsFractionRing.injective BivariateRatPolynomial E (h0.trans (map_zero _).symm))
    omega
  have hcoeff : ∀ j, PowerSeries.coeff j (aevalAeval (τ (ι (C X))) (τ (ι X)) Φ) =
      (∑ i, c i * D^[j] (ι (φ' i))) / j.factorial := by
    intro j
    simp only [Φ, map_sum, map_mul, aevalAeval_C, aeval_C, hTauSize, PowerSeries.algebraMap_eq,
      PowerSeries.coeff_C_mul, hτ, Finset.sum_div, mul_div_assoc]
  have hValEq : (aevalAeval (PowerSeries.C (ι (C X)) + PowerSeries.X) (τ (ι X)) Φ).order = n := by
    rw [← hTauEstimate, PowerSeries.order_eq_nat]
    refine ⟨?_, fun j hj => ?_⟩
    · rw [hcoeff]
      exact div_ne_zero hc₂ (by exact_mod_cast n.factorial_ne_zero)
    · rw [hcoeff, hc₁ j hj, zero_div]
  have hunit : ∀ (Ω : Type) [Field Ω] [CharZero Ω] [IsAlgClosed Ω] [Algebra E Ω]
      (O : ValuationSubring Ω) (x₀ ρ : Ω), (∀ c : E, algebraMap E Ω c ∈ O) → x₀ ∉ O →
      aevalAeval x₀ ρ F = 0 → O.valuation (aevalAeval x₀ ρ Φ / x₀) = 1 := by
    intro Ω _ _ _ _ O x₀ ρ hO hx hF
    have hQ : ∀ g : BivariateRatPolynomial, aevalAeval x₀ ρ (bivariateBaseChange E g) = aevalAeval x₀ ρ g := fun g =>
      aevalAeval_saturatedMap_eq (aevalAeval x₀ ρ : BivariateRatPolynomial →ₐ[ℚ] Ω).toRingHom x₀ ρ (by simp) (by simp) g
    have hfx : aevalAeval x₀ ρ f = algebraMap E Ω (ι f) := by
      rw [← hQ, ← sub_eq_zero]
      simpa [F] using hF
    have hx0 : x₀ ≠ 0 := fun h0 => hx (h0 ▸ O.zero_mem)
    choose γ hGamma10 hGammaNorm using fun i : Fin (n + 1) =>
      hPR f (φ' i) hm hd (hUpperEstimate _) Ω O x₀ ρ hO hx hfx
    have hGamma : γ ≠ 0 := by
      intro h0
      have h1 := hGammaNorm (Fin.cast hn i₀)
      have h2 : φ' (Fin.cast hn i₀) = C X := by
        simp only [φ']
        rw [← hi₀]
        rfl
      rw [h2, aevalAeval_X, div_self hx0, h0, Pi.zero_apply, sub_zero, map_one] at h1
      exact lt_irrefl _ h1
    have hZero := hc₃ Ω γ hGamma hGamma10
    set z := ∑ i, algebraMap E Ω (c i) * γ i with hz
    have hNormLe6 : z ∈ algebraicClosure E Ω := sum_mem fun i _ =>
      mul_mem (IntermediateField.algebraMap_mem _ _)
        ((mem_algebraicClosure_iff (F := E)).2 ((hGamma10 i).tower_top (L := E)))
    have hEvalMem3 : z ∈ O := mem_of_isAlgebraic O hO ((mem_algebraicClosure_iff).1 hNormLe6)
    have hInvZMem : z⁻¹ ∈ O := mem_of_isAlgebraic O hO ((mem_algebraicClosure_iff).1 (inv_mem hNormLe6))
    have hValNe : O.valuation z = 1 :=
      (O.valuation_eq_one_iff ⟨z, hEvalMem3⟩).1
        (IsUnit.of_mul_eq_one ⟨z⁻¹, hInvZMem⟩ (Subtype.ext (mul_inv_cancel₀ hZero)))
    have hsplit : aevalAeval x₀ ρ Φ / x₀ = z + ∑ i, algebraMap E Ω (c i) *
        (aevalAeval x₀ ρ (φ' i) / x₀ - γ i) := by
      simp only [Φ, map_sum, map_mul, aevalAeval_C, aeval_C, hQ, Finset.sum_div, hz,
        ← Finset.sum_add_distrib]
      exact Finset.sum_congr rfl fun i _ => by ring
    have hw : O.valuation (∑ i, algebraMap E Ω (c i) * (aevalAeval x₀ ρ (φ' i) / x₀ - γ i)) < 1 :=
      O.valuation.map_sum_lt one_ne_zero fun i _ => by
        rw [map_mul]
        exact mul_lt_of_le_one_of_lt ((O.valuation_le_one_iff _).2 (hO _)) (hGammaNorm i)
    rw [hsplit, Valuation.map_add_eq_of_lt_left _ (hValNe ▸ hw), hValNe]
  have hrank : Module.finrank E (E[X][X] ⧸ Ideal.span {F, Φ}) = n + 1 :=
    (hQR E F Φ hFAux2 hunit).trans hDegLt
  obtain ⟨x', y', hxy, hNonzero⟩ := hLP E F Φ (ι (C X)) (τ (ι X)) n hF0 hDerivative hValEq hrank
  rw [hη] at hNonzero
  refine not_injective_of_distinct_solution f ?_ hNonzero
  rw [← sub_eq_zero]
  simpa [F, evalEval_C] using hxy

end ArithmeticCore.Deduction2.RationalValues2
