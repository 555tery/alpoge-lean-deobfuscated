/- Reading edition
Proves a formal implicit-function Hensel lifting lemma in multivariate complex power
series for simple roots of integer polynomials, and uses it to establish the power-series
lifting interface from polynomial code operations.
-/

import P.Arithmetic.P.PolynomialSpecializationAndPowerSeries

noncomputable section

namespace ArithmeticCore.SearchHeights2.RealizationExistenceStep

open MvPolynomial V.SchemeSetting2

theorem exists_power_series_lift_of_simple_root {n : ℕ} (p : MvPolynomial ℕ ℤ) (w : ℕ → ℂ) (a : ℂ)
    (u : ℕ → MvPowerSeries (Fin n) ℂ)
    (hu : ∀ l, u l - MvPowerSeries.C (w l) ∈ Ideal.span (Set.range MvPowerSeries.X))
    (h₀ : aeval (prepend a w) p = 0) (h₁ : aeval (prepend a w) (pderiv 0 p) ≠ 0) :
    ∃ b : MvPowerSeries (Fin n) ℂ, aeval (prepend b u) p = 0 ∧ MvPowerSeries.constantCoeff b = a := by
  set I : Ideal (MvPowerSeries (Fin n) ℂ) := Ideal.span (Set.range MvPowerSeries.X)
  have hI : ∀ c ∈ I, MvPowerSeries.constantCoeff c = 0 := by
    intro c hc
    refine (Ideal.span_le (I := RingHom.ker MvPowerSeries.constantCoeff)).2 ?_ hc
    rintro _ ⟨l, rfl⟩
    simp
  have hw : ∀ l, MvPowerSeries.constantCoeff (u l) = w l := by
    intro l
    have := hI _ (hu l)
    rwa [map_sub, MvPowerSeries.constantCoeff_C, sub_eq_zero] at this
  have hc : (⇑MvPowerSeries.constantCoeff ∘ prepend (MvPowerSeries.C a) u) = prepend a w := by
    funext l
    cases l with
    | zero => simp
    | succ l => exact hw l
  have hm : (⇑(Ideal.Quotient.mk I) ∘ prepend (MvPowerSeries.C a) u) =
      ⇑((Ideal.Quotient.mk I).comp MvPowerSeries.C) ∘ prepend a w := by
    funext l
    cases l with
    | zero => rfl
    | succ l => exact Ideal.Quotient.eq.2 (hu l)
  have h₁' : (aeval (prepend Polynomial.X fun l => Polynomial.C (u l)) p).eval (MvPowerSeries.C a) ∈
      I := by
    rw [← Ideal.Quotient.eq_zero_iff_mem, eval_aeval_prepend_X, ringHom_comp_aeval, hm,
      ← ringHom_comp_aeval ((Ideal.Quotient.mk I).comp MvPowerSeries.C), h₀, map_zero]
  have h₂' : IsUnit (Ideal.Quotient.mk I ((Polynomial.derivative
      (aeval (prepend Polynomial.X fun l => Polynomial.C (u l)) p)).eval (MvPowerSeries.C a))) := by
    refine IsUnit.map _ ?_
    rw [derivative_aeval_prepend_X, eval_aeval_prepend_X, MvPowerSeries.isUnit_iff_constantCoeff,
      ringHom_comp_aeval, hc]
    exact isUnit_iff_ne_zero.2 h₁
  obtain ⟨b, hb, hb'⟩ := exists_root_of_derivative_unit_mod I _ _ h₁' h₂'
  refine ⟨b, ?_, ?_⟩
  · rw [← eval_aeval_prepend_X]
    exact hb
  · have := hI _ hb'
    rwa [map_sub, MvPowerSeries.constantCoeff_C, sub_eq_zero] at this

theorem _root_.ArithmeticCore.SearchHeights2.power_series_hensel_lift_spec : RealizationExistenceStep := by
  intro hC N T Q x hT hTAux hR
  classical
  have : IsDomain (MvPowerSeries (Fin T.length) ℂ) := NoZeroDivisors.to_isDomain _
  let t : Fin T.length → MvPowerSeries (Fin T.length) ℂ :=
    fun l => MvPowerSeries.C (x (T.get l)) + MvPowerSeries.X l
  let u : ℕ → MvPowerSeries (Fin T.length) ℂ := fun l => if h : l < T.length then t ⟨l, h⟩ else 0
  have hu : ∀ l, u l - MvPowerSeries.C (selectCoordinates T x l) ∈ Ideal.span (Set.range MvPowerSeries.X) := by
    intro l
    by_cases h : l < T.length
    · have hp : selectCoordinates T x l = x (T.get ⟨l, h⟩) := by simp [selectCoordinates, h]
      simp only [u, h, ↓reduceDIte, hp, t, add_sub_cancel_left]
      exact Ideal.subset_span ⟨_, rfl⟩
    · have hp : selectCoordinates T x l = 0 := by simp [selectCoordinates, h]
      simp [u, h, hp]
  have hcu : (⇑MvPowerSeries.constantCoeff ∘ u) = selectCoordinates T x := by
    funext l
    by_cases h : l < T.length
    · simp [u, h, t, selectCoordinates]
    · simp [u, h, selectCoordinates]
  have hRoot5 : ∀ i, i < N → i ∉ T → ∃ b : MvPowerSeries (Fin T.length) ℂ,
      aeval (prepend b u) (SearchProcedure2.val (X : ℕ → MvPolynomial ℕ ℤ) (Q.getD i [])) = 0 ∧ MvPowerSeries.constantCoeff b = x i := by
    intro i hi hiAux2
    obtain ⟨h₀, h₁⟩ := (hR i hi).resolve_left hiAux2
    rw [val_eq_aeval_val_x hC] at h₀
    rw [val_eq_aeval_val_x hC, derivative_val_x_eq_pderiv hC] at h₁
    exact exists_power_series_lift_of_simple_root _ _ _ u hu h₀ h₁
  choose! φ hφ hφ' using hRoot5
  let Φ : ℕ → MvPowerSeries (Fin T.length) ℂ := fun i =>
    if h : i ∈ T then t ⟨T.idxOf i, List.idxOf_lt_length_iff.2 h⟩ else φ i
  have hPhiSpec19 : ∀ l : Fin T.length, Φ (T.get l) = t l := by
    intro l
    simp only [Φ, List.get_mem, ↓reduceDIte]
    exact congrArg t (Fin.ext (List.get_idxOf hT l))
  have hPick : selectCoordinates T Φ = u := by
    funext l
    by_cases h : l < T.length
    · rw [show u l = t ⟨l, h⟩ by simp [u, h], ← hPhiSpec19]
      simp [selectCoordinates, h]
    · simp [selectCoordinates, u, h]
  have hconst : ∀ i < N, MvPowerSeries.constantCoeff (Φ i) = x i := by
    intro i hi
    by_cases hiAux2 : i ∈ T
    · simp only [Φ, hiAux2, ↓reduceDIte, t, map_add, MvPowerSeries.constantCoeff_C,
        MvPowerSeries.constantCoeff_X, add_zero]
      exact congrArg x (List.idxOf_get _)
    · simp only [Φ, hiAux2, ↓reduceDIte]
      exact hφ' i hi hiAux2
  have := RingHom.ker_isPrime
    (aeval Φ : MvPolynomial ℕ ℚ →ₐ[ℚ] MvPowerSeries (Fin T.length) ℂ).toRingHom
  obtain ⟨z, hz⟩ := exists_complex_point_ker_eq_prime (RingHom.ker
    (aeval Φ : MvPolynomial ℕ ℚ →ₐ[ℚ] MvPowerSeries (Fin T.length) ℂ).toRingHom)
  have hz' : ∀ f : MvPolynomial ℕ ℤ, aeval z f = 0 ↔ aeval Φ f = 0 := by
    intro f
    rw [← MvPolynomial.aeval_map_algebraMap (A := ℚ) z f, hz, RingHom.mem_ker,
      AlgHom.toRingHom_eq_coe, AlgHom.coe_toRingHom, MvPolynomial.aeval_map_algebraMap]
  refine ⟨z, ?_, ?_, ?_⟩
  ·
    rw [SelectedAlgebraicIndependent, algebraicIndependent_iff]
    intro g hg
    have h : aeval Φ (rename T.get g) = 0 := by
      have := (hz (rename T.get g)).1 (by rw [aeval_rename]; exact hg)
      simpa using this
    rw [aeval_rename] at h
    have hΦ : Φ ∘ T.get = t := funext hPhiSpec19
    rw [hΦ] at h
    exact (algebraicIndependent_iff.1 (algIndep_shifted_mvPowerSeries_X fun l => x (T.get l))) g h
  ·
    intro i hi
    by_cases hiAux2 : i ∈ T
    · exact Or.inl hiAux2
    have hFactorEval : Φ i = φ i := by simp [Φ, hiAux2]
    refine Or.inr ⟨?_, ?_⟩
    · rw [val_eq_aeval_val_x hC, aeval_prepend_select_eq_bind, hz', ← aeval_prepend_select_eq_bind, hPick, hFactorEval]
      exact hφ i hi hiAux2
    · rw [val_eq_aeval_val_x hC, aeval_prepend_select_eq_bind, Ne, hz', ← aeval_prepend_select_eq_bind, hPick, derivative_val_x_eq_pderiv hC]
      intro h0
      have := congrArg MvPowerSeries.constantCoeff h0
      rw [ringHom_comp_aeval, map_zero, comp_prepend, hconst i hi, hcu] at this
      have h₂ := ((hR i hi).resolve_left hiAux2).2
      rw [val_eq_aeval_val_x hC, derivative_val_x_eq_pderiv hC] at h₂
      exact h₂ this
  ·
    intro f hf
    have h : aeval Φ (rename (Fin.val : Fin N → ℕ) f) = 0 := by
      rw [← hz', aeval_rename]
      exact hf
    have := congrArg MvPowerSeries.constantCoeff h
    rw [ringHom_comp_aeval, map_zero, aeval_rename] at this
    have hFun : ((⇑MvPowerSeries.constantCoeff ∘ Φ) ∘ Fin.val) = fun i : Fin N => x i :=
      funext fun i => hconst i i.2
    rwa [hFun] at this

end ArithmeticCore.SearchHeights2.RealizationExistenceStep
