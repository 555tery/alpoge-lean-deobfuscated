/- Reading edition
Collects ideal facts over ℚ and specialized fields, including saturation after inverting
integers, kernels of rational evaluation, and regularity of a multiplier modulo a fiber
ideal near a simple root.
-/

module
public import P.Arithmetic.S.SpecializingMinimalPolynomialCharts

@[expose] public section

noncomputable section
namespace ArithmeticCore.Specialization12.SpecializationChart
open MvPolynomial ArithmeticCore.V.Vojta
open scoped Nat

section Helpers
variable {ι : Type}

theorem bounded_mono180 {σ : Type} {g g' : ℕ} (h : g ≤ g') {P : MvPolynomial σ ℤ} (hP : Bounded2 g P) :
    Bounded2 g' P :=
  ⟨hP.1.trans h, hP.2.trans (Nat.pow_le_pow_right two_pos h)⟩

theorem mem_of_nsmul_mem {Λ : Type} [Field Λ] {I : Ideal (MvPolynomial ι Λ)} {n : ℕ} (hn : (n : Λ) ≠ 0)
    {y : MvPolynomial ι Λ} (hy : n • y ∈ I) : y ∈ I := by
  have hC : (n : MvPolynomial ι Λ) = C (n : Λ) := (map_natCast C n).symm
  have h : y = C (n : Λ)⁻¹ * (n • y) := by
    rw [nsmul_eq_mul, hC, ← mul_assoc, ← map_mul, inv_mul_cancel₀ hn, map_one, one_mul]
  rw [h]
  exact I.mul_mem_left _ hy

theorem aeval_intMap_rat {K : Type} [Field K] [CharZero K] (w : ι → K) (F : MvPolynomial ι ℤ) :
    aeval w (castPoly2 ℚ F) = aeval w F := by
  rw [castPoly2, ← algebraMap_int_eq, MvPolynomial.aeval_map_algebraMap]

theorem map_span_range_intMap (Λ : Type) [CommRing Λ] {κ : Type} (f : κ → MvPolynomial ι ℤ) :
    (Ideal.span (Set.range f)).map (castPoly2 Λ) = castIdeal Λ f := by
  rw [Ideal.map_span, castIdeal, ← Set.range_comp]
  rfl

theorem map_ideal_eq_span_of_saturated {Λ κ : Type} [Field Λ] (I : Ideal (MvPolynomial ι ℤ)) (f : κ → MvPolynomial ι ℤ)
    (N : ℕ) (hf : ∀ j, f j ∈ I) (hI : ∀ F ∈ I, ∃ a : ℕ, N ^ a • F ∈ Ideal.span (Set.range f))
    (hN : (N : Λ) ≠ 0) : I.map (castPoly2 Λ) = castIdeal Λ f := by
  apply le_antisymm
  · rw [Ideal.map_le_iff_le_comap]
    intro F hF
    obtain ⟨a, ha⟩ := hI F hF
    have h := Ideal.mem_map_of_mem (castPoly2 Λ) ha
    rw [map_span_range_intMap, map_nsmul] at h
    exact Ideal.mem_comap.mpr (mem_of_nsmul_mem (by rw [Nat.cast_pow]; exact pow_ne_zero a hN) h)
  · rw [← map_span_range_intMap]
    exact Ideal.map_mono (Ideal.span_le.mpr (Set.range_subset_iff.mpr hf))

theorem exists_int_clear_denominators2 (F : MvPolynomial ι ℚ) :
    ∃ (d : ℕ) (F' : MvPolynomial ι ℤ), 0 < d ∧ castPoly2 ℚ F' = (d : MvPolynomial ι ℚ) * F := by
  induction F using MvPolynomial.induction_on' with
  | monomial m q =>
    refine ⟨q.den, monomial m q.num, q.den_pos, ?_⟩
    rw [castPoly2, map_monomial, ← map_natCast (C : ℚ →+* MvPolynomial ι ℚ), C_mul_monomial]
    congr 1
    simp [mul_comm, Rat.mul_den_eq_num]
  | add F₁ F₂ h₁ h₂ =>
    obtain ⟨d₁, F₁', hd₁, e₁⟩ := h₁
    obtain ⟨d₂, F₂', hd₂, e₂⟩ := h₂
    refine ⟨d₁ * d₂, (d₂ : MvPolynomial ι ℤ) * F₁' + (d₁ : MvPolynomial ι ℤ) * F₂', Nat.mul_pos hd₁ hd₂, ?_⟩
    rw [map_add, map_mul, map_mul, map_natCast, map_natCast, e₁, e₂]
    push_cast
    ring

theorem ker_aeval_rat_eq_map {K : Type} [Field K] [CharZero K] (w : ι → K) :
    RingHom.ker (aeval w : MvPolynomial ι ℚ →ₐ[ℚ] K) = (differenceChartEquations w).map (castPoly2 ℚ) := by
  apply le_antisymm
  · intro F hF
    obtain ⟨d, F', hd, e⟩ := exists_int_clear_denominators2 F
    have hF' : F' ∈ differenceChartEquations w := by
      refine RingHom.mem_ker.mpr ?_
      rw [← aeval_intMap_rat, e, map_mul, RingHom.mem_ker.mp hF, mul_zero]
    have h := Ideal.mem_map_of_mem (castPoly2 ℚ) hF'
    rw [e, ← nsmul_eq_mul] at h
    exact mem_of_nsmul_mem (Nat.cast_ne_zero.mpr hd.ne') h
  · rw [Ideal.map_le_iff_le_comap]
    intro F hF
    refine Ideal.mem_comap.mpr (RingHom.mem_ker.mpr ?_)
    rw [aeval_intMap_rat]
    exact RingHom.mem_ker.mp hF

theorem span_sum_elim_unit (Λ : Type) [CommRing Λ] {κ : Type} (f : κ → MvPolynomial ι ℤ)
    (h₀ : MvPolynomial ι ℤ) :
    castIdeal Λ (Sum.elim f fun _ : Unit => h₀) = castIdeal Λ f ⊔ Ideal.span {castPoly2 Λ h₀} := by
  have e : (fun j => castPoly2 Λ (Sum.elim f (fun _ : Unit => h₀) j)) =
      Sum.elim (fun j => castPoly2 Λ (f j)) (fun _ : Unit => castPoly2 Λ h₀) := by
    funext j
    cases j <;> rfl
  unfold castIdeal
  rw [e, Set.Sum.elim_range, Set.range_const, Ideal.span_union]

theorem mem_sup_of_regular_mul_simple_root {k : Type} [Field k] (A : Ideal (MvPolynomial ι k)) (U H : MvPolynomial ι k) (ω : k)
    (c : Polynomial k) (hA : ∀ x, H * x ∈ A → x ∈ A) (hcU : Polynomial.aeval U c ∈ A) (hRoot29 : c.IsRoot ω)
    (hc' : (Polynomial.derivative c).eval ω ≠ 0) (x : MvPolynomial ι k)
    (hx : H * x ∈ A ⊔ Ideal.span {U - C ω}) : x ∈ A ⊔ Ideal.span {U - C ω} := by
  obtain ⟨r, rfl⟩ : ∃ r, (Polynomial.X - Polynomial.C ω) * r = c :=
    ⟨_, Polynomial.mul_divByMonic_eq_iff_isRoot.mpr hRoot29⟩
  have hEvalNe7 : r.eval ω ≠ 0 := by simpa [Polynomial.derivative_mul] using hc'
  have hRangeEq : Polynomial.aeval U ((Polynomial.X - Polynomial.C ω) * r) = (U - C ω) * Polynomial.aeval U r := by
    rw [map_mul, map_sub, Polynomial.aeval_X, Polynomial.aeval_C, MvPolynomial.algebraMap_eq]
  have hdiff : Polynomial.aeval U r - C (r.eval ω) ∈ Ideal.span {U - C ω} := by
    rw [Ideal.mem_span_singleton]
    have h := map_dvd (Polynomial.aeval U) (Polynomial.X_sub_C_dvd_sub_C_eval (a := ω) (p := r))
    simpa [MvPolynomial.algebraMap_eq] using h
  obtain ⟨a, ha, b, hb, hab⟩ := Submodule.mem_sup.mp hx
  obtain ⟨y, rfl⟩ := Ideal.mem_span_singleton'.mp hb
  have hxr : x * Polynomial.aeval U r ∈ A := by
    apply hA
    have e : H * (x * Polynomial.aeval U r) =
        a * Polynomial.aeval U r + y * Polynomial.aeval U ((Polynomial.X - Polynomial.C ω) * r) := by
      linear_combination (-(Polynomial.aeval U r)) * hab - y * hRangeEq
    rw [e]
    exact A.add_mem (A.mul_mem_right _ ha) (A.mul_mem_left _ hcU)
  have hMainBound : C (r.eval ω) * x ∈ A ⊔ Ideal.span {U - C ω} := by
    have e : C (r.eval ω) * x = x * Polynomial.aeval U r - x * (Polynomial.aeval U r - C (r.eval ω)) := by
      ring
    rw [e]
    exact Ideal.sub_mem _ (Ideal.mem_sup_left hxr) (Ideal.mem_sup_right (Ideal.mul_mem_left _ _ hdiff))
  have e : x = C (r.eval ω)⁻¹ * (C (r.eval ω) * x) := by
    rw [← mul_assoc, ← map_mul, inv_mul_cancel₀ hEvalNe7, map_one, one_mul]
  rw [e]
  exact Ideal.mul_mem_left _ _ hMainBound

end Helpers

theorem specialized_regular_mem_sup (G : ℕ → ℕ) (hG : Good G) (hL : PolynomialBoundProperties2 G) (hR : BoundedDifferenceChartEquations G) (E : IndependentParameterField) (g s : ℕ) (ι : Type)
    [Fintype ι] (w : ι → E.K) (u : MvPolynomial ι ℤ) (hw : E.StructuralData g w) (hs : G g + g + 2 ≤ s) (c : Polynomial ℤ)
    (hc : Polynomial.aeval (aeval w u) c = 0) (h₀ h' : MvPolynomial ι ℤ) (hh₀ : Bounded2 s h₀) (hh' : Bounded2 s h')
    (hreg : ∀ x : MvPolynomial ι ℚ, castPoly2 ℚ h' * x ∈
        RingHom.ker (aeval w : MvPolynomial ι ℚ →ₐ[ℚ] E.K) ⊔ Ideal.span {castPoly2 ℚ h₀} →
      x ∈ RingHom.ker (aeval w : MvPolynomial ι ℚ →ₐ[ℚ] E.K) ⊔ Ideal.span {castPoly2 ℚ h₀})
    (k : Type) [Field k] (ω : k) (hk : ((G s)! : k) ≠ 0) (hRoot29 : Polynomial.aeval ω c = 0)
    (hc' : Polynomial.aeval ω (Polynomial.derivative c) ≠ 0) (x : MvPolynomial ι k)
    (hx : castPoly2 k h' * x ∈ stableLead w u ω ⊔ Ideal.span {castPoly2 k h₀}) :
    x ∈ stableLead w u ω ⊔ Ideal.span {castPoly2 k h₀} := by
  obtain ⟨f, hf, hgen⟩ := hR E g ι w hw
  have hgs : G g ≤ G s := hG.1 (by omega)
  have hgGrowth : ((G g)! : k) ≠ 0 := by
    intro h0
    apply hk
    obtain ⟨m, hm⟩ := Nat.factorial_dvd_factorial hgs
    rw [hm, Nat.cast_mul, h0, zero_mul]
  have hQ : ((G g)! : ℚ) ≠ 0 := by positivity
  have ratIntegersEquivInt : RingHom.ker (aeval w : MvPolynomial ι ℚ →ₐ[ℚ] E.K) = castIdeal ℚ f := by
    rw [ker_aeval_rat_eq_map, map_ideal_eq_span_of_saturated _ f _ (fun j => (hf j).1) hgen hQ]
  have hRewrite7 : (differenceChartEquations w).map (castPoly2 k) = castIdeal k f :=
    map_ideal_eq_span_of_saturated _ f _ (fun j => (hf j).1) hgen hgGrowth
  have hcard : Fintype.card ι + Fintype.card (Fin (G g) ⊕ Unit) ≤ s := by
    rw [Fintype.card_sum, Fintype.card_fin, Fintype.card_unit]
    have := hw.2.1
    omega
  have hBounded3 : ∀ j, Bounded2 s (Sum.elim f (fun _ : Unit => h₀) j) := by
    rintro (j | _)
    · exact bounded_mono180 (by omega) (hf j).2
    · exact hh₀
  have hExtendedFamily2 := hL.2.2.2.2.2.2.1 s ι (Fin (G g) ⊕ Unit) (Sum.elim f fun _ : Unit => h₀) h' hcard hBounded3 hh'
    (by rw [span_sum_elim_unit, ← ratIntegersEquivInt]; exact hreg) k (isUnit_iff_ne_zero.mpr hk)
  rw [span_sum_elim_unit, ← hRewrite7] at hExtendedFamily2
  rw [stableLead, sup_right_comm] at hx ⊢
  have hrel : Polynomial.aeval u c ∈ differenceChartEquations w :=
    RingHom.mem_ker.mpr (by rw [← Polynomial.aeval_algHom_apply]; exact hc)
  have hcU : Polynomial.aeval (castPoly2 k u) (c.map (algebraMap ℤ k)) ∈
      (differenceChartEquations w).map (castPoly2 k) ⊔ Ideal.span {castPoly2 k h₀} := by
    apply Ideal.mem_sup_left
    have e : Polynomial.aeval (castPoly2 k u) (c.map (algebraMap ℤ k)) = castPoly2 k (Polynomial.aeval u c) := by
      rw [Polynomial.aeval_map_algebraMap, Polynomial.aeval_def, Polynomial.aeval_def, Polynomial.hom_eval₂]
      congr 1
      exact RingHom.ext_int _ _
    rw [e]
    exact Ideal.mem_map_of_mem _ hrel
  refine mem_sup_of_regular_mul_simple_root _ _ _ ω _ hExtendedFamily2 hcU ?_ ?_ x hx
  · show Polynomial.eval ω (c.map (algebraMap ℤ k)) = 0
    rw [Polynomial.eval_map, ← Polynomial.aeval_def]
    exact hRoot29
  · rw [Polynomial.derivative_map, Polynomial.eval_map, ← Polynomial.aeval_def]
    exact hc'

theorem kernel_sup_regular_of_integral_div {K ι : Type} [Field K] [CharZero K] (w : ι → K) (h h' : MvPolynomial ι ℤ)
    (hh : aeval w h ≠ 0)
    (H : ∀ x ∈ rationalAdjoin w, aeval w h' * x / aeval w h ∈ rationalAdjoin w → x / aeval w h ∈ rationalAdjoin w)
    (x : MvPolynomial ι ℚ)
    (hx : castPoly2 ℚ h' * x ∈ RingHom.ker (aeval w : MvPolynomial ι ℚ →ₐ[ℚ] K) ⊔ Ideal.span {castPoly2 ℚ h}) :
    x ∈ RingHom.ker (aeval w : MvPolynomial ι ℚ →ₐ[ℚ] K) ⊔ Ideal.span {castPoly2 ℚ h} := by
  have key : ∀ F P : MvPolynomial ι ℚ, F ∈ RingHom.ker (aeval w : MvPolynomial ι ℚ →ₐ[ℚ] K) ⊔ Ideal.span {P} ↔
      ∃ y : MvPolynomial ι ℚ, aeval w F = aeval w P * aeval w y := by
    intro F P
    constructor
    · intro hF
      obtain ⟨a, ha, b, hb, rfl⟩ := Submodule.mem_sup.mp hF
      obtain ⟨y, rfl⟩ := Ideal.mem_span_singleton'.mp hb
      refine ⟨y, ?_⟩
      rw [map_add, RingHom.mem_ker.mp ha, map_mul]
      ring
    · rintro ⟨y, hy⟩
      have e : F = (F - P * y) + P * y := by ring
      rw [e]
      refine Ideal.add_mem _ (Ideal.mem_sup_left (RingHom.mem_ker.mpr ?_))
        (Ideal.mem_sup_right (Ideal.mul_mem_right _ _ (Ideal.mem_span_singleton_self _)))
      rw [map_sub, map_mul, hy, sub_self]
  have hrange : ∀ z, z ∈ rationalAdjoin w ↔ ∃ y : MvPolynomial ι ℚ, aeval w y = z := by
    intro z
    rw [rationalAdjoin, Algebra.adjoin_range_eq_range_aeval, AlgHom.mem_range]
  rw [key] at hx ⊢
  obtain ⟨y, hy⟩ := hx
  rw [map_mul, aeval_intMap_rat, aeval_intMap_rat] at hy
  have hxr : aeval w x ∈ rationalAdjoin w := (hrange _).mpr ⟨x, rfl⟩
  have h1 : aeval w h' * aeval w x / aeval w h ∈ rationalAdjoin w := by
    rw [hy, mul_div_cancel_left₀ _ hh]
    exact (hrange _).mpr ⟨y, rfl⟩
  obtain ⟨y', hy'⟩ := (hrange _).mp (H _ hxr h1)
  refine ⟨y', ?_⟩
  rw [aeval_intMap_rat, hy']
  field_simp

end ArithmeticCore.Specialization12.SpecializationChart
