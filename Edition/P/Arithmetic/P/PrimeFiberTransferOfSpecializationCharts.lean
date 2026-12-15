/- Reading edition
Shows a specialization chart built from a minimal polynomial and numerator relations
specializes to any field with a suitable root, and assembles the prime fiber transfer of a
model.
-/

module
public import P.Arithmetic.C.ChartPrimalityCriterion
public import P.Arithmetic.C.ChartHomSpecializationIdentities
public import P.Arithmetic.B.BoundedPrimitiveElementPolynomial
public import P.Arithmetic.S.SimpleRootSpecializationBounds
public import P.Arithmetic.S.SpecializedIdealSaturation
public import P.Arithmetic.F.FactorialCharacteristicAndFiberMaps
public import P.Vojta.G.GrowthIterationAndJumpClosure
public import P.Vojta.B.BoundedIntegerPolynomialClosure

@[expose] public section

noncomputable section
namespace ArithmeticCore.Specialization12
open MvPolynomial ArithmeticCore.V.Vojta SpecializationChart
open scoped Nat

section
variable {K ι : Type} [Field K]

theorem SpecializationChart.specialize6 {d : ℕ} (w : ι → K) (u : MvPolynomial ι ℤ) (base : Fin d → MvPolynomial ι ℤ)
    (P : MvPolynomial ι ℤ) (den : MvPolynomial (Fin d) ℤ) (num : ι → Polynomial (MvPolynomial (Fin d) ℤ))
    (W : Polynomial (MvPolynomial (Option (Fin d)) ℤ))
    (hW : IsSpecializingMinimalPoly (aeval w u) (fun j => aeval w (base j)) (aeval w P) W)
    (hnum : ∀ l, aeval (fun j => aeval w (base j)) den * w l =
      (num l).eval₂ (aeval fun j => aeval w (base j)).toRingHom (aeval w P))
    (k : Type) [Field k] (ω : k) (hω : PreservesIntegerPolynomialRoots (aeval w u) ω) :
    ChartCompatibility (stableLead w u ω) (fun j => castPoly2 k (base j)) (castPoly2 k P) (castPoly2 k den) (fun l => (num l).map (castPoly2 k))
      (W.map (spec k ω)) := by
  have key := chartHom_specialize_eq w (aeval w u) (fun j => aeval w (base j)) (aeval w P) den num W hW hnum k ω hω
  refine ⟨?_, fun l => ?_, fun F hF => ?_, fun j => ?_, ?_⟩
  · have h := intMap_sub_eval_mem_fiber w u base P k ω 0 W (by rw [map_zero, hW.2.2.1])
    simpa using neg_mem h
  · have h := intMap_sub_eval_mem_fiber w u base P k ω (aeval base den * X l) ((num l).map (rename some).toRingHom) (by
      have e1 : ((aeval (R := ℤ) fun o : Option (Fin d) => o.elim (aeval w u) fun j => aeval w (base j)).toRingHom.comp
          (rename (R := ℤ) some).toRingHom) = (aeval fun j => aeval w (base j)).toRingHom := by
        refine MvPolynomial.ringHom_ext (fun a => ?_) (fun j => ?_) <;> simp
      rw [map_mul, aeval_X, evalAtParameters, Polynomial.eval₂_map, e1, ← hnum l, MvPolynomial.comp_aeval_apply])
    rwa [map_mul, intMap_aeval, map_spec_rename_some, map_X] at h
  · have hle : stableLead w u ω ≤ RingHom.ker (chartHom (W.map (spec k ω)) (castPoly2 k den) fun l => (num l).map (castPoly2 k)) := by
      refine sup_le (Ideal.map_le_iff_le_comap.2 fun F hF => ?_) ((Ideal.span_le).2 ?_)
      · rw [Ideal.mem_comap, RingHom.mem_ker, key F 0 (by rw [evalAtParameters, Polynomial.eval₂_zero]; exact hF)]
        rw [Polynomial.map_zero, map_zero]
      · rintro _ rfl
        rw [SetLike.mem_coe, RingHom.mem_ker, map_sub,
          key u (Polynomial.C (X none)) (by simp [evalAtParameters])]
        have hC : chartHom (W.map (spec k ω)) (castPoly2 k den) (fun l => (num l).map (castPoly2 k)) (C ω) =
            toLocalizedQuotient3 (W.map (spec k ω)) (castPoly2 k den) (Polynomial.C (C ω)) := by
          rw [chartHom, MvPolynomial.eval₂Hom_C]; rfl
        rw [hC, Polynomial.map_C, sub_eq_zero]
        simp [spec]
    exact hle hF
  · rw [key (base j) (Polynomial.C (X (some j))) (by simp [evalAtParameters])]
    simp
  · rw [key P Polynomial.X (by simp [evalAtParameters])]
    simp
end

theorem prime_fiber_transfer_of_model : PrimeFiberTransferOfModel := by
  intro G G' hGG' hS hL hExtension3 hR hMZero hIdealEq3 E g ι _ w u Φ hw hu hΦ hdeg hcoeff hPhiMem4 hC k _ ω hk hω
  have hG : Good G := hGG'.1
  have fac : ∀ j ≤ 99, ((G^[j] g)! : k) ≠ 0 := fun j hj =>
    factorial_cast_ne_zero_of_le (hGG'.le (i := j) le_rfl hj) hk
  obtain ⟨M⟩ := hExtension3 E g ι w hw
  have hAevalPhi : Polynomial.aeval (aeval w u) Φ = 0 := by
    rw [Polynomial.aeval_algHom_apply]
    exact RingHom.mem_ker.1 hPhiMem4
  have hζ : IsAlgebraic ℚ (aeval w u) :=
    ⟨Φ.map (algebraMap ℤ ℚ), (hΦ.map _).ne_zero, by rw [Polynomial.aeval_map_algebraMap]; exact hAevalPhi⟩
  obtain ⟨N, W, den, num, -, -, hFrame, hDenHom, hDenAux, hMin2, hnum⟩ :=
    exists_bounded_specializing_minpoly G hG hS hMZero E g ι w u hw hu hζ M
  obtain ⟨c, hcNe2, hc'⟩ := exists_annihilator_with_derivative_ne_zero G hG hS hL E g ι w u Φ hw hu hΦ hdeg hcoeff hPhiMem4 hC
  set P : MvPolynomial ι ℤ := C (N : ℤ) * M.prim
  have hxP : aeval w P = (N : E.K) * aeval w M.prim := by simp [P]
  rw [← hxP] at hMin2 hnum
  have maps := fun (k' : Type) [Field k'] (ω' : k') (hr : PreservesIntegerPolynomialRoots (aeval w u) ω') =>
    specialize6 w u M.base P den num W hMin2 hnum k' ω' hr
  have hRoot5 := specializes_of_prime_fibers w u Φ hΦ hPhiMem4 hC k ω hω
  have hCIrreducible : ∀ ω' : ℂ, Polynomial.aeval ω' Φ = 0 → Irreducible (W.map (spec ℂ ω')) := by
    intro ω' hOmega
    refine (maps ℂ ω' (specializes_of_prime_fibers w u Φ hΦ hPhiMem4 hC ℂ ω' hOmega)).irreducible (hMin2.1.map _) ?_ ?_ (hC ω' hOmega)
    · rw [hMin2.1.natDegree_map]; exact hMin2.2.1
    · exact fun h => hDenAux (MvPolynomial.map_injective _ (Int.castRingHom ℂ).injective_int (by rw [h, map_zero]))
  have ha : g ≤ G^[40] g := hG.le_growth_iterate 40 g
  have hDimLe7 : M.dim ≤ G^[40] g := le_trans M.size.1 (hG.iterate_growth_le_tower (i := 1) (j := 40) (by norm_num) le_rfl)
  have hFactNe : ((G (G^[40] g))! : k) ≠ 0 := by
    rw [← Function.iterate_succ_apply' G 40 g]; exact fac 41 (by norm_num)
  have hirr : Irreducible (W.map (spec k ω)) :=
    hIdealEq3 (G^[40] g) (Fin M.dim) Φ W (by rw [Fintype.card_fin]; exact hDimLe7) (hdeg.trans ha)
      (fun i => (hcoeff i).trans (Nat.pow_le_pow_right (by norm_num) ha)) hMin2.1 hFrame hCIrreducible k ω hFactNe hω
  have hDenNe2 : castPoly2 k den ≠ 0 := by
    obtain ⟨m, hm⟩ := MvPolynomial.ne_zero_iff.1 hDenAux
    have hle : (den.coeff m).natAbs ≤ 2 ^ (G^[40] g) :=
      le_trans (Finset.single_le_sum (f := fun a => (den.coeff a).natAbs) (fun _ _ => Nat.zero_le _) (mem_support_iff.2 hm)) hDenHom.2
    have hNonzero : ((den.coeff m : ℤ) : k) ≠ 0 :=
      intCast_ne_zero_of_factorial hm (hle.trans (hG.two_pow_le_growth (i := 40) le_rfl)) (fac 41 (by norm_num))
    intro h0
    apply hNonzero
    have := congrArg (fun p : MvPolynomial (Fin M.dim) k => p.coeff m) h0
    simpa [coeff_map] using this
  set s := G^[42] g with hsDef2
  have hs : G g + g + 2 ≤ s := by
    have h1 : G g + (g + 2) ≤ G^[2] g := hG.val_add_le (i := 1) le_rfl (hG.add_two_le_growth g)
    have h2 : G^[2] g ≤ G^[42] g := hG.iterate_growth_le_tower (by norm_num) le_rfl
    omega
  have hgs : g ≤ s := hG.le_growth_iterate 42 g
  have hGProperty : ((G s)! : k) ≠ 0 := by
    rw [hsDef2, ← Function.iterate_succ_apply' G 42 g]; exact fac 43 (by norm_num)
  have hEvalEq30 : Polynomial.aeval ω c = 0 := hRoot5 c hcNe2
  have hRootSpec2 := hc' k ω (fac 10 (by norm_num)) hω
  have hBoundedMul : ∀ h₀ h' : MvPolynomial ι ℤ, Bounded2 s h₀ → Bounded2 s h' →
      (∀ x : MvPolynomial ι ℚ, castPoly2 ℚ h' * x ∈
          RingHom.ker (aeval w : MvPolynomial ι ℚ →ₐ[ℚ] E.K) ⊔ Ideal.span {castPoly2 ℚ h₀} →
        x ∈ RingHom.ker (aeval w : MvPolynomial ι ℚ →ₐ[ℚ] E.K) ⊔ Ideal.span {castPoly2 ℚ h₀}) →
      ∀ x, castPoly2 k h' * x ∈ stableLead w u ω ⊔ Ideal.span {castPoly2 k h₀} →
        x ∈ stableLead w u ω ⊔ Ideal.span {castPoly2 k h₀} :=
    fun h₀ h' hh₀ hh' hq x hx => specialized_regular_mem_sup G hG hL hR E g s ι w u hw hs c hcNe2 h₀ h' hh₀ hh' hq k ω hGProperty hEvalEq30 hRootSpec2 x hx
  have gram_bounds_assembly : ∀ h' : MvPolynomial ι ℤ, Bounded2 s h' → aeval w h' ≠ 0 →
      ∀ x, castPoly2 k h' * x ∈ stableLead w u ω → x ∈ stableLead w u ω := by
    intro h' hb hNonzero x hx
    have hq : ∀ x : MvPolynomial ι ℚ, castPoly2 ℚ h' * x ∈
        RingHom.ker (aeval w : MvPolynomial ι ℚ →ₐ[ℚ] E.K) ⊔ Ideal.span {castPoly2 ℚ (0 : MvPolynomial ι ℤ)} →
        x ∈ RingHom.ker (aeval w : MvPolynomial ι ℚ →ₐ[ℚ] E.K) ⊔ Ideal.span {castPoly2 ℚ (0 : MvPolynomial ι ℤ)} := by
      intro y hy
      rw [map_zero, Ideal.span_singleton_eq_bot.2 rfl, sup_bot_eq] at hy ⊢
      rw [RingHom.mem_ker, map_mul] at hy
      rw [RingHom.mem_ker]
      rcases mul_eq_zero.1 hy with h1 | h1
      · exact absurd (by rwa [aeval_intMap_rat] at h1) hNonzero
      · exact h1
    have hNonneg6 : Bounded2 s (0 : MvPolynomial ι ℤ) := (polynomial_bound_properties2 ι ι s s 0 0).2.1
    have := hBoundedMul 0 h' hNonneg6 hb hq x (by rwa [map_zero, Ideal.span_singleton_eq_bot.2 rfl, sup_bot_eq])
    rwa [map_zero, Ideal.span_singleton_eq_bot.2 rfl, sup_bot_eq] at this
  have hbase : ∀ j, Bounded2 (G^[40] g) (M.base j) := fun j =>
    bounded_mono180 (hG.iterate_growth_le_tower (i := 1) (j := 40) (by norm_num) le_rfl) (M.size.2.2.1 j)
  have hDenBounded : Bounded2 s (aeval M.base den) := by
    have h1 := (polynomial_bound_properties2 (Fin M.dim) ι (G^[40] g) (G^[40] g) den den).2.2.2.2.2.2.2.2.2.2.2.1 hDenHom M.base hbase
    refine bounded_mono180 ?_ h1
    have h2 : G^[40] g * G^[40] g ≤ G^[41] g := hG.val_prod_le_add le_rfl le_rfl
    have h3 : G^[40] g ≤ G^[41] g := hG.iterate_growth_le_tower (by norm_num) le_rfl
    have h4 : G^[40] g + G^[40] g * G^[40] g ≤ G^[42] g := hG.val_add_le h3 h2
    exact h4
  have hEvalDenNe : aeval w (aeval M.base den) ≠ 0 := by
    rw [MvPolynomial.comp_aeval_apply, ← aeval_intMap_rat]
    intro h0
    exact hDenAux (MvPolynomial.map_injective _ (Int.castRingHom ℚ).injective_int (M.indep (by rw [h0]; simp)))
  have hprime : (stableLead w u ω).IsPrime := by
    refine (maps k ω hRoot5).isPrime_of_irreducible (hMin2.1.map _) hirr hDenNe2 fun x hx => ?_
    refine gram_bounds_assembly (aeval M.base den) hDenBounded hEvalDenNe x ?_
    rwa [intMap_aeval]
  refine ⟨hprime, fun h hh hNotKer => ⟨fun hmem => ?_, fun h' hh' H x hx => ?_⟩⟩
  · have hNonzero : aeval w h ≠ 0 := fun h0 => hNotKer (RingHom.mem_ker.2 h0)
    have h1 := gram_bounds_assembly h (bounded_mono180 hgs hh) hNonzero 1 (by rw [mul_one]; exact hmem)
    exact hprime.ne_top ((Ideal.eq_top_iff_one _).2 h1)
  · have hNonzero : aeval w h ≠ 0 := fun h0 => hNotKer (RingHom.mem_ker.2 h0)
    exact hBoundedMul h h' (bounded_mono180 hgs hh) (bounded_mono180 hgs hh') (kernel_sup_regular_of_integral_div w h h' hNonzero H) x hx

end ArithmeticCore.Specialization12
