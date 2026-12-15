/- Reading edition
Shows vanishing orders are additive over products and that projective line generators have
order p with Galois-stable spans, yielding field-valued torsion products with total order
fixed by p.
-/

module
public import P.Consequences.T.TorsionProductLineIdentityPart3
public import P.Consequences.G.GaloisStableTorsionReduction
public import P.Consequences.B.BaseChangeEquivariance

@[expose] public section

namespace ArithmeticResults

open IsDedekindDomain NumberField WeierstrassCurve Module

private theorem projectiveVanishingOrder_mul2 {F : Type} [Field F] [NumberField F]
    (v : HeightOneSpectrum (𝓞 F)) {x y : F} (hx : x ≠ 0) (hy : y ≠ 0) :
    projectiveVanishingOrder v (x * y) = projectiveVanishingOrder v x + projectiveVanishingOrder v y := by
  simp only [projectiveVanishingOrder, map_mul]
  rw [WithZero.log_mul ((Valuation.ne_zero_iff _).mpr hx) ((Valuation.ne_zero_iff _).mpr hy)]
  ring

private theorem projectiveVanishingOrder_pow2 {F : Type} [Field F] [NumberField F]
    (v : HeightOneSpectrum (𝓞 F)) (x : F) (n : ℕ) : projectiveVanishingOrder v (x ^ n) = n * projectiveVanishingOrder v x := by
  simp only [projectiveVanishingOrder, map_pow, WithZero.log_pow, nsmul_eq_mul]
  ring

private theorem vanishingOrder_prod {F : Type} [Field F] [NumberField F]
    (v : HeightOneSpectrum (𝓞 F)) {ι : Type} (s : Finset ι) (f : ι → F)
    (hf : ∀ i ∈ s, f i ≠ 0) : projectiveVanishingOrder v (∏ i ∈ s, f i) = ∑ i ∈ s, projectiveVanishingOrder v (f i) := by
  induction s using Finset.cons_induction with
  | empty => simp [projectiveVanishingOrder]
  | cons a s ha ih =>
    rw [Finset.prod_cons, Finset.sum_cons,
      projectiveVanishingOrder_mul2 v (hf a (Finset.mem_cons_self a s))
        (Finset.prod_ne_zero_iff.mpr fun i hi => hf i (Finset.mem_cons_of_mem hi)),
      ih fun i hi => hf i (Finset.mem_cons_of_mem hi)]

open Classical in
private theorem line_generator_order_and_stable {F : Type} [Field F]
    (W : WeierstrassCurve F) (p : ℕ) [Fact p.Prime]
    (e : (Fin 2 → ZMod p) →+ GeometricPoints W) (he : IsTorsionBasis W p e)
    (hs : ∀ σ, ∃ c : ZMod p, ∀ a, galoisAction W σ (e a) = e (c • a)) (c : Option (ZMod p)) :
    addOrderOf (e (projectiveLineRep p c)) = p ∧
      ∀ σ, galoisAction W σ (e (projectiveLineRep p c)) ∈ AddSubgroup.zmultiples (e (projectiveLineRep p c)) := by
  refine ⟨addOrderOf_eq_prime ?_ ?_, fun σ => ?_⟩
  · rw [← map_nsmul]
    have h : p • projectiveLineRep p c = 0 := by
      ext i
      simp
    rw [h, map_zero]
  · intro h
    have h0 : projectiveLineRep p c = 0 := he.1 (h.trans (map_zero e).symm)
    cases c with
    | none => simpa [projectiveLineRep] using congrFun h0 1
    | some t => simpa [projectiveLineRep] using congrFun h0 0
  · obtain ⟨c', hc'⟩ := hs σ
    rw [hc', ← ZMod.natCast_zmod_val c', Nat.cast_smul_eq_nsmul, map_nsmul]
    exact (AddSubgroup.zmultiples _).nsmul_mem (AddSubgroup.mem_zmultiples _) _
open Classical in
theorem exists_torsion_products_order_sum (hTB : GeometricTorsionProductIdentity) {F : Type} [Field F] [NumberField F]
    (W : WeierstrassCurve F) (p : ℕ) [Fact p.Prime] (hΔ : W.Δ ≠ 0) (hp : 3 ≤ p)
    (e : (Fin 2 → ZMod p) →+ GeometricPoints W) (he : IsTorsionBasis W p e)
    (hs : ∀ σ, ∃ c : ZMod p, ∀ a, galoisAction W σ (e a) = e (c • a)) :
    ∃ ρ : Option (ZMod p) → F, (∀ c, algebraMap F (AlgebraicClosure F) (ρ c) =
      normalizedTorsionProduct (W.baseChange (AlgebraicClosure F)) p (e (projectiveLineRep p c))) ∧
      ∀ v : HeightOneSpectrum (𝓞 F), ∑ c, projectiveVanishingOrder v (ρ c) = -12 * projectiveVanishingOrder v (p : F) := by
  have hpp : p.Prime := Fact.out
  choose ρ hρ using fun c => torsion_reduction_of_galois_stability point_op_comm_baseChange_map
      cyclic_quantity_eq_of_generator_change F W p
    _ hpp (line_generator_order_and_stable W p e he hs c).1 (line_generator_order_and_stable W p e he hs c).2
  refine ⟨ρ, hρ, fun v => ?_⟩
  have hProdBound := torsion_product_line_identity hTB W p hΔ hp e he
  simp only [← hρ] at hProdBound
  have hF : (p : F) ^ (12 * (p - 1)) * ∏ c, ρ c ^ (p - 1) = 1 := by
    apply (algebraMap F (AlgebraicClosure F)).injective
    rw [map_mul, map_pow, map_natCast, map_prod, map_one]
    simpa only [map_pow] using hProdBound
  have hp0 : (p : F) ≠ 0 := Nat.cast_ne_zero.mpr hpp.ne_zero
  have hP : ∏ c, ρ c ^ (p - 1) ≠ 0 := by
    intro h
    rw [h, mul_zero] at hF
    exact zero_ne_one hF
  have hNonzero : ∀ c, ρ c ^ (p - 1) ≠ 0 := fun c => Finset.prod_ne_zero_iff.mp hP c (Finset.mem_univ _)
  have hValEq := congrArg (projectiveVanishingOrder v) hF
  rw [projectiveVanishingOrder_mul2 v (pow_ne_zero _ hp0) hP, projectiveVanishingOrder_pow2,
    vanishingOrder_prod v _ _ fun c _ => hNonzero c] at hValEq
  simp only [projectiveVanishingOrder_pow2, ← Finset.mul_sum] at hValEq
  have h1 : ((p - 1 : ℕ) : ℤ) ≠ 0 := by have := hpp.two_le; omega
  have h2 : ((p - 1 : ℕ) : ℤ) * (12 * projectiveVanishingOrder v (p : F) + ∑ c, projectiveVanishingOrder v (ρ c)) = 0 := by
    have h3 : projectiveVanishingOrder v (1 : F) = 0 := by simp [projectiveVanishingOrder]
    rw [h3] at hValEq
    rw [← hValEq]
    push_cast
    ring
  have h4 := (mul_eq_zero.mp h2).resolve_left h1
  linarith

end ArithmeticResults
