/- Reading edition
Defines the order-at-a-point filtration on rational functions and shows it is local with
uniformizer X − a. Over infinite fields, proves coefficient divisibility from divisibility
of every specialized weighted evaluation.
-/

module
public import Q.SpecialSubvarieties.W.WeightedDegreeOrderAndWeightFiltrations

@[expose] public section

noncomputable section
namespace WittAuxiliary
open MvPolynomial
open scoped Polynomial ENNReal

namespace GrowthHierarchy

theorem linear_map_weighted_eval {σ k : Type*} [Field k] (u : σ → ℕ) (τ : k[X]) (G : MvPolynomial σ k[X])
    (L : k[X] →ₗ[k] k) (ξ : σ → k) :
    L (eval (fun v => τ ^ u v * Polynomial.C (ξ v)) G) =
      eval ξ (∑ I ∈ G.support, monomial I (L (G.coeff I * τ ^ Finsupp.weight u I))) := by
  have key : ∀ I : σ →₀ ℕ, (I.prod fun v e => (τ ^ u v * Polynomial.C (ξ v)) ^ e) =
      τ ^ Finsupp.weight u I * Polynomial.C (I.prod fun v e => ξ v ^ e) := by
    intro I
    simp only [Finsupp.prod, Finsupp.weight_apply, Finsupp.sum, mul_pow, Finset.prod_mul_distrib,
      ← pow_mul', Finset.prod_pow_eq_pow_sum, map_prod, map_pow, smul_eq_mul]
  conv_lhs => rw [G.as_sum]
  simp only [map_sum, eval_monomial, key]
  refine Finset.sum_congr rfl fun I _ => ?_
  rw [← mul_assoc, mul_comm _ (Polynomial.C _), Polynomial.C_mul', L.map_smul, smul_eq_mul,
    mul_comm]
def poleOrderSubgroup {k : Type*} [Field k] (a : k) (x : ℤ) : AddSubgroup (RatFunc k) where
  carrier := {c | ∃ f g : k[X], g.eval a ≠ 0 ∧
    c * algebraMap k[X] (RatFunc k) (Polynomial.X - Polynomial.C a) ^ x *
      algebraMap k[X] (RatFunc k) g = algebraMap k[X] (RatFunc k) f}
  zero_mem' := ⟨0, 1, by simp, by simp⟩
  add_mem' := by
    rintro c d ⟨f, g, hg, h1⟩ ⟨f', g', hg', h2⟩
    refine ⟨f * g' + f' * g, g * g', by rw [Polynomial.eval_mul]; exact mul_ne_zero hg hg', ?_⟩
    simp only [map_add, map_mul]
    linear_combination (algebraMap k[X] (RatFunc k) g') * h1 + (algebraMap k[X] (RatFunc k) g) * h2
  neg_mem' := by
    rintro c ⟨f, g, hg, h⟩
    refine ⟨-f, g, hg, ?_⟩
    simp only [map_neg]
    linear_combination -h

theorem ratFunc_X_sub_C_ne_zero {k : Type*} [Field k] (a : k) :
    algebraMap k[X] (RatFunc k) (Polynomial.X - Polynomial.C a) ≠ 0 :=
  (map_ne_zero_iff _ (IsFractionRing.injective k[X] (RatFunc k))).2 (Polynomial.X_sub_C_ne_zero a)
def poleOrderFiltration {k : Type*} [Field k] (a : k) : Filtration2 (RatFunc k) where
  F := poleOrderSubgroup a
  one := ⟨1, 1, by simp, by simp⟩
  mul := by
    rintro x y c d ⟨f, g, hg, h1⟩ ⟨f', g', hg', h2⟩
    refine ⟨f * f', g * g', by rw [Polynomial.eval_mul]; exact mul_ne_zero hg hg', ?_⟩
    rw [zpow_add₀ (ratFunc_X_sub_C_ne_zero a)]
    simp only [map_mul]
    linear_combination (d * algebraMap k[X] (RatFunc k) (Polynomial.X - Polynomial.C a) ^ y *
      algebraMap k[X] (RatFunc k) g') * h1 + algebraMap k[X] (RatFunc k) f * h2

end GrowthHierarchy

def Filtration2.U {K : Type*} [Field K] (Φ : Filtration2 K) (c : K) : Prop := c ≠ 0 ∧ c ∈ Φ.F 0 ∧ c⁻¹ ∈ Φ.F 0

structure Loc {K : Type*} [Field K] (Φ : Filtration2 K) (τ : K) : Prop where
  mono : Monotone Φ.F
  ne : τ ≠ 0
  mem : τ ∈ Φ.F (-1)
  inv : τ⁻¹ ∈ Φ.F 1
  loc : ∀ c d, Φ.U c → d ∈ Φ.F (-1) → Φ.U (c + d)

theorem exists_local_filtration_at {k : Type*} [Field k] (a : k) : ∃ Φ : Filtration2 (RatFunc k),
    Loc Φ (algebraMap k[X] (RatFunc k) (Polynomial.X - Polynomial.C a)) ∧
    (∀ f : k[X], algebraMap k[X] (RatFunc k) f ∈ Φ.F 0) ∧
    (∀ f : k[X], f.eval a ≠ 0 → Φ.U (algebraMap k[X] (RatFunc k) f)) ∧
    ∀ (f : k[X]) (M : ℕ), algebraMap k[X] (RatFunc k) f ∈ Φ.F (-(M : ℤ)) →
      (Polynomial.X - Polynomial.C a) ^ M ∣ f := by
  have hT := GrowthHierarchy.ratFunc_X_sub_C_ne_zero a
  have inj := IsFractionRing.injective k[X] (RatFunc k)
  have mono : Monotone (GrowthHierarchy.poleOrderFiltration a).F := by
    intro x y hxy c hc
    obtain ⟨f, g, hg, h⟩ := hc
    obtain ⟨n, rfl⟩ : ∃ n : ℕ, y = x + n := ⟨(y - x).toNat, by omega⟩
    refine ⟨f * (Polynomial.X - Polynomial.C a) ^ n, g, hg, ?_⟩
    rw [zpow_add₀ hT, zpow_natCast, map_mul, map_pow, ← h]
    ring
  refine ⟨GrowthHierarchy.poleOrderFiltration a, ⟨mono, hT, ⟨1, 1, by simp, ?_⟩, ⟨1, 1, by simp, ?_⟩, ?_⟩, ?_, ?_, ?_⟩
  · rw [zpow_neg, zpow_one, map_one, mul_one, mul_inv_cancel₀ hT]
  · rw [zpow_one, map_one, mul_one, inv_mul_cancel₀ hT]
  · rintro c d ⟨hc, ⟨f, g, hg, h1⟩, ⟨f', g', hg', h2⟩⟩ hd
    obtain ⟨f'', g'', hfgSpec, h3⟩ := hd
    simp only [zpow_zero, mul_one] at h1 h2
    rw [zpow_neg, zpow_one] at h3
    have hdMulEq : d * algebraMap k[X] (RatFunc k) g'' =
        algebraMap k[X] (RatFunc k) f'' * algebraMap k[X] (RatFunc k)
          (Polynomial.X - Polynomial.C a) := by
      rw [← h3]; field_simp
    have hf : f.eval a ≠ 0 := by
      have e : algebraMap k[X] (RatFunc k) (f * f') = algebraMap k[X] (RatFunc k) (g * g') := by
        rw [map_mul, map_mul, ← h1, ← h2, mul_mul_mul_comm, mul_inv_cancel₀ hc, one_mul]
      have := congrArg (Polynomial.eval a) (inj e)
      rw [Polynomial.eval_mul, Polynomial.eval_mul] at this
      exact left_ne_zero_of_mul (this ▸ mul_ne_zero hg hg')
    set N := f * g'' + f'' * (Polynomial.X - Polynomial.C a) * g
    have hN : N.eval a ≠ 0 := by simpa [N] using mul_ne_zero hf hfgSpec
    have hcd : (c + d) * algebraMap k[X] (RatFunc k) (g * g'') = algebraMap k[X] (RatFunc k) N := by
      simp only [N, map_add, map_mul]
      linear_combination algebraMap k[X] (RatFunc k) g'' * h1 + algebraMap k[X] (RatFunc k) g * hdMulEq
    have hNNeZero : algebraMap k[X] (RatFunc k) N ≠ 0 :=
      (map_ne_zero_iff _ inj).2 fun h => hN (by rw [h, Polynomial.eval_zero])
    have hcdNeZero : c + d ≠ 0 := fun h => hNNeZero (by rw [← hcd, h, zero_mul])
    refine ⟨hcdNeZero, ⟨N, g * g'', by rw [Polynomial.eval_mul]; exact mul_ne_zero hg hfgSpec, ?_⟩,
      ⟨g * g'', N, hN, ?_⟩⟩
    · rw [zpow_zero, mul_one, hcd]
    · rw [zpow_zero, mul_one, ← hcd]; field_simp
  · intro f
    exact ⟨f, 1, by simp, by simp⟩
  · intro f hf
    have h0 : algebraMap k[X] (RatFunc k) f ≠ 0 :=
      (map_ne_zero_iff _ inj).2 fun h => hf (by rw [h, Polynomial.eval_zero])
    exact ⟨h0, ⟨f, 1, by simp, by simp⟩, ⟨1, f, hf, by simp [h0]⟩⟩
  · rintro f M ⟨f'', g, hg, h⟩
    have e : algebraMap k[X] (RatFunc k) (f * g) =
        algebraMap k[X] (RatFunc k) (f'' * (Polynomial.X - Polynomial.C a) ^ M) := by
      rw [map_mul, map_mul, map_pow, ← h, zpow_neg, zpow_natCast]
      field_simp
    have hcop : IsCoprime ((Polynomial.X - Polynomial.C a) ^ M) g :=
      ((Polynomial.irreducible_X_sub_C a).coprime_iff_not_dvd.2
        (by rwa [Polynomial.dvd_iff_isRoot])).pow_left
    exact hcop.dvd_of_dvd_mul_right ⟨f'', by rw [inj e, mul_comm]⟩
theorem coeff_dvd_of_weighted_eval_dvd {σ k : Type*} [Field k] [Infinite k] (u : σ → ℕ) {τ : k[X]} (hτ : τ ≠ 0)
    (G : MvPolynomial σ k[X]) (M : ℕ)
    (h : ∀ ξ : σ → k, τ ^ M ∣ eval (fun v => τ ^ u v * Polynomial.C (ξ v)) G) (I : σ →₀ ℕ) :
    τ ^ (M - Finsupp.weight u I) ∣ G.coeff I := by
  have main : τ ^ M ∣ G.coeff I * τ ^ Finsupp.weight u I := by
    by_contra hI
    let W : Submodule k k[X] := (Ideal.span {τ ^ M}).restrictScalars k
    have hx : G.coeff I * τ ^ Finsupp.weight u I ∉ W := by
      simpa [W, Ideal.mem_span_singleton] using hI
    obtain ⟨L, hL, hW⟩ := Submodule.exists_dual_map_eq_bot_of_notMem hx inferInstance
    have hLVanish : ∀ p ∈ W, L p = 0 := fun p hp => by
      simpa [hW] using Submodule.mem_map_of_mem (f := L) hp
    have hP : (∑ J ∈ G.support, monomial J (L (G.coeff J * τ ^ Finsupp.weight u J))) = 0 := by
      refine MvPolynomial.funext fun ξ => ?_
      rw [← GrowthHierarchy.linear_map_weighted_eval, map_zero]
      exact hLVanish _ (by simpa [W, Ideal.mem_span_singleton] using h ξ)
    classical
    have := congrArg (fun P => P.coeff I) hP
    simp only [MvPolynomial.coeff_sum, MvPolynomial.coeff_monomial, Finset.sum_ite_eq',
      MvPolynomial.coeff_zero] at this
    split_ifs at this with hs
    · exact hL this
    · exact hL (by rw [notMem_support_iff.1 hs, zero_mul, map_zero])
  rcases le_or_gt M (Finsupp.weight u I) with hM | hM
  · rw [Nat.sub_eq_zero_of_le hM, pow_zero]; exact one_dvd _
  · rw [← mul_dvd_mul_iff_right (pow_ne_zero (Finsupp.weight u I) hτ), ← pow_add,
      Nat.sub_add_cancel hM.le]
    exact main
end WittAuxiliary
