/- Reading edition
Counts fixed degree exponents, bounds monomials and differences of bounded polynomials,
and proves iterate, geometric sum and minimum inequalities used to choose a common radius
parameter.
-/

module
public import P.Vojta.G.GrowthIterationAndJumpClosure
public import P.Vojta.S.SpecializationOfClearedAuxiliaryRelations
public import P.Vojta.C.CompanionMatricesForRootArithmetic
public import P.Vojta.H.HomogeneousBoundsFromElimination

@[expose] public section

noncomputable section
namespace ArithmeticCore.V.Vojta.TransferCertificate
open MvPolynomial ArithmeticCore.V.QuotientClosure ArithmeticCore.V.QuotientClosure.AuxiliaryPolynomials2
open Size2.MonicRootAddMulBound (bounded_add2 bounded_mul26 bounded_mono92)
open ExplicitBoundsAndTwoVarietyInputs.HomogeneousHypersurfaceHeightBound (bounded_rename22 bounded_neg2)

namespace FixedDegree4

abbrev HomogeneousExponent (σ : Type) (κ : ℕ) : Type := {b : σ →₀ ℕ // b.degree = κ}

instance {σ : Type} [Finite σ] (κ : ℕ) : Finite (HomogeneousExponent σ κ) := (Finsupp.finite_of_degree_eq κ).to_subtype

noncomputable instance {σ : Type} [Finite σ] (κ : ℕ) : Fintype (HomogeneousExponent σ κ) := Fintype.ofFinite _

theorem card_fixed_degree_exponent_le (σ : Type) [Fintype σ] (κ : ℕ) :
    Fintype.card (HomogeneousExponent σ κ) ≤ (κ + 1) ^ Fintype.card σ := by
  classical
  have h := Fintype.card_le_of_injective
    (fun b : HomogeneousExponent σ κ => fun s : σ =>
      (⟨b.1 s, Nat.lt_succ_of_le ((Finsupp.le_degree s b.1).trans_eq b.2)⟩ : Fin (κ + 1)))
    (fun b b' h => Subtype.ext (Finsupp.ext fun s => congrArg Fin.val (congrFun h s)))
  simpa [Fintype.card_fun, Fintype.card_fin] using h

theorem bounded_monomial_one2 {τ : Type} (s : τ →₀ ℕ) : Bounded2 s.degree (monomial s (1 : ℤ)) := by
  classical
  refine ⟨(totalDegree_monomial s one_ne_zero).trans_le (le_of_eq rfl), ?_⟩
  simpa [support_monomial] using Nat.one_le_two_pow

theorem bounded_X {τ : Type} (i : τ) : Bounded2 1 (X i : MvPolynomial τ ℤ) := by
  have h := bounded_monomial_one2 (Finsupp.single i 1)
  rw [Finsupp.degree_single] at h
  exact h

theorem bounded_sub {τ : Type} {g : ℕ} {P Q : MvPolynomial τ ℤ} (hP : Bounded2 g P) (hQ : Bounded2 g Q) :
    Bounded2 (g + 1) (P - Q) := by
  rw [sub_eq_add_neg]
  exact bounded_add2 hP (bounded_neg2 hQ)

theorem specialize_den_num_relation {γ α β σ μ : Type} (den : MvPolynomial (γ ⊕ α) ℤ) (num : β → MvPolynomial (γ ⊕ α) ℤ)
    (e : σ → α) (u : α) (a E g : ℕ) (mon : μ → σ →₀ ℕ) (hg : 1 ≤ g) (hden : Bounded2 g den)
    (hnum : ∀ l, Bounded2 g (num l)) (ha : a ≤ g) (hE : E ≤ g) (hMonDeg : ∀ i, (mon i).degree ≤ g)
    (q : β ⊕ Bool ⊕ μ × μ) : Bounded2 (2 * g + 4) (clearedMonomial den num e u a E mon q) := by
  rcases q with l | b | ⟨b, i⟩
  · simp only [clearedMonomial]
    exact bounded_mono92 (by omega) (bounded_sub (bounded_mul26 (bounded_rename22 _ hden) (bounded_X _))
      (bounded_mono92 (by omega) (bounded_rename22 _ (hnum l))))
  · cases b
    · simp only [clearedMonomial]
      exact bounded_mono92 (by omega) (bounded_sub (bounded_mono92 (by omega : 1 ≤ 1 + g) (bounded_X _))
        (bounded_mul26 (bounded_X _) (bounded_rename22 _ hden)))
    · simp only [clearedMonomial]
      rw [X_pow_eq_monomial, X_pow_eq_monomial, monomial_mul_monomial, one_mul]
      have hm := bounded_monomial_one2 ((Finsupp.single (Sum.inr (Sum.inl (Sum.inl u)) : γ ⊕ AuxiliaryRelationVar α β μ) a) +
        Finsupp.single (Sum.inr (Sum.inr (Sum.inl 1))) E)
      rw [map_add, Finsupp.degree_single, Finsupp.degree_single] at hm
      exact bounded_mono92 (by omega) (bounded_sub (bounded_mono92 (by omega : 1 ≤ 2 * g + 3) (bounded_X _))
        (bounded_mono92 (by omega : a + E ≤ 2 * g + 3) hm))
  · simp only [clearedMonomial]
    have h1 := bounded_mul26 (bounded_X (Sum.inr (Sum.inr (Sum.inr (Sum.inl b))) : γ ⊕ AuxiliaryRelationVar α β μ))
      (bounded_rename22 (Sum.inr ∘ Sum.inl ∘ Sum.inl ∘ e) (bounded_monomial_one2 (mon i)))
    have h2 := bounded_mul26 (bounded_X (Sum.inr (Sum.inr (Sum.inl 3)) : γ ⊕ AuxiliaryRelationVar α β μ))
      (bounded_X (Sum.inr (Sum.inr (Sum.inr (Sum.inr (b, i, false)))) : γ ⊕ AuxiliaryRelationVar α β μ))
    have h3 := bounded_add2 (bounded_mono92 (by have := hMonDeg i; omega : 1 + (mon i).degree ≤ g + 1) h1)
      (bounded_mono92 (by omega : 1 + 1 ≤ g + 1) h2)
    exact bounded_mono92 (by omega) (bounded_sub (bounded_mono92 (by omega : 1 ≤ g + 1 + 1) (bounded_X _)) h3)

section OrderedLevels
variable {G : ℕ → ℕ} {b i j x y : ℕ}

theorem add_le_iterate_max_succ2 (h : Good G) (hx : x ≤ G^[i] b) (hy : y ≤ G^[j] b) : x + y ≤ G^[max i j + 1] b :=
  h.val_add_le (h.up hx (le_max_left i j)) (h.up hy (le_max_right i j))

theorem mul_le_iterate_max_succ2 (h : Good G) (hx : x ≤ G^[i] b) (hy : y ≤ G^[j] b) : x * y ≤ G^[max i j + 1] b :=
  h.val_prod_le_add (h.up hx (le_max_left i j)) (h.up hy (le_max_right i j))

theorem pow_le_iterate_max_succ3 (h : Good G) (hx : x ≤ G^[i] b) (hy : y ≤ G^[j] b) : x ^ y ≤ G^[max i j + 1] b :=
  h.twice_pow_le (h.up hx (le_max_left i j)) (h.up hy (le_max_right i j))

theorem growth_le_iterate_succ2 (h : Good G) (hx : x ≤ G^[i] b) : G x ≤ G^[i + 1] b := h.growth_le_step hx

end OrderedLevels

theorem geometric_sum_le_quarter_bound (A W r : ℝ) (d B Q : ℕ) (Γ : ℕ → ℕ) (hΓ : ∀ j, Γ j = B * Q ^ j)
    (hB : A ≤ r / 4 * B) (hQ : W * d ≤ r / 4 * ((Q : ℝ) - 1)) (j : ℕ) :
    A + W * d * ∑ i ∈ Finset.range j, (Γ i : ℝ) ≤ r / 4 * Γ j := by
  simp only [hΓ]
  have hGeomSum : (∑ i ∈ Finset.range j, (Q : ℝ) ^ i) * ((Q : ℝ) - 1) = (Q : ℝ) ^ j - 1 := geom_sum_mul _ _
  have hS : 0 ≤ ∑ i ∈ Finset.range j, (Q : ℝ) ^ i := Finset.sum_nonneg fun i _ => by positivity
  push_cast
  rw [← Finset.mul_sum]
  have hBNonneg : (0 : ℝ) ≤ B := by positivity
  have hX : 0 ≤ (B : ℝ) * ∑ i ∈ Finset.range j, (Q : ℝ) ^ i := by positivity
  calc A + W * d * (B * ∑ i ∈ Finset.range j, (Q : ℝ) ^ i)
      ≤ r / 4 * B + r / 4 * ((Q : ℝ) - 1) * (B * ∑ i ∈ Finset.range j, (Q : ℝ) ^ i) := by
        have := mul_le_mul_of_nonneg_right hQ hX
        linarith
    _ = r / 4 * (B * (Q : ℝ) ^ j) := by
        rw [show r / 4 * ((Q : ℝ) - 1) * (B * ∑ i ∈ Finset.range j, (Q : ℝ) ^ i) =
          r / 4 * B * ((∑ i ∈ Finset.range j, (Q : ℝ) ^ i) * ((Q : ℝ) - 1)) by ring, hGeomSum]
        ring

theorem geometric_sum_le (B Q d : ℕ) (Γ : ℕ → ℕ) (hΓ : ∀ j, Γ j = B * Q ^ j) (hQ : 1 ≤ Q) :
    ∑ j ∈ Finset.range d, Γ j ≤ d * (B * Q ^ d) := by
  calc ∑ j ∈ Finset.range d, Γ j ≤ ∑ j ∈ Finset.range d, B * Q ^ d :=
        Finset.sum_le_sum fun j hj => by
          rw [hΓ]; exact Nat.mul_le_mul_left _ (Nat.pow_le_pow_right hQ (Finset.mem_range.mp hj).le)
    _ = d * (B * Q ^ d) := by simp

theorem one_le_mul_min {c x y : ℝ} (hx : 1 ≤ c * x) (hy : 1 ≤ c * y) : 1 ≤ c * min x y := by
  rcases min_cases x y with ⟨h, _⟩ | ⟨h, _⟩ <;> rw [h] <;> assumption

theorem one_le_mul_min_radius_bound {b g C E d N G : ℕ} {r ρ' : ℝ} (f1 : 1 ≤ b) (f2 : g * (4 * (C + 1)) ≤ b)
    (hCombined3 : 8 * E * d ^ 2 + 1 ≤ b) (hGNLe2 : G * (N + 1) ≤ b) (hr : 1 ≤ g * r) (hr0 : 0 < r) (hOneLeGRho : 1 ≤ G * ρ')
    (hRhoPos7 : 0 < ρ') :
    1 ≤ (b : ℝ) * min (min 1 (r / (4 * (C + 1)))) (min (1 / (8 * E * d ^ 2 + 1)) (ρ' / (N + 1))) := by
  refine one_le_mul_min (one_le_mul_min ?_ ?_) (one_le_mul_min ?_ ?_)
  · have : (1 : ℝ) ≤ b := by exact_mod_cast f1
    linarith
  · have h2 : (g : ℝ) * (4 * (C + 1)) ≤ b := by exact_mod_cast f2
    rw [mul_div_assoc', le_div_iff₀ (by positivity)]
    have h3 := mul_le_mul_of_nonneg_right h2 hr0.le
    have h4 := mul_le_mul_of_nonneg_right hr (by positivity : (0 : ℝ) ≤ 4 * (C + 1))
    linarith
  · rw [mul_one_div, le_div_iff₀ (by positivity), one_mul]
    exact_mod_cast hCombined3
  · have h2 : (G : ℝ) * (N + 1) ≤ b := by exact_mod_cast hGNLe2
    rw [mul_div_assoc', le_div_iff₀ (by positivity), one_mul]
    have h5 := mul_le_mul_of_nonneg_right h2 hRhoPos7.le
    have hMulBound := mul_le_mul_of_nonneg_left hOneLeGRho (by positivity : (0 : ℝ) ≤ N + 1)
    linarith

end FixedDegree4

end ArithmeticCore.V.Vojta.TransferCertificate
