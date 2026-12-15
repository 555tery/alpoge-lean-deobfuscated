/- Reading edition
Flattens scaled tangent polynomials into ordinary integer polynomials, writes regularity,
coordinate and relation constraints as a bounded equation system, and concludes that the
standard regular locus is definable with iterated growth bounds.
-/

module
public import P.Arithmetic.F.FourPointDefinabilityInterfaces
public import P.Vojta.I.IntegerPolynomialBoundProperties

@[expose] public section

noncomputable section
namespace ArithmeticCore.ExtendedVars.PrimeDefects.MatchedGenerated.UniformBoundsImplyCenteredGaussian
open MvPolynomial ArithmeticCore.V ArithmeticCore.V.Vojta ArithmeticCore.V.FourPointHypotheses ArithmeticCore.V.Vojta.PolynomialBoundProperties
open Fintype (card)

section Eval
variable {γ σ : Type} {s : ℕ}

private def varEmbedding (e : Fin s ↪ σ) : γ ⊕ Fin s → σ ⊕ γ ⊕ Bool :=
  Sum.elim (fun k => .inr (.inl k)) fun j => .inl (e j)

private def flattenPoly (e : Fin s ↪ σ) (q : Polynomial (MvPolynomial (γ ⊕ Fin s) ℤ)) :
    MvPolynomial (σ ⊕ γ ⊕ Bool) ℤ :=
  q.eval₂ (rename (varEmbedding e)).toRingHom (X (.inr (.inr true)))

private theorem aeval_flattenPoly {S : Type} [CommRing S] (e : Fin s ↪ σ) (x : σ → S) (c : γ → S) (ϑ y : S)
    (q : Polynomial (MvPolynomial (γ ⊕ Fin s) ℤ)) :
    aeval (Sum.elim x (Sum.elim c fun b => cond b ϑ y)) (flattenPoly e q) = evalCoeffPoly c (x ∘ e) ϑ q := by
  unfold flattenPoly evalCoeffPoly
  refine (Polynomial.hom_eval₂ q (rename (varEmbedding e)).toRingHom
    (aeval (Sum.elim x (Sum.elim c fun b => cond b ϑ y))).toRingHom (X (.inr (.inr true)))).trans ?_
  congr 1
  · apply MvPolynomial.ringHom_ext
    · intro n
      simp [evaluationHom2]
    · intro i
      cases i <;> simp [evaluationHom2, varEmbedding]
  · simp

private theorem bounded_flattenPoly (e : Fin s ↪ σ) {b : ℕ} {q : Polynomial (MvPolynomial (γ ⊕ Fin s) ℤ)}
    (hq : UnivariateCoefficientBound b q) : Bounded2 (3 * b + 1) (flattenPoly e q) := by
  unfold flattenPoly
  rw [Polynomial.eval₂_eq_sum_range]
  have h := bounded_sum14 (g := 2 * b) (Finset.range (q.natDegree + 1))
    (fun i => (rename (varEmbedding e)).toRingHom (q.coeff i) * X (.inr (.inr true)) ^ i) fun i hi => by
      have hi' : i ≤ b := (Nat.lt_succ_iff.mp (Finset.mem_range.mp hi)).trans hq.1
      exact polynomial_bound_mono (by omega) (bounded_mul44 (bounded_rename25 (hq.2 i) (varEmbedding e))
        (bounded_pow (bounded_X (σ := σ ⊕ γ ⊕ Bool) (.inr (.inr true))) i))
  rw [Finset.card_range] at h
  exact polynomial_bound_mono (by have := hq.1; omega) h

end Eval

private theorem univariate_coefficient_bound_mono {τ : Type} {b b' : ℕ} {q : Polynomial (MvPolynomial τ ℤ)} (h : b ≤ b')
    (hq : UnivariateCoefficientBound b q) : UnivariateCoefficientBound b' q :=
  ⟨hq.1.trans h, fun k => polynomial_bound_mono h (hq.2 k)⟩

private theorem univariate_coefficient_bound_derivative3 {τ : Type} {b : ℕ} {q : Polynomial (MvPolynomial τ ℤ)}
    (hq : UnivariateCoefficientBound b q) : UnivariateCoefficientBound (2 * b) (Polynomial.derivative q) := by
  refine ⟨(Polynomial.natDegree_derivative_le q).trans (by have := hq.1; omega), fun k => ?_⟩
  rw [Polynomial.coeff_derivative]
  by_cases hk : k + 1 ≤ b
  · have hn : ((k : ℤ) + 1).natAbs ≤ 2 ^ b := by
      have : ((k : ℤ) + 1).natAbs = k + 1 := by omega
      rw [this]
      exact hk.trans Nat.lt_two_pow_self.le
    have hC : ((k : MvPolynomial τ ℤ) + 1) = C ((k : ℤ) + 1) := by simp
    rw [hC, two_mul]
    exact bounded_mul44 (hq.2 (k + 1)) (bounded_c_of_nat_abs_le hn)
  · rw [Polynomial.coeff_eq_zero_of_natDegree_lt (by have := hq.1; omega), zero_mul]
    exact bounded_zero _

private theorem self_le_admissible_growth {a : ℕ} {G : ℕ → ℕ} (hG : IsGrowthFunction a G) (b : ℕ) : b ≤ G b := by
  refine le_trans ?_ (hG.2 b)
  unfold baseGrowth
  exact (by omega : b ≤ a + b + 2).trans (Nat.le_self_pow (by positivity) _)

private theorem le_growth_of_le_sq_bound {a : ℕ} {G : ℕ → ℕ} (hG : IsGrowthFunction a G) (b n : ℕ) (hn : n ≤ 8 * (a + b + 2) ^ 2) :
    n ≤ G b := by
  refine le_trans ?_ (hG.2 b)
  unfold baseGrowth
  have hEightLe : 8 ≤ (a + b + 2) ^ 3 := by
    calc 8 = 2 ^ 3 := by norm_num
      _ ≤ (a + b + 2) ^ 3 := Nat.pow_le_pow_left (by omega) 3
  calc n ≤ 8 * (a + b + 2) ^ 2 := hn
    _ ≤ (a + b + 2) ^ 3 * (a + b + 2) ^ 2 := Nat.mul_le_mul_right _ hEightLe
    _ = (a + b + 2) ^ 5 := by ring
    _ ≤ (a + b + 2) ^ (a + 10) ^ 2 := Nat.pow_le_pow_right (by omega)
      ((by omega : 5 ≤ a + 10).trans (Nat.le_self_pow (by norm_num) _))

private theorem growth_twice_le_iterate {a : ℕ} {G : ℕ → ℕ} (hG : IsGrowthFunction a G) (b : ℕ) : G (G b) ≤ G^[9] b := by
  have hIdLe : id ≤ G := fun x => self_le_admissible_growth hG x
  have h7 : b ≤ G^[7] b := Function.id_le_iterate_of_id_le hIdLe 7 b
  have h := (hG.1.iterate 2) h7
  rw [← Function.iterate_add_apply] at h
  simpa using h

section ScaledEmbedding
variable {γ σ S : Type} [Fintype γ] [Fintype σ] [DecidableEq σ] [Field S] {s r : ℕ}
  (𝒮 : ScaledEmbedding γ s (σ ⊕ Fin r))

omit [Fintype γ] [DecidableEq σ] in
private theorem regular_iff_eval_zero_and_prod_ne_zero (c : γ → S) (t : Fin s → S) (ϑ : S) :
    𝒮.Regular2 c t ϑ ↔ evalCoeffPoly c t ϑ 𝒮.W = 0 ∧ evalCoeffPoly c t ϑ (Polynomial.derivative 𝒮.W) *
      ∏ l, (evalCoeffPoly c t ϑ (𝒮.A l) * evalCoeffPoly c t ϑ 𝒮.B) ≠ 0 := by
  simp only [ScaledEmbedding.Regular2, ScaledEmbedding.coord2, mul_ne_zero_iff, Finset.prod_ne_zero_iff, Finset.mem_univ,
    true_implies, div_ne_zero_iff]

private def constVarEmbedding : γ ⊕ Empty → σ ⊕ γ ⊕ Bool := Sum.elim (fun k => .inr (.inl k)) Empty.elim

private def standardEquations (e : Fin s ↪ σ) {J : Type} {κ : J → Type} (Y : ∀ j, κ j → MvPolynomial (γ ⊕ Empty) ℤ) :
    (Σ j, κ j) ⊕ Unit ⊕ Unit ⊕ σ → MvPolynomial (σ ⊕ γ ⊕ Bool) ℤ
  | .inl ⟨j, i⟩ => rename constVarEmbedding (Y j i)
  | .inr (.inl _) => flattenPoly e 𝒮.W
  | .inr (.inr (.inl _)) => X (.inr (.inr false)) *
      (flattenPoly e (Polynomial.derivative 𝒮.W) * ∏ l, (flattenPoly e (𝒮.A l) * flattenPoly e 𝒮.B)) - 1
  | .inr (.inr (.inr l)) => flattenPoly e 𝒮.B * X (.inl l) - flattenPoly e (𝒮.A (.inl l))

omit [Fintype γ] [DecidableEq σ] in
private theorem standardEquations_zero_iff (e : Fin s ↪ σ) {J : Type} {κ : J → Type}
    (Y : ∀ j, κ j → MvPolynomial (γ ⊕ Empty) ℤ) (x : σ → S) (c : γ → S) (ϑ y : S) :
    (∀ i, aeval (Sum.elim x (Sum.elim c fun b => cond b ϑ y)) (standardEquations 𝒮 e Y i) = 0) ↔
      (∀ j i, aeval (Sum.elim c (Empty.elim : Empty → S)) (Y j i) = 0) ∧ evalCoeffPoly c (x ∘ e) ϑ 𝒮.W = 0 ∧
        y * (evalCoeffPoly c (x ∘ e) ϑ (Polynomial.derivative 𝒮.W) *
          ∏ l, (evalCoeffPoly c (x ∘ e) ϑ (𝒮.A l) * evalCoeffPoly c (x ∘ e) ϑ 𝒮.B)) = 1 ∧
        ∀ l, evalCoeffPoly c (x ∘ e) ϑ 𝒮.B * x l = evalCoeffPoly c (x ∘ e) ϑ (𝒮.A (.inl l)) := by
  have hElimComp : Sum.elim x (Sum.elim c fun b => cond b ϑ y) ∘ constVarEmbedding = Sum.elim c (Empty.elim : Empty → S) := by
    funext k
    rcases k with k | k
    · rfl
    · exact k.elim
  simp only [Sum.forall, Sigma.forall, standardEquations, aeval_rename, hElimComp, aeval_flattenPoly, map_sub, map_mul, map_prod,
    aeval_X, map_one, sub_eq_zero, Sum.elim_inl, Sum.elim_inr, Bool.cond_false, forall_const]

omit [Fintype γ] [Fintype σ] [DecidableEq σ] in
private theorem isStandard_iff_equations (ρ : Fin r → MvPolynomial (σ ⊕ Fin r) ℤ) (e : Fin s ↪ σ) {J : Type}
    {D P : J → Polynomial (MvPolynomial ((γ ⊕ Empty) ⊕ Fin s) ℤ)}
    (hN : ∀ (S : Type) [Field S] (c : γ → S) (t : Fin s → S) (ϑ : S),
      ((𝒮.Regular2 c t ϑ → (∀ i, aeval (𝒮.coord2 c t ϑ) (ρ i) = 0) ∧ ∀ j, 𝒮.coord2 c t ϑ (.inl (e j)) = t j) ↔
        ∀ j, evalCoeffPoly c t ϑ 𝒮.W = 0 → evalCoeffPoly (Sum.elim c Empty.elim) t ϑ (D j) ≠ 0 →
          evalCoeffPoly (Sum.elim c Empty.elim) t ϑ (P j) = 0))
    {κ : J → Type} (Y : ∀ j, κ j → MvPolynomial (γ ⊕ Empty) ℤ)
    (hY : ∀ j (S : Type) [Field S] (c : γ → S) (u : Empty → S),
      ((∀ (S' : Type) [Field S'] [Algebra S S'] (t : Fin s → S') (ϑ : S'),
        evalCoeffPoly (algebraMap S S' ∘ c) t ϑ 𝒮.W = 0 → evalCoeffPoly (algebraMap S S' ∘ Sum.elim c u) t ϑ (D j) ≠ 0 →
          evalCoeffPoly (algebraMap S S' ∘ Sum.elim c u) t ϑ (P j) = 0) ↔ ∀ i, aeval (Sum.elim c u) (Y j i) = 0))
    (c : γ → S) :
    𝒮.IsStandard ρ c e ↔ ∀ j i, aeval (Sum.elim c (Empty.elim : Empty → S)) (Y j i) = 0 := by
  have hc : ∀ (S' : Type) [Field S'] [Algebra S S'],
      algebraMap S S' ∘ Sum.elim c (Empty.elim : Empty → S) = Sum.elim (algebraMap S S' ∘ c) Empty.elim := by
    intro S' _ _
    funext k
    rcases k with k | k
    · rfl
    · exact k.elim
  constructor
  · intro hV j
    refine (hY j S c Empty.elim).mp fun S' _ _ t ϑ hW hD => ?_
    rw [hc] at hD ⊢
    exact (hN S' _ t ϑ).mp (hV S' t ϑ) j hW hD
  · intro h S' _ _ t ϑ
    refine (hN S' _ t ϑ).mpr fun j hW hD => ?_
    have := (hY j S c Empty.elim).mpr (h j) S' t ϑ hW
    rw [hc] at this
    exact this hD

private theorem bounded_sub_one {τ : Type} {n : ℕ} {F : MvPolynomial τ ℤ} (h : Bounded2 n F) :
    Bounded2 (n + 1) (F - 1) := by
  rw [sub_eq_add_neg, ← map_one C]
  exact bounded_add2 h (bounded_neg2 (bounded_c_of_nat_abs_le (by simp [Nat.one_le_two_pow])))

omit [DecidableEq σ] in
private theorem bounded_standardEquations (ρ : Fin r → MvPolynomial (σ ⊕ Fin r) ℤ) {a g : ℕ} {G : ℕ → ℕ} (hG : IsGrowthFunction a G)
    (hσ : card σ + r ≤ a) (hsize : 𝒮.Size2 ρ g) (e : Fin s ↪ σ) {J : Type} {κ : J → Type}
    (Y : ∀ j, κ j → MvPolynomial (γ ⊕ Empty) ℤ) (hY : ∀ j i, Bounded2 ((G g + 2) ^ 4) (Y j i))
    (i : (Σ j, κ j) ⊕ Unit ⊕ Unit ⊕ σ) : Bounded2 (G (G g)) (standardEquations 𝒮 e Y i) := by
  have hW := bounded_flattenPoly e hsize.2.1
  have hB := bounded_flattenPoly e hsize.2.2.1
  have hA := fun l => bounded_flattenPoly e (hsize.2.2.2.1 l)
  have hGLeGG := self_le_admissible_growth hG (G g)
  have hm : (card σ + r) * (6 * g + 2) ≤ a * (6 * g + 2) := Nat.mul_le_mul_right _ hσ
  rcases i with ⟨j, i⟩ | _ | _ | l
  · refine polynomial_bound_mono ?_ (bounded_rename25 (hY j i) constVarEmbedding)
    refine le_trans ?_ (hG.2 (G g))
    unfold baseGrowth
    exact (Nat.pow_le_pow_left (by omega) 4).trans (Nat.pow_le_pow_right (by omega)
      ((by omega : 4 ≤ a + 10).trans (Nat.le_self_pow (by norm_num) _)))
  · exact polynomial_bound_mono ((le_growth_of_le_sq_bound hG g _ (by nlinarith)).trans hGLeGG) hW
  · have hSumBound := bounded_prod17 Finset.univ _ fun l _ => bounded_mul44 (hA l) hB
    rw [Finset.card_univ, Fintype.card_sum, Fintype.card_fin] at hSumBound
    have h := bounded_sub_one (bounded_mul44 (bounded_X (.inr (.inr false)))
      (bounded_mul44 (bounded_flattenPoly e (univariate_coefficient_bound_derivative3 hsize.2.1)) hSumBound))
    exact polynomial_bound_mono ((le_growth_of_le_sq_bound hG g _ (by nlinarith)).trans hGLeGG) h
  · have h := bounded_mul44 hB (bounded_X (σ := σ ⊕ γ ⊕ Bool) (.inl l))
    rw [standardEquations, sub_eq_add_neg]
    have h' := bounded_add2 h (bounded_neg2 (polynomial_bound_mono (Nat.le_succ _) (hA (.inl l))))
    exact polynomial_bound_mono ((le_growth_of_le_sq_bound hG g _ (by nlinarith)).trans hGLeGG) h'

end ScaledEmbedding

theorem standard_locus_definable : standardLocusAssembly := by
  intro hRoot existsSystem a G G' hGProp γ σ _ _ _ s r g 𝒮 ρ e hσ hsize
  obtain ⟨hG, hG'⟩ := hGProp
  obtain ⟨J, _, D, P, hPSpec, hN⟩ := existsSystem a G hG γ σ s r g 𝒮 ρ e hσ hsize
  have hR : ∀ j, ∃ (κ : Type) (_ : Fintype κ) (Y : κ → MvPolynomial (γ ⊕ Empty) ℤ),
      (∀ i, Bounded2 ((G g + 2) ^ 4) (Y i)) ∧ ∀ (S : Type) [Field S] (c : γ → S) (u : Empty → S),
        ((∀ (S' : Type) [Field S'] [Algebra S S'] (t : Fin s → S') (ϑ : S'),
          evalCoeffPoly (algebraMap S S' ∘ c) t ϑ 𝒮.W = 0 → evalCoeffPoly (algebraMap S S' ∘ Sum.elim c u) t ϑ (D j) ≠ 0 →
            evalCoeffPoly (algebraMap S S' ∘ Sum.elim c u) t ϑ (P j) = 0) ↔ ∀ i, aeval (Sum.elim c u) (Y i) = 0) :=
    fun j => hRoot γ Empty s (G g) 𝒮.W (D j) (P j) 𝒮.monic
      (univariate_coefficient_bound_mono (self_le_admissible_growth hG g) hsize.2.1) (hPSpec j).1 (hPSpec j).2
  choose κ hκ Y hYSpec29 hY using hR
  refine ⟨(Σ j, κ j) ⊕ Unit ⊕ Unit ⊕ σ, inferInstance, standardEquations 𝒮 e Y,
    fun i => polynomial_bound_mono ((growth_twice_le_iterate hG g).trans (hG' g)) (bounded_standardEquations 𝒮 ρ hG hσ hsize e Y hYSpec29 i),
    fun S _ _ x c ϑ => ?_⟩
  constructor
  · rintro ⟨y, h⟩
    obtain ⟨h1, h2, h3, h4⟩ := (standardEquations_zero_iff 𝒮 e Y x c ϑ y).mp h
    have hreg : 𝒮.Regular2 c (x ∘ e) ϑ := (regular_iff_eval_zero_and_prod_ne_zero 𝒮 c (x ∘ e) ϑ).mpr ⟨h2, right_ne_zero_of_mul_eq_one h3⟩
    refine ⟨(isStandard_iff_equations 𝒮 ρ e hN Y hY c).mpr h1, hreg, funext fun l => ?_⟩
    have hB : evalCoeffPoly c (x ∘ e) ϑ 𝒮.B ≠ 0 := (div_ne_zero_iff.mp (hreg.2.2 (.inl l))).2
    simp only [Function.comp_apply, ScaledEmbedding.coord2]
    rw [div_eq_iff hB, ← h4 l, mul_comm]
  · rintro ⟨hV, hreg, hx⟩
    obtain ⟨h2, hD⟩ := (regular_iff_eval_zero_and_prod_ne_zero 𝒮 c (x ∘ e) ϑ).mp hreg
    refine ⟨_, (standardEquations_zero_iff 𝒮 e Y x c ϑ _).mpr
      ⟨(isStandard_iff_equations 𝒮 ρ e hN Y hY c).mp hV, h2, inv_mul_cancel₀ hD, fun l => ?_⟩⟩
    have hB : evalCoeffPoly c (x ∘ e) ϑ 𝒮.B ≠ 0 := (div_ne_zero_iff.mp (hreg.2.2 (.inl l))).2
    rw [← congrFun hx l]
    simp only [Function.comp_apply, ScaledEmbedding.coord2]
    field_simp

end ArithmeticCore.ExtendedVars.PrimeDefects.MatchedGenerated.UniformBoundsImplyCenteredGaussian
