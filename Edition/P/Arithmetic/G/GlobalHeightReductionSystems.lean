/- Reading edition
Bounds coefficient sizes under subtraction, renaming and multiplication by variables,
builds an auxiliary polynomial system with an inverted parameter, and uses a generic point
to reduce height questions globally.
-/

module
public import P.Arithmetic.E.EffectiveNullstellensatzStatements
public import P.Vojta.B.BoundedIntegerPolynomialClosure

@[expose] public section

noncomputable section
namespace ArithmeticCore.HeightGrowth
open MvPolynomial ArithmeticCore.V.Vojta
open Fintype (card)

namespace HeightTransfer2

theorem sum_natAbs_coeff_sub_le2 {σ : Type} (P Q : MvPolynomial σ ℤ) :
    ∑ a ∈ (P - Q).support, ((P - Q).coeff a).natAbs ≤
      ∑ a ∈ P.support, (P.coeff a).natAbs + ∑ a ∈ Q.support, (Q.coeff a).natAbs := by
  classical
  calc ∑ a ∈ (P - Q).support, ((P - Q).coeff a).natAbs
      ≤ ∑ a ∈ P.support ∪ Q.support, ((P - Q).coeff a).natAbs :=
        Finset.sum_le_sum_of_subset (support_sub σ P Q)
    _ ≤ ∑ a ∈ P.support ∪ Q.support, ((P.coeff a).natAbs + (Q.coeff a).natAbs) :=
        Finset.sum_le_sum fun a _ => by rw [coeff_sub]; exact Int.natAbs_sub_le _ _
    _ = ∑ a ∈ P.support ∪ Q.support, (P.coeff a).natAbs + ∑ a ∈ P.support ∪ Q.support, (Q.coeff a).natAbs :=
        Finset.sum_add_distrib
    _ = _ := by
        congr 1
        · exact (Finset.sum_subset Finset.subset_union_left fun a _ ha => by
            simp [notMem_support_iff.mp ha]).symm
        · exact (Finset.sum_subset Finset.subset_union_right fun a _ ha => by
            simp [notMem_support_iff.mp ha]).symm

theorem sum_natAbs_coeff_mul_X {σ : Type} (P : MvPolynomial σ ℤ) (u : σ) :
    ∑ a ∈ (P * X u).support, ((P * X u).coeff a).natAbs = ∑ a ∈ P.support, (P.coeff a).natAbs := by
  rw [support_mul_X, Finset.sum_map]
  simp [coeff_mul_X]

theorem bounded_mul_X_sub_one2 {σ : Type} {e : ℕ} (he : 1 ≤ e) {P : MvPolynomial σ ℤ} (hP : Bounded2 (e - 1) P)
    (u : σ) : Bounded2 e (P * X u - 1) := by
  obtain ⟨k, rfl⟩ : ∃ k, e = k + 1 := ⟨e - 1, by omega⟩
  simp only [Nat.add_sub_cancel] at hP
  refine ⟨(totalDegree_sub _ _).trans (max_le ((totalDegree_mul _ _).trans ?_) (by simp)), ?_⟩
  · rw [totalDegree_X]
    have := hP.1
    omega
  · refine (sum_natAbs_coeff_sub_le2 _ _).trans ?_
    rw [sum_natAbs_coeff_mul_X]
    have h1 : ∑ a ∈ (1 : MvPolynomial σ ℤ).support, ((1 : MvPolynomial σ ℤ).coeff a).natAbs ≤ 1 := by
      simp
    have h2 : 1 ≤ 2 ^ k := Nat.one_le_two_pow
    have h3 := hP.2
    rw [pow_succ]
    omega

theorem bounded_mono142 {σ : Type} {g g' : ℕ} {P : MvPolynomial σ ℤ} (h : g ≤ g') (hP : Bounded2 g P) :
    Bounded2 g' P :=
  ⟨hP.1.trans h, hP.2.trans (Nat.pow_le_pow_right two_pos h)⟩

theorem bounded_rename35 {σ τ : Type} {g : ℕ} {P : MvPolynomial σ ℤ} (hP : Bounded2 g P) (f : σ → τ) :
    Bounded2 g (rename f P) :=
  (polynomial_bound_properties2 σ τ g g P 0).2.2.2.2.2.2.2.2.2.1 hP f

theorem one_le_certificateBound (M g : ℕ) : 1 ≤ certificateBound M g :=
  Nat.one_le_pow _ _ (by omega)

theorem le_heightBudget (M g : ℕ) : g ≤ certificateBound M g :=
  (by omega : g ≤ g + M + 3).trans (Nat.le_self_pow (by positivity) _)

def invertedParameterSystem {σ γ κ' : Type} (V : κ' → MvPolynomial (σ ⊕ γ) ℤ) (R : Finset (MvPolynomial γ ℤ))
    (μ : MvPolynomial γ ℤ) : κ' ⊕ (R ⊕ Unit) → MvPolynomial (σ ⊕ (γ ⊕ Unit)) ℤ
  | .inl i => rename (Sum.map id Sum.inl) (V i)
  | .inr (.inl r) => rename (Sum.inr ∘ Sum.inl) r.1
  | .inr (.inr _) => rename (Sum.inr ∘ Sum.inl) μ * X (Sum.inr (Sum.inr ())) - 1

theorem invertedParameterSystem_zero_iff {σ γ κ' Ω : Type} [CommRing Ω] (V : κ' → MvPolynomial (σ ⊕ γ) ℤ)
    (R : Finset (MvPolynomial γ ℤ)) (μ : MvPolynomial γ ℤ) (t : σ → Ω) (y : γ ⊕ Unit → Ω) :
    (∀ i, aeval (Sum.elim t y) (invertedParameterSystem V R μ i) = 0) ↔
      (∀ i, aeval (Sum.elim t (y ∘ Sum.inl)) (V i) = 0) ∧ (∀ r ∈ R, aeval (y ∘ Sum.inl) r = 0) ∧
        aeval (y ∘ Sum.inl) μ * y (Sum.inr ()) = 1 := by
  have e1 : Sum.elim t y ∘ Sum.map id Sum.inl = Sum.elim t (y ∘ Sum.inl) := by
    funext x
    cases x <;> rfl
  have e2 : Sum.elim t y ∘ (Sum.inr ∘ Sum.inl) = y ∘ Sum.inl := rfl
  simp only [Sum.forall, invertedParameterSystem, aeval_rename, e1, e2, map_sub, map_mul, aeval_X, map_one, sub_eq_zero,
    Sum.elim_inr, Subtype.forall]
  constructor
  · rintro ⟨hV, hR, hy⟩
    exact ⟨hV, hR, hy ()⟩
  · rintro ⟨hV, hR, hy⟩
    exact ⟨hV, hR, fun _ => hy⟩

def genericPoint2 (σ : Type) : σ → AlgebraicClosure (FractionRing (MvPolynomial σ ℚ)) :=
  ((algebraMap (FractionRing (MvPolynomial σ ℚ)) _).comp (algebraMap (MvPolynomial σ ℚ) _)).toRatAlgHom ∘ X

theorem genericPoint_algebraicIndependent (σ : Type) : AlgebraicIndependent ℚ (genericPoint2 σ) :=
  (algebraicIndependent_X σ ℚ).map'
    ((algebraMap (FractionRing (MvPolynomial σ ℚ)) _).injective.comp (IsFractionRing.injective _ _))

theorem aeval_ne_zero_of_algebraicIndependent2 {σ Ω : Type} [Field Ω] [CharZero Ω] {t : σ → Ω} (ht : AlgebraicIndependent ℚ t)
    {P : MvPolynomial σ ℤ} (hP : P ≠ 0) : aeval t P ≠ 0 := by
  intro h
  apply hP
  have h' : aeval t (map (algebraMap ℤ ℚ) P) = aeval t (0 : MvPolynomial σ ℚ) := by
    rw [aeval_map_algebraMap, h, map_zero]
  exact map_injective _ (algebraMap ℤ ℚ).injective_int ((ht h').trans (map_zero _).symm)

end HeightTransfer2

open HeightTransfer2 in
theorem global_height_reduction : ConstructibleImpliesHeightTransfer := by
  intro hEval σ γ ι κ κ' _ _ _ _ M g V Y _ hι hV hY hgen Ω _ _ _ t c hVc
  obtain ⟨μ, R, hμ, hMuAux, hR, hEvalSpec⟩ := hEval γ ι κ Ω M g Y c hι hY
  have he := one_le_certificateBound M g
  have hB : ∀ i, Bounded2 (certificateBound M g) (invertedParameterSystem V R μ i) := by
    rintro (i | r | _)
    · exact bounded_rename35 (bounded_mono142 (le_heightBudget M g) (hV i)) _
    · exact bounded_rename35 (hR r.1 r.2).1 _
    · exact bounded_mul_X_sub_one2 he (bounded_rename35 hμ _) _
  have hcard : card (γ ⊕ Unit) ≤ M + 1 := by
    rw [Fintype.card_sum, Fintype.card_unit]
    omega
  have hInvertedSystem : HasCommonZeroAt (invertedParameterSystem V R μ) t :=
    ⟨Sum.elim c fun _ => (aeval c μ)⁻¹, (invertedParameterSystem_zero_iff V R μ t _).2
      ⟨hVc, fun r hr => (hR r hr).2, mul_inv_cancel₀ hMuAux⟩⟩
  obtain ⟨μs, polySystem, -, hμst, hRs, hS⟩ := hEval σ (γ ⊕ Unit) _ Ω (M + 1) _ (invertedParameterSystem V R μ) t hcard hB
  by_cases hex : ∃ r ∈ polySystem, r ≠ 0
  · obtain ⟨r, hr, hr0⟩ := hex
    exact Or.inl ⟨r, hr0, (hRs r hr).1, (hRs r hr).2⟩
  push Not at hex
  right
  have hμs : μs ≠ 0 := by
    rintro rfl
    simp at hμst
  have hSigmaSpec := genericPoint_algebraicIndependent σ
  obtain ⟨y, hy⟩ := (hS _ (genericPoint2 σ) (aeval_ne_zero_of_algebraicIndependent2 hSigmaSpec hμs)
    (fun r hr => by rw [hex r hr, map_zero])).2 hInvertedSystem
  obtain ⟨hOriginalZero, hRZero, hInverseEq⟩ := (invertedParameterSystem_zero_iff V R μ _ y).1 hy
  exact (hEvalSpec _ (y ∘ Sum.inl) (left_ne_zero_of_mul_eq_one hInverseEq) hRZero).1 (hgen _ _ _ hSigmaSpec hOriginalZero)

end ArithmeticCore.HeightGrowth
