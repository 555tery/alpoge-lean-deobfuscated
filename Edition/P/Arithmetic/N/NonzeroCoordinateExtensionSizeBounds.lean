/- Reading edition
Bounds degrees and coefficient norms under coordinate substitution, deduces a system size
bound of 2g + 1 and represents extended coordinates by bounded polynomials.
-/

import P.Arithmetic.N.NonzeroCoordinateExtensionConstruction
import P.Arithmetic.S.SmallPolynomialClosure

noncomputable section
namespace ArithmeticCore.UniformExplicitBoundsForm.NonzeroCoordinateExtension
open MvPolynomial ArithmeticCore.V ArithmeticCore.V.FourPointHypotheses ArithmeticCore.V.Vojta ArithmeticCore.UniformSelection.PolyNorms

theorem coeffL1Norm_rename2 {σ τ : Type} {f : σ → τ} (hf : Function.Injective f) (P : MvPolynomial σ ℤ) :
    coeffNatAbsSum5 (rename f P) = coeffNatAbsSum5 P := by
  classical
  unfold coeffNatAbsSum5
  rw [support_rename_of_injective hf, Finset.sum_image fun m _ m' _ h => Finsupp.mapDomain_injective hf h]
  simp [coeff_rename_mapDomain f hf]

theorem coeffL1Norm_sub_le {σ : Type} (P Q : MvPolynomial σ ℤ) : coeffNatAbsSum5 (P - Q) ≤ coeffNatAbsSum5 P + coeffNatAbsSum5 Q := by
  rw [sub_eq_add_neg]
  exact (coeff_l1_norm_add_le _ _).trans (by rw [coeff_l1_norm_neg])

theorem small_X4 {σ : Type} (n : σ) : Small2 2 1 (X n : MvPolynomial σ ℤ) := by
  refine ⟨(totalDegree_X n).le, ?_⟩
  rw [X, coeff_l1_norm_monomial]
  norm_num

theorem small_var_sub_const {σ : Type} (n : σ) {t : ℤ} (ht : t.natAbs ≤ 1) : Small2 2 1 (X n - C t : MvPolynomial σ ℤ) := by
  refine ⟨(totalDegree_sub _ _).trans (max_le (totalDegree_X n).le (by rw [totalDegree_C]; omega)),
    (coeffL1Norm_sub_le _ _).trans ?_⟩
  rw [X, C_apply, coeff_l1_norm_monomial, coeff_l1_norm_monomial]
  norm_num
  omega

theorem aeval_small_bounds {σ τ : Type} {b : ℕ} (Φ : σ → MvPolynomial τ ℤ) (hΦ : ∀ m, Small2 2 1 (Φ m))
    {P : MvPolynomial σ ℤ} (hP : Bounded2 b P) :
    (aeval Φ P).totalDegree ≤ b ∧ coeffNatAbsSum5 (aeval Φ P) ≤ 2 ^ b * 2 ^ b := by
  have hm : ∀ m ∈ P.support, 1 * (m.sum fun _ e => e) ≤ b := fun m hm => by
    rw [one_mul]
    exact (le_totalDegree hm).trans hP.1
  rw [P.as_sum, map_sum]
  constructor
  · exact (totalDegree_finsetSum _ _).trans
      (Finset.sup_le fun m hm' => (aeval_monomial_bounds2 Φ hΦ m _).1.trans (hm m hm'))
  · refine (coeff_l1_norm_sum_le _ _).trans ?_
    calc ∑ m ∈ P.support, coeffNatAbsSum5 (aeval Φ (monomial m (P.coeff m)))
        ≤ ∑ m ∈ P.support, (P.coeff m).natAbs * 2 ^ b := Finset.sum_le_sum fun m hm' =>
          (aeval_monomial_bounds2 Φ hΦ m _).2.trans (Nat.mul_le_mul_left _ (Nat.pow_le_pow_right (by norm_num) (hm m hm')))
      _ = (∑ m ∈ P.support, (P.coeff m).natAbs) * 2 ^ b := by rw [Finset.sum_mul]
      _ ≤ 2 ^ b * 2 ^ b := Nat.mul_le_mul_right _ hP.2

variable {k : Type} [Field k] {d N : ℕ} (𝓛 : RationalPolynomialData (Fin d) 0) (a : Fin d → k) (ξ : Fin N → MvPolynomial (Fin d) ℤ)

theorem small_coord (l : Fin d) : Small2 2 1 (coord2 𝓛 a ξ l) := by
  by_cases h : l ∈ Finset.univ.map 𝓛.e
  · obtain ⟨j, -, rfl⟩ := Finset.mem_map.1 h
    rw [coord_embedding]
    exact small_X4 _
  · rw [coord_complement 𝓛 a ξ ⟨l, h⟩, auxiliaryVar]
    exact small_var_sub_const _ (nat_abs_shift_le_one2 a l)

theorem small_lift_substitution (m : 𝓛.γ ⊕ Fin d) :
    Small2 2 1 (Sum.elim (fun g => X (.inl g)) (fun l => rename .inr (coord2 𝓛 a ξ l)) m :
      MvPolynomial (𝓛.γ ⊕ ExtendedIndex 𝓛 a ξ) ℤ) := by
  rcases m with g | l
  · exact small_X4 _
  · have h := small_coord 𝓛 a ξ l
    exact ⟨(totalDegree_rename_le _ _).trans h.1, by rw [Sum.elim_inr, coeffL1Norm_rename2 Sum.inr_injective]; exact h.2⟩

theorem lift_degree_and_coeff_norm_le {b : ℕ} {P : MvPolynomial (𝓛.γ ⊕ Fin d) ℤ} (hP : Bounded2 b P) :
    (lift 𝓛 a ξ P).totalDegree ≤ b ∧ coeffNatAbsSum5 (lift 𝓛 a ξ P) ≤ 2 ^ b * 2 ^ b :=
  aeval_small_bounds _ (small_lift_substitution 𝓛 a ξ) hP

theorem bounded_rename_of_injective25 {σ τ : Type} {f : σ → τ} (hf : Function.Injective f) {b : ℕ} {P : MvPolynomial σ ℤ}
    (hP : Bounded2 b P) : Bounded2 b (rename f P) :=
  ⟨(totalDegree_rename_le _ _).trans hP.1, (coeffL1Norm_rename2 hf P).trans_le hP.2⟩

theorem bounded_jacobianMatrix {g e : ℕ} (hg : 𝓛.Size2 g) (hEndpoint3 : e ≤ g) (hξ : ∀ i, Bounded2 e (ξ i)) (δ : ExtendedVars 𝓛 a ξ) :
    Bounded2 (2 * g + 1) (jacobianMatrix 𝓛 a ξ δ) := by
  have h2 : ∀ n : ℕ, n ≤ g → 2 ^ n * 2 ^ n ≤ 2 ^ (2 * g) := fun n hn => by
    rw [← pow_add]
    exact Nat.pow_le_pow_right (by norm_num) (by omega)
  have h3 : 2 ^ (2 * g + 1) = 2 ^ (2 * g) + 2 ^ (2 * g) := by ring
  have h4 : 1 ≤ 2 ^ (2 * g) := Nat.one_le_two_pow
  rcases δ with u | _ | z
  · have h := lift_degree_and_coeff_norm_le 𝓛 a ξ (hg.2.1 u.1)
    exact ⟨h.1.trans (by omega), h.2.trans ((h2 g le_rfl).trans (by omega))⟩
  · rw [jacobianMatrix, auxiliaryVar, rename_X]
    refine ⟨(totalDegree_sub _ _).trans (max_le ((totalDegree_X _).trans_le (by omega)) (by simp)),
      (coeffL1Norm_sub_le _ _).trans ?_⟩
    rw [X, coeff_l1_norm_monomial, coeff_l1_norm_one]
    omega
  · have h := lift_degree_and_coeff_norm_le 𝓛 a ξ (bounded_rename_of_injective25 Sum.inr_injective (hξ z.1))
    rw [jacobianMatrix, auxiliaryVar, rename_X]
    refine ⟨(totalDegree_sub _ _).trans (max_le ((totalDegree_X _).trans_le (by omega)) (h.1.trans (by omega))),
      (coeffL1Norm_sub_le _ _).trans ?_⟩
    rw [X, coeff_l1_norm_monomial]
    have := (h.2.trans (h2 e hEndpoint3))
    simp only [Int.natAbs_one]
    omega

theorem extended_system_size {g e : ℕ} (hg : 𝓛.Size2 g) (hEndpoint3 : e ≤ g) (hξ : ∀ i, Bounded2 e (ξ i)) :
    (wittSubstFamily 𝓛 a ξ).Size2 (2 * g + 1) :=
  ⟨hg.1.trans (by omega), fun _ => ⟨by simp [wittSubstFamily], by simp [wittSubstFamily]⟩,
    fun j => bounded_jacobianMatrix 𝓛 a ξ hg hEndpoint3 hξ (finsetEnum 𝓛 a ξ j)⟩

theorem extended_coord_eq_bounded_aeval {e : ℕ} (he : 0 < e) (hξ : ∀ i, Bounded2 e (ξ i)) (l : ExtendedIndex 𝓛 a ξ) :
    ∃ P : MvPolynomial (Fin d) ℤ, Bounded2 e P ∧ trivialAbelianVariety 𝓛 a ξ l = aeval a P := by
  have h2 : 2 ≤ 2 ^ e := by
    calc 2 = 2 ^ 1 := by norm_num
      _ ≤ 2 ^ e := Nat.pow_le_pow_right (by norm_num) he
  rcases l with j | j
  · refine ⟨X (𝓛.e j), ⟨(totalDegree_X _).trans_le he, ?_⟩, by simp [trivialAbelianVariety]⟩
    have := (small_X4 (𝓛.e j)).2
    exact this.trans (by simpa using h2)
  · simp only [trivialAbelianVariety, Sum.elim_inr]
    rcases finsetEnum 𝓛 a ξ j with u | _ | z
    · have hs := small_var_sub_const u.1 (t := -shift a u.1) (by simpa using nat_abs_shift_le_one2 a u.1)
      refine ⟨X u.1 - C (-shift a u.1), ⟨hs.1.trans he, hs.2.trans (by simpa using h2)⟩, ?_⟩
      simp [auxiliaryValue]
    · exact ⟨1, ⟨by simp, by rw [← coeffNatAbsSum5, coeff_l1_norm_one]; exact Nat.one_le_two_pow⟩, by simp [auxiliaryValue]⟩
    · exact ⟨ξ z.1, hξ z.1, rfl⟩

end ArithmeticCore.UniformExplicitBoundsForm.NonzeroCoordinateExtension
