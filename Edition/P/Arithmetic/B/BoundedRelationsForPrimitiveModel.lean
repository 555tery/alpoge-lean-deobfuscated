/- Reading edition
Clears rational denominators, transfers rational kernels to integral ones under torsion
clearing, and combines iterated growth bounds to prove bounded relations exist for the
model.
-/

module
public import P.Arithmetic.P.PolynomialModelReductionAndRelations
public import P.Vojta.G.GrowthIterationAndJumpClosure

@[expose] public section

noncomputable section
namespace ArithmeticCore.Specialization12
open MvPolynomial ArithmeticCore.V.Vojta Fintype
open scoped Nat Matrix

private theorem bounded_of_le5 {σ : Type} {g g' : ℕ} {P : MvPolynomial σ ℤ} (h : g ≤ g') (hP : Bounded2 g P) :
    Bounded2 g' P :=
  (polynomial_bound_properties2 σ σ g g' P P).1 h hP

private theorem bounded_zero5 {σ : Type} {g : ℕ} : Bounded2 g (0 : MvPolynomial σ ℤ) := by
  obtain ⟨-, h, -⟩ := polynomial_bound_properties2 σ σ g g 0 0
  exact h

private theorem exists_int_of_den_dvd3 {q : ℚ} {n : ℕ} (h : q.den ∣ n) : ∃ k : ℤ, (n : ℚ) * q = k := by
  obtain ⟨t, rfl⟩ := h
  refine ⟨t * q.num, ?_⟩
  push_cast
  rw [← Rat.mul_den_eq_num]
  ring

private theorem smul_mem_range_of_den_dvd {σ : Type} (p : MvPolynomial σ ℚ) {n : ℕ} (h : ∀ c ∈ p.coeffs, c.den ∣ n) :
    n • p ∈ Set.range (map (Int.castRingHom ℚ)) := by
  rw [mem_range_map_iff_coeffs_subset]
  intro c hc
  obtain ⟨m, -, rfl⟩ := mem_coeffs_iff.mp hc
  rw [coeff_smul, nsmul_eq_mul]
  by_cases hm : p.coeff m = 0
  · exact ⟨0, by simp [hm]⟩
  · obtain ⟨k, hk⟩ := exists_int_of_den_dvd3 (h _ (coeff_mem_coeffs m hm))
    exact ⟨k, by simp [hk]⟩

private theorem exists_common_denominator_polynomials {σ κ : Type} [Finite κ] (z : κ → MvPolynomial σ ℚ) :
    ∃ n : ℕ, n ≠ 0 ∧ ∃ z' : κ → MvPolynomial σ ℤ, ∀ j, castPoly2 ℚ (z' j) = n • z j := by
  classical
  have := Fintype.ofFinite κ
  set n := ∏ j, ∏ c ∈ (z j).coeffs, c.den
  refine ⟨n, ?_, ?_⟩
  · exact Finset.prod_ne_zero_iff.mpr fun j _ => Finset.prod_ne_zero_iff.mpr fun c _ => c.den_ne_zero
  · have h : ∀ j, n • z j ∈ Set.range (map (Int.castRingHom ℚ)) := fun j =>
      smul_mem_range_of_den_dvd _ fun c hc =>
        (Finset.dvd_prod_of_mem _ hc).trans (Finset.dvd_prod_of_mem (fun j => ∏ c ∈ (z j).coeffs, c.den)
          (Finset.mem_univ j))
    exact ⟨fun j => (h j).choose, fun j => (h j).choose_spec⟩

theorem rational_kernel_to_integral {σ μ κ : Type} [Fintype κ] {m : ℕ} (A : Matrix μ κ (MvPolynomial σ ℤ))
    (B : Matrix κ (Fin m) (MvPolynomial σ ℤ)) (N : ℕ)
    (hB : ∀ x, A.map (castPoly2 ℚ) *ᵥ x = 0 → ∃ z, B.map (castPoly2 ℚ) *ᵥ z = x)
    (hT : ∀ (n : ℕ) (b : κ → MvPolynomial σ ℤ), n ≠ 0 → (∃ x, B *ᵥ x = n • b) →
      ∃ (a : ℕ) (x : Fin m → MvPolynomial σ ℤ), B *ᵥ x = N ^ a • b)
    (x : κ → MvPolynomial σ ℤ) (hx : A *ᵥ x = 0) :
    ∃ (a : ℕ) (z : Fin m → MvPolynomial σ ℤ), B *ᵥ z = N ^ a • x := by
  have h1 : A.map (castPoly2 ℚ) *ᵥ (castPoly2 ℚ ∘ x) = 0 := funext fun i => by
    rw [← RingHom.map_mulVec, hx, Pi.zero_apply, map_zero, Pi.zero_apply]
  obtain ⟨z, hz⟩ := hB _ h1
  obtain ⟨n, hn, z', hz'⟩ := exists_common_denominator_polynomials z
  refine hT n x hn ⟨z', funext fun i => MvPolynomial.map_injective (Int.castRingHom ℚ) Int.cast_injective ?_⟩
  have h2 : castPoly2 ℚ ∘ z' = n • z := funext hz'
  change castPoly2 ℚ ((B *ᵥ z') i) = castPoly2 ℚ ((n • x) i)
  rw [RingHom.map_mulVec, h2, Matrix.mulVec_smul, hz, Pi.smul_apply, Pi.smul_apply, map_nsmul]
  rfl

namespace ImportedModel
variable {K ι : Type} [Field K] [CharZero K] {g : ℕ} {w : ι → K} (M : ImportedModel g w) [Fintype ι] [DecidableEq ι]

theorem frame_coords_nsmul (n : ℕ) (a : (ι → Fin (g + 1)) → MvPolynomial (Fin M.dim) ℤ) :
    M.scaledMonomialSum (fun β => n • a β) = n • M.scaledMonomialSum a := by
  simp only [scaledMonomialSum, map_nsmul, smul_mul_assoc, Finset.smul_sum]

end ImportedModel

private theorem exists_padded_enum {R α : Type} [Zero R] [Fintype α] (h : α → R) {n : ℕ} (hn : card α ≤ n) :
    ∃ f : Fin n → R, (∀ k, f k = 0 ∨ ∃ a, f k = h a) ∧ ∀ a, ∃ k, f k = h a := by
  classical
  refine ⟨fun k => if hk : (k : ℕ) < card α then h ((equivFin α).symm ⟨k, hk⟩) else 0, fun k => ?_, fun a => ?_⟩
  · dsimp only
    split_ifs with hk
    exacts [Or.inr ⟨_, rfl⟩, Or.inl rfl]
  · refine ⟨⟨equivFin α a, (equivFin α a).2.trans_le hn⟩, ?_⟩
    simp

section GrowthBounds7
variable {G : ℕ → ℕ} (h : Good G) {i j b x y : ℕ}
include h

private theorem add_le_iterate_max_succ4 (hx : x ≤ G^[i] b) (hy : y ≤ G^[j] b) : x + y ≤ G^[max i j + 1] b :=
  h.val_add_le (h.up hx (le_max_left _ _)) (h.up hy (le_max_right _ _))

private theorem mul_le_iterate_max_succ4 (hx : x ≤ G^[i] b) (hy : y ≤ G^[j] b) : x * y ≤ G^[max i j + 1] b :=
  h.val_prod_le_add (h.up hx (le_max_left _ _)) (h.up hy (le_max_right _ _))

private theorem pow_le_iterate_max_succ4 (hx : x ≤ G^[i] b) (hy : y ≤ G^[j] b) : x ^ y ≤ G^[max i j + 1] b :=
  h.twice_pow_le (h.up hx (le_max_left _ _)) (h.up hy (le_max_right _ _))

end GrowthBounds7

theorem bounded_relations_of_model : BoundedRelationsOfModel := by
  intro G G' hL hHoms hExtension3 E g ι _ w hw
  classical
  obtain ⟨hExtend3, hPeriodAux, -⟩ := hHoms
  have hG := hL.1
  obtain ⟨M⟩ := hExtension3 E g ι w hw
  have FieldInequalityAt : G g ≤ G^[1] g := le_rfl
  have BigradedExtensionSystem : card ι ≤ G^[1] g := hw.2.1.trans (hG.lowerTail g).le
  have A1 : 1 ≤ G^[1] g := by have := hG.add_two_le_growth g; simp only [Function.iterate_one]; omega
  have A2 : 2 ≤ G^[1] g := by have := hG.add_two_le_growth g; simp only [Function.iterate_one]; omega
  have hInd2 : ∀ {x : ℕ}, x ≤ G^[99] g → x ≤ G' g := fun hx => hx.trans (hL.2 g)
  have hS : relationMatrixSizeBound (G g) (card ι) ≤ G^[30] g := by
    have tt := add_le_iterate_max_succ4 hG (mul_le_iterate_max_succ4 hG A2 FieldInequalityAt) A1
    exact hG.up (add_le_iterate_max_succ4 hG (add_le_iterate_max_succ4 hG (add_le_iterate_max_succ4 hG FieldInequalityAt (add_le_iterate_max_succ4 hG (add_le_iterate_max_succ4 hG (mul_le_iterate_max_succ4 hG
      (mul_le_iterate_max_succ4 hG BigradedExtensionSystem FieldInequalityAt) FieldInequalityAt) FieldInequalityAt) A1)) (add_le_iterate_max_succ4 hG (pow_le_iterate_max_succ4 hG (add_le_iterate_max_succ4 hG FieldInequalityAt A1) BigradedExtensionSystem)
      (add_le_iterate_max_succ4 hG (mul_le_iterate_max_succ4 hG (mul_le_iterate_max_succ4 hG BigradedExtensionSystem FieldInequalityAt) FieldInequalityAt) A1))) (add_le_iterate_max_succ4 hG FieldInequalityAt (add_le_iterate_max_succ4 hG
      (mul_le_iterate_max_succ4 hG (mul_le_iterate_max_succ4 hG BigradedExtensionSystem FieldInequalityAt) tt) (mul_le_iterate_max_succ4 hG BigradedExtensionSystem (mul_le_iterate_max_succ4 hG FieldInequalityAt (add_le_iterate_max_succ4 hG tt tt))))))
      (by norm_num)
  set g1 := relationMatrixSizeBound (G g) (card ι)
  have hB1 : G g1 ≤ G^[31] g := hG.growth_le_step hS
  have hTwoLe : G (G g1) ≤ G^[32] g := hG.growth_le_step hB1
  obtain ⟨m, B, hBs, hAB, hJacobian⟩ := hExtend3 g1 (Fin M.dim) _ _ M.relationMatrix M.small_relation_matrix
  have hT := hPeriodAux (G g1) _ _ _ B hBs
  have hKer := rational_kernel_to_integral M.relationMatrix B (G (G g1))! (fun x hx => hJacobian ℚ trivial
    (Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero _)).isUnit x hx) hT
  have hcol : ∀ j, M.relationMatrix *ᵥ (fun r => B r j) = 0 := fun j => funext fun i => by
    have := congrFun (congrFun hAB i) j
    rw [Matrix.mul_apply] at this
    exact this
  let coneGenerators : ι ⊕ Fin m → MvPolynomial ι ℤ := Sum.elim M.scaledEquation fun j => M.scaledMonomialSum fun β => B (.inl β) j
  have hm : m ≤ G g1 := by have := hBs.1; simp only [Fintype.card_fin] at this; omega
  have hCount : card (ι ⊕ Fin m) ≤ G' g := by
    rw [Fintype.card_sum, Fintype.card_fin]
    exact hInd2 (hG.up (add_le_iterate_max_succ4 hG BigradedExtensionSystem (hB1.trans' hm)) (by norm_num))
  obtain ⟨f, hfNeZero2, hf1⟩ := exists_padded_enum coneGenerators hCount
  have hInvGen : ∀ a, coneGenerators a ∈ Ideal.span (Set.range f) := fun a => by
    obtain ⟨k, hk⟩ := hf1 a
    exact Ideal.subset_span ⟨k, hk⟩
  refine ⟨f, fun k => ?_, fun F hF => ?_⟩
  · rcases hfNeZero2 k with h | ⟨a, h⟩
    · rw [h]
      exact ⟨zero_mem _, bounded_zero5⟩
    · rw [h]
      rcases a with l | j
      · refine ⟨M.scaled_equation_mem_ker l, bounded_of_le5 (hInd2 ?_) (M.bounded_scaled_equation l)⟩
        exact hG.up (add_le_iterate_max_succ4 hG (add_le_iterate_max_succ4 hG (add_le_iterate_max_succ4 hG FieldInequalityAt (mul_le_iterate_max_succ4 hG FieldInequalityAt FieldInequalityAt))
          (mul_le_iterate_max_succ4 hG FieldInequalityAt (add_le_iterate_max_succ4 hG FieldInequalityAt A1))) (add_le_iterate_max_succ4 hG FieldInequalityAt A1)) (by norm_num)
      · change M.scaledMonomialSum (fun β => B (.inl β) j) ∈ differenceChartEquations w ∧
          Bounded2 (G' g) (M.scaledMonomialSum fun β => B (.inl β) j)
        refine ⟨M.expansion_mem_ker_of_mul_vec_zero (fun r => B r j) (hcol j), bounded_of_le5 (hInd2 ?_)
          (M.bounded_expansion (b := G g1) _ fun β => hBs.2 _ _)⟩
        exact hG.up (add_le_iterate_max_succ4 hG (add_le_iterate_max_succ4 hG (add_le_iterate_max_succ4 hG hB1 (mul_le_iterate_max_succ4 hG hB1 FieldInequalityAt))
          (mul_le_iterate_max_succ4 hG BigradedExtensionSystem (mul_le_iterate_max_succ4 hG FieldInequalityAt (add_le_iterate_max_succ4 hG FieldInequalityAt A1)))) (pow_le_iterate_max_succ4 hG (add_le_iterate_max_succ4 hG FieldInequalityAt A1) BigradedExtensionSystem))
          (by norm_num)
  ·
    obtain ⟨k, a, hk⟩ := M.exists_scaled_expansion_mod_equations F
    have hIndexJ : Ideal.span (Set.range M.scaledEquation) ≤ Ideal.span (Set.range f) :=
      Ideal.span_le.mpr (by rintro _ ⟨l, rfl⟩; exact hInvGen (.inl l))
    have hJ' : Ideal.span (Set.range M.scaledEquation) ≤ differenceChartEquations w :=
      Ideal.span_le.mpr (by rintro _ ⟨l, rfl⟩; exact M.scaled_equation_mem_ker l)
    have ha : M.scaledMonomialSum a ∈ differenceChartEquations w := by
      have := Ideal.sub_mem _ (Ideal.mul_mem_left _ ((M.lead : MvPolynomial ι ℤ) ^ k) hF) (hJ' hk)
      rwa [sub_sub_cancel] at this
    obtain ⟨s, hs⟩ := M.exists_mul_vec_zero_of_expansion_mem a ha
    obtain ⟨e, z, hz⟩ := hKer _ hs
    set N := (G (G g1))!
    have hExp : (N ^ e) • M.scaledMonomialSum a ∈ Ideal.span (Set.range f) := by
      have h1 : M.scaledMonomialSum (fun β => ∑ j, B (.inl β) j * z j) = (N ^ e) • M.scaledMonomialSum a := by
        rw [← M.frame_coords_nsmul]
        congr 1
        funext β
        have := congrFun hz (.inl β)
        simp only [Matrix.mulVec, dotProduct, Pi.smul_apply, Sum.elim_inl] at this
        exact this
      rw [← h1, M.expansion_sum_mul]
      exact Ideal.sum_mem _ fun j _ => Ideal.mul_mem_left _ _ (hInvGen (.inr j))
    have hF' : (N ^ e) • ((M.lead : MvPolynomial ι ℤ) ^ k * F) ∈ Ideal.span (Set.range f) := by
      have : (N ^ e) • ((M.lead : MvPolynomial ι ℤ) ^ k * F) =
          (N ^ e) • M.scaledMonomialSum a + (N ^ e) • ((M.lead : MvPolynomial ι ℤ) ^ k * F - M.scaledMonomialSum a) := by
        rw [← smul_add, add_sub_cancel]
      rw [this]
      refine add_mem hExp ?_
      rw [nsmul_eq_mul]
      exact Ideal.mul_mem_left _ _ (hIndexJ hk)
    obtain ⟨r1, hr1⟩ := Nat.factorial_dvd_factorial (hInd2 (hG.up hTwoLe (by norm_num)))
    have hlead : M.lead ≤ G' g := hInd2 (hG.up (M.size.2.1.trans FieldInequalityAt) (by norm_num))
    obtain ⟨r2, hR5⟩ := Nat.dvd_factorial M.lead_pos hlead
    refine ⟨e + k, ?_⟩
    have key : (G' g)! ^ (e + k) • F =
        ((r1 ^ e * r2 ^ k : ℕ) : MvPolynomial ι ℤ) * ((N ^ e) • ((M.lead : MvPolynomial ι ℤ) ^ k * F)) := by
      have hKPow : (G' g)! ^ e = (N * r1) ^ e := by rw [← hr1]
      have E2 : (G' g)! ^ k = (M.lead * r2) ^ k := by rw [← hR5]
      rw [pow_add, hKPow, E2, nsmul_eq_mul, nsmul_eq_mul]
      push_cast
      ring
    rw [key]
    exact Ideal.mul_mem_left _ _ hF'

end ArithmeticCore.Specialization12
