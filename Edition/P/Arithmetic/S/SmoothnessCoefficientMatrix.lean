/- Reading edition
Builds a block coefficient matrix combining derivative, quadratic and auxiliary relation
blocks, computes its action on vectors and its behavior under coefficient maps, and proves
the smoothness statement for bounded relations.
-/

module
public import P.Arithmetic.B.BoundedPolynomialBasicLemmas
public import P.Arithmetic.F.FormalSmoothnessJacobianRelations
public import P.Arithmetic.S.SmoothnessFromJacobianIdentity
public import P.Vojta.G.GrowthIterationAndJumpClosure

@[expose] public section

noncomputable section
namespace ArithmeticCore.Specialization12
open MvPolynomial ArithmeticCore.V.Vojta Fintype Matrix
open scoped Nat

namespace CoefficientMatrix

def linearizedRelationMatrix {R κ σ μ ν : Type} [CommRing R] [DecidableEq μ] (F : μ → MvPolynomial σ R)
    (H : ν → MvPolynomial σ R) (D : κ → μ → MvPolynomial σ R) :
    Matrix μ ((κ × μ) ⊕ (μ × μ × μ) ⊕ (μ × ν)) (MvPolynomial σ R) :=
  Matrix.of fun j x => match x with
    | .inl (t, k) => D t j * F k
    | .inr (.inl (j', l, k)) => if j' = j then F l * F k else 0
    | .inr (.inr (j', i)) => if j' = j then H i else 0

variable {R S κ σ μ ν : Type} [CommRing R] [CommRing S] [Fintype κ] [Fintype μ] [Fintype ν] [DecidableEq μ]

theorem mulVec_coeffMatrix_apply (F : μ → MvPolynomial σ R) (H : ν → MvPolynomial σ R) (D : κ → μ → MvPolynomial σ R)
    (x : (κ × μ) ⊕ (μ × μ × μ) ⊕ (μ × ν) → MvPolynomial σ R) (j : μ) :
    (linearizedRelationMatrix F H D *ᵥ x) j = ∑ t, D t j * ∑ k, x (.inl (t, k)) * F k +
      ∑ l, ∑ k, x (.inr (.inl (j, l, k))) * (F l * F k) + ∑ i, x (.inr (.inr (j, i))) * H i := by
  simp only [Matrix.mulVec, dotProduct, Fintype.sum_sum_type, Fintype.sum_prod_type, linearizedRelationMatrix,
    Matrix.of_apply]
  rw [add_assoc]
  congr 1
  · simp only [Finset.mul_sum]
    exact Finset.sum_congr rfl fun t _ => Finset.sum_congr rfl fun k _ => by ring
  · congr 1
    · rw [Finset.sum_eq_single j (fun b _ hb => by simp [hb]) (by simp)]
      exact Finset.sum_congr rfl fun l _ => Finset.sum_congr rfl fun k _ => by simp only [↓reduceIte]; ring
    · rw [Finset.sum_eq_single j (fun b _ hb => by simp [hb]) (by simp)]
      exact Finset.sum_congr rfl fun i _ => by simp only [↓reduceIte]; ring

omit [Fintype κ] [Fintype μ] [Fintype ν] in
theorem coeffMatrix_map2 (f : MvPolynomial σ R →+* MvPolynomial σ S) (F : μ → MvPolynomial σ R)
    (H : ν → MvPolynomial σ R) (D : κ → μ → MvPolynomial σ R) :
    (linearizedRelationMatrix F H D).map f = linearizedRelationMatrix (fun j => f (F j)) (fun i => f (H i)) fun t j => f (D t j) := by
  ext j x
  rcases x with ⟨t, k⟩ | ⟨j', l, k⟩ | ⟨j', i⟩ <;> simp [linearizedRelationMatrix, apply_ite f]

end CoefficientMatrix

open CoefficientMatrix in
theorem smoothness_of_bounded_relations : SmoothnessOfBoundedRelations := by
  intro G G' hGG' hBlockDefect hrel E g ι κ _ _ w z hw hz hs N hN hdvd
  classical
  have hGProp : Good G := hGG'.1
  have hSystem : RationalToIntegralSolution G := hBlockDefect.2.2.1
  obtain ⟨h, hh, hRelSpec⟩ := hrel E g ι w hw
  have hGraded : E.StructuralData (2 * g) (Sum.elim z w) := by
    refine ⟨by have := hw.1; omega, by rw [Fintype.card_sum]; have := hw.2.1; have := hz.2.1; omega, ?_⟩
    rintro (t | i)
    · obtain ⟨P, hP0, hPb, hPz⟩ := hz.2.2 t
      exact ⟨P, hP0, bounded_mono179 (by omega) hPb, hPz⟩
    · obtain ⟨P, hP0, hPb, hPz⟩ := hw.2.2 i
      exact ⟨P, hP0, bounded_mono179 (by omega) hPb, hPz⟩
  obtain ⟨F, hF, hFSpec⟩ := hrel E (2 * g) (κ ⊕ ι) (Sum.elim z w) hGraded
  obtain ⟨e, c, d, hq⟩ := exists_rational_jacobian_relation w z F h (G (2 * g))! (G g)! (Nat.factorial_ne_zero _)
    (Nat.factorial_ne_zero _) (fun j => (hF j).1) hFSpec hRelSpec hs
  have h2g : 2 * g ≤ G^[1] g := by
    have := hGProp.val_add_le (i := 0) (b := g) (x := g) (y := g) le_rfl le_rfl
    simpa [two_mul] using this
  have hTwoIterLe : G (2 * g) ≤ G^[2] g := hGProp.growth_le_step h2g
  have hgm : 2 * g < G (2 * g) := hGProp.lowerTail _
  have hGrowthDouble : G g ≤ G (2 * g) := hGProp.1 (by omega)
  have hThreeLe : 3 ≤ G^[2] g := le_trans (by norm_num) (hGProp.thousand_le_iterate g)
  have hFiveLe : 5 ≤ G^[3] g := hGProp.up (le_trans (by norm_num) (hGProp.thousand_le_iterate g)) (by norm_num)
  have hCubeLe : G (2 * g) ^ 3 ≤ G^[3] g := hGProp.twice_pow_le hTwoIterLe hThreeLe
  have hsize : 5 * G (2 * g) ^ 3 ≤ G^[4] g := hGProp.val_prod_le_add hFiveLe hCubeLe
  have hFiveIterLe : G (5 * G (2 * g) ^ 3) ≤ G^[5] g := hGProp.growth_le_step hsize
  have hOneLe : 1 ≤ G (2 * g) := by omega
  have hmM : G (2 * g) ≤ G (2 * g) ^ 3 := Nat.le_self_pow (by norm_num) (G (2 * g))
  have hmm : G (2 * g) * G (2 * g) ≤ G (2 * g) ^ 3 := by rw [pow_three]; exact Nat.le_mul_of_pos_left _ hOneLe
  have hLeFiveCube : G (2 * g) ≤ 5 * G (2 * g) ^ 3 := by omega
  have hκ : card κ ≤ g := hz.2.1
  have hι : card ι ≤ g := hw.2.1
  let H : Fin (G g) → MvPolynomial (κ ⊕ ι) ℤ := fun i => rename Sum.inr (h i)
  let A := linearizedRelationMatrix F H fun t j => pderiv (Sum.inl t) (F j)
  have hAdmissible : Small2 (5 * G (2 * g) ^ 3) A := by
    refine ⟨?_, ?_⟩
    · simp only [Fintype.card_sum, Fintype.card_prod, Fintype.card_fin]
      have h1 : card κ * G (2 * g) ≤ G (2 * g) * G (2 * g) := Nat.mul_le_mul_right _ (by omega)
      have h2 : G (2 * g) * G g ≤ G (2 * g) * G (2 * g) := Nat.mul_le_mul_left _ hGrowthDouble
      have h3 : G (2 * g) * G (2 * g) * G (2 * g) = G (2 * g) ^ 3 := by ring
      linarith
    · rintro j (⟨t, k⟩ | ⟨j', l, k⟩ | ⟨j', i⟩)
      · have hA : A j (.inl (t, k)) = pderiv (Sum.inl t) (F j) * F k := rfl
        rw [hA]
        exact bounded_mono179 (by omega) (bounded_mul47 (bounded_pderiv (hF j).2 (Sum.inl t)) (hF k).2)
      · have hA : A j (.inr (.inl (j', l, k))) = if j' = j then F l * F k else 0 := rfl
        rw [hA]
        split_ifs
        · exact bounded_mono179 (g := G (2 * g) + G (2 * g)) (by omega) (bounded_mul47 (hF l).2 (hF k).2)
        · exact bounded_zero _
      · have hA : A j (.inr (.inr (j', i))) = if j' = j then H i else 0 := rfl
        rw [hA]
        split_ifs
        · exact bounded_mono179 (g := G g) (by omega) (bounded_rename41 _ (hh i).2)
        · exact bounded_zero _
  have hb : ∀ j, Bounded2 (5 * G (2 * g) ^ 3) (F j) := fun j => bounded_mono179 hLeFiveCube (hF j).2
  have hex : ∃ x, A.map (castPoly2 ℚ) *ᵥ x = castPoly2 ℚ ∘ F := by
    refine ⟨fun x => match x with
      | .inl (t, k) => e t k
      | .inr (.inl (j, l, k)) => c j l k
      | .inr (.inr (j, i)) => d j i, ?_⟩
    funext j
    rw [coeffMatrix_map2, mulVec_coeffMatrix_apply, Function.comp_apply, hq j]
    simp only [H, pderiv_map]
  obtain ⟨N₀, x, hxBound, hxSpec, -, hx⟩ := hSystem (5 * G (2 * g) ^ 3) (κ ⊕ ι) (Fin (G (2 * g))) _ A F hAdmissible hb hex
  have hN₀ : N₀ ∣ N :=
    (Nat.dvd_factorial hxBound ((hxSpec.trans hFiveIterLe).trans (hGG'.le le_rfl (by norm_num)))).trans hdvd
  have hn₁ : (G (2 * g))! ∣ N :=
    (Nat.factorial_dvd_factorial (hGG'.le hTwoIterLe (by norm_num))).trans hdvd
  refine smooth_of_jacobian_relation w z F h N (G (2 * g))! N₀ hN hn₁ hN₀ (fun j => (hF j).1) hFSpec (fun i => (hh i).1)
    (fun t k => x (.inl (t, k))) (fun j l k => x (.inr (.inl (j, l, k)))) (fun j i => x (.inr (.inr (j, i)))) ?_
  intro j
  have := congrFun hx j
  rw [mulVec_coeffMatrix_apply, Pi.smul_apply] at this
  exact this.symm

end ArithmeticCore.Specialization12
