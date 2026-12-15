/- Reading edition
Augments a polynomial matrix with diagonal blocks of extra generators, describes its
action on vectors and under ring maps, and uses it to transfer a bound between lifted
growth hypotheses.
-/

module
public import P.Arithmetic.Q.QuantitativeSyzygyAndIdealMembershipStatements
public import P.Vojta.G.GrowthIterationAndJumpClosure
public import P.Vojta.B.BoundedIntegerPolynomialClosure

@[expose] public section

noncomputable section
namespace ArithmeticCore.Specialization12
open MvPolynomial ArithmeticCore.V.Vojta Fintype Matrix
open scoped Nat

def augmentedMatrix5 {R μ ι κ : Type} [Zero R] [DecidableEq μ] (A : Matrix μ ι R) (f : κ → R) :
    Matrix μ (ι ⊕ μ × κ) R :=
  Matrix.of fun m s => Sum.elim (fun i => A m i) (fun p => if m = p.1 then f p.2 else 0) s

theorem augmentedMatrix_map2 {R S μ ι κ : Type} [CommRing R] [CommRing S] [DecidableEq μ] (ρ : R →+* S)
    (A : Matrix μ ι R) (f : κ → R) : (augmentedMatrix5 A f).map ρ = augmentedMatrix5 (A.map ρ) (ρ ∘ f) := by
  ext m s
  cases s with
  | inl i => simp [augmentedMatrix5]
  | inr p => by_cases h : m = p.1 <;> simp [augmentedMatrix5, h]

theorem mulVec_augmentedMatrix_apply {R μ ι κ : Type} [CommRing R] [DecidableEq μ] [Fintype μ] [Fintype ι] [Fintype κ]
    (A : Matrix μ ι R) (f : κ → R) (v : ι ⊕ μ × κ → R) (m : μ) :
    (augmentedMatrix5 A f *ᵥ v) m = (A *ᵥ (v ∘ Sum.inl)) m + ∑ j, f j * v (Sum.inr (m, j)) := by
  simp [augmentedMatrix5, Matrix.mulVec, dotProduct, Fintype.sum_sum_type, Fintype.sum_prod_type_right, ite_mul]

theorem augmented_bound_of_lift : IdealSyzygyFromUniversal := by
  intro G G' hL hS g σ μ ι κ _ _ _ _ A f hA hκ hf
  classical
  have hG := hL.1
  have hg₀ : G (g + g * g) ≤ G' g := by
    have h0 : g ≤ G^[0] g := le_rfl
    have h1 : g ≤ G^[1] g := hG.up h0 (by norm_num)
    have h2 : g + g * g ≤ G^[2] g := hG.val_add_le h1 (hG.val_prod_le_add h0 h0)
    exact hL.le (hG.growth_le_step h2) (by norm_num)
  have hμ : card μ ≤ g := by have := hA.1; omega
  have hUpper : Small2 (g + g * g) (augmentedMatrix5 A f) := by
    refine ⟨?_, fun m s => ?_⟩
    · simp only [Fintype.card_sum, Fintype.card_prod]
      have := hA.1
      have := Nat.mul_le_mul hμ hκ
      omega
    · cases s with
      | inl i => exact (polynomial_bound_properties2 σ σ g _ _ 0).1 (by omega) (hA.2 m i)
      | inr p =>
        by_cases h : m = p.1
        · simpa [augmentedMatrix5, h] using (polynomial_bound_properties2 σ σ g _ _ 0).1 (by omega) (hf p.2)
        · simpa [augmentedMatrix5, h] using (polynomial_bound_properties2 σ σ (g + g * g) 0 0 0).2.1
  obtain ⟨n, B', hB', hAB', hSolution⟩ := hS (g + g * g) σ μ (ι ⊕ μ × κ) (augmentedMatrix5 A f) hUpper
  refine ⟨n, B'.submatrix Sum.inl id, ⟨?_, fun i l => (polynomial_bound_properties2 σ σ _ _ _ 0).1 hg₀ (hB'.2 _ _)⟩, ?_, ?_⟩
  · have := hB'.1
    simp only [Fintype.card_sum, Fintype.card_prod] at this
    omega
  · intro m l
    have key := mulVec_augmentedMatrix_apply A f (fun s => B' s l) m
    have h0 : (augmentedMatrix5 A f *ᵥ fun s => B' s l) m = 0 := by
      simpa [Matrix.mul_apply, Matrix.mulVec, dotProduct] using congrFun (congrFun hAB' m) l
    have hAB : (A * B'.submatrix Sum.inl id) m l = -∑ j, B' (Sum.inr (m, j)) l * f j := by
      have e : (A * B'.submatrix Sum.inl id) m l = (A *ᵥ ((fun s => B' s l) ∘ Sum.inl)) m := by
        simp [Matrix.mul_apply, Matrix.mulVec, dotProduct]
      rw [e, eq_neg_iff_add_eq_zero, ← h0, key]
      simp [mul_comm]
    rw [hAB]
    exact neg_mem (Ideal.sum_mem _ fun j _ => Ideal.mul_mem_left _ _ (Ideal.subset_span ⟨j, rfl⟩))
  · intro Λ _ hunit x hx
    have hUnit3 : IsUnit ((G (g + g * g))! : Λ) :=
      isUnit_of_dvd_unit (Nat.cast_dvd_cast (Nat.factorial_dvd_factorial hg₀)) hunit
    choose c hc using fun m => Ideal.mem_span_range_iff_exists_fun.mp (hx m)
    let x' : ι ⊕ μ × κ → MvPolynomial σ Λ := Sum.elim x fun p => -c p.1 p.2
    have hx' : (augmentedMatrix5 A f).map (castPoly2 Λ) *ᵥ x' = 0 := by
      rw [augmentedMatrix_map2]
      funext m
      rw [mulVec_augmentedMatrix_apply]
      have e : x' ∘ Sum.inl = x := rfl
      rw [e, ← hc m]
      simp [x', mul_comm]
    obtain ⟨z, hz⟩ := hSolution Λ trivial hUnit3 x' hx'
    refine ⟨z, funext fun i => ?_⟩
    simpa [Matrix.mulVec, dotProduct, x'] using congrFun hz (Sum.inl i)

end ArithmeticCore.Specialization12
