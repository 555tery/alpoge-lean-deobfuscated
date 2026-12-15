/- Reading edition
Builds affine-compatible rational SL2 matrices from polynomial pairs satisfying jet
constraints and a nodal determinant identity, and proves local Borel factorization at
affine points via coprime column denominators.
-/

module

public import P.PrimeCoordinates.R.RationalSLTwoSectionTransport
public import P.PrimeCoordinates.S.SL2ActionOnGradedFiltrations
public import P.PrimeCoordinates.P.PairScoreMaximizers

@[expose] public section

open Polynomial Matrix
noncomputable section
namespace AuxiliaryTheory.PrimeCoordinates.RationalSections
variable {K : Type} [Field K] {k : ℕ} {b : Fin k → K} {l : Fin k → OnePoint K} {n : Fin k → ℕ}

section Entries
variable {A : Type} [CommRing A] (g g' : SpecialLinearGroup (Fin 2) A) (t : Aˣ)
theorem sl2_mul_apply (i j : Fin 2) : (g * g') i j = g i 0 * g' 0 j + g i 1 * g' 1 j :=
  (Matrix.mul_apply (M := g.1) (N := g'.1)).trans (Fin.sum_univ_two _)
theorem sl2_inv_entries : g⁻¹ 0 0 = g 1 1 ∧ g⁻¹ 0 1 = -g 0 1 ∧ g⁻¹ 1 0 = -g 1 0 ∧ g⁻¹ 1 1 = g 0 0 := by
  rw [SpecialLinearGroup.SL2_inv_expl]
  exact ⟨rfl, rfl, rfl, rfl⟩
theorem inv_diagonalTorus_mul_entries (j : Fin 2) :
    ((diagonalTorus t)⁻¹ * g) 0 j = t * g 0 j ∧ ((diagonalTorus t)⁻¹ * g) 1 j = (t⁻¹ : Aˣ) * g 1 j := by
  obtain ⟨h₀, h₁, h₂, h₃⟩ := sl2_inv_entries (diagonalTorus t)
  rw [sl2_mul_apply, sl2_mul_apply, h₀, h₁, h₂, h₃]
  simp [diagonalTorus]
theorem mul_inv_diagonalTorus_entries (i : Fin 2) :
    (g * (diagonalTorus t)⁻¹) i 0 = t * g i 0 ∧ (g * (diagonalTorus t)⁻¹) i 1 = (t⁻¹ : Aˣ) * g i 1 := by
  obtain ⟨h₀, h₁, h₂, h₃⟩ := sl2_inv_entries (diagonalTorus t)
  rw [sl2_mul_apply, sl2_mul_apply, h₀, h₁, h₂, h₃]
  simp [diagonalTorus, mul_comm]
end Entries

theorem finiteVanishingProduct_eq_nodePoly_sq : finiteVanishingProduct n Finset.univ (fun v => (b v : OnePoint K)) =
    nodePoly b n * nodePoly b n := by
  rw [finiteVanishingProduct, nodePoly, ← Finset.prod_mul_distrib]
  exact Finset.prod_congr rfl fun v _ => by simp [two_mul, pow_add]

theorem node_pow_dvd_of_jets {D : ℕ} {x y : K[X]} (h : SatisfiesJetConstraints n Finset.univ (fun v =>
    (b v : OnePoint K)) l D x y) (v : Fin k) :
    (X - C (b v)) ^ (2 * n v) ∣ C ((weylOrUnipotent (l v))⁻¹ 1 0) * x + C ((weylOrUnipotent (l v))⁻¹ 1 1) * y := by
  have hd : (X - C (b v)) ^ (2 * n v) ∣ targetPolynomial (l v) x y := by
    rcases eq_or_ne (targetPolynomial (l v) x y) 0 with h₀ | h₀
    · simp [h₀]
    · exact (le_rootMultiplicity_iff h₀).1 ((h.2.2 v (Finset.mem_univ v)).resolve_left h₀)
  rw [(sl2_inv_entries _).2.2.1, (sl2_inv_entries _).2.2.2]
  generalize l v = s at hd
  induction s using OnePoint.rec with
  | infty =>
    change _ ∣ C (-1) * x + C 0 * y
    simpa [targetPolynomial] using hd
  | coe c =>
    change _ ∣ C (-c) * x + C 1 * y
    convert hd using 1
    simp [targetPolynomial, sub_eq_neg_add]

theorem matrixRegularAt_node_of_jets (hb : Function.Injective b) (g : SpecialLinearGroup (Fin 2) (RatFunc K)) {D : Fin 2 → ℕ}
    {x y : Fin 2 → K[X]} (h : ∀ j, SatisfiesJetConstraints n Finset.univ (fun v => (b v : OnePoint K)) l (D j) (x j) (y j))
    (h₀ : ∀ j, g 0 j = right_base_of_compatible_forms (x j) / right_base_of_compatible_forms (nodePoly b n)) (h₁ : ∀ j,
        g 1 j = right_base_of_compatible_forms (y j) / right_base_of_compatible_forms (nodePoly b n)) (v : Fin k) :
    matrixRegularAt (b v : OnePoint K) ((constantLift (weylOrUnipotent (l v)) * diagonalTorus (xSubCPowUnit (b v) (n v)))⁻¹ * g) := by
  obtain ⟨q, hq, e⟩ := nodePoly_factor_at n hb v
  have hu := pow_ne_zero (n v) (xSubC_ne_zero (b v))
  have hq₀ : right_base_of_compatible_forms q ≠ 0 := algebraMap_ne_zero2 (by rintro rfl; simp at hq)
  have row (i j) : ((constantLift (weylOrUnipotent (l v)))⁻¹ * g) i j =
      right_base_of_compatible_forms (C ((weylOrUnipotent (l v))⁻¹ i 0) * x j + C ((weylOrUnipotent (l v))⁻¹ i 1) *
          y j) / (wittVariables (b v) ^ n v * right_base_of_compatible_forms q) := by
    rw [← map_inv, sl2_mul_apply, h₀, h₁, e]
    simp only [map_add, map_mul, map_pow, algebraMap_X_sub_C, RatFunc.algebraMap_C, add_div, mul_div_assoc]
    rfl
  rw [_root_.mul_inv_rev, mul_assoc]
  refine Fin.forall_fin_two.2 ⟨fun j => ?_, fun j => ?_⟩
  · rw [(inv_diagonalTorus_mul_entries _ _ j).1, row, xSubCPowUnit, Units.val_mk0, ← mul_div_assoc, mul_div_mul_left _ _ hu]
    exact div_mem_regularSubalgebra _ hq
  · obtain ⟨p, hp⟩ := node_pow_dvd_of_jets (h j) v
    rw [(inv_diagonalTorus_mul_entries _ _ j).2, row, hp, xSubCPowUnit, Units.val_inv_eq_inv_val, Units.val_mk0,
        map_mul, map_pow, algebraMap_X_sub_C]
    convert div_mem_regularSubalgebra p hq using 1
    field_simp
    ring

theorem exists_affineCompatible_of_jets (hb : Function.Injective b) {G : ℕ} {x y x' y' : K[X]} (hG : G ≤ ∑ v, n v)
    (h : SatisfiesJetConstraints n Finset.univ (fun v => (b v : OnePoint K)) l (∑ v, n v - G) x y)
    (h' : SatisfiesJetConstraints n Finset.univ (fun v => (b v : OnePoint K)) l (∑ v, n v + G) x' y')
    (hd : x * y' - y * x' = finiteVanishingProduct n Finset.univ fun v => (b v : OnePoint K)) :
    ∃ g, AffineCompatible b (fun v => weylOrUnipotent (l v)) n G g ∧ g 0 0 = right_base_of_compatible_forms x /
        right_base_of_compatible_forms (nodePoly b n) ∧ g 1 0 = right_base_of_compatible_forms y /
        right_base_of_compatible_forms (nodePoly b n) := by
  have hQ := algebraMap_ne_zero2 (nodePoly_ne_zero b n)
  let g : SpecialLinearGroup (Fin 2) (RatFunc K) :=
    ⟨!![right_base_of_compatible_forms x / right_base_of_compatible_forms (nodePoly b n),
        right_base_of_compatible_forms x' / right_base_of_compatible_forms (nodePoly b n); right_base_of_compatible_forms y /
        right_base_of_compatible_forms (nodePoly b n), right_base_of_compatible_forms y' /
        right_base_of_compatible_forms (nodePoly b n)], by
      have := congrArg right_base_of_compatible_forms hd
      rw [finiteVanishingProduct_eq_nodePoly_sq, map_sub, map_mul, map_mul, map_mul] at this
      rw [det_fin_two_of]
      field_simp
      linear_combination this⟩
  refine ⟨g, ⟨fun v => ⟨_, matrixRegularAt_node_of_jets (l := l) (n := n) hb g (D := ![∑ v, n v - G, ∑ v, n v + G])
    (x := ![x, x']) (y := ![y, y']) ?_ ?_ ?_ v, ?_⟩,
    fun s hs i j => ?_, g * (diagonalTorus (xPowUnit K G))⁻¹, ?_, ?_⟩, rfl, rfl⟩
  · exact Fin.forall_fin_two.2 ⟨h, h'⟩
  · exact Fin.forall_fin_two.2 ⟨rfl, rfl⟩
  · exact Fin.forall_fin_two.2 ⟨rfl, rfl⟩
  · rw [mul_inv_cancel_left]
  · fin_cases i <;> fin_cases j <;> exact div_mem_regularSubalgebra _ (eval_nodePoly_ne_zero n hs)
  · have up {p : K[X]} (hp : p.natDegree ≤ ∑ v, n v - G) := X_zpow_mul_div_mem_infty (G : ℤ) (p := p) (nodePoly_ne_zero b n)
      (by rw [natDegree_nodePoly]; omega)
    have down {p : K[X]} (hp : p.natDegree ≤ ∑ v, n v + G) := X_zpow_mul_div_mem_infty (-G : ℤ) (p := p) (nodePoly_ne_zero b n)
      (by rw [natDegree_nodePoly]; omega)
    have hX : ((xPowUnit K G)⁻¹ : (RatFunc K)ˣ) = (RatFunc.X : RatFunc K) ^ (-G : ℤ) := by simp [xPowUnit]
    refine Fin.forall_fin_two.2 ⟨Fin.forall_fin_two.2 ⟨?_, ?_⟩, Fin.forall_fin_two.2 ⟨?_, ?_⟩⟩
    · exact (mul_inv_diagonalTorus_entries g _ 0).1 ▸ up h.1
    · rw [(mul_inv_diagonalTorus_entries g _ 0).2, hX]; exact down h'.1
    · exact (mul_inv_diagonalTorus_entries g _ 1).1 ▸ up h.2.1
    · rw [(mul_inv_diagonalTorus_entries g _ 1).2, hX]; exact down h'.2.1
  · rw [inv_mul_cancel_right]

theorem exists_model_for_weighted_support {x y : K[X]} (h : x ≠ 0 ∨ y ≠ 0) :
    ∃ f f' : K[X], IsCoprime f f' ∧ f * y = f' * x := by
  classical
  have hd : gcd x y ≠ 0 := fun h₀ => by simp [gcd_eq_zero_iff] at h₀; tauto
  obtain ⟨f, hf⟩ := gcd_dvd_left x y
  obtain ⟨f', hf'⟩ := gcd_dvd_right x y
  refine ⟨f, f', ?_, by linear_combination f * hf' - f' * hf⟩
  obtain ⟨u, u', e⟩ := exists_gcd_eq_mul_add_mul x y
  exact ⟨u, u', mul_left_cancel₀ hd (by linear_combination -e - u * hf - u' * hf')⟩

theorem exists_triangular_factorization {g : SpecialLinearGroup (Fin 2) (RatFunc K)} {f f' : K[X]} (hf : IsCoprime f f')
    (h : right_base_of_compatible_forms f * g 1 0 = right_base_of_compatible_forms f' * g 0 0) (s : K) :
    ∃ (t : (RatFunc K)ˣ) (β : RatFunc K) (g₀ : SpecialLinearGroup (Fin 2) K), g₀ 0 0 = f.eval s ∧ g₀ 1 0 = f'.eval s ∧
      ∀ i j, RegularAt3 (s : OnePoint K) ((g * (diagonalTorus t * upperUnipotent β)) i j) ∧
        g₀ i j = RatFunc.eval (RingHom.id K) s ((g * (diagonalTorus t * upperUnipotent β)) i j) := by
  obtain ⟨u, u', e⟩ := hf
  let κ : SpecialLinearGroup (Fin 2) K[X] := ⟨!![f, -u'; f', u], by rw [det_fin_two_of]; linear_combination e⟩
  obtain ⟨t, β, ht⟩ := factor_of_lower_left_eq_zero (g⁻¹ * SpecialLinearGroup.map right_base_of_compatible_forms κ) <| by
    rw [sl2_mul_apply, (sl2_inv_entries g).2.2.1, (sl2_inv_entries g).2.2.2]
    change _ * right_base_of_compatible_forms f + _ * right_base_of_compatible_forms f' = 0
    linear_combination -h
  refine ⟨t, β, SpecialLinearGroup.map (evalRingHom s) κ, rfl, rfl, fun i j => ?_⟩
  rw [← ht, mul_inv_cancel_left]
  exact ⟨algebraMap_mem_regularSubalgebra s (κ i j), by simp [RatFunc.eval_algebraMap]⟩

end AuxiliaryTheory.PrimeCoordinates.RationalSections
