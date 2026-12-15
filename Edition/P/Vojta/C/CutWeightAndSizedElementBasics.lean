/- Reading edition
Establishes monotonicity and growth of the cut weight function and size, closure of sized
elements under constants, and that germ basis derivations commute and are bounded.
-/

module
public import P.Vojta.C.ContactFrameAtlasStatements

@[expose] public section

noncomputable section
namespace ArithmeticCore.V.AtlasAssembly.CutWeightBasics

theorem endpoint_cut_weight_zero (a : ℕ) : endpointCutWeight a 0 = 1 := by simp [endpointCutWeight]

theorem endpoint_cut_weight_succ (a k : ℕ) : endpointCutWeight a (k + 1) = 1000 * (a + 1) * endpointCutWeight a k := by
  simp only [endpointCutWeight, pow_succ']

theorem one_le_endpoint_cut_weight (a k : ℕ) : 1 ≤ endpointCutWeight a k := Nat.one_le_pow _ _ (by omega)

theorem endpoint_cut_weight_pos2 (a k : ℕ) : 0 < endpointCutWeight a k := one_le_endpoint_cut_weight a k

theorem endpoint_cut_weight_mono_right3 (a : ℕ) {k k' : ℕ} (h : k ≤ k') : endpointCutWeight a k ≤ endpointCutWeight a k' :=
  Nat.pow_le_pow_right (by omega) h

theorem endpoint_cut_weight_mono_left2 {a a' : ℕ} (k : ℕ) (h : a ≤ a') : endpointCutWeight a k ≤ endpointCutWeight a' k :=
  Nat.pow_le_pow_left (by omega) k

theorem endpoint_cut_weight_mono {a a' k k' : ℕ} (ha : a ≤ a') (hk : k ≤ k') : endpointCutWeight a k ≤ endpointCutWeight a' k' :=
  (endpoint_cut_weight_mono_left2 k ha).trans (endpoint_cut_weight_mono_right3 a' hk)

theorem endpoint_cut_weight_add (a j k : ℕ) : endpointCutWeight a (j + k) = endpointCutWeight a j * endpointCutWeight a k := pow_add _ _ _

theorem le_endpointCutWeight (a k : ℕ) : k ≤ endpointCutWeight a k :=
  (Nat.lt_two_pow_self).le.trans (Nat.pow_le_pow_left (by omega) k)

theorem le_endpoint_cut_weight_of_one_le {a k : ℕ} (hk : 1 ≤ k) : a ≤ endpointCutWeight a k := by
  have h1 : a ≤ endpointCutWeight a 1 := by simp only [endpointCutWeight, pow_one]; omega
  exact h1.trans (endpoint_cut_weight_mono_right3 a hk)

theorem cutWeight_add_le_succ_max (a j k : ℕ) : endpointCutWeight a j + endpointCutWeight a k ≤ endpointCutWeight a (max j k + 1) := by
  have hj := endpoint_cut_weight_mono_right3 a (le_max_left j k)
  have hk := endpoint_cut_weight_mono_right3 a (le_max_right j k)
  rw [endpoint_cut_weight_succ]
  have : 2 * endpointCutWeight a (max j k) ≤ 1000 * (a + 1) * endpointCutWeight a (max j k) := Nat.mul_le_mul_right _ (by omega)
  omega

theorem size_mono12 {L L' : ℕ} (h : L ≤ L') : size L ≤ size L' :=
  Nat.pow_le_pow_right (by norm_num) (Nat.pow_le_pow_right (by norm_num) h)

theorem two_le_size5 (L : ℕ) : 2 ≤ size L := by
  unfold size
  calc 2 = 2 ^ 1 := by norm_num
    _ ≤ 2 ^ 2 ^ L := Nat.pow_le_pow_right (by norm_num) (Nat.one_le_two_pow)

open MvPolynomial

section Sized
variable {X X' L L' : ℕ} {σ K : Type} [CommRing K] {y : σ → K} {f : K}

theorem sized_mono (hX : 1 ≤ X) (hXBound9 : X ≤ X') (hL : L ≤ L') (h : Sized2 X L y f) : Sized2 X' L' y f := by
  obtain ⟨P, hP, hS, he⟩ := h
  obtain ⟨hd, hn⟩ := hS
  refine ⟨P, hP, ⟨hd.trans (size_mono12 hL), hn.trans ?_⟩, he⟩
  exact (Nat.pow_le_pow_left hXBound9 _).trans (Nat.pow_le_pow_right (hX.trans hXBound9) (size_mono12 hL))

theorem sized_zero (hX : 1 ≤ X) : Sized2 X L y (0 : K) := by
  refine ⟨MvPolynomial.X none, X_ne_zero _, ⟨?_, ?_⟩, by simp⟩
  · rw [totalDegree_X]
    exact (by norm_num : 1 ≤ 2).trans (two_le_size5 L)
  · classical
    simp [ArithmeticCore.UniformSelection.PolyNorms.coeffNatAbsSum5, support_X, coeff_X]
    exact Nat.one_le_pow _ _ hX

theorem sized_one (hX : 2 ≤ X) : Sized2 X L y (1 : K) := by
  classical
  have hNonzero : (Finsupp.single none 1 : Option σ →₀ ℕ) ≠ 0 := Finsupp.single_ne_zero.2 one_ne_zero
  refine ⟨MvPolynomial.X none - 1, ?_, ⟨?_, ?_⟩, by simp⟩
  · intro h
    have := congrArg (MvPolynomial.eval fun _ => (0 : ℤ)) h
    simp at this
  · refine (totalDegree_sub _ _).trans ?_
    rw [totalDegree_X, totalDegree_one]
    exact (by norm_num : max 1 0 ≤ 2).trans (two_le_size5 L)
  · have hs : (MvPolynomial.X none - 1 : MvPolynomial (Option σ) ℤ).support ⊆ {Finsupp.single none 1, 0} := by
      intro m hm
      rw [mem_support_iff, coeff_sub, coeff_X, coeff_one] at hm
      simp only [Finset.mem_insert, Finset.mem_singleton]
      by_contra hc
      push Not at hc
      simp [Ne.symm hc.1, Ne.symm hc.2] at hm
    calc ArithmeticCore.UniformSelection.PolyNorms.coeffNatAbsSum5 (MvPolynomial.X none - 1 : MvPolynomial (Option σ) ℤ)
        ≤ ∑ m ∈ {Finsupp.single none 1, 0}, ((MvPolynomial.X none - 1 : MvPolynomial (Option σ) ℤ).coeff m).natAbs :=
          Finset.sum_le_sum_of_subset hs
      _ = 2 := by
          rw [Finset.sum_pair hNonzero]
          simp [coeff_X, coeff_one, hNonzero, hNonzero.symm]
      _ ≤ X := hX
      _ ≤ X ^ size L := Nat.le_self_pow (by have := two_le_size5 L; omega) X
end Sized

variable {F : Type} [Field F] {𝒢 : Germ F} {X X' L L' a a' : ℕ}

theorem weighted_simplex_zero (hX : 1 ≤ X) : 𝒢.weightedSimplex X L 0 := ⟨𝒢.z.A.zero_mem, sized_zero hX⟩

theorem weighted_simplex_one (hX : 2 ≤ X) : 𝒢.weightedSimplex X L 1 := ⟨𝒢.z.A.one_mem, sized_one hX⟩

theorem weighted_simplex_mono (hX : 1 ≤ X) (hXBound9 : X ≤ X') (hL : L ≤ L') {f : 𝒢.K} (h : 𝒢.weightedSimplex X L f) : 𝒢.weightedSimplex X' L' f :=
  ⟨h.1, sized_mono hX hXBound9 hL h.2⟩

theorem grid_boundary_mono (hX : 1 ≤ X) (hXBound9 : X ≤ X') (hL : L ≤ L') {κ : Type} {v : κ → Derivation ℚ 𝒢.K 𝒢.K}
    (h : 𝒢.GridBoundary X L v) : 𝒢.GridBoundary X' L' v :=
  ⟨h.1, fun b i => weighted_simplex_mono hX hXBound9 hL (h.2 b i)⟩

theorem grid_boundary_comp_injective {κ κ' : Type} {v : κ → Derivation ℚ 𝒢.K 𝒢.K} (h : 𝒢.GridBoundary X L v) (e : κ' → κ)
    (he : Function.Injective e) : 𝒢.GridBoundary X L (v ∘ e) :=
  ⟨h.1.comp e he, fun b i => h.2 (e b) i⟩

theorem nonexceptional_s_unit_valuation_bound_mono (hX : 1 ≤ X) (ha : a ≤ a') (hXBound9 : X ≤ X') (hL : L ≤ L') {ι : Type} [Fintype ι] {f : ι → 𝒢.K}
    (h : 𝒢.NonexceptionalSUnitValuationBound a X L f) : 𝒢.NonexceptionalSUnitValuationBound a' X' L' f :=
  ⟨h.1.trans ha, fun l => ⟨weighted_simplex_mono hX hXBound9 hL (h.2 l).1, (h.2 l).2⟩⟩

theorem recursive_step_mono {𝒢 : Germ ℚ} (hX : 1 ≤ X) (hXBound9 : X ≤ X') (hL : L ≤ L') {J : ℝ} {ι : Type} [Fintype ι]
    {f : ι → 𝒢.K} (h : 𝒢.HeightBoundedValues a X L J f) : 𝒢.HeightBoundedValues a X' L' J f :=
  ⟨nonexceptional_s_unit_valuation_bound_mono hX le_rfl hXBound9 hL h.1, h.2⟩

theorem recursiveStep_mono_rank {𝒢 : Germ ℚ} (ha : a ≤ a') {J : ℝ} (hIndexJ : 0 ≤ J) {ι : Type} [Fintype ι]
    {f : ι → 𝒢.K} (h : 𝒢.HeightBoundedValues a X L J f) : 𝒢.HeightBoundedValues a' X L J f :=
  ⟨⟨h.1.1.trans ha, h.1.2⟩, h.2.trans (mul_le_mul_of_nonneg_right (by exact_mod_cast ha) hIndexJ)⟩

section Laws
variable [CharZero F]

theorem derivation_eq_zero_of_vanishes_on_basis (hR : GermBasicProperties) (𝒢 : Germ F) (d : Derivation ℚ 𝒢.K 𝒢.K) (h : ∀ i, d (𝒢.T i) = 0) :
    d = 0 := by
  rw [(hR F 𝒢 0 0 0).2.2.1 d]
  simp [h]

theorem derivation_ext_on_basis (hR : GermBasicProperties) (𝒢 : Germ F) {d d' : Derivation ℚ 𝒢.K 𝒢.K} (h : ∀ i, d (𝒢.T i) = d' (𝒢.T i)) :
    d = d' :=
  sub_eq_zero.1 (derivation_eq_zero_of_vanishes_on_basis hR 𝒢 _ fun i => by simp [h i])

theorem basis_derivations_commute (hR : GermBasicProperties) (𝒢 : Germ F) (i j : Fin 𝒢.s) : ⁅𝒢.D i, 𝒢.D j⁆ = 0 :=
  derivation_eq_zero_of_vanishes_on_basis hR 𝒢 _ fun k => by
    rw [Derivation.commutator_apply, 𝒢.dual, 𝒢.dual]
    split_ifs <;> simp

theorem basis_element_bounded (hR : GermBasicProperties) (𝒢 : Germ F) (hX : 2 ≤ X) (i : Fin 𝒢.s) : 𝒢.weightedSimplex X L (𝒢.T i) :=
  ((hR F 𝒢 0 X L).2.1 hX).2 i

theorem basis_derivations_bounded (hR : GermBasicProperties) (𝒢 : Germ F) (hX : 2 ≤ X) : 𝒢.GridBoundary X L 𝒢.D :=
  ((hR F 𝒢 0 X L).2.1 hX).1
end Laws

end ArithmeticCore.V.AtlasAssembly.CutWeightBasics
