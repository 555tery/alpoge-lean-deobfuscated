/- Reading edition
Counts monomials of fixed weight to bound dimensions and construct linear conditions whose
simultaneous vanishing forces divisibility by a prescribed power of a homogeneous
polynomial.
-/

module
public import P.Roth.B.BoundedAnnihilatorProofSpecifications

@[expose] public section

noncomputable section
namespace ArithmeticCore.Roth2.MonicPolynomialData
open MvPolynomial

theorem weight_two_variables3 (a b : ℕ) (d : Fin 2 →₀ ℕ) :
    Finsupp.weight (ArithmeticCore.Roth2.wt a b) d = d 0 * a + d 1 * b := by
  rw [Finsupp.weight_apply, Finsupp.sum_fintype _ _ (by simp)]
  simp [Fin.sum_univ_two, ArithmeticCore.Roth2.wt]

def weightedExponents (a b u : ℕ) : Finset (Fin 2 →₀ ℕ) :=
  (((Finset.range (u + 1)) ×ˢ (Finset.range (u + 1))).image
    fun q => Finsupp.single 0 q.1 + Finsupp.single 1 q.2).filter
      fun d => Finsupp.weight (ArithmeticCore.Roth2.wt a b) d = u

theorem mem_weighted_exponents_iff {a b u : ℕ} (ha : 0 < a) (hb : 0 < b) (d : Fin 2 →₀ ℕ) :
    d ∈ weightedExponents a b u ↔ Finsupp.weight (ArithmeticCore.Roth2.wt a b) d = u := by
  unfold weightedExponents
  rw [Finset.mem_filter, Finset.mem_image]
  refine ⟨fun h => h.2, fun h => ⟨⟨(d 0, d 1), ?_, ?_⟩, h⟩⟩
  · rw [weight_two_variables3] at h
    have h0 := Nat.le_mul_of_pos_right (d 0) ha
    have h1 := Nat.le_mul_of_pos_right (d 1) hb
    simp only [Finset.mem_product, Finset.mem_range]
    omega
  · refine Finsupp.ext fun i => ?_
    fin_cases i <;> simp

theorem weighted_submodule_eq_restrict_support (K : Type) [Field K] {a b : ℕ} (ha : 0 < a) (hb : 0 < b) (u : ℕ) :
    weightedHomogeneousSubmodule K (ArithmeticCore.Roth2.wt a b) u =
      restrictSupport K (↑(weightedExponents a b u) : Set (Fin 2 →₀ ℕ)) := by
  ext f
  rw [mem_weightedHomogeneousSubmodule, mem_restrictSupport_iff]
  constructor
  · intro hf d hd
    rw [Finset.mem_coe, mem_weighted_exponents_iff ha hb]
    exact hf (mem_support_iff.1 hd)
  · intro hs d hd
    exact (mem_weighted_exponents_iff ha hb d).1 (hs (mem_support_iff.2 hd))

theorem finite_dimensional_weighted_submodule (K : Type) [Field K] {a b : ℕ} (ha : 0 < a) (hb : 0 < b) (u : ℕ) :
    FiniteDimensional K (weightedHomogeneousSubmodule K (ArithmeticCore.Roth2.wt a b) u) := by
  rw [weighted_submodule_eq_restrict_support K ha hb u]
  exact Module.Finite.of_basis (basisRestrictSupport K _)

theorem finrank_weighted_submodule (K : Type) [Field K] {a b : ℕ} (ha : 0 < a) (hb : 0 < b) (u : ℕ) :
    Module.finrank K (weightedHomogeneousSubmodule K (ArithmeticCore.Roth2.wt a b) u) = (weightedExponents a b u).card := by
  rw [weighted_submodule_eq_restrict_support K ha hb u, Module.finrank_eq_nat_card_basis (basisRestrictSupport K _)]
  simp

theorem card_weighted_exponents_first_lt_mul_le {a b w n : ℕ} (ha : 0 < a) (hb : 0 < b) (hab : Nat.Coprime a b) :
    ((weightedExponents a b w).filter fun d => d 0 < n * b).card ≤ n := by
  have key := Finset.card_le_card_of_injOn (s := (weightedExponents a b w).filter fun d => d 0 < n * b)
    (t := Finset.range n) (fun d : Fin 2 →₀ ℕ => d 0 / b)
    (by
      intro d hd
      have hd' := (Finset.mem_filter.1 (Finset.mem_coe.1 hd)).2
      simp only [Finset.mem_coe, Finset.mem_range]
      exact (Nat.div_lt_iff_lt_mul hb).2 hd')
    (by
      intro d hd d' hd' heq
      have e := (Finset.mem_filter.1 (Finset.mem_coe.1 hd)).1
      have e' := (Finset.mem_filter.1 (Finset.mem_coe.1 hd')).1
      rw [mem_weighted_exponents_iff ha hb, weight_two_variables3] at e e'
      simp only at heq
      have hm : d 0 * a % b = d' 0 * a % b := by
        have := congrArg (· % b) (e.trans e'.symm)
        simpa [Nat.add_mul_mod_self_left, Nat.add_mul_mod_self_right] using this
      have hCongr3 : d 0 % b = d' 0 % b := Nat.ModEq.cancel_right_of_coprime (Nat.coprime_comm.mp hab) hm
      have h0 : d 0 = d' 0 := by
        rw [← Nat.div_add_mod (d 0) b, ← Nat.div_add_mod (d' 0) b, heq, hCongr3]
      have h1 : d 1 = d' 1 := by
        rw [h0] at e
        exact Nat.eq_of_mul_eq_mul_right hb (by omega)
      exact Finsupp.ext (Fin.forall_fin_two.2 ⟨h0, h1⟩))
  simpa using key

theorem weighted_card_le_shifted_card_add {a b w n : ℕ} (ha : 0 < a) (hb : 0 < b) (hab : Nat.Coprime a b) (hw : n * b * a ≤ w) :
    (weightedExponents a b w).card ≤ (weightedExponents a b (w - n * b * a)).card + n := by
  have hsplit := Finset.card_filter_add_card_filter_not (s := weightedExponents a b w) fun d => d 0 < n * b
  have hlt := card_weighted_exponents_first_lt_mul_le (w := w) (n := n) ha hb hab
  have hControl4 : ((weightedExponents a b w).filter fun d => ¬ d 0 < n * b).card ≤ (weightedExponents a b (w - n * b * a)).card := by
    refine Finset.card_le_card_of_injOn (fun d : Fin 2 →₀ ℕ => d - Finsupp.single 0 (n * b)) ?_ ?_
    · intro d hd
      obtain ⟨e, hd'⟩ := Finset.mem_filter.1 (Finset.mem_coe.1 hd)
      rw [mem_weighted_exponents_iff ha hb, weight_two_variables3] at e
      rw [Finset.mem_coe, mem_weighted_exponents_iff ha hb, weight_two_variables3]
      simp only [Finsupp.tsub_apply, Finsupp.single_eq_same]
      rw [Finsupp.single_eq_of_ne (by decide), Nat.sub_zero, Nat.sub_mul]
      have : n * b * a ≤ d 0 * a := Nat.mul_le_mul_right a (by omega)
      omega
    · intro d hd d' hd' heq
      have h1 := (Finset.mem_filter.1 (Finset.mem_coe.1 hd)).2
      have h2 := (Finset.mem_filter.1 (Finset.mem_coe.1 hd')).2
      have l1 : Finsupp.single 0 (n * b) ≤ d := Finsupp.single_le_iff.2 (by omega)
      have routing_lower_bound : Finsupp.single 0 (n * b) ≤ d' := Finsupp.single_le_iff.2 (by omega)
      simp only at heq
      rw [← tsub_add_cancel_of_le l1, ← tsub_add_cancel_of_le routing_lower_bound, heq]
  omega

theorem weighted_card_le_of_weight_lt {a b w n : ℕ} (ha : 0 < a) (hb : 0 < b) (hab : Nat.Coprime a b)
    (hw : w < n * b * a) : (weightedExponents a b w).card ≤ n := by
  have imported_bound_spec : ((weightedExponents a b w).filter fun d => d 0 < n * b) = weightedExponents a b w := by
    refine Finset.filter_true_of_mem fun d hd => ?_
    rw [mem_weighted_exponents_iff ha hb, weight_two_variables3] at hd
    exact Nat.lt_of_mul_lt_mul_right (a := a) (by omega)
  rw [← imported_bound_spec]
  exact card_weighted_exponents_first_lt_mul_le ha hb hab

theorem exists_linear_divisibility_test : LinearDivisibilityCriterion := by
  intro p _ a b δ m w h ha hb hab hDivEq2 hhNonneg2 hh
  classical
  obtain ⟨n, hn⟩ : ∃ n, n = m * (δ / (a * b)) := ⟨_, rfl⟩
  rw [← hn]
  have hk : δ = a * b * (δ / (a * b)) := (Nat.mul_div_cancel' hDivEq2).symm
  have hδ : m * δ = n * b * a := by
    rw [hn]
    conv_lhs => rw [hk]
    ring
  let V := weightedHomogeneousSubmodule (ResidueFieldClosure p) (ArithmeticCore.Roth2.wt a b) w
  let I : Submodule (ResidueFieldClosure p) (BivariatePolynomial p) := (Ideal.span {h ^ m}).restrictScalars (ResidueFieldClosure p)
  let Cell2 : Submodule (ResidueFieldClosure p) V := I.comap V.subtype
  haveI : FiniteDimensional (ResidueFieldClosure p) V := finite_dimensional_weighted_submodule (ResidueFieldClosure p) ha hb w
  have hV : Module.finrank (ResidueFieldClosure p) V = (weightedExponents a b w).card :=
      finrank_weighted_submodule (ResidueFieldClosure p) ha hb w
  have hsum := Submodule.finrank_quotient_add_finrank Cell2
  have hq : Module.finrank (ResidueFieldClosure p) (V ⧸ Cell2) ≤ n := by
    by_cases hw : n * b * a ≤ w
    · let V' := weightedHomogeneousSubmodule (ResidueFieldClosure p) (ArithmeticCore.Roth2.wt a b) (w - n * b * a)
      haveI : FiniteDimensional (ResidueFieldClosure p) V' := finite_dimensional_weighted_submodule
          (ResidueFieldClosure p) ha hb (w - n * b * a)
      have hChartMem : ∀ g : V', h ^ m * (g : BivariatePolynomial p) ∈ V := fun g => by
        rw [mem_weightedHomogeneousSubmodule]
        have := (hh.pow m).mul ((mem_weightedHomogeneousSubmodule _ _ _ _).1 g.2)
        convert this using 1
        rw [smul_eq_mul, hδ]
        omega
      let φ : V' →ₗ[ResidueFieldClosure p] Cell2 :=
        LinearMap.codRestrict Cell2
          (LinearMap.codRestrict V ((LinearMap.mulLeft (ResidueFieldClosure p) (h ^ m)).comp V'.subtype) hChartMem)
          (fun g => by
            simp only [Cell2, I, Submodule.mem_comap, Submodule.restrictScalars_mem, Submodule.coe_subtype,
              LinearMap.codRestrict_apply, LinearMap.comp_apply, LinearMap.mulLeft_apply, Ideal.mem_span_singleton]
            exact dvd_mul_right _ _)
      have hφ : Function.Injective φ := by
        intro g g' hgg
        have e : h ^ m * (g : BivariatePolynomial p) = h ^ m * (g' : BivariatePolynomial p) := congrArg (fun x : Cell2 =>
            ((x : V) : BivariatePolynomial p)) hgg
        exact Subtype.ext (mul_left_cancel₀ (pow_ne_zero m hhNonneg2) e)
      have h1 := LinearMap.finrank_le_finrank_of_injective hφ
      have h2 : Module.finrank (ResidueFieldClosure p) V' = (weightedExponents a b (w - n * b * a)).card :=
          finrank_weighted_submodule (ResidueFieldClosure p) ha hb (w - n * b * a)
      have h3 := weighted_card_le_shifted_card_add ha hb hab hw
      omega
    · have h3 := weighted_card_le_of_weight_lt (w := w) (n := n) ha hb hab (by omega)
      omega
  obtain ⟨j, hj⟩ : ∃ j : (V ⧸ Cell2) →ₗ[ResidueFieldClosure p] (Fin n → ResidueFieldClosure p), Function.Injective j := by
    let e := (Module.finBasis (ResidueFieldClosure p) (V ⧸ Cell2)).equivFun
    let ext : (Fin (Module.finrank (ResidueFieldClosure p) (V ⧸ Cell2)) → ResidueFieldClosure p) →ₗ[ResidueFieldClosure p]
        (Fin n → ResidueFieldClosure p) :=
      LinearMap.pi fun i => if hi : (i : ℕ) < Module.finrank (ResidueFieldClosure p) (V ⧸ Cell2) then LinearMap.proj ⟨i, hi⟩ else 0
    refine ⟨ext ∘ₗ e.toLinearMap, fun x y hxy => e.injective (funext fun i => ?_)⟩
    have := congrFun hxy ⟨i, lt_of_lt_of_le i.2 hq⟩
    simpa [ext] using this
  let P : BivariatePolynomial p →ₗ[ResidueFieldClosure p] V := LinearMap.codRestrict V (weightedHomogeneousComponent
      (ArithmeticCore.Roth2.wt a b) w)
    (fun f => (mem_weightedHomogeneousSubmodule _ _ _ _).2 (weightedHomogeneousComponent_isWeightedHomogeneous _ _))
  refine ⟨j ∘ₗ Cell2.mkQ ∘ₗ P, fun f hf hL => ?_⟩
  have h0 : j (Cell2.mkQ (P f)) = j 0 := by
    rw [map_zero]
    exact hL
  have h1 : Cell2.mkQ (P f) = 0 := hj h0
  have h2 : P f ∈ Cell2 := by
    rw [← Submodule.ker_mkQ Cell2, LinearMap.mem_ker]
    exact h1
  have h3 : ((P f : V) : BivariatePolynomial p) = f := hf.weightedHomogeneousComponent_same
  have h4 : ((P f : V) : BivariatePolynomial p) ∈ I := h2
  rw [h3] at h4
  simpa [I, Submodule.restrictScalars_mem, Ideal.mem_span_singleton] using h4

end ArithmeticCore.Roth2.MonicPolynomialData
