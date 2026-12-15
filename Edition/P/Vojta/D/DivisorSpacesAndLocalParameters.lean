/- Reading edition
Derives dimension formulas for divisor spaces, constructs functions with prescribed zeros
and local parameters of bounded pole degree, and characterizes regular forms locally.
-/

import P.Vojta.D.DerivationsAndPlaceOrders
import P.Vojta.F.FunctionFieldPoleDegree

noncomputable section
namespace ArithmeticCore.Vojta.DivisorSpaces
open ValuedFunctionFields PoleDegree
open scoped Classical

variable {k K : Type} [Field k] [Field K] [Algebra k K] [IsCurveFunctionField k K] (L : FunctionFieldInputs)
include L

theorem combinedStageValue_mono {E E' : Divisor2 k K} (h : ∀ P, E P ≤ E' P) : riemannRochSpace2 k E ≤ riemannRochSpace2 k E' := by
  intro f hf
  rw [L.spaceMono k K] at hf ⊢
  exact fun P => upper_tail_of_le3 L (hf P) (by linarith [h P])

theorem divisor_space_finrank_mono {E E' : Divisor2 k K} (h : riemannRochSpace2 k E ≤ riemannRochSpace2 k E') :
    Module.finrank k (riemannRochSpace2 k E) ≤ Module.finrank k (riemannRochSpace2 k E') := by
  haveI := L.finiteDim k K E'
  exact LinearMap.finrank_le_finrank_of_injective (f := Submodule.inclusion h)
    (Submodule.inclusion_injective h)

theorem divisor_space_zero_eq_span_one : riemannRochSpace2 k (0 : Divisor2 k K) = Submodule.span k {1} := by
  ext f
  rw [L.spaceMono k K, Submodule.mem_span_singleton]
  constructor
  · intro h
    obtain ⟨c, hc⟩ := L.liftBound2 k K f fun P => by simpa using h P
    exact ⟨c, by rw [hc, Algebra.algebraMap_eq_smul_one]⟩
  · rintro ⟨c, rfl⟩ P
    rw [← Algebra.algebraMap_eq_smul_one]
    simpa using upper_tail_zero_algebra_map L P c

theorem finrank_divisor_space_zero : Module.finrank k (riemannRochSpace2 k (0 : Divisor2 k K)) = 1 := by
  rw [divisor_space_zero_eq_span_one L]; exact finrank_span_singleton one_ne_zero

theorem nonempty_frame : Nonempty (Frame k K) := by
  obtain ⟨x, hx, _⟩ := (inferInstance : IsCurveFunctionField k K).exists_transcendental5
  have hNormHeight2 : ∀ c : k, x ≠ algebraMap k K c := fun c h => hx (h ▸ isAlgebraic_algebraMap c)
  obtain ⟨D, hD⟩ := L.valMul2 k K x hNormHeight2
  exact ⟨⟨x, D, hD⟩⟩

theorem finrank_regular_one_forms (X : Frame k K) : Module.finrank k (X.R 1 0) = genus2 k K := by
  have h := L.degreeMul k K X X.K
  rw [sub_self, finrank_divisor_space_zero L, L.degreeAdd k K X] at h
  show Module.finrank k (riemannRochSpace2 k ((1 : ℤ) • X.K + 0)) = genus2 k K
  rw [one_smul, add_zero]
  omega

theorem frame_ext_of_coordinate_eq (X Y : Frame k K) (h : X.x = Y.x) : X = Y := by
  have hD := L.valInv k K X.D Y.D X.x X.hD
  rw [h, Y.hD, one_smul] at hD
  obtain ⟨x1, D1, h1⟩ := X
  obtain ⟨scaled_C_zero_add_beta_le_C_zero_aux, D2, h2⟩ := Y
  simp only at h hD
  subst h; subst hD; rfl

theorem exists_unique_zero_pole_degree_le (P : Place5 k K) :
    ∃ f : K, functionDegree k f ≤ genus2 k K + 1 ∧ ∀ Q : Place5 k K, Q.OrderAtLeast3 1 f ↔ Q = P := by
  obtain ⟨X⟩ := nonempty_frame (k := k) (K := K) L
  let E : Divisor2 k K := Finsupp.single P ((genus2 k K : ℤ) + 1)
  have hdeg : E.indexWeight = (genus2 k K : ℤ) + 1 := by
    simp only [E, Divisor2.indexWeight]; rw [Finsupp.sum_single_index rfl]
  have hRadius := L.degreeMul k K X E
  rw [hdeg] at hRadius
  have hnot : ¬ riemannRochSpace2 k E ≤ Submodule.span k {1} := by
    intro hle
    have h1 := divisor_space_finrank_mono (k := k) (K := K) L (E := E) (E' := 0)
      (by rwa [divisor_space_zero_eq_span_one (k := k) (K := K) L])
    rw [finrank_divisor_space_zero (k := k) (K := K) L] at h1
    omega
  obtain ⟨h, hh, hn⟩ := SetLike.not_le_iff_exists.mp hnot
  have hhNonneg2 : h ≠ 0 := by rintro rfl; exact hn (Submodule.zero_mem _)
  have hreg : ∀ Q, Q ≠ P → 0 ≤ Q.order3 h := by
    intro Q hQ
    have := (L.spaceMono k K E h).mp hh Q
    rcases this with h1 | h1
    · exact absurd h1 hhNonneg2
    simpa [E, Finsupp.single_apply, hQ, Ne.symm hQ] using h1
  have hUpperEstimate : P.order3 h < 0 := by
    by_contra hc
    push_neg at hc
    obtain ⟨c, hc'⟩ := L.liftBound2 k K h fun Q => by
      by_cases hQ : Q = P
      · rw [hQ]; exact Or.inr hc
      · exact Or.inr (hreg Q hQ)
    apply hn
    rw [hc', Algebra.algebraMap_eq_smul_one]
    exact Submodule.smul_mem _ c (Submodule.mem_span_singleton_self 1)
  refine ⟨h⁻¹, ?_, fun Q => ?_⟩
  · rw [pole_degree_inv L]
    refine (pole_degree_le_iff_exists_divisor L h (genus2 k K + 1)).mpr ⟨E, ?_, ?_, hh⟩
    · rw [Finsupp.le_def]; intro Q
      simp only [E, Finsupp.single_apply, Finsupp.coe_zero, Pi.zero_apply]
      split_ifs <;> omega
    · rw [hdeg]; push_cast; exact le_refl _
  · rw [ge_iff_le_order L (inv_ne_zero hhNonneg2), ord_inv2 L hhNonneg2]
    constructor
    · intro h1
      by_contra hQ
      have := hreg Q hQ
      omega
    · rintro rfl; omega

theorem exists_uniformizer_pole_degree_le (P : Place5 k K) : ∃ u : K, functionDegree k u ≤ 2 * genus2 k K + 1 ∧ P.order3 u = 1 := by
  haveI : Infinite (Place5 k K) := L.liftExt k K
  obtain ⟨Q, hQ⟩ := exists_ne P
  let E' : Divisor2 k K := Finsupp.single Q (2 * (genus2 k K : ℤ) + 1)
  let E : Divisor2 k K := E' - Finsupp.single P 1
  have hESpec : E P = -1 := by simp [E, E', Finsupp.single_apply, hQ]
  have heEstimate : ∀ R, E R ≤ E' R := by
    intro R
    have : 0 ≤ Finsupp.single P (1 : ℤ) R := by
      rw [Finsupp.single_apply]; split_ifs <;> norm_num
    simp only [E, Finsupp.sub_apply]; linarith
  have hDegBound : E'.indexWeight = 2 * (genus2 k K : ℤ) + 1 := by
    simp only [E', Divisor2.indexWeight]; rw [Finsupp.sum_single_index rfl]
  have hdeg : E.indexWeight = 2 * (genus2 k K : ℤ) := by
    simp only [E, Divisor2.indexWeight]
    rw [Finsupp.sum_sub_index (fun _ _ _ => rfl), Finsupp.sum_single_index rfl,
      Finsupp.sum_single_index rfl]
    ring
  have hnb := L.weightSpec2 k K E P (by rw [hdeg])
  have hnot : ¬ riemannRochSpace2 k E ≤ riemannRochSpace2 k (E - Finsupp.single P 1) := by
    intro hle; have := divisor_space_finrank_mono L hle; omega
  obtain ⟨u, hu, hn⟩ := SetLike.not_le_iff_exists.mp hnot
  have hu0 : u ≠ 0 := by rintro rfl; exact hn (Submodule.zero_mem _)
  have h1 : 1 ≤ P.order3 u := by
    rcases (L.spaceMono k K E u).mp hu P with h | h
    · exact absurd h hu0
    rw [hESpec] at h; omega
  have h2 : P.order3 u < 2 := by
    by_contra hc
    push_neg at hc
    apply hn
    rw [L.spaceMono k K]
    intro R
    by_cases hR : R = P
    · rw [hR]; right
      rw [Finsupp.sub_apply, Finsupp.single_apply, if_pos rfl, hESpec]; omega
    · have := (L.spaceMono k K E u).mp hu R
      rw [Finsupp.sub_apply, Finsupp.single_apply, if_neg (Ne.symm hR), sub_zero]
      exact this
  refine ⟨u, ?_, by omega⟩
  refine (pole_degree_le_iff_exists_divisor L u _).mpr ⟨E', ?_, ?_, combinedStageValue_mono L heEstimate hu⟩
  · rw [Finsupp.le_def]; intro R
    simp only [E', Finsupp.single_apply, Finsupp.coe_zero, Pi.zero_apply]
    split_ifs <;> omega
  · rw [hDegBound]; push_cast; exact le_refl _

theorem mem_regular_forms_iff_local (X : Frame k K) (w : ℕ) (φ : K) :
    φ ∈ X.R w 0 ↔ ∀ P : Place5 k K, ∃ u : K, P.order3 u = 1 ∧ P.OrderAtLeast3 0 (φ / X.D u ^ w) := by
  have key : ∀ (P : Place5 k K) (u : K), P.order3 u = 1 →
      (P.OrderAtLeast3 (-((w : ℤ) * X.K P)) φ ↔ P.OrderAtLeast3 0 (φ / X.D u ^ w)) := by
    intro P u hu
    obtain ⟨PairsIntegrally, hEst⟩ := L.valMul2 k K u (ne_const_of_order_one L hu)
    have hsplit : X.D X.x = X.D u * PairsIntegrally X.x := by
      have h := L.valInv k K PairsIntegrally X.D u hEst
      conv_lhs => rw [h]
      rw [Derivation.smul_apply, smul_eq_mul]
    rw [X.hD] at hsplit
    have hNonzero : X.D u ≠ 0 := left_ne_zero_of_mul_eq_one hsplit.symm
    have hK := L.valSub2 k K X P u hu
    by_cases h0 : φ = 0
    · subst h0; simp [Place5.OrderAtLeast3]
    rw [ge_iff_le_order L h0, ge_iff_le_order L (div_ne_zero h0 (pow_ne_zero _ hNonzero)),
      ord_div2 L h0 (pow_ne_zero _ hNonzero), ord_pow3 L hNonzero, hK]
    simp only [mul_neg, neg_neg]
    constructor <;> intro h <;> linarith
  show φ ∈ riemannRochSpace2 k ((w : ℤ) • X.K + 0) ↔ _
  rw [L.spaceMono k K]
  constructor
  · intro h P
    obtain ⟨u, hu⟩ := L.valNeZero k K P
    exact ⟨u, hu, (key P u hu).mp (by simpa using h P)⟩
  · intro h P
    obtain ⟨u, hu, h1⟩ := h P
    simpa using (key P u hu).mpr h1

end ArithmeticCore.Vojta.DivisorSpaces
