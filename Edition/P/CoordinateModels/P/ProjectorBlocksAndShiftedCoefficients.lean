/- Reading edition
Decomposes endomorphisms into blocks relative to a family of orthogonal projectors and
builds shifted coefficient tables whose evaluations reproduce twisted unit products,
deriving slot-degree balance and vanishing outside allowed ranges.
-/

module

public import P.CoordinateModels.G.GaussianWittRepresentationModels
public import P.CoordinateModels.P.PolynomialCoefficientEvaluation

@[expose] public section

noncomputable section
namespace AuxiliaryTheory.CoordinateModels.AuxiliaryEstimate.ProjectorBlocks
open FiniteRankModel SubmoduleModel MvPolynomial

section slotGradingFiltration
variable {K : Type} [Field K] {M : FiniteRankModel.{0} K} {ι : Type} (G : respectsWeights M ι)

theorem eq_sum_block_entries (t : M.toSubmoduleModel.endomorphismAlgebra) : t = ∑ h' ∈ G.π.support,
    ∑ h ∈ G.π.support, G.π h' * t * G.π h := by
  have h1 : ∑ h ∈ G.π.support, G.π h = 1 := G.total
  simp only [← Finset.mul_sum, ← Finset.sum_mul, h1, mul_one, one_mul]

theorem eq_zero_of_block_entries_zero {t : M.toSubmoduleModel.endomorphismAlgebra} (h : ∀ h' h, G.π h' * t * G.π h = 0) : t = 0 := by
  rw [eq_sum_block_entries G t]
  simp only [h, Finset.sum_const_zero]

theorem exists_mid_index_of_block_mul_ne_zero {a b : M.toSubmoduleModel.endomorphismAlgebra} {h' h : ι} (hNonzero :
    G.π h' * (a * b) * G.π h ≠ 0) :
    ∃ k, G.π h' * a * G.π k ≠ 0 ∧ G.π k * b * G.π h ≠ 0 := by
  have h1 : ∑ k ∈ G.π.support, G.π k = 1 := G.total
  have e : G.π h' * (a * b) * G.π h = ∑ k ∈ G.π.support, (G.π h' * a * G.π k) * (G.π k * b * G.π h) := by
    have : ∀ k, (G.π h' * a * G.π k) * (G.π k * b * G.π h) = G.π h' * a * (G.π k * G.π k) * (b * G.π h) :=
      fun k => by simp only [mul_assoc]
    simp only [this, G.idem, ← Finset.sum_mul, ← Finset.mul_sum, h1, mul_one]
    simp only [mul_assoc]
  rw [e] at hNonzero
  obtain ⟨k, -, hk⟩ := Finset.exists_ne_zero_of_sum_ne_zero hNonzero
  exact ⟨k, left_ne_zero_of_mul hk, right_ne_zero_of_mul hk⟩

theorem mul_set_proj_comm_of_blocks {t : M.toSubmoduleModel.endomorphismAlgebra} {S S' : Set ι} (hS : ∀ h' h,
    G.π h' * t * G.π h ≠ 0 → (h ∈ S ↔ h' ∈ S')) :
    t * G.prob S = G.prob S' * t := by
  classical
  have h1 : ∑ k ∈ G.π.support, G.π k = 1 := G.total
  have e₁ : t * G.prob S = ∑ h' ∈ G.π.support, ∑ h ∈ G.π.support, if h ∈ S then G.π h' * t * G.π h else 0 := by
    rw [← one_mul (t * _), ← h1, Finset.sum_mul]
    refine Finset.sum_congr rfl fun h' _ => ?_
    simp only [respectsWeights.prob, Finsupp.sum, Finset.mul_sum, mul_ite, mul_zero, mul_assoc]
  have e₂ : G.prob S' * t = ∑ h' ∈ G.π.support, ∑ h ∈ G.π.support, if h' ∈ S' then G.π h' * t * G.π h else 0 := by
    rw [← mul_one (_ * t), ← h1, Finset.mul_sum, Finset.sum_comm]
    refine Finset.sum_congr rfl fun h _ => ?_
    simp only [respectsWeights.prob, Finsupp.sum, Finset.sum_mul, ite_mul, zero_mul]
  rw [e₁, e₂]
  refine Finset.sum_congr rfl fun h' _ => Finset.sum_congr rfl fun h _ => ?_
  by_cases h0 : G.π h' * t * G.π h = 0
  · simp only [h0, ite_self]
  · simp only [hS h' h h0]
end slotGradingFiltration

variable {B : Type} [DecidableEq B] {p : ℕ} [Fact p.Prime] {j : B → ℕ} {M : FiniteRankModel.{0} (PrimeFieldClosure2 p)} {c : ℕ}
  (w : IntervalDimensionModel M j c)

abbrev cut2 (l r : M.toSubmoduleModel.endomorphismAlgebra) :
    M.toSubmoduleModel.endomorphismAlgebra →ₗ[PrimeFieldClosure2 p] M.toSubmoduleModel.endomorphismAlgebra :=
  LinearMap.mulRight (PrimeFieldClosure2 p) r ∘ₗ LinearMap.mulLeft (PrimeFieldClosure2 p) l

theorem cut_out_apply (l r a : M.toSubmoduleModel.endomorphismAlgebra) : cut2 l r a = l * a * r := rfl

theorem le_of_inv_unit_block_ne_zero {ε : WittPolynomials.CoordinateFamily p B (PrimeFieldClosure2 p)} {h h' : B →
    ℕ} (hNonzero : w.G.π h' * (w.U ε)⁻¹.1 * w.G.π h ≠ 0) (β : B) :
    h β ≤ h' β := by
  by_contra hlt
  rw [w.inv_eq] at hNonzero
  refine hNonzero (map_eval_coeffs_mem (N := ⊥) (cut2 (w.G.π h') (w.G.π h)) (x := w.compat10) (fun a => ?_) ε)
  by_contra ha
  have e := w.hom a h h' (Or.inr ha) β
  have := Nat.mul_lt_mul_of_pos_right (not_le.1 hlt) (pow_pos (Fact.out : p.Prime).pos (j β))
  omega

def mapVector (I : WittPolynomials.WittMultiIndex (slotLengths j)) : WittPolynomials.WittMultiIndex
    (slotLengths j) →₀ WittPolynomials.WittMultiIndex (slotLengths j) →₀ M.toSubmoduleModel.endomorphismAlgebra :=
  ∑ a ∈ w.compat10.support, ∑ b ∈ w.co.support, shift p a (monomial (b + I) (1 : PrimeFieldClosure2 p)) (w.compat10 a * w.co b)

theorem eval_eval_shift_coeff_eq (I : WittPolynomials.WittMultiIndex (slotLengths j)) (ξ ε :
    WittPolynomials.CoordinateFamily p B (PrimeFieldClosure2 p)) :
    evalCoeffs ξ (evalCoeffs ε (mapVector w I)) = evalMonomial (ξ + ε) I • ((w.U ξ)⁻¹ * w.U (ξ + ε)).1 := by
  rw [Units.val_mul, w.inv_eq, w.U_eq]
  simp only [mapVector, map_sum, eval_eval_coeffs_shift, evaluate2, WittPolynomials.val, Finsupp.sum, Finset.sum_mul_sum, Finset.smul_sum]
  refine Finset.sum_congr rfl fun a _ => Finset.sum_congr rfl fun b _ => ?_
  have e : (monomial (b + I) 1 : WittPolynomials.CoordPolynomial (PrimeFieldClosure2 p) (slotLengths j)) =
      monomial b 1 * monomial I 1 := by
    rw [monomial_mul_monomial, one_mul]
  rw [smul_mul_smul_comm, smul_smul, e, map_mul]
  congr 1
  ring

theorem slot_degree_balance_of_block_ne_zero {I J I' : WittPolynomials.WittMultiIndex (slotLengths j)} {h h' : B →
    ℕ} (hNonzero : w.G.π h' * mapVector w I J I' * w.G.π h ≠ 0) (β : B) :
    h' β * p ^ j β + WittPolynomials.slotDegree p I β = h β * p ^ j β + WittPolynomials.slotDegree p I' β +
        WittPolynomials.slotDegree p J β := by
  simp only [mapVector, Finsupp.coe_finsetSum, Finset.sum_apply, Finset.mul_sum, Finset.sum_mul] at hNonzero
  obtain ⟨a, -, hNonzero⟩ := Finset.exists_ne_zero_of_sum_ne_zero hNonzero
  obtain ⟨b, -, hNonzero⟩ := Finset.exists_ne_zero_of_sum_ne_zero hNonzero
  have e := congrFun (slot_degree_sum_of_shift_ne_zero fun h0 => hNonzero (by rw [h0, mul_zero, zero_mul])) β
  have hab : w.G.π h' * (w.compat10 a * w.co b) * w.G.π h ≠ 0 := fun h0 => hNonzero (by
    rw [shift_apply, mul_smul_comm, smul_mul_assoc, h0, smul_zero])
  obtain ⟨k, hk', hk⟩ := exists_mid_index_of_block_mul_ne_zero w.G hab
  have e₁ := w.hom a k h' (Or.inr hk') β
  have e₂ := w.hom b h k (Or.inl hk) β
  simp only [slot_degree_add, Pi.add_apply] at e
  omega

theorem shift_coeff_eq_zero_of_slot_gap {I I' : WittPolynomials.WittMultiIndex (slotLengths j)} {β : B} (hI :
    WittPolynomials.slotDegree p I β + c * p ^ j β < WittPolynomials.slotDegree p I' β)
    (J : WittPolynomials.WittMultiIndex (slotLengths j)) : mapVector w I J I' = 0 := by
  refine map_coeff_eq_zero_of_eval (p := p) (Finsupp.lapply (R := PrimeFieldClosure2 p) I') (fun ε => ?_) J
  suffices hz : (w.U ε)⁻¹.1 * evalCoeffs ε (mapVector w I) I' = 0 from (Units.mul_right_eq_zero _).1 hz
  refine eq_zero_of_block_entries_zero w.G fun h' h => ?_
  rw [← mul_assoc]
  by_cases hc : h β + c < h' β
  ·
    refine map_coeff_eq_zero_of_eval (p := p) (cut2 (w.G.π h' * (w.U ε)⁻¹.1) (w.G.π h)) (fun ξ => ?_) I'
    have e := w.valBound2 ξ ε h h' β hc
    rw [eval_eval_shift_coeff_eq, map_smul]
    refine smul_eq_zero_of_right _ ?_
    simpa only [cut_out_apply, Units.val_mul, mul_assoc] using e
  ·
    refine map_eval_coeffs_mem (N := ⊥) (cut2 (w.G.π h' * (w.U ε)⁻¹.1) (w.G.π h) ∘ₗ Finsupp.lapply I') (fun J => ?_) ε
    by_contra hNonzero
    have hne' : w.G.π h' * ((w.U ε)⁻¹.1 * mapVector w I J I') * w.G.π h ≠ 0 := by rwa [← mul_assoc]
    obtain ⟨k, hk', hk⟩ := exists_mid_index_of_block_mul_ne_zero w.G hne'
    have e := slot_degree_balance_of_block_ne_zero w hk β
    have hle := Nat.mul_le_mul_right (p ^ j β) ((le_of_inv_unit_block_ne_zero w hk' β).trans (not_lt.1 hc))
    rw [add_mul] at hle
    omega

end AuxiliaryTheory.CoordinateModels.AuxiliaryEstimate.ProjectorBlocks
