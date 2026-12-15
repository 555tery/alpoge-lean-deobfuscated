/- Reading edition
Defines forms represented by Witt monomials of prescribed slot degrees, proves that
multiplication adds degrees, and computes the degrees of weighted coefficient blocks.
-/

module

public import P.CoordinateModels.G.GaussianWittRepresentationModels
public import P.CoordinateModels.A.AffineLineGradingsAndWittExpansions

@[expose] public section

open scoped BigOperators
noncomputable section
namespace AuxiliaryTheory.CoordinateModels.AuxiliaryEstimate

variable {B : Type} [DecidableEq B] {p : ℕ} [Fact p.Prime] {j : B → ℕ}

section Algebra
variable {A : Type} [Ring A] [Algebra (PrimeFieldClosure2 p) A]

variable (p j A) in
def ArithmeticCompatibleForms (w : B → ℤ) : AddSubmonoid (WittPolynomials.CoordinateFamily p B (PrimeFieldClosure2 p) → A) where
  carrier := {F | ∃ co : WittPolynomials.WittMultiIndex (slotLengths j) →₀ A, (∀ I ∈ co.support, ∀ β,
      (WittPolynomials.slotDegree p I β : ℤ) = w β) ∧ ∀ ξ, F ξ = evaluate2 co ξ}
  zero_mem' := ⟨0, by simp, fun ξ => by simp [WittPolynomials.val]⟩
  add_mem' := by
    classical
    rintro F F' ⟨co, hw, hF⟩ ⟨compat10, hw', hF'⟩
    refine ⟨co + compat10, fun I hI => (Finset.mem_union.1 (Finsupp.support_add hI)).elim (hw I) (hw' I), fun ξ => ?_⟩
    rw [Pi.add_apply, hF, hF']
    exact (Finsupp.sum_add_index' (fun _ => smul_zero _) fun _ _ _ => smul_add _ _ _).symm

theorem monomial_smul_mem_forms {w : B → ℤ} {I : WittPolynomials.WittMultiIndex (slotLengths j)} (hI : ∀ β,
    (WittPolynomials.slotDegree p I β : ℤ) = w β) (a : A) :
    (fun ξ => WittPolynomials.ev (PrimeFieldClosure2 p) (slotLengths j) ξ (MvPolynomial.monomial I 1) • a) ∈
        ArithmeticCompatibleForms p j A w := by
  refine ⟨Finsupp.single I a, fun J hIndexJ => ?_, fun ξ => ?_⟩
  · rwa [Finset.mem_singleton.1 (Finsupp.support_single_subset hIndexJ)]
  · rw [evaluate2, WittPolynomials.val, Finsupp.sum_single_index (by exact smul_zero _)]

theorem one_mem_forms_zero : 1 ∈ ArithmeticCompatibleForms p j A 0 := by
  have := monomial_smul_mem_forms (p := p) (j := j) (w := 0) (I := 0) (fun β => by simp [WittPolynomials.slotDegree]) (1 : A)
  simpa [Pi.one_def] using this

theorem mul_mem_forms_add {w w' : B → ℤ} {F F' : WittPolynomials.CoordinateFamily p B (PrimeFieldClosure2 p) →
    A} (h : F ∈ ArithmeticCompatibleForms p j A w) (h' : F' ∈ ArithmeticCompatibleForms p j A w') :
    F * F' ∈ ArithmeticCompatibleForms p j A (w + w') := by
  obtain ⟨co, hw, hF⟩ := h
  obtain ⟨compat10, hw', hF'⟩ := h'
  have expand : F * F' = ∑ I ∈ co.support, ∑ J ∈ compat10.support,
      fun ξ => WittPolynomials.ev (PrimeFieldClosure2 p) (slotLengths j) ξ (MvPolynomial.monomial (I + J) 1) • (co I * compat10 J) := by
    ext ξ
    simp only [Pi.mul_apply, hF, hF', WittPolynomials.val, Finsupp.sum, Finset.sum_mul_sum, Finset.sum_apply, smul_mul_smul_comm,
      ← map_mul, MvPolynomial.monomial_mul_monomial, mul_one]
  rw [expand]
  refine sum_mem fun I hI => sum_mem fun J hIndexJ => monomial_smul_mem_forms (fun β => ?_) _
  rw [Pi.add_apply, ← hw I hI, ← hw' J hIndexJ, WittPolynomials.slotDegree, map_add, Nat.cast_add]
  rfl

theorem list_prod_mem_forms_sum {w : B → B → ℤ} {F : B → WittPolynomials.CoordinateFamily p B (PrimeFieldClosure2 p) →
    A} (h : ∀ β, F β ∈ ArithmeticCompatibleForms p j A (w β))
    (l : List B) : (fun ξ => (l.map fun β => F β ξ).prod) ∈ ArithmeticCompatibleForms p j A (l.map w).sum := by
  induction l with
  | nil => exact one_mem_forms_zero
  | cons β l ih => exact mul_mem_forms_add (h β) ih
end Algebra

def slotCoord (β : B) (i : Fin (j β + 1)) : WittPolynomials.CoordIndex (slotLengths j) := ⟨(β, i), i.2⟩

variable (p) in
def scaledSlotIndex (β : B) (I : Fin (j β + 1) →₀ ℕ) : WittPolynomials.WittMultiIndex (slotLengths j) :=
  ∑ i, Finsupp.single (slotCoord β i) (p ^ (j β - i) * I i)

omit [DecidableEq B] in
theorem ev_scaledSlotIndex (ξ : WittPolynomials.CoordinateFamily p B (PrimeFieldClosure2 p)) (β : B) (I : Fin (j β + 1) →₀ ℕ) :
    WittPolynomials.ev (PrimeFieldClosure2 p) (slotLengths j) ξ (MvPolynomial.monomial (scaledSlotIndex p β I) 1) =
        wittMonomial (ξ β) I := by
  rw [scaledSlotIndex, MvPolynomial.monomial_sum_one, map_prod, wittMonomial]
  refine Finset.prod_congr rfl fun i _ => ?_
  rw [← MvPolynomial.X_pow_eq_monomial, map_pow, WittPolynomials.ev, MvPolynomial.aeval_X, pow_mul]
  rfl

omit [Fact p.Prime] in
theorem slotDegree_scaledSlotIndex (β β' : B) (I : Fin (j β + 1) →₀ ℕ) :
    WittPolynomials.slotDegree p (scaledSlotIndex p β I) β' = if β = β' then (∑ i, I i) * p ^ j β else 0 := by
  have term : ∀ (i : Fin (j β + 1)) (m : ℕ),
      WittPolynomials.slotDegree p (Finsupp.single (slotCoord β i) m) β' = m * if β = β' then p ^ (i : ℕ) else 0 :=
    fun i m => Finsupp.weight_single _ _ _
  rw [WittPolynomials.slotDegree, scaledSlotIndex, map_sum]
  simp only [← WittPolynomials.slotDegree.eq_1, term]
  split_ifs
  · rw [Finset.sum_mul]
    refine Finset.sum_congr rfl fun i _ => ?_
    rw [mul_right_comm, ← pow_add, Nat.sub_add_cancel (Nat.le_of_lt_succ i.2), mul_comm]
  · simp

theorem _root_.AuxiliaryTheory.CoordinateModels.weightedCoeffBound.block_mem_single_slot_forms {M :
    FiniteRankModel.{0} (PrimeFieldClosure2 p)} {β : B} {N : GradingRep M} {D : ℕ}
    {f : WittVector p (PrimeFieldClosure2 p) → Compatibility M} {co : (Fin (j β + 1) →₀ ℕ) →
        Compatibility M} (h : weightedCoeffBound N D f co) (a b : ℤ) :
    (fun ξ => N.prob p D a * f (ξ β) * N.prob p D b) ∈ ArithmeticCompatibleForms p j (Compatibility M)
        (Pi.single β ((b - a) * p ^ j β)) := by
  rcases lt_or_ge b a with hab | hab
  · simp only [h.up _ a b hab]
    exact zero_mem _
  obtain ⟨k, rfl⟩ := Int.le.dest hab
  simp only [h.poly, ← ev_scaledSlotIndex]
  rw [← Finset.sum_fn]
  refine sum_mem fun I hI => monomial_smul_mem_forms (fun β' => ?_) _
  rw [slotDegree_scaledSlotIndex, (Finset.mem_finsuppAntidiag.1 hI).1]
  by_cases e : β = β'
  · subst e
    simp
  · simp [e]

end AuxiliaryTheory.CoordinateModels.AuxiliaryEstimate
