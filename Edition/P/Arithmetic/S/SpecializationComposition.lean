/- Reading edition
Defines the pullback subring and composition of field specializations, establishes
valuation rules for outside elements and integer casts, checks place and rational
membership under composition, and lifts homogeneous polynomial evaluations.
-/

import P.Arithmetic.F.FinitenessOverFinitelyGeneratedFields
import P.Arithmetic.P.PartialHomomorphismValueRules
import P.Arithmetic.S.SpecializationFromFractionRepresentations

noncomputable section

open MvPolynomial ArithmeticCore.V ArithmeticCore.V.SchemeSetting2 NumberField Module Height

namespace ArithmeticCore.ImportedLogarithmicSpecialAck.IntegralRatioFiniteness

open ArithmeticCore.ImportedLogarithmicSpecialAck.FinitePlaceCertificateBound

section Basics4

variable {K F E : Type} [Field K] [Field F] [Field E]

theorem val_zero4 (z : RationalPoint2 K F) : z.val 0 = 0 := by
  rw [val_eq_map_of_mem z (zero_mem _)]
  exact map_zero z.φ

theorem val_neg' (z : RationalPoint2 K F) {a : K} (ha : a ∈ z.A) : z.val (-a) = -z.val a := by
  rw [eq_neg_iff_add_eq_zero, ← mem_and_val_add z (neg_mem ha) ha, neg_add_cancel, val_zero4]

def compSubring (π : RationalPoint2 F E) (s : RationalPoint2 K F) : Subring K where
  carrier := {a | a ∈ s.A ∧ s.val a ∈ π.A}
  mul_mem' {a b} ha hb := ⟨mul_mem ha.1 hb.1, by rw [mem_and_val_mul s ha.1 hb.1]; exact mul_mem ha.2 hb.2⟩
  one_mem' := ⟨one_mem _, by rw [val_one2]; exact one_mem _⟩
  add_mem' {a b} ha hb := ⟨add_mem ha.1 hb.1, by rw [mem_and_val_add s ha.1 hb.1]; exact add_mem ha.2 hb.2⟩
  zero_mem' := ⟨zero_mem _, by rw [val_zero4]; exact zero_mem _⟩
  neg_mem' {a} ha := ⟨neg_mem ha.1, by rw [val_neg' s ha.1]; exact neg_mem ha.2⟩

def comp (π : RationalPoint2 F E) (s : RationalPoint2 K F) : RationalPoint2 K E where
  A := compSubring π s
  φ := { toFun := fun a => π.val (s.val a)
         map_one' := by simp only [OneMemClass.coe_one, val_one2]
         map_mul' := fun a b => by
           simp only [MulMemClass.coe_mul]
           rw [mem_and_val_mul s a.2.1 b.2.1, mem_and_val_mul π a.2.2 b.2.2]
         map_zero' := by simp only [ZeroMemClass.coe_zero, val_zero4]
         map_add' := fun a b => by
           simp only [AddMemClass.coe_add]
           rw [mem_and_val_add s a.2.1 b.2.1, mem_and_val_add π a.2.2 b.2.2] }


theorem val_eq_zero_of_not_mem2 (z : RationalPoint2 K F) {a : K} (ha : a ∉ z.A) : z.val a = 0 := by
  simp [RationalPoint2.val, ha]

theorem val_intCast3 (z : RationalPoint2 K F) (n : ℤ) : z.val (n : K) = n := by
  rw [val_eq_map_of_mem z (intCast_mem _ n)]
  exact map_intCast z.φ n

theorem mem_comp_iff {π : RationalPoint2 F E} {s : RationalPoint2 K F} {a : K} : a ∈ (comp π s).A ↔ a ∈ s.A ∧ s.val a ∈ π.A := Iff.rfl

theorem comp_val (π : RationalPoint2 F E) (s : RationalPoint2 K F) (a : K) : (comp π s).val a = π.val (s.val a) := by
  by_cases ha : a ∈ s.A
  · by_cases hb : s.val a ∈ π.A
    · rw [val_eq_map_of_mem (comp π s) (mem_comp_iff.2 ⟨ha, hb⟩)]
      rfl
    · rw [val_eq_zero_of_not_mem2 (comp π s) (fun h => hb (mem_comp_iff.1 h).2), val_eq_zero_of_not_mem2 π hb]
  · rw [val_eq_zero_of_not_mem2 (comp π s) (fun h => ha (mem_comp_iff.1 h).1), val_eq_zero_of_not_mem2 s ha, val_zero4]

theorem mem_comp_or_inv_mem_zero {π : RationalPoint2 F E} (hπ : IsFieldPlace π) {s : RationalPoint2 K F} {a : K} (ha : a ∈ s.A) (ha' : a⁻¹ ∈ s.A) :
    a ∈ (comp π s).A ∨ (a⁻¹ ∈ (comp π s).A ∧ (comp π s).val a⁻¹ = 0) := by
  rcases hπ (s.val a) with h | ⟨h1, h2⟩
  · exact Or.inl (mem_comp_iff.2 ⟨ha, h⟩)
  · right
    have hWitness : s.val a⁻¹ = (s.val a)⁻¹ := val_inv_of_mem s ha ha'
    exact ⟨mem_comp_iff.2 ⟨ha', hWitness ▸ h1⟩, by rw [comp_val, hWitness, h2]⟩

theorem ratCast_mem_comp [CharZero E] {k : Type} [Field k] [Algebra k K] [Algebra k F] {π : RationalPoint2 F E}
    (hπ : IsFieldPlace π) {s : RationalPoint2 K F} (hk : ∀ a : k, s.val (algebraMap k K a) = algebraMap k F a) (q : ℚ) :
    (q : K) ∈ (comp π s).A := by
  have hq : (q : K) = algebraMap k K (q : k) := (map_ratCast (algebraMap k K) q).symm
  have hmem : (q : K) ∈ s.A := hq ▸ algebra_map_mem_of_val_algebra_map s hk (q : k)
  refine mem_comp_iff.2 ⟨hmem, ?_⟩
  rw [hq, hk, map_ratCast]
  rcases hπ ((q.den : ℕ) : F)⁻¹ with h | ⟨h1, h2⟩
  · rw [Rat.cast_def, div_eq_mul_inv]
    exact mul_mem (intCast_mem _ _) h
  · exfalso
    rw [inv_inv] at h1 h2
    rw [show (((q.den : ℕ) : F)) = ((q.den : ℤ) : F) by push_cast; rfl] at h2
    have := val_intCast3 π (q.den : ℤ)
    rw [h2] at this
    exact (Nat.cast_ne_zero.2 q.den_nz) (by exact_mod_cast this.symm)

theorem homogeneous_aeval_mem_and_val {k : Type} [Field k] [Algebra k K] [Algebra k F] {M : ℕ} (s : RationalPoint2 K F)
    (hk : ∀ a : k, s.val (algebraMap k K a) = algebraMap k F a) (x : Fin (M + 1) → K) (y : Fin (M + 1) → F)
    (hx : ∀ i, x i ∈ s.A ∧ y i = y 0 * s.val (x i)) {Q : MvPolynomial (Fin (M + 1)) k} {n : ℕ}
    (hQ : Q.IsHomogeneous n) : aeval x Q ∈ s.A ∧ aeval y Q = y 0 ^ n * s.val (aeval x Q) := by
  obtain ⟨hmem, hVal2⟩ := aeval_mem_and_val_eq6 s hk x (fun i => (hx i).1) Q
  refine ⟨hmem, ?_⟩
  have hy : y = fun i => y 0 * s.val (x i) := funext fun i => (hx i).2
  rw [hVal2]
  conv_lhs => rw [hy]
  exact SpecializationConstruction.aeval_mul_of_homogeneous10 hQ _ _

end Basics4

end ArithmeticCore.ImportedLogarithmicSpecialAck.IntegralRatioFiniteness
