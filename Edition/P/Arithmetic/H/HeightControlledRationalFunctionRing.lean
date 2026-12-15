/- Reading edition
Constructs a ring of families represented by rational expressions with height-controlled
coefficients and proves closure under substitution, inversion, and finite choices with
common denominators.
-/

module
public import P.Arithmetic.H.HeightControlledCoefficientRing
public import P.Arithmetic.P.PlaneChartsAndHomogeneousEvaluation

@[expose] public section

noncomputable section

namespace ArithmeticCore.FrobeniusProjectiveFiltration

open NumberField StatementData Polynomial
open scoped Polynomial.Bivariate

variable {Ω : Type*} {F : Ω → Type} [∀ o, Field (F o)] [∀ o, NumberField (F o)] {H : Ω → ℝ}
  {K : Ω → Type} [∀ o, Field (K o)] [∀ o, Algebra (F o) (K o)]

def evalBivariateAt (x y : ∀ o, K o) (o : Ω) : (heightControlledRing F H)[X][Y] →+* K o :=
  (aevalAeval (x o) (y o) : (F o)[X][Y] →ₐ[F o] K o).toRingHom.comp
    (mapRingHom (mapRingHom (heightControlledRing.value2 o)))

theorem evalBivariateAt_eq (x y : ∀ o, K o) (o : Ω) (P : (heightControlledRing F H)[X][Y]) :
    evalBivariateAt x y o P = aevalAeval (x o) (y o) (P.map (mapRingHom (heightControlledRing.value2 o))) := rfl

variable (F H) in
def rationalFamilyRing (x y : ∀ o, K o) : Subring (∀ o, K o) where
  carrier := {w | ∃ P Q : (heightControlledRing F H)[X][Y], ∀ o,
    evalBivariateAt x y o Q ≠ 0 ∧ w o * evalBivariateAt x y o Q = evalBivariateAt x y o P}
  zero_mem' := ⟨0, 1, fun o => by simp⟩
  one_mem' := ⟨1, 1, fun o => by simp⟩
  neg_mem' := fun ⟨P, Q, h⟩ => ⟨-P, Q, fun o => ⟨(h o).1, by simp [(h o).2]⟩⟩
  mul_mem' := fun ⟨P, Q, h⟩ ⟨P', Q', h'⟩ => ⟨P * P', Q * Q', fun o =>
    ⟨by rw [map_mul]; exact mul_ne_zero (h o).1 (h' o).1, by
      rw [map_mul, map_mul, ← (h o).2, ← (h' o).2, Pi.mul_apply]; ring⟩⟩
  add_mem' := fun ⟨P, Q, h⟩ ⟨P', Q', h'⟩ => ⟨P * Q' + P' * Q, Q * Q', fun o =>
    ⟨by rw [map_mul]; exact mul_ne_zero (h o).1 (h' o).1, by
      rw [map_add, map_mul, map_mul, map_mul, ← (h o).2, ← (h' o).2, Pi.add_apply]; ring⟩⟩

namespace rationalFamilyRing

variable {x y : ∀ o, K o}

theorem mem_subsystem_iff {w : ∀ o, K o} : w ∈ rationalFamilyRing F H x y ↔ ∃ P Q : (heightControlledRing F H)[X][Y], ∀ o,
    evalBivariateAt x y o Q ≠ 0 ∧ w o * evalBivariateAt x y o Q = evalBivariateAt x y o P := Iff.rfl

@[simp] theorem evalBivariateAt_const (o : Ω) (c : heightControlledRing F H) :
    evalBivariateAt x y o (C (C c)) = algebraMap (F o) (K o) (c.1 o) := by
  simp [evalBivariateAt_eq]

@[simp] theorem evalBivariateAt_inner_X (o : Ω) : evalBivariateAt (F := F) (H := H) x y o (C X) = x o := by
  simp [evalBivariateAt_eq]

@[simp] theorem evalBivariateAt_outer_X (o : Ω) : evalBivariateAt (F := F) (H := H) x y o X = y o := by
  simp [evalBivariateAt_eq]

private def indicator3 (p : Ω → Prop) [DecidablePred p] : heightControlledRing F H :=
  ⟨fun o => if p o then 1 else 0, heightControlledRing.mem_of_zero_or_finite_choice (fun _ : Unit => 1) fun o => by
    by_cases h : p o <;> simp [h]⟩

private theorem evalBivariateAt_indicator (p : Ω → Prop) [DecidablePred p] (o : Ω) :
    evalBivariateAt x y o (C (C (indicator3 (F := F) (H := H) p))) = if p o then 1 else 0 := by
  by_cases h : p o <;> simp [indicator3, h]

private theorem polynomial_map_mem_subring {R A : Type*} [Ring R] [CommRing A] (S : Subring R) (f : A[X] →+* R)
    (hC : ∀ a, f (C a) ∈ S) (hX : f X ∈ S) (p : A[X]) : f p ∈ S := by
  induction p using Polynomial.induction_on with
  | C a => exact hC a
  | add p q hp hq => rw [map_add]; exact add_mem hp hq
  | monomial n a h => rw [pow_succ, ← mul_assoc, map_mul]; exact mul_mem h hX

theorem eval_mem2 (P : (heightControlledRing F H)[X][Y]) : (fun o => evalBivariateAt x y o P) ∈ rationalFamilyRing F H x y :=
  ⟨P, 1, fun o => by simp⟩

theorem algebra_map_mem (c : heightControlledRing F H) :
    (fun o => algebraMap (F o) (K o) (c.1 o)) ∈ rationalFamilyRing F H x y := by
  simpa using eval_mem2 (x := x) (y := y) (C (C c))

private theorem indicator_mem (p : Ω → Prop) [DecidablePred p] :
    (fun o => if p o then (1 : K o) else 0) ∈ rationalFamilyRing F H x y := by
  convert eval_mem2 (x := x) (y := y) (C (C (indicator3 (F := F) (H := H) p))) using 1
  exact funext fun o => (evalBivariateAt_indicator p o).symm

theorem smul_mem3 (c : heightControlledRing F H) {w : ∀ o, K o} (hw : w ∈ rationalFamilyRing F H x y) :
    (fun o => c.1 o • w o) ∈ rationalFamilyRing F H x y := by
  convert mul_mem (algebra_map_mem c) hw using 1
  exact funext fun o => Algebra.smul_def _ _

theorem x_mem : x ∈ rationalFamilyRing F H x y := by
  simpa using eval_mem2 (F := F) (H := H) (x := x) (y := y) (C X)

theorem y_mem : y ∈ rationalFamilyRing F H x y := by
  simpa using eval_mem2 (F := F) (H := H) (x := x) (y := y) X

theorem inv_mem_regularSubalgebra {w : ∀ o, K o} (hw : w ∈ rationalFamilyRing F H x y) :
    (fun o => (w o)⁻¹) ∈ rationalFamilyRing F H x y := by
  classical
  obtain ⟨P, Q, h⟩ := hw
  set e := C (C (indicator3 (F := F) (H := H) fun o => w o = 0))
  refine ⟨(1 - e) * Q, P + e, fun o => ?_⟩
  have he : evalBivariateAt x y o e = if w o = 0 then 1 else 0 := evalBivariateAt_indicator _ o
  have hP := (h o).2
  by_cases hwo : w o = 0
  · have hPderivDegree : evalBivariateAt x y o P = 0 := by rw [← hP, hwo, zero_mul]
    simp [he, hwo, hPderivDegree]
  · have hPderivDegree : evalBivariateAt x y o P ≠ 0 := hP ▸ mul_ne_zero hwo (h o).1
    simp only [map_add, map_mul, map_sub, map_one, he, hwo, ↓reduceIte, sub_zero, add_zero, one_mul]
    exact ⟨hPderivDegree, by rw [← hP, ← mul_assoc, inv_mul_cancel₀ hwo, one_mul]⟩

theorem div_mem_regularSubalgebra {w w' : ∀ o, K o} (hw : w ∈ rationalFamilyRing F H x y) (hw' : w' ∈ rationalFamilyRing F H x y) :
    (fun o => w o / w' o) ∈ rationalFamilyRing F H x y := by
  convert mul_mem hw (inv_mem_regularSubalgebra hw') using 1
  exact funext fun o => div_eq_mul_inv _ _

theorem eval_mem_of_mem {u v : ∀ o, K o} (hu : u ∈ rationalFamilyRing F H x y) (hWitness : v ∈ rationalFamilyRing F H x y)
    (P : (heightControlledRing F H)[X][Y]) : (fun o => evalBivariateAt u v o P) ∈ rationalFamilyRing F H x y := by
  let f : (heightControlledRing F H)[X][Y] →+* ∀ o, K o := RingHom.pi fun o => evalBivariateAt u v o
  refine polynomial_map_mem_subring _ f (fun p => polynomial_map_mem_subring _ (f.comp C) (fun c => ?_) ?_ p) ?_ P
  · show (fun o => evalBivariateAt u v o (C (C c))) ∈ _
    simpa using algebra_map_mem (x := x) (y := y) c
  · show (fun o => evalBivariateAt u v o (C X)) ∈ _
    simpa using hu
  · show (fun o => evalBivariateAt u v o X) ∈ _
    simpa using hWitness

theorem rational_family_ring_le_of_mem {u v : ∀ o, K o} (hu : u ∈ rationalFamilyRing F H x y) (hWitness :
    v ∈ rationalFamilyRing F H x y) :
    rationalFamilyRing F H u v ≤ rationalFamilyRing F H x y := by
  rintro w ⟨P, Q, h⟩
  have hw : w = fun o => evalBivariateAt u v o P / evalBivariateAt u v o Q :=
    funext fun o => eq_div_of_mul_eq (h o).1 (h o).2
  rw [hw]
  exact div_mem_regularSubalgebra (eval_mem_of_mem hu hWitness P) (eval_mem_of_mem hu hWitness Q)

theorem finite_selection_mem {α : Type*} [Finite α] (w : α → ∀ o, K o) (hw : ∀ a, w a ∈ rationalFamilyRing F H x y)
    (c : Ω → α) : (fun o => w (c o) o) ∈ rationalFamilyRing F H x y := by
  classical
  obtain ⟨_⟩ := nonempty_fintype α
  have h : (fun o => w (c o) o) = ∑ a, (fun o => if c o = a then (1 : K o) else 0) * w a := by
    funext o
    simp [Finset.sum_apply, ite_mul]
  rw [h]
  exact sum_mem fun a _ => mul_mem (indicator_mem fun o => c o = a) (hw a)

theorem exists_common_denominator15 {α : Type*} [Finite α] (w : α → ∀ o, K o)
    (hw : ∀ a, w a ∈ rationalFamilyRing F H x y) :
    ∃ (P : α → (heightControlledRing F H)[X][Y]) (Q : (heightControlledRing F H)[X][Y]), ∀ o,
      evalBivariateAt x y o Q ≠ 0 ∧ ∀ a, w a o * evalBivariateAt x y o Q = evalBivariateAt x y o (P a) := by
  classical
  obtain ⟨_⟩ := nonempty_fintype α
  choose P Q h using fun a => mem_subsystem_iff.mp (hw a)
  refine ⟨fun a => P a * ∏ b ∈ Finset.univ.erase a, Q b, ∏ b, Q b, fun o =>
    ⟨by rw [map_prod]; exact Finset.prod_ne_zero_iff.mpr fun b _ => (h b o).1, fun a => ?_⟩⟩
  rw [map_mul, map_prod, map_prod, ← (h a o).2,
    ← Finset.mul_prod_erase Finset.univ (fun b => evalBivariateAt x y o (Q b)) (Finset.mem_univ a), mul_assoc]

end rationalFamilyRing

end ArithmeticCore.FrobeniusProjectiveFiltration
