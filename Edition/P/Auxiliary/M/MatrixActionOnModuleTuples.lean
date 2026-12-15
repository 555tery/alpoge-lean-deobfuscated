/- Reading edition
Defines the linear action of a matrix on tuples of module elements and proves
compatibility with matrix multiplication, identity, sums, negation, scaling, block and
selection matrices, and block-sum submodules.
-/

module

public import Mathlib

@[expose] public section

open Filter Topology MeasureTheory
open scoped NNReal ENNReal BigOperators
noncomputable section
namespace AuxiliaryTheory
universe u

def act2 {R : Type} [CommRing R] (W : Type u) [AddCommGroup W] [Module R W] {ι κ : Type} [Fintype ι]
    (t : Matrix κ ι R) : (ι → W) →ₗ[R] (κ → W) where
  toFun x k := ∑ i, t k i • x i
  map_add' x y := by ext k; simp [Finset.sum_add_distrib]
  map_smul' c x := by ext k; simp [Finset.smul_sum, smul_comm c]
def blockSum {R : Type} [CommRing R] {W : Type u} [AddCommGroup W] [Module R W] {ι κ : Type}
    (A : Submodule R (ι → W)) (B : Submodule R (κ → W)) : Submodule R (ι ⊕ κ → W) :=
  A.comap (LinearMap.funLeft R W Sum.inl) ⊓ B.comap (LinearMap.funLeft R W Sum.inr)

section Calculus
variable {R : Type} [CommRing R] {W : Type u} [AddCommGroup W] [Module R W] {ι κ μ ι' κ' : Type}

theorem arithmeticAction_apply [Fintype ι] (t : Matrix κ ι R) (x : ι → W) (k : κ) :
    act2 W t x k = ∑ i, t k i • x i := rfl
theorem arithmeticAction_mul [Fintype ι] [Fintype κ] (s : Matrix μ κ R) (t : Matrix κ ι R) :
    act2 W (s * t) = act2 W s ∘ₗ act2 W t := by
  ext x k
  simp only [arithmeticAction_apply, Matrix.mul_apply, Finset.sum_smul, Finset.smul_sum, mul_smul,
    LinearMap.comp_apply]
  exact Finset.sum_comm
theorem arithmeticAction_comp_apply [Fintype ι] [Fintype κ] (s : Matrix μ κ R) (t : Matrix κ ι R) (x : ι → W) :
    act2 W s (act2 W t x) = act2 W (s * t) x := by
  rw [arithmeticAction_mul]; rfl
@[simp] theorem arithmeticAction_one [Fintype ι] [DecidableEq ι] :
    act2 W (1 : Matrix ι ι R) = LinearMap.id := by
  ext x k; simp [arithmeticAction_apply, Matrix.one_apply]
@[simp] theorem arithmeticAction_zero [Fintype ι] : act2 W (0 : Matrix κ ι R) = 0 := by
  ext x k; simp [arithmeticAction_apply]
theorem arithmeticAction_add [Fintype ι] (s t : Matrix κ ι R) : act2 W (s + t) = act2 W s + act2 W t := by
  ext x k; simp [arithmeticAction_apply, add_smul, Finset.sum_add_distrib]
theorem arithmeticAction_neg [Fintype ι] (t : Matrix κ ι R) : act2 W (-t) = -act2 W t := by
  ext x k; simp [arithmeticAction_apply, neg_smul]
theorem arithmeticAction_sub [Fintype ι] (s t : Matrix κ ι R) : act2 W (s - t) = act2 W s - act2 W t := by
  ext x k; simp [arithmeticAction_apply, sub_smul]
theorem arithmeticAction_smul [Fintype ι] (c : R) (t : Matrix κ ι R) : act2 W (c • t) = c • act2 W t := by
  ext x k; simp [arithmeticAction_apply, mul_smul, Finset.smul_sum]
theorem arithmeticAction_zero_apply [Fintype ι] (x : ι → W) : act2 W (0 : Matrix κ ι R) x = 0 := by
  simp
theorem arithmeticAction_add_apply [Fintype ι] (s t : Matrix κ ι R) (x : ι → W) :
    act2 W (s + t) x = act2 W s x + act2 W t x := by
  rw [arithmeticAction_add]; rfl
theorem arithmeticAction_neg_apply [Fintype ι] (t : Matrix κ ι R) (x : ι → W) : act2 W (-t) x = -act2 W t x := by
  rw [arithmeticAction_neg]; rfl
theorem arithmeticAction_sub_apply [Fintype ι] (s t : Matrix κ ι R) (x : ι → W) :
    act2 W (s - t) x = act2 W s x - act2 W t x := by
  rw [arithmeticAction_sub]; rfl
theorem arithmeticAction_smul_apply [Fintype ι] (c : R) (t : Matrix κ ι R) (x : ι → W) :
    act2 W (c • t) x = c • act2 W t x := by
  rw [arithmeticAction_smul]; rfl
theorem arithmeticAction_one_apply [Fintype ι] [DecidableEq ι] (x : ι → W) : act2 W (1 : Matrix ι ι R) x = x := by
  simp
theorem arithmeticAction_mul_apply [Fintype ι] [Fintype κ] (s : Matrix μ κ R) (t : Matrix κ ι R) (x : ι → W) :
    act2 W (s * t) x = act2 W s (act2 W t x) := by
  rw [arithmeticAction_mul]; rfl
theorem arithmeticAction_fromRows [Fintype ι] (s : Matrix κ ι R) (t : Matrix κ' ι R) (x : ι → W) :
    act2 W (Matrix.fromRows s t) x = Sum.elim (act2 W s x) (act2 W t x) := by
  funext k; cases k <;> simp [arithmeticAction_apply]
theorem arithmeticAction_fromCols [Fintype ι] [Fintype ι'] (s : Matrix κ ι R) (t : Matrix κ ι' R)
    (x : ι ⊕ ι' → W) :
    act2 W (Matrix.fromCols s t) x = act2 W s (fun i => x (.inl i)) +
      act2 W t fun k => x (.inr k) := by
  funext k; simp [arithmeticAction_apply, Fintype.sum_sum_type]
theorem arithmeticAction_fromBlocks [Fintype ι] [Fintype ι'] (a : Matrix κ ι R) (b : Matrix κ ι' R)
    (c : Matrix κ' ι R)
    (d : Matrix κ' ι' R) (x : ι ⊕ ι' → W) : act2 W (Matrix.fromBlocks a b c d) x =
      Sum.elim (act2 W a (fun i => x (.inl i)) + act2 W b fun k => x (.inr k))
        (act2 W c (fun i => x (.inl i)) + act2 W d fun k => x (.inr k)) := by
  funext k; cases k <;> simp [arithmeticAction_apply, Fintype.sum_sum_type]
theorem arithmeticAction_submatrix [Fintype ι] [Fintype ι'] (t : Matrix κ ι R) (f : κ' → κ) (e : ι' ≃ ι)
    (x : ι' → W) :
    act2 W (t.submatrix f e) x = act2 W t (x ∘ e.symm) ∘ f := by
  funext k
  exact Fintype.sum_equiv e _ _ fun i => by simp
open Classical in
def selectionMatrix (R : Type) [CommRing R] (f : κ → ι) : Matrix κ ι R := fun k i => if i = f k then 1 else 0
@[simp] theorem arithmeticAction_selection [Fintype ι] (f : κ → ι) : act2 W (selectionMatrix R f) = LinearMap.funLeft R W f := by
  ext x k
  simp [arithmeticAction_apply, selectionMatrix]
  exact (Finset.sum_eq_single (f k) (fun i _ h => if_neg h) (by simp)).trans (if_pos rfl)
theorem arithmeticAction_selection_apply [Fintype ι] (f : κ → ι) (x : ι → W) : act2 W (selectionMatrix R f) x = x ∘ f := by
  rw [arithmeticAction_selection]; rfl
theorem selection_mul_selection [Fintype κ] (g : μ → κ) (f : κ → ι) : selectionMatrix R g * selectionMatrix R f = selectionMatrix R (f ∘ g) := by
  ext k i
  simp only [selectionMatrix, Matrix.mul_apply, ite_mul, one_mul, zero_mul]
  exact (Finset.sum_eq_single (g k) (fun j _ h => if_neg h) (by simp)).trans (if_pos rfl)
theorem selection_id [DecidableEq ι] : selectionMatrix R (id : ι → ι) = 1 := by
  ext i j
  by_cases h : i = j
  · subst h; simp [selectionMatrix]
  · simp [selectionMatrix, Matrix.one_apply, h, Ne.symm h]
theorem selection_map {S : Type} [CommRing S] (φ : R →+* S) (f : κ → ι) : (selectionMatrix R f).map φ = selectionMatrix S f := by
  ext k i; by_cases h : i = f k <;> simp [selectionMatrix, h]
theorem mem_sumSubmodule {A : Submodule R (ι → W)} {B : Submodule R (κ → W)} {x : ι ⊕ κ → W} :
    x ∈ blockSum A B ↔ (fun i => x (.inl i)) ∈ A ∧ (fun k => x (.inr k)) ∈ B := Iff.rfl
end Calculus

end AuxiliaryTheory
