/- Reading edition
Splits a tensor on sigma-typed inputs into a sum of single-component pieces, showing it is
nonzero only on inputs drawn from one component and that local application distributes
over components.
-/

module

public import P.Auxiliary.L.LocalKernelApplication

@[expose] public section

open Finset Filter Topology

namespace AuxiliaryTheory

set_option linter.unusedSectionVars false

variable {V V' : Type} {X Y Z : V → Type} [Fintype V] [DecidableEq V] [∀ v, Fintype (X v)] [∀ v, Fintype (Y v)]
  [∀ v, Fintype (Z v)]

def sigmaTensor {ι : Type} [Fintype ι] [DecidableEq ι] {X : ι → V → Type} (T : ∀ i, (∀ v, X i v) → ℚ)
    (z : ∀ v, Σ i, X i v) : ℚ :=
  ∑ i, if h : ∀ v, (z v).1 = i then T i fun v => h v ▸ (z v).2 else 0

variable {ι : Type} [Fintype ι] [DecidableEq ι] {W : ι → V → Type}

def sigmaComponent (T : ∀ i, (∀ v, W i v) → ℚ) (i : ι) (z : ∀ v, Σ i, W i v) : ℚ :=
  if h : ∀ v, (z v).1 = i then T i fun v => h v ▸ (z v).2 else 0

theorem sigmaTensor_eq_sum_components (T : ∀ i, (∀ v, W i v) → ℚ) : sigmaTensor T = ∑ i, sigmaComponent T i := by
  funext z
  simp only [sigmaTensor, sigmaComponent, Finset.sum_apply]

theorem sigmaComponent_mk (T : ∀ i, (∀ v, W i v) → ℚ) (i : ι) (x : ∀ v, W i v) :
    sigmaComponent T i (fun v => ⟨i, x v⟩) = T i x :=
  dite_eq_left fun _ => rfl

theorem fst_eq_of_sigmaComponent_ne_zero {T : ∀ i, (∀ v, W i v) → ℚ} {i : ι} {z : ∀ v, Σ i, W i v} (h :
    sigmaComponent T i z ≠ 0) (v : V) :
    (z v).1 = i := by
  by_contra hWitness
  exact h (dite_eq_right fun hCond => hWitness (hCond v))

theorem mem_range_of_sigmaComponent_ne_zero {T : ∀ i, (∀ v, W i v) → ℚ} {i : ι} {z : ∀ v, Σ i, W i v} (h : sigmaComponent T i z ≠ 0)
    (v : V) : z v ∈ Set.range (Sigma.mk (β := fun i => W i v) i) := by
  obtain rfl := fst_eq_of_sigmaComponent_ne_zero h v
  exact ⟨(z v).2, rfl⟩

theorem sigmaTensor_mk [Nonempty V] (T : ∀ i, (∀ v, W i v) → ℚ) (i : ι) (x : ∀ v, W i v) :
    sigmaTensor T (fun v => ⟨i, x v⟩) = T i x := by
  rw [sigmaTensor_eq_sum_components, Finset.sum_apply, Fintype.sum_eq_single i, sigmaComponent_mk]
  intro j hj
  by_contra hNonzero
  exact hj (fst_eq_of_sigmaComponent_ne_zero hNonzero (Classical.arbitrary V)).symm

theorem exists_mk_of_sigmaTensor_ne_zero {T : ∀ i, (∀ v, W i v) → ℚ} {z : ∀ v, Σ i, W i v} (h : sigmaTensor T z ≠ 0) :
    ∃ (i : ι) (x : ∀ v, W i v), z = fun v => ⟨i, x v⟩ := by
  rw [sigmaTensor_eq_sum_components, Finset.sum_apply] at h
  obtain ⟨i, -, hi⟩ := exists_ne_zero_of_sum_ne_zero h
  choose x hx using mem_range_of_sigmaComponent_ne_zero hi
  exact ⟨i, x, funext fun v => (hx v).symm⟩

theorem localApply_sigmaTensor [∀ i v, Fintype (W i v)] (A : ∀ v, X v → (Σ i, W i v) → ℚ) (T : ∀ i, (∀ v, W i v) → ℚ) :
    localApply A (sigmaTensor T) = ∑ i, localApply (fun v x y => A v x ⟨i, y⟩) (T i) := by
  classical
  rw [sigmaTensor_eq_sum_components, localApply_sum]
  refine sum_congr rfl fun i _ => ?_
  rw [localApply_reindex A (fun v => Sigma.mk (β := fun i => W i v) i) (fun _ => sigma_mk_injective)
    fun _ => mem_range_of_sigmaComponent_ne_zero]
  simp only [sigmaComponent_mk]

end AuxiliaryTheory
