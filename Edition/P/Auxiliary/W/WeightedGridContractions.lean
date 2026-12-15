/- Reading edition
Defines grid assignments and weighted contractions, proves expansion, absolute value, and
divisibility formulas, and identifies contractions of tensor powers of grid families.
-/

module

public import P.Auxiliary.G.GridBoundaryTensorPowerConstruction
public import P.Auxiliary.O.OrderedTensorProbabilityBounds

@[expose] public section

open Finset
noncomputable section
namespace AuxiliaryTheory.PlanarValuation.PrefixMass
set_option linter.unusedSectionVars false
variable {V A : Type} {Ξ : V → Type} [Fintype V] [DecidableEq V] [Fintype A] {m : ℕ}
  (r : (V → Fin m) → A → ∀ v, Ξ v) (θ : (V → Fin m) → A → ℚ)

def gridAssignment (z : (V → Fin m) → A) (x : ∀ s : GridBoundary V m, Ξ s.1.2) (t : V → Fin (m + 1)) (v : V) : Ξ v :=
  if h : ∃ q : V → Fin m, gridEmbedding q v = t then r h.choose (z h.choose) v else x ⟨(t, v), h⟩

def gridContraction (G : (V → Fin (m + 1)) → (∀ v, Ξ v) → ℚ) (x : ∀ s : GridBoundary V m, Ξ s.1.2) : ℚ :=
  ∑ z : (V → Fin m) → A, (∏ q, θ q (z q)) * ∏ t, G t (gridAssignment r z x t)

theorem gridAssignment_embedding (z : (V → Fin m) → A) (x : ∀ s : GridBoundary V m, Ξ s.1.2) (q : V → Fin m) (v : V) :
    gridAssignment r z x (gridEmbedding q v) v = r q (z q) v := by
  have h : ∃ q' : V → Fin m, gridEmbedding q' v = gridEmbedding q v := ⟨q, rfl⟩
  rw [gridAssignment, dite_eq_left h, grid_embedding_injective v h.choose_spec]

theorem gridAssignment_boundary (z : (V → Fin m) → A) (x : ∀ s : GridBoundary V m, Ξ s.1.2) (s : GridBoundary V m) :
    gridAssignment r z x s.1.1 s.1.2 = x s :=
  dite_eq_right s.2

theorem gridAssignment_update_of_ne (z : (V → Fin m) → A) (x : ∀ s : GridBoundary V m, Ξ s.1.2) {q : V → Fin m} (a : A)
    {t : V → Fin (m + 1)} {v : V} (h : gridEmbedding q v ≠ t) :
    gridAssignment r (Function.update z q a) x t v = gridAssignment r z x t v := by
  by_cases ht : ∃ q' : V → Fin m, gridEmbedding q' v = t
  · obtain ⟨q', rfl⟩ := ht
    rw [gridAssignment_embedding, gridAssignment_embedding, Function.update_of_ne fun e => h (by rw [e])]
  · rw [gridAssignment, gridAssignment, dite_eq_right ht, dite_eq_right ht]

theorem gridContraction_sum_expansion {ι : Type} [Fintype ι] (G : ι → (∀ v, Ξ v) → ℚ) :
    gridContraction r θ (fun _ => ∑ k, G k) = ∑ c : (V → Fin (m + 1)) → ι, gridContraction r θ fun t => G (c t) := by
  funext x
  simp only [gridContraction, Finset.sum_apply, Fintype.prod_sum, mul_sum]
  exact sum_comm

theorem factor_ne_zero_of_contraction_ne_zero {G : (V → Fin (m + 1)) → (∀ v, Ξ v) →
    ℚ} (h : gridContraction r θ G ≠ 0) (t : V → Fin (m + 1)) :
    G t ≠ 0 := fun e => h <| funext fun x => sum_eq_zero fun z _ => by
  rw [prod_eq_zero (mem_univ t) (congrFun e _), mul_zero]

variable {θ}

theorem abs_gridContraction_le_sum_prod (hθ : ∀ q a, θ q a = 0 ∨ θ q a = 1) (G : (V → Fin (m + 1)) → (∀ v, Ξ v) → ℚ)
    (x : ∀ s : GridBoundary V m, Ξ s.1.2) :
    |(gridContraction r θ G x : ℝ)| ≤ ∑ z : (V → Fin m) → A, ∏ t, |(G t (gridAssignment r z x t) : ℝ)| := by
  rw [gridContraction, Rat.cast_sum]
  refine (abs_sum_le_sum_abs ..).trans (sum_le_sum fun z _ => ?_)
  rw [Rat.cast_mul, abs_mul, Rat.cast_prod, Rat.cast_prod, abs_prod, abs_prod]
  refine mul_le_of_le_one_left (prod_nonneg fun _ _ => abs_nonneg _)
    (prod_le_one₀ (fun _ _ => abs_nonneg _) fun q _ => ?_)
  rcases hθ q (z q) with e | e <;> simp [e]

theorem gridContraction_int_multiple (hθ : ∀ q a, θ q a = 0 ∨ θ q a = 1) {G : (V → Fin (m + 1)) → (∀ v, Ξ v) → ℚ} {N : ℕ}
    {e : (V → Fin (m + 1)) → ℕ} (hG : ∀ t w, ∃ n : ℤ, G t w = N ^ e t * n) (x : ∀ s : GridBoundary V m, Ξ s.1.2) :
    ∃ n : ℤ, gridContraction r θ G x = N ^ (∑ t, e t) * n := by
  choose n hn using hG
  have hThetaIntegral (q a) : ∃ k : ℤ, θ q a = k := by
    rcases hθ q a with e | e
    exacts [⟨0, by simp [e]⟩, ⟨1, by simp [e]⟩]
  choose k hk using hThetaIntegral
  refine ⟨∑ z : (V → Fin m) → A, (∏ q, k q (z q)) * ∏ t, n t (gridAssignment r z x t), ?_⟩
  simp only [gridContraction, hn, hk, prod_mul_distrib, prod_pow_eq_pow_sum, Int.cast_sum, Int.cast_mul, Int.cast_prod, mul_sum,
    mul_left_comm]

variable {Input2 Wo : V → Type} [∀ v, Fintype (Input2 v)] [∀ v, Fintype (Wo v)] {R ν : ℕ} (T : (∀ v, Input2 v × Wo v) → ℚ)
  (u : (V → Fin m) → (Fin ν → (∀ v, Input2 v) × Fin R) → Fin ν → ∀ v, Wo v)
  (θ : (V → Fin m) → (Fin ν → (∀ v, Input2 v) × Fin R) → ℚ)

theorem weightedContraction_eq_grid : ((gridFamily T m R).scale2 ν).weightedContraction u θ =
    gridContraction (Ξ := fun v => Fin ν → Input2 v × Wo v) (fun q a v i => ((a i).1 v, u q a i v)) θ fun _ => scale2 ν T := by
  funext x
  refine sum_congr rfl fun z _ => congrArg _ (prod_comm.trans (prod_congr rfl fun t _ => prod_congr rfl fun i _ => ?_))
  refine congrArg T (funext fun v => ?_)
  unfold gridAssignment
  split_ifs <;> rfl

theorem weightedContraction_eq_grid_split (x) : ((gridFamily T m R).scale2 ν).weightedContraction u θ x =
    gridContraction (Ξ := fun v => (Fin ν → Input2 v) × (Fin ν → Wo v)) (fun q a v => (fun i => (a i).1 v, fun i => u q a i v)) θ
      (fun _ => pairedTensorPow ν T) fun s => (fun i => (x s i).1, fun i => (x s i).2) := by
  refine sum_congr rfl fun z _ => congrArg _ (prod_comm.trans (prod_congr rfl fun t _ => prod_congr rfl fun i _ => ?_))
  refine congrArg T (funext fun v => ?_)
  unfold gridAssignment
  split_ifs <;> rfl

end AuxiliaryTheory.PlanarValuation.PrefixMass
