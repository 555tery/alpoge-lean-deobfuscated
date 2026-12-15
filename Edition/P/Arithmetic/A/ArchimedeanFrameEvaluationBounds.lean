/- Reading edition
Defines a supremum over finitely many complex embeddings and derives arithmetic
inequalities and coefficient bounds for frame traces and characteristic polynomials.
-/

module
public import P.Arithmetic.C.ComplexEmbeddingsOverTranscendental
public import P.Arithmetic.T.TranscendentalInterpolationNodes

@[expose] public section

noncomputable section

open Polynomial IntermediateField Module NumberField IsDedekindDomain
open scoped Polynomial.Bivariate

namespace ArithmeticCore.FrobeniusProjectiveFiltration

namespace Frame

variable {F K : Type} [Field F] [NumberField F] [Field K] [Algebra F K] {η : Frame F K}
  {v : InfinitePlace F} {B : ℕ}

variable (η v B) in
def boundedBranchEmbeddings : Set (K →+* ℂ) := ⋃ j ∈ Set.Iic B, η.embeddingFibre v.embedding (scaledLiouvilleFraction j)

variable (η v B) in
def matrixHeight (u : K) : ℝ := ⨆ φ : η.boundedBranchEmbeddings v B, ‖φ.1 u‖

omit [NumberField F] in
private theorem embedding_spec_of_mem_points {φ : K →+* ℂ} (hφ : φ ∈ η.boundedBranchEmbeddings v B) :
    φ.comp (algebraMap F K) = v.embedding ∧ ∃ j ≤ B, φ η.T = scaledLiouvilleFraction j := by
  obtain ⟨j, hj, h⟩ := Set.mem_iUnion₂.mp hφ
  exact ⟨h.1, j, hj, h.2⟩

omit [NumberField F] in
private theorem norm_map_base_of_mem_points {φ : K →+* ℂ} (hφ : φ ∈ η.boundedBranchEmbeddings v B) (c : F) :
    ‖φ (algebraMap F K c)‖ = v c := by
  rw [← RingHom.comp_apply, (embedding_spec_of_mem_points hφ).1, InfinitePlace.norm_embedding_eq]

omit [NumberField F] in
private theorem fiber_subset_points {j : ℕ} (hj : j ≤ B) : η.embeddingFibre v.embedding
    (scaledLiouvilleFraction j) ⊆ η.boundedBranchEmbeddings v B :=
  fun _ h ↦ Set.mem_iUnion₂.mpr ⟨j, Set.mem_Iic.mpr hj, h⟩

omit [NumberField F] in
private theorem map_aeval_eq_eval_map2 {φ : K →+* ℂ} (hφ : φ.comp (algebraMap F K) = v.embedding) {τ : ℂ} (hT : φ η.T = τ)
    (Q : F[X]) : φ (aeval η.T Q) = (Q.map v.embedding).eval τ := by
  rw [aeval_def, hom_eval₂, hφ, hT, eval_map]

omit [NumberField F] in
private theorem norm_coeff_map_embedding (Q : F[X]) (i : ℕ) : ‖(Q.map v.embedding).coeff i‖ = v (Q.coeff i) := by
  rw [coeff_map, InfinitePlace.norm_embedding_eq]

theorem bounded_branch_embeddings_finite : (η.boundedBranchEmbeddings v B).Finite := by
  refine (Set.finite_Iic B).biUnion fun j _ ↦ ?_
  obtain ⟨φ, hφ, -⟩ := exists_embeddings_trace_charpoly η v.embedding (transcendental_node j)
  exact hφ ▸ Set.finite_range φ

theorem points_nonempty : (η.boundedBranchEmbeddings v B).Nonempty := by
  obtain ⟨φ, hφ, -⟩ := exists_embeddings_trace_charpoly η v.embedding (transcendental_node 0)
  have : Nonempty (Fin η.degree3) := ⟨⟨0, η.degree_pos5⟩⟩
  exact ((Set.range_nonempty φ).mono hφ.le).mono (fiber_subset_points (Nat.zero_le B))

theorem norm_le_matrixHeight {φ : K →+* ℂ} (hφ : φ ∈ η.boundedBranchEmbeddings v B) (u : K) : ‖φ u‖ ≤ η.matrixHeight v B u := by
  have := (bounded_branch_embeddings_finite (η := η) (v := v) (B := B)).to_subtype
  exact le_ciSup (f := fun φ : η.boundedBranchEmbeddings v B ↦ ‖φ.1 u‖) (Finite.bddAbove_range _) ⟨φ, hφ⟩

theorem exists_norm_eq_matrixHeight (u : K) : ∃ φ ∈ η.boundedBranchEmbeddings v B, η.matrixHeight v B u = ‖φ u‖ := by
  have := (bounded_branch_embeddings_finite (η := η) (v := v) (B := B)).to_subtype
  have := (points_nonempty (η := η) (v := v) (B := B)).to_subtype
  obtain ⟨φ, hφ⟩ := exists_eq_ciSup_of_finite (f := fun φ : η.boundedBranchEmbeddings v B ↦ ‖φ.1 u‖)
  exact ⟨φ.1, φ.2, hφ.symm⟩

theorem matrixHeight_nonneg (u : K) : 0 ≤ η.matrixHeight v B u := by
  obtain ⟨φ, -, h⟩ := η.exists_norm_eq_matrixHeight (v := v) (B := B) u
  exact h ▸ norm_nonneg _

theorem matrixHeight_add_le (u w : K) : η.matrixHeight v B (u + w) ≤ η.matrixHeight v B u + η.matrixHeight v B w := by
  obtain ⟨φ, hφ, h⟩ := η.exists_norm_eq_matrixHeight (v := v) (B := B) (u + w)
  rw [h, map_add]
  exact (norm_add_le _ _).trans (add_le_add (norm_le_matrixHeight hφ u) (norm_le_matrixHeight hφ w))

omit [NumberField F] in
theorem matrixHeight_smul (c : F) (u : K) : η.matrixHeight v B (c • u) = v c * η.matrixHeight v B u := by
  have h : ∀ φ : η.boundedBranchEmbeddings v B, ‖φ.1 (c • u)‖ = v c * ‖φ.1 u‖ := fun φ ↦ by
    rw [Algebra.smul_def, map_mul, norm_mul, norm_map_base_of_mem_points φ.2]
  simp only [matrixHeight, h]
  exact (Real.mul_iSup_of_nonneg (apply_nonneg v c) _).symm

theorem matrixHeight_mul_le (u w : K) : η.matrixHeight v B (u * w) ≤ η.matrixHeight v B u * η.matrixHeight v B w := by
  obtain ⟨φ, hφ, h⟩ := η.exists_norm_eq_matrixHeight (v := v) (B := B) (u * w)
  rw [h, map_mul, norm_mul]
  exact mul_le_mul (norm_le_matrixHeight hφ u) (norm_le_matrixHeight hφ w) (norm_nonneg _) (matrixHeight_nonneg u)

theorem matrixHeight_prod_le {ι : Type*} (s : Finset ι) (u : ι → K) :
    η.matrixHeight v B (∏ i ∈ s, u i) ≤ ∏ i ∈ s, η.matrixHeight v B (u i) := by
  classical
  induction s using Finset.induction_on with
  | empty =>
    obtain ⟨φ, -, h⟩ := η.exists_norm_eq_matrixHeight (v := v) (B := B) 1
    simp [h]
  | insert a s ha ih =>
    rw [Finset.prod_insert ha, Finset.prod_insert ha]
    exact (matrixHeight_mul_le _ _).trans (mul_le_mul_of_nonneg_left ih (matrixHeight_nonneg _))

theorem matrixHeight_pow (u : K) (j : ℕ) : η.matrixHeight v B (u ^ j) = η.matrixHeight v B u ^ j := by
  refine le_antisymm ?_ ?_
  · obtain ⟨φ, hφ, h⟩ := η.exists_norm_eq_matrixHeight (v := v) (B := B) (u ^ j)
    rw [h, map_pow, norm_pow]
    exact pow_le_pow_left₀ (norm_nonneg _) (norm_le_matrixHeight hφ u) j
  · obtain ⟨φ, hφ, h⟩ := η.exists_norm_eq_matrixHeight (v := v) (B := B) u
    rw [h, ← norm_pow, ← map_pow]
    exact norm_le_matrixHeight hφ _

theorem matrixHeight_aeval_le {D : ℕ} {Q : F[X]} (hQ : Q.natDegree ≤ D) {M : ℝ} (h : ∀ i, v (Q.coeff i) ≤ M) :
    η.matrixHeight v B (aeval η.T Q) ≤ (D + 1) * M := by
  obtain ⟨φ, hφ, he⟩ := η.exists_norm_eq_matrixHeight (v := v) (B := B) (aeval η.T Q)
  obtain ⟨hσ, j, -, hT⟩ := embedding_spec_of_mem_points hφ
  rw [he, map_aeval_eq_eval_map2 hσ hT]
  exact norm_eval_le_of_coeff_bound3 ((natDegree_map_le).trans hQ) (fun i ↦ (norm_coeff_map_embedding Q i).trans_le (h i)) j

theorem HasPoleBound2.trace_coeff_place_le {u : K} (hu : η.HasPoleBound2 B u) (i : ℕ) :
    v ((η.tracePoly u).coeff i) ≤ lagrangeCoeffConstant B * η.degree3 * η.matrixHeight v B u := by
  rw [mul_assoc, ← norm_coeff_map_embedding]
  refine norm_coeff_le_of_eval_bound ((natDegree_map_le).trans hu.tracePoly_natDegree_le) (fun j hj ↦ ?_) i
  obtain ⟨φ, hφ, he⟩ := exists_embeddings_trace_charpoly η v.embedding (transcendental_node j)
  rw [eval_map, (he u hu.1).1]
  refine (norm_sum_le _ _).trans ?_
  calc ∑ a, ‖φ a u‖ ≤ ∑ _a : Fin η.degree3, η.matrixHeight v B u :=
        Finset.sum_le_sum fun a _ ↦ norm_le_matrixHeight (fiber_subset_points hj (hφ ▸ Set.mem_range_self a)) u
    _ = η.degree3 * η.matrixHeight v B u := by simp

theorem HasPoleBound2.charpoly_coeff_place_le {D : ℕ} {u : K} (hu : η.HasPoleBound2 D u) (hD : η.degree3 * D ≤ B) (i j : ℕ) :
    v (((η.charPoly u).coeff j).coeff i) ≤
      lagrangeCoeffConstant B * 2 ^ η.degree3 * max 1 (η.matrixHeight v B u) ^ η.degree3 := by
  rw [mul_assoc, ← norm_coeff_map_embedding]
  have hdeg : (((η.charPoly u).coeff j).map v.embedding).natDegree ≤ B :=
    (natDegree_map_le).trans ((hu.natDegree_charPoly_coeff_le j).trans
      ((Nat.mul_le_mul_right D (Nat.sub_le _ _)).trans hD))
  refine norm_coeff_le_of_eval_bound hdeg (fun k hk ↦ ?_) i
  obtain ⟨φ, hφ, he⟩ := exists_embeddings_trace_charpoly η v.embedding (transcendental_node k)
  have hc := congrArg (fun P ↦ P.coeff j) (he u hu.1).2
  simp only [coeff_map, coe_eval₂RingHom] at hc
  rw [eval_map, hc]
  have hM : ∀ a, ‖φ a u‖ ≤ max 1 (η.matrixHeight v B u) := fun a ↦
    (norm_le_matrixHeight (fiber_subset_points hk (hφ ▸ Set.mem_range_self a)) u).trans (le_max_right _ _)
  refine (norm_coeff_prod_X_sub_C_le _ (zero_le_one.trans (le_max_left _ _)) hM j).trans ?_
  rw [Fintype.card_fin]
  exact mul_le_mul_of_nonneg_left (pow_le_pow_right₀ (le_max_left _ _) (Nat.sub_le _ _)) (by positivity)

end Frame

end ArithmeticCore.FrobeniusProjectiveFiltration
