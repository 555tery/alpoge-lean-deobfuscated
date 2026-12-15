/- Reading edition
Uses polynomial shifts and evaluations at distinct projective points to bound graded
dimensions and derive convergence of fiber dimensions under a linear growth estimate.
-/

module

public import P.Auxiliary.G.GradedSaturationAndSymmetricPowers

@[expose] public section

open Filter hiding map comap map_mono comap_mono comap_comap map_map
open Topology Polynomial
open scoped BigOperators
noncomputable section
namespace AuxiliaryTheory
namespace LocalModels
namespace GradedSaturation
open SubmoduleModel.Sub FiniteRankModel PolynomialTruncation
variable {K : Type} [Field K] {M : FiniteRankModel.{0} K}

theorem evalRow_mul_shiftMatrix (p : K × K) (α β : K) (e : ℕ) :
    evalRow p (e + 1) * shiftMatrix α β e = (α * p.1 + β * p.2) • evalRow p e := by
  ext u j
  have h₁ : e + 1 - 1 - (j + 1) = e - 1 - j := by omega
  have h₂ : e + 1 - 1 - j = e - 1 - j + 1 := by omega
  simp only [mul_shiftMatrix_apply, evalRow, Fin.val_succ, Fin.val_castSucc, h₁, h₂, Matrix.smul_apply, smul_eq_mul]
  ring

theorem evalRow_smul (c : K) (p : K × K) (e : ℕ) : evalRow (c • p) e = c ^ (e - 1) • evalRow p e := by
  ext u j
  have : c ^ (e - 1) = c ^ (j : ℕ) * c ^ (e - 1 - j) := by
    rw [← pow_add]
    congr 1
    omega
  simp only [evalRow, Prod.smul_fst, Prod.smul_snd, smul_eq_mul, Matrix.smul_apply, mul_pow, this]
  ring

theorem comap_shiftMatrix_bot {α β : K} (h : (α, β) ≠ 0) (e : ℕ) : comap2 (shiftMatrix α β e) (⊥ : M.Sub _) = ⊥ := by
  obtain ⟨s, hs⟩ := exists_leftInverse_shiftMatrix
    ((Semifield.isCoprime_iff (m := α) (n := β)).2 (by simpa [imp_iff_not_or] using h)) e
  exact comap_bot_of_leftInverse hs

theorem perp_pair_ne_zero {p : K × K} (hp : p ≠ 0) : (p.2, -p.1) ≠ 0 := fun h =>
  hp (Prod.ext (neg_eq_zero.1 (congrArg Prod.snd h)) (congrArg Prod.fst h))

theorem dim_eq_eval_add_comap_shift {p : K × K} (hp : p ≠ 0) {e : ℕ} (A : M.Sub (Fin (e + 1))) :
    size2 A = size2 (M := M) (A.map (evalRow p (e + 1))) + size2 (M := M) (A.comap2 (shiftMatrix p.2 (-p.1) e)) :=
  dim_eq_map_add_comap_of_exact (comap_shiftMatrix_bot (perp_pair_ne_zero hp) e) (comap_evalRow_bot_eq_map_shiftMatrix hp e) A

theorem map_eval_comap_shift_le {p : K × K} {α β : K} (h : α * p.1 + β * p.2 ≠ 0) {e : ℕ} (A : M.Sub (Fin (e + 1))) :
    (A.comap2 (shiftMatrix α β e)).map (evalRow p e) ≤ A.map (evalRow p (e + 1)) := by
  rw [← map_smul_of_isUnit h.isUnit, ← evalRow_mul_shiftMatrix, ← SubmoduleModel.Sub.map_map2]
  exact map_mono2 _ (map_comap_le2 _ A)

theorem monotone_eval_image {a : StructuralData M} (h : a.IsShiftStable) {p : K × K} (hp : p ≠ 0) : Monotone fun e =>
    (a e).map (evalRow p e) := by
  obtain ⟨α, β, hl⟩ : ∃ α β, α * p.1 + β * p.2 ≠ 0 := by
    by_cases h₁ : p.1 = 0
    · exact ⟨0, 1, by simpa using fun h₂ => hp (Prod.ext h₁ h₂)⟩
    · exact ⟨1, 0, by simpa⟩
  exact monotone_nat_of_le_succ fun e => (map_mono2 _ (map_le_iff_le_comap2.1 (h α β e))).trans (map_eval_comap_shift_le hl _)

theorem pointToModel_det_ne_zero {s s' : OnePoint K} (h : s' ≠ s) : (point2 s).2 * (point2 s').1 + -(point2 s).1 * (point2 s').2 ≠ 0 := by
  induction s using OnePoint.rec <;> induction s' using OnePoint.rec
  · exact absurd rfl h
  · simp [point2]
  · simp [point2]
  · simpa [point2, add_neg_eq_zero] using h

theorem eventually_linearForm_ne_zero {α β : K} (h : (α, β) ≠ 0) :
    ∀ᶠ s : OnePoint K in cofinite, α * (point2 s).1 + β * (point2 s).2 ≠ 0 := by
  obtain ⟨s₀, c, hc, e⟩ := exists_point_of_nested_bound (p := (-β, α)) fun h' =>
    h (Prod.ext (congrArg Prod.snd h') (neg_eq_zero.1 (congrArg Prod.fst h')))
  have hα : α = c * (point2 s₀).2 := congrArg Prod.snd e
  have hβ : β = c * -(point2 s₀).1 := by rw [mul_neg, ← neg_eq_iff_eq_neg]; exact congrArg Prod.fst e
  filter_upwards [eventually_cofinite_ne s₀] with s hs
  rw [hα, hβ, mul_assoc, mul_assoc, ← mul_add]
  exact mul_ne_zero hc (pointToModel_det_ne_zero hs)

theorem IsLinearProduct.eventually_map_eval_comap_mult_le {q : K[X]} {m : ℕ} (h : IsLinearProduct q m) (e : ℕ) :
    ∀ᶠ s : OnePoint K in cofinite, ∀ A : M.Sub (Fin (e + m)),
      (A.comap2 (multMatrix q e (e + m))).map (evalRow (point2 s) e) ≤ A.map (evalRow (point2 s) (e + m)) := by
  induction h with
  | one => exact .of_forall fun s A => by rw [show multMatrix (1 : K[X]) e (e + 0) = 1 from mulMatrix_one e]; simp
  | @cons α β h₀ q m hq ih =>
    filter_upwards [ih, eventually_linearForm_ne_zero h₀] with s hs hl A
    rw [← mulMatrix_mul_mulMatrix _ (e' := e + m) (by have := hq.natDegree_le2; omega), ← comap_comap2]
    refine (hs _).trans ?_
    have := map_eval_comap_shift_le hl (e := e + m) A
    rwa [shiftMatrix_eq_multMatrix] at this

theorem exists_poly_dim_le_sum_eval_add (T : Finset (OnePoint K)) : ∃ q, IsLinearProduct q T.card ∧ ∀ e e', e' = e + T.card →
    ∀ A : M.Sub (Fin e'), size2 A ≤ ∑ s ∈ T, size2 (M := M) (A.map (evalRow (point2 s) e')) +
      size2 (M := M) (A.comap2 (multMatrix q e e')) := by
  classical
  induction T using Finset.induction_on with
  | empty => exact ⟨1, .one, by rintro e _ rfl A; simp [mulMatrix_one]⟩
  | insert s T hs ih =>
    obtain ⟨q, hq, ih⟩ := ih
    rw [Finset.card_insert_of_notMem hs]
    refine ⟨_, hq.cons (perp_pair_ne_zero (pointToModel_ne_zero s)), ?_⟩
    intro e e' he A
    obtain rfl : e' = e + T.card + 1 := he
    have h₁ := dim_eq_eval_add_comap_shift (pointToModel_ne_zero s) (e := e + T.card) A
    have h₂ := ih e _ rfl (comap2 (shiftMatrix (point2 s).2 (-(point2 s).1) (e + T.card)) A)
    have h₃ := Finset.sum_le_sum fun s' (hs' : s' ∈ T) =>
      dim_mono (map_eval_comap_shift_le (pointToModel_det_ne_zero (ne_of_mem_of_not_mem hs' hs)) (e := e + T.card) A)
    rw [comap_comap2, shiftMatrix_eq_multMatrix, mulMatrix_mul_mulMatrix _ (by have := hq.natDegree_le2; omega),
        ← shiftMatrix_eq_multMatrix] at h₂
    rw [Finset.sum_insert hs]
    linarith

theorem dim_fin_zero (A : M.Sub (Fin 0)) : size2 A = 0 := by rw [eq_of_isEmpty A ⊥, dim_bot]

theorem dim_le_sum_eval (T : Finset (OnePoint K)) (A : M.Sub (Fin T.card)) :
    size2 A ≤ ∑ s ∈ T, size2 (M := M) (A.map (evalRow (point2 s) T.card)) := by
  obtain ⟨q, -, h⟩ := exists_poly_dim_le_sum_eval_add (M := M) T
  simpa only [dim_fin_zero, add_zero] using h 0 _ (zero_add _).symm A

theorem dim_le_of_eventually_eval_le [Infinite K] {e : ℕ} {A : M.Sub (Fin e)} {ρ : ℝ}
    (h : ∀ᶠ s : OnePoint K in cofinite, size2 (M := M) (A.map (evalRow (point2 s) e)) ≤ ρ) : size2 A ≤ e * ρ := by
  have : Infinite (OnePoint K) := .of_injective _ OnePoint.coe_injective
  obtain ⟨T, hT, rfl⟩ := (Set.infinite_of_finite_compl h).exists_subset_card_eq e
  refine (dim_le_sum_eval T A).trans ?_
  simpa using Finset.sum_le_card_nsmul T _ ρ fun s hs => hT hs

theorem dim_saturation_le_mul [Infinite K] {a : StructuralData M} (h : a.IsShiftStable) {ρ : ℝ}
    (homogeneousEvaluation : ∀ s e, size2 (M := M) ((a e).map (evalRow (point2 s) e)) ≤ ρ) (e : ℕ) : size2 (a.saturation2 e) ≤ e * ρ := by
  rw [saturation_eq_iSup_comap]
  refine dim_iSup_le_of_directed (directed_saturation_terms h e) fun x => dim_le_of_eventually_eval_le ?_
  filter_upwards [x.2.eventually_map_eval_comap_mult_le (M := M) e] with s hs
  exact (dim_mono (hs _)).trans (homogeneousEvaluation s _)

theorem tendsto_zero_of_finset_sum_le {ι : Type} {f : ι → ℝ} {c : ℝ} (h₀ : ∀ i, 0 ≤ f i)
    (h : ∀ T : Finset ι, ∑ i ∈ T, f i ≤ c) : Tendsto f cofinite (𝓝 0) :=
  (summable_of_sum_le h₀ h).tendsto_cofinite_zero

theorem tendsto_dim_genericFiber_of_growth {a : StructuralData M} (h : a.IsShiftStable) {ρ C : ℝ}
    (homogeneousEvaluation : ∀ s e, size2 (M := M) ((a e).map (evalRow (point2 s) e)) ≤ ρ) (hlg : ∀ e : ℕ, e * ρ - C ≤ size2 (a e)) :
    Tendsto (fun s => size2 (M := M) (⨆ e, (a e).map (evalRow (point2 s) e))) cofinite (𝓝 ρ) := by
  have := tendsto_zero_of_finset_sum_le (f := fun s => ρ - size2 (M := M) (⨆ e, (a e).map (evalRow (point2 s) e))) (c := C)
    (fun s => sub_nonneg.2 (dim_iSup_le_of_directed (monotone_eval_image h (pointToModel_ne_zero s)).directed_le
        (homogeneousEvaluation s))) fun T => by
      have h₁ := (hlg _).trans (dim_le_sum_eval T (a _))
      have h₂ := Finset.sum_le_sum fun s (_ : s ∈ T) =>
        dim_mono (le_iSup (α := M.Sub Unit) (fun e => (a e).map (evalRow (point2 s) e)) T.card)
      rw [Finset.sum_sub_distrib, Finset.sum_const, nsmul_eq_mul]
      linarith
  simpa using this.const_sub ρ

end GradedSaturation
end LocalModels
end AuxiliaryTheory
