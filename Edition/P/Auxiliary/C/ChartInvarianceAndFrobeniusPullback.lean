/- Reading edition
Uses triangular coordinate changes to prove chart invariance for proportional first rows
and decomposes the Frobenius pullback quantity into a sum over residue classes.
-/

module

public import P.Auxiliary.J.JetIntersectionDimensionRecurrences

@[expose] public section

open MeasureTheory Filter Topology Polynomial
open scoped NNReal ENNReal BigOperators
noncomputable section
namespace AuxiliaryTheory
open MetricCone CompleteCATZeroSpace
namespace LocalModels
variable {K : Type} [Field K] {M : FiniteRankModel.{0} K}
open SubmoduleModel SubmoduleModel.Sub

section ExcessPairs
variable {u : Matrix (Fin 2) (Fin 2) K}

private def truncMatrix (u : Matrix (Fin 2) (Fin 2) K) (q e : ℕ) : Matrix (Fin q) (Fin q) K := fun i j =>
  (linearForm u 0 ^ (j : ℕ) * linearForm u 1 ^ (e - 1 - j)).coeff i

private theorem coeff_linearForm_pow_mul (hu : u 0 1 = 0) (i j n : ℕ) : (linearForm u 0 ^ j * linearForm u 1 ^ n).coeff i =
    if j ≤ i then u 0 0 ^ j * (linearForm u 1 ^ n).coeff (i - j) else 0 := by
  rw [linearForm, hu, C_0, add_zero, mul_pow, ← C_pow, mul_assoc, coeff_C_mul, coeff_X_pow_mul', mul_ite, mul_zero]

private theorem trunc_mul_symPow (hu : u 0 1 = 0) {q e : ℕ} (h : q ≤ e) :
    trunc K q e * symPowMatrix u e = truncMatrix u q e * trunc K q e := by
  ext i j
  rw [Matrix.mul_apply, Matrix.mul_apply, Finset.sum_eq_single ⟨i, i.2.trans_le h⟩
    (fun k _ hk => by rw [trunc, ite_eq_right fun e' => hk (Fin.ext e'.symm), zero_mul]) (by simp)]
  by_cases hj : (j : ℕ) < q
  · rw [Finset.sum_eq_single ⟨j, hj⟩
      (fun k _ hk => by rw [trunc, ite_eq_right fun e' => hk (Fin.ext e'), mul_zero]) (by simp)]
    simp [trunc, symPowMatrix, truncMatrix]
  · rw [Finset.sum_eq_zero fun k _ => by
      rw [trunc, ite_eq_right fun e' : (k : ℕ) = j => hj (e' ▸ k.2), mul_zero]]
    rw [symPowMatrix, coeff_linearForm_pow_mul hu, ite_eq_right (by have := i.2; simp only; omega), mul_zero]

private theorem truncChange_det_ne_zero (hu : u 0 1 = 0) (hd : u.det ≠ 0) (q e : ℕ) : (truncMatrix u q e).det ≠ 0 := by
  rw [Matrix.det_fin_two, hu, zero_mul, sub_zero] at hd
  rw [Matrix.det_of_isLowerTriangular _ fun i j hij => by
    rw [truncMatrix, coeff_linearForm_pow_mul hu, ite_eq_right (not_le.2 (show (i : ℕ) < j from hij))]]
  refine Finset.prod_ne_zero_iff.2 fun i _ => ?_
  rw [truncMatrix, coeff_linearForm_pow_mul hu, ite_eq_left le_rfl, Nat.sub_self, coeff_zero_eq_eval_zero, eval_pow]
  simpa [linearForm] using ⟨fun h => absurd h (left_ne_zero_of_mul hd), fun h => absurd h (right_ne_zero_of_mul hd)⟩

private theorem map_truncChange_le_sigmaTensor (hu : u 0 1 = 0) (q e : ℕ) {X : ℕ → M.Sub Unit} (hX : Monotone X) :
    (productSub fun i : Fin q => X i).map (truncMatrix u q e) ≤ productSub fun i : Fin q => X i := by
  rintro _ ⟨x, hx, rfl⟩
  refine (mem_sigmaTensor_iff _ _).2 fun i => ?_
  have sum : (fun _ : Unit => act2 M.W (truncMatrix u q e) x i) = ∑ j, truncMatrix u q e i j • fun _ : Unit => x j := by
    funext _
    simp [arithmeticAction_apply]
  rw [sum]
  refine Submodule.sum_mem _ fun j _ => ?_
  by_cases hj : (j : ℕ) ≤ i
  · exact Submodule.smul_mem _ _ (hX hj ((mem_sigmaTensor_iff _ _).1 hx j))
  · rw [truncMatrix, coeff_linearForm_pow_mul hu, ite_eq_right hj, zero_smul]
    exact Submodule.zero_mem _

private theorem chartValue_mul_triangular_le (𝔟 : SaturatedFamily M) {g : Matrix (Fin 2) (Fin 2) K} (hg : g.det ≠ 0) (hu : u 0 1 = 0)
    (hd : u.det ≠ 0) (q : ℕ) {X : ℕ → M.Sub Unit} (hX : Monotone X) : 𝔟.jetIntersectionDim (u * g) q X ≤ 𝔟.jetIntersectionDim g q X := by
  have hg' : (u * g).det ≠ 0 := by rw [Matrix.det_mul]; exact mul_ne_zero hd hg
  have mono := 𝔟.monotone_jet_truncated_images hg' q
  rw [SaturatedFamily.jetIntersectionDim, inf_comm, SaturatedFamily.jets, CompleteValuedLattice.inf_iSup_directed mono.directed_le]
  refine (CompleteValuedLattice.isLUB_val_iSup (monotone_const.inf mono).directed_le).2 ?_
  rintro _ ⟨e, rfl⟩
  refine (ValuedLattice.val_mono (inf_le_inf_left _ (mono (le_max_left e q)))).trans ?_
  have ker : SubmoduleModel.Sub.comap2 (M := M.toSubmoduleModel) (truncMatrix u q (max e q)) ⊥ = ⊥ :=
    comap_bot_of_leftInverse (Matrix.nonsing_inv_mul _ (truncChange_det_ne_zero hu hd q _).isUnit)
  rw [FiniteRankModel.val_eq_dim, ← FiniteRankModel.dim_map_of_comap_bot ker, SaturatedFamily.jetIntersectionDim, inf_comm (𝔟.jets g q)]
  refine ValuedLattice.val_mono ((map_inf_le2 _ _ _).trans (inf_le_inf (map_truncChange_le_sigmaTensor hu q _ hX) ?_))
  refine le_iSup_of_le (max e q) ?_
  rw [Sub.map_map2, ← trunc_mul_symPow hu (le_max_right e q), ← Sub.map_map2, symPowMatrix_mul, ← Sub.comap_comap2]
  exact Sub.map_mono2 _ (map_comap_le2 _ _)

private theorem chartValue_le_of_row_smul (𝔟 : SaturatedFamily M) {g g' : Matrix (Fin 2) (Fin 2) K} (hg : g.det ≠ 0) (hg' : g'.det ≠ 0)
    {a : K} (h : g' 0 = a • g 0) (q : ℕ) {X : ℕ → M.Sub Unit} (hX : Monotone X) :
    𝔟.jetIntersectionDim g' q X ≤ 𝔟.jetIntersectionDim g q X := by
  have e : g' = g' * g⁻¹ * g := (Matrix.nonsing_inv_mul_cancel_right _ _ hg.isUnit).symm
  have hu : (g' * g⁻¹) 0 1 = 0 := by
    have := congrFun (congrFun (Matrix.mul_nonsing_inv g hg.isUnit) 0) 1
    rw [Matrix.mul_apply] at this ⊢
    simp only [h, Pi.smul_apply, smul_eq_mul, mul_assoc, ← Finset.mul_sum, this]
    simp
  have hd : (g' * g⁻¹).det ≠ 0 := fun h0 => hg' (by rw [e, Matrix.det_mul, h0, zero_mul])
  rw [e]
  exact chartValue_mul_triangular_le 𝔟 hg hu hd q hX

theorem SaturatedFamily.chartValue_eq_of_row_smul (𝔟 : SaturatedFamily M) {g g' : Matrix (Fin 2) (Fin 2) K} (hg :
    g.det ≠ 0) (hg' : g'.det ≠ 0)
    {a : K} (h : g' 0 = a • g 0) (q : ℕ) {X : ℕ → M.Sub Unit} (hX : Monotone X) :
    𝔟.jetIntersectionDim g' q X = 𝔟.jetIntersectionDim g q X := by
  have ha : a ≠ 0 := by
    rintro rfl
    exact hg' (Matrix.det_eq_zero_of_row_eq_zero 0 fun j => by rw [h, zero_smul, Pi.zero_apply])
  exact le_antisymm (chartValue_le_of_row_smul 𝔟 hg hg' h q hX)
    (chartValue_le_of_row_smul 𝔟 hg' hg (a := a⁻¹) (by rw [h, inv_smul_smul₀ ha]) q hX)
end ExcessPairs

theorem hom_app_sigmaTensor {N : FiniteRankModel.{0} K} (φ : M.toSubmoduleModel.Hom N.toSubmoduleModel) {J :
    Type} [Fintype J] (A : J → M.Sub Unit) :
    φ.app J (productSub A) = productSub (M := N) fun j => φ.app Unit (A j) := by
  simp only [productSub, ← Finset.inf_univ_eq_iInf, φ.app_finset_inf]
  exact congrArg _ (funext fun j => φ.comapComm _ _)

theorem SaturatedFamily.chartValue_map_of_preservesDim (𝔟 : SaturatedFamily M) {N : FiniteRankModel.{0} K} (φ :
    M.toSubmoduleModel.Hom N.toSubmoduleModel)
    (hφ : ∀ A : M.Sub Unit, FiniteRankModel.size2 (M := N) (φ.app Unit A) = FiniteRankModel.size2 A) (g :
        Matrix (Fin 2) (Fin 2) K) (q : ℕ)
    (X : ℕ → M.Sub Unit) : (𝔟.hom φ).jetIntersectionDim g q (fun i => φ.app Unit (X i)) = 𝔟.jetIntersectionDim g q X := by
  rw [SaturatedFamily.jetIntersectionDim, SaturatedFamily.jetIntersectionDim, 𝔟.jets_hom φ hφ,
      ← hom_app_sigmaTensor φ fun i : Fin q => X i, ← φ.app_inf, dim_app_eq φ hφ]

private theorem mul_add_residue_lt {p m : ℕ} (j : Fin m) (r : Fin p) : p * j + r < p * m :=
  (Nat.add_lt_add_left r.2 _).trans_le (Nat.mul_le_mul_left p j.2)

private theorem mem_pull_mul_iff {p m : ℕ} (a : StructuralData M) (x : Fin (p * m) → M.W) :
    x ∈ (a.pull p (p * m)).1 ↔ ∀ r : Fin p, (fun j : Fin m => x ⟨p * j + r, mul_add_residue_lt j r⟩) ∈ (a m).1 := by
  rw [StructuralData.pull, FiniteRankModel.mem_iInf_of_finite]
  refine forall_congr' fun r => ?_
  have count : (p * m + p - 1 - r) / p = m := by
    have := r.2
    rw [show p * m + p - 1 - r = p - 1 - r + p * m by omega, Nat.add_mul_div_left _ _ r.pos,
      Nat.div_eq_of_lt (by omega), zero_add]
  have cast : ∀ k (hk : k = m) (t : Matrix (Fin k) (Fin (p * m)) K),
      (∀ j i, t j i = if (i : ℕ) = p * j + r then 1 else 0) →
      (act2 M.W t x ∈ (a k).1 ↔ (fun j : Fin m => x ⟨p * j + r, mul_add_residue_lt j r⟩) ∈ (a m).1) := by
    rintro k rfl t ht
    rw [arithmeticAction_of_selection_entries (fun j => ⟨p * j + r, mul_add_residue_lt j r⟩) t (fun j => by simp [ht])
      fun j i hi => by rw [ht, ite_eq_right fun e => hi (Fin.ext e)]]
  exact cast _ count _ fun _ _ => rfl

theorem SaturatedFamily.chartValue_pull_eq_sum (𝔟 : SaturatedFamily M) (Λ : FrobeniusData K) (s : OnePoint K)
    (m : ℕ) (X : ℕ → M.Sub Unit) :
    (𝔟.pull Λ).jetIntersectionDim (chartMatrix s) (Λ.q * m) X =
      ∑ r : Fin Λ.q, 𝔟.jetIntersectionDim (chartMatrix (Λ.up 1 s)) m fun j => X (Λ.q * j + r) := by
  let e : Fin m × Fin Λ.q ≃ Fin (Λ.q * m) := finProdFinEquiv.trans (finCongr (mul_comm _ _))
  have he : ∀ j r, e (j, r) = ⟨Λ.q * j + r, mul_add_residue_lt j r⟩ := fun j r => Fin.ext (by simp [e, add_comm])
  simp only [SaturatedFamily.jetIntersectionDim]
  rw [← FiniteRankModel.dim_prod, ← FiniteRankModel.dim_comap_selection_matrix e, 𝔟.jets_pull_chart]
  congr 1
  refine ext2 fun x => ?_
  rw [mem_comap_reindex, Sub.mem_pi2]
  simp only [Sub.mem_inf2, mem_pull_mul_iff, mem_sigmaTensor_iff, Function.comp_apply, he, forall_and]
  refine and_congr_right fun _ => ⟨fun h r j => h ⟨_, mul_add_residue_lt j r⟩, fun h i => ?_⟩
  obtain ⟨⟨j, r⟩, rfl⟩ := e.surjective i
  rw [he]
  exact h r j

end LocalModels
end AuxiliaryTheory
