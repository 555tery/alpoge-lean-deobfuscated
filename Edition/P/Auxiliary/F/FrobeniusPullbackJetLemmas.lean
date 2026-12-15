/- Reading edition
Collects auxiliary facts for Frobenius pullbacks of graded jets, comparing integer steps
under scaling, evaluating representative matrices, and showing subsampled vectors of
pulled jets lie in original jets.
-/

module

public import P.Auxiliary.G.GradedJetSpaceInvariance

@[expose] public section

open Polynomial
open scoped NNReal ENNReal BigOperators
noncomputable section
namespace AuxiliaryTheory
open MetricCone CompleteCATZeroSpace SubmoduleModel SubmoduleModel.Sub
namespace LocalModels.OppositePair
variable {K : Type} [Field K] {M : FiniteRankModel.{0} K}

variable {g : Matrix (Fin 2) (Fin 2) K}

section Hom
variable {N : FiniteRankModel.{0} K} (φ : M.toSubmoduleModel.Hom N.toSubmoduleModel)

private theorem app_productSub {J : Type} [Fintype J] (A : J → M.Sub Unit) :
    φ.app J (productSub A) = productSub (M := N) fun j => φ.app Unit (A j) := by
  rw [productSub, productSub, ← Finset.inf_univ_eq_iInf, ← Finset.inf_univ_eq_iInf]
  exact (φ.app_finset_inf _ _).trans (congrArg _ (funext fun _ => φ.comapComm _ _))

private theorem app_iSup {J : Type} [Fintype J] (A : J → M.Sub Unit) :
    φ.app Unit (⨆ j, A j) = ⨆ j, (φ.app Unit (A j) : N.Sub Unit) := by
  rw [← Finset.sup_univ_eq_iSup, ← Finset.sup_univ_eq_iSup]
  exact φ.app_finset_sup _ _

theorem gradedJetSpace_map (hg : g.det ≠ 0) (𝔟 : SaturatedFamily M) (c : CellDecomposition M)
    (hφ : ∀ A : M.Sub Unit, FiniteRankModel.size2 (M := N) (φ.app Unit A) = FiniteRankModel.size2 A) (c' : CellDecomposition N)
    (hz : c'.z = FiniteRankModel.mapFiltration φ hφ c.z) (hz' : c'.z' = FiniteRankModel.mapFiltration φ hφ c.z') :
    (𝔟.hom φ).gradedJetSpace g c' = φ.app Unit (𝔟.gradedJetSpace g c) := by
  have step : ∀ a, c'.z.step a = φ.app Unit (c.z.step a) := fun a => by rw [hz]; rfl
  have hStepMap : ∀ a, c'.z'.step a = φ.app Unit (c.z'.step a) := fun a => by rw [hz']; rfl
  have int : IsIntegerStep c'.z c.R :=
    ⟨c'.int.1, by rw [step, c.int.2.1, φ.app_top], by rw [step, c.int.2.2, φ.app_bot]⟩
  rw [← gradedJetSpace_congr hg _ (c := c') (c' := ⟨c'.z, c'.z', c.R, c'.of_equiv2, int⟩) rfl rfl,
      SaturatedFamily.gradedJetSpace, SaturatedFamily.gradedJetSpace, app_iSup]
  simp only [SaturatedFamily.leadingCoefficientSpace, step, hStepMap, φ.app_inf, φ.app_sup, φ.mapComm, app_productSub, 𝔟.jets_hom φ hφ]
end Hom

private theorem intStep_smul_le {z : M.F} {R : ℕ} (hz : IsIntegerStep z R) {q : ℕ} (hq : 0 < q) {k a : ℤ}
    (h : q * (a - 1) < k) : intStep ((q : ℝ≥0) • z) k ≤ intStep z a := by
  have hq' : (0 : ℝ) < q := Nat.cast_pos.2 hq
  rw [intStep, Filtration2.smul_step_of_ne_zero (Nat.cast_ne_zero.2 hq.ne'), hz.1]
  refine intStep_antitone z (Int.lt_add_one_iff.1 (sub_lt_iff_lt_add.1 (Int.lt_ceil.2 ?_)))
  rw [NNReal.coe_natCast, lt_div_iff₀ hq', mul_comm]
  exact_mod_cast h

private theorem arithmeticAction_representative {q r e : ℕ} (x : Fin e → M.W) (j : Fin ((e + q - 1 - r) / q)) (k : Fin e)
    (h : (k : ℕ) = q * j + r) : act2 M.W (representativeOrZero K q r e) x j = x k := by
  rw [arithmeticAction_apply, Finset.sum_eq_single k (fun i _ hi => ?_) (by simp), representativeOrZero, ite_eq_left h, one_smul]
  rw [representativeOrZero, ite_eq_right fun e => hi (Fin.ext (e.trans h.symm)), zero_smul]

private theorem subsample_mem_jets (hg : g.det ≠ 0) (𝔟 : SaturatedFamily M) {q : ℕ} (hq : 0 < q) {R : ℕ}
    {x : Fin (2 * (q * R) + 1) → M.W} (hx : x ∈ (StructuralData.pull q (𝔟.jets g) _).1)
    (f : Fin (2 * R + 1) → Fin (2 * (q * R) + 1)) (hf : ∀ i, (f i : ℕ) = q * i) :
    (fun i => x (f i)) ∈ (𝔟.jets g (2 * R + 1)).1 := by
  have le : 2 * R + 1 ≤ (2 * (q * R) + 1 + q - 1 - 0) / q := by
    rw [Nat.le_div_iff_mul_le hq]
    exact le_of_eq (by simp only [add_mul, Nat.sub_zero, Nat.add_right_comm _ 1 q, Nat.add_sub_cancel]; ring)
  rw [← 𝔟.map_trunc_jets hg le]
  refine ⟨_, iInf_le (fun r : Fin q => (𝔟.jets g _).comap2 (representativeOrZero K q r (2 * (q * R) + 1))) ⟨0, hq⟩ hx, ?_⟩
  rw [trunc_action_eq_restrict le]
  exact funext fun i => arithmeticAction_representative x _ _ (hf i)

theorem gradedJetSpace_pull (𝔟 : SaturatedFamily M) (c : CellDecomposition M) (Λ : FrobeniusData K) (s : OnePoint K) :
    (𝔟.pull Λ).gradedJetSpace (chartMatrix s) (c.smul Λ.q) = 𝔟.gradedJetSpace (chartMatrix (Λ.up 1 s)) c := by
  have hg : ∀ s : OnePoint K, (chartMatrix s).det ≠ 0 := fun s => by rw [det_chartMatrix]; exact one_ne_zero
  refine FiniteRankModel.eq_of_le_of_dim_le ?_ (by rw [dim_gradedJetSpace (hg _), dim_gradedJetSpace (hg _),
      (𝔟.pull_growth_and_degree Λ).1])
  have hq : (0 : ℤ) < Λ.q := Nat.cast_pos.2 Λ.q_pos
  have hR : ((c.smul Λ.q).R : ℤ) = Λ.q * c.R := Nat.cast_mul _ _
  rw [gradedJetSpace_eq_iSup_intStep, gradedJetSpace_eq_iSup_intStep]
  refine iSup_le fun j' => le_of_toSubmodule_le fun w hw => ?_
  by_cases hj : Λ.q ∣ j'
  · have hf : ∀ i : Fin (2 * c.R + 1), Λ.q * i < 2 * (Λ.q * c.R) + 1 := fun i => by
      have := Nat.mul_le_mul_left Λ.q (Nat.lt_succ_iff.1 i.2)
      linarith
    obtain ⟨j, hj⟩ := hj
    have hjLt : j < 2 * c.R + 1 := by
      have : Λ.q * j ≤ Λ.q * (2 * c.R) := by
        linarith [Nat.lt_succ_iff.1 (show (j' : ℕ) < 2 * (Λ.q * c.R) + 1 from j'.2)]
      exact Nat.lt_succ_iff.2 (Nat.le_of_mul_le_mul_left this Λ.q_pos)
    obtain rfl : j' = ⟨Λ.q * j, hf ⟨j, hjLt⟩⟩ := Fin.ext hj
    obtain ⟨x, hx, hx', h⟩ := mem_leadingCoefficientSpace.1 hw.1
    rw [𝔟.jets_pull_chart] at hx
    refine toSubmodule_mono (le_iSup (fun j : Fin (2 * c.R + 1) =>
      𝔟.leadingCoefficientSpace (chartMatrix (Λ.up 1 s)) c.z c.R j ⊓ intStep c.z' (-(c.R - j))) ⟨j,
          hjLt⟩) (mem_inf_toSubmodule.2 ⟨mem_leadingCoefficientSpace.2
        ⟨_, subsample_mem_jets (hg _) 𝔟 Λ.q_pos hx (fun i => ⟨_, hf i⟩) fun _ => rfl, fun i => ?_, ?_⟩, ?_⟩)
    · refine toSubmodule_mono (intStep_smul_le c.int Λ.q_pos ?_) (hx' ⟨_, hf i⟩)
      simp only [hR, Fin.lt_def, Nat.mul_lt_mul_left Λ.q_pos, Nat.cast_mul]
      split_ifs <;> linarith
    · refine toSubmodule_mono (intStep_smul_le c.int Λ.q_pos ?_) h
      simp only [hR, Nat.cast_mul]
      linarith
    · refine toSubmodule_mono (intStep_smul_le c.boundedBy_dual Λ.q_pos ?_) hw.2
      simp only [hR, Nat.cast_mul]
      linarith
  · have h₀ : (Λ.q : ℤ) * (j' / Λ.q : ℕ) + (j' % Λ.q : ℕ) = j' := by exact_mod_cast Nat.div_add_mod j' Λ.q
    have h₁ : (0 : ℤ) < (j' % Λ.q : ℕ) := Nat.cast_pos.2 (Nat.emod_pos_of_not_dvd hj)
    have h₂ : ((j' % Λ.q : ℕ) : ℤ) < Λ.q := Nat.cast_lt.2 (Nat.mod_lt _ Λ.q_pos)
    rw [eq_zero_of_mem_separated_steps (c := c) (m := c.R - (j' / Λ.q : ℕ) - 1)
      (toSubmodule_mono (intStep_smul_le c.int Λ.q_pos (by linarith)) (toSubmodule_mono (leadingCoeffSpace_le_intStep _ _ _ j') hw.1))
      (toSubmodule_mono (intStep_smul_le c.boundedBy_dual Λ.q_pos (by linarith)) hw.2)]
    exact Submodule.zero_mem _

end LocalModels.OppositePair
end AuxiliaryTheory
