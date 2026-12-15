/- Reading edition
Proves uniqueness and transformation rules for evaluation maps specified on generators and
bounds their discrepancy when the defining filtrations agree on a complementary summand.
-/

module

public import P.Auxiliary.E.ExtendingLevelSubobjectsToLimits
public import P.Auxiliary.S.SupportMapsAndFrobeniusDegree

@[expose] public section

open MeasureTheory Filter Topology Polynomial
open scoped NNReal ENNReal BigOperators
noncomputable section
namespace AuxiliaryTheory
open MetricCone CompleteCATZeroSpace SubmoduleModel SubmoduleModel.Sub
namespace LocalModels.LevelMap
variable {K : Type} [Field K] [Infinite K] {Λ : FrobeniusData K} {M : FiniteRankModel.{0} K}

theorem hom_compatibility {N : FiniteRankModel.{0} K} (φ : M.toSubmoduleModel.Hom N.toSubmoduleModel)
    (hφ : ∀ A : M.Sub Unit, FiniteRankModel.size2 (M := N) (φ.app Unit A) = FiniteRankModel.size2 A) (f :
        ℕ) (𝔟 : SaturatedFamily M) (h : 𝔟.HasFiniteDegree) :
    ApproximableFamily.hom φ hφ (ApproximableFamily.gen Λ f 𝔟 h) = ApproximableFamily.gen Λ f (𝔟.hom φ)
        ((𝔟.hom_growth_and_degree φ hφ).2.1.2 h) :=
  ApproximableFamily.ext fun _ => (𝔟.generic_fiber_hom φ hφ _).symm

section GeneralLinear
variable [DecidableEq K] (γ : GL (Fin 2) K)

omit [Infinite K] in
theorem exists_twisted_projective_action (f : ℕ) : ∃ γ' : GL (Fin 2) K, ∀ s, Λ.exists_root_of_pow_eq f (γ • s) =
    γ' • Λ.exists_root_of_pow_eq f s := by
  let ψ : K →+* K := (Λ.φ.symm : K →+* K) ^ f
  have e : Λ.exists_root_of_pow_eq f = OnePoint.map ψ := by rw [FrobeniusData.exists_root_of_pow_eq, RingHom.coe_pow]; rfl
  exact ⟨_, fun s => by rw [e, OnePoint.map_smul]⟩

theorem projective_action_gen {f : ℕ} {γ' : GL (Fin 2) K} (hγ : ∀ s, Λ.exists_root_of_pow_eq f (γ • s) =
    γ' • Λ.exists_root_of_pow_eq f s) (𝔟 : SaturatedFamily M)
    (h : 𝔟.HasFiniteDegree) : ApproximableFamily.changeCoordinates γ (ApproximableFamily.gen Λ f 𝔟 h) =
        ApproximableFamily.gen Λ f (𝔟.changeCoordinates γ') ((𝔟.change_coordinates_growth_and_degree γ').2.1.2 h) :=
        ApproximableFamily.ext fun s => by
  change 𝔟.eval2 (point2 (Λ.exists_root_of_pow_eq f (γ • s))) = (𝔟.changeCoordinates γ').eval2 (point2 (Λ.exists_root_of_pow_eq f s))
  obtain ⟨u, hu, e⟩ := exists_smul_pointToModel_action γ' (Λ.exists_root_of_pow_eq f s)
  rw [𝔟.generic_fiber_change_coordinates, e, 𝔟.eval_smul_of_ne_zero _ hu, hγ]
end GeneralLinear

omit [Infinite K] in
theorem q_pow_ne_zero (i : ℕ) : Λ.q ^ i ≠ 0 := (pow_pos Λ.q_pos i).ne'

namespace IsLevelExtension
variable {j : ℕ} {s : OnePoint K} {c c' : CellDecomposition M} {F F' : ApproximableFamily Λ M →o M.Sub Unit}
    (hF : IsLevelExtension j s c F)
include hF

theorem eval_pairing_cancels (x : ApproximableFamily Λ M) : Filtration2.IsCellSplit c.z c.z' (F x) := by
  refine c.of_equiv2.compatible_elements_closed.2.2.2.2 fun ε hε => ?_
  obtain ⟨_, ⟨i, 𝔟, h, rfl⟩, controlled_approx_of_same_point⟩ := mem_closure_tail j x ε hε
  refine ⟨_, ?_, (hF.dist_map_le _ _).trans_lt controlled_approx_of_same_point⟩
  have hSmulRel := 𝔟.gradedJetSpace_cancels (det_ne_zero2 (Λ.exists_root_of_pow_eq (j + i) s)) (c.smul (Λ.q ^ i))
  rw [Filtration2.IsCellSplit, smul_fst_filtration, smul_snd_filtration, inner_smul_right2, inner_smul_right2,
      ← mul_add, mul_eq_zero] at hSmulRel
  rw [hF.gen]
  exact hSmulRel.resolve_left (by exact_mod_cast q_pow_ne_zero i)

theorem topPath (hz : c.z = 0) (x : ApproximableFamily Λ M) : F x = x.1 s := by
  refine eq_of_monotone_agree_on_gen j F.mono (ApproximableFamily.ev s).mono hF.val (ApproximableFamily.val_apply2 s) (fun i 𝔟 h => ?_) x
  rw [hF.gen, levelSub, 𝔟.gradedJetSpace_of_zero (det_ne_zero2 _) _ (by rw [smul_fst_filtration, hz, MetricCone.smul_zero2])]
  change _ = 𝔟.eval2 (point2 (Λ.exists_root_of_pow_eq (j + i) s))
  rcases kernelVector_chartMatrix_eq_or_neg (Λ.exists_root_of_pow_eq (j + i) s) with e | e
  · rw [e]
  · rw [e, ← neg_one_smul K, 𝔟.eval_smul_of_ne_zero _ (neg_ne_zero.2 one_ne_zero)]

theorem succ_of_scale_by_q : IsLevelExtension (j + 1) s (c.smul Λ.q) F := by
  refine ⟨hF.val, fun i 𝔟 h => ?_⟩
  rw [Nat.add_assoc, hF.gen]
  exact levelSub_congr _ (by rw [smul_smul_z, pow_add, pow_one, mul_comm]) (by rw [smul_smul_zPrime, pow_add, pow_one, mul_comm])

theorem congr (m : ℤ) (hz : c'.z = c.z.translate2 m) (hz' : c'.z' = c.z'.translate2 (-m)) : IsLevelExtension j s c' F := by
  refine ⟨hF.val, fun i 𝔟 h => ?_⟩
  rw [hF.gen]
  refine (𝔟.gradedJetSpace_translate (det_ne_zero2 _) _ (det_ne_zero2 _) (one_smul K _).symm _ ((Λ.q ^ i : ℕ) * m) ?_ ?_).symm
  · rw [smul_fst_filtration, smul_fst_filtration, hz, nat_smul_translate (q_pow_ne_zero i), Int.cast_mul, Int.cast_natCast]
  · rw [smul_snd_filtration, smul_snd_filtration, hz', nat_smul_translate (q_pow_ne_zero i), Int.cast_mul, Int.cast_natCast, mul_neg]

theorem unique2 (hF' : IsLevelExtension j s c F') (x : ApproximableFamily Λ M) : F x = F' x :=
  eq_of_monotone_agree_on_gen j F.mono F'.mono hF.val hF'.val (fun i 𝔟 h => (hF.gen i 𝔟 h).trans (hF'.gen i 𝔟 h).symm) x

theorem changeCoordinates [DecidableEq K] (γ : GL (Fin 2) K) {t : OnePoint K} (hF' : IsLevelExtension j t c F') (e : s =
    γ • t) (x : ApproximableFamily Λ M) :
    F' (ApproximableFamily.changeCoordinates γ x) = F x := by
  refine eq_of_monotone_agree_on_gen j (F := fun x => F' (ApproximableFamily.changeCoordinates γ x))
      (F'.mono.comp (ApproximableFamily.changeCoordinates γ).monotone) F.mono
    (fun x => (hF'.val _).trans (ApproximableFamily.val_change_coordinates γ x)) hF.val (fun i 𝔟 h => ?_) x
  obtain ⟨γ', hγ⟩ := exists_twisted_projective_action (Λ := Λ) γ (j + i)
  rw [projective_action_gen γ hγ, hF'.gen, hF.gen, e, levelSub, levelSub, gradedJetSpace_changeCoordinates, hγ]

theorem hom {N : FiniteRankModel.{0} K} (φ : M.toSubmoduleModel.Hom N.toSubmoduleModel)
    (hφ : ∀ A : M.Sub Unit, FiniteRankModel.size2 (M := N) (φ.app Unit A) = FiniteRankModel.size2 A) {d :
        CellDecomposition N} {G : ApproximableFamily Λ N →o N.Sub Unit}
    (hG : IsLevelExtension j s d G) (hz : d.z = FiniteRankModel.mapFiltration φ hφ c.z) (hz' : d.z' =
        FiniteRankModel.mapFiltration φ hφ c.z') (x : ApproximableFamily Λ M) :
    G (ApproximableFamily.hom φ hφ x) = φ.app Unit (F x) := by
  refine eq_of_monotone_agree_on_gen j (L := N.Sub Unit) (F := fun x => G (ApproximableFamily.hom φ hφ x)) (G :=
      fun x => φ.app Unit (F x))
    (G.mono.comp (ApproximableFamily.hom φ hφ).mono) (fun _ _ h => φ.mono (F.mono h))
    (fun x => (hG.val _).trans (ApproximableFamily.val_hom φ hφ x)) (fun x => (hφ _).trans (hF.val x)) (fun i 𝔟 h => ?_) x
  rw [hom_compatibility, hG.gen, hF.gen]
  refine 𝔟.gradedJetSpace_map (det_ne_zero2 _) _ φ hφ _ ?_ ?_
  · rw [smul_fst_filtration, smul_fst_filtration, hz, FiniteRankModel.mapFiltration, FiniteRankModel.mapFiltration, Filtration2.map_smul2]
  · rw [smul_snd_filtration, smul_snd_filtration, hz', FiniteRankModel.mapFiltration, FiniteRankModel.mapFiltration,
      Filtration2.map_smul2]

theorem eval_discrepancy_le_compl_rank (hF' : IsLevelExtension j s c' F') {A B : M.Sub Unit} (hAB : IsCompl A B)
    (hs : ∀ a, IsSplitAlong A B (c.z.step a) ∧ IsSplitAlong A B (c.z'.step a) ∧ IsSplitAlong A B (c'.z.step a) ∧
      IsSplitAlong A B (c'.z'.step a))
    (he : ∀ a, c.z.step a ⊓ A = c'.z.step a ⊓ A ∧ c.z'.step a ⊓ A = c'.z'.step a ⊓ A) (x : ApproximableFamily Λ M) :
    ValuedLattice.dist2 (F x) (F' x) ≤ 4 * FiniteRankModel.size2 B := by
  refine ValuedLattice.le_of_dense (mem_closure_tail j) (f := fun x => ValuedLattice.dist2 (F x) (F' x))
    (fun x ε hε => ⟨ε / 2, half_pos hε, fun y controlled_approx_of_same_point => ?_⟩) ?_ x
  · linarith [ValuedLattice.valDist_triangle (F x) (F y) (F' x), ValuedLattice.valDist_triangle (F y) (F' y) (F' x), hF.dist_map_le x y,
      hF'.dist_map_le y x, ValuedLattice.valDist_comm y x]
  · rintro _ ⟨i, 𝔟, h, rfl⟩
    have hq : ((Λ.q ^ i : ℕ) : ℝ≥0) ≠ 0 := Nat.cast_ne_zero.2 (q_pow_ne_zero i)
    rw [hF.gen, hF'.gen]
    refine 𝔟.gradedJetSpace_dist_le_four_dim (det_ne_zero2 _) _ _ hAB (fun a => ?_) fun a => ?_
    all_goals simp only [smul_fst_filtration, smul_snd_filtration, Filtration2.smul_step_of_ne_zero hq]
    exacts [hs _, he _]

end IsLevelExtension

end LocalModels.LevelMap
end AuxiliaryTheory
