/- Reading edition
Constructs dimension theories over extended scalars and proves dimension-preserving
equivalences for suitable localizations and quotients, including rational and modular
extensions of integer theories.
-/

module

public import P.Auxiliary.S.SubsystemGeneratedByClosure
import P.Auxiliary.R.RelativeMeasureAndDimensionIdentities
import P.Auxiliary.F.FiniteInfimaAndDimensionPreservation

@[expose] public section

open Filter Topology MeasureTheory
open scoped NNReal ENNReal BigOperators
noncomputable section
namespace AuxiliaryTheory
universe u

namespace FiniteRankModel
variable {R S : Type} [CommRing R] [CommRing S] [Algebra R S]
section Over
variable (M : FiniteRankModel.{u} R) [Module S M.W] [IsScalarTower R S M.W] [SMulCommClass S R M.W]
  (h : ∀ s : S, M.toSubmoduleModel.HasAdmissibleGraph (DistribSMul.toLinearMap R M.W s))
private def scalarEndomorphism (s : S) : M.toSubmoduleModel.endomorphismAlgebra := ⟨DistribSMul.toLinearMap R M.W s, h s⟩
omit [Algebra R S] [IsScalarTower R S M.W] in
private theorem scalarEndomorphism_matrix_action {ι κ : Type} [Fintype ι] [Fintype κ] (t : Matrix κ ι S) (x : ι → M.W) :
    SubmoduleModel.endMatrixAction (t.map (scalarEndomorphism M h)) x = act2 M.W t x := funext fun k =>
        SubmoduleModel.endMatrixAction_apply _ x k
private theorem restrictScalars_map {ι κ : Type} [Fintype ι] [Fintype κ] (t : Matrix κ ι S) (A : Submodule S (ι → M.W)) :
    (A.map (act2 M.W t)).restrictScalars R = (A.restrictScalars R).map (SubmoduleModel.endMatrixAction (t.map
        (scalarEndomorphism M h))) :=
  Submodule.ext fun y => by
    simp only [Submodule.restrictScalars_mem, Submodule.mem_map, scalarEndomorphism_matrix_action]
omit [SMulCommClass S R M.W] in
private theorem restrictScalars_sup2 {ι : Type} (A B : Submodule S (ι → M.W)) :
    (A ⊔ B).restrictScalars R = A.restrictScalars R ⊔ B.restrictScalars R := Submodule.restrictScalars_sup R A B
private theorem restrictScalars_comap {ι κ : Type} [Fintype ι] [Fintype κ] (t : Matrix κ ι S) (B : Submodule S (κ → M.W)) :
    (B.comap (act2 M.W t)).restrictScalars R = (B.restrictScalars R).comap (SubmoduleModel.endMatrixAction
        (t.map (scalarEndomorphism M h))) :=
  Submodule.ext fun y => by
    simp only [Submodule.restrictScalars_mem, Submodule.mem_comap, scalarEndomorphism_matrix_action]
include h in
theorem extended_isSubmoduleSystem : IsSubmoduleSystem S M.W fun ι => {A | A.restrictScalars R ∈ M.D ι} where
  bot_mem ι _ := M.bot_mem ι
  inf_mem hA hB := M.inf_mem hA hB
  sup_mem hA hB := by
    rw [Set.mem_ofPred_eq, Submodule.restrictScalars_sup]
    exact M.sup_mem hA hB
  map_mem t A hA := by
    rw [Set.mem_ofPred_eq, restrictScalars_map M h]
    exact SubmoduleModel.map_endMatrixAction_mem _ ⟨_, hA⟩
  closedUnderReindexing t B hB := by
    rw [Set.mem_ofPred_eq, restrictScalars_comap M h]
    exact SubmoduleModel.comap_endMatrixAction_mem _ ⟨_, hB⟩
def extendedSubmoduleSystem : SubmoduleModel.{u} S := SubmoduleModel.of_dist_le2 M.W (fun ι =>
    {A | A.restrictScalars R ∈ M.D ι}) (extended_isSubmoduleSystem M h)
def restrictSubmodule {ι : Type} (A : (extendedSubmoduleSystem M h).Sub ι) : M.Sub ι :=
  ⟨Submodule.restrictScalars R (show Submodule S (ι → M.W) from A.1), A.2⟩
theorem extended_isMeasuredSystem : IsMeasuredSystem (extendedSubmoduleSystem M h) fun A B =>
    M.rel (restrictSubmodule M h A) (restrictSubmodule M h B) where
  rel_eq_zero_of_le hAB := M.rel_eq_zero_of_le hAB
  rel_refl A B := M.rel_refl (restrictSubmodule M h A) (restrictSubmodule M h B)
  rel_add hCB hBA := M.rel_add hCB hBA
  rel_map t A B := by
    have e : restrictSubmodule M h (A.map t ⊔ B) = (restrictSubmodule M h A).mapEndMatrix (t.map
        (scalarEndomorphism M h)) ⊔ restrictSubmodule M h B :=
      Subtype.ext ((restrictScalars_sup2 (S := S) M _ _).trans (congrArg (· ⊔ (restrictSubmodule M h B).1)
          (restrictScalars_map M h t A.1)))
    have e' : restrictSubmodule M h (B.comap2 t) = (restrictSubmodule M h B).comapEndMatrix (t.map (scalarEndomorphism M h)) :=
      Subtype.ext (restrictScalars_comap M h t B.1)
    rw [e, e', M.toMeasuredSystem.rel_sup_map_end_matrix_eq_comap]
private def ofScalarStable {ι : Type} (B : M.Sub ι) (hB : ∀ s : S, ∀ x ∈ B.1, s • x ∈ B.1) : (extendedSubmoduleSystem M h).Sub ι :=
  ⟨(⟨B.1.toAddSubmonoid, fun s {x} => hB s x⟩ : Submodule S (ι → M.W)), B.2⟩
private theorem stable_of_rel_tendsto_zero {ι : Type} [Fintype ι] (f : M.toSubmoduleModel.endomorphismAlgebra) {A : ℕ →
    M.Sub ι} {B : M.Sub ι}
    (hA : ∀ n, (A n).mapEnd f ≤ A n) (hB : Tendsto (fun n => M.rel (A n) B + M.rel B (A n)) atTop (𝓝 0)) :
    B.mapEnd f ≤ B := by
  refine M.strict (le_zero_iff.1 (ge_of_tendsto' hB fun n => (M.rel_triangle _ (A n) B).trans ?_))
  rw [add_comm, ← M.toMeasuredSystem.rel_sup_left (B.mapEnd f), M.toMeasuredSystem.rel_sup_map_end_eq_comap]
  exact add_le_add le_rfl (M.toMeasuredSystem.rel_anti_right B ((SubmoduleModel.Sub.gc_mapEnd_comapEnd f).le_u (hA n)))
theorem extended_isStrictCompleteFinite :
    IsStrictCompleteFinite (MeasuredSystem.of_dist_le2 (extendedSubmoduleSystem M h) (fun A B =>
        M.rel (restrictSubmodule M h A) (restrictSubmodule M h B)) (extended_isMeasuredSystem M h)) where
  strict e := M.strict e
  complete := MeasuredSystem.complete_of_cauchy_converges fun ι _ A hA => by
    obtain ⟨B, hB⟩ := M.complete.exists_limit_of_cauchy (fun n => restrictSubmodule M h (A n)) hA
    refine ⟨ofScalarStable M h B fun s x hx => stable_of_rel_tendsto_zero M (scalarEndomorphism M h s) (fun n => ?_) hB ⟨x, hx, rfl⟩, hB⟩
    rintro _ ⟨y, hy, rfl⟩
    exact (A n).1.smul_mem s hy
  fin := M.fin
def extendScalars2 : FiniteRankModel.{u} S := FiniteRankModel.of_dist_le2 (MeasuredSystem.of_dist_le2
    (extendedSubmoduleSystem M h) (fun A B => M.rel (restrictSubmodule M h A) (restrictSubmodule M h B))
  (extended_isMeasuredSystem M h)) (extended_isStrictCompleteFinite M h)
end Over

structure ScalarExtensionEquiv (M : FiniteRankModel.{u} R) (N : FiniteRankModel.{u} S) where
  app : ∀ (ι : Type) [Fintype ι], M.Sub ι ≃o N.Sub ι
  hDimPreserved : ∀ ι [Fintype ι] A, size2 (app ι A) = size2 A
  mapComm : ∀ {ι κ} [Fintype ι] [Fintype κ] (t : Matrix κ ι R) A,
    app κ (A.map t) = (app ι A).map (t.map (algebraMap R S))
  comapComm : ∀ {ι κ} [Fintype ι] [Fintype κ] (t : Matrix κ ι R) B,
    app ι (B.comap2 t) = (app κ B).comap2 (t.map (algebraMap R S))
section Fractions
variable (M : FiniteRankModel.{u} R) [Module S M.W] [IsScalarTower R S M.W] {s : S} {r q : R} (hq : IsUnit (algebraMap R S q))
  (e : s * algebraMap R S q = algebraMap R S r)
include hq e
omit [Module S M.W] [IsScalarTower R S M.W] in
private theorem eq_smul_iff_clear_denominator {V : Type u} [AddCommGroup V] [Module R V] [Module S V] [IsScalarTower R S V]
    {x y : V} : y = s • x ↔ q • y = r • x := by
  rw [← algebraMap_smul S q, ← algebraMap_smul S r, ← e, mul_comm, mul_smul, hq.smul_left_cancel]
private theorem scalar_map_admissible_of_fraction : M.toSubmoduleModel.HasAdmissibleGraph (DistribSMul.toLinearMap R M.W s) := by
  refine ⟨_, (SubmoduleModel.Sub.comap2 (Matrix.of fun _ : Unit => Sum.elim (fun _ : Unit => -r) fun _ : Unit => q)
    (⊥ : M.Sub Unit)).2, fun x => ?_⟩
  rw [SubmoduleModel.Sub.mem_comap2, SubmoduleModel.Sub.mem_bot2, DistribSMul.toLinearMap_apply, eq_smul_iff_clear_denominator hq e]
  simp [funext_iff, arithmeticAction_apply, neg_add_eq_zero, @eq_comm _ (r • _)]
private theorem smul_mem_of_fraction {ι : Type} [Fintype ι] (A : M.Sub ι) {x} (hx : x ∈ A.1) : s • x ∈ A.1 := by
  classical
  have ker : SubmoduleModel.Sub.comap2 (M := M.toSubmoduleModel) (q • (1 : Matrix ι ι R)) ⊥ = ⊥ := bot_unique fun y hy => by
    have := SubmoduleModel.Sub.mem_bot2.1 (SubmoduleModel.Sub.mem_comap2.1 hy)
    rw [arithmeticAction_smul_apply, arithmeticAction_one_apply, ← algebraMap_smul S q, ← smul_zero (algebraMap R S q),
        hq.smul_left_cancel] at this
    exact SubmoduleModel.Sub.mem_bot2.2 this
  have jet_block_map_eq_top : A.map (q • (1 : Matrix ι ι R)) = A :=
    eq_of_le_of_dim_le ((SubmoduleModel.Sub.map_smul_matrix_le q 1 A).trans (SubmoduleModel.Sub.map_one2 A).le)
        (dim_map_of_comap_bot ker A).ge
  obtain ⟨a, ha, hEq⟩ := SubmoduleModel.Sub.mem_map2.1 (jet_block_map_eq_top.ge (A.1.smul_mem r hx))
  rw [arithmeticAction_smul_apply, arithmeticAction_one_apply, ← eq_smul_iff_clear_denominator hq e] at hEq
  exact hEq ▸ ha
end Fractions
private theorem exists_scalarExtension_of_fractions (M : FiniteRankModel.{u} R) [Module S M.W] [IsScalarTower R S M.W]
    (hf : ∀ s : S, ∃ r q : R, IsUnit (algebraMap R S q) ∧ s * algebraMap R S q = algebraMap R S r) :
    ∃ N : FiniteRankModel.{u} S, Nonempty (ScalarExtensionEquiv M N) := by
  choose r q hq e using hf
  have h : ∀ s : S, M.toSubmoduleModel.HasAdmissibleGraph (DistribSMul.toLinearMap R M.W s) := fun s =>
      scalar_map_admissible_of_fraction M (hq s) (e s)
  have hMatrixAction : ∀ {ι κ : Type} [Fintype ι] (t : Matrix κ ι R) (x : ι → M.W),
      act2 M.W (t.map (algebraMap R S)) x = act2 M.W t x := fun t x => funext fun k => by simp [arithmeticAction_apply]
  refine ⟨extendScalars2 M h, ⟨⟨fun ι _ =>
    { toFun A := ofScalarStable M h A fun s _ => smul_mem_of_fraction M (hq s) (e s) A
      invFun := restrictSubmodule M h
      left_inv _ := rfl
      right_inv _ := rfl
      map_rel_iff' := Iff.rfl }, fun _ _ _ => rfl,
    fun t A => SubmoduleModel.Sub.ext fun y => ?_, fun t A => SubmoduleModel.Sub.ext fun x => ?_⟩⟩⟩
  · exact exists_congr fun x => and_congr_right' (by rw [← hMatrixAction t x]; rfl)
  · exact iff_of_eq (congrArg (· ∈ A.1) (hMatrixAction t x).symm)
private theorem exists_scalarExtension_localization (M : FiniteRankModel.{u} R) (P : Submonoid R) [IsLocalization P S]
    (h : ∀ q ∈ P, SubmoduleModel.Sub.comap2 (Matrix.of fun _ _ : Unit => q) (⊥ : M.Sub Unit) = ⊥) :
    ∃ N : FiniteRankModel.{u} S, Nonempty (ScalarExtensionEquiv M N) := by
  have hAct2 : ∀ (q : R) (x : Unit → M.W), act2 M.W (Matrix.of fun _ _ : Unit => q) x = fun _ => q • x () :=
    fun q x => funext fun _ => by simp [arithmeticAction_apply]
  have unit : ∀ q : P, IsUnit (algebraMap R (Module.End R M.W) q) := fun q => by
    refine (Module.End.isUnit_iff _).2 ⟨(injective_iff_map_eq_zero _).2 fun w hw => ?_, fun w => ?_⟩
    · refine congrFun (SubmoduleModel.Sub.mem_bot2.1 ((h q q.2).le (SubmoduleModel.Sub.mem_comap2.2 (SubmoduleModel.Sub.mem_bot2.2 ?_) :
        (fun _ : Unit => w) ∈ _))) ()
      rw [hAct2]
      exact funext fun _ => hw
    · have jet_block_map_eq_top := eq_of_le_of_dim_le le_top (dim_map_of_comap_bot (h q q.2) ⊤).ge
      obtain ⟨x, -, ex⟩ := SubmoduleModel.Sub.mem_map2.1 (jet_block_map_eq_top.ge (SubmoduleModel.Sub.mem_top2 fun _ => w))
      rw [hAct2] at ex
      exact ⟨x (), congrFun ex ()⟩
  have : IsLocalizedModule P (LinearMap.id : M.W →ₗ[R] M.W) :=
    ⟨unit, fun y => ⟨(y, 1), one_smul _ y⟩, fun e => ⟨1, congrArg _ e⟩⟩
  let _ : Module S M.W := IsLocalizedModule.module P LinearMap.id
  have : IsScalarTower R S M.W := IsLocalizedModule.isScalarTower_module P LinearMap.id
  refine exists_scalarExtension_of_fractions M fun s => ?_
  obtain ⟨x, e⟩ := IsLocalization.surj P s
  exact ⟨x.1, x.2, IsLocalization.map_units S x.2, e⟩
private theorem exists_scalarExtension_quotient (M : FiniteRankModel.{u} R) (q : R) (hs : Function.Surjective (algebraMap R S))
    (hk : ∀ r, algebraMap R S r = 0 → q ∣ r)
    (h : SubmoduleModel.Sub.map (Matrix.of fun _ _ : Unit => q) (⊤ : M.Sub Unit) = ⊥) :
    ∃ N : FiniteRankModel.{u} S, Nonempty (ScalarExtensionEquiv M N) := by
  have kill : ∀ w : M.W, q • w = 0 := fun w => by
    simpa [arithmeticAction_apply] using congrFun (SubmoduleModel.Sub.mem_bot2.1 (h.le ⟨fun _ => w, trivial, rfl⟩)) ()
  have ker : RingHom.ker (algebraMap R S) ≤ RingHom.ker (algebraMap R (Module.End R M.W)) := fun r hr => by
    obtain ⟨c, rfl⟩ := hk r hr
    exact LinearMap.ext fun w => (mul_smul q c w).trans (kill _)
  let ψ : S →+* Module.End R M.W := (algebraMap R S).liftOfSurjective hs ⟨_, ker⟩
  have hψ : ∀ r, ψ (algebraMap R S r) = algebraMap R _ r := (algebraMap R S).liftOfSurjective_comp_apply hs ⟨_, ker⟩
  let _ : Module S M.W := Module.compHom M.W ψ
  have : IsScalarTower R S M.W := ⟨fun r s w => by
    change ψ (r • s) w = r • ψ s w
    rw [Algebra.smul_def, map_mul, hψ]
    rfl⟩
  refine exists_scalarExtension_of_fractions M fun s => ?_
  obtain ⟨r, rfl⟩ := hs s
  exact ⟨r, 1, by simp, by simp⟩
theorem exists_scalarExtension_rat (M : FiniteRankModel.{u} ℤ)
    (h : ∀ n : ℤ, n ≠ 0 → SubmoduleModel.Sub.comap2 (Matrix.of fun _ _ : Unit => n) (⊥ : M.Sub Unit) = ⊥) :
    ∃ N : FiniteRankModel.{u} ℚ, Nonempty (ScalarExtensionEquiv M N) :=
  exists_scalarExtension_localization M (nonZeroDivisors ℤ) fun q hq => h q (nonZeroDivisors.ne_zero hq)
theorem exists_scalarExtension_zmod (M : FiniteRankModel.{u} ℤ) (n : ℕ)
    (h : SubmoduleModel.Sub.map (Matrix.of fun _ _ : Unit => (n : ℤ)) (⊤ : M.Sub Unit) = ⊥) :
    ∃ N : FiniteRankModel.{u} (ZMod n), Nonempty (ScalarExtensionEquiv M N) :=
  exists_scalarExtension_quotient M n (ZMod.ringHom_surjective _) (fun r hr => (ZMod.intCast_zmod_eq_zero_iff_dvd r n).1 hr) h
end FiniteRankModel

end AuxiliaryTheory
