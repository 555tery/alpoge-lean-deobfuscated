/- Reading edition
Constructs a common submodule system and uses matrix image dimension identities to extend
compatible generator assignments under a density hypothesis.
-/

module

public import P.Auxiliary.C.ClosedSubmoduleSubsystems

@[expose] public section

open scoped ENNReal
noncomputable section
namespace AuxiliaryTheory
universe u

namespace SubmoduleModel
variable {R : Type} [CommRing R]

theorem Sub.comap_fromRows_bot {M : SubmoduleModel.{u} R} {ι κ μ : Type} [Fintype ι] [Fintype κ] [Fintype μ] (p : Matrix ι μ R)
    (k : Matrix κ μ R) : Sub.comap2 (Matrix.fromRows p k) (⊥ : M.Sub _) = Sub.comap2 k ⊥ ⊓ Sub.comap2 p ⊥ :=
  Sub.ext fun x => by
    simp only [Sub.val_inf, Submodule.mem_inf, Sub.mem_comap2, Sub.val_bot2, Submodule.mem_bot, arithmeticAction_fromRows,
      funext_iff, Sum.forall, Sum.elim_inl, Sum.elim_inr, Pi.zero_apply, and_comm]

theorem exists_jointly_surjective_system (M N : SubmoduleModel.{u} R) : ∃ (P : SubmoduleModel.{u} R) (φ : P.Hom M) (ψ : P.Hom N),
    ∀ (A : M.Sub Unit) (B : N.Sub Unit), ∃ C, φ.app Unit C = A ∧ ψ.app Unit C = B := by
  obtain ⟨φ, hφ⟩ := exists_projection_hom (N := fun b => cond b M N) true
  obtain ⟨ψ, hψ⟩ := exists_projection_hom (N := fun b => cond b M N) false
  exact ⟨_, φ, ψ, fun A B => ⟨piSub (M := fun b => cond b M N) (Bool.rec B A), hφ _ _, hψ _ _⟩⟩
end SubmoduleModel

namespace FiniteRankModel
open SubmoduleModel
variable {R : Type} [CommRing R] {M N : FiniteRankModel.{u} R} {ι κ μ : Type} [Fintype ι] [Fintype κ] [Fintype μ]

theorem dim_map_inf_ker_eq_dim_sub (S : M.Sub μ) (p : Matrix ι μ R) (k : Matrix κ μ R) :
    size2 ((S ⊓ Sub.comap2 k ⊥).map p : M.Sub ι) =
      size2 (S.map (Matrix.fromRows p k) : M.Sub _) - size2 (S.map k : M.Sub κ) := by
  have h₁ := dim_eq_map_add_ker k S
  have h₂ := dim_eq_map_add_ker (Matrix.fromRows p k) S
  have h₃ := dim_eq_map_add_ker p (S ⊓ Sub.comap2 k ⊥)
  rw [Sub.comap_fromRows_bot, ← inf_assoc] at h₂
  linarith

theorem map_stack_eq_iSup_map_vector (t : Matrix κ (Unit × ι) R) (U : ι → M.Sub Unit) :
    (Sub.stack U).map t = (⨆ i, Sub.mapVector (fun k => t k ((), i)) (U i) : M.Sub κ) :=
  (iSup_scaled_eq_map (Matrix.of fun k i => t k ((), i)) U).symm

section Tagged
variable {T : Type} {U : Option T → M.Sub Unit} {V : Option T → N.Sub Unit} (hU : U none = ⊤) (hV : V none = ⊤)
  (h : ∀ {ι κ : Type} [Fintype ι] [Fintype κ] (a : ι → Option T) (t : Matrix κ ι R),
    size2 (M := M) (⨆ i, Sub.mapVector (fun k => t k i) (U (a i))) = size2 (M := N) (⨆ i, Sub.mapVector (fun k => t k i) (V (a i))))
include hU hV h

theorem dim_eq_on_generated_submodules {P : SubmoduleModel.{u} R} (φ : P.Hom M.toSubmoduleModel) (ψ :
    P.Hom N.toSubmoduleModel) {W : Option T → P.Sub Unit}
    (hφ : ∀ j, φ.app Unit (W j) = U j) (hψ : ∀ j, ψ.app Unit (W j) = V j) {A : P.Sub ι}
    (hA : Generated (Set.range W) ι A) : size2 (M := N) (ψ.app ι A) = size2 (M := M) (φ.app ι A) := by
  obtain ⟨n, m, S, k, p, hS, rfl⟩ := hA.exists_gaussian_dim
  have tag : ∀ i, ∃ j, φ.app Unit (S i) = U j ∧ ψ.app Unit (S i) = V j := fun i => by
    rcases hS i with ⟨j, e⟩ | e
    · exact ⟨j, e ▸ hφ j, e ▸ hψ j⟩
    · exact ⟨none, by rw [e, φ.app_top, hU], by rw [e, ψ.app_top, hV]⟩
  choose a ha ha' using tag
  simp only [Hom.mapComm, Hom.app_inf, Hom.comapComm, Hom.app_bot, Hom.app_pi, ha, ha', dim_map_inf_ker_eq_dim_sub,
    map_stack_eq_iSup_map_vector]
  exact congrArg₂ (· - ·) (h a (Matrix.of fun r i => Matrix.fromRows p k r ((), i))).symm
    (h a (Matrix.of fun r i => k r ((), i))).symm

theorem exists_hom_of_dense_generators (hgen : ∀ (ι : Type) [Fintype ι],
      ValuedLattice.valClosure (L := M.Sub ι) {A | Generated (Set.range U) ι A} = Set.univ) :
    ∃ χ : M.toSubmoduleModel.Hom N.toSubmoduleModel, (∀ j, χ.app Unit (U j) = V j) ∧ PreservesDim χ := by
  obtain ⟨P, φ, ψ, pair⟩ := exists_jointly_surjective_system M.toSubmoduleModel N.toSubmoduleModel
  choose W hφ hψ using fun j => pair (U j) (V j)
  have generatedFamily := generated_isClosedFamily (Set.range W)
  have word : ∀ ι [Fintype ι] A, Generated (Set.range W) ι (generatedFamily.genericFiberProjection.app ι A) := fun ι _ A =>
    generatedFamily.range_projection_eq.le ⟨A, rfl⟩
  have dense : Hom.HasDenseRange (N := M.toMeasuredSystem) (φ.comp generatedFamily.genericFiberProjection) := fun ι _ B ε hε => by
    obtain ⟨δ, hδ, hOfRealLtEps⟩ : ∃ δ : ℝ, 0 < δ ∧ ENNReal.ofReal δ < ε := by
      obtain ⟨δ, -, h₁, h₂⟩ := ENNReal.lt_iff_exists_real_btwn.1 hε
      exact ⟨δ, ENNReal.ofReal_pos.1 h₁, h₂⟩
    obtain ⟨A, hA, d⟩ := (hgen ι).ge (Set.mem_univ B) δ hδ
    obtain ⟨A', hA', rfl⟩ := φ.exists_generated_preimage (𝒱 := Set.range W) (by rintro _ ⟨j, rfl⟩; exact ⟨_, ⟨j, rfl⟩, hφ j⟩) hA
    obtain ⟨A'', rfl⟩ := generatedFamily.range_projection_eq.ge hA'
    refine ⟨A'', lt_trans ?_ hOfRealLtEps⟩
    rw [rel_eq_ofReal, rel_eq_ofReal, ← ENNReal.ofReal_add (ValuedLattice.rel_nonneg ..) (ValuedLattice.rel_nonneg ..),
      ENNReal.ofReal_lt_ofReal_iff hδ, ← ValuedLattice.valDist_eq_rel_add_rel, ValuedLattice.valDist_comm]
    exact d
  have hRelCompEq : ∀ ι [Fintype ι] A B, N.rel ((ψ.comp generatedFamily.genericFiberProjection).app ι A)
      ((ψ.comp generatedFamily.genericFiberProjection).app ι B) =
      (1 : NNReal) * M.rel ((φ.comp generatedFamily.genericFiberProjection).app ι A)
          ((φ.comp generatedFamily.genericFiberProjection).app ι B) := fun ι _ A B => by
    rw [ENNReal.coe_one, one_mul, rel_eq_ofReal, rel_eq_ofReal, ValuedLattice.rel, ValuedLattice.rel, ← Hom.app_inf,
      ← Hom.app_inf]
    simp only [val_eq_dim, Hom.comp_app2, dim_eq_on_generated_submodules hU hV h φ ψ hφ hψ (word ι _)]
  obtain ⟨χ, ⟨ext, rel⟩, -⟩ := Hom.HasDenseRange.extend2 (N := M.toStrictMeasuredSystem) (P :=
      N.toStrictMeasuredSystem) dense (ψ.comp generatedFamily.genericFiberProjection) 1 hRelCompEq
  refine ⟨χ, fun j => ?_, of_rel_eq fun ι _ A B => by rw [rel, ENNReal.coe_one, one_mul]⟩
  obtain ⟨A, hA⟩ := generatedFamily.range_projection_eq.ge (Generated.gen ⟨j, rfl⟩)
  have := ext Unit A
  rwa [Hom.comp_app2, Hom.comp_app2, hA, hφ, hψ] at this
end Tagged
end FiniteRankModel

end AuxiliaryTheory
