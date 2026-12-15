/- Reading edition
Quotients the ambient module by the image of the bottom constraint to obtain a surjective
submodule system homomorphism preserving the original image comparisons.
-/

module

public import P.Auxiliary.S.SubmoduleLatticesAndMatrixActions

@[expose] public section

noncomputable section
namespace AuxiliaryTheory.SubmoduleOrderRealization
open SubmoduleModel Function
universe u
set_option linter.unusedSectionVars false

variable {R : Type} [CommRing R]

structure SubmodulePresentation (M : SubmoduleModel.{u} R) (F : Type u) [AddCommGroup F] [Module R F] where
  ψ : ∀ {ι : Type}, M.Sub ι → Submodule R (ι → F)
  map_inf2 : ∀ {ι} [Fintype ι] (A B : M.Sub ι), ψ (A ⊓ B) = ψ A ⊓ ψ B
  map_comap2 : ∀ {ι κ} [Fintype ι] [Fintype κ] (t : Matrix κ ι R) (B : M.Sub κ), ψ (B.comap2 t) = (ψ B).comap (act2 F t)
  map_le_sup_bot : ∀ {ι κ} [Fintype ι] [Fintype κ] (t : Matrix κ ι R) (A : M.Sub ι),
    ψ (A.map t) ≤ (ψ A).map (act2 F t) ⊔ ψ (⊥ : M.Sub κ)

namespace SubmodulePresentation
variable {M : SubmoduleModel.{u} R} {F : Type u} [AddCommGroup F] [Module R F] (P : SubmodulePresentation M F)
  {ι κ : Type} [Fintype ι] [Fintype κ]

theorem psi_mono {A B : M.Sub ι} (h : A ≤ B) : P.ψ A ≤ P.ψ B := by
  rw [← inf_eq_left, ← P.map_inf2, inf_eq_left.2 h]

theorem psi_top : P.ψ (⊤ : M.Sub ι) = ⊤ := by
  rw [← Sub.comap_zero2 (κ := ι) ⊥, P.map_comap2, arithmeticAction_zero, Submodule.comap_zero]

def nsmul_eq_zero_of_mem_kernel : Submodule R F := (P.ψ (⊥ : M.Sub Unit)).comap (LinearMap.pi fun _ => LinearMap.id)

theorem mem_psi_bot_iff {v : ι → F} : v ∈ P.ψ (⊥ : M.Sub ι) ↔ ∀ i, v i ∈ P.nsmul_eq_zero_of_mem_kernel := by
  rw [← Sub.pow_bot, Sub.pow_eq_finset_inf_comap,
    Finset.apply_inf_eq_inf_comp (fun A : M.Sub ι => P.ψ A) P.map_inf2 P.psi_top, Submodule.mem_finsetInf]
  simp only [Finset.mem_univ, forall_const, comp_apply, P.map_comap2, Submodule.mem_comap, arithmeticAction_selection_apply]
  rfl

abbrev W : Type u := F ⧸ P.nsmul_eq_zero_of_mem_kernel

def q (α : Type) : (α → F) →ₗ[R] (α → P.W) := P.nsmul_eq_zero_of_mem_kernel.mkQ.compLeft α

theorem q_surjective (α : Type) : Surjective (P.q α) := fun w => by
  choose v hWitness using fun i => P.nsmul_eq_zero_of_mem_kernel.mkQ_surjective (w i)
  exact ⟨v, funext hWitness⟩

theorem ker_q : LinearMap.ker (P.q ι) = P.ψ (⊥ : M.Sub ι) := by
  ext v
  rw [mem_psi_bot_iff, LinearMap.mem_ker, funext_iff]
  exact forall_congr' fun i => Submodule.Quotient.mk_eq_zero _

theorem q_matrix_action (t : Matrix κ ι R) (v : ι → F) : P.q κ (act2 F t v) = act2 P.W t (P.q ι v) := by
  funext k
  change P.nsmul_eq_zero_of_mem_kernel.mkQ (act2 F t v k) = _
  simp only [arithmeticAction_apply, map_sum, map_smul]
  rfl

def φ {α : Type} (A : M.Sub α) : Submodule R (α → P.W) := (P.ψ A).map (P.q α)

theorem comap_phi_q (A : M.Sub ι) : (P.φ A).comap (P.q ι) = P.ψ A := by
  rw [φ, Submodule.comap_map_eq, ker_q, sup_eq_left.2 (P.psi_mono bot_le)]

theorem q_mem_phi_iff {A : M.Sub ι} {v : ι → F} : P.q ι v ∈ P.φ A ↔ v ∈ P.ψ A := by
  rw [← comap_phi_q, Submodule.mem_comap]

theorem phi_le_iff_psi_le {A B : M.Sub ι} : P.φ A ≤ P.φ B ↔ P.ψ A ≤ P.ψ B := by
  rw [φ, Submodule.map_le_iff_le_comap, comap_phi_q]

theorem phi_bot : P.φ (⊥ : M.Sub ι) = ⊥ := by
  rw [φ, ← ker_q, eq_bot_iff, Submodule.map_le_iff_le_comap, Submodule.comap_bot]

theorem phi_top : P.φ (⊤ : M.Sub ι) = ⊤ := by
  rw [φ, psi_top, Submodule.map_top, LinearMap.range_eq_top.2 (P.q_surjective ι)]

theorem phi_inf (A B : M.Sub ι) : P.φ (A ⊓ B) = P.φ A ⊓ P.φ B := by
  ext w
  obtain ⟨v, rfl⟩ := P.q_surjective ι w
  simp only [Submodule.mem_inf, q_mem_phi_iff, P.map_inf2]

theorem phi_comap (t : Matrix κ ι R) (B : M.Sub κ) : P.φ (B.comap2 t) = (P.φ B).comap (act2 P.W t) := by
  ext w
  obtain ⟨v, rfl⟩ := P.q_surjective ι w
  simp only [Submodule.mem_comap, ← q_matrix_action, q_mem_phi_iff, P.map_comap2]

theorem phi_map (t : Matrix κ ι R) (A : M.Sub ι) : P.φ (A.map t) = (P.φ A).map (act2 P.W t) := by
  refine le_antisymm ?_ ?_
  · rintro _ ⟨v, hWitness, rfl⟩
    obtain ⟨_, ⟨a, ha, rfl⟩, z, hz, rfl⟩ := Submodule.mem_sup.1 (P.map_le_sup_bot t A hWitness)
    rw [← ker_q, LinearMap.mem_ker] at hz
    exact ⟨P.q ι a, P.q_mem_phi_iff.2 ha, by rw [map_add, hz, add_zero, q_matrix_action]⟩
  · rw [Submodule.map_le_iff_le_comap, ← phi_comap, phi_le_iff_psi_le]
    exact P.psi_mono (Sub.map_le_iff_le_comap2.1 le_rfl)

theorem _root_.AuxiliaryTheory.SubmoduleOrderRealization.sup_eq_map_block_sum {W : Type u} [AddCommGroup W] [Module R W] [DecidableEq ι]
    (A B : Submodule R (ι → W)) : A ⊔ B = (blockSum A B).map (act2 W (Matrix.fromCols (1 : Matrix ι ι R) 1)) := by
  ext x
  simp only [Submodule.mem_sup, Submodule.mem_map, arithmeticAction_fromCols, arithmeticAction_one_apply, mem_sumSubmodule]
  constructor
  · rintro ⟨a, ha, b, hb, rfl⟩
    exact ⟨Sum.elim a b, ⟨ha, hb⟩, rfl⟩
  · rintro ⟨y, ⟨ha, hb⟩, rfl⟩
    exact ⟨_, ha, _, hb, rfl⟩

theorem phi_sup (A B : M.Sub ι) : P.φ (A ⊔ B) = P.φ A ⊔ P.φ B := by
  classical
  have e : A ⊔ B = (A.blockSum B).map (Matrix.fromCols (1 : Matrix ι ι R) 1) := Subtype.ext (sup_eq_map_block_sum A.1 B.1)
  rw [e, phi_map, Sub.prod_eq_inf_comap, phi_inf, phi_comap, phi_comap, sup_eq_map_block_sum, arithmeticAction_selection,
      arithmeticAction_selection, blockSum]

theorem isSubmoduleSystem : IsSubmoduleSystem R P.W fun α => Set.range fun A : M.Sub α => P.φ A where
  bot_mem _ _ := ⟨⊥, P.phi_bot⟩
  inf_mem := by rintro ι _ _ _ ⟨A, rfl⟩ ⟨B, rfl⟩; exact ⟨A ⊓ B, P.phi_inf A B⟩
  sup_mem := by rintro ι _ _ _ ⟨A, rfl⟩ ⟨B, rfl⟩; exact ⟨A ⊔ B, P.phi_sup A B⟩
  map_mem := by rintro ι κ _ _ t _ ⟨A, rfl⟩; exact ⟨A.map t, P.phi_map t A⟩
  closedUnderReindexing := by rintro ι κ _ _ t _ ⟨B, rfl⟩; exact ⟨B.comap2 t, P.phi_comap t B⟩

def transportModel : SubmoduleModel.{u} R := SubmoduleModel.of_dist_le2 P.W _ P.isSubmoduleSystem

def hom : M.Hom P.transportModel where
  app _ _ :=
    { toFun A := ⟨P.φ A, A, rfl⟩
      map_sup' A B := Subtype.ext (P.phi_sup A B)
      map_inf' A B := Subtype.ext (P.phi_inf A B)
      map_top' := Subtype.ext P.phi_top
      map_bot' := Subtype.ext P.phi_bot }
  mapComm t A := Subtype.ext (P.phi_map t A)
  comapComm t B := Subtype.ext (P.phi_comap t B)

theorem hom_app_surjective : Surjective (P.hom.app ι) := fun ⟨_, A, e⟩ => ⟨A, Subtype.ext e⟩

theorem hom_app_le_iff_psi_le {A B : M.Sub ι} : P.hom.app ι A ≤ P.hom.app ι B ↔ P.ψ A ≤ P.ψ B := P.phi_le_iff_psi_le

end SubmodulePresentation
end AuxiliaryTheory.SubmoduleOrderRealization
