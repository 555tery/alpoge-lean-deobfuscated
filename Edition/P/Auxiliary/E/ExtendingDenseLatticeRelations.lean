/- Reading edition
Extends dense relations preserving joins and valuations to lattice homomorphisms and
obtains dimension-preserving system morphisms when the relations also respect top and
matrix images.
-/

module

public import P.Auxiliary.R.RelativeMeasureAndDimensionIdentities
public import P.Auxiliary.D.DenseExtensionsBetweenValuedLattices

@[expose] public section

open Filter Topology
noncomputable section
namespace AuxiliaryTheory.ScalarExtension
open ValuedLattice SubmoduleModel FiniteRankModel
universe u

section Lattice
variable {L L' : Type*} [Lattice L] [ValuedLattice L] [Lattice L'] [ValuedLattice L'] {P : L → L' → Prop}

theorem exists_dist_le_for_related_points (iso : ∀ {a a' b b'}, P a a' → P b b' → dist2 a' b' = dist2 a b)
    (dense : ∀ a, a ∈ valClosure {b | ∃ b', P b b'}) (a : L) : ∃ c : L', ∀ x x', P x x' → dist2 c x' ≤ dist2 a x := by
  choose b hb controlled_approx_of_same_point using fun n : ℕ => dense a (1 / ((n : ℝ) + 1)) Nat.one_div_pos_of_nat
  choose b' hb' using hb
  have lim : Tendsto (fun n : ℕ => 1 / ((n : ℝ) + 1)) atTop (𝓝 0) := tendsto_one_div_add_atTop_nhds_zero_nat
  obtain ⟨c, hc⟩ := exists_limit_of_cauchy b' fun ε hε => by
    obtain ⟨k, hk⟩ := eventually_atTop.1 (lim.eventually_lt_const (half_pos hε))
    refine ⟨k, fun m hm n hn => ?_⟩
    rw [iso (hb' m) (hb' n)]
    linarith [valDist_triangle (b m) a (b n), valDist_comm (b m) a, controlled_approx_of_same_point m,
        controlled_approx_of_same_point n, hk m hm, hk n hn]
  refine ⟨c, fun x x' hx => ?_⟩
  have lim' := (hc.add lim).add_const (dist2 a x)
  rw [add_zero, zero_add] at lim'
  refine ge_of_tendsto' lim' fun n => ?_
  linarith [iso (hb' n) hx, valDist_triangle c (b' n) x', valDist_comm c (b' n), valDist_triangle (b n) a x,
      valDist_comm (b n) a, controlled_approx_of_same_point n]

theorem exists_lattice_hom_of_dense_relation (val_eq : ∀ {a a'}, P a a' → val a' = val a)
    (sup : ∀ {a a' b b'}, P a a' → P b b' → P (a ⊔ b) (a' ⊔ b')) (dense : ∀ a, a ∈ valClosure {b | ∃ b', P b b'}) :
    ∃ f : LatticeHom L L', (∀ a a', P a a' → f a = a') ∧ ∀ a, val (f a) = val a := by
  have iso : ∀ {a a' b b'}, P a a' → P b b' → dist2 a' b' = dist2 a b := fun {a a' b b'} ha hb => by
    simp only [dist2]
    linarith [val_sup_add_val_inf2 a b, val_sup_add_val_inf2 a' b', val_eq ha, val_eq hb, val_eq (sup ha hb)]
  choose f hf using exists_dist_le_for_related_points iso dense
  have ext : ∀ a a', P a a' → f a = a' := fun a a' h =>
    eq_of_valDist_eq_zero (le_antisymm ((hf a a a' h).trans_eq (valDist_self a)) (valDist_nonneg _ _))
  have distBound2 : ∀ a b, dist2 (f a) (f b) ≤ dist2 a b := fun a b => le_of_forall_pos_le_add fun ε hε => by
    obtain ⟨x, ⟨x', hx⟩, controlled_approx_of_same_point⟩ := dense b (ε / 2) (half_pos hε)
    linarith [valDist_triangle (f a) x' (f b), valDist_comm x' (f b), hf a x x' hx, hf b x x' hx, valDist_triangle a b x]
  have hValPreserved : ∀ a, val (f a) = val a := fun a => by
    refine sub_eq_zero.1 (abs_nonpos_iff.1 (le_of_forall_pos_le_add fun ε hε => ?_))
    obtain ⟨x, ⟨x', hx⟩, controlled_approx_of_same_point⟩ := dense a (ε / 2) (half_pos hε)
    have h₁ := abs_le.1 (abs_val_sub_le_valDist (f a) x')
    have h₂ := abs_le.1 (abs_val_sub_le_valDist a x)
    rw [abs_le]
    constructor <;> linarith [hf a x x' hx, val_eq hx]
  have hsup : ∀ a b, f (a ⊔ b) = f a ⊔ f b := fun a b => by
    refine eq_of_agree_on_dense dense (f := fun a => f (a ⊔ b)) (g := fun a => f a ⊔ f b)
      (fun _ _ => (distBound2 _ _).trans (valDist_sup_le ..)) (fun _ _ => (valDist_sup_le ..).trans (distBound2 _ _)) ?_ a
    rintro a ⟨a', ha⟩
    simp only [sup_comm a, sup_comm (f a)]
    refine eq_of_agree_on_dense dense (f := fun b => f (b ⊔ a)) (g := fun b => f b ⊔ f a)
      (fun _ _ => (distBound2 _ _).trans (valDist_sup_le ..)) (fun _ _ => (valDist_sup_le ..).trans (distBound2 _ _)) ?_ b
    rintro b ⟨b', hb⟩
    rw [ext _ _ (sup hb ha), ext _ _ ha, ext _ _ hb]
  have mono : Monotone f := OrderHomClass.mono (⟨f, hsup⟩ : SupHom L L')
  refine ⟨⟨⟨f, hsup⟩, fun a b => eq_of_le_of_val_le (mono.map_inf_le a b) ?_⟩, ext, hValPreserved⟩
  have h := val_sup_add_val_inf2 (f a) (f b)
  rw [← hsup, hValPreserved, hValPreserved, hValPreserved] at h
  change val (f a ⊓ f b) ≤ val (f (a ⊓ b))
  linarith [hValPreserved (a ⊓ b), val_sup_add_val_inf2 a b]
end Lattice

variable {R : Type} [CommRing R] {N N' : FiniteRankModel.{u} R}

theorem dim_comap_of_card_succ {ι κ : Type} [Fintype ι] [Fintype κ] (t : Matrix κ ι R) (B : N.Sub κ) :
    size2 (B.comap2 t : N.Sub ι) = size2 (⊤ : N.Sub ι) + size2 B - size2 ((⊤ : N.Sub ι).map t ⊔ B : N.Sub κ) := by
  have e := congrArg ENNReal.toReal (N.rel_map t ⊤ B)
  rw [rel_toReal_eq_dim_sub le_sup_right, rel_toReal_eq_dim_sub le_top] at e
  linarith

theorem exists_dim_preserving_hom_of_dense {P : ∀ (ι : Type) [Fintype ι], N.Sub ι → N'.Sub ι → Prop}
    (mass_eq : ∀ {ι} [Fintype ι] {A A'}, P ι A A' → size2 A' = size2 A) (top : ∀ ι [Fintype ι], P ι ⊤ ⊤)
    (sup : ∀ {ι} [Fintype ι] {A A' B B'}, P ι A A' → P ι B B' → P ι (A ⊔ B) (A' ⊔ B'))
    (map : ∀ {ι κ} [Fintype ι] [Fintype κ] (t : Matrix κ ι R) {A A'}, P ι A A' → P κ (A.map t) (A'.map t))
    (dense : ∀ ι [Fintype ι] (A : N.Sub ι), A ∈ valClosure {B | ∃ B', P ι B B'}) :
    ∃ χ : N.toSubmoduleModel.Hom N'.toSubmoduleModel, PreservesDim χ ∧ ∀ ι [Fintype ι] A A', P ι A A' → χ.app ι A = A' := by
  choose f ext hlg using fun (ι : Type) [Fintype ι] =>
    exists_lattice_hom_of_dense_relation (L := N.Sub ι) (L' := N'.Sub ι) (P := P ι) mass_eq sup (dense ι)
  replace hlg : ∀ ι [Fintype ι] (A : N.Sub ι), size2 (f ι A) = size2 A := hlg
  have distBound2 : ∀ ι [Fintype ι] (A B : N.Sub ι), dist2 (f ι A) (f ι B) ≤ dist2 A B := fun ι _ =>
    valDist_map_le (OrderHomClass.mono (f ι)) (hlg ι)
  have hMatrixSubProp : ∀ {ι κ} [Fintype ι] [Fintype κ] (t : Matrix κ ι R) (A : N.Sub ι),
      f κ (A.map t) = (f ι A).map t := fun {ι κ} _ _ t => by
    refine eq_of_agree_on_dense (L := N.Sub ι) (L' := N'.Sub κ) (dense ι) (fun A B => ?_) (fun A B => ?_) ?_
    · exact (distBound2 κ (A.map t) (B.map t)).trans (dist_map_le2 t A B)
    · exact (dist_map_le2 t (f ι A) (f ι B)).trans (distBound2 ι A B)
    · rintro A ⟨A', h⟩
      rw [ext κ _ _ (map t h), ext ι _ _ h]
  have htop : ∀ ι [Fintype ι], f ι ⊤ = ⊤ := fun ι _ => ext ι _ _ (top ι)
  have hbot : ∀ ι [Fintype ι], f ι ⊥ = ⊥ := fun ι _ => CompleteValuedLattice.eq_bot_of_val_nonpos ((hlg ι ⊥).trans dim_bot).le
  have hcomap : ∀ {ι κ} [Fintype ι] [Fintype κ] (t : Matrix κ ι R) (B : N.Sub κ),
      f ι (B.comap2 t) = (f κ B).comap2 t := fun {ι κ} _ _ t B => by
    refine eq_of_le_of_dim_le (Sub.map_le_iff_le_comap2.1 ?_) (le_of_eq ?_)
    · rw [← hMatrixSubProp]
      exact OrderHomClass.mono (f κ) (Sub.map_comap_le2 t B)
    · have e : f κ ((⊤ : N.Sub ι).map t ⊔ B) = (⊤ : N'.Sub ι).map t ⊔ f κ B := by
        rw [← htop, ← hMatrixSubProp]
        exact SupHomClass.map_sup (f κ) _ B
      rw [dim_comap_of_card_succ, ← e, ← htop, hlg, hlg, hlg, hlg, dim_comap_of_card_succ]
  exact ⟨⟨fun ι _ => ⟨f ι, htop ι, hbot ι⟩, hMatrixSubProp, hcomap⟩, hlg, ext⟩

end AuxiliaryTheory.ScalarExtension
