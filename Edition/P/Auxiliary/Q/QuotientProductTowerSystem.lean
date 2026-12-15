/- Reading edition
Builds a submodule system from images of decreasing sequences in a product of quotients
and describes canonical representatives under lattice and matrix operations.
-/

module

public import P.Auxiliary.S.StrictCompletionsOfMeasuredSystems
public import P.Auxiliary.M.MeasuredSubmodulePowersAndRelativeBounds

@[expose] public section

open scoped ENNReal
noncomputable section
namespace AuxiliaryTheory.TowerCompletion
open SubmoduleModel SubmoduleModel.Sub
universe u
variable {R : Type} [CommRing R] {M : SubmoduleModel.{u} R} (P : ℕ → M.Sub Unit) {ι κ : Type}

def nsmul_eq_zero_of_mem_kernel (q : ℕ) : Submodule R M.W := (P q).1.comap (LinearMap.pi fun _ => LinearMap.id)

abbrev QuotientFamily : Type u := ∀ q, M.W ⧸ nsmul_eq_zero_of_mem_kernel P q

def dropUnit (ι : Type) : (ℕ → ι → M.W) →ₗ[R] ι → QuotientFamily P where
  toFun y k q := Submodule.Quotient.mk (y q k)
  map_add' _ _ := rfl
  map_smul' _ _ := rfl

theorem quotientProjection_surjective : Function.Surjective (dropUnit P ι) := fun x => by
  choose y hy using fun q k => Submodule.Quotient.mk_surjective (nsmul_eq_zero_of_mem_kernel P q) (x k q)
  exact ⟨y, funext fun k => funext fun q => hy q k⟩

def towerImage (A : ℕ → M.Sub ι) : Submodule R (ι → QuotientFamily P) :=
  (Submodule.pi Set.univ fun q => (A q).1).map (dropUnit P ι)

theorem quotientProjection_mem_towerImage {A : ℕ → M.Sub ι} {y : ℕ → ι → M.W} (h : ∀ q, y q ∈ (A q).1) :
    dropUnit P ι y ∈ towerImage P A :=
  ⟨y, fun q _ => h q, rfl⟩

variable [Fintype ι] [Fintype κ]

omit [Fintype κ] in
theorem action_quotientProjection (t : Matrix κ ι R) (y : ℕ → ι → M.W) :
    act2 (QuotientFamily P) t (dropUnit P ι y) = dropUnit P κ fun q => act2 M.W t (y q) := by
  funext k q
  simp only [arithmeticAction_apply, Finset.sum_apply, Pi.smul_apply]
  exact (map_sum (nsmul_eq_zero_of_mem_kernel P q).mkQ (fun i => t k i • y q i) Finset.univ).symm

theorem quotientProjection_eq_iff {y z : ℕ → ι → M.W} : dropUnit P ι y = dropUnit P ι z ↔ ∀ q, y q - z q ∈ ((P q).pow ι).1 := by
  simp only [funext_iff, mem_step_iff_fixed]
  exact forall_comm.trans (forall₂_congr fun q k => Submodule.Quotient.eq _)

theorem quotientProjection_mem_towerImage_iff {A : ℕ → M.Sub ι} {y : ℕ → ι → M.W} :
    dropUnit P ι y ∈ towerImage P A ↔ ∀ q, y q ∈ (A q ⊔ (P q).pow ι).1 := by
  constructor
  · rintro ⟨z, hz, e⟩ q
    exact mem_sup2.2 ⟨z q, hz q trivial, _, (quotientProjection_eq_iff P).1 e.symm q, add_sub_cancel _ _⟩
  · intro h
    choose a ha p hp e using fun q => mem_sup2.1 (h q)
    refine ⟨a, fun q _ => ha q, ((quotientProjection_eq_iff P).2 fun q => ?_).symm⟩
    rw [← e, add_sub_cancel_left]
    exact hp q

theorem towerImage_le_iff {A B : ℕ → M.Sub ι} : towerImage P A ≤ towerImage P B ↔ ∀ q, A q ≤ B q ⊔ (P q).pow ι := by
  constructor
  · intro h q y hy
    have hA : ∀ q', (Pi.single q y : ℕ → ι → M.W) q' ∈ (A q').1 := fun q' => by
      by_cases e : q' = q
      · rwa [e, Pi.single_eq_same]
      · rw [Pi.single_eq_of_ne e]
        exact (A q').1.zero_mem
    simpa only [Pi.single_eq_same] using (quotientProjection_mem_towerImage_iff P).1 (h (quotientProjection_mem_towerImage P hA)) q
  · rintro h _ ⟨y, hy, rfl⟩
    exact (quotientProjection_mem_towerImage_iff P).2 fun q => h q (hy q trivial)

theorem towerImage_sup_pow (A : ℕ → M.Sub ι) : towerImage P (fun q => A q ⊔ (P q).pow ι) = towerImage P A :=
  le_antisymm ((towerImage_le_iff P).2 fun _ => le_rfl) ((towerImage_le_iff P).2 fun _ => le_sup_left.trans le_sup_left)

theorem towerImage_bot : towerImage P (fun _ => (⊥ : M.Sub ι)) = ⊥ := by
  refine bot_unique ?_
  rintro _ ⟨y, hy, rfl⟩
  rw [show y = 0 from funext fun q => Sub.mem_bot2.1 (hy q trivial), map_zero]
  exact Submodule.zero_mem _

theorem towerImage_sup (A B : ℕ → M.Sub ι) : towerImage P (fun q => A q ⊔ B q) = towerImage P A ⊔ towerImage P B := by
  refine le_antisymm ?_ (sup_le ((towerImage_le_iff P).2 fun _ => le_sup_left.trans le_sup_left)
    ((towerImage_le_iff P).2 fun _ => le_sup_right.trans le_sup_left))
  rintro _ ⟨y, hy, rfl⟩
  choose a ha b hb e using fun q => mem_sup2.1 (hy q trivial)
  rw [show y = a + b from funext fun q => (e q).symm, map_add]
  exact Submodule.add_mem_sup (quotientProjection_mem_towerImage P ha) (quotientProjection_mem_towerImage P hb)

theorem towerImage_map (t : Matrix κ ι R) (A : ℕ → M.Sub ι) :
    towerImage P (fun q => (A q).map t) = (towerImage P A).map (act2 (QuotientFamily P) t) := by
  refine le_antisymm ?_ ?_
  · rintro _ ⟨y, hy, rfl⟩
    choose a ha e using fun q => mem_map2.1 (hy q trivial)
    exact ⟨_, quotientProjection_mem_towerImage P ha, by rw [action_quotientProjection, funext e]⟩
  · rintro _ ⟨_, ⟨y, hy, rfl⟩, rfl⟩
    rw [action_quotientProjection]
    exact quotientProjection_mem_towerImage P fun q => ⟨_, hy q trivial, rfl⟩

structure IsTower (A : ℕ → M.Sub ι) : Prop where
  anti : Antitone A
  ge : ∀ q, (P q).pow ι ≤ A q

variable {P} {A B : ℕ → M.Sub ι} {C : ℕ → M.Sub κ}

theorem IsTower.sup_pow_eq_self (hA : IsTower P A) (q : ℕ) : A q ⊔ (P q).pow ι = A q := sup_eq_left.2 (hA.ge q)

theorem IsTower.inf2 (hA : IsTower P A) (hB : IsTower P B) : IsTower P fun q => A q ⊓ B q :=
  ⟨hA.anti.inf hB.anti, fun q => le_inf (hA.ge q) (hB.ge q)⟩

theorem IsTower.comap2 (t : Matrix κ ι R) (hC : IsTower P C) : IsTower P fun q => (C q).comap2 t :=
  ⟨fun _ _ h => comap_mono2 t (hC.anti h), fun q => map_le_iff_le_comap2.1 ((map_pow_le t _).trans (hC.ge q))⟩

theorem isTower_sup_pow (hP : Antitone P) (hA : Antitone A) : IsTower P fun q => A q ⊔ (P q).pow ι :=
  ⟨fun _ _ h => sup_le_sup (hA h) (pow_mono (hP h)), fun _ => le_sup_right⟩

theorem towerImage_inf (hA : IsTower P A) (hB : IsTower P B) :
    towerImage P (fun q => A q ⊓ B q) = towerImage P A ⊓ towerImage P B := by
  ext x
  obtain ⟨y, rfl⟩ := quotientProjection_surjective P x
  simp only [Submodule.mem_inf, quotientProjection_mem_towerImage_iff, (hA.inf2 hB).sup_pow_eq_self,
      hA.sup_pow_eq_self, hB.sup_pow_eq_self, mem_inf2, forall_and]

theorem towerImage_comap (t : Matrix κ ι R) (hC : IsTower P C) :
    towerImage P (fun q => (C q).comap2 t) = (towerImage P C).comap (act2 (QuotientFamily P) t) := by
  ext x
  obtain ⟨y, rfl⟩ := quotientProjection_surjective P x
  simp only [Submodule.mem_comap, action_quotientProjection, quotientProjection_mem_towerImage_iff,
      (hC.comap2 t).sup_pow_eq_self, hC.sup_pow_eq_self, mem_comap2]

variable (P) in
def towerSubmodules (ι : Type) : Set (Submodule R (ι → QuotientFamily P)) :=
  {S | ∃ A : ℕ → M.Sub ι, (Antitone fun q => (A q).1) ∧ towerImage P A = S}

theorem exists_tower_of_mem (hP : Antitone P) {S : Submodule R (ι → QuotientFamily P)} (h : S ∈ towerSubmodules P ι) :
    ∃ A, IsTower P A ∧ towerImage P A = S := by
  obtain ⟨A, hA, rfl⟩ := h
  exact ⟨_, isTower_sup_pow hP hA, towerImage_sup_pow P A⟩

theorem isSubmoduleSystem (hP : Antitone P) : IsSubmoduleSystem R (QuotientFamily P) (towerSubmodules P) where
  bot_mem _ _ := ⟨fun _ => ⊥, antitone_const, towerImage_bot P⟩
  inf_mem hS hT := by
    obtain ⟨A, hA, rfl⟩ := exists_tower_of_mem hP hS
    obtain ⟨B, hB, rfl⟩ := exists_tower_of_mem hP hT
    exact ⟨_, (hA.inf2 hB).anti, towerImage_inf hA hB⟩
  sup_mem := by
    rintro _ _ _ _ ⟨A, hA, rfl⟩ ⟨B, hB, rfl⟩
    exact ⟨_, hA.sup hB, towerImage_sup P A B⟩
  map_mem t := by
    rintro _ ⟨A, hA, rfl⟩
    exact ⟨_, fun _ _ h => map_mono2 t (hA h), towerImage_map P t A⟩
  closedUnderReindexing t _ hT := by
    obtain ⟨B, hB, rfl⟩ := exists_tower_of_mem hP hT
    exact ⟨_, (hB.comap2 t).anti, towerImage_comap t hB⟩

abbrev rankStructure (hP : Antitone P) : SubmoduleModel.{u} R := SubmoduleModel.of_dist_le2 (QuotientFamily P)
    (towerSubmodules P) (isSubmoduleSystem hP)

variable (hP : Antitone P)

def mk (A : ℕ → M.Sub ι) (hA : Antitone A) : (rankStructure hP).Sub ι := ⟨towerImage P A, A, hA, rfl⟩

def tow (S : (rankStructure hP).Sub ι) : ℕ → M.Sub ι := (exists_tower_of_mem hP S.2).choose

theorem tow_isTower (S : (rankStructure hP).Sub ι) : IsTower P (tow hP S) := (exists_tower_of_mem hP S.2).choose_spec.1

theorem towerImage_tow (S : (rankStructure hP).Sub ι) : towerImage P (tow hP S) = S.1 := (exists_tower_of_mem hP S.2).choose_spec.2

theorem tow_eq_sup_pow {S : (rankStructure hP).Sub ι} (h : towerImage P A = S.1) (q : ℕ) : tow hP S q = A q ⊔ (P q).pow ι := by
  rw [← towerImage_tow] at h
  refine le_antisymm ((towerImage_le_iff P).1 h.ge q) (sup_le ?_ ((tow_isTower hP S).ge q))
  exact ((towerImage_le_iff P).1 h.le q).trans ((tow_isTower hP S).sup_pow_eq_self q).le

theorem tow_mono {S T : (rankStructure hP).Sub ι} (h : S ≤ T) (q : ℕ) : tow hP S q ≤ tow hP T q := by
  have h' : towerImage P (tow hP S) ≤ towerImage P (tow hP T) := by rwa [towerImage_tow, towerImage_tow]
  exact ((towerImage_le_iff P).1 h' q).trans ((tow_isTower hP T).sup_pow_eq_self q).le

theorem tow_inf (S T : (rankStructure hP).Sub ι) (q : ℕ) : tow hP (S ⊓ T) q = tow hP S q ⊓ tow hP T q := by
  have hS := tow_isTower hP S
  have hT := tow_isTower hP T
  rw [tow_eq_sup_pow hP (A := fun q => tow hP S q ⊓ tow hP T q) (by rw [towerImage_inf hS hT, towerImage_tow, towerImage_tow]; rfl),
    (hS.inf2 hT).sup_pow_eq_self]

theorem tow_comap (t : Matrix κ ι R) (T : (rankStructure hP).Sub κ) (q : ℕ) :
    tow hP (T.comap2 t) q = (tow hP T q).comap2 t := by
  have hT := tow_isTower hP T
  rw [tow_eq_sup_pow hP (A := fun q => (tow hP T q).comap2 t) (by rw [towerImage_comap t hT, towerImage_tow]; rfl),
    (hT.comap2 t).sup_pow_eq_self]

theorem tow_map_sup (t : Matrix κ ι R) (S : (rankStructure hP).Sub ι) (T : (rankStructure hP).Sub κ) (q : ℕ) :
    tow hP (S.map t ⊔ T) q = (tow hP S q).map t ⊔ tow hP T q := by
  rw [tow_eq_sup_pow hP (A := fun q => (tow hP S q).map t ⊔ tow hP T q)
    (by rw [towerImage_sup, towerImage_map, towerImage_tow, towerImage_tow]; rfl), sup_assoc, (tow_isTower hP T).sup_pow_eq_self]

end AuxiliaryTheory.TowerCompletion
