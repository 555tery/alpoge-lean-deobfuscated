/- Reading edition
Develops submodules of level vectors supported on index sets, coordinate filtering maps,
unipotent group elements built from square-zero maps, and stability of level-compatible
blocks under filtering and supported linear maps.
-/

module

public import P.CoordinateModels.B.BlockCancellationAndWeightProjection
public import P.CoordinateModels.G.GradedFinitaryCoordinateActions

@[expose] public section

open Filter Finsupp
noncomputable section
namespace AuxiliaryTheory.CoordinateModels
open MetricCone AuxiliaryTheory.PrimeCoordinates
variable {p m : ℕ}

abbrev supportedOn (p m : ℕ) (S : Set ℕ) : Condition p m := Finsupp.supported _ _ S

theorem mem_supportedOn_iff {S : Set ℕ} {v : LevelVector p m} : v ∈ supportedOn p m S ↔ ∀ l, l ∉ S → v l = 0 := Finsupp.mem_supported' _ _

theorem basisVector_mem_supportedOn {S : Set ℕ} {l : ℕ} (h : l ∈ S) : (basisVector l : LevelVector p m) ∈ supportedOn p m S :=
  Finsupp.single_mem_supported _ _ h

theorem supportedOn_mono {S T : Set ℕ} (h : S ⊆ T) : supportedOn p m S ≤ supportedOn p m T := Finsupp.supported_mono h

theorem map_supportedOn_le {S : Set ℕ} {f : LevelVector p m →ₗ[ZMod (p ^ (m + 1))] LevelVector p m} {N : Condition p m}
    (h : ∀ l ∈ S, f (basisVector l) ∈ N) : (supportedOn p m S).map f ≤ N := by
  rw [supportedOn, Finsupp.supported_eq_span_single, Submodule.map_span_le]
  rintro _ ⟨l, hl, rfl⟩
  exact h l hl

theorem map_eq_of_le_ker_sub {B : Condition p m} {f g : LevelVector p m →ₗ[ZMod (p ^ (m + 1))] LevelVector p m} (h : ∀ v ∈ B, f v = g v) :
    B.map f = B.map g :=
  SetLike.coe_injective (Set.image_congr h)

theorem exists_finset_supportedOn_of_fg {B : Condition p m} (h : B.FG) : ∃ s : Finset ℕ, B ≤ supportedOn p m s := by
  obtain ⟨t, rfl⟩ := h
  refine ⟨t.biUnion Finsupp.support, Submodule.span_le.2 fun v hWitness => ?_⟩
  exact (Finsupp.mem_supported _ _).2 (Finset.coe_subset.2 (Finset.subset_biUnion_of_mem Finsupp.support hWitness))

theorem exists_finsupp_eq_on_finset (s : Finset ℕ) (w : ℕ → ℤ) : ∃ k : ℕ →₀ ℤ, ∀ l ∈ s, k l = w l :=
  ⟨Finsupp.indicator s fun l _ => w l, fun _ hl => Finsupp.indicator_of_mem hl _⟩

def restrictedStabilizer (S : Set ℕ) [DecidablePred (· ∈ S)] : LevelVector p m →ₗ[ZMod (p ^ (m + 1))] LevelVector p m where
  toFun := Finsupp.filter (· ∈ S)
  map_add' _ _ := Finsupp.filter_add
  map_smul' _ _ := Finsupp.filter_smul

theorem filterMap_apply (S : Set ℕ) [DecidablePred (· ∈ S)] (v : LevelVector p m) (l : ℕ) :
    restrictedStabilizer S v l = if l ∈ S then v l else 0 := rfl

theorem filter_eq_self_of_mem {S : Set ℕ} [DecidablePred (· ∈ S)] {v : LevelVector p m} (h : v ∈ supportedOn p m S) :
    restrictedStabilizer S v = v := by
  ext l
  rw [filterMap_apply]
  split_ifs with hl
  · rfl
  · exact (mem_supportedOn_iff.1 h l hl).symm

theorem filter_eq_zero_of_mem_compl {S : Set ℕ} [DecidablePred (· ∈ S)] {v : LevelVector p m} (h :
    v ∈ supportedOn p m Sᶜ) : restrictedStabilizer S v = 0 := by
  ext l
  rw [filterMap_apply]
  split_ifs with hl
  · exact mem_supportedOn_iff.1 h l (not_not.2 hl)
  · rfl

theorem eraseCoordinate_apply (a : ℕ) (v : LevelVector p m) (l : ℕ) : consequence_of_common_and_shared a v l =
    if l = a then 0 else v l := by
  by_cases h : l = a <;> simp [consequence_of_common_and_shared, h]

def unipotentOfSquareZero (φ : LevelVector p m →ₗ[ZMod (p ^ (m + 1))] LevelVector p m) (h2 : ∀ v, φ (φ v) =
    0) (h0 : ∀ᶠ l in atTop, φ (basisVector l) = 0) :
    LinearGroup p m :=
  ⟨{ LinearMap.id + φ with
      invFun := fun v => v - φ v
      left_inv := fun v => by simp [h2]
      right_inv := fun v => by simp [h2] },
    h0.mono fun l hl => by
      change basisVector l + φ (basisVector l) = basisVector l
      rw [hl, add_zero]⟩

theorem unipotent_preserves_levels {φ : LevelVector p m →ₗ[ZMod (p ^ (m + 1))] LevelVector p m} (h2 : ∀ v, φ (φ v) = 0)
    (h0 : ∀ᶠ l in atTop, φ (basisVector l) = 0) {k : ℕ →₀ ℤ} (hk : ∀ l, φ (basisVector l) ∈ levelSet p m k (k l)) :
    mapsLevels (unipotentOfSquareZero φ h2 h0) k k := by
  intro c
  have hφ : ∀ v ∈ levelSet p m k c, φ v ∈ levelSet p m k c := fun v hWitness =>
    map_supportedOn_le (S := {l | k l = c}) (fun l (hl : k l = c) => hl ▸ hk l) ⟨v, hWitness, rfl⟩
  refine le_antisymm ?_ fun v hWitness => ⟨v - φ v, sub_mem hWitness (hφ v hWitness), ?_⟩
  · rintro _ ⟨v, hWitness, rfl⟩
    exact add_mem hWitness (hφ v hWitness)
  · exact (unipotentOfSquareZero φ h2 h0).1.apply_symm_apply v

variable [Fact p.Prime] {Ω : FiniteRankModel.{0} (PrimeFieldClosure p)} {κ : ℝ} {X : TorusOrbits m Ω κ}

theorem fg_of_le2 {N N' : Condition p m} (h : N'.FG) (le : N ≤ N') : N.FG := by
  have : NeZero (p ^ (m + 1)) := ⟨pow_ne_zero _ (Fact.out : p.Prime).ne_zero⟩
  exact h.of_le le

namespace TorusOrbits
namespace levelCompatible
variable {k k' : ℕ →₀ ℤ} {B : Condition p m}

theorem congr (hB : B.FG) (e : B ≤ supportedOn p m {l | k l = k' l}) (h : X.levelCompatible k B) : X.levelCompatible k' B := by
  have h0 : X.levelCompatible (k' - k) B := of_homogeneous (.inl hB) <| homogeneous_of_le_grade (c := 0) <|
    e.trans <| supportedOn_mono fun l (hl : k l = k' l) => show (k' - k) l = 0 by simp [hl]
  simpa using h.add h0

theorem map_filter_compl (hB : B.FG) (h : X.levelCompatible k B) (s : Finset ℕ) : X.levelCompatible k (B.map
    (restrictedStabilizer (↑s)ᶜ)) := by
  induction s using Finset.induction_on with
  | empty =>
    have : (restrictedStabilizer (↑(∅ : Finset ℕ))ᶜ : LevelVector p m →ₗ[_] _) = LinearMap.id := by
      ext1 v; ext1; ext l; simp [filterMap_apply]
    rwa [this, Submodule.map_id]
  | insert a s _ ih =>
    have e : (restrictedStabilizer (↑(insert a s))ᶜ : LevelVector p m →ₗ[_] _) =
        consequence_of_common_and_shared a ∘ₗ restrictedStabilizer (↑s)ᶜ := by
      refine LinearMap.ext fun v => Finsupp.ext fun l => ?_
      by_cases hl : l = a <;> simp [filterMap_apply, eraseCoordinate_apply, hl]
    rw [e, Submodule.map_comp]
    refine (ih.proj (hB.map _) a).congr ((hB.map _).map _) ?_
    rintro _ ⟨v, -, rfl⟩
    refine mem_supportedOn_iff.2 fun l hl => ?_
    by_cases hla : l = a
    · simp [eraseCoordinate_apply, hla]
    · exact absurd (Finsupp.erase_ne hla) hl

theorem cut2 (hB : B.FG) (h : X.levelCompatible k B) (s : Finset ℕ) : X.levelCompatible k (B ⊓ supportedOn p m (↑s)ᶜ) := by
  induction s using Finset.induction_on with
  | empty => simpa [supportedOn] using h
  | insert a s _ ih =>
    have e : B ⊓ supportedOn p m (↑(insert a s))ᶜ = B ⊓ supportedOn p m (↑s)ᶜ ⊓ hyp 1 a := by
      ext v
      simp only [Submodule.mem_inf, mem_supportedOn_iff, mem_hyp_one_iff, Set.mem_compl_iff, not_not, Finset.mem_coe,
        Finset.forall_mem_insert]
      tauto
    rw [e]
    refine (ih.inf2 (fg_of_le2 hB inf_le_left) a).congr (fg_of_le2 hB (inf_le_left.trans inf_le_left)) ?_
    rintro v ⟨-, hWitness⟩
    refine mem_supportedOn_iff.2 fun l hl => ?_
    by_cases hla : l = a
    · exact hla ▸ mem_hyp_one_iff.1 hWitness
    · exact absurd (Finsupp.erase_ne hla) hl

theorem map_of_disjoint_support (hB : B.FG) {s : Finset ℕ} (hs : B ≤ supportedOn p m s) {f :
    LevelVector p m →ₗ[ZMod (p ^ (m + 1))] LevelVector p m}
    (hf : ∀ l ∈ s, f (basisVector l) ∈ supportedOn p m (↑s)ᶜ) (hk : ∀ l ∈ s, f (basisVector l) ∈ levelSet p m k (k l))
        (h : X.levelCompatible k B) :
    X.levelCompatible k (B.map f) := by
  set φ : LevelVector p m →ₗ[ZMod (p ^ (m + 1))] LevelVector p m := f ∘ₗ restrictedStabilizer (↑s) with hφ
  have off : ∀ l, l ∉ s → φ (basisVector l) = 0 := fun l hl => by
    rw [hφ, LinearMap.comp_apply, filter_eq_zero_of_mem_compl (basisVector_mem_supportedOn hl), map_zero]
  have on : ∀ v ∈ supportedOn p m s, φ v = f v := fun v hWitness => by rw [hφ, LinearMap.comp_apply, filter_eq_self_of_mem hWitness]
  have im : ∀ v, φ v ∈ supportedOn p m (↑s)ᶜ := fun v =>
    map_supportedOn_le hf ⟨restrictedStabilizer (↑s) v, mem_supportedOn_iff.2 fun l hl => by rw [filterMap_apply, ite_eq_right hl], rfl⟩
  have h2 : ∀ v, φ (φ v) = 0 := fun v => by
    rw [hφ, LinearMap.comp_apply, filter_eq_zero_of_mem_compl (im v), map_zero]
  have h0 : ∀ᶠ l in atTop, φ (basisVector l) = 0 :=
    (eventually_gt_atTop (s.sup id)).mono fun l hl => off l fun hs => (Finset.le_sup (f := id) hs).not_gt hl
  have hk' : ∀ l, φ (basisVector l) ∈ levelSet p m k (k l) := fun l => by
    by_cases hl : l ∈ s
    · exact on _ (basisVector_mem_supportedOn hl) ▸ hk l hl
    · exact off l hl ▸ zero_mem _
  have key : X.levelCompatible k ((B.map (LinearMap.id + φ)).map (restrictedStabilizer (↑s)ᶜ)) :=
    (h.map (unipotent_preserves_levels h2 h0 hk') (.inl hB)).map_filter_compl (hB.map _) s
  rw [← Submodule.map_comp] at key
  refine map_eq_of_le_ker_sub (fun v hWitness => ?_) ▸ key
  change restrictedStabilizer (↑s)ᶜ (v + φ v) = f v
  rw [map_add, filter_eq_self_of_mem (im v), filter_eq_zero_of_mem_compl (by simpa using hs hWitness), zero_add, on v (hs hWitness)]
end levelCompatible
end TorusOrbits
end AuxiliaryTheory.CoordinateModels
