/- Reading edition
Proves that reindexing coordinates acts functorially on level vectors and that weighted
lattice expressions are stable under bottom, sums of weights, intersections with supports,
weight-respecting maps, joins and finite supported submodules.
-/

module

public import P.CoordinateModels.S.SupportedSubmodulesAndCoordinateFilters

@[expose] public section

open Filter Finsupp
noncomputable section
namespace AuxiliaryTheory.CoordinateModels
open MetricCone AuxiliaryTheory.PrimeCoordinates
variable {p m : ℕ}

abbrev reindex2 (p m : ℕ) (r : ℕ → ℕ) : LevelVector p m →ₗ[ZMod (p ^ (m + 1))] LevelVector p m := Finsupp.lmapDomain _ _ r

theorem reindex_basisVector (r : ℕ → ℕ) (l : ℕ) : reindex2 p m r (basisVector l) = basisVector (r l) := Finsupp.mapDomain_single

theorem reindex_comp (r r' : ℕ → ℕ) : reindex2 p m r ∘ₗ reindex2 p m r' = reindex2 p m (r ∘ r') := (Finsupp.lmapDomain_comp _ _ _ _).symm

theorem reindex_comp_of_leftInverse {r r' : ℕ → ℕ} (h : ∀ l, r (r' l) = l) : reindex2 p m r ∘ₗ reindex2 p m r' = LinearMap.id := by
  rw [reindex_comp, show r ∘ r' = id from funext h, reindex2, Finsupp.lmapDomain_id]

theorem map_reindex_le_supported {B : Condition p m} {S T : Set ℕ} {r : ℕ → ℕ} (hB : B ≤ supportedOn p m S) (h : ∀ l ∈ S, r l ∈ T) :
    B.map (reindex2 p m r) ≤ supportedOn p m T :=
  (Submodule.map_mono hB).trans (map_supportedOn_le fun l hl => reindex_basisVector r l ▸ basisVector_mem_supportedOn (h l hl))

theorem le_supported_univ (B : Condition p m) : B ≤ supportedOn p m Set.univ := fun _ _ =>
    mem_supportedOn_iff.2 fun _ h => absurd trivial h

theorem mem_supported_inter {S T : Set ℕ} {v : LevelVector p m} : v ∈ supportedOn p m (S ∩ T) ↔ v ∈ supportedOn p m S ∧
    v ∈ supportedOn p m T := by
  rw [supportedOn, Finsupp.supported_inter, Submodule.mem_inf]

def respectsWeights (f : LevelVector p m →ₗ[ZMod (p ^ (m + 1))] LevelVector p m) (w w' : ℕ → ℤ) : Prop :=
  ∀ l, f (basisVector l) ∈ supportedOn p m {l' | w' l' = w l}

theorem respectsWeights_reindex {r : ℕ → ℕ} {w w' : ℕ → ℤ} (h : ∀ l, w' (r l) = w l) : respectsWeights (reindex2 p m r) w w' :=
  fun l => reindex_basisVector (p := p) (m := m) r l ▸ basisVector_mem_supportedOn (h l)

theorem respectsWeights.sub2 {f g : LevelVector p m →ₗ[ZMod (p ^ (m + 1))] LevelVector p m} {w w' : ℕ →
    ℤ} (hf : respectsWeights f w w') (hg : respectsWeights g w w') :
    respectsWeights (f - g) w w' := fun l => sub_mem (hf l) (hg l)

theorem respectsWeights.smul {f : LevelVector p m →ₗ[ZMod (p ^ (m + 1))] LevelVector p m} {w w' : ℕ → ℤ} (hf : respectsWeights f w w')
    (c : ZMod (p ^ (m + 1))) : respectsWeights (c • f) w w' := fun l => Submodule.smul_mem _ c (hf l)

variable [Fact p.Prime] {Ω : FiniteRankModel.{0} (PrimeFieldClosure p)} {κ : ℝ} {X : TorusOrbits m Ω κ}

namespace TorusOrbits
variable (X) in
def LatticeExpr (w : ℕ → ℤ) (B : Condition p m) : Prop :=
  B.FG ∧ ∀ k : ℕ →₀ ℤ, B ≤ supportedOn p m {l | k l = w l} → X.levelCompatible k B

namespace LatticeExpr
variable {w w' : ℕ → ℤ} {B B' : Condition p m} {f : LevelVector p m →ₗ[ZMod (p ^ (m + 1))] LevelVector p m}

theorem of_dist_le2 {k : ℕ →₀ ℤ} (hB : B.FG) (e : B ≤ supportedOn p m {l | k l = w l}) (h : X.levelCompatible k B) : X.LatticeExpr w B :=
  ⟨hB, fun _ e' => h.congr hB fun _ hWitness =>
    supportedOn_mono (fun _ hl => hl.1.trans hl.2.symm) (mem_supported_inter.2 ⟨e hWitness, e' hWitness⟩)⟩

theorem of_base {k : ℕ →₀ ℤ} (hB : B.FG) (h : X.levelCompatible k B) : X.LatticeExpr k B :=
  of_dist_le2 hB (fun _ _ => mem_supportedOn_iff.2 fun _ hl => absurd rfl hl) h

theorem base_of_self {k : ℕ →₀ ℤ} (h : X.LatticeExpr k B) : X.levelCompatible k B := h.2 k fun _ _ =>
    mem_supportedOn_iff.2 fun _ hl => absurd rfl hl

theorem congr (h : X.LatticeExpr w B) (e : B ≤ supportedOn p m {l | w l = w' l}) : X.LatticeExpr w' B :=
  ⟨h.1, fun k e' => h.2 k fun _ hWitness =>
    supportedOn_mono (fun _ hl => hl.1.trans hl.2.symm) (mem_supported_inter.2 ⟨e' hWitness, e hWitness⟩)⟩

theorem of_le_const_level (hB : B.FG) {c : ℤ} (e : B ≤ supportedOn p m {l | w l = c}) : X.LatticeExpr w B :=
  ⟨hB, fun _ e' => .of_homogeneous (.inl hB) <| homogeneous_of_le_grade (c := c) fun _ hWitness =>
    supportedOn_mono (fun _ hl => hl.1.trans hl.2) (mem_supported_inter.2 ⟨e' hWitness, e hWitness⟩)⟩

theorem map_const_bot : X.LatticeExpr w ⊥ := of_le_const_level Submodule.fg_bot (c := 0) bot_le

theorem add (h : X.LatticeExpr w B) (h' : X.LatticeExpr w' B) : X.LatticeExpr (w + w') B := by
  obtain ⟨s, hs⟩ := exists_finset_supportedOn_of_fg h.1
  obtain ⟨k, hk⟩ := exists_finsupp_eq_on_finset s w
  obtain ⟨k', hk'⟩ := exists_finsupp_eq_on_finset s w'
  refine of_dist_le2 h.1 (hs.trans (supportedOn_mono fun l hl => ?_))
    ((h.2 k (hs.trans (supportedOn_mono hk))).add (h'.2 k' (hs.trans (supportedOn_mono hk'))))
  exact congrArg₂ (· + ·) (hk l hl) (hk' l hl)

theorem cut2 (h : X.LatticeExpr w B) (T : Set ℕ) : X.LatticeExpr w (B ⊓ supportedOn p m T) := by
  classical
  obtain ⟨s, hs⟩ := exists_finset_supportedOn_of_fg h.1
  obtain ⟨k, hk⟩ := exists_finsupp_eq_on_finset s w
  have e : B ⊓ supportedOn p m (↑(s.filter (· ∉ T)))ᶜ = B ⊓ supportedOn p m T := by
    refine le_antisymm (fun v hWitness => ⟨hWitness.1, ?_⟩) (inf_le_inf_left _ (supportedOn_mono fun l hl => by simp [hl]))
    refine supportedOn_mono (fun l hl => ?_) (mem_supported_inter.2 ⟨hs hWitness.1, hWitness.2⟩)
    by_contra hT
    exact hl.2 (Finset.mem_coe.2 (Finset.mem_filter.2 ⟨hl.1, hT⟩))
  exact of_dist_le2 (fg_of_le2 h.1 inf_le_left) (inf_le_left.trans (hs.trans (supportedOn_mono hk)))
    (e ▸ (h.2 k (hs.trans (supportedOn_mono hk))).cut2 h.1 _)

theorem map_of_disjoint_support (h : X.LatticeExpr w B) {s t : Finset ℕ} (hs : B ≤ supportedOn p m s) (d : Disjoint s t)
    (hf : ∀ l ∈ s, f (basisVector l) ∈ supportedOn p m (t ∩ {l' | w l' = w l})) : X.LatticeExpr w (B.map f) := by
  obtain ⟨k, hk⟩ := exists_finsupp_eq_on_finset (s ∪ t) w
  have hEqOnS : ∀ l ∈ s, k l = w l := fun l hl => hk l (Finset.mem_union_left _ hl)
  have hEqOnT : ∀ l ∈ t, k l = w l := fun l hl => hk l (Finset.mem_union_right _ hl)
  refine of_dist_le2 (h.1.map f) ((Submodule.map_mono hs).trans (map_supportedOn_le fun l hl => ?_))
    (levelCompatible.map_of_disjoint_support h.1 hs (fun l hl => ?_) (fun l hl => ?_) (h.2 k (hs.trans (supportedOn_mono hEqOnS))))
  · exact supportedOn_mono (fun l' hl' => hEqOnT l' hl'.1) (hf l hl)
  · exact supportedOn_mono (fun l' hl' => Finset.disjoint_right.1 d hl'.1) (hf l hl)
  · exact supportedOn_mono (fun l' hl' => (hEqOnT l' hl'.1).trans (hl'.2.trans (hEqOnS l hl).symm)) (hf l hl)

theorem map_of_disjoint_support_reweight (h : X.LatticeExpr w B) {s t : Finset ℕ} (hs : B ≤ supportedOn p m s) (d : Disjoint s t)
    (hf : ∀ l ∈ s, f (basisVector l) ∈ supportedOn p m (t ∩ {l' | w' l' = w l})) : X.LatticeExpr w' (B.map f) := by
  have h₁ : X.LatticeExpr (fun l => if l ∈ s then w l else w' l) B :=
    h.congr (hs.trans (supportedOn_mono fun l (hl : l ∈ s) => (ite_eq_left hl).symm))
  have off : ∀ l ∈ t, (if l ∈ s then w l else w' l) = w' l := fun l hl => ite_eq_right (Finset.disjoint_right.1 d hl)
  refine (h₁.map_of_disjoint_support hs d fun l hl => supportedOn_mono ?_ (hf l hl)).congr ?_
  · exact fun l' hl' => ⟨hl'.1, (off l' hl'.1).trans (hl'.2.trans (ite_eq_left hl).symm)⟩
  · exact (Submodule.map_mono hs).trans (map_supportedOn_le fun l hl => supportedOn_mono (fun l' hl' => off l' hl'.1) (hf l hl))

theorem map (h : X.LatticeExpr w B) (hf : respectsWeights f w w') : X.LatticeExpr w' (B.map f) := by
  obtain ⟨s, hs⟩ := exists_finset_supportedOn_of_fg h.1
  set t := s.biUnion fun l => (f (basisVector l)).support
  set N := (s ∪ t).sup id + 1
  have lt : ∀ l ∈ s ∪ t, l < N := fun l hl => Nat.lt_succ_of_le (Finset.le_sup (f := id) hl)
  have d : ∀ u ⊆ s ∪ t, Disjoint u (s.image (· + N)) := fun u hu => Finset.disjoint_left.2 fun l hl hl' => by
    obtain ⟨l', -, rfl⟩ := Finset.mem_image.1 hl'
    exact absurd (lt _ (hu hl)) (by omega)
  have h₁ : X.LatticeExpr (fun l => w (l - N)) (B.map (reindex2 p m (· + N))) :=
    h.map_of_disjoint_support_reweight hs (d s Finset.subset_union_left) fun l hl => reindex_basisVector (p := p) (m := m) (· + N) l ▸
      basisVector_mem_supportedOn ⟨Finset.mem_image_of_mem _ hl, by simp⟩
  have h₂ : X.LatticeExpr w' ((B.map (reindex2 p m (· + N))).map (f ∘ₗ reindex2 p m (· - N))) := by
    refine h₁.map_of_disjoint_support_reweight (s := s.image (· + N)) (map_reindex_le_supported hs fun l hl =>
        Finset.mem_image_of_mem (· + N) hl)
      (d t Finset.subset_union_right).symm fun l hl => ?_
    obtain ⟨a, ha, rfl⟩ := Finset.mem_image.1 hl
    rw [LinearMap.comp_apply, reindex_basisVector, Nat.add_sub_cancel]
    exact mem_supported_inter.2 ⟨(Finsupp.mem_supported _ _).2
      (Finset.coe_subset.2 (Finset.subset_biUnion_of_mem (fun l => (f (basisVector l)).support) ha)), hf a⟩
  rwa [← Submodule.map_comp, LinearMap.comp_assoc, reindex_comp_of_leftInverse (fun l => Nat.add_sub_cancel l N),
    LinearMap.comp_id] at h₂

theorem sup_of_disjoint (h : X.LatticeExpr w B) (h' : X.LatticeExpr w B') (d : Disjoint B B') : X.LatticeExpr w (B ⊔ B') :=
  ⟨h.1.sup h'.1, fun k e => levelCompatible.sup2 (.inl h.1) (.inl h'.1) d (h.2 k (le_sup_left.trans e))
    (h'.2 k (le_sup_right.trans e))⟩

theorem sup2 (h : X.LatticeExpr w B) (h' : X.LatticeExpr w B') : X.LatticeExpr w (B ⊔ B') := by
  have e₀ : ∀ l, 2 * l / 2 = l := fun l => by omega
  have e₁ : ∀ l, (2 * l + 1) / 2 = l := fun l => by omega
  have h₀ : X.LatticeExpr (fun l => w (l / 2)) (B.map (reindex2 p m (2 * ·))) := h.map (respectsWeights_reindex fun l => by rw [e₀])
  have h₁ : X.LatticeExpr (fun l => w (l / 2)) (B'.map (reindex2 p m (2 * · + 1))) := h'.map (respectsWeights_reindex fun l => by rw [e₁])
  have d : Disjoint (B.map (reindex2 p m (2 * ·))) (B'.map (reindex2 p m (2 * · + 1))) :=
    (Finsupp.disjoint_supported_supported (s := {l | l % 2 = 0}) (t := {l | l % 2 = 1})
      (Set.disjoint_left.2 fun l (a : l % 2 = 0) (b : l % 2 = 1) => by omega)).mono
      (map_reindex_le_supported (le_supported_univ B) fun l _ => show 2 * l % 2 = 0 by omega)
      (map_reindex_le_supported (le_supported_univ B') fun l _ => show (2 * l + 1) % 2 = 1 by omega)
  have key := (h₀.sup_of_disjoint h₁ d).map (w' := w) (respectsWeights_reindex (r := (· / 2)) fun _ => rfl)
  rwa [Submodule.map_sup, ← Submodule.map_comp, ← Submodule.map_comp, reindex_comp_of_leftInverse e₀, reindex_comp_of_leftInverse e₁,
    Submodule.map_id, Submodule.map_id] at key

theorem supported_finset (s : Finset ℕ) : X.LatticeExpr w (supportedOn p m s) := by
  induction s using Finset.induction_on with
  | empty => simpa [supportedOn] using map_const_bot
  | insert a s _ ih =>
    have e : supportedOn p m (insert a s : Finset ℕ) = toFamily2 (basisVector a) ⊔ supportedOn p m s := by
      rw [supportedOn, supportedOn, Finset.coe_insert, Finsupp.supported_eq_span_single, Finsupp.supported_eq_span_single,
        Set.image_insert_eq, Submodule.span_insert]
    rw [e]
    exact (of_le_const_level (Submodule.fg_span_singleton _) (c := w a)
      ((Submodule.span_singleton_le_iff_mem _ _).2 (basisVector_mem_supportedOn rfl))).sup2 ih
end LatticeExpr
end TorusOrbits
end AuxiliaryTheory.CoordinateModels
