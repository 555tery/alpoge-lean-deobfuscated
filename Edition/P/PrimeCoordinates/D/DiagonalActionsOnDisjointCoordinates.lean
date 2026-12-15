/- Reading edition
Constructs a homomorphism acting identically on each selected coordinate copy and fixing
the remaining basis vectors, then establishes compatibility with the dual action.
-/

module

public import P.PrimeCoordinates.F.FinitaryLinearActionsAndDuality

@[expose] public section

noncomputable section
namespace AuxiliaryTheory.PrimeCoordinates.NormalizedScaling
variable {p : ℕ} [Fact p.Prime] {L : Type} {ι ι' : ℕ ↪ ℕ}

theorem linearMap_ext_basis {V : Type} [AddCommGroup V] [Module (ZMod p) V] {f g : CoordSpace p →ₗ[ZMod p] V}
    (h : ∀ n, f (e p n) = g (e p n)) : f = g := Finsupp.lhom_ext' fun n => LinearMap.ext_ring (h n)

theorem embedForm_basis_zero_of_notMem_range (φ : CoordDual p) {n : ℕ} (h : n ∉ Set.range ι) : embedForm ι φ (e p n) = 0 := by
  have : Finsupp.lcomapDomain (M := ZMod p) (R := ZMod p) ι ι.injective (e p n) = 0 := by
    ext m
    exact Finsupp.single_eq_of_ne fun e => h ⟨m, e⟩
  rw [embedForm, LinearMap.comp_apply, this, map_zero]

theorem embedForm_embedVector_of_disjoint (h : Disjoint (Set.range ι) (Set.range ι')) (φ : CoordDual p) (v : CoordSpace p) :
    embedForm ι φ (embedVector ι' v) = 0 :=
  LinearMap.congr_fun (f := embedForm ι φ ∘ₗ embedVector ι') (g := 0) (linearMap_ext_basis fun n => by
    rw [LinearMap.comp_apply, embedVector_e]
    exact embedForm_basis_zero_of_notMem_range φ (Set.disjoint_right.1 h ⟨n, rfl⟩)) v

theorem embedVector_ne_zero {v : CoordSpace p} (h : v ≠ 0) : embedVector ι v ≠ 0 := fun e =>
    h (map_injective2 ι (e.trans (map_zero _).symm))

theorem fix_embedVector_of_fix_basis {g : finitaryGL p} (h : ∀ n, g.1 (e p (ι n)) = e p (ι n)) (v : CoordSpace p) :
    g.1 (embedVector ι v) = embedVector ι v :=
  LinearMap.congr_fun (f := g.1.toLinearMap ∘ₗ embedVector ι) (g := embedVector ι) (linearMap_ext_basis fun n => by simpa using h n) v

def IsDiagonalCopyAction (t : L → ℕ ↪ ℕ) (s : Finset L) (δ : finitaryGL p →* finitaryGL p) : Prop := ∀ g,
  (∀ l ∈ s, ∀ v, (δ g).1 (embedVector (t l) v) = embedVector (t l) (g.1 v)) ∧
    ∀ n, (∀ l ∈ s, n ∉ Set.range (t l)) → (δ g).1 (e p n) = e p n

abbrev IsAdmissible4 (t : L → ℕ ↪ ℕ) : Prop := Pairwise fun a b => Disjoint (Set.range (t a)) (Set.range (t b))

theorem exists_nat_cutoff_of_le_atTop {t : L → ℕ ↪ ℕ} (ht : IsAdmissible4 t) (s : Finset L) : ∃ δ :
    finitaryGL p →* finitaryGL p, IsDiagonalCopyAction t s δ := by
  classical
  induction s using Finset.induction_on with
  | empty => exact ⟨1, fun g => ⟨by simp, fun _ _ => rfl⟩⟩
  | insert a s ha ih =>
    obtain ⟨δ, hδ⟩ := ih
    have ne : ∀ l ∈ s, a ≠ l := fun l hl e => ha (e ▸ hl)
    have new : ∀ g v, (δ g).1 (embedVector (t a) v) = embedVector (t a) v := fun g => fix_embedVector_of_fix_basis fun n =>
      (hδ g).2 _ fun l hl => Set.disjoint_left.1 (ht (ne l hl)) ⟨n, rfl⟩
    have hFixesEach : ∀ g, ∀ l ∈ s, ∀ v, (reindexHom p (t a) g).1 (embedVector (t l) v) = embedVector (t l) v :=
        fun g l hl => fix_embedVector_of_fix_basis fun n =>
      reindexHom_e_of_notMem_range _ g (Set.disjoint_right.1 (ht (ne l hl)) ⟨n, rfl⟩)
    have comm : ∀ g h, Commute (reindexHom p (t a) g) (δ h) := fun g h =>
      Subtype.ext (LinearEquiv.toLinearMap_injective (linearMap_ext_basis fun n => by
        change (reindexHom p (t a) g).1 ((δ h).1 _) = (δ h).1 ((reindexHom p (t a) g).1 _)
        by_cases h₁ : n ∈ Set.range (t a)
        · obtain ⟨m, rfl⟩ := h₁
          rw [← embedVector_e, new, reindexHom_embedVector, new]
        by_cases h₂ : ∃ l ∈ s, n ∈ Set.range (t l)
        · obtain ⟨l, hl, m, rfl⟩ := h₂
          rw [← embedVector_e, (hδ h).1 l hl, hFixesEach g l hl, hFixesEach g l hl, (hδ h).1 l hl]
        · have := (hδ h).2 n (by simpa using h₂)
          rw [this, reindexHom_e_of_notMem_range _ g h₁, this]))
    refine ⟨MonoidHom.mk' (fun g => reindexHom p (t a) g * δ g) fun g h => ?_, fun g => ⟨fun l hl v => ?_, fun n hn => ?_⟩⟩
    · rw [map_mul, map_mul, (comm h g).mul_mul_mul_comm]
    · change (reindexHom p (t a) g).1 ((δ g).1 _) = _
      rcases Finset.mem_insert.1 hl with rfl | hl
      · rw [new, reindexHom_embedVector]
      · rw [(hδ g).1 l hl, hFixesEach g l hl]
    · change (reindexHom p (t a) g).1 ((δ g).1 _) = _
      rw [(hδ g).2 n fun l hl => hn l (Finset.mem_insert_of_mem hl), reindexHom_e_of_notMem_range _ g (hn a (Finset.mem_insert_self a s))]

theorem IsDiagonalCopyAction.dualAction [Fintype L] {t : L → ℕ ↪ ℕ} (ht : IsAdmissible4 t) {δ :
    finitaryGL p →* finitaryGL p} (h : IsDiagonalCopyAction t Finset.univ δ)
    (g : finitaryGL p) (l : L) (φ : CoordDual p) : dualAction (δ g) (embedForm (t l) φ) = embedForm (t l)
        (dualAction g φ) := linearMap_ext_basis fun n => by
  have inv : ∀ v, (δ g).1.symm v = (δ g⁻¹).1 v := fun v => by rw [map_inv]; rfl
  change embedForm (t l) φ ((δ g).1.symm _) = _
  rw [inv]
  by_cases h₁ : ∃ l', n ∈ Set.range (t l')
  · obtain ⟨l', m, rfl⟩ := h₁
    rw [← embedVector_e, (h g⁻¹).1 l' (Finset.mem_univ _)]
    rcases eq_or_ne l l' with rfl | ne
    · rw [embedForm_embedVector, embedForm_embedVector]; rfl
    · rw [embedForm_embedVector_of_disjoint (ht ne), embedForm_embedVector_of_disjoint (ht ne)]
  · rw [(h g⁻¹).2 n fun l' _ h' => h₁ ⟨l', h'⟩, embedForm_basis_zero_of_notMem_range _ fun h' => h₁ ⟨l, h'⟩,
      embedForm_basis_zero_of_notMem_range _ fun h' => h₁ ⟨l, h'⟩]

end AuxiliaryTheory.PrimeCoordinates.NormalizedScaling
