/- Reading edition
Defines shear renamings that add each odd coordinate to its paired even coordinate, proves
they exist and commute with even–odd group actions, and constructs an involutive digit
reflection swapping even and odd indices.
-/

module

public import P.PrimeCoordinates.E.EvenOddCoordinateActionsAndShears
import P.Auxiliary.P.PartitionPathRenamingInvariance

@[expose] public section

open Filter
open scoped BigOperators
noncomputable section
namespace AuxiliaryTheory.PrimeCoordinates.ShearSymmetry
variable {q : ℕ} {Γ Δ : Type}

theorem rename_mul (g g' : RenamingGroup) (Z : SampleDomain → Γ) : rename2 (g * g') Z = rename2 g (rename2 g' Z) := rfl

theorem digitIndex_injective_iff {a b : ℕ} : digitIndex q a = digitIndex q b ↔ a = b := ⟨fun e => congrArg Prod.snd e, fun e => e ▸ rfl⟩
theorem evenEmbedding_ne_oddEmbedding (a b : ℕ) : evenEmbedding a ≠ oddEmbedding b := by
  change 2 * a ≠ 2 * b + 1
  omega

theorem mem_initialCoordSet_iff {ι : ℕ ↪ ℕ} {d : ℕ} {n : CoordSlot} : n ∈ initialCoordSet q ι d ↔ ∃ l < d, digitIndex q (ι l) = n := by
  simp [initialCoordSet]
theorem odd_digit_not_mem_even_initial (d l : ℕ) : digitIndex q (oddEmbedding l) ∉ initialCoordSet q evenEmbedding d := fun h =>
  let ⟨m, _, e⟩ := mem_initialCoordSet_iff.1 h
  evenEmbedding_ne_oddEmbedding m l (digitIndex_injective_iff.1 e)
theorem disjoint_initialCoordSet_of_avoids {ι : ℕ ↪ ℕ} {I : Finset CoordSlot} (h : ∀ l, digitIndex q (ι l) ∉ I)
    (d : ℕ) : Disjoint I (initialCoordSet q ι d) :=
  Finset.disjoint_right.2 fun _ hn => let ⟨l, _, e⟩ := mem_initialCoordSet_iff.1 hn; e ▸ h l
theorem disjoint_even_odd_initialCoordSet (d d' : ℕ) : Disjoint (initialCoordSet q evenEmbedding d)
    (initialCoordSet q oddEmbedding d') := disjoint_initialCoordSet_of_avoids (odd_digit_not_mem_even_initial d) d'

theorem coord_dependsOn_of_mem {I : Finset CoordSlot} {l : ℕ} (h : digitIndex q l ∈ I) : DependsOn (coord2 q l) (I : Set CoordSlot) :=
  fun _ _ e => by rw [coord2, coord2, e _ h]

theorem renaming_ext_of_agree_coords (hq : 2 ≤ q) {g g' : RenamingGroup} {I : Finset CoordSlot} (hg :
    Renaming g.1 I) (hg' : Renaming g'.1 I)
    (h : ∀ n ∈ I, ∃ l, digitIndex q l = n ∧ rename2 g (coord2 q l) = rename2 g' (coord2 q l)) : g = g' := by
  refine inv_injective (Subtype.ext (Equiv.ext fun ω => funext fun n => ?_))
  by_cases hn : n ∈ I
  · obtain ⟨l, rfl, e⟩ := h n hn
    have hKer : Setoid.ker (coord2 q l) (g.1.symm ω) (g'.1.symm ω) := congrFun e ω
    rw [singleton_copySupport_is_coord hq l] at hKer
    exact PartitionPathRenaming.agree_on_iff.1 hKer _ (Finset.mem_singleton_self _)
  · exact (PartitionPathRenaming.agree_off_iff.1 (hg.inv2.1 ω) n hn).trans (PartitionPathRenaming.agree_off_iff.1
      (hg'.inv2.1 ω) n hn).symm

theorem rename_tripleForm_linear {ι : ℕ ↪ ℕ} {g : RenamingGroup} {a : ℕ →₀ ZMod q} {f : ℕ → SampleDomain → ZMod q}
    (h : ∀ l ∈ a.support, rename2 g (coord2 q (ι l)) = f l) :
    rename2 g (tripleForm q ι a) = fun ω => a.sum fun l c => c * f l ω :=
  funext fun ω => Finset.sum_congr rfl fun l hl => congrArg (a l * ·) (congrFun (h l hl) ω)

theorem nondegenerate_pair_swap [Fintype Γ] [Fintype Δ] {A : SampleDomain → Γ} {B : SampleDomain →
    Δ} (h : Uniform2 (pair2 A B)) : Uniform2 (pair2 B A) :=
  let ⟨hA, hB, hi⟩ := nondegenerate_pair_iff.1 h
  nondegenerate_pair_iff.2 ⟨hB, hA, hi.symm⟩
theorem nondegenerate_update_unimodular [Fintype Γ] [AddCommGroup Γ] {A B : SampleDomain → Γ} (h : Uniform2 (pair2 A B)) :
    Uniform2 (pair2 (fun ω => A ω + B ω) B) :=
  let ⟨hA, hB, hi⟩ := nondegenerate_pair_iff.1 h
  let ⟨hA', hi'⟩ := hi.shearMatrix hA Equiv.addRight
  nondegenerate_pair_iff.2 ⟨hA', hB, hi'⟩
theorem same_law_of_nondegenerate [Fintype Γ] {A B : SampleDomain → Γ} (hA : Uniform2 A) (hB : Uniform2 B) : ApproxEqualJointLaws A B :=
  fun c => (hA.2 c).trans (hB.2 c).symm

def both (q : ℕ) (s : Finset ℕ) : Finset CoordSlot := (s.image fun l => digitIndex q (evenEmbedding l)) ∪ s.image fun l =>
    digitIndex q (oddEmbedding l)
theorem mem_both_iff {s : Finset ℕ} {n : CoordSlot} : n ∈ both q s ↔ ∃ l ∈ s, digitIndex q (evenEmbedding l) = n ∨
    digitIndex q (oddEmbedding l) = n := by
  simp only [both, Finset.mem_union, Finset.mem_image, and_or_left, exists_or]
theorem rename_coord_of_not_mem {g : RenamingGroup} {I : Finset CoordSlot} (hg : Renaming g.1 I) {l : ℕ} (h : digitIndex q l ∉ I) :
    rename2 g (coord2 q l) = coord2 q l :=
  Renaming.rename_eq_of_disjoint hg (Finset.disjoint_singleton_right.2 h) (coord_dependsOn_of_mem (Finset.mem_singleton_self _))

def IsPairShear (q : ℕ) (s : Finset ℕ) (σ : RenamingGroup) : Prop := Renaming σ.1 (both q s) ∧ ∀ l ∈ s,
  rename2 σ (coord2 q (evenEmbedding l)) = (fun ω => coord2 q (evenEmbedding l) ω + coord2 q (oddEmbedding l) ω) ∧
      rename2 σ (coord2 q (oddEmbedding l)) = coord2 q (oddEmbedding l)
theorem isEvenOddShear_iff_isPairShear {p j d : ℕ} {σ : RenamingGroup} : IsEvenOddShear p j d σ ↔
    IsPairShear (p ^ (j + 1)) (Finset.range d) σ := by
  simp only [IsEvenOddShear, IsPairShear, Finset.mem_range]
  rfl

theorem nondegenerate_even_odd_coords [NeZero q] (hq : 2 ≤ q) (s : Finset ℕ) :
    Uniform2 (pair2 (fun ω (l : s) => coord2 q (evenEmbedding l) ω) fun ω (l : s) => coord2 q (oddEmbedding l) ω) := by
  have dep : ∀ ι : ℕ ↪ ℕ, DependsOn (fun ω (l : s) => coord2 q (ι l) ω)
      ((s.image fun l => digitIndex q (ι l) : Finset CoordSlot) : Set CoordSlot) := fun ι _ _ e =>
    funext fun l => coord_dependsOn_of_mem (Finset.mem_image_of_mem (fun l => digitIndex q (ι l)) l.2) e
  refine nondegenerate_pair_iff.2 ⟨nondegenerate_coord_family hq ((Function.Embedding.subtype _).trans evenEmbedding),
    nondegenerate_coord_family hq ((Function.Embedding.subtype _).trans oddEmbedding),
        indep_of_disjoint_supports (dep evenEmbedding) (dep oddEmbedding) ?_⟩
  simp only [Finset.disjoint_left, Finset.mem_image]
  rintro _ ⟨a, -, rfl⟩ ⟨b, -, e⟩
  exact evenEmbedding_ne_oddEmbedding a b (digitIndex_injective_iff.1 e).symm

theorem exists_pairShear [NeZero q] (hq : 2 ≤ q) (s : Finset ℕ) : ∃ σ, IsPairShear q s σ := by
  have E : ∀ l : s, DependsOn (coord2 q (evenEmbedding l)) (both q s : Set CoordSlot) := fun l =>
    coord_dependsOn_of_mem (mem_both_iff.2 ⟨l, l.2, .inl rfl⟩)
  have O : ∀ l : s, DependsOn (coord2 q (oddEmbedding l)) (both q s : Set CoordSlot) := fun l =>
    coord_dependsOn_of_mem (mem_both_iff.2 ⟨l, l.2, .inr rfl⟩)
  obtain ⟨σ, hσ, e⟩ := conj (I := both q s)
    (fun _ _ e => Prod.ext (funext fun l => E l e) (funext fun l => O l e))
    (fun _ _ e => Prod.ext (funext fun l => congrArg₂ (· + ·) (E l e) (O l e)) (funext fun l => O l e))
    (same_law_of_nondegenerate (nondegenerate_even_odd_coords hq s) (nondegenerate_update_unimodular
        (nondegenerate_even_odd_coords hq s)))
  exact ⟨σ, hσ, fun l hl => ⟨funext fun ω => congrFun (congrArg Prod.fst (congrFun e ω)) ⟨l, hl⟩,
    funext fun ω => congrFun (congrArg Prod.snd (congrFun e ω)) ⟨l, hl⟩⟩⟩

namespace IsPairShear
variable {s t : Finset ℕ} {σ σ' : RenamingGroup}

theorem pairShear_rename_even_form (h : IsPairShear q s σ) {a : ℕ →₀ ZMod q} (ha : a.support ⊆ s) :
    rename2 σ (tripleForm q evenEmbedding a) = fun ω => tripleForm q evenEmbedding a ω + tripleForm q oddEmbedding a ω := by
  rw [rename_tripleForm_linear fun l hl => (h.2 l (ha hl)).1]
  simp only [tripleForm, Finsupp.sum, mul_add, Finset.sum_add_distrib]
theorem pairShear_rename_odd_form (h : IsPairShear q s σ) {a : ℕ →₀ ZMod q} (ha : a.support ⊆ s) :
    rename2 σ (tripleForm q oddEmbedding a) = tripleForm q oddEmbedding a :=
  rename_tripleForm_linear fun l hl => (h.2 l (ha hl)).2
end IsPairShear

theorem rename_rho_coord (hq : 2 ≤ q) (ι : ℕ ↪ ℕ) (g : finitaryLinearGroup (ZMod q)) (l : ℕ) :
    rename2 (rho2 q ι g) (coord2 q (ι l)) = tripleForm q ι (g.1 (Finsupp.single l 1)) := by
  rw [← linear_form_single_one, rho_apply_linear_form ι hq]

theorem IsPairShear.commute_even_odd_rho_prod (hq : 2 ≤ q) {d : ℕ} {σ : RenamingGroup} (h :
    IsPairShear q (Finset.range d) σ) {g : finitaryLinearGroup (ZMod q)}
    (hg : finitaryLinearGroup.Support2 g d) : σ * (rho2 q evenEmbedding g * rho2 q oddEmbedding g) =
        rho2 q evenEmbedding g * rho2 q oddEmbedding g * σ := by
  have hRenameLeft := rho_renaming_of_supportedOn evenEmbedding hq hg
  have hOAux2 := rho_renaming_of_supportedOn oddEmbedding hq hg
  have r : Renaming (rho2 q evenEmbedding g * rho2 q oddEmbedding g).1 (both q (Finset.range d)) :=
    (hRenameLeft.mono Finset.subset_union_left).mul (hOAux2.mono Finset.subset_union_right)
  have hLeftCoord : ∀ l < d, rename2 (rho2 q evenEmbedding g * rho2 q oddEmbedding g) (coord2 q (evenEmbedding l)) =
      tripleForm q evenEmbedding (g.1 (Finsupp.single l 1)) :=
    fun l hl => by
      rw [rename_mul, Renaming.rename_eq_of_disjoint hOAux2 (disjoint_even_odd_initialCoordSet d d).symm
          (coord_dependsOn_of_mem (mem_initialCoordSet_iff.2 ⟨l, hl, rfl⟩)),
        rename_rho_coord hq]
  have hRightCoord : ∀ l < d, rename2 (rho2 q evenEmbedding g * rho2 q oddEmbedding g) (coord2 q (oddEmbedding l)) =
      tripleForm q oddEmbedding (g.1 (Finsupp.single l 1)) :=
    fun l hl => by rw [rename_mul, rename_rho_coord hq, Renaming.rename_eq_of_disjoint hRenameLeft
        (disjoint_even_odd_initialCoordSet d d) (linear_form_dependsOn_initial oddEmbedding (hg.2 l hl))]
  refine renaming_ext_of_agree_coords hq (h.1.mul r) (r.mul h.1) fun n hn => ?_
  obtain ⟨l, hl, e | e⟩ := mem_both_iff.1 hn <;> refine ⟨_, e, ?_⟩ <;> have hl' := Finset.mem_range.1 hl
  · rw [rename_mul, hLeftCoord l hl', h.pairShear_rename_even_form (hg.2 l hl'), rename_mul _ σ, (h.2 l hl).1,
      ← hLeftCoord l hl', ← hRightCoord l hl']
    rfl
  · rw [rename_mul, hRightCoord l hl', h.pairShear_rename_odd_form (hg.2 l hl'), rename_mul _ σ, (h.2 l hl).2, hRightCoord l hl']

def coordinateTransform (q d : ℕ) (n : CoordSlot) : CoordSlot :=
  if n.1 = q - 2 ∧ n.2 < 2 * d then (n.1, if n.2 % 2 = 0 then n.2 + 1 else n.2 - 1) else n
theorem reflect_even_digit {d l : ℕ} (h : l < d) : coordinateTransform q d (digitIndex q (evenEmbedding l)) =
    digitIndex q (oddEmbedding l) := by
  refine (ite_eq_left ⟨rfl, show 2 * l < 2 * d by omega⟩).trans (Prod.ext rfl (ite_eq_left ?_))
  exact Nat.mul_mod_right 2 l
theorem reflect_odd_digit {d l : ℕ} (h : l < d) : coordinateTransform q d (digitIndex q (oddEmbedding l)) =
    digitIndex q (evenEmbedding l) := by
  refine (ite_eq_left ⟨rfl, show 2 * l + 1 < 2 * d by omega⟩).trans (Prod.ext rfl (ite_eq_right ?_))
  change ¬(2 * l + 1) % 2 = 0
  omega
theorem reflect_fst (d : ℕ) (n : CoordSlot) : (coordinateTransform q d n).1 = n.1 := by
  by_cases h : n.1 = q - 2 ∧ n.2 < 2 * d
  · rw [show coordinateTransform q d n = _ from ite_eq_left h]
  · rw [show coordinateTransform q d n = _ from ite_eq_right h]
theorem reflect_of_not_mem_both {d : ℕ} {n : CoordSlot} (h : n ∉ both q (Finset.range d)) : coordinateTransform q d n = n := by
  refine ite_eq_right fun hn => h (mem_both_iff.2 ⟨n.2 / 2, Finset.mem_range.2 (by omega), ?_⟩)
  rcases Nat.mod_two_eq_zero_or_one n.2 with e | e
  · exact .inl (Prod.ext hn.1.symm (by change 2 * (n.2 / 2) = n.2; omega))
  · exact .inr (Prod.ext hn.1.symm (by change 2 * (n.2 / 2) + 1 = n.2; omega))
theorem reflect_involutive (q d : ℕ) : Function.Involutive (coordinateTransform q d) := fun n => by
  by_cases hn : n ∈ both q (Finset.range d)
  · obtain ⟨l, hl, rfl | rfl⟩ := mem_both_iff.1 hn <;> rw [Finset.mem_range] at hl
    · rw [reflect_even_digit hl, reflect_odd_digit hl]
    · rw [reflect_odd_digit hl, reflect_even_digit hl]
  · rw [reflect_of_not_mem_both hn, reflect_of_not_mem_both hn]

theorem exists_renaming_swapping_even_odd (hq : 2 ≤ q) (d : ℕ) : ∃ τ : RenamingGroup,
    (∀ g : finitaryLinearGroup (ZMod q), finitaryLinearGroup.Support2 g d → τ * rho2 q evenEmbedding g =
        rho2 q oddEmbedding g * τ) ∧ ∀ l < d,
      (agreeOn {digitIndex q (evenEmbedding l)}).move τ.1 = agreeOn {digitIndex q (oddEmbedding l)} ∧
          (agreeOff {digitIndex q (evenEmbedding l)}).move τ.1 = agreeOff {digitIndex q (oddEmbedding l)} := by
  obtain ⟨t, ht, hTSpec, move⟩ := exists_renaming_of_index_perm (reflect_involutive q d).toPerm
    (fun n => congrArg (· + 2) (reflect_fst d n)) _ fun _ => reflect_of_not_mem_both
  let τ : RenamingGroup := ⟨t, _, ht⟩
  have co : ∀ {a b}, coordinateTransform q d (digitIndex q a) = digitIndex q b → rename2 τ (coord2 q a) =
      coord2 q b := fun {a b} e => funext fun ω => by
    have := hTSpec (t.symm ω) (digitIndex q a)
    rw [t.apply_symm_apply] at this
    exact congrArg Nat.cast (this.symm.trans (congrArg (fun n => (ω n : ℕ)) e))
  refine ⟨τ, fun g hg => ?_, fun l hl => ?_⟩
  · have hRenameLeft := rho_renaming_of_supportedOn evenEmbedding hq hg
    have hOAux2 := rho_renaming_of_supportedOn oddEmbedding hq hg
    refine renaming_ext_of_agree_coords hq (ht.mul (hRenameLeft.mono Finset.subset_union_left))
        ((hOAux2.mono Finset.subset_union_right).mul ht)
      fun n hn => ?_
    obtain ⟨l, hl, e | e⟩ := mem_both_iff.1 hn <;> refine ⟨_, e, ?_⟩ <;> rw [Finset.mem_range] at hl
    · rw [rename_mul, rename_mul, co (reflect_even_digit hl), rename_rho_coord hq, rename_rho_coord hq]
      exact rename_tripleForm_linear fun m hm => co (reflect_even_digit (Finset.mem_range.1 (hg.2 l hl hm)))
    · rw [rename_mul, rename_mul, rename_coord_of_not_mem hRenameLeft (odd_digit_not_mem_even_initial d l), co (reflect_odd_digit hl),
        Renaming.rename_eq_of_disjoint hOAux2 (disjoint_even_odd_initialCoordSet d d).symm (coord_dependsOn_of_mem
            (mem_initialCoordSet_iff.2 ⟨l, hl, rfl⟩))]
  · have := move {digitIndex q (evenEmbedding l)}
    rwa [Finset.image_singleton, Function.Involutive.coe_toPerm, reflect_even_digit hl] at this

end AuxiliaryTheory.PrimeCoordinates.ShearSymmetry
