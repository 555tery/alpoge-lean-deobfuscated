/- Reading edition
Constructs an action of linear automorphisms on digit coordinates by pulling back
evaluations and gives a finite support criterion for the resulting permutations to be
renamings.
-/

module

public import P.AdditionalResults.S.SevenModuleAggregateImport

@[expose] public section

open Finsupp
noncomputable section
namespace AuxiliaryTheory.PrimeCoordinates.CoordinateLinearActions
variable {q : ℕ} (ι : ℕ ↪ ℕ)

theorem digitIndex_injective_iff {l l' : ℕ} : digitIndex q l = digitIndex q l' ↔ l = l' := ⟨congrArg Prod.snd, congrArg _⟩

theorem coord_eq_iff (hq : 2 ≤ q) {l : ℕ} {ω ω' : SampleDomain} : coord2 q l ω = coord2 q l ω' ↔
    ω (digitIndex q l) = ω' (digitIndex q l) := by
  refine ⟨fun h => Fin.ext ?_, fun h => by rw [coord2, coord2, h]⟩
  have lt : ∀ ω : SampleDomain, (ω (digitIndex q l) : ℕ) < q := fun ω => (ω (digitIndex q l)).2.trans_eq (Nat.sub_add_cancel hq)
  have := (ZMod.natCast_eq_natCast_iff' _ _ _).1 h
  rwa [Nat.mod_eq_of_lt (lt ω), Nat.mod_eq_of_lt (lt ω')] at this

variable (q) in
def ev (ω : SampleDomain) : (ℕ →₀ ZMod q) →ₗ[ZMod q] ZMod q := linearCombination (ZMod q) fun l => coord2 q (ι l) ω
theorem ev_single_eq (ω : SampleDomain) (l : ℕ) : ev q ι ω (single l 1) = coord2 q (ι l) ω := by simp [ev]
theorem ev_eq_of_truncate_eq {ω ω' : SampleDomain} {a : ℕ →₀ ZMod q} (h : ∀ l ∈ a.support, ω (digitIndex q (ι l)) =
    ω' (digitIndex q (ι l))) :
    ev q ι ω a = ev q ι ω' a :=
  Finsupp.sum_congr fun l hl => by simp only [coord2, h l hl]

open Classical in
def replaceCoordinates (ω : SampleDomain) (x : ℕ → ZMod q) : SampleDomain := fun n =>
  if h : ∃ l, digitIndex q (ι l) = n then Fin.ofNat _ (x h.choose).val else ω n
theorem slice_apply_off_digits (ω : SampleDomain) (x : ℕ → ZMod q) {n : CoordSlot} (h : ∀ l,
    digitIndex q (ι l) ≠ n) : replaceCoordinates ι ω x n = ω n :=
  dite_eq_right (not_exists.2 h)
theorem coord_slice (hq : 2 ≤ q) (ω : SampleDomain) (x : ℕ → ZMod q) (l : ℕ) : coord2 q (ι l) (replaceCoordinates ι ω x) = x l := by
  have : NeZero q := ⟨by omega⟩
  have h : ∃ l', digitIndex q (ι l') = digitIndex q (ι l) := ⟨l, rfl⟩
  have size : SizedIndex.size (digitIndex q (ι l)) = q := Nat.sub_add_cancel hq
  rw [coord2, replaceCoordinates, dite_eq_left h, ι.injective (digitIndex_injective_iff.1 h.choose_spec),
      Fin.val_ofNat, size, ZMod.natCast_mod,
    ZMod.natCast_zmod_val]
theorem point_ext_coords_and_complement (hq : 2 ≤ q) {ω ω' : SampleDomain} (h : ∀ l, coord2 q (ι l) ω = coord2 q (ι l) ω')
    (h' : ∀ n, (∀ l, digitIndex q (ι l) ≠ n) → ω n = ω' n) : ω = ω' := by
  funext n
  by_cases hn : ∃ l, digitIndex q (ι l) = n
  · obtain ⟨l, rfl⟩ := hn
    exact (coord_eq_iff hq).1 (h l)
  · exact h' n (not_exists.1 hn)

def pull (f : Module.End (ZMod q) (ℕ →₀ ZMod q)) (ω : SampleDomain) : SampleDomain := replaceCoordinates ι ω fun l =>
    ev q ι ω (f (single l 1))
theorem ev_pull (hq : 2 ≤ q) (f : Module.End (ZMod q) (ℕ →₀ ZMod q)) (ω : SampleDomain) (a : ℕ →₀ ZMod q) :
    ev q ι (pull ι f ω) a = ev q ι ω (f a) := by
  refine LinearMap.congr_fun (f := ev q ι (pull ι f ω)) (g := ev q ι ω ∘ₗ f) (lhom_ext' fun l => ?_) a
  ext
  simp [ev_single_eq, pull, coord_slice ι hq]
theorem pull_one (hq : 2 ≤ q) (ω : SampleDomain) : pull ι (1 : Module.End (ZMod q) _) ω = ω :=
  point_ext_coords_and_complement ι hq (fun l => by rw [← ev_single_eq, ev_pull ι hq, Module.End.one_apply,
      ev_single_eq]) fun _ => slice_apply_off_digits ι _ _
theorem pull_mul (hq : 2 ≤ q) (f f' : Module.End (ZMod q) (ℕ →₀ ZMod q)) (ω : SampleDomain) :
    pull ι (f * f') ω = pull ι f' (pull ι f ω) := by
  refine point_ext_coords_and_complement ι hq (fun l => ?_) fun n hn => ?_
  · rw [← ev_single_eq, ← ev_single_eq, ev_pull ι hq, ev_pull ι hq, ev_pull ι hq, Module.End.mul_apply]
  · rw [pull, pull, pull, slice_apply_off_digits ι _ _ hn, slice_apply_off_digits ι _ _ hn, slice_apply_off_digits ι _ _ hn]

def act2 (hq : 2 ≤ q) : ((ℕ →₀ ZMod q) ≃ₗ[ZMod q] (ℕ →₀ ZMod q)) →* Equiv.Perm SampleDomain where
  toFun g :=
    { toFun := pull ι g.symm.toLinearMap
      invFun := pull ι g.toLinearMap
      left_inv ω := by rw [← pull_mul ι hq, Module.End.mul_eq_comp, g.symm_comp]; exact pull_one ι hq ω
      right_inv ω := by rw [← pull_mul ι hq, Module.End.mul_eq_comp, g.comp_symm]; exact pull_one ι hq ω }
  map_one' := Equiv.ext (pull_one ι hq)
  map_mul' g h := Equiv.ext (pull_mul ι hq h.symm.toLinearMap g.symm.toLinearMap)
theorem ev_arithmeticAction_symm (hq : 2 ≤ q) (g : (ℕ →₀ ZMod q) ≃ₗ[ZMod q] (ℕ →₀ ZMod q)) (ω : SampleDomain) (a : ℕ →₀ ZMod q) :
    ev q ι ((act2 ι hq g).symm ω) a = ev q ι ω (g a) := ev_pull ι hq _ ω a
theorem arithmeticAction_symm_off_digits (hq : 2 ≤ q) (g : (ℕ →₀ ZMod q) ≃ₗ[ZMod q] (ℕ →₀ ZMod q)) (ω : SampleDomain) {n : CoordSlot}
    (h : ∀ l, digitIndex q (ι l) ≠ n) : (act2 ι hq g).symm ω n = ω n :=
  slice_apply_off_digits ι ω (fun l => ev q ι ω (g (single l 1))) h

theorem renaming_of_ev_and_basis_support (hq : 2 ≤ q) {π : Equiv.Perm SampleDomain} {g : (ℕ →₀ ZMod q) → ℕ →₀ ZMod q}
    (forms2 : ∀ ω a, ev q ι (π.symm ω) a = ev q ι ω (g a)) (other : ∀ ω n, (∀ l, digitIndex q (ι l) ≠ n) → π.symm ω n = ω n)
    {T : Finset ℕ} (eventually_low_gap_top : ∀ l ∉ T, g (single l 1) = single l 1) (controlled_approx_of_same_point :
        ∀ l ∈ T, (g (single l 1)).support ⊆ T) :
    Renaming π (T.image fun l => digitIndex q (ι l)) := by
  refine Renaming.inv2 (g := π.symm) ⟨fun ω => funext fun ⟨n, hn⟩ => ?_, fun ω ω' h => funext fun ⟨n, hn⟩ => ?_⟩
  · by_cases e : ∃ l, digitIndex q (ι l) = n
    · obtain ⟨l, rfl⟩ := e
      refine (coord_eq_iff hq).1 ?_
      rw [← ev_single_eq, forms2, eventually_low_gap_top l fun hl => hn (Finset.mem_image_of_mem _ hl), ev_single_eq]
    · exact other ω n (not_exists.1 e)
  · obtain ⟨l, hl, rfl⟩ := Finset.mem_image.1 hn
    refine (coord_eq_iff hq).1 ?_
    rw [← ev_single_eq, ← ev_single_eq, forms2, forms2]
    exact ev_eq_of_truncate_eq ι fun k hk => congrFun h ⟨_, Finset.mem_image_of_mem _ (controlled_approx_of_same_point l hl hk)⟩

end AuxiliaryTheory.PrimeCoordinates.CoordinateLinearActions
