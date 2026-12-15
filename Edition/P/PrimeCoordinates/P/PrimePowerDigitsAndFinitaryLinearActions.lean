/- Reading edition
Develops base-p digit arithmetic and carry formulas, constructs finitary linear actions on
coordinates, and proves uniformity of linear forms whose coefficient vectors are
independent modulo p.
-/

module

public import P.AdditionalResults.S.SevenModuleAggregateImport
import P.PrimeCoordinates.L.LinearPullbacksOnDigitCoordinates
import P.PrimeCoordinates.S.ScalarReductionAndAutomorphismLifting
import P.PrimeCoordinates.R.RestrictedRowReductionOverLocalRings

@[expose] public section

open Filter
open scoped BigOperators
set_option linter.unusedSectionVars false
noncomputable section
namespace AuxiliaryTheory.PrimeCoordinates

section Digits
variable (p : ℕ)
def reduce2 (j : ℕ) {q : ℕ} (x : ZMod q) : ZMod (p ^ j) := (x.val : ZMod (p ^ j))
def slotCompression (i : ℕ) {q : ℕ} (x : ZMod q) : ZMod p := ((x.val / p ^ i : ℕ) : ZMod p)
def down3 (j : ℕ) (x : ZMod (p ^ (j + 1))) : ZMod (p ^ j) := ((x.val / p : ℕ) : ZMod (p ^ j))
def up (j : ℕ) (x : ZMod (p ^ j)) : ZMod (p ^ (j + 1)) := ((p * x.val : ℕ) : ZMod (p ^ (j + 1)))
variable {p} [Fact p.Prime]
private theorem reduce_eq_castHom_aux {j n : ℕ} (h : j ≤ n) (x : ZMod (p ^ n)) :
    reduce2 p j x = ZMod.castHom (pow_dvd_pow p h) (ZMod (p ^ j)) x := by
  rw [reduce2, ZMod.natCast_val, ZMod.castHom_apply]
private theorem prime_pos : 0 < p := (Fact.out : p.Prime).pos
private theorem reduce_natCast {j n : ℕ} (h : j ≤ n) (v : ℕ) : reduce2 p j (v : ZMod (p ^ n)) = v := by
  rw [reduce_eq_castHom_aux h, map_natCast]
private theorem val_reduce (j : ℕ) {q : ℕ} (x : ZMod q) : (reduce2 p j x).val = x.val % p ^ j := ZMod.val_natCast _ _
private theorem digit_val (i : ℕ) {q : ℕ} (x : ZMod q) : (slotCompression p i x).val = x.val / p ^ i % p := ZMod.val_natCast _ _
private theorem down_val (j : ℕ) (x : ZMod (p ^ (j + 1))) : (down3 p j x).val = x.val / p :=
  ZMod.val_cast_of_lt (Nat.div_lt_of_lt_mul (by rw [← pow_succ']; exact x.val_lt))
private theorem digit_natCast {i n : ℕ} (h : i < n) (v : ℕ) : slotCompression p i (v : ZMod (p ^ n)) = (v / p ^ i : ℕ) := by
  obtain ⟨k, rfl⟩ := Nat.exists_eq_add_of_lt h
  rw [slotCompression, ZMod.val_natCast, add_assoc, pow_add, Nat.mod_mul_right_div_self, ZMod.natCast_eq_natCast_iff',
    Nat.mod_mod_of_dvd _ (dvd_pow_self p k.succ_ne_zero)]
private theorem down_natCast (j v : ℕ) : down3 p j (v : ZMod (p ^ (j + 1))) = (v / p : ℕ) := by
  rw [down3, ZMod.val_natCast, pow_succ', Nat.mod_mul_right_div_self, ZMod.natCast_mod]
private def residueHom (p n : ℕ) : ZMod (p ^ (n + 1)) →+* ZMod p := ZMod.castHom (dvd_pow_self p n.succ_ne_zero) (ZMod p)
private theorem digit_zero_eq_residueHom {n : ℕ} (x : ZMod (p ^ (n + 1))) : slotCompression p 0 x = residueHom p n x := by
  rw [slotCompression, pow_zero, Nat.div_one, ZMod.natCast_val, residueHom, ZMod.castHom_apply]
private theorem balanced_comp_bijective {Γ Δ Θ : Type} [Fintype Γ] [Fintype Δ] [Fintype Θ] {e : Γ → Δ} {f : Δ → Θ}
    (he : Function.Bijective e) (hf : isBalancedMap f) : isBalancedMap fun a => f (e a) := fun c => by
  rw [Fintype.card_of_bijective he, ← hf c]
  exact congrArg (· * _) (Nat.card_congr ((Equiv.ofBijective e he).subtypeEquiv fun _ => Iff.rfl))
private theorem digit_zero_down_injective (j : ℕ) :
    Function.Injective fun x : ZMod (p ^ (j + 1)) => (slotCompression p 0 x, down3 p j x) := fun x y h => by
  have low := congrArg (fun z => z.1.val) h
  have high := congrArg (fun z => z.2.val) h
  simp only [digit_val, down_val, pow_zero, Nat.div_one] at low high
  exact ZMod.val_injective _ (by rw [← Nat.div_add_mod x.val p, low, high, Nat.div_add_mod])
theorem reduce_add {j n : ℕ} (h : j ≤ n) (x y : ZMod (p ^ n)) : reduce2 p j (x + y) = reduce2 p j x + reduce2 p j y := by
  rw [reduce_eq_castHom_aux h, reduce_eq_castHom_aux h, reduce_eq_castHom_aux h, map_add]
theorem reduce_mul {j n : ℕ} (h : j ≤ n) (x y : ZMod (p ^ n)) : reduce2 p j (x * y) = reduce2 p j x * reduce2 p j y := by
  rw [reduce_eq_castHom_aux h, reduce_eq_castHom_aux h, reduce_eq_castHom_aux h, map_mul]
theorem reduce_eq_castHom {j n : ℕ} (h : j ≤ n) (x : ZMod (p ^ n)) :
    reduce2 p j x = ZMod.castHom (pow_dvd_pow p h) (ZMod (p ^ j)) x := reduce_eq_castHom_aux h x
theorem reduce_self {n : ℕ} (x : ZMod (p ^ n)) : reduce2 p n x = x := ZMod.natCast_zmod_val x
set_option linter.unusedVariables false in
theorem reduce_reduce {i j n : ℕ} (h : i ≤ j) (h' : j ≤ n) (x : ZMod (p ^ n)) : reduce2 p i (reduce2 p j x) = reduce2 p i x :=
  reduce_natCast h _
theorem reduce_eq_iff_pow_dvd_sub {j n : ℕ} (h : j ≤ n) (x y : ZMod (p ^ n)) :
    reduce2 p j x = reduce2 p j y ↔ (p : ZMod (p ^ n)) ^ j ∣ x - y := by
  rw [reduce_eq_castHom_aux h, reduce_eq_castHom_aux h, ← sub_eq_zero, ← map_sub]
  refine ⟨fun zero => ?_, fun ⟨c, hc⟩ => ?_⟩
  · rw [← reduce_eq_castHom_aux h, reduce2, ZMod.natCast_eq_zero_iff] at zero
    simpa using Nat.cast_dvd_cast (α := ZMod (p ^ n)) zero
  · rw [hc, map_mul, ← Nat.cast_pow, map_natCast, ZMod.natCast_self, zero_mul]
theorem isUnit_reduce {j n : ℕ} (h : j ≤ n) {x : ZMod (p ^ n)} (hx : IsUnit x) : IsUnit (reduce2 p j x) := by
  rw [reduce_eq_castHom_aux h]
  exact hx.map _
theorem isUnit_iff_digit_zero_ne_zero {n : ℕ} (x : ZMod (p ^ (n + 1))) : IsUnit x ↔ slotCompression p 0 x ≠ 0 := by
  rw [slotCompression, pow_zero, Nat.div_one, Ne, ZMod.natCast_eq_zero_iff, ← (Fact.out : p.Prime).coprime_iff_not_dvd,
    Nat.coprime_comm, ← Nat.coprime_pow_right_iff n.succ_pos, ← ZMod.isUnit_iff_coprime, ZMod.natCast_zmod_val]
set_option linter.unusedVariables false in
theorem digit_reduce {i j n : ℕ} (h : i < j) (h' : j ≤ n) (x : ZMod (p ^ n)) : slotCompression p i (reduce2 p j x) =
    slotCompression p i x :=
  digit_natCast h _
theorem digit_down (i j : ℕ) (x : ZMod (p ^ (j + 1))) : slotCompression p i (down3 p j x) = slotCompression p (i + 1) x := by
  rw [slotCompression, down_val, Nat.div_div_eq_div_mul, ← pow_succ', slotCompression]
theorem digit_zero_add {n : ℕ} (x y : ZMod (p ^ (n + 1))) : slotCompression p 0 (x + y) =
    slotCompression p 0 x + slotCompression p 0 y := by
  simp only [digit_zero_eq_residueHom, map_add]
theorem digit_zero_mul {n : ℕ} (x y : ZMod (p ^ (n + 1))) : slotCompression p 0 (x * y) =
    slotCompression p 0 x * slotCompression p 0 y := by
  simp only [digit_zero_eq_residueHom, map_mul]
theorem balanced_reduce {j n : ℕ} (h : j ≤ n) : isBalancedMap (reduce2 p j : ZMod (p ^ n) → _) := by
  rw [funext (reduce_eq_castHom_aux h)]
  exact uniform_fibers_surjective_add_hom (ZMod.castHom (pow_dvd_pow p h) (ZMod (p ^ j))).toAddMonoidHom
    (ZMod.castHom_surjective (pow_dvd_pow p h))
private theorem digits_injective (n : ℕ) :
    Function.Injective fun (x : ZMod (p ^ n)) (i : Fin n) => slotCompression p i x := by
  induction n with
  | zero => exact fun x y _ => Subsingleton.elim (α := ZMod 1) x y
  | succ n ih =>
    refine fun x y h => digit_zero_down_injective n (Prod.ext (congrFun h 0) (ih (funext fun i => ?_)))
    simpa only [digit_down, Fin.val_succ] using congrFun h i.succ
private theorem digits_bijective_aux (n : ℕ) : Function.Bijective fun (x : ZMod (p ^ n)) (i : Fin n) => slotCompression p i x :=
  (Fintype.bijective_iff_injective_and_card _).2 ⟨digits_injective n, by simp⟩
private theorem digit_zero_down_bijective_aux (j : ℕ) :
    Function.Bijective fun x : ZMod (p ^ (j + 1)) => (slotCompression p 0 x, down3 p j x) :=
  (Fintype.bijective_iff_injective_and_card _).2 ⟨digit_zero_down_injective j, by simp [pow_succ']⟩
theorem balanced_digit {i n : ℕ} (h : i < n) : isBalancedMap (slotCompression p i : ZMod (p ^ n) → _) :=
  (balanced_comp_bijective (digits_bijective_aux n)
    (uniform_fibers_surjective_add_hom (Pi.evalAddMonoidHom (fun _ : Fin n => ZMod p) ⟨i, h⟩) (Function.surjective_eval _)) :)
theorem balanced_down (j : ℕ) : isBalancedMap (down3 p j) :=
  (balanced_comp_bijective (digit_zero_down_bijective_aux j)
    (uniform_fibers_surjective_add_hom (AddMonoidHom.snd (ZMod p) (ZMod (p ^ j))) Prod.snd_surjective) :)
theorem digits_bijective (n : ℕ) : Function.Bijective fun (x : ZMod (p ^ n)) (i : Fin n) => slotCompression p i x :=
  digits_bijective_aux n
theorem digit_zero_down_bijective (j : ℕ) : Function.Bijective fun x : ZMod (p ^ (j + 1)) => (slotCompression p 0 x, down3 p j x) :=
  digit_zero_down_bijective_aux j
theorem exists_down_add_carry (j : ℕ) : ∃ κ : ZMod p → ZMod p → ZMod (p ^ j), ∀ x y : ZMod (p ^ (j + 1)),
    down3 p j (x + y) = down3 p j x + down3 p j y + κ (slotCompression p 0 x) (slotCompression p 0 y) := by
  refine ⟨fun a b => ((a.val + b.val) / p : ℕ), fun x y => ?_⟩
  have split : x.val + y.val = p * (x.val / p + y.val / p) + (x.val % p + y.val % p) := by
    rw [mul_add, add_add_add_comm, Nat.div_add_mod, Nat.div_add_mod]
  have cast : x + y = (x.val + y.val : ℕ) := by simp
  rw [cast, down_natCast, split, Nat.mul_add_div prime_pos]
  simp [down3, digit_val]
theorem exists_down_mul_carry (j : ℕ) (β : ZMod (p ^ (j + 1))) : ∃ κ : ZMod p → ZMod (p ^ j), ∀ x,
    down3 p j (β * x) = reduce2 p j β * down3 p j x + κ (slotCompression p 0 x) := by
  refine ⟨fun a => (β.val * a.val / p : ℕ), fun x => ?_⟩
  have split : β.val * x.val = p * (β.val * (x.val / p)) + β.val * (x.val % p) := by
    rw [mul_left_comm, ← mul_add, Nat.div_add_mod]
  have cast : β * x = (β.val * x.val : ℕ) := by simp
  rw [cast, down_natCast, split, Nat.mul_add_div prime_pos, Nat.cast_add, Nat.cast_mul]
  simp only [reduce2, down3, digit_val, pow_zero, Nat.div_one]
theorem down_and_digit_zero_add_up (j : ℕ) (x : ZMod (p ^ (j + 1))) (y : ZMod (p ^ j)) :
    down3 p j (x + up p j y) = down3 p j x + y ∧ slotCompression p 0 (x + up p j y) = slotCompression p 0 x := by
  have cast : x + up p j y = (x.val + p * y.val : ℕ) := by rw [up, Nat.cast_add, ZMod.natCast_zmod_val]
  constructor
  · rw [cast, down_natCast, Nat.add_mul_div_left _ _ prime_pos, Nat.cast_add, ZMod.natCast_zmod_val, down3]
  · rw [cast, digit_natCast j.succ_pos]
    simp [slotCompression]
theorem up_reduce_eq_mul (j : ℕ) (x : ZMod (p ^ (j + 1))) : up p j (reduce2 p j x) = p * x := by
  rw [up, val_reduce, ← Nat.mul_mod_mul_left, ← pow_succ', ZMod.natCast_mod, Nat.cast_mul, ZMod.natCast_zmod_val]
theorem exists_digit_sum_mul_carry {σ : Type} [Fintype σ] {n i : ℕ} (hi : i < n + 1) (a : σ → ZMod (p ^ (n + 1))) :
    ∃ κ : (σ → ZMod (p ^ i)) → ZMod p, ∀ x : σ → ZMod (p ^ (n + 1)),
      slotCompression p i (∑ α, a α * x α) = ∑ α, slotCompression p 0 (a α) * slotCompression p i (x α) + κ fun α =>
          reduce2 p i (x α) := by
  refine ⟨fun r => ((∑ α, (a α).val * (r α).val) / p ^ i : ℕ), fun x => ?_⟩
  have split : ∑ α, (a α).val * (x α).val =
      p ^ i * ∑ α, (a α).val * ((x α).val / p ^ i) + ∑ α, (a α).val * ((x α).val % p ^ i) := by
    rw [Finset.mul_sum, ← Finset.sum_add_distrib]
    exact Finset.sum_congr rfl fun α _ => by rw [mul_left_comm, ← mul_add, Nat.div_add_mod]
  have cast : ∑ α, a α * x α = (∑ α, (a α).val * (x α).val : ℕ) := by simp
  rw [cast, digit_natCast hi, split, Nat.mul_add_div (pow_pos prime_pos i), Nat.cast_add, Nat.cast_sum]
  simp only [val_reduce, slotCompression, Nat.cast_mul, pow_zero, Nat.div_one]
end Digits

section Approximation3
def finitaryLinearGroup (R : Type) [CommRing R] : Subgroup ((ℕ →₀ R) ≃ₗ[R] (ℕ →₀ R)) where
  carrier := {g | ∀ᶠ n in atTop, g (Finsupp.single n 1) = Finsupp.single n 1}
  mul_mem' {g h} hg hh := (hg.and hh).mono fun n hn => by
    rw [LinearEquiv.mul_apply, hn.2, hn.1]
  one_mem' := Eventually.of_forall fun _ => rfl
  inv_mem' {g} hg := hg.mono fun n hn => by
    conv_lhs => rw [← hn]
    exact g.symm_apply_apply _
def finitaryLinearGroup.Support2 {R : Type} [CommRing R] (g : finitaryLinearGroup R) (n : ℕ) : Prop :=
  (∀ l, n ≤ l → g.1 (Finsupp.single l 1) = Finsupp.single l 1) ∧
    ∀ l < n, (g.1 (Finsupp.single l 1)).support ⊆ Finset.range n
theorem finitaryLinearGroup.eventually_supportedOn {R : Type} [CommRing R] (g : finitaryLinearGroup R) : ∀ᶠ n in atTop,
    finitaryLinearGroup.Support2 g n := by
  obtain ⟨N, hN⟩ := eventually_atTop.1 g.2
  let T := (Finset.range N).biUnion fun l => (g.1 (Finsupp.single l 1)).support
  filter_upwards [eventually_ge_atTop N, eventually_gt_atTop (T.sup id)] with n eventually_low_gap_top hundred_le_lam
  refine ⟨fun l hl => hN l (eventually_low_gap_top.trans hl), fun l hl k hk => Finset.mem_range.2 ?_⟩
  rcases lt_or_ge l N with controlled_approx_of_same_point | fixed
  · exact (Finset.le_sup (f := id) (Finset.mem_biUnion.2 ⟨l, Finset.mem_range.2 controlled_approx_of_same_point,
      hk⟩)).trans_lt hundred_le_lam
  · rw [hN l fixed] at hk
    exact Finset.mem_singleton.1 (Finsupp.support_single_subset hk) ▸ hl
variable (q : ℕ) (ι : ℕ ↪ ℕ)
def tripleForm (a : ℕ →₀ ZMod q) : SampleDomain → ZMod q := fun ω => a.sum fun l c => c * coord2 q (ι l) ω
def initialCoordSet (n : ℕ) : Finset CoordSlot := (Finset.range n).image fun l => digitIndex q (ι l)
private theorem renaming_of_supportedOn_aux (hq : 2 ≤ q) {g : finitaryLinearGroup (ZMod q)} {n : ℕ} (h :
    finitaryLinearGroup.Support2 g n) :
    Renaming (CoordinateLinearActions.act2 ι hq g.1) (initialCoordSet q ι n) :=
  CoordinateLinearActions.renaming_of_ev_and_basis_support ι hq (CoordinateLinearActions.ev_arithmeticAction_symm ι hq g.1)
      (fun ω _ => CoordinateLinearActions.arithmeticAction_symm_off_digits ι hq g.1 ω)
    (fun l hl => h.1 l (by simpa using hl)) fun l hl => h.2 l (Finset.mem_range.1 hl)
theorem exists_linear_coord_action : ∃ ρ : finitaryLinearGroup (ZMod q) →* RenamingGroup, 2 ≤ q → ∀ g, (∀ a,
    rename2 (ρ g) (tripleForm q ι a) = tripleForm q ι (g.1 a)) ∧
    ∀ n, finitaryLinearGroup.Support2 g n → Renaming (ρ g).1 (initialCoordSet q ι n) := by
  by_cases hq : 2 ≤ q
  · refine ⟨((CoordinateLinearActions.act2 ι hq).comp (finitaryLinearGroup (ZMod q)).subtype).codRestrict
      (finiteRenamingGroup CoordSlot) fun g => ?_,
      fun _ g => ⟨fun a => funext fun ω => CoordinateLinearActions.ev_arithmeticAction_symm ι hq g.1 ω a, fun n =>
          renaming_of_supportedOn_aux q ι hq⟩⟩
    obtain ⟨n, hn⟩ := (finitaryLinearGroup.eventually_supportedOn g).exists
    exact ⟨_, renaming_of_supportedOn_aux q ι hq hn⟩
  · exact ⟨1, fun h => (hq h).elim⟩
def rho2 : finitaryLinearGroup (ZMod q) →* RenamingGroup := (exists_linear_coord_action q ι).choose
variable {q}
theorem rho_apply_linear_form (hq : 2 ≤ q) (g : finitaryLinearGroup (ZMod q)) (a) : rename2 (rho2 q ι g)
    (tripleForm q ι a) = tripleForm q ι (g.1 a) :=
  ((exists_linear_coord_action q ι).choose_spec hq g).1 a
theorem rho_renaming_of_supportedOn (hq : 2 ≤ q) {g : finitaryLinearGroup (ZMod q)} {n} (h :
    finitaryLinearGroup.Support2 g n) : Renaming (rho2 q ι g).1 (initialCoordSet q ι n) :=
  ((exists_linear_coord_action q ι).choose_spec hq g).2 n h
theorem linear_form_single_one (l : ℕ) : tripleForm q ι (Finsupp.single l 1) = coord2 q (ι l) :=
  funext fun ω => CoordinateLinearActions.ev_single_eq ι ω l
theorem linear_form_add (a b) : tripleForm q ι (a + b) = fun ω => tripleForm q ι a ω + tripleForm q ι b ω :=
  funext fun ω => (CoordinateLinearActions.ev q ι ω).map_add a b
theorem linear_form_smul (c : ZMod q) (a) : tripleForm q ι (c • a) = fun ω => c * tripleForm q ι a ω :=
  funext fun ω => (CoordinateLinearActions.ev q ι ω).map_smul c a
theorem linear_form_dependsOn_initial {a : ℕ →₀ ZMod q} {n : ℕ} (h : a.support ⊆ Finset.range n) :
    DependsOn (tripleForm q ι a) (initialCoordSet q ι n : Set CoordSlot) :=
  fun _ _ agree => CoordinateLinearActions.ev_eq_of_truncate_eq ι fun _ hl => agree _ (Finset.mem_image_of_mem _ (h hl))
theorem initial_coords_is_copySupport (hq : 2 ≤ q) (n : ℕ) : (SignedDigitExpansion.copySupport
    (initialCoordSet q ι n)).Is fun ω (l : Fin n) => coord2 q (ι l) ω := by
  refine Setoid.ext fun ω ω' => ⟨fun h => funext fun ⟨m, hm⟩ => ?_, fun h => funext fun l => ?_⟩
  · obtain ⟨l, hl, rfl⟩ := Finset.mem_image.1 hm
    exact (CoordinateLinearActions.coord_eq_iff hq).1 (congrFun h ⟨l, Finset.mem_range.1 hl⟩)
  · exact (CoordinateLinearActions.coord_eq_iff hq).2 (congrFun h ⟨_, Finset.mem_image_of_mem _ (Finset.mem_range.2 l.2)⟩)
theorem rho_renaming_of_finite_support (hq : 2 ≤ q) {g : finitaryLinearGroup (ZMod q)} {s : Finset ℕ}
    (h : ∀ l ∉ s, g.1 (Finsupp.single l 1) = Finsupp.single l 1) :
    Renaming (rho2 q ι g).1 (s.image (fun l => digitIndex q (ι l)) ∪
      (s.biUnion fun l => (g.1 (Finsupp.single l 1)).support).image fun l => digitIndex q (ι l)) := by
  obtain ⟨n, hn⟩ := (finitaryLinearGroup.eventually_supportedOn g).exists
  rw [← Finset.image_union]
  refine CoordinateLinearActions.renaming_of_ev_and_basis_support ι hq (fun ω a =>
      congrFun (rho_apply_linear_form ι hq g a) ω) (fun ω m hm => ?_)
    (fun l hl => h l fun hs => hl (Finset.mem_union_left _ hs)) fun l hl => ?_
  · refine congrFun ((rho_renaming_of_supportedOn ι hq hn).inv2.1 ω) ⟨m, fun mem => ?_⟩
    obtain ⟨l, -, e⟩ := Finset.mem_image.1 mem
    exact hm l e
  · by_cases hs : l ∈ s
    · exact fun k hk => Finset.mem_union_right _ (Finset.mem_biUnion.2 ⟨l, hs, hk⟩)
    · rw [h l hs]
      exact Finsupp.support_single_subset.trans (Finset.singleton_subset_iff.2 hl)
variable {p : ℕ} [Fact p.Prime] {n : ℕ}
def reduceCoeffs (a : ℕ →₀ ZMod (p ^ (n + 1))) : ℕ →₀ ZMod p := a.mapRange (slotCompression p 0) (by simp [slotCompression])
private theorem reduceCoeffs_eq_map_residueHom (a : ℕ →₀ ZMod (p ^ (n + 1))) : reduceCoeffs a =
    CoordinateLinearActions.mapFinsuppCoefficients (residueHom p n) a :=
  Finsupp.ext fun l => digit_zero_eq_residueHom (a l)
private theorem dvd_of_digit_zero_eq_zero {x : ZMod (p ^ (n + 1))} (h : slotCompression p 0 x = 0) : (p : ZMod (p ^ (n + 1))) ∣ x := by
  rw [slotCompression, pow_zero, Nat.div_one, ZMod.natCast_eq_zero_iff] at h
  simpa using Nat.cast_dvd_cast (α := ZMod (p ^ (n + 1))) h
private def valuationData (p n : ℕ) [Fact p.Prime] : CoordinateLinearActions.NilpotentSectionData (residueHom p n) where
  sec c := c.val
  sec_zero := by simp
  sec_one := by rw [ZMod.val_one, Nat.cast_one]
  baseChange5 c := by rw [map_natCast, ZMod.natCast_zmod_val]
  π := p
  nil := ⟨n + 1, by rw [← Nat.cast_pow, ZMod.natCast_self]⟩
  dvd x h := dvd_of_digit_zero_eq_zero ((digit_zero_eq_residueHom x).trans h)
theorem exists_surjective_group_reduction : ∃ b : finitaryLinearGroup (ZMod (p ^ (n + 1))) →* finitaryLinearGroup
    (ZMod p), Function.Surjective b ∧
    (∀ g a, (b g).1 (reduceCoeffs a) = reduceCoeffs (g.1 a)) ∧ ∀ h m, finitaryLinearGroup.Support2 h m →
        ∃ g, b g = h ∧ finitaryLinearGroup.Support2 g m := by
  let b : finitaryLinearGroup (ZMod (p ^ (n + 1))) →* finitaryLinearGroup (ZMod p) :=
    { toFun g := ⟨CoordinateLinearActions.reduceEquiv (residueHom p n) g.1, g.2.mono fun l hl => by
        rw [CoordinateLinearActions.reduceEquiv_apply, CoordinateLinearActions.reduceEnd_basis, LinearEquiv.coe_coe,
            hl, CoordinateLinearActions.frobeniusLift_single, map_one]⟩
      map_one' := Subtype.ext (LinearEquiv.toLinearMap_injective (CoordinateLinearActions.reduceEnd_one _))
      map_mul' g h := Subtype.ext (LinearEquiv.toLinearMap_injective (CoordinateLinearActions.reduceEnd_mul _
          g.1.toLinearMap h.1.toLinearMap)) }
  have lift : ∀ h, ∃ g, b g = h ∧ ∀ m, finitaryLinearGroup.Support2 h m → finitaryLinearGroup.Support2 g m := fun h => by
    obtain ⟨g, hg, col⟩ := (valuationData p n).exists_differential_equiv_rat h.1 _ fun l =>
        (valuationData p n).frobeniusLift_lift (h.1 (Finsupp.single l 1))
    have fixed : ∀ l, h.1 (Finsupp.single l 1) = Finsupp.single l 1 → g (Finsupp.single l 1) = Finsupp.single l 1 :=
      fun l hl => by rw [col, hl, CoordinateLinearActions.NilpotentSectionData.lift_basis]
    refine ⟨⟨g, h.2.mono fixed⟩, Subtype.ext hg, fun m hm => ⟨fun l hl => fixed l (hm.1 l hl), fun l hl => ?_⟩⟩
    exact (col l).symm ▸ ((valuationData p n).support_lift_subset _).trans (hm.2 l hl)
  refine ⟨b, fun h => (lift h).imp fun _ => And.left, fun g a => ?_, fun h m hm => (lift h).imp fun _ hg =>
    ⟨hg.1, hg.2 m hm⟩⟩
  rw [reduceCoeffs_eq_map_residueHom, reduceCoeffs_eq_map_residueHom]
  exact CoordinateLinearActions.reduceEnd_frobeniusLift _ g.1.toLinearMap a
private theorem exists_basis_map_of_independent_mod_p {σ : Type} [Finite σ] (a : σ → ℕ →₀ ZMod (p ^ (n + 1)))
    (h : LinearIndependent (ZMod p) fun i => reduceCoeffs (a i)) (i : σ ↪ ℕ) :
    ∃ g : finitaryLinearGroup (ZMod (p ^ (n + 1))), ∀ l, g.1 (Finsupp.single (i l) 1) = a l := by
  obtain ⟨g₀, eventually_low_gap_top, controlled_approx_of_same_point⟩ :=
      CoordinateLinearActions.exists_finitary_equiv_of_independent _ h i
  let v : ℕ → ℕ →₀ ZMod (p ^ (n + 1)) := Function.extend i a fun l => (valuationData p n).lift (g₀ (Finsupp.single l 1))
  have off : ∀ l, (¬∃ k, i k = l) → v l = (valuationData p n).lift (g₀ (Finsupp.single l 1)) :=
    fun l hl => Function.extend_apply' _ _ l hl
  have hBasisImageEq : ∀ l, CoordinateLinearActions.mapFinsuppCoefficients (residueHom p n) (v l) = g₀ (Finsupp.single l 1) := fun l => by
    by_cases hl : ∃ k, i k = l
    · obtain ⟨k, rfl⟩ := hl
      rw [controlled_approx_of_same_point, reduceCoeffs_eq_map_residueHom, show v (i k) = a k from i.injective.extend_apply _ _ k]
    · rw [off l hl, CoordinateLinearActions.NilpotentSectionData.frobeniusLift_lift]
  obtain ⟨g, -, col⟩ := (valuationData p n).exists_differential_equiv_rat g₀ v hBasisImageEq
  refine ⟨⟨g, ?_⟩, fun l => (col _).trans (i.injective.extend_apply _ _ l)⟩
  filter_upwards [eventually_low_gap_top, (Set.finite_range i).eventually_cofinite_notMem.filter_mono Nat.cofinite_eq_atTop.ge]
    with l fixed hl
  rw [col, off l hl, fixed, CoordinateLinearActions.NilpotentSectionData.lift_basis]
private theorem nondegenerate_of_basis_images [NeZero q] (hq : 2 ≤ q) {σ : Type} [Fintype σ] [DecidableEq σ] {i : σ ↪ ℕ}
    {g : finitaryLinearGroup (ZMod q)} {a : σ → ℕ →₀ ZMod q} (h : ∀ l, g.1 (Finsupp.single (i l) 1) = a l) :
    Uniform2 fun ω α => tripleForm q ι (a α) ω := by
  convert (nondegenerate_coord_family hq (i.trans ι)).rename2 (rho2 q ι g) using 1
  funext ω α
  rw [← h, ← rho_apply_linear_form ι hq, linear_form_single_one]
  rfl
theorem exists_partition_chain_coordinates {m : ℕ} (a : Fin m → ℕ →₀ ZMod (p ^ (n + 1)))
    (h : LinearIndependent (ZMod p) fun i => reduceCoeffs (a i)) (i : Fin m ↪ ℕ) :
    ∃ g : finitaryLinearGroup (ZMod (p ^ (n + 1))), ∀ l, g.1 (Finsupp.single (i l) 1) = a l :=
  exists_basis_map_of_independent_mod_p a h i
theorem nondegenerate_of_independent_mod_p {σ : Type} [Fintype σ] [DecidableEq σ] (a : σ → ℕ →₀ ZMod (p ^ (n + 1)))
    (h : LinearIndependent (ZMod p) fun i => reduceCoeffs (a i)) : Uniform2 fun ω α => tripleForm _ ι (a α) ω := by
  obtain ⟨g, hg⟩ := exists_basis_map_of_independent_mod_p a h ((Fintype.equivFin σ).toEmbedding.trans Fin.valEmbedding)
  exact nondegenerate_of_basis_images ι ((Fact.out : p.Prime).two_le.trans (Nat.le_self_pow n.succ_ne_zero p)) hg
theorem nondegenerate_of_linearIndependent {σ : Type} [Fintype σ] [DecidableEq σ] (a : σ → ℕ →₀ ZMod p)
    (h : LinearIndependent (ZMod p) a) : Uniform2 fun ω α => tripleForm p ι (a α) ω := by
  obtain ⟨g, eventually_low_gap_top, hg⟩ := CoordinateLinearActions.exists_finitary_equiv_of_independent a h
      ((Fintype.equivFin σ).toEmbedding.trans Fin.valEmbedding)
  exact nondegenerate_of_basis_images ι (Fact.out : p.Prime).two_le (g := ⟨g, eventually_low_gap_top⟩) hg
private theorem row_add_nat_mul_of_step {σ R : Type} [DecidableEq σ] [CommRing R] {P : Matrix σ σ R → Prop} {l l' : σ}
    (ne : l ≠ l') {c : R} (step : ∀ g, P g → P (g.updateRow l (g l + c • g l'))) (k : ℕ) (g : Matrix σ σ R)
    (h : P g) : P (g.updateRow l (g l + (c * k) • g l')) := by
  induction k with
  | zero => simpa using h
  | succ k ih =>
    have := step _ ih
    rwa [Matrix.updateRow_self, Matrix.updateRow_ne ne.symm, Matrix.updateRow_idem, add_assoc, ← add_smul,
      ← mul_add_one, ← Nat.cast_add_one] at this
theorem matrix_induction_of_block_zero_mod_p {σ : Type} [Fintype σ] [DecidableEq σ] (s : Finset σ)
    (P : Matrix σ σ (ZMod (p ^ (n + 1))) → Prop) (h1 : P 1)
    (hu : ∀ g (l : σ) (β : (ZMod (p ^ (n + 1)))ˣ), P g → P (g.updateRow l ((β : ZMod (p ^ (n + 1))) • g l)))
    (ha : ∀ g (l l' : σ), l ≠ l' → (l' ∈ s ∨ l ∉ s ∧ l' ∉ s) → P g → P (g.updateRow l (g l + g l')))
    (hp : ∀ g (l l' : σ), l ≠ l' → P g → P (g.updateRow l (g l + (p : ZMod (p ^ (n + 1))) • g l')))
    (g : Matrix σ σ (ZMod (p ^ (n + 1)))) (hg : IsUnit g) (hs : ∀ l ∈ s, ∀ l' ∉ s, slotCompression p 0 (g l l') = 0) : P g := by
  have hNonunitIff : ∀ x : ZMod (p ^ (n + 1)), ¬IsUnit x ↔ slotCompression p 0 x = 0 :=
      fun x => by rw [isUnit_iff_digit_zero_ne_zero, not_not]
  have : IsLocalHom (residueHom p n) := ⟨fun x hx => (isUnit_iff_digit_zero_ne_zero x).2
      ((digit_zero_eq_residueHom x).trans_ne hx.ne_zero)⟩
  have := (residueHom p n).domain_isLocalRing
  refine CoordinateLinearActions.HasLabelSymmetry.induction (s := s) ⟨hu, fun g l l' c hc h => ?_⟩ h1 hg
    fun l hl l' hl' => (hNonunitIff _).2 (hs l hl l' hl')
  by_cases block : l ∈ s ∧ l' ∉ s
  · obtain ⟨k, rfl⟩ := dvd_of_digit_zero_eq_zero ((hNonunitIff c).1 (hc.2 block.1 block.2))
    simpa only [ZMod.natCast_zmod_val] using row_add_nat_mul_of_step hc.1 (fun g => hp g l l' hc.1) k.val g h
  · have := row_add_nat_mul_of_step (c := 1) hc.1 (fun g hg => by simpa using ha g l l' hc.1 (by tauto) hg) c.val g h
    rwa [one_mul, ZMod.natCast_zmod_val] at this
end Approximation3

def projectiveForm {p : ℕ} {R Ω : Type} [CommRing R] (E₁ E₂ : Ω → R) : OnePoint (ZMod p) → Ω → R
  | OnePoint.infty => E₂
  | (s : ZMod p) => fun ω => E₁ ω + (s.val : R) * E₂ ω
def projectiveCompanion {p : ℕ} {R Ω : Type} (E₁ E₂ : Ω → R) : OnePoint (ZMod p) → Ω → R
  | OnePoint.infty => E₁
  | (_ : ZMod p) => E₂
theorem nondegenerate_shear {p q : ℕ} [NeZero q] {E₁ E₂ : SampleDomain → ZMod q} (h : Uniform2 (pair2 E₁ E₂)) (s : OnePoint (ZMod p)) :
    Uniform2 (pair2 (projectiveForm E₁ E₂ s) (projectiveCompanion E₁ E₂ s)) ∧
        determinedBy (pair2 (projectiveForm E₁ E₂ s) (projectiveCompanion E₁ E₂ s)) (pair2 E₁ E₂) ∧
      determinedBy (pair2 E₁ E₂) (pair2 (projectiveForm E₁ E₂ s) (projectiveCompanion E₁ E₂ s)) := by
  obtain ⟨e, he⟩ : ∃ e : ZMod q × ZMod q ≃ ZMod q × ZMod q,
      pair2 (projectiveForm E₁ E₂ s) (projectiveCompanion E₁ E₂ s) = e ∘ pair2 E₁ E₂ := by
    cases s with
    | infty => exact ⟨Equiv.prodComm _ _, rfl⟩
    | coe s => exact ⟨Equiv.prodCongrLeft fun y => Equiv.addRight (s.val * y), rfl⟩
  rw [he]
  exact ⟨h.comp (uniform_fibers_equiv e), fun _ _ => congrArg e, fun _ _ eq => e.injective eq⟩

end AuxiliaryTheory.PrimeCoordinates
