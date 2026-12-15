/- Reading edition
Defines constrained coefficient spaces and their evaluation images, then uses tail sums to
bound dimensions recursively and by sums of evaluation dimensions.
-/

module

public import P.Auxiliary.C.CoordinateFiltrationsAndSupportBounds
public import P.AdditionalResults.P.PairedImportBundleE

@[expose] public section

open scoped BigOperators
noncomputable section
namespace AuxiliaryTheory.PrimeCoordinates.BinomialFiltrationBounds
open LocalModels FiniteRankModel
variable {K : Type} [Field K] {M : FiniteRankModel.{0} K}

def toSubmodule2 (A : M.Sub Unit) : Submodule K M.W := A.1.comap (LinearMap.pi fun _ : Unit => LinearMap.id)
theorem mem_iff_apply_unit_mem_to_submodule {A : M.Sub Unit} {x : Unit → M.W} : x ∈ A.1 ↔ x () ∈ toSubmodule2 A := Iff.rfl
theorem toSubmodule_mono {A B : M.Sub Unit} (h : A ≤ B) : toSubmodule2 A ≤ toSubmodule2 B := fun _ hw => h hw

def co {e : ℕ} (j : ℕ) (f : Fin e → M.W) : M.W := ∑ i : Fin e, (((i : ℕ).choose j : ℕ) : K) • f i
def binomialMatrix (K : Type) [Field K] (e : ℕ) : Matrix (Fin e) (Fin e) K := fun j i => ((i : ℕ).choose j : ℕ)
def ev (K : Type) [Field K] (e : ℕ) : Matrix Unit (Fin e) K := fun _ _ => 1
def coordWeight (K : Type) [Field K] (e : ℕ) : Matrix (Fin e) (Fin (e + 1)) K := fun i k => if (i : ℕ) < k then 1 else 0

theorem co_eq_zero_of_le {e j : ℕ} (h : e ≤ j) (f : Fin e → M.W) : co j f = 0 :=
  Finset.sum_eq_zero fun i _ => by rw [Nat.choose_eq_zero_of_lt (i.2.trans_le h), Nat.cast_zero, zero_smul]

theorem ev_action_eq_sum {e : ℕ} (f : Fin e → M.W) : act2 M.W (ev K e) f () = ∑ i, f i := by simp [arithmeticAction_apply, ev]

theorem co_zero_eq_sum {e : ℕ} (f : Fin e → M.W) : co 0 f = ∑ i, f i := by simp [co]

theorem coordWeight_action_eq_tail_sum {e : ℕ} (f : Fin (e + 1) → M.W) (i : Fin e) :
    act2 M.W (coordWeight K e) f i = ∑ k : Fin (e + 1), if (i : ℕ) < k then f k else 0 := by simp [arithmeticAction_apply, coordWeight]

private theorem sum_choose_lt_eq_choose_succ {e k : ℕ} (hk : k ≤ e) (j : ℕ) :
    ∑ i : Fin e, (if (i : ℕ) < k then (i : ℕ).choose j else 0) = k.choose (j + 1) := by
  have : ∀ k, ∑ i ∈ Finset.range k, i.choose j = k.choose (j + 1) := fun k => by
    induction k with
    | zero => simp
    | succ k ih => rw [Finset.sum_range_succ, ih, Nat.choose_succ_succ', add_comm]
  rw [← this, Fin.sum_univ_eq_sum_range (fun i => if i < k then i.choose j else 0), ← Finset.sum_filter]
  congr 1
  ext i
  simp only [Finset.mem_filter, Finset.mem_range]
  omega

theorem co_coordWeight_eq_succ {e : ℕ} (j : ℕ) (f : Fin (e + 1) → M.W) : co j (act2 M.W (coordWeight K e) f) = co (j + 1) f := by
  simp only [co, coordWeight_action_eq_tail_sum, Finset.smul_sum]
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun k _ => ?_
  rw [← sum_choose_lt_eq_choose_succ (Nat.lt_succ_iff.1 k.2) j, Nat.cast_sum, Finset.sum_smul]
  refine Finset.sum_congr rfl fun i _ => ?_
  split_ifs <;> simp

theorem eq_zero_of_sum_and_coordWeight_eq_zero {e : ℕ} {f : Fin (e + 1) → M.W} (h₀ : ∑ i, f i = 0) (h :
    act2 M.W (coordWeight K e) f = 0) : f = 0 := by
  have tail : ∀ n : ℕ, ∑ k : Fin (e + 1), (if n ≤ k then f k else 0) = 0 := fun n => by
    cases n with
    | zero => simpa using h₀
    | succ n =>
      rcases lt_or_ge n e with hn | hn
      · exact (coordWeight_action_eq_tail_sum f ⟨n, hn⟩).symm.trans (congrFun h _)
      · exact Finset.sum_eq_zero fun k _ => ite_eq_right (by have := k.2; omega)
  funext i
  have : ∑ k : Fin (e + 1), (if (i : ℕ) ≤ k then f k else 0) =
      f i + ∑ k : Fin (e + 1), (if (i : ℕ) + 1 ≤ k then f k else 0) := by
    rw [← Fintype.sum_ite_eq i f, ← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl fun k _ => ?_
    rcases lt_trichotomy i k with hk | rfl | hk
    · simp [hk.ne, hk.le, Nat.succ_le_of_lt hk]
    · simp
    · have : (k : ℕ) < i := hk
      rw [ite_eq_right (by omega), ite_eq_right hk.ne', ite_eq_right (by omega), add_zero]
  rwa [tail, tail, add_zero, eq_comm] at this

variable (A A' : ℕ → M.Sub Unit) (P : ℤ → M.Sub Unit)

def coefficientSpace (e : ℕ) (l : ℤ) : M.Sub (Fin e) :=
  productSub (fun i : Fin e => A i ⊓ A' (e - 1 - i)) ⊓ (productSub fun j : Fin e => P (l - j)).comap2 (binomialMatrix K e)
def Val (e : ℕ) (l : ℤ) : M.Sub Unit := (coefficientSpace A A' P e l).map (ev K e)

variable {A A' P}
theorem mem_coefficientSpace_iff {e : ℕ} {l : ℤ} {f : Fin e → M.W} : f ∈ (coefficientSpace A A' P e l).1 ↔
    (∀ i : Fin e, f i ∈ toSubmodule2 (A i) ∧ f i ∈ toSubmodule2 (A' (e - 1 - i))) ∧ ∀ j : ℕ, co j f ∈ toSubmodule2 (P (l - j)) := by
  refine and_congr (mem_sigmaTensor_iff _ _) ((mem_sigmaTensor_iff _ _).trans ⟨fun h j => ?_, fun h j => h j⟩)
  rcases lt_or_ge j e with hj | hj
  · exact h ⟨j, hj⟩
  · rw [co_eq_zero_of_le hj]; exact zero_mem _

theorem mem_val_iff {e : ℕ} {l : ℤ} {y : M.W} : y ∈ toSubmodule2 (Val A A' P e l) ↔ ∃ f ∈ (coefficientSpace A A' P e l).1, ∑ i, f i = y :=
  ⟨fun ⟨f, hf, h⟩ => ⟨f, hf, (ev_action_eq_sum f).symm.trans (congrFun h ())⟩,
    fun ⟨f, hf, h⟩ => ⟨f, hf, funext fun _ => (ev_action_eq_sum f).trans h⟩⟩

theorem val_le_step (e : ℕ) (l : ℤ) : Val A A' P e l ≤ P l := fun y hy => by
  obtain ⟨f, hf, h⟩ := mem_val_iff.1 (mem_iff_apply_unit_mem_to_submodule.1 hy)
  have := (mem_coefficientSpace_iff.1 hf).2 0
  rwa [co_zero_eq_sum, h, Nat.cast_zero, sub_zero] at this

theorem coefficientSpace_eq_bot_of_inf_eq_bot {e : ℕ} (h : ∀ i < e, A i ⊓ A' (e - 1 - i) = ⊥) (l : ℤ) : coefficientSpace A A' P e l = ⊥ :=
  le_bot_iff.1 fun f hf => funext fun i => by
    have : (fun _ => f i) ∈ (A i ⊓ A' (e - 1 - i)).1 := (mem_coefficientSpace_iff.1 hf).1 i
    rw [h i i.2] at this
    exact congrFun this ()

variable (hA : Monotone A) (hA' : Monotone A')
include hA hA'

theorem coordWeight_mem_of_sum_eq_zero {e : ℕ} {l : ℤ} {f : Fin (e + 1) → M.W} (hf : f ∈ (coefficientSpace A A' P (e +
    1) l).1) (h₀ : ∑ i, f i = 0) :
    act2 M.W (coordWeight K e) f ∈ (coefficientSpace A A' P e (l - 1)).1 := by
  obtain ⟨h₁, h₂⟩ := mem_coefficientSpace_iff.1 hf
  refine mem_coefficientSpace_iff.2 ⟨fun i => ⟨?_, ?_⟩, fun j => ?_⟩
  · have : act2 M.W (coordWeight K e) f i = -∑ k : Fin (e + 1), if (i : ℕ) < k then 0 else f k := by
      rw [eq_neg_iff_add_eq_zero, coordWeight_action_eq_tail_sum, ← Finset.sum_add_distrib]
      exact (Finset.sum_congr rfl fun k _ => by split_ifs <;> simp).trans h₀
    rw [this]
    refine neg_mem (sum_mem fun k _ => ?_)
    split_ifs with hk
    exacts [zero_mem _, toSubmodule_mono (hA (not_lt.1 hk)) (h₁ k).1]
  · rw [coordWeight_action_eq_tail_sum]
    refine sum_mem fun k _ => ?_
    split_ifs with hk
    exacts [toSubmodule_mono (hA' (by omega)) (h₁ k).2, zero_mem _]
  · rw [co_coordWeight_eq_succ, show l - 1 - j = l - (j + 1 : ℕ) by push_cast; ring]
    exact h₂ (j + 1)

theorem dim_coefficientSpace_succ_le (e : ℕ) (l : ℤ) :
    size2 (coefficientSpace A A' P (e + 1) l) ≤ size2 (Val A A' P (e + 1) l) + size2 (coefficientSpace A A' P e (l - 1)) := by
  set Z : M.Sub (Fin (e + 1)) := coefficientSpace A A' P (e + 1) l ⊓ SubmoduleModel.Sub.comap2 (ev K (e + 1)) ⊥ with hDataZ
  have zero : ∀ f ∈ Z.1, ∑ i, f i = 0 := fun f hf => (ev_action_eq_sum f).symm.trans (congrFun hf.2 ())
  have ker : Z ⊓ SubmoduleModel.Sub.comap2 (coordWeight K e) ⊥ = ⊥ := le_bot_iff.1 fun f hf =>
      eq_zero_of_sum_and_coordWeight_eq_zero (zero f hf.1) hf.2
  have im : Z.map (coordWeight K e) ≤ coefficientSpace A A' P e (l - 1) := by
    rintro _ ⟨f, hf, rfl⟩
    exact coordWeight_mem_of_sum_eq_zero hA hA' hf.1 (zero f hf)
  rw [dim_eq_map_add_ker (ev K (e + 1)), ← hDataZ, dim_eq_map_add_ker (coordWeight K e) Z, ker, dim_bot, add_zero]
  exact add_le_add le_rfl (dim_mono im)

theorem dim_coefficientSpace_le_sum_val {e : ℕ} (h : ∀ i < e, A i ⊓ A' (e - 1 - i) = ⊥) (t : ℕ) (l : ℤ) :
    size2 (coefficientSpace A A' P (e + t) l) ≤ ∑ s ∈ Finset.range t, size2 (Val A A' P (e + (t - s)) (l - s)) := by
  induction t generalizing l with
  | zero => simp [coefficientSpace_eq_bot_of_inf_eq_bot h, dim_bot]
  | succ t ih =>
    rw [Finset.sum_range_succ', add_comm (∑ s ∈ Finset.range t, _), Nat.sub_zero, Nat.cast_zero, sub_zero]
    refine (dim_coefficientSpace_succ_le hA hA' (e + t) l).trans (add_le_add le_rfl ((ih _).trans_eq ?_))
    refine Finset.sum_congr rfl fun s _ => ?_
    rw [Nat.add_sub_add_right, show l - 1 - s = l - (s + 1 : ℕ) by push_cast; ring]

end AuxiliaryTheory.PrimeCoordinates.BinomialFiltrationBounds
