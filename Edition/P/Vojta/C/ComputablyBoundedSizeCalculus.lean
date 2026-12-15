/- Reading edition
Defines a size measure on basic types and computably bounded maps, then proves closure
rules for arithmetic, real operations, logarithms, exponentials and iteration, plus
finite-family cardinality closure under products, sums and function spaces.
-/

import Mathlib

noncomputable section

namespace ArithmeticCore.Vojta

class HasSize (α : Type) where
  sz : α → ℕ

export HasSize (sz)

instance : HasSize ℕ := ⟨id⟩
instance : HasSize ℤ := ⟨Int.natAbs⟩
instance : HasSize ℝ := ⟨fun x => ⌈|x|⌉₊⟩
instance : HasSize Unit := ⟨fun _ => 0⟩
instance {α β : Type} [HasSize α] [HasSize β] : HasSize (α × β) := ⟨fun p => sz p.1 + sz p.2⟩
instance {α : Type} [HasSize α] {J : α → Type} : HasSize (Σ a, J a) := ⟨fun p => sz p.1⟩
instance {α : Type} [HasSize α] {p : α → Prop} : HasSize (Subtype p) := ⟨fun a => sz a.1⟩

variable {α β γ : Type} [HasSize α] [HasSize β] [HasSize γ]

@[fun_prop]
def ShiftChainCondition (f : α → β) : Prop := ∃ B : ℕ → ℕ, Computable B ∧ Monotone B ∧ ∀ a, sz (f a) ≤ B (sz a)

def IsAdmissible8 (J : α → Type) : Prop := (∀ a, Finite (J a)) ∧ ShiftChainCondition fun a => Nat.card (J a)

def polynomialSize3 {σ : Type} (p : MvPolynomial σ ℤ) : ℕ := p.totalDegree + ∑ m ∈ p.support, (p.coeff m).natAbs

@[simp] theorem sz_nat (n : ℕ) : sz n = n := rfl
theorem sz_int (n : ℤ) : sz n = n.natAbs := rfl
theorem sz_real (x : ℝ) : sz x = ⌈|x|⌉₊ := rfl
@[simp] theorem sz_prod (p : α × β) : sz p = sz p.1 + sz p.2 := rfl
@[simp] theorem sz_sigma {J : α → Type} (p : Σ a, J a) : sz p = sz p.1 := rfl
theorem abs_le_sz (x : ℝ) : |x| ≤ (sz x : ℕ) := Nat.le_ceil _
theorem sz_le_iff_abs_le {x : ℝ} {n : ℕ} : sz x ≤ n ↔ |x| ≤ n := Nat.ceil_le

theorem computable_prefix_sum {B : ℕ → ℕ} (h : Computable B) : Computable fun n => ∑ i ∈ Finset.range (n + 1), B i := by
  have : Computable fun n : ℕ => (Nat.rec (B 0) (fun i s => s + B (i + 1)) n : ℕ) :=
    Computable.nat_rec Computable.id (Computable.const (B 0))
      (Primrec.nat_add.to_comp.comp (Computable.snd.comp Computable.snd)
        (h.comp (Computable.succ.comp (Computable.fst.comp Computable.snd)))).to₂
  refine this.of_eq fun n => ?_
  induction n with
  | zero => simp
  | succ n ih => rw [Finset.sum_range_succ, ← ih]

namespace ShiftChainCondition

theorem of_computable_size_bound {f : α → β} {B : ℕ → ℕ} (h : Computable B) (le : ∀ a, sz (f a) ≤ B (sz a)) : ShiftChainCondition f :=
  ⟨_, computable_prefix_sum h, fun _ _ h => Finset.sum_le_sum_of_subset (Finset.range_mono (Nat.succ_le_succ h)), fun a =>
    (le a).trans (Finset.single_le_sum (f := B) (fun _ _ => Nat.zero_le _) (Finset.self_mem_range_succ _))⟩

theorem of_computable {B : ℕ → ℕ} (h : Computable B) : ShiftChainCondition B := of_computable_size_bound h fun _ => le_rfl

theorem of_sz_le {f : α → β} {g : α → γ} (h : ShiftChainCondition g) (le : ∀ a, sz (f a) ≤ sz (g a)) : ShiftChainCondition f :=
  let ⟨B, c, m, b⟩ := h; ⟨B, c, m, fun a => (le a).trans (b a)⟩

theorem of_le2 {f g : α → ℕ} (h : ShiftChainCondition g) (le : ∀ a, f a ≤ g a) : ShiftChainCondition f := h.of_sz_le le

theorem of_abs_le3 {f g : α → ℝ} (h : ShiftChainCondition g) (le : ∀ a, |f a| ≤ g a) : ShiftChainCondition f :=
  h.of_sz_le fun a => Nat.ceil_mono ((le a).trans (le_abs_self _))

@[fun_prop] theorem id' : ShiftChainCondition fun a : α => a := ⟨id, Computable.id, monotone_id, fun _ => le_rfl⟩

@[fun_prop] theorem const (b : β) : ShiftChainCondition fun _ : α => b :=
  ⟨fun _ => sz b, Computable.const _, monotone_const, fun _ => le_rfl⟩

@[fun_prop] theorem comp {f : β → γ} {g : α → β} (hf : ShiftChainCondition f) (hg : ShiftChainCondition g) :
    ShiftChainCondition fun a => f (g a) :=
  let ⟨B, c, m, b⟩ := hf; let ⟨B', c', m', b'⟩ := hg
  ⟨fun n => B (B' n), c.comp c', m.comp m', fun a => (b _).trans (m (b' a))⟩

@[fun_prop] theorem size {f : α → β} (h : ShiftChainCondition f) : ShiftChainCondition fun a => sz (f a) := h

@[fun_prop] theorem fst2 {f : α → β × γ} (h : ShiftChainCondition f) : ShiftChainCondition fun a => (f a).1 :=
    h.of_sz_le fun _ => Nat.le_add_right _ _

@[fun_prop] theorem snd {f : α → β × γ} (h : ShiftChainCondition f) : ShiftChainCondition fun a => (f a).2 :=
    h.of_sz_le fun _ => Nat.le_add_left _ _

@[fun_prop] theorem add {f g : α → ℕ} (hf : ShiftChainCondition f) (hg : ShiftChainCondition g) :
    ShiftChainCondition fun a => f a + g a :=
  let ⟨B, c, m, b⟩ := hf; let ⟨B', c', m', b'⟩ := hg
  ⟨fun n => B n + B' n, Primrec.nat_add.to_comp.comp c c', m.add m', fun a => Nat.add_le_add (b a) (b' a)⟩

@[fun_prop] theorem pair2 {f : α → β} {g : α → γ} (hf : ShiftChainCondition f) (hg : ShiftChainCondition g) :
    ShiftChainCondition fun a => (f a, g a) :=
  hf.size.add hg.size

@[fun_prop] theorem sigma2 {J : β → Type} {f : α → Σ b, J b} (h : ShiftChainCondition f) : ShiftChainCondition fun a => (f a).1 := h

theorem sigma_mk {J : β → Type} {f : α → β} (h : ShiftChainCondition f) (j : ∀ a, J (f a)) :
    ShiftChainCondition fun a => (⟨f a, j a⟩ : Σ b, J b) := h

@[fun_prop] theorem val {p : β → Prop} {f : α → Subtype p} (h : ShiftChainCondition f) : ShiftChainCondition fun a => (f a).1 := h

@[fun_prop] theorem mul {f g : α → ℕ} (hf : ShiftChainCondition f) (hg : ShiftChainCondition g) :
    ShiftChainCondition fun a => f a * g a :=
  let ⟨B, c, m, b⟩ := hf; let ⟨B', c', m', b'⟩ := hg
  ⟨fun n => B n * B' n, Primrec.nat_mul.to_comp.comp c c', m.mul' m', fun a => Nat.mul_le_mul (b a) (b' a)⟩

@[fun_prop] theorem pow {f g : α → ℕ} (hf : ShiftChainCondition f) (hg : ShiftChainCondition g) :
    ShiftChainCondition fun a => f a ^ g a :=
  let ⟨B, c, m, b⟩ := hf; let ⟨B', c', m', b'⟩ := hg
  have le {x y x' y' : ℕ} (h : x ≤ x' + 1) (h' : y ≤ y') : x ^ y ≤ (x' + 1) ^ y' :=
    (Nat.pow_le_pow_left h _).trans (Nat.pow_le_pow_right (Nat.succ_pos _) h')
  ⟨fun n => (B n + 1) ^ B' n, (Primrec₂.unpaired'.1 Nat.Primrec.pow).to_comp.comp (Computable.succ.comp c) c',
    fun _ _ h => le (Nat.succ_le_succ (m h)) (m' h), fun a => le ((b a).trans (Nat.le_succ _)) (b' a)⟩

@[fun_prop] theorem sub2 {f g : α → ℕ} (hf : ShiftChainCondition f) : ShiftChainCondition fun a => f a - g a :=
    hf.of_le2 fun _ => Nat.sub_le _ _

@[fun_prop] theorem isBetweenAt_of_affine {f g : α → ℕ} (hf : ShiftChainCondition f) : ShiftChainCondition fun a =>
    f a / g a := hf.of_le2 fun _ => Nat.div_le_self _ _

@[fun_prop] theorem max {f g : α → ℕ} (hf : ShiftChainCondition f) (hg : ShiftChainCondition g) :
    ShiftChainCondition fun a => max (f a) (g a) :=
  (hf.add hg).of_le2 fun _ => by omega

@[fun_prop] theorem factorial2 {f : α → ℕ} (hf : ShiftChainCondition f) : ShiftChainCondition fun a => (f a).factorial :=
  (hf.pow hf).of_le2 fun _ => Nat.factorial_le_pow _

@[fun_prop] theorem nat_cast_real {f : α → ℕ} (hf : ShiftChainCondition f) : ShiftChainCondition fun a => (f a : ℝ) :=
  hf.of_sz_le fun _ => sz_le_iff_abs_le.2 (by simp)

@[fun_prop] theorem natCast_int {f : α → ℕ} (hf : ShiftChainCondition f) : ShiftChainCondition fun a => (f a : ℤ) := hf

@[fun_prop] theorem int_neg2 {f : α → ℤ} (hf : ShiftChainCondition f) : ShiftChainCondition fun a => -f a :=
  hf.of_sz_le fun _ => (Int.natAbs_neg _).le

@[fun_prop] theorem nat_abs {f : α → ℤ} (hf : ShiftChainCondition f) : ShiftChainCondition fun a => (f a).natAbs := hf

@[fun_prop] theorem nat_ceil {f : α → ℝ} (hf : ShiftChainCondition f) : ShiftChainCondition fun a => ⌈f a⌉₊ :=
  hf.of_sz_le fun a => Nat.ceil_mono (le_abs_self (f a))

@[fun_prop] theorem abs2 {f : α → ℝ} (hf : ShiftChainCondition f) : ShiftChainCondition fun a => |f a| :=
    hf.of_sz_le fun _ => by simp [sz_real]

@[fun_prop] theorem neg2 {f : α → ℝ} (hf : ShiftChainCondition f) : ShiftChainCondition fun a => -f a :=
    hf.of_sz_le fun _ => by simp [sz_real]

@[fun_prop] theorem real_add {f g : α → ℝ} (hf : ShiftChainCondition f) (hg : ShiftChainCondition g) :
    ShiftChainCondition fun a => f a + g a :=
  (hf.size.add hg.size).of_sz_le fun _ => sz_le_iff_abs_le.2 ((abs_add_le _ _).trans (by
    simpa using add_le_add (abs_le_sz _) (abs_le_sz _)))

@[fun_prop] theorem real_sub {f g : α → ℝ} (hf : ShiftChainCondition f) (hg : ShiftChainCondition g) :
    ShiftChainCondition fun a => f a - g a := by
  simpa [sub_eq_add_neg] using hf.real_add hg.neg2

@[fun_prop] theorem real_mul {f g : α → ℝ} (hf : ShiftChainCondition f) (hg : ShiftChainCondition g) :
    ShiftChainCondition fun a => f a * g a :=
  (hf.size.mul hg.size).of_sz_le fun _ => sz_le_iff_abs_le.2 (by
    simpa [abs_mul] using mul_le_mul (abs_le_sz _) (abs_le_sz _) (abs_nonneg _) (Nat.cast_nonneg _))

@[fun_prop] theorem real_pow {f : α → ℝ} {g : α → ℕ} (hf : ShiftChainCondition f) (hg : ShiftChainCondition g) :
    ShiftChainCondition fun a => f a ^ g a :=
  (hf.size.pow hg).of_sz_le fun _ => sz_le_iff_abs_le.2 (by
    simpa [abs_pow] using pow_le_pow_left₀ (abs_nonneg _) (abs_le_sz _) _)

@[fun_prop] theorem real_max {f g : α → ℝ} (hf : ShiftChainCondition f) (hg : ShiftChainCondition g) :
    ShiftChainCondition fun a => Max.max (f a) (g a) :=
  (hf.abs2.real_add hg.abs2).of_abs_le3 fun _ => (abs_max_le_max_abs_abs).trans
    (max_le (le_add_of_nonneg_right (abs_nonneg _)) (le_add_of_nonneg_left (abs_nonneg _)))

@[fun_prop] theorem exp {f : α → ℝ} (hf : ShiftChainCondition f) : ShiftChainCondition fun a => Real.exp (f a) :=
  ((const (Real.exp 1)).real_pow hf.size).of_abs_le3 fun a => by
    rw [Real.abs_exp, ← Real.exp_nat_mul, mul_one]
    exact Real.exp_le_exp.2 ((le_abs_self _).trans (abs_le_sz _))

@[fun_prop] theorem real_div_const {f : α → ℝ} (hf : ShiftChainCondition f) (c : ℝ) : ShiftChainCondition fun a =>
    f a / c := hf.real_mul (const c⁻¹)

theorem log_natCast {f : α → ℕ} (hf : ShiftChainCondition f) : ShiftChainCondition fun a => Real.log (f a) :=
  hf.nat_cast_real.of_abs_le3 fun a => by
    rw [abs_of_nonneg (Real.log_natCast_nonneg _)]
    exact Real.log_le_self (Nat.cast_nonneg _)

theorem log_of_inv {f : α → ℝ} (hf : ShiftChainCondition f) (hi : ShiftChainCondition fun a =>
    (f a)⁻¹) : ShiftChainCondition fun a => Real.log (f a) :=
  (hf.abs2.real_add hi.abs2).of_abs_le3 fun a => by
    have h1 := Real.log_le_self (abs_nonneg (f a))
    have h2 := Real.log_le_self (abs_nonneg (f a)⁻¹)
    rw [Real.log_abs] at h1 h2
    rw [Real.log_inv] at h2
    have := abs_nonneg (f a)
    have := abs_nonneg (f a)⁻¹
    exact abs_le.2 ⟨by linarith, by linarith⟩

theorem exists_uniform_sigma_size_bound {J : α → Type} {f : (Σ a, J a) → β} (h : ShiftChainCondition f) :
    ∃ c : α → ℕ, ShiftChainCondition c ∧ ∀ a j, sz (f ⟨a, j⟩) ≤ c a :=
  let ⟨B, c, m, b⟩ := h; ⟨fun a => B (sz a), ⟨B, c, m, fun _ => le_rfl⟩, fun a j => b ⟨a, j⟩⟩

theorem bound {f : α → ℝ} (h : ShiftChainCondition f) : ∃ B : ℕ → ℕ, ShiftChainCondition B ∧ Monotone B ∧ ∀ a, |f a| ≤ B (sz a) :=
  let ⟨B, c, m, b⟩ := h; ⟨B, of_computable c, m, fun a => sz_le_iff_abs_le.1 (b a)⟩

theorem iterate {G : ℕ → ℕ} (h : ShiftChainCondition G) : ∃ H : ℕ → ℕ, ShiftChainCondition H ∧ Monotone H ∧
    ∀ (x : ℕ → ℕ) (n b : ℕ), n ≤ b → x 0 ≤ b →
    (∀ i < n, ∃ c ≤ x i + b, x (i + 1) ≤ G c) → x n ≤ H b := by
  obtain ⟨B, c, m, le⟩ := h
  let F : ℕ → ℕ → ℕ := fun b n => Nat.rec b (fun _ s => s + B (s + b)) n
  have cF : Computable fun b => F b b := Computable.nat_rec Computable.id Computable.id
    (Primrec.nat_add.to_comp.comp (Computable.snd.comp Computable.snd) (c.comp
      (Primrec.nat_add.to_comp.comp (Computable.snd.comp Computable.snd) Computable.fst))).to₂
  obtain ⟨H, cH, hShift4, hNe3⟩ := of_computable cF
  refine ⟨H, of_computable cH, hShift4, fun x n b hn h0 hs => le_trans ?_ (hNe3 b)⟩
  have mono : Monotone (F b) := monotone_nat_of_le_succ fun _ => Nat.le_add_right _ _
  refine le_trans ?_ (mono hn)
  clear hn
  induction n with
  | zero => exact h0
  | succ n ih =>
    obtain ⟨c, h1, h2⟩ := hs n (Nat.lt_succ_self n)
    have := ih fun i hi => hs i (Nat.lt_succ_of_lt hi)
    exact h2.trans ((le c).trans ((m (h1.trans (Nat.add_le_add_right this b))).trans (Nat.le_add_left _ _)))

end ShiftChainCondition

namespace IsAdmissible8
variable {J J' : α → Type}

theorem fin {n : α → ℕ} (h : ShiftChainCondition n) : IsAdmissible8 fun a => Fin (n a) := ⟨fun _ => inferInstance, by simpa using h⟩

theorem const (ι : Type) [Finite ι] : IsAdmissible8 fun _ : α => ι := ⟨fun _ => inferInstance, .const _⟩

theorem comp (h : IsAdmissible8 J) {f : β → α} (hf : ShiftChainCondition f) : IsAdmissible8 fun b => J (f b) :=
    ⟨fun _ => h.1 _, h.2.comp hf⟩

theorem of_injective2 (h : IsAdmissible8 J) (e : ∀ a, J' a → J a) (he : ∀ a, Function.Injective (e a)) : IsAdmissible8 J' :=
  have := h.1; ⟨fun a => .of_injective _ (he a), h.2.of_le2 fun a => Nat.card_le_card_of_injective _ (he a)⟩

theorem subtype2 (h : IsAdmissible8 J) (p : ∀ a, J a → Prop) : IsAdmissible8 fun a => {j // p a j} :=
  h.of_injective2 (fun _ j => j.1) fun _ => Subtype.val_injective

theorem abelianProd (h : IsAdmissible8 J) (h' : IsAdmissible8 J') : IsAdmissible8 fun a => J a × J' a :=
  have := h.1; have := h'.1; ⟨fun _ => inferInstance, by simpa using h.2.mul h'.2⟩

theorem sum2 (h : IsAdmissible8 J) (h' : IsAdmissible8 J') : IsAdmissible8 fun a => J a ⊕ J' a :=
  have := h.1; have := h'.1; ⟨fun _ => inferInstance, by simpa using h.2.add h'.2⟩

theorem option (h : IsAdmissible8 J) : IsAdmissible8 fun a => Option (J a) :=
  have := h.1; ⟨fun _ => inferInstance, by simpa using h.2.add (.const 1)⟩

theorem arrow2 (h : IsAdmissible8 J) (h' : IsAdmissible8 J') : IsAdmissible8 fun a => J a → J' a :=
  have := h.1; have := h'.1; ⟨fun _ => inferInstance, by simpa [Nat.card_fun] using h'.2.pow h.2⟩

theorem finset (h : IsAdmissible8 J) : IsAdmissible8 fun a => Finset (J a) :=
  (h.arrow2 (const Prop)).of_injective2 (fun _ s j => j ∈ s) fun _ _ _ e => Finset.ext fun j => iff_of_eq (congrFun e j)

theorem sigma2 (h : IsAdmissible8 J) {I : ∀ a, J a → Type} (h' : IsAdmissible8 fun p : Σ a, J a =>
    I p.1 p.2) : IsAdmissible8 fun a => Σ j, I a j := by
  have := h.1
  have f : ∀ a j, Finite (I a j) := fun a j => h'.1 ⟨a, j⟩
  obtain ⟨c, hScaledBound, hc⟩ := h'.2.exists_uniform_sigma_size_bound
  refine ⟨fun _ => inferInstance, (h.2.mul hScaledBound).of_le2 fun a => ?_⟩
  have := Fintype.ofFinite (J a)
  rw [Nat.card_sigma, Nat.card_eq_fintype_card]
  exact (Finset.sum_le_card_nsmul _ _ _ fun j _ => hc a j).trans (by simp)

end IsAdmissible8

example (f : ℕ × ℝ → ℝ) (hf : ShiftChainCondition f) : ShiftChainCondition fun p : ℕ × ℕ × ℝ => f (p.1 ^ 2 + p.2.1,
    p.2.2 * (p.1 + 1)) + 3 * p.1 := by
  fun_prop

end ArithmeticCore.Vojta
