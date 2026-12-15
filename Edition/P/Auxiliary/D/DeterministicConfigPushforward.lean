/- Reading edition
Introduces deterministic configurations and pushforward along maps, proves closure of
determinism under standard operations, and shows injective pushforward changes exponential
values only by an explicit cardinality factor.
-/

module

public import P.Auxiliary.C.CompatibilityLimitsAndEigenMatrixRanks

@[expose] public section

open Finset Filter Topology
noncomputable section
namespace AuxiliaryTheory.PlanarValuation.Transfer2

variable {A B ι κ : Type}

structure IsDeterministic (e : Compatibility A) (ψ : A → ∀ l, e.X l) : Prop where
  one : ∀ ω, e.T ω (ψ ω) = 1
  zero : ∀ ω x, x ≠ ψ ω → e.T ω x = 0
  wt : ∀ l x, e.wt l x = 0

def push (e : Compatibility B) (φ : B → A) : Compatibility A := { e with T := Function.extend φ e.T 0 }

private theorem energy_eq_offset_of_zero_weights {e : Compatibility A} (h : ∀ l x, e.wt l x = 0) (x : ∀ l,
    e.X l) : e.UpperStack x = e.w0 := by
  simp [Compatibility.UpperStack, h]

open Classical in
private def deterministicCoupling (e : Compatibility B) (e' : Compatibility A) (ψ : B → ∀ l, e.X l) (ψ' : B → ∀ l, e'.X l) :
    LocalKernel ℚ e.X e'.X e.d e'.d where
  Z := (insert 0 (univ.image e.d ∪ univ.image e'.d) : Finset EuclideanPlane)
  place z := z
  p l := ⟨e.d l, by simp⟩
  p' l := ⟨e'.d l, by simp⟩
  hp _ := rfl
  hp' _ := rfl
  A z x x' := if ∃ β, (∀ l, e.d l = z → x l = ψ β l) ∧ ∀ l, e'.d l = z → x' l = ψ' β l then 1 else 0
  loc z x₁ x₂ x₁' x₂' h h' := by
    refine if_congr (exists_congr fun β => and_congr (forall₂_congr fun l hl => ?_)
      (forall₂_congr fun l hl => ?_)) rfl rfl
    · rw [h l (Subtype.ext hl)]
    · rw [h' l (Subtype.ext hl)]

theorem push_refines_of_deterministic {e : Compatibility B} {e' : Compatibility A} {φ : B →
    A} (hφ : Function.Injective φ) {ψ : B → ∀ l, e.X l}
    (he : IsDeterministic e ψ) (ψ' : B → ∀ l, e'.X l) (hwt : ∀ l x, e'.wt l x = 0) (hBase4 : ∀ β, e'.T (φ β) (ψ' β) = 1)
    (hSupport20 : ∀ α x' β₀, e'.T α x' ≠ 0 → (∀ l, e'.d l = 0 → x' l = ψ' β₀ l) → ∃ β, α = φ β ∧ x' = ψ' β)
    (hd : ∀ l, e.d l = 0 ∨ ∃ l', e'.d l' = e.d l)
    (hDetermined8 : ∀ l β β', (∀ l', e'.d l' = e.d l → ψ' β l' = ψ' β' l') → ψ β l = ψ β' l)
    (hw : e.w0 ≤ e'.w0) : (push e φ).Reaches e' := by
  classical
  refine Relation.ReflTransGen.single ⟨hd, deterministicCoupling e e' ψ ψ', fun α x => ?_, fun _ x x' _ _ => ?_⟩
  · have key : ∀ x', (∏ z, (deterministicCoupling e e' ψ ψ').A z x x') * e'.T α x' ≠ 0 → ∃ β, α = φ β ∧ x' = ψ' β := by
      intro x' h
      obtain ⟨h₁, h₂⟩ := mul_ne_zero_iff.1 h
      have h₀ := prod_ne_zero_iff.1 h₁ ⟨0, mem_insert_self _ _⟩ (mem_univ _)
      obtain ⟨β₀, -, hβ₀⟩ := (ite_ne_right_iff.1 h₀).1
      exact hSupport20 α x' β₀ h₂ hβ₀
    by_cases hα : ∃ β, φ β = α
    · obtain ⟨β, rfl⟩ := hα
      rw [Fintype.sum_eq_single (ψ' β) fun x' hx' => by
        by_contra h
        obtain ⟨β', h₁, h₂⟩ := key x' h
        exact hx' (hφ h₁ ▸ h₂)]
      change Function.extend φ e.T 0 (φ β) x = _
      rw [hφ.extend_apply, hBase4, mul_one]
      by_cases hx : x = ψ β
      · subst hx
        exact (he.one β).trans (prod_eq_one fun z _ => ite_eq_left ⟨β, fun l _ => rfl, fun _ _ => rfl⟩).symm
      · obtain ⟨l, hl⟩ := Function.ne_iff.1 hx
        refine (he.zero β x hx).trans
          (prod_eq_zero (mem_univ ((deterministicCoupling e e' ψ ψ').p l)) (ite_eq_right ?_)).symm
        rintro ⟨β', h₁, h₂⟩
        exact hl ((h₁ l rfl).trans (hDetermined8 l β β' h₂).symm)
    · change Function.extend φ e.T 0 α x = _
      rw [Function.extend_apply' _ _ _ hα]
      refine (sum_eq_zero fun x' _ => ?_).symm
      by_contra h
      obtain ⟨β, h₁, -⟩ := key x' h
      exact hα ⟨β, h₁.symm⟩
  · rw [energy_eq_offset_of_zero_weights (e := push e φ) he.wt, energy_eq_offset_of_zero_weights hwt]
    exact hw

theorem push_id_eq (e : Compatibility A) : push e id = e := by
  unfold push
  rw [Function.extend_id]

theorem IsDeterministic.eq_of_T_ne_zero {e : Compatibility A} {ψ} (h : IsDeterministic e ψ) {ω x} (hx : e.T ω x ≠ 0) : x = ψ ω :=
  by_contra fun H => hx (h.zero ω x H)

theorem refines_of_deterministic {e e' : Compatibility A} {ψ ψ'} (he : IsDeterministic e ψ) (hOneLeE4 : IsDeterministic e' ψ')
    (hd : ∀ l, e.d l = 0 ∨ ∃ l', e'.d l' = e.d l)
    (hDetermined8 : ∀ l β β', (∀ l', e'.d l' = e.d l → ψ' β l' = ψ' β' l') → ψ β l = ψ β' l)
    (hw : e.w0 ≤ e'.w0) : e.Reaches e' := by
  have := push_refines_of_deterministic Function.injective_id he ψ' hOneLeE4.wt hOneLeE4.one
    (fun α _ _ h _ => ⟨α, rfl, hOneLeE4.eq_of_T_ne_zero h⟩) hd hDetermined8 hw
  rwa [push_id_eq] at this

namespace IsDeterministic
variable {e : Compatibility A} {ψ : A → ∀ l, e.X l} {e' : Compatibility B} {ψ' : B → ∀ l, e'.X l}

theorem basis2 (A : Type) [Fintype A] : IsDeterministic (Compatibility.basis2 A) fun ω _ => ω where
  one _ := by classical exact ite_eq_left rfl
  zero _ _ h := by classical exact ite_eq_right fun H => h (funext fun _ => H)
  wt _ _ := rfl

theorem up (h : IsDeterministic e ψ) (c : ℝ) : IsDeterministic (e.up c) ψ := ⟨h.one, h.zero, h.wt⟩
theorem reflect2 (h : IsDeterministic e ψ) : IsDeterministic e.reflect2 ψ := ⟨h.one, h.zero, h.wt⟩
theorem scale_transfer_props (h : IsDeterministic e ψ) (t : ℝ) : IsDeterministic (e.scale_transfer_props t) ψ :=
  ⟨h.one, h.zero, fun l x => (congrArg (t * ·) (h.wt l x)).trans (mul_zero t)⟩
theorem comap2 (h : IsDeterministic e ψ) (f : B → A) : IsDeterministic (e.comap2 f) fun β => ψ (f β) :=
  ⟨fun _ => h.one _, fun _ => h.zero _, h.wt⟩

theorem mul (h : IsDeterministic e ψ) (h' : IsDeterministic e' ψ') :
    IsDeterministic (e.mul e') fun ω => Sum.rec (ψ ω.1) (ψ' ω.2) where
  one ω := (congrArg₂ (· * ·) (h.one ω.1) (h'.one ω.2)).trans (mul_one 1)
  zero ω x hx := by
    by_contra H
    obtain ⟨h₁, h₂⟩ := mul_ne_zero_iff.1 H
    refine hx (funext ?_)
    rintro (l | l)
    exacts [congrFun (h.eq_of_T_ne_zero h₁) l, congrFun (h'.eq_of_T_ne_zero h₂) l]
  wt := by
    rintro (l | l) x
    exacts [h.wt l x, h'.wt l x]

theorem stack {P : Type} [Fintype P] {A : P → Type} {e : ∀ p, Compatibility (A p)} {ψ : ∀ p, A p → ∀ l, (e p).X l}
    (h : ∀ p, IsDeterministic (e p) (ψ p)) : IsDeterministic (Compatibility.stack e) fun ω l => ψ l.1 (ω l.1) l.2 where
  one ω := prod_eq_one fun p _ => (h p).one _
  zero ω x hx := by
    obtain ⟨l, hl⟩ := Function.ne_iff.1 hx
    exact prod_eq_zero (mem_univ l.1) ((h l.1).zero _ _ fun H => hl (congrFun H l.2))
  wt l x := (h l.1).wt l.2 x

end IsDeterministic

private theorem block_push_T_apply (a : ι → Compatibility B) [Fintype ι] {φ : B → A} (hφ : Function.Injective φ) (i : ι) (β : B) :
    (Compatibility.matrixBlock fun i => push (a i) φ).T (i, φ β) = (Compatibility.matrixBlock a).T (i, β) := by
  funext z
  simp only [Compatibility.matrixBlock, push, hφ.extend_apply]

private theorem block_push_T_of_not_mem_range (a : ι → Compatibility B) [Fintype ι] {φ : B → A} (i : ι) {α : A} (hα : α ∉ Set.range φ) :
    (Compatibility.matrixBlock fun i => push (a i) φ).T (i, α) = 0 := by
  funext z
  simp only [Compatibility.matrixBlock, push, Function.extend_apply' _ _ _ hα, WeightedTensor.embedBranch,
      Pi.zero_apply, ite_self, sum_const_zero]

theorem ex_eq_exp_card_mul_push [Fintype A] [Fintype B] [Fintype ι] [Fintype κ] (F : Flat) {φ : B → A}
    (hφ : Function.Injective φ) (s G : ℝ) (b : κ → Compatibility B) (a : ι → Compatibility B) (m : Matrix κ ι ℚ) :
    (matrixPair s b a m).ex F G = Real.exp (s * (Real.log (Fintype.card A) - Real.log (Fintype.card B)) / G) *
      (matrixPair s (fun k => push (b k) φ) (fun i => push (a i) φ) m).ex F G := by
  classical
  have hT : (matrixPair s (fun k => push (b k) φ) (fun i => push (a i) φ) m).T = (matrixPair s b a m).T := by
    funext z
    simp only [matrixPair, WeightedTensor.up, contract2, Fintype.sum_prod_type, ite_mul, zero_mul, sum_ite_eq, mem_univ, ite_true]
    refine sum_congr rfl fun k _ => (Fintype.sum_of_injective φ hφ _ _ (fun α hα => ?_) fun β => ?_).symm
    · refine sum_eq_zero fun i _ => mul_eq_zero_of_left (mul_eq_zero_of_right _ ?_) _
      exact congrFun (block_push_T_of_not_mem_range b k hα) _
    · simp only [block_push_T_apply _ hφ]
      rfl
  have h : (matrixPair s (fun k => push (b k) φ) (fun i => push (a i) φ) m) =
      ((matrixPair s b a m).withTensor2 (matrixPair s (fun k => push (b k) φ) (fun i => push (a i) φ) m).T).up
        (-(s * (Real.log (Fintype.card A) - Real.log (Fintype.card B)))) := by
    simp only [matrixPair, WeightedTensor.up, WeightedTensor.withTensor2, contract2, Compatibility.matrixBlock, push]
    congr 1
    ring
  rw [h, hT, WeightedTensor.ex_up, ← mul_assoc, ← Real.exp_add, neg_div, add_neg_cancel, Real.exp_zero, one_mul]
  rfl

end AuxiliaryTheory.PlanarValuation.Transfer2
