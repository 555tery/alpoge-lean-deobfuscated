/- Reading edition
Defines finite weighted point expansions of compatibility tensors and develops their
behavior under products, matrix blocks, and coordinate dependence conditions.
-/

module

public import P.Auxiliary.K.KernelPairingTransformations

@[expose] public section

open Finset
noncomputable section
namespace AuxiliaryTheory.PlanarValuation.Compatibility
variable {A B ι : Type} {P : A → Type} {P' : B → Type} [∀ ω, Fintype (P ω)] [∀ ω, Fintype (P' ω)]

def HasPointExpansion (e : Compatibility A) (n : ∀ ω, P ω → ∀ l, e.X l) (c : ∀ ω, P ω → ℚ) : Prop :=
  ∀ ω x, e.T ω x = ∑ p, ratIndicator (x = n ω p) * c ω p

theorem HasPointExpansion.self (e : Compatibility A) : e.HasPointExpansion (fun _ y => y) e.T := fun ω x =>
    (sum_indicator_eq_mul_rev x (e.T ω)).symm

def join2 (e : Compatibility A) (f : Compatibility B) (x : ∀ l, e.X l) (y : ∀ l, f.X l) : ∀ l, (e.mul f).X l := Sum.rec x y

theorem upper_stack_join (e : Compatibility A) (f : Compatibility B) (x y) : (e.mul f).UpperStack (join2 e f x y) =
    e.UpperStack x + f.UpperStack y := upper_stack_mul ..

theorem HasPointExpansion.mul {e : Compatibility A} {f : Compatibility B} {n c n' c'} (h : e.HasPointExpansion (P :=
    P) n c) (h' : f.HasPointExpansion (P := P') n' c') :
    (e.mul f).HasPointExpansion (P := fun ω => P ω.1 × P' ω.2) (fun ω p => join2 e f (n ω.1 p.1) (n' ω.2 p.2))
      fun ω p => c ω.1 p.1 * c' ω.2 p.2 := fun ω x => by
  refine (congrArg₂ (· * ·) (h _ _) (h' _ _)).trans ((sum_mul_sum ..).trans ?_)
  rw [Fintype.sum_prod_type]
  refine sum_congr rfl fun p _ => sum_congr rfl fun p' _ => (mul_mul_mul_comm ..).trans (congrArg (· * _) ?_)
  refine (rat_indicator_and _ _).symm.trans (congrArg ratIndicator (propext ⟨fun H => funext ?_, ?_⟩))
  · rintro (l | l)
    exacts [congrFun H.1 l, congrFun H.2 l]
  · rintro rfl
    exact ⟨rfl, rfl⟩

theorem HasPointExpansion.matrixBlock [Fintype ι] {a : ι → Compatibility A} {P : ι → A → Type} [∀ i ω, Fintype (P i ω)]
    {n : ∀ i ω, P i ω → ∀ l, (a i).X l} {c : ∀ i ω, P i ω → ℚ}
    (h : ∀ i, (a i).HasPointExpansion (P := P i) (n i) (c i)) :
    (matrixBlock a).HasPointExpansion (P := fun ω => P ω.1 ω.2) (fun ω p => copyIndex a ω.1 (n ω.1 ω.2 p)) fun ω =>
        c ω.1 ω.2 := fun ω x => by
  simp only [matrix_block_tensor_expansion, h ω.1 ω.2, mul_sum]
  rw [sum_comm]
  refine sum_congr rfl fun p _ => ?_
  simp only [mul_left_comm (ratIndicator (x = copyIndex a ω.1 _)), sum_indicator_eq_mul2]

theorem HasPointExpansion.compare_of_coordinate_dependence {e e' : Compatibility A} {m n c} (h : e.HasPointExpansion (P :=
    P) m c) (h' : e'.HasPointExpansion n c)
    (hDetOne5 : ∀ l ω p ω' p', (∀ l', e'.d l' = e.d l → n ω p l' = n ω' p' l') → m ω p l = m ω' p' l)
    (hw : ∀ ω p, e.UpperStack (m ω p) ≤ e'.UpperStack (n ω p)) : e.Loc e' := by
  let R (l : e.L) (x : ∀ l, e.X l) (x' : ∀ l, e'.X l) : Prop :=
    ∃ ω p, (∀ l', e'.d l' = e.d l → x' l' = n ω p l') ∧ x l = m ω p l
  have hR (x ω p) : (∀ l, R l x (n ω p)) ↔ x = m ω p :=
    ⟨fun H => funext fun l => let ⟨ω', p', h₁, h₂⟩ := H l; h₂.trans (hDetOne5 l ω p ω' p' h₁).symm,
      fun H l => ⟨ω, p, fun _ _ => rfl, congrFun H l⟩⟩
  refine Loc.of_finite_expansion n c h' (indicator_mem_of_local_forall e.d R (fun l x₁ x₂ x₁' x₂' h₁ h₂ => propext ?_) fun _ _ => Iff.rfl)
    (fun ω x => by simp only [hR, h ω x]) fun ω x p _ hx => ?_
  · refine exists₂_congr fun ω p => and_congr (forall₂_congr fun l' hl' => ?_) ?_
    · rw [h₂ l' hl']
    · rw [h₁ l rfl]
  · obtain rfl := (hR _ _ _).1 (rat_indicator_ne_zero_iff.1 hx)
    exact hw ω p

end AuxiliaryTheory.PlanarValuation.Compatibility
