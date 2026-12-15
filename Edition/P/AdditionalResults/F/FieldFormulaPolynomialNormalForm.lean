/- Reading edition
Shows that field formula satisfaction defines a constructible locus and converts it into
finite systems of polynomial equations and inequations over algebraically closed fields.
-/

import P.AdditionalResults.F.FieldFormulaBoundPrinciples
import P.AdditionalResults.C.ConstructibleFieldEvaluationLoci
set_option autoImplicit false
noncomputable section
namespace Complexes.ConstructibleFieldLoci
open MvPolynomial PrimeSpectrum Topology Set
def extendByZero2 {α : Type} [Zero α] {m : ℕ} (y : Fin m → α) (i : ℕ) : α := if h : i < m then y ⟨i, h⟩ else 0
theorem eval_comp_interleave_zero_extend {K : Type} [Field K] {m : ℕ} (e : ℕ → K) (y : Fin m → K) :
    (eval₂Hom (ev e) y).comp (ev (interleave2 (fun i => C (X i)) (extendByZero2 X) : ℕ → MvPolynomial (Fin m) (MvPolynomial ℕ ℤ))) = ev (interleave2 e (extendByZero2 y)) := by
  rw [comp_ev]
  refine congrArg ev (_root_.funext fun n => ?_)
  simp only [Function.comp_apply, interleave2, extendByZero2]
  split_ifs
  · rw [eval₂Hom_C, ev_X]
  · rw [eval₂Hom_X']
  · rw [map_zero]
theorem localPairing (φ : CodedFieldFormula) : ∀ n, ∃ s, IsConstructible s ∧ ∀ (K : Type) [Field K] [IsAlgClosed K] (e : ℕ → K), φ.holdsOnAssignment K n e ↔ point2 (ev e) ∈ s := by
  induction φ with
  | add => exact fun _ => ⟨_, isConstructible_zeroLocus_singleton (X 0 + X 1 - X 2), fun K _ _ e => show e 0 + e 1 = e 2 ↔ ev e _ = 0 by rw [map_sub, map_add, ev_X, ev_X, ev_X, sub_eq_zero]⟩
  | mul => exact fun _ => ⟨_, isConstructible_zeroLocus_singleton (X 0 * X 1 - X 2), fun K _ _ e => show e 0 * e 1 = e 2 ↔ ev e _ = 0 by rw [map_sub, map_mul, ev_X, ev_X, ev_X, sub_eq_zero]⟩
  | one => exact fun _ => ⟨_, isConstructible_zeroLocus_singleton (X 0 - 1), fun K _ _ e => show e 0 = 1 ↔ ev e _ = 0 by rw [map_sub, map_one, ev_X, sub_eq_zero]⟩
  | not φ ih =>
    intro n
    obtain ⟨s, hs, h⟩ := ih n
    exact ⟨sᶜ, hs.compl, fun K _ _ e => not_congr (h K e)⟩
  | and φ ψ ih ih' =>
    intro n
    obtain ⟨s, hs, h⟩ := ih n
    obtain ⟨s', hs', h'⟩ := ih' n
    exact ⟨s ∩ s', hs.inter hs', fun K _ _ e => and_congr (h K e) (h' K e)⟩
  | ex φ ih =>
    intro n
    obtain ⟨s, hs, h⟩ := ih n
    obtain ⟨T, rfl⟩ := exists_eq_constructibleSet hs
    obtain ⟨m, hm⟩ := exists_finite_support_constructible T
    refine ⟨_, isConstructible_image_comap_C (isConstructible_preimage_comap (ev (interleave2 (fun i => C (X i)) (extendByZero2 X) : ℕ → MvPolynomial (Fin m) (MvPolynomial ℕ ℤ))) hs), fun K _ _ e => ⟨fun ⟨e', h'⟩ => ?_, ?_⟩⟩
    · refine ⟨point2 (eval₂Hom (ev e) fun i : Fin m => e' i), ?_, ?_⟩
      · rw [mem_preimage, comap_kerPoint, eval_comp_interleave_zero_extend]
        refine hm K _ _ (fun i hi => ?_) ((h K _).1 h')
        have : i / 2 < m := (Nat.div_le_self i 2).trans_lt hi
        simp only [interleave2, extendByZero2, this, dite_true]
      · rw [comap_kerPoint]
        exact congrArg point2 (RingHom.ext fun r => eval₂Hom_C _ _ r)
    · rintro ⟨q, ⟨t, ht, h1, h2⟩, hq⟩
      obtain ⟨y, hyEval, y2⟩ := exists_point_of_not_mem (ev e) q hq h2
      exact ⟨extendByZero2 y, (h K _).2 ⟨t, ht, fun p hp => (RingHom.congr_fun (eval_comp_interleave_zero_extend e y) p).symm.trans (hyEval _ (h1 p hp)), fun z => y2 ((RingHom.congr_fun (eval_comp_interleave_zero_extend e y) _).trans z)⟩⟩
  | all φ ih =>
    intro n
    choose s hs h using ih
    exact ⟨_, IsConstructible.biInter (finite_Iio n.unpair.2) fun i _ => hs (Nat.pair n.unpair.1 i), fun K _ _ e =>
      (forall₂_congr fun i _ => h _ K e).trans mem_iInter₂.symm⟩
  | reindex2 f r _ _ φ ih =>
    intro n
    obtain ⟨s, hs, h⟩ := ih (f n)
    refine ⟨_, isConstructible_preimage_comap (ev fun i => X (r n i)) hs, fun K _ _ e => (h K _).trans ?_⟩
    rw [mem_preimage, comap_kerPoint, comp_ev, show (ev e ∘ fun i => X (r n i)) = fun i => e (r n i) from _root_.funext fun i => ev_X e _]

theorem field_formula_polynomial_normal_form : Complexes.PolynomialNormalForm := fun φ n => by
  obtain ⟨s, hs, h⟩ := localPairing φ n
  obtain ⟨T, rfl⟩ := exists_eq_constructibleSet hs
  exact ⟨T, h⟩
end Complexes.ConstructibleFieldLoci
