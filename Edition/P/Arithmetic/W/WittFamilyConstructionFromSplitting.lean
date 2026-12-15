/- Reading edition
Uses a Witt splitting hypothesis, unit criteria from integer products, and compatibility
of evaluation and dehomogenization with coefficient maps to construct the required Witt
family.
-/

module
public import P.Arithmetic.S.SquarefreeFormHeightAssemblyInputs
public import Mathlib.RingTheory.WittVector.DiscreteValuationRing

@[expose] public section

noncomputable section
namespace ArithmeticCore.Gadget
open AuxiliaryTheory MvPolynomial NumberField

namespace WittFamilyFromSplitting

variable {p : ℕ} [Fact p.Prime]

theorem is_unit_witt_int_cast_of_not_dvd {n : ℤ} (h : ¬ (p : ℤ) ∣ n) :
    IsUnit ((n : ℤ) : WittVector p (PrimeCoordinates.PrimeFieldClosure p)) := by
  apply WittVector.isUnit_of_coeff_zero_ne_zero
  have hc : WittVector.constantCoeff ((n : WittVector p (PrimeCoordinates.PrimeFieldClosure p))) = (n : PrimeCoordinates.PrimeFieldClosure p) :=
    map_intCast _ _
  rw [WittVector.constantCoeff_apply] at hc
  rw [hc]
  intro h0
  exact h ((CharP.intCast_eq_zero_iff (PrimeCoordinates.PrimeFieldClosure p) p n).1 h0)

theorem isUnit_of_prod_eq_int_not_dvd {R : Type} [CommRing R] {d : ℕ}
    (σ : Fin d → (R →+* WittVector p (PrimeCoordinates.PrimeFieldClosure p))) {x : R} {N : ℤ}
    (hx : ∏ i, σ i x = (N : WittVector p (PrimeCoordinates.PrimeFieldClosure p))) (hN : ¬ (p : ℤ) ∣ N) (i : Fin d) :
    IsUnit (σ i x) :=
  isUnit_of_dvd_unit (hx ▸ Finset.dvd_prod_of_mem _ (Finset.mem_univ i)) (is_unit_witt_int_cast_of_not_dvd hN)

theorem eval_binary_form_map_zero_one {R S : Type} [CommRing R] [CommRing S] (f : R →+* S)
    (G : MvPolynomial (Fin 2) R) : evalBinaryForm (map f G) 0 1 = f (evalBinaryForm G 0 1) := by
  rw [evalBinaryForm, evalBinaryForm, eval_map, eval, coe_eval₂Hom, hom_eval₂, RingHom.comp_id]
  congr 1
  funext i
  fin_cases i <;> simp

theorem dehomogenize_at_first_one_map {R S : Type} [CommRing R] [CommRing S] (f : R →+* S)
    (G : MvPolynomial (Fin 2) R) : dehomogenizeAtFirstOne (map f G) = Polynomial.map f (dehomogenizeAtFirstOne G) := by
  induction G using MvPolynomial.induction_on with
  | C a => simp [dehomogenizeAtFirstOne]
  | add a b ha hb =>
    simp only [dehomogenizeAtFirstOne] at ha hb ⊢
    rw [map_add, map_add, map_add, ha, hb, Polynomial.map_add]
  | mul_X a n ha =>
    simp only [dehomogenizeAtFirstOne] at ha ⊢
    rw [map_mul, map_mul, map_mul, ha, Polynomial.map_mul, map_X, aeval_X, aeval_X]
    congr 1
    fin_cases n <;> simp

end WittFamilyFromSplitting

theorem witt_family_from_splitting : WittFamilyFromSplitting := by
  intro hR F _ _ p _ d q σ hσ G s₀ n₀ M Δ Target2 u w hq hG hΔ hBezout hp
  have hpr : Prime (p : ℤ) := Nat.prime_iff_prime_int.mp Fact.out
  simp only [hpr.dvd_mul, not_or] at hp
  obtain ⟨⟨⟨hs, hn⟩, hM⟩, hN⟩ := hp
  have hDeltaUnit2 : ∀ i, IsUnit (σ i Δ) := WittFamilyFromSplitting.isUnit_of_prod_eq_int_not_dvd σ (hσ Δ) hN
  have hlead : ∀ i, IsUnit (σ i (evalBinaryForm G 0 1)) := fun i => by
    have h := hDeltaUnit2 i
    rw [hΔ, map_mul] at h
    exact isUnit_of_mul_isUnit_left h
  have hIsUnit2 : ∀ i, IsUnit (σ i Target2) := fun i => by
    have h := hDeltaUnit2 i
    rw [hΔ, map_mul] at h
    exact isUnit_of_mul_isUnit_right h
  have hroots := fun i => hR p q (map (σ i) G) hq (hG.map _)
    (by rw [WittFamilyFromSplitting.eval_binary_form_map_zero_one]; exact hlead i) (σ i Target2) (u.map (σ i)) (w.map (σ i)) (hIsUnit2 i)
    (by rw [WittFamilyFromSplitting.dehomogenize_at_first_one_map, Polynomial.derivative_map, ← Polynomial.map_mul, ← Polynomial.map_mul,
      ← Polynomial.map_add, hBezout, Polynomial.map_C])
  choose θ hθ hMapEq42 using hroots
  refine ⟨⟨fun i => σ i (evalBinaryForm G 0 1), θ, fun _ => ![(s₀ : WittVector p (PrimeCoordinates.PrimeFieldClosure p)), n₀, M], hlead, hθ,
    ?_⟩, fun i => ?_, fun i => rfl⟩
  · intro i c
    fin_cases c
    · exact WittFamilyFromSplitting.is_unit_witt_int_cast_of_not_dvd hs
    · exact WittFamilyFromSplitting.is_unit_witt_int_cast_of_not_dvd hn
    · exact WittFamilyFromSplitting.is_unit_witt_int_cast_of_not_dvd hM
  · rw [WittSplittingData.tripleForm]
    dsimp only
    rw [← WittFamilyFromSplitting.eval_binary_form_map_zero_one]
    exact (hMapEq42 i).symm

end ArithmeticCore.Gadget
