/- Reading edition
Combines height transfer and stage beta coefficient bounds to construct sharp degree
witnesses with size controlled by iterating a growth function.
-/

module
public import P.Arithmetic.E.EffectiveEliminationStatements

@[expose] public section

namespace ArithmeticCore.FrobeniusProjectiveFiltration.Vojta
open MvPolynomial ArithmeticCore.V.Vojta
open Fintype (card)

private theorem bounded_mono171 {σ : Type} {g g' : ℕ} {P : MvPolynomial σ ℤ} (h : Bounded2 g P)
    (hg : g ≤ g') : Bounded2 g' P :=
  ⟨h.1.trans hg, h.2.trans (Nat.pow_le_pow_right two_pos hg)⟩

private theorem univariate_coefficient_bound_mono {σ : Type} {g g' : ℕ} {q : Polynomial (MvPolynomial σ ℤ)}
    (h : UnivariateCoefficientBound g q) (hg : g ≤ g') : UnivariateCoefficientBound g' q :=
  ⟨h.1.trans hg, fun k => bounded_mono171 (h.2 k) hg⟩

private theorem bounded_root_relation_mono {τ R : Type} [CommRing R] {g g' : ℕ} {w : τ → R} {x : R}
    (h : isAlgebraicBounded g w x) (hg : g ≤ g') : isAlgebraicBounded g' w x := by
  obtain ⟨ν, hν, hNuProp, hx⟩ := h
  exact ⟨ν, univariate_coefficient_bound_mono hν hg, hNuProp, hx⟩

private theorem presentation_bounds_mono {ι : Type} [Fintype ι] [DecidableEq ι] {𝒟 : AlgebraicPresentation ι} {g g' : ℕ}
    (h : 𝒟.Bounds19 g) (hg : g ≤ g') : 𝒟.Bounds19 g' :=
  ⟨h.card_le.trans hg, fun l => univariate_coefficient_bound_mono (h.bounded l) hg, h.pos,
    bounded_mono171 h.normalization2 hg, h.normalizedBound, h.normalizedSpec⟩

private theorem le_growth23 {G : ℕ → ℕ} (hG : Good G) (b : ℕ) : b ≤ G b :=
  (Nat.le_add_right b 2).trans ((Nat.le_self_pow (by omega) _).trans (hG.2 b))

private theorem iterate_growth_mono6 {G : ℕ → ℕ} (hG : Good G) {k l : ℕ} (hkLe16 : k ≤ l) (b : ℕ) :
    G^[k] b ≤ G^[l] b :=
  monotone_nat_of_le_succ (f := fun j => G^[j] b)
    (fun j => by simpa only [Function.iterate_succ_apply'] using le_growth23 hG _) hkLe16

private theorem sharp_degree_witness_of_root_bounds (hE : algebraicOfExceptional) {G : ℕ → ℕ} (hG : Good G) (hT : BoundedAlgebraicityErase G)
    (hC : BoundedPresentationOrExceptional G) {ι F : Type} [Fintype ι] [DecidableEq ι] [Field F] [CharZero F] {g : ℕ}
    {S : Set (MvPolynomial ι ℤ)} {D : MvPolynomial ι ℤ} {t : ι → F} (hι : card ι ≤ g)
    (hS : allBounded g S) (hD : Bounded2 g D) (ht : IsCommonZero2 S t) (hAevalNe3 : aeval t D ≠ 0)
    (n : ℕ) (T : Finset ι) (h : ℕ) (hn : T.card = n) (hgh : g ≤ h)
    (hroots : ∀ l ∉ T, isAlgebraicBounded h (fun i : T => t i) (t l)) :
    ∃ 𝒟 : AlgebraicPresentation ι, 𝒟.Bounds19 (G^[2 * n + 1] h) ∧ 𝒟.IsLocalPresentation t S D := by
  induction n using Nat.strong_induction_on generalizing T h with
  | _ n ih =>
  rcases hC ι F h S D t T (hι.trans hgh) (fun q hq => bounded_mono171 (hS q hq) hgh)
    (bounded_mono171 hD hgh) ht hAevalNe3 hroots with ⟨𝒟, hs, hDegree30⟩ | hex
  · exact ⟨𝒟, presentation_bounds_mono hs (iterate_growth_mono6 hG (k := 1) (by omega) h), hDegree30⟩
  obtain ⟨i, hi, hri⟩ := hE ι F (G h) T t hex
  have hNPos : 0 < n := hn ▸ Finset.card_pos.2 ⟨i, hi⟩
  have hGrowth := le_growth23 hG (G h)
  obtain ⟨𝒟, hs, hDegree30⟩ := ih (n - 1) (by omega) (T.erase i) (G (G h))
    (by rw [Finset.card_erase_of_mem hi, hn]) (hgh.trans ((le_growth23 hG h).trans hGrowth))
    fun l hl => by
      by_cases hli : l = i
      · subst hli
        exact bounded_root_relation_mono hri hGrowth
      · exact hT ι F (G h) T i t (t l) hi hri (bounded_root_relation_mono
          (hroots l fun hNe => hl (Finset.mem_erase.2 ⟨hli, hNe⟩)) (le_growth23 hG h))
  refine ⟨𝒟, ?_, hDegree30⟩
  rwa [show G (G h) = G^[2] h from rfl, ← Function.iterate_add_apply,
    show 2 * (n - 1) + 1 + 2 = 2 * n + 1 by omega] at hs

theorem sharp_degree_witness_reduction : SharpWitnessOfPresentationDichotomy := by
  intro hE G G' hGMono hT hC ι F _ _ _ _ g S D t hι hS hD ht hAevalNe3
  obtain ⟨𝒟, hs, hDegree30⟩ := sharp_degree_witness_of_root_bounds hE hGMono.1 hT hC hι hS hD ht hAevalNe3 (card ι) Finset.univ g
    Finset.card_univ le_rfl fun l hl => absurd (Finset.mem_univ l) hl
  refine ⟨𝒟, presentation_bounds_mono hs ?_, hDegree30⟩
  have hsq : (g + 2) ^ 2 ≤ (g + 2) ^ (g + 2) := Nat.pow_le_pow_right (by omega) (by omega)
  have hIterBound : 2 * card ι + 1 ≤ G^[99] g :=
    calc 2 * card ι + 1 ≤ G^[1] g := by
          have := hGMono.1.2 g
          simp only [Function.iterate_one]
          nlinarith
      _ ≤ G^[99] g := iterate_growth_mono6 hGMono.1 (by omega) g
  exact (iterate_growth_mono6 hGMono.1 hIterBound g).trans (hGMono.2 g)

end ArithmeticCore.FrobeniusProjectiveFiltration.Vojta
