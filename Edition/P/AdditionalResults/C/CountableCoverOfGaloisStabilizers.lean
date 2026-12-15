/- Reading edition
Uses countability of the algebraic numbers to find a finite agreement neighborhood inside
one member of a countable relatively closed cover of a pointwise stabilizer.
-/

import P.AdditionalResults.C.ComputableFunctionAndPredicateRules
import P.AdditionalResults.F.FiniteGaloisRestrictionAndPowers
import P.AdditionalResults.C.ComplexAutomorphismExtensionAndFixedField
import P.AdditionalResults.E.EtaleIdentityChartsAndDimension

namespace ThetaArithmetic.T

open CategoryTheory AlgebraicGeometry Matrix AbelianVarietyArithmetic
variable {p : Fin 6 → ℂ × ℂ} {M : ComplexSubfield} {e : AlgNumbers →+* ℂ} {B : AbelianVariety3 M} {σ τ : RingAut ℂ}

theorem exists_places_dvd_norm_prod_le (e : AlgNumbers →+* ℂ) (g : RingAut AlgNumbers) : ∃ σ : RingAut ℂ, ∀ z, σ (e z) = e (g z) := by
  exact extend_field_aut_to_complex e g

theorem countable_algebraic_numbers : Countable AlgNumbers := Set.countable_univ_iff.1 ((Algebraic.countable ℚ AlgNumbers).mono
  fun x _ => (AlgebraicClosure.isAlgebraic ℚ).isAlgebraic x)

theorem exists_agreement_set_in_closed_cover {ι : Type} [Countable ι] (S₀ : Finset AlgNumbers) (C : ι → Set (absoluteGaloisGroup M))
    (h₁ : ∀ g : absoluteGaloisGroup M, (∀ z ∈ S₀, g.1 z = z) → ∃ i, g ∈ C i)
    (h₂ : ∀ i (g : absoluteGaloisGroup M), (∀ z ∈ S₀, g.1 z = z) → g ∉ C i → ∃ S : Finset AlgNumbers, ∀ g' : absoluteGaloisGroup M,
      (∀ z ∈ S₀, g'.1 z = z) → (∀ z ∈ S, g'.1 z = g.1 z) → g' ∉ C i) :
    ∃ (i : ι) (g₀ : absoluteGaloisGroup M) (S : Finset AlgNumbers), (∀ z ∈ S₀, g₀.1 z = z) ∧ ∀ g : absoluteGaloisGroup M,
      (∀ z ∈ S₀, g.1 z = z) → (∀ z ∈ S, g.1 z = g₀.1 z) → g ∈ C i := by
  classical
  have := countable_algebraic_numbers
  obtain ⟨i₀, -⟩ := h₁ 1 fun _ _ => rfl
  have : Nonempty ι := ⟨i₀⟩
  obtain ⟨z, hz⟩ := exists_surjective_nat (ι × AlgNumbers)
  by_contra! H
  have st : ∀ (n : ℕ) (x : {g : absoluteGaloisGroup M // ∀ z ∈ S₀, g.1 z = z} × Finset AlgNumbers),
      ∃ y : {g : absoluteGaloisGroup M // ∀ z ∈ S₀, g.1 z = z} × Finset AlgNumbers, x.2 ⊆ y.2 ∧ (z n).2 ∈ y.2 ∧
        (∀ a ∈ x.2, y.1.1.1 a = x.1.1.1 a) ∧ ∀ g : absoluteGaloisGroup M, (∀ z ∈ S₀, g.1 z = z) →
          (∀ a ∈ y.2, g.1 a = y.1.1.1 a) → g ∉ C (z n).1 := fun n x => by
    obtain ⟨g, g1, g2, hComp10⟩ := H (z n).1 x.1.1 x.2 x.1.2
    obtain ⟨S, hS⟩ := h₂ _ g g1 hComp10
    exact ⟨(⟨g, g1⟩, insert (z n).2 (x.2 ∪ S)), fun a ha => by simp [ha], by simp, g2,
      fun g' a b => hS g' a fun c hc => b c (by simp [hc])⟩
  choose F f1 f2 hAnalytic47 hConstraint using st
  let x : ℕ → {g : absoluteGaloisGroup M // ∀ z ∈ S₀, g.1 z = z} × Finset AlgNumbers :=
    Nat.rec (⟨1, fun _ _ => rfl⟩, ∅) F
  have mono : ∀ n, ∀ a ∈ (x n).2, ∀ m, n ≤ m → a ∈ (x m).2 ∧ (x m).1.1.1 a = (x n).1.1.1 a :=
    fun n a ha m l => by
      induction l with
      | refl => exact ⟨ha, rfl⟩
      | step _ ih => exact ⟨f1 _ _ ih.1, (hAnalytic47 _ _ a ih.1).trans ih.2⟩
  choose G hG using fun a : AlgNumbers => show ∃ b, ∀ᶠ m in Filter.atTop, (x m).1.1.1 a = b by
    obtain ⟨n, hn⟩ := hz (i₀, a)
    exact ⟨_, Filter.eventually_atTop.2 ⟨n + 1, fun m l =>
      (mono (n + 1) a (by simpa [hn] using f2 n (x n)) m l).2⟩⟩
  have degree_blockSum_ge : ∀ a b c, ∃ g : RingAut AlgNumbers, G a = g a ∧ G b = g b ∧ G c = g c := fun a b c =>
    ((hG a).and ((hG b).and (hG c))).exists.elim fun m k => ⟨_, k.1.symm, k.2.1.symm, k.2.2.symm⟩
  let r : AlgNumbers →+* AlgNumbers := ⟨⟨⟨G, (degree_blockSum_ge 1 1 1).elim fun g k => k.1.trans (map_one g)⟩, fun a b =>
    (degree_blockSum_ge a b (a * b)).elim fun g k => by simp only [k, map_mul]⟩,
    (degree_blockSum_ge 0 0 0).elim fun g k => k.1.trans (map_zero g), fun a b =>
    (degree_blockSum_ge a b (a + b)).elim fun g k => by simp only [k, map_add]⟩
  let g : absoluteGaloisGroup M := ⟨RingEquiv.ofBijective r
    ((AlgebraicClosure.isAlgebraic ℚ).algHom_bijective r.toRatAlgHom), fun a ha =>
      (hG a).exists.elim fun m k => k.symm.trans ((x m).1.1.2 a ha)⟩
  have hStepAux5 : ∀ a ∈ S₀, g.1 a = a := fun a ha =>
    (hG a).exists.elim fun m k => k.symm.trans ((x m).1.2 a ha)
  obtain ⟨i, hi⟩ := h₁ g hStepAux5
  obtain ⟨n, hn⟩ := hz (i, 0)
  refine hConstraint n (x n) g hStepAux5 (fun a ha => ?_) (hn ▸ hi)
  obtain ⟨m, k, l⟩ := ((hG a).and (Filter.eventually_ge_atTop (n + 1))).exists
  exact k.symm.trans (mono (n + 1) a ha m l).2

end ThetaArithmetic.T
