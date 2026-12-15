/- Reading edition
Constructs a bounded regular system for a normalized point and a number field generator
using an integer polynomial with nonvanishing derivative at the generator.
-/

module
public import P.Consequences.U.UniformProjectiveHeightHypotheses
public import P.Consequences.E.ExplicitBoxEstimateGrowthBounds
import P.Vojta.P.PolynomialCoefficientNormEstimates
import P.Consequences.B.BoundedCotangentDataProperties

@[expose] public section

noncomputable section
namespace ArithmeticResults.GeneratedCotangent2
open NumberField Height Module MvPolynomial ArithmeticCore.V.Vojta Vojta.PolynomialDifferentiation

section OneVariable

private lemma aeval_uniqueAlgEquiv_eq {A : Type} [CommRing A] [Algebra ℤ A] (a : A)
    (Q : MvPolynomial Unit ℤ) :
    Polynomial.aeval a (uniqueAlgEquiv ℤ Unit Q) = aeval (fun _ => a) Q := by
  rw [Polynomial.aeval_def, MvPolynomial.aeval_def, eval₂_const_uniqueAlgEquiv]

private lemma derivative_uniqueAlgEquiv_eq (Q : MvPolynomial Unit ℤ) :
    Polynomial.derivative (uniqueAlgEquiv ℤ Unit Q) = uniqueAlgEquiv ℤ Unit (pderiv () Q) := by
  have hX : uniqueAlgEquiv ℤ Unit (X ()) = Polynomial.X := by simp
  induction Q using MvPolynomial.induction_on with
  | C a => simp
  | add p q hp hq => rw [map_add, Polynomial.derivative_add, hp, hq, map_add, map_add]
  | mul_X p u hp =>
    cases u
    rw [map_mul, Polynomial.derivative_mul, hp, hX, Polynomial.derivative_X, pderiv_mul,
      pderiv_X_self, map_add, map_mul, map_mul, hX, map_one]

end OneVariable

theorem exists_bounded_initial_regular_system {g : ℕ} {k : Type} [Field k] [NumberField k] {θ : k} {r : ℕ}
    {Index3 : Type} [Fintype Index3] {ρ : Index3 → MvPolynomial (Fin (r + 1)) k} {ω : CotangentGenerators ρ}
    (hD : DataOfSize2 g θ ρ ω) (F : Type) [Field F] [Algebra k F]
    (z : Fin (r + 1) → F) (o : Fin (r + 1)) (hzOne3 : z o = 1) :
    ∃ (ρ₀ : Option (Fin (r + 1)) → MvPolynomial (Option (Fin (r + 1))) ℤ) (P : Polynomial ℤ),
      ArithmeticCore.V.Vojta.IsRegularSystemAt ((Finset.univ.erase o).map ⟨some, Option.some_injective _⟩) ρ₀
        (fun i => i.elim (algebraMap k F θ) z) ∧
      (∀ i, ArithmeticCore.V.Vojta.Bounded2 (Vojta.squareOfSizeAddTwo g) (ρ₀ i)) ∧ ρ₀ (some o) = X (some o) - 1 ∧
      ρ₀ none = Polynomial.aeval (X none) P ∧
      (P.map (Int.castRingHom k)).derivative.eval θ ≠ 0 := by
  obtain ⟨μ, hμ0, hSpan5, hRelBound4⟩ := hD.exists_bounded_int_relation2
  obtain ⟨H, ⟨⟩, hErrorBound, h0, h1⟩ :=
    hSpan5.exists_bounded_simple_relation hμ0 hRelBound4 (g' := Vojta.squareOfSizeAddTwo g) (by unfold Vojta.squareOfSizeAddTwo; nlinarith)
  set x : Option (Fin (r + 1)) → F := fun i => i.elim (algebraMap k F θ) z
  set T : Finset (Option (Fin (r + 1))) := (Finset.univ.erase o).map ⟨some, Option.some_injective _⟩
    with hT
  let ρ₀ : Option (Fin (r + 1)) → MvPolynomial (Option (Fin (r + 1))) ℤ :=
    fun i => i.elim (rename (fun _ : Unit => none) H) fun l => if l = o then X (some o) - 1 else 0
  have hRhoSome : ρ₀ (some o) = X (some o) - 1 := by simp [ρ₀]
  have hRhoBound3 : ρ₀ none = rename (fun _ : Unit => none) H := rfl
  have hnScale : none ∉ T := by simp [hT]
  have hSqrtBound : ∀ l, some l ∈ T ↔ l ≠ o := fun l => by simp [hT]
  have hEvalZero24 : ∀ Q : MvPolynomial Unit ℤ, aeval x (rename (fun _ : Unit => none) Q) =
      algebraMap k F (aeval (fun _ : Unit => θ) Q) := fun Q => by
    rw [aeval_rename, ← aeval_algebraMap_apply]
    rfl
  refine ⟨ρ₀, uniqueAlgEquiv ℤ Unit H, ⟨fun i hi => ?_, fun v hWitness hKer => ?_⟩, fun i => ?_, hRhoSome,
    ?_, ?_⟩
  · rcases i with _ | l
    · rw [hRhoBound3, hEvalZero24, h0, map_zero]
    · change aeval x (if l = o then X (some o) - 1 else 0) = 0
      split_ifs with hl
      · rw [map_sub, aeval_X, map_one]
        change z o - 1 = 0
        rw [hzOne3, sub_self]
      · exact map_zero _
  · have key : ∀ i ∉ T, directionalDerivative2 x v (ρ₀ i) = 0 := hKer
    have hvo : v (some o) = 0 := by
      have h := key (some o) fun h => (hSqrtBound o).mp h rfl
      rwa [hRhoSome, directional_derivative_sub, directional_derivative_X2, directional_derivative_one, sub_zero] at h
    have hvSpec : v none = 0 := by
      have h := key none hnScale
      rw [hRhoBound3, directional_derivative_rename_unit, hEvalZero24] at h
      exact (mul_eq_zero.mp h).resolve_right ((map_ne_zero _).mpr h1)
    funext i
    rcases i with _ | l
    · exact hvSpec
    · by_cases hl : l = o
      · rw [hl]
        exact hvo
      · exact hWitness _ ((hSqrtBound l).mpr hl)
  · have hg2 : 2 ≤ Vojta.squareOfSizeAddTwo g :=
      (by omega : 2 ≤ g + 2).trans (Nat.le_self_pow two_ne_zero _)
    rcases i with _ | l
    · rw [hRhoBound3]
      exact hErrorBound.rename _
    · change ArithmeticCore.V.Vojta.Bounded2 (Vojta.squareOfSizeAddTwo g) (if l = o then X (some o) - 1 else 0)
      split_ifs
      · exact ((bounded_X _).sub2 (bounded_one 1)).mono hg2
      · exact bounded_zero _
  · rw [hRhoBound3, aeval_uniqueAlgEquiv_eq, rename_eq_aeval]
    rfl
  · rw [Polynomial.derivative_map, Polynomial.eval_map, ← algebraMap_int_eq, ← Polynomial.aeval_def,
      derivative_uniqueAlgEquiv_eq, aeval_uniqueAlgEquiv_eq]
    exact h1

end ArithmeticResults.GeneratedCotangent2
