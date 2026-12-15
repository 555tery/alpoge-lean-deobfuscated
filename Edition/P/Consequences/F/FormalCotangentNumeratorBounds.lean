/- Reading edition
Combines bounds for cotangent coefficients and coordinate derivatives to control numerator
sizes and denominator powers of formal cotangent entries and their determinants.
-/

module
public import P.Consequences.P.PowerSeriesDerivativeSize
public import P.Consequences.F.FormalCotangentMinorsAndRatios
public import P.Consequences.E.EvaluationAfterParameterSpecialization
import P.Consequences.B.BoundedCotangentDataProperties

@[expose] public section

noncomputable section
namespace ArithmeticResults.GeneratedCotangent2.FormalSize
open NumberField MvPolynomial ArithmeticCore.V.Vojta

variable {g : ℕ} {k : Type} [Field k] [NumberField k] {θ : k} {r : ℕ} {Index3 : Type} [Fintype Index3]
  {ρ : Index3 → MvPolynomial (Fin (r + 1)) k} {ω : CotangentGenerators ρ} {F : Type} [Field F] [Algebra k F]
  {ι T : Type} {x : ι → F} {w : ι → MvPowerSeries T F} {J : MvPolynomial ι ℤ}
  {wittDen : T → ι → MvPolynomial ι ℤ} {m scaledDeriv : ℕ}

theorem sized_formal_cotangent_entry (hD : DataOfSize2 g θ ρ ω) (hgm : g ≤ m) (o : Fin (r + 1))
    (indexedWittVariables : Fin (r + 1) → ι) (baseIndex12 : ι) (hxSpec9 : x baseIndex12 = algebraMap k F θ)
    (hwBase : w baseIndex12 = algebraMap F (MvPowerSeries T F) (x baseIndex12)) (hDBound6 : ∀ t l, Bounded2 scaledDeriv (wittDen t l))
    (hDiffAux : ∀ t l, aeval w J * MvPowerSeries.pderiv t (w l) = aeval w (wittDen t l)) (a : Fin ω.g)
    (t : T) : Sized2 w J 1 (2 * m + scaledDeriv) (formalCotangentEntry ω o w indexedWittVariables a t) := by
  have hr := hD.r_succ_le_size
  have hc := hD.exists_bounded_specialisation_eq_coeff
  have hCoeffBound : ∀ l, Sized2 w J 0 g (aeval (fun l ↦ w (indexedWittVariables l)) (ω.c a o l)) := by
    intro l
    obtain ⟨q, hq, hs⟩ := hc a o l
    set y : Option (Fin (r + 1)) → MvPowerSeries T F := fun o' ↦ o'.elim (w baseIndex12) (w ∘ indexedWittVariables)
    have hy : y none = algebraMap k (MvPowerSeries T F) θ := by
      simp only [y, Option.elim_none, hwBase, hxSpec9, ← IsScalarTower.algebraMap_apply]
    have hspec := aeval_eq_aeval_specialise (L := MvPowerSeries T F) θ q y hy
    rw [hs] at hspec
    have hAevalRename : aeval y q = aeval w (rename (fun o' ↦ o'.elim baseIndex12 indexedWittVariables) q) := by
      rw [aeval_rename]
      exact congrArg (fun z ↦ aeval z q) (funext fun o' ↦ by cases o' <;> rfl)
    have hArgEval : aeval (fun l ↦ w (indexedWittVariables l)) (ω.c a o l) =
        aeval w (rename (fun o' ↦ o'.elim baseIndex12 indexedWittVariables) q) := by
      rw [← hAevalRename]
      simp only [MvPolynomial.aeval_def, algebraMap_int_eq] at hspec ⊢
      rw [RingHom.ext_int (algebraMap ℤ (MvPowerSeries T F)) (Int.castRingHom _)]
      exact hspec.symm
    rw [hArgEval]
    exact sized_aeval_of_bounded (Bounded2.rename _ hq)
  have hPointwise : ∀ l ∈ (Finset.univ : Finset (Fin (r + 1))), Sized2 w J 1 (g + scaledDeriv)
      (aeval (fun l ↦ w (indexedWittVariables l)) (ω.c a o l) * MvPowerSeries.pderiv t (w (indexedWittVariables l))) := by
    intro l _
    simpa using (hCoeffBound l).mul (sized_coordinate_pderiv hDBound6 hDiffAux t (indexedWittVariables l))
  have hsum := Sized2.sum2 Finset.univ hPointwise
  rw [Finset.card_univ, Fintype.card_fin] at hsum
  exact hsum.mono (by omega)

theorem sized_formal_cotangent_minor (hD : DataOfSize2 g θ ρ ω) (hgm : g ≤ m) (o : Fin (r + 1))
    (indexedWittVariables : Fin (r + 1) → ι) (baseIndex12 : ι) (hxSpec9 : x baseIndex12 = algebraMap k F θ)
    (hwBase : w baseIndex12 = algebraMap F (MvPowerSeries T F) (x baseIndex12)) (hDBound6 : ∀ t l, Bounded2 scaledDeriv (wittDen t l))
    (hDiffAux : ∀ t l, aeval w J * MvPowerSeries.pderiv t (w l) = aeval w (wittDen t l)) {n : ℕ}
    (ν : Fin n ≃ T) (I : Fin n → Fin ω.g) :
    Sized2 w J n (n * (2 * m + scaledDeriv + n)) (formalCotangentMinor ω o w indexedWittVariables ν I) := by
  have h := Sized2.det (M := Matrix.of fun i j ↦ formalCotangentEntry ω o w indexedWittVariables (I i) (ν j))
    (fun i j ↦ sized_formal_cotangent_entry hD hgm o indexedWittVariables baseIndex12 hxSpec9 hwBase hDBound6 hDiffAux (I i) (ν j))
  simpa [formalCotangentMinor, Fintype.card_fin] using h

end ArithmeticResults.GeneratedCotangent2.FormalSize
