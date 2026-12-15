/- Reading edition
Packages good reduction, an injective point parametrization, valuation and ratio
identities, scalar inertia action and a stabilizer index bound into one hypothesis.
-/

module
public import P.Consequences.L.LocalReductionAndInertiaDefinitionsPart3

@[expose] public section

namespace ArithmeticResults

open IsDedekindDomain NumberField WeierstrassCurve Module

open Classical in
structure InertiaScalarActionData {F L : Type} [Field F] [NumberField F] [Field L] [NumberField L]
    [Algebra F L] (p : ℕ) [Fact p.Prime] (v : HeightOneSpectrum (𝓞 F))
    (P : HeightOneSpectrum (𝓞 L)) (u : L) (W : WeierstrassCurve L)
    (e : (Fin 2 → ZMod p) →+ W.toAffine.Point) (ρ : Option (ZMod p) → F) : Prop where
  five_le_of_huge : 5 ≤ p
  good : ShortGoodReductionModel (P.valuation L) W
  injective : Function.Injective e
  order_algebraMap_eq_ramification_mul : ∀ r : F, projectiveVanishingOrder P (algebraMap F L r) =
      Nat.card (inertiaSubgroup2 F P) * projectiveVanishingOrder v r
  ratio : ∀ c, algebraMap F L (ρ c) = normalizedTorsionProduct W p (e (projectiveLineRep p c))
  hOrderSum2 : ∑ c, projectiveVanishingOrder v (ρ c) = -12 * projectiveVanishingOrder v (p : F)
  projectiveVanishingOrder_le : ∀ c, projectiveVanishingOrder v (ρ c) ≤ 0
  vanishingOrder_pos_of_lt_one : 0 < projectiveVanishingOrder v (p : F)
  scalar : ∀ σ ∈ inertiaSubgroup2 F P, σ u = u →
    ∃ c : ZMod p, c ≠ 0 ∧ ∀ a, σ ((e a).xRep 0) = (e (c • a)).xRep 0
  card_le : Nat.card (inertiaSubgroup2 F P) ≤
    12 * Nat.card ↥(inertiaSubgroup2 F P ⊓ MulAction.stabilizer (L ≃ₐ[F] L) u)

end ArithmeticResults
