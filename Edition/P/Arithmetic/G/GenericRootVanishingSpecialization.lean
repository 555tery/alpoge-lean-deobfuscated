/- Reading edition
Uses divisibility by a monic polynomial of a power of another polynomial to transfer
vanishing at all generic roots to every field specialization.
-/

module
public import P.Arithmetic.D.DerivationAndIntegralRelationStatements

public section

noncomputable section
namespace ArithmeticCore.ExtendedVars.PrimeDefects.MatchedGenerated
open Polynomial

private theorem monic_dvd_pow_of_vanishes_on_roots {L : Type*} [Field L] [IsAlgClosed L] {g f : L[X]} (hg : g.Monic)
    (hf : ∀ α, g.eval α = 0 → f.eval α = 0) : g ∣ f ^ g.natDegree :=
  calc g = (g.roots.map fun a => X - C a).prod := (IsAlgClosed.splits g).eq_prod_roots_of_monic hg
    _ ∣ (g.roots.map fun _ => f).prod := Multiset.prod_dvd_prod_of_dvd _ _ fun a ha =>
        dvd_iff_isRoot.mpr (hf a ((mem_roots hg.ne_zero).mp ha))
    _ = f ^ Multiset.card g.roots := by simp
    _ ∣ f ^ g.natDegree := pow_dvd_pow f (card_roots' g)

theorem generic_root_vanishing_transfer : GenericRootVanishingTransfer := by
  intro κ _ s W f hW hf S _ _ t ϑ hThetaProp
  let φ : MvPolynomial (Fin s) κ →+* AlgebraicClosure (FractionRing (MvPolynomial (Fin s) κ)) := algebraMap _ _
  have hφ : Function.Injective φ := by
    change Function.Injective (algebraMap _ _)
    rw [IsScalarTower.algebraMap_eq (MvPolynomial (Fin s) κ) (FractionRing (MvPolynomial (Fin s) κ))]
    exact (algebraMap (FractionRing (MvPolynomial (Fin s) κ)) (AlgebraicClosure (FractionRing (MvPolynomial (Fin s) κ)))).injective.comp
      (IsFractionRing.injective _ _)
  have hdvd : W.map φ ∣ (f ^ (W.map φ).natDegree).map φ := by
    rw [Polynomial.map_pow]
    refine monic_dvd_pow_of_vanishes_on_roots (hW.map φ) fun α hα => ?_
    rw [eval_map, ← aeval_def] at hα ⊢
    exact hf α hα
  have hPowModZero : f ^ (W.map φ).natDegree %ₘ W = 0 := by
    apply Polynomial.map_injective φ hφ
    rw [Polynomial.map_modByMonic φ hW, Polynomial.map_zero, modByMonic_eq_zero_iff_dvd (hW.map φ)]
    exact hdvd
  obtain ⟨q, hq⟩ := (modByMonic_eq_zero_iff_dvd hW).mp hPowModZero
  have h := congrArg (Polynomial.eval₂ (MvPolynomial.aeval t).toRingHom ϑ) hq
  rw [eval₂_pow, eval₂_mul, hThetaProp, zero_mul] at h
  exact eq_zero_of_pow_eq_zero h
