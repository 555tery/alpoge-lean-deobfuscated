/- Reading edition
Shows the normalized product over nonzero p-torsion points is basis independent and
regroups into projective lines, then deduces p^(12(p−1)) times the line product equals
one.
-/

module
public import P.Consequences.L.LocalReductionAndInertiaDefinitionsPart2
public import P.Consequences.C.CyclicQuantityGeneratorIndependence

@[expose] public section

namespace ArithmeticResults

open IsDedekindDomain NumberField WeierstrassCurve Module

private theorem smul_projectiveLineRep_ne_zero (p : ℕ) [Fact p.Prime] (c : Option (ZMod p))
    (k : (ZMod p)ˣ) : (k : ZMod p) • projectiveLineRep p c ≠ 0 := by
  intro h
  cases c with
  | none => simpa [projectiveLineRep] using congrFun h 1
  | some t => simpa [projectiveLineRep] using congrFun h 0

private theorem bijOn_projectiveLine_units (p : ℕ) [Fact p.Prime] :
    Set.BijOn (fun replaceActivityBit : Option (ZMod p) × (ZMod p)ˣ => (replaceActivityBit.2 : ZMod p) •
        projectiveLineRep p replaceActivityBit.1)
      Set.univ (Finset.univ.erase (0 : Fin 2 → ZMod p) : Set (Fin 2 → ZMod p)) := by
  refine ⟨fun replaceActivityBit _ => ?_, fun replaceActivityBit _ hCancelPrime _ h => ?_, fun v hWitness => ?_⟩
  · simpa using smul_projectiveLineRep_ne_zero p replaceActivityBit.1 replaceActivityBit.2
  · obtain ⟨c, k⟩ := replaceActivityBit
    obtain ⟨c', k'⟩ := hCancelPrime
    have h0 := congrFun h 0
    have h1 := congrFun h 1
    rcases c with _ | t <;> rcases c' with _ | t' <;>
      simp only [projectiveLineRep, Fin.isValue, Pi.smul_apply, Matrix.cons_val_zero, smul_eq_mul, mul_zero,
        mul_one, Matrix.cons_val_one, Matrix.cons_val_fin_one, Prod.mk.injEq, true_and,
        reduceCtorEq, false_and, Units.ne_zero, Option.some.injEq] at h0 h1 ⊢
    · exact Units.ext h1
    · exact k'.ne_zero h0.symm
    · exact ⟨mul_left_cancel₀ k'.ne_zero (h0 ▸ h1), Units.ext h0⟩
  · have hNz2 : v ≠ 0 := by simpa using hWitness
    by_cases h0 : v 0 = 0
    · have h1 : v 1 ≠ 0 := by
        intro h1
        exact hNz2 (funext fun i => by fin_cases i <;> simp [h0, h1])
      refine ⟨(none, Units.mk0  (v 1) h1), Set.mem_univ _, funext fun i => ?_⟩
      fin_cases i <;> simp [projectiveLineRep, h0]
    · refine ⟨(some (v 1 / v    0), Units.mk0 (v 0) h0), Set.mem_univ _, funext fun i => ?_⟩
      fin_cases i <;> simp [projectiveLineRep, mul_div_cancel₀ _ h0]

open Classical in
private theorem mem_image_torsionBasis_iff {F : Type} [Field F]
    {W : WeierstrassCurve F} {p : ℕ} [Fact p.Prime] {e : (Fin 2 → ZMod p) →+ GeometricPoints W}
    (he : IsTorsionBasis W p e) (T : GeometricPoints W) :
    T ∈ (Finset.univ.erase (0 : Fin 2 → ZMod p)).image e ↔ p • T = 0 ∧ T ≠ 0 := by
  constructor
  · intro hT
    obtain ⟨v, hWitness, rfl⟩ := Finset.mem_image.mp hT
    refine ⟨?_, fun h => Finset.ne_of_mem_erase hWitness (he.1 (h.trans (map_zero e).symm))⟩
    rw [← map_nsmul, show p • v = 0 from funext fun i => by simp, map_zero]
  · rintro ⟨h1, h2⟩
    obtain ⟨v, rfl⟩ := AddMonoidHom.mem_range.mp (he.2 T h1)
    exact Finset.mem_image.mpr ⟨v, Finset.mem_erase.mpr
      ⟨fun h => h2 (by rw [h, map_zero]), Finset.mem_univ _⟩, rfl⟩

open Classical in
private theorem torsionProduct_basis_indep {F : Type} [Field F]
    {W : WeierstrassCurve F} {p : ℕ} [Fact p.Prime]
    {e e' : (Fin 2 → ZMod p) →+ GeometricPoints W}
    (he : IsTorsionBasis W p e) (heBound2 : IsTorsionBasis W p e') :
    ∏ v ∈ Finset.univ.erase (0 : Fin 2 → ZMod p), normalizedTorsionProduct _ p (e v) =
      ∏ v ∈ Finset.univ.erase (0 : Fin 2 → ZMod p), normalizedTorsionProduct _ p (e' v) := by
  rw [← Finset.prod_image he.1.injOn, ← Finset.prod_image heBound2.1.injOn]
  congr 1
  ext T
  rw [mem_image_torsionBasis_iff he, mem_image_torsionBasis_iff heBound2]

open Classical in
private theorem torsionProduct_eq_line_product {F : Type} [Field F]
    {W : WeierstrassCurve F} {p : ℕ} [Fact p.Prime] {e : (Fin 2 → ZMod p) →+ GeometricPoints W}
    (he : IsTorsionBasis W p e) :
    ∏ v ∈ Finset.univ.erase (0 : Fin 2 → ZMod p), normalizedTorsionProduct _ p (e v) =
      ∏ c : Option (ZMod p), normalizedTorsionProduct (W.baseChange (AlgebraicClosure F)) p
        (e (projectiveLineRep p c)) ^ (p - 1) := by
  have hValEq (u : Fin 2 → ZMod p) (hu : u ≠ 0) : addOrderOf (e u) = p := by
    refine addOrderOf_eq_prime ?_ fun h => hu (he.1 (h.trans (map_zero e).symm))
    rw [← map_nsmul, show p • u = 0 from funext fun i => by simp, map_zero]
  have hk (c : Option (ZMod p)) (k : (ZMod p)ˣ) :
      normalizedTorsionProduct _ p (e ((k : ZMod p) • projectiveLineRep p c)) = normalizedTorsionProduct _ p
          (e (projectiveLineRep p c)) := by
    have hc : projectiveLineRep p c ≠ 0 := by simpa using smul_projectiveLineRep_ne_zero p c 1
    refine cyclic_quantity_eq_of_generator_change _ _ p _ _ Fact.out (hValEq _ hc)
      (hValEq _ (smul_projectiveLineRep_ne_zero p c k))
      (AddSubgroup.mem_zmultiples_iff.mpr ⟨(k : ZMod p).val, ?_⟩)
    rw [natCast_zsmul, ← map_nsmul, ← Nat.cast_smul_eq_nsmul (ZMod p), ZMod.natCast_zmod_val]
  have hb := bijOn_projectiveLine_units p
  rw [← Finset.prod_nbij (s := Finset.univ) (fun replaceActivityBit => (replaceActivityBit.2 : ZMod p) •
      projectiveLineRep p replaceActivityBit.1)
    (fun replaceActivityBit _ => hb.mapsTo (Set.mem_univ replaceActivityBit)) (by simpa using hb.injOn) (by simpa using hb.surjOn)
    (fun _ _ => rfl), Finset.univ_product_univ.symm, Finset.prod_product]
  simp only [hk, Finset.prod_const, Finset.card_univ, ZMod.card_units]

open Classical in
theorem torsion_product_line_identity (hTB : GeometricTorsionProductIdentity) {F : Type} [Field F] [NumberField F]
    (W : WeierstrassCurve F) (p : ℕ) [Fact p.Prime] (hΔ : W.Δ ≠ 0) (hp : 3 ≤ p)
    (e : (Fin 2 → ZMod p) →+ GeometricPoints W) (he : IsTorsionBasis W p e) :
    (p : AlgebraicClosure F) ^ (12 * (p - 1)) * ∏ c : Option (ZMod p),
      normalizedTorsionProduct (W.baseChange (AlgebraicClosure F)) p (e (projectiveLineRep p c)) ^ (p - 1) = 1 := by
  obtain ⟨e', heBound2, hProdBound⟩ := hTB F W p hΔ hp
  rw [← torsionProduct_eq_line_product he, torsionProduct_basis_indep he heBound2]
  exact hProdBound

end ArithmeticResults
