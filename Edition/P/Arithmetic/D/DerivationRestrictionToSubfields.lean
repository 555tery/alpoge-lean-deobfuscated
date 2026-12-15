/- Reading edition
Shows that a derivation preserving generators preserves the field they generate and
integral elements over it. Restricts the derivation to that subfield, and removes the
finiteness hypothesis from the integrality criterion.
-/

module
public import P.Arithmetic.E.EffectiveHeightBoundFrameworkPart2
public import P.Arithmetic.D.DifferentialIntegralityUnderAdjunction

@[expose] public section

noncomputable section
namespace ArithmeticCore.EffectiveDerivationBounds
open StatementData NumberField Height MvPolynomial Module ArithmeticCore.V ArithmeticCore.V.Vojta ArithmeticCore.V.Main7 ArithmeticCore.V.Main7.HeightTransfer2
open ArithmeticCore.EffectiveHeights

namespace PolynomialBounds11
open Polynomial

variable {K : Type} [Field K] [CharZero K]

theorem isIntegral_of_ringEquiv_comp {A B C E : Type*} [CommRing A] [CommRing B] [CommRing C] [CommRing E]
    [Algebra A B] [Algebra C E] (φ : A ≃+* C) (ψ : B →+* E) (hψ : Function.Injective ψ)
    (h : (algebraMap C E).comp (φ : A →+* C) = ψ.comp (algebraMap A B)) {a : B} (ha : IsIntegral C (ψ a)) :
    IsIntegral A a := by
  obtain ⟨p, hp, hpa⟩ := ha
  refine ⟨p.map (φ.symm : C →+* A), hp.map _, hψ ?_⟩
  rw [map_zero, Polynomial.hom_eval₂, ← h, Polynomial.eval₂_map, RingHom.comp_assoc, RingEquiv.comp_symm, RingHom.comp_id]
  exact hpa

theorem adjoin_closed_under_derivation (D : Derivation ℚ K K) (K₁ : IntermediateField ℚ K) (S : Set K)
    (hS : ∀ g ∈ S, g ∈ K₁ ∧ D g ∈ K₁) : ∀ c ∈ IntermediateField.adjoin ℚ S, c ∈ K₁ ∧ D c ∈ K₁ := by
  intro c hc
  induction hc using IntermediateField.adjoin_induction with
  | mem x hx => exact hS x hx
  | algebraMap q => exact ⟨K₁.algebraMap_mem q, by rw [D.map_algebraMap]; exact zero_mem _⟩
  | add x y _ _ hx hy => exact ⟨add_mem hx.1 hy.1, by rw [map_add]; exact add_mem hx.2 hy.2⟩
  | inv x _ hx =>
    refine ⟨inv_mem hx.1, ?_⟩
    rw [Derivation.leibniz_inv, smul_eq_mul]
    exact mul_mem (neg_mem (pow_mem (inv_mem hx.1) 2)) hx.2
  | mul x y _ _ hx hy =>
    refine ⟨mul_mem hx.1 hy.1, ?_⟩
    rw [Derivation.leibniz, smul_eq_mul, smul_eq_mul]
    exact add_mem (mul_mem hx.1 hy.2) (mul_mem hy.1 hx.2)

theorem isAlgebraic_of_mem_adjoin2 (R : Subalgebra ℚ K) (T : Set K) (hT : ∀ y ∈ T, IsAlgebraic R y) :
    ∀ y ∈ IntermediateField.adjoin ℚ T, IsAlgebraic R y := by
  intro y hy
  induction hy using IntermediateField.adjoin_induction with
  | mem x hx => exact hT x hx
  | algebraMap q => rw [IsScalarTower.algebraMap_apply ℚ R K]; exact isAlgebraic_algebraMap _
  | add x y _ _ hx hy => exact hx.add hy
  | inv x _ hx => exact IsAlgebraic.inv_iff.mpr hx
  | mul x y _ _ hx hy => exact hx.mul hy

theorem aeval_derivation_mem (D : Derivation ℚ K K) (F K₁ : IntermediateField ℚ K) (hF : ∀ c ∈ F, c ∈ K₁ ∧ D c ∈ K₁)
    {b : K} (hb : b ∈ K₁) (p : F[X]) :
    aeval b p ∈ K₁ ∧ D (aeval b p) - aeval b (derivative p) * D b ∈ K₁ := by
  induction p using Polynomial.induction_on' with
  | add p q hp hq =>
    refine ⟨by rw [map_add]; exact add_mem hp.1 hq.1, ?_⟩
    have e : D (aeval b (p + q)) - aeval b (derivative (p + q)) * D b =
        (D (aeval b p) - aeval b (derivative p) * D b) + (D (aeval b q) - aeval b (derivative q) * D b) := by
      simp only [map_add]; ring
    rw [e]
    exact add_mem hp.2 hq.2
  | monomial n c =>
    have hc := hF c c.2
    refine ⟨by rw [Polynomial.aeval_monomial]; exact mul_mem hc.1 (pow_mem hb n), ?_⟩
    have e : D (aeval b (monomial n c)) - aeval b (derivative (monomial n c)) * D b = b ^ n * D c := by
      rw [Polynomial.aeval_monomial, derivative_monomial, Polynomial.aeval_monomial, Derivation.leibniz, Derivation.leibniz_pow]
      simp only [smul_eq_mul, nsmul_eq_mul, map_mul, map_natCast, IntermediateField.algebraMap_apply]
      ring
    rw [e]
    exact mul_mem (pow_mem hb n) hc.2

theorem derivation_mem_of_integral (D : Derivation ℚ K K) (F K₁ : IntermediateField ℚ K)
    (hF : ∀ c ∈ F, c ∈ K₁ ∧ D c ∈ K₁) {b : K} (hb : b ∈ K₁) (hint : IsIntegral F b) : D b ∈ K₁ := by
  have hu := (aeval_derivation_mem D F K₁ hF hb (derivative (minpoly F b))).1
  have h2 := (aeval_derivation_mem D F K₁ hF hb (minpoly F b)).2
  rw [minpoly.aeval, map_zero, zero_sub] at h2
  have hNonzero : aeval b (derivative (minpoly F b)) ≠ 0 :=
    (minpoly.irreducible hint).separable.aeval_derivative_ne_zero (minpoly.aeval F b)
  have := mul_mem (inv_mem hu) (neg_mem h2)
  rwa [neg_neg, ← mul_assoc, inv_mul_cancel₀ hNonzero, one_mul] at this

def restrictDerivation2 (D : Derivation ℚ K K) (K₁ : IntermediateField ℚ K) (h : ∀ y ∈ K₁, D y ∈ K₁) :
    Derivation ℚ K₁ K₁ where
  toFun y := ⟨D y, h y y.2⟩
  map_add' a b := Subtype.ext (map_add D (a : K) (b : K))
  map_smul' c a := Subtype.ext (D.map_smul c (a : K))
  map_one_eq_zero' := Subtype.ext D.map_one_eq_zero
  leibniz' a b := Subtype.ext (by simp [D.leibniz])

@[simp]
theorem restrictDerivation_apply (D : Derivation ℚ K K) (K₁ : IntermediateField ℚ K) (h : ∀ y ∈ K₁, D y ∈ K₁) (y : K₁) :
    (restrictDerivation2 D K₁ h y : K) = D y :=
  rfl

end PolynomialBounds11

open PolynomialBounds11 in
theorem criterion_drop_finiteness : CriterionDropFiniteness := by
  intro h K _ _ R D H x N _ hfg hDAux8 hEntropyBound2 hHNonneg hHAux11 hx hHx
  classical
  obtain ⟨s, hs⟩ := hfg
  set t : Finset K := s ∪ s.image D ∪ {x}
  set K₁ := IntermediateField.adjoin ℚ (t : Set K)
  have ht : ∀ y ∈ (t : Set K), y ∈ K₁ := fun y hy => IntermediateField.subset_adjoin ℚ _ hy
  have hmem : ∀ y, y ∈ (t : Set K) ↔ (y ∈ s ∨ ∃ g ∈ s, D g = y) ∨ y = x := by
    intro y
    simp [t]
    exact or_comm
  have hsK : ∀ g ∈ (s : Set K), g ∈ K₁ ∧ D g ∈ K₁ := fun g hg =>
    ⟨ht g ((hmem g).mpr (Or.inl (Or.inl hg))), ht _ ((hmem _).mpr (Or.inl (Or.inr ⟨g, hg, rfl⟩)))⟩
  have hsAux2 : ∀ g ∈ (s : Set K), g ∈ R := fun g hg => hs ▸ Algebra.subset_adjoin hg
  have hRK : ∀ r ∈ R, r ∈ K₁ := by
    intro r hr
    rw [← hs] at hr
    exact (Algebra.adjoin_le (S := K₁.toSubalgebra) (fun g hg => (hsK g hg).1)) hr
  set F := IntermediateField.adjoin ℚ (s : Set K)
  have hF := adjoin_closed_under_derivation D K₁ s hsK
  have hRF : R ≤ F.toSubalgebra := by
    rw [← hs]
    exact Algebra.adjoin_le (IntermediateField.subset_adjoin ℚ _)
  have halg : ∀ y ∈ K₁, IsAlgebraic R y := by
    refine isAlgebraic_of_mem_adjoin2 R _ fun y hy => ?_
    rcases (hmem y).mp hy with (hy | ⟨g, hg, rfl⟩) | rfl
    · exact isAlgebraic_algebraMap (⟨y, hsAux2 y hy⟩ : R)
    · exact (hDAux8 g (hsAux2 g hg)).isAlgebraic
    · exact hx
  have hstab : ∀ y ∈ K₁, D y ∈ K₁ := fun y hy =>
    derivation_mem_of_integral D F K₁ hF hy
      (show IsAlgebraic F y from IsAlgebraic.tower_top_of_subalgebra_le hRF (halg y hy)).isIntegral
  set R₁ : Subalgebra ℚ K₁ := R.comap K₁.val with hR₁
  let D₁ := restrictDerivation2 D K₁ hstab
  let φ₀ : R₁ →+* R :=
    { toFun := fun r => ⟨((r : K₁) : K), r.2⟩
      map_one' := rfl
      map_mul' := fun _ _ => rfl
      map_zero' := rfl
      map_add' := fun _ _ => rfl }
  have hφ : Function.Bijective φ₀ :=
    ⟨fun a b hab => Subtype.ext (Subtype.ext (congrArg (fun r : R => (r : K)) hab)),
      fun r => ⟨⟨⟨r, hRK r r.2⟩, r.2⟩, rfl⟩⟩
  let φ := RingEquiv.ofBijective φ₀ hφ
  have hcomp : (algebraMap R K).comp (φ : R₁ →+* R) = (K₁.val : K₁ →+* K).comp (algebraMap R₁ K₁) :=
    RingHom.ext fun _ => rfl
  have hinj : Function.Injective (K₁.val : K₁ →+* K) := Subtype.val_injective
  have hint : ∀ y : K₁, IsIntegral R (y : K) → IsIntegral R₁ y := fun y hy =>
    isIntegral_of_ringEquiv_comp φ (K₁.val : K₁ →+* K) hinj hcomp hy
  have hTopFG : (⊤ : IntermediateField ℚ K₁).FG := by
    refine IntermediateField.fg_def.mpr ⟨Subtype.val ⁻¹' (t : Set K),
      t.finite_toSet.preimage Subtype.val_injective.injOn, ?_⟩
    apply IntermediateField.map_injective K₁.val
    rw [IntermediateField.adjoin_map, IntermediateField.coe_val,
      Set.image_preimage_eq_of_subset (fun y hy => ⟨⟨y, ht y hy⟩, rfl⟩), ← AlgHom.fieldRange_eq_map,
      IntermediateField.fieldRange_val]
  have hRFG : R₁.FG := by
    refine Subalgebra.fg_of_fg_map R₁ K₁.val Subtype.val_injective ?_
    rw [hR₁, Subalgebra.map_comap_eq, inf_eq_left.mpr fun r hr => ⟨⟨r, hRK r hr⟩, rfl⟩]
    exact ⟨s, hs⟩
  have hAlgebraic6 : ∀ y : K₁, IsAlgebraic R₁ y := fun y =>
    (isAlgebraic_ringHom_iff_of_comp_eq φ (K₁.val : K₁ →+* K) hinj hcomp).mp (halg y y.2)
  have hxK : x ∈ K₁ := ht x ((hmem x).mpr (Or.inr rfl))
  have hHK := hRK H hEntropyBound2
  have key := h K₁ R₁ D₁ ⟨H, hHK⟩ ⟨x, hxK⟩ N ⟨hTopFG, hAlgebraic6⟩ hRFG
    (fun r hr => hint _ (by simpa [D₁] using hDAux8 _ hr)) hEntropyBound2 (fun e => hHNonneg (congrArg Subtype.val e))
    (hint _ (by simpa [D₁] using hHAux11)) (hAlgebraic6 _) (hint _ (by simpa [D₁] using hHx))
  simpa [D₁] using IsIntegral.map_of_comp_eq (φ : R₁ →+* R) (K₁.val : K₁ →+* K) hcomp key

end ArithmeticCore.EffectiveDerivationBounds
