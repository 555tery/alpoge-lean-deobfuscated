/- Reading edition
Represents field elements as quotients of integer polynomials in generators and multiplies
finitely many denominators to construct an open locus admitting point lifts.
-/

module
public import P.Vojta.P.PolynomialRelationsAndTowerHeights

@[expose] public section

noncomputable section
namespace ArithmeticCore.V.SmallHeight
open MvPolynomial

def rationalFunctionSubfield {K : Type} [Field K] {τ : Type} (v : τ → K) : Subfield K where
  carrier := {x | ∃ a b : MvPolynomial τ ℤ, aeval v b ≠ 0 ∧ x * aeval v b = aeval v a}
  zero_mem' := ⟨0, 1, by simp, by simp⟩
  one_mem' := ⟨1, 1, by simp, by simp⟩
  add_mem' := by
    rintro x y ⟨a₁, b₁, hb₁, hx⟩ ⟨a₂, b₂, hb₂, hy⟩
    refine ⟨a₁ * b₂ + a₂ * b₁, b₁ * b₂, by simp [hb₁, hb₂], ?_⟩
    simp only [map_add, map_mul]
    rw [← hx, ← hy]
    ring
  mul_mem' := by
    rintro x y ⟨a₁, b₁, hb₁, hx⟩ ⟨a₂, b₂, hb₂, hy⟩
    refine ⟨a₁ * a₂, b₁ * b₂, by simp [hb₁, hb₂], ?_⟩
    simp only [map_mul]
    rw [← hx, ← hy]
    ring
  neg_mem' := by
    rintro x ⟨a, b, hb, hx⟩
    refine ⟨-a, b, hb, ?_⟩
    simp only [map_neg]
    rw [← hx]
    ring
  inv_mem' := by
    rintro x ⟨a, b, hb, hx⟩
    by_cases h0 : x = 0
    · exact ⟨0, 1, by simp, by simp [h0]⟩
    · refine ⟨b, a, ?_, ?_⟩
      · rw [← hx]
        exact mul_ne_zero h0 hb
      · rw [← hx, ← mul_assoc, inv_mul_cancel₀ h0, one_mul]

theorem exists_fraction_of_generators {K : Type} [Field K] [CharZero K] {τ : Type} (v : τ → K)
    (hWitness : IntermediateField.adjoin ℚ (Set.range v) = ⊤) (x : K) :
    ∃ a b : MvPolynomial τ ℤ, aeval v b ≠ 0 ∧ x * aeval v b = aeval v a := by
  let E : IntermediateField ℚ K := (rationalFunctionSubfield v).toIntermediateField fun q => by
    rw [eq_ratCast (algebraMap ℚ K) q]
    exact SubfieldClass.ratCast_mem _ q
  have hle : IntermediateField.adjoin ℚ (Set.range v) ≤ E := by
    rw [IntermediateField.adjoin_le_iff]
    rintro _ ⟨i, rfl⟩
    exact ⟨X i, 1, by simp, by simp⟩
  have hx : x ∈ IntermediateField.adjoin ℚ (Set.range v) := by
    rw [hWitness]
    exact IntermediateField.mem_top
  exact hle hx

theorem open_locus_point_lifting : OpenLocusPointLifting := by
  intro K _ _ τ v hWitness G
  choose a b hb hab using exists_fraction_of_generators v hWitness
  refine ⟨∏ g ∈ G, b g, ?_, ?_⟩
  · rw [map_prod]
    exact Finset.prod_ne_zero_iff.mpr fun g _ => hb g
  intro F _ v' hrel hh
  rw [map_prod, Finset.prod_ne_zero_iff] at hh
  let M₀ : Submonoid (MvPolynomial τ ℤ) :=
    { carrier := {p | aeval v' p ≠ 0}
      mul_mem' := fun {p q} hp hq => by
        simp only [Set.mem_ofPred_eq, map_mul] at hp hq ⊢
        exact mul_ne_zero hp hq
      one_mem' := by simp }
  have hDenomNeZero : ∀ s : M₀, aeval v' (s : MvPolynomial τ ℤ) ≠ 0 := fun s => s.2
  let ψ : Localization M₀ →+* K := IsLocalization.lift (M := M₀) (S := Localization M₀)
    (g := (aeval v).toRingHom) fun s => Ne.isUnit fun h => hDenomNeZero s (hrel _ h)
  let ψ' : Localization M₀ →+* F := IsLocalization.lift (M := M₀) (S := Localization M₀)
    (g := (aeval v').toRingHom) fun s => Ne.isUnit (hDenomNeZero s)
  have hψ : ∀ p, ψ (algebraMap (MvPolynomial τ ℤ) (Localization M₀) p) = aeval v p :=
    fun p => IsLocalization.lift_eq _ _
  have hψ' : ∀ p, ψ' (algebraMap (MvPolynomial τ ℤ) (Localization M₀) p) = aeval v' p :=
    fun p => IsLocalization.lift_eq _ _
  have hKerVanish : ∀ x ∈ RingHom.ker ψ, ψ' x = 0 := by
    intro x hx
    rw [RingHom.mem_ker] at hx
    obtain ⟨⟨p, s⟩, e⟩ := IsLocalization.surj M₀ x
    dsimp only at e
    have e₁ := congrArg ψ e
    have e₂ := congrArg ψ' e
    rw [map_mul, hψ, hψ, hx, zero_mul] at e₁
    rw [map_mul, hψ', hψ', hrel p e₁.symm] at e₂
    exact (mul_eq_zero.mp e₂).resolve_right (hDenomNeZero s)
  let φ : ψ.range →+* F :=
    (Ideal.Quotient.lift (RingHom.ker ψ) ψ' hKerVanish).comp (RingHom.quotientKerEquivRange ψ).symm.toRingHom
  have hLiftApply : ∀ x, (RationalPoint2.mk ψ.range φ).val (ψ x) = ψ' x := by
    intro x
    unfold RationalPoint2.val
    split_ifs with hm
    · have e : (RingHom.quotientKerEquivRange ψ).symm ⟨ψ x, hm⟩ = Ideal.Quotient.mk (RingHom.ker ψ) x := by
        rw [RingEquiv.symm_apply_eq]
        exact Subtype.ext rfl
      simp only [φ, RingHom.comp_apply, RingEquiv.toRingHom_eq_coe, RingEquiv.coe_toRingHom, e,
        Ideal.Quotient.lift_mk]
    · exact absurd (RingHom.mem_range_self ψ x) hm
  refine ⟨RationalPoint2.mk ψ.range φ, ?_, ?_⟩
  · intro g hg
    show g ∈ ψ.range
    have e := congrArg ψ (IsLocalization.mk'_spec (Localization M₀) (a g) (⟨b g, hh g hg⟩ : M₀))
    rw [map_mul, hψ, hψ] at e
    exact RingHom.mem_range.mpr ⟨_, mul_right_cancel₀ (hb g) (e.trans (hab g).symm)⟩
  · intro i
    have e := hLiftApply (algebraMap (MvPolynomial τ ℤ) (Localization M₀) (X i))
    rwa [hψ, hψ', aeval_X, aeval_X] at e

end ArithmeticCore.V.SmallHeight
