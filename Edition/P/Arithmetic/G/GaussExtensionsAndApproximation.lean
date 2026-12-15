/- Reading edition
Under a Gauss-type condition on extensions of a valuation ring, proves nonemptiness and
finiteness of the extensions, an integrality criterion, weak approximation, and existence
of unit multipliers landing in the integral closure.
-/

import P.Arithmetic.V.ValuationExtensionCentresAndApproximation
import P.Arithmetic.I.IntegralClosureOverValuationRing

namespace ArithmeticCore.Pipeline.IntegralClosureOverValuation
open IsLocalRing Polynomial Module IntermediateField
variable {K L : Type} [Field K] [Field L] [Algebra K L] {W : ValuationSubring K} {f : L}

theorem extensions_nonempty (hz : ValuationExtensionAndCompactness) (W : ValuationSubring K) (hf : Transcendental K f) : (residualTranscendenceLocus W f).Nonempty := by
  let φ : W[X] →+* L := (aeval (R := K) f).toRingHom.comp (mapRingHom W.subtype)
  have inj : Function.Injective φ :=
    (transcendental_iff_injective.1 hf).comp (map_injective W.subtype Subtype.val_injective)
  let e : W[X] ≃+* φ.range := .ofBijective φ.rangeRestrict
    ⟨fun a b h => inj (congrArg Subtype.val h), φ.rangeRestrict_surjective⟩
  let Ω := AlgebraicClosure (FractionRing (ResidueField W)[X])
  let ψ : W[X] →+* Ω := ((algebraMap (FractionRing (ResidueField W)[X]) Ω).comp
    (algebraMap (ResidueField W)[X] (FractionRing (ResidueField W)[X]))).comp (mapRingHom (residue W))
  have hψ : ∀ p, ψ p = 0 ↔ p.map (residue W) = 0 := fun p => by
    simp only [ψ, RingHom.comp_apply, map_eq_zero, coe_mapRingHom, IsFractionRing.to_map_eq_zero_iff]
  obtain ⟨V, h, ψ', h1, h2⟩ := (hz L).1 φ.range Ω (ψ.comp e.symm.toRingHom)
  have mem : ∀ p, φ p ∈ V := fun p => h ⟨p, rfl⟩
  have key : ∀ p, V.valuation (φ p) < 1 ↔ p.map (residue W) = 0 := fun p => by
    rw [← hψ, ← h2 ⟨φ p, mem p⟩]
    have := h1 (e p)
    rw [RingHom.comp_apply, RingEquiv.toRingHom_eq_coe, RingHom.coe_coe, e.symm_apply_apply] at this
    rw [← this]
    rfl
  have hC : ∀ a : W, φ (C a) = algebraMap K L a := fun a => by simp [φ]
  have hX : φ X = f := by simp [φ]
  have exists_fourth_roots : LiesOver3 W V := lies_above_of_mem_and_lt_one (fun a ha => hC ⟨a, ha⟩ ▸ mem _) fun a ha => by
    have ha' := (W.valuation_le_one_iff a).1 ha.le
    rw [← hC ⟨a, ha'⟩, key, map_C, (residue_eq_zero_iff _).2 ((W.valuation_lt_one_iff ⟨a, ha'⟩).2 ha), C_0]
  have mv : HasTranscendentalResidue K V f := ⟨hX ▸ mem _, fun a => not_lt.1 fun c => by
    have ha : a ∈ W := (exists_fourth_roots a).1 (by
      have := sub_mem (hX ▸ mem X) ((V.valuation_le_one_iff _).1 c.le)
      rwa [sub_sub_cancel] at this)
    rw [← hC ⟨a, ha⟩, ← hX, ← map_sub, key, Polynomial.map_sub, map_X, map_C] at c
    exact X_sub_C_ne_zero _ c⟩
  exact ⟨⟨V, exists_fourth_roots, f, mv⟩, mv⟩

variable (W f) in
def gaussExtensionCondition : Prop := ∀ V ∈ residualTranscendenceLocus W f, (∀ x, ∃ a : K, V.V.valuation x = V.V.valuation (algebraMap K L a)) ∧
  ∀ p : K[X], aeval f p ∈ V.V ↔ ∀ n, p.coeff n ∈ W

theorem valuation_aeval_eq_one_of_gauss (hf : Transcendental K f) (g : gaussExtensionCondition W f) {p : K[X]} (h : ∀ i, p.coeff i ∈ W) {i : ℕ}
    (hi : p.coeff i = 1) {V : ResidualTranscendentalValuation L W} (hV : V ∈ residualTranscendenceLocus W f) : V.V.valuation (aeval f p) = 1 := by
  obtain ⟨a, ha⟩ := (g V hV).1 (aeval f p)
  have p0 : aeval f p ≠ 0 := fun e => by
    rw [transcendental_iff.1 hf p e] at hi
    simp at hi
  have v0 : V.V.valuation (aeval f p) ≠ 0 := by simpa using p0
  refine le_antisymm ((V.V.valuation_le_one_iff _).2 (((g V hV).2 p).2 h)) ?_
  have h1 : aeval f (C a⁻¹ * p) ∈ V.V := by
    rw [← V.V.valuation_le_one_iff, map_mul, aeval_C, map_mul, map_inv₀, map_inv₀, ← ha, inv_mul_cancel₀ v0]
  have h2 := ((g V hV).2 _).1 h1 i
  rw [coeff_C_mul, hi, mul_one, ← V.above, ← V.V.valuation_le_one_iff, map_inv₀, map_inv₀, ← ha] at h2
  exact (inv_le_one₀ (zero_lt_iff.2 v0)).1 h2

theorem exists_scalar_valuation_one (hf : Transcendental K f) (g : gaussExtensionCondition W f) {p : K[X]} (hp : p ≠ 0) :
    ∃ c : K, ∀ V ∈ residualTranscendenceLocus W f, V.V.valuation (aeval f (C c * p)) = 1 := by
  obtain ⟨c, h, i, hi⟩ := exists_scalar_coeff_eq_one W hp
  exact ⟨c, fun V hV => valuation_aeval_eq_one_of_gauss hf g h hi hV⟩

theorem mul_mem_iff_of_valuation_one {U : ValuationSubring L} {s x : L} (h : U.valuation s = 1) : s * x ∈ U ↔ x ∈ U := by
  rw [← U.valuation_le_one_iff, ← U.valuation_le_one_iff, map_mul, h, one_mul]

theorem mem_iff_mem_of_mem_simpleField (hf : Transcendental K f) (g : gaussExtensionCondition W f) {V V' : ResidualTranscendentalValuation L W} (hV : V ∈ residualTranscendenceLocus W f)
    (hV' : V' ∈ residualTranscendenceLocus W f) {x : L} (hx : x ∈ K⟮f⟯) : x ∈ V.V ↔ x ∈ V'.V := by
  obtain ⟨p, q, rfl⟩ := (mem_adjoin_simple_iff _ _).1 hx
  obtain rfl | q0 := eq_or_ne q 0
  · simp
  obtain ⟨c, hc⟩ := exists_scalar_valuation_one hf g q0
  have hFirstProduct : aeval f q ≠ 0 := fun e => q0 (transcendental_iff.1 hf q e)
  have e : aeval f (C c * q) * (aeval f p / aeval f q) = aeval f (C c * p) := by
    rw [map_mul, map_mul, mul_assoc, mul_div_cancel₀ _ hFirstProduct]
  rw [← mul_mem_iff_of_valuation_one (hc V hV), ← mul_mem_iff_of_valuation_one (hc V' hV'), e, (g V hV).2, (g V' hV').2]

theorem exists_valuationSubring_extensions_eq_cover (hf : Transcendental K f) (g : gaussExtensionCondition W f) (ne : (residualTranscendenceLocus W f).Nonempty) :
    ∃ R : ValuationSubring K⟮f⟯, ∀ U : ValuationSubring L, LiesOver3 R U ↔ ∃ V ∈ residualTranscendenceLocus W f, V.V = U := by
  obtain ⟨V, hV⟩ := ne
  have h0 : LiesOver3 (V.V.comap (algebraMap K⟮f⟯ L)) V.V := fun _ => Iff.rfl
  refine ⟨V.V.comap (algebraMap K⟮f⟯ L), fun U => ⟨fun h => ?_, ?_⟩⟩
  · have exists_fourth_roots : LiesOver3 W U := fun a => ((h (algebraMap K _ a)).trans (h0 _).symm).trans (V.above a)
    have mv : HasTranscendentalResidue K U f := ⟨(h (AdjoinSimple.gen K f)).2 ((h0 _).1 hV.1), fun a => not_lt.1 fun c =>
      (hV.2 a).not_gt ((valuation_algebraMap_lt_one_iff2 h0 (AdjoinSimple.gen K f - algebraMap K _ a)).2
        ((valuation_algebraMap_lt_one_iff2 h (AdjoinSimple.gen K f - algebraMap K _ a)).1 c))⟩
    exact ⟨⟨U, exists_fourth_roots, f, mv⟩, mv, rfl⟩
  · rintro ⟨V', hV', rfl⟩ a
    exact mem_iff_mem_of_mem_simpleField hf g hV' hV a.2

section
variable {F : Type} [Field F] [Algebra F L] [FiniteDimensional F L] {R : ValuationSubring F} {S : Set (ResidualTranscendentalValuation L W)}
  (hR : ∀ U : ValuationSubring L, LiesOver3 R U ↔ ∃ V ∈ S, V.V = U)
include hR

theorem extensions_finite : S.Finite :=
  ((finite_extensions (L := L) R).preimage (f := ResidualTranscendentalValuation.V) fun _ _ _ _ e => ResidualTranscendentalValuation.ext e).subset fun V hV =>
    (hR _).2 ⟨V, hV, rfl⟩

omit [FiniteDimensional F L] in
theorem isIntegral_iff_mem_all {x : L} : IsIntegral R x ↔ ∀ V ∈ S, x ∈ V.V :=
  isIntegral_iff_forall_mem.trans ⟨fun h V hV => h _ ((hR _).2 ⟨V, hV, rfl⟩), fun h U hU => by
    obtain ⟨V, hV, rfl⟩ := (hR _).1 hU
    exact h V hV⟩

theorem exists_lift_residues (y : ∀ V : ResidualTranscendentalValuation L W, V.residueField4) : ∃ x, ∀ V ∈ S, x ∈ V.V ∧ V.reduce2 x = y V := by
  have := (extensions_finite hR).to_subtype
  choose z hz hz' using fun V : ResidualTranscendentalValuation L W => V.reduce_surjective5 (y V)
  obtain ⟨x, hx, h⟩ := approx (R := R) (fun V : S => V.1.V) (fun _ _ e => Subtype.ext (ResidualTranscendentalValuation.ext e))
    (fun V => (hR _).2 ⟨V.1, V.2, rfl⟩) (fun V => z V.1) fun V => hz V.1
  refine ⟨x, fun V hV => ?_⟩
  have hx' := (isIntegral_iff_mem_all hR).1 hx V hV
  refine ⟨hx', ?_⟩
  rw [← hz', ← sub_eq_zero, ← V.reduce_sub5 hx' (hz V), V.reduce_eq_zero_iff2 (sub_mem hx' (hz V))]
  exact h ⟨V, hV⟩

theorem exists_unit_multiplier {V : ResidualTranscendentalValuation L W} (hV : V ∈ S) {x : L} (hx : x ∈ V.V) :
    ∃ s, V.V.valuation s = 1 ∧ (∀ V ∈ S, s ∈ V.V) ∧ ∀ V ∈ S, s * x ∈ V.V := by
  obtain ⟨s, h1, h2, h3⟩ := exists_integral_unit_multiplier3 ((hR _).2 ⟨V, hV, rfl⟩) hx
  exact ⟨s, h1, (isIntegral_iff_mem_all hR).1 h2, (isIntegral_iff_mem_all hR).1 h3⟩

end

theorem aeval_mem_integralClosure {p : K[X]} (h : ∀ n, p.coeff n ∈ W) : aeval f p ∈ hScaleBound10 W.toSubring f := by
  have : aeval f p ∈ gen W.toSubring {f} := aeval_mem_gen4 (R := W.toSubring) h
  exact mem_integralClosureOfGenerator_iff.2 (isIntegral_algebraMap (x := (⟨_, this⟩ : gen W.toSubring {f})))

theorem exists_integral_unit_multiplier2 (g : gaussExtensionCondition W f) (h : ∀ x, (∀ V ∈ residualTranscendenceLocus W f, x ∈ V.V) → ∃ p : K[X],
    (∀ V ∈ residualTranscendenceLocus W f, V.V.valuation (aeval f p) = 1) ∧ aeval f p * x ∈ hScaleBound10 W.toSubring f) {V : ResidualTranscendentalValuation L W}
    (hV : V ∈ residualTranscendenceLocus W f) {x s : L} (h1 : V.V.valuation s = 1) (h2 : ∀ V ∈ residualTranscendenceLocus W f, s ∈ V.V)
    (h3 : ∀ V ∈ residualTranscendenceLocus W f, s * x ∈ V.V) :
    ∃ s ∈ hScaleBound10 W.toSubring f, V.V.valuation s = 1 ∧ s * x ∈ hScaleBound10 W.toSubring f := by
  obtain ⟨p, hp, hp'⟩ := h _ h2
  obtain ⟨q, hq, hq'⟩ := h _ h3
  have m : ∀ r : K[X], V.V.valuation (aeval f r) = 1 → aeval f r ∈ hScaleBound10 W.toSubring f := fun r hr =>
    aeval_mem_integralClosure (((g V hV).2 r).1 ((V.V.valuation_le_one_iff _).1 hr.le))
  refine ⟨aeval f q * (aeval f p * s), mul_mem (m q (hq V hV)) hp', ?_, ?_⟩
  · rw [map_mul, map_mul, hp V hV, hq V hV, h1, one_mul, one_mul]
  · rw [show aeval f q * (aeval f p * s) * x = aeval f p * (aeval f q * (s * x)) by ring]
    exact mul_mem (m p (hp V hV)) hq'

end ArithmeticCore.Pipeline.IntegralClosureOverValuation
