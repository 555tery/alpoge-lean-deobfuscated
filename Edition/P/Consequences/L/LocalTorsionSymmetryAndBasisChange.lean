/- Reading edition
Combines nonarchimedean estimates for a model with large j-invariant, Galois and sign
invariance, and independence of torsion products from the chosen basis.
-/

module
public import P.Consequences.B.BadReductionGaloisLineStabilizer

@[expose] public section

namespace ArithmeticResults

open StatementData IsDedekindDomain NumberField Real Module WeierstrassCurve
open scoped Classical

private lemma nonarch_natCast_le_one2 {K : Type} [Field K] {v : AbsoluteValue K ℝ}
    (hWitness : IsNonarchimedean v) (n : ℕ) : v (n : K) ≤ 1 := by
  induction n with
  | zero => simp
  | succ n ih =>
    push_cast
    exact (hWitness _ _).trans (max_le ih (by simp))

private lemma nonarch_add_eq_of_right_lt {K : Type} [Field K] {v : AbsoluteValue K ℝ}
    (hWitness : IsNonarchimedean v) {a b : K} (h : v b < v a) : v (a + b) = v a := by
  refine le_antisymm ((hWitness a b).trans (max_le le_rfl h.le)) ?_
  have h1 := hWitness (a + b) (-b)
  rw [add_neg_cancel_right, AbsoluteValue.map_neg] at h1
  rcases le_max_iff.mp h1 with h2 | h2
  · exact h2
  · exact absurd h2 (not_le.mpr h)

private lemma j_model_baseChange {F K : Type} [Field F] [Field K] [Algebra F K] (j : F) :
    (curveWithJInvariant2 j).baseChange K = curveWithJInvariant2 (algebraMap F K j) := by
  ext <;> simp [curveWithJInvariant2, WeierstrassCurve.baseChange, map_div₀, map_ofNat]

private lemma j_model_local_bound_and_b8 {K : Type} [Field K] {v : AbsoluteValue K ℝ}
    (hWitness : IsNonarchimedean v) {t : K} (ht : 1 < v t) :
    LocalBInvariantConditions v (curveWithJInvariant2 t) ∧ v (curveWithJInvariant2 t).b₈ = (v t)⁻¹ := by
  have hd : v (t - 1728) = v t := by
    rw [sub_eq_add_neg]
    refine nonarch_add_eq_of_right_lt hWitness ?_
    rw [AbsoluteValue.map_neg]
    exact lt_of_le_of_lt (by exact_mod_cast nonarch_natCast_le_one2 hWitness 1728) ht
  have hvt : 0 < v t := one_pos.trans ht
  have hdNonneg : t - 1728 ≠ 0 := by
    intro h
    rw [h, map_zero] at hd
    exact hvt.ne hd
  have hd' : v (t - 1728 + 1296) = v t := by
    rw [nonarch_add_eq_of_right_lt hWitness, hd]
    rw [hd]
    exact lt_of_le_of_lt (by exact_mod_cast nonarch_natCast_le_one2 hWitness 1296) ht
  have hbEight : (curveWithJInvariant2 t).b₈ = -(t - 1728 + 1296) / (t - 1728) ^ 2 := by
    simp only [curveWithJInvariant2, WeierstrassCurve.b₈]
    field_simp
    ring
  have hValB8 : v (curveWithJInvariant2 t).b₈ = (v t)⁻¹ := by
    rw [hbEight, map_div₀, AbsoluteValue.map_neg, map_pow, hd', hd]
    field_simp
  have hPowerLower : v (72 : K) ≤ 1 := by exact_mod_cast nonarch_natCast_le_one2 hWitness 72
  have h4 : v (4 : K) ≤ 1 := by exact_mod_cast nonarch_natCast_le_one2 hWitness 4
  refine ⟨⟨?_, ?_, ?_, ?_, ?_⟩, hValB8⟩
  · simp [curveWithJInvariant2, WeierstrassCurve.b₂]
  · have : (curveWithJInvariant2 t).b₄ = -72 / (t - 1728) := by
      simp only [curveWithJInvariant2, WeierstrassCurve.b₄]
      ring
    rw [this, map_div₀, AbsoluteValue.map_neg, hd, hValB8, div_eq_mul_inv]
    exact mul_le_of_le_one_left (inv_nonneg.mpr hvt.le) hPowerLower
  · have : (curveWithJInvariant2 t).b₆ = -4 / (t - 1728) := by
      simp only [curveWithJInvariant2, WeierstrassCurve.b₆]
      ring
    rw [this, map_div₀, AbsoluteValue.map_neg, hd, hValB8, div_eq_mul_inv]
    exact mul_le_of_le_one_left (inv_nonneg.mpr hvt.le) h4
  · rw [hValB8]
    exact inv_lt_one_of_one_lt₀ ht
  · intro h
    rw [h, map_zero] at hValB8
    exact (inv_pos.mpr hvt).ne hValB8

private lemma local_point_size_galois_invariant {F : Type} [Field F] (W : WeierstrassCurve F)
    (v : AbsoluteValue (AlgebraicClosure F) ℝ) (σ : AlgebraicClosure F ≃ₐ[F] AlgebraicClosure F)
    (hσ : ∀ x, v (σ x) = v x) (Q : GeometricPoints W) :
    truncatedXSize v (W.baseChange (AlgebraicClosure F)) (galoisAction W σ Q) =
      truncatedXSize v (W.baseChange (AlgebraicClosure F)) Q := by
  cases Q with
  | zero => rfl
  | some x y h =>
    simp only [truncatedXSize, galoisAction, Affine.Point.map_some, Affine.Point.xRep_some]
    simp [hσ]

private lemma local_point_size_sign_invariant {K : Type} [Field K] (v : AbsoluteValue K ℝ)
    (W : WeierstrassCurve K) {s : ℤ} (hs : s = 1 ∨ s = -1) (P : W.toAffine.Point) :
    truncatedXSize v W (s • P) = truncatedXSize v W P := by
  rcases hs with rfl | rfl
  · rw [one_smul]
  · simp [truncatedXSize]

private lemma exists_uniform_sign_mod_span {p : ℕ} [Fact p.Prime] (hp : 3 ≤ p)
    (G : (Fin 2 → ZMod p) →+ (Fin 2 → ZMod p)) (u : Fin 2 → ZMod p)
    (h : ∀ a, (∃ c : ZMod p, G a - a = c • u) ∨ ∃ c : ZMod p, G a + a = c • u) :
    ∃ s : ZMod p, (s = 1 ∨ s = -1) ∧ ∀ a, ∃ c : ZMod p, G a = s • a + c • u := by
  set S := Submodule.span (ZMod p) {u}
  have hmem : ∀ x, x ∈ S ↔ ∃ c : ZMod p, x = c • u := fun x => by
    rw [Submodule.mem_span_singleton]
    exact ⟨fun ⟨c, hc⟩ => ⟨c, hc.symm⟩, fun ⟨c, hc⟩ => ⟨c, hc.symm⟩⟩
  have h' : ∀ a, G a - a ∈ S ∨ G a + a ∈ S := fun a => by
    rcases h a with hc | hc
    · exact Or.inl ((hmem _).2 hc)
    · exact Or.inr ((hmem _).2 hc)
  have h2 : (2 : ZMod p) ≠ 0 := by
    intro h0
    have : ((2 : ℕ) : ZMod p) = 0 := by exact_mod_cast h0
    rw [ZMod.natCast_eq_zero_iff] at this
    have := Nat.le_of_dvd (by norm_num) this
    omega
  have mul_mem_degree_two : ∀ x, (2 : ZMod p) • x ∈ S → x ∈ S := fun x hx => by
    have := S.smul_mem (2 : ZMod p)⁻¹ hx
    rwa [smul_smul, inv_mul_cancel₀ h2, one_smul] at this
  obtain ⟨a₀, ha₀⟩ : ∃ a₀, a₀ ∉ S := by
    by_contra imported_bound_spec
    push Not at imported_bound_spec
    obtain ⟨c₀, h₀⟩ := (hmem _).1 (imported_bound_spec (Pi.single 0 1))
    obtain ⟨c₁, h₁⟩ := (hmem _).1 (imported_bound_spec (Pi.single 1 1))
    have hTopLeft := congrFun h₀ 0
    have hEntry01 := congrFun h₀ 1
    have hPowEq := congrFun h₁ 1
    simp only [Pi.single_eq_same, Pi.smul_apply, smul_eq_mul] at hTopLeft hEntry01 hPowEq
    rw [Pi.single_eq_of_ne (by decide)] at hEntry01
    have hc₀ : c₀ ≠ 0 := by
      rintro rfl
      simp at hTopLeft
    have hu1 : u 1 = 0 := (mul_eq_zero.mp hEntry01.symm).resolve_left hc₀
    rw [hu1, mul_zero] at hPowEq
    exact one_ne_zero hPowEq
  have hSwap3 : G u ∈ S := by
    rcases h' u with hu | hu
    · have := S.add_mem hu (Submodule.mem_span_singleton_self u)
      rwa [sub_add_cancel] at this
    · have := S.sub_mem hu (Submodule.mem_span_singleton_self u)
      rwa [add_sub_cancel_right] at this
  have hGAux3 : ∀ x ∈ S, G x ∈ S := fun x hx => by
    obtain ⟨c, rfl⟩ := (hmem _).1 hx
    rw [show G (c • u) = c • G u from ZMod.map_smul G c u]
    exact S.smul_mem c hSwap3
  rcases h' a₀ with h0 | h0
  · refine ⟨1, Or.inl rfl, fun a => ?_⟩
    suffices hs : G a - a ∈ S by
      obtain ⟨c, hc⟩ := (hmem _).1 hs
      exact ⟨c, by rw [one_smul, ← hc]; abel⟩
    by_cases ha : a ∈ S
    · exact S.sub_mem (hGAux3 a ha) ha
    rcases h' a with h1 | h1
    · exact h1
    exfalso
    rcases h' (a + a₀) with h3 | h3
    · apply ha
      apply mul_mem_degree_two
      have : (2 : ZMod p) • a = (G a + a) + (G a₀ - a₀) - (G (a + a₀) - (a + a₀)) := by
        rw [map_add]
        module
      rw [this]
      exact S.sub_mem (S.add_mem h1 h0) h3
    · apply ha₀
      apply mul_mem_degree_two
      have : (2 : ZMod p) • a₀ = (G (a + a₀) + (a + a₀)) - (G a + a) - (G a₀ - a₀) := by
        rw [map_add]
        module
      rw [this]
      exact S.sub_mem (S.sub_mem h3 h1) h0
  · refine ⟨-1, Or.inr rfl, fun a => ?_⟩
    suffices hs : G a + a ∈ S by
      obtain ⟨c, hc⟩ := (hmem _).1 hs
      exact ⟨c, by rw [neg_one_smul, ← hc]; abel⟩
    by_cases ha : a ∈ S
    · exact S.add_mem (hGAux3 a ha) ha
    rcases h' a with h1 | h1
    swap
    · exact h1
    exfalso
    rcases h' (a + a₀) with h3 | h3
    · apply ha₀
      apply mul_mem_degree_two
      have : (2 : ZMod p) • a₀ = (G a - a) + (G a₀ + a₀) - (G (a + a₀) - (a + a₀)) := by
        rw [map_add]
        module
      rw [this]
      exact S.sub_mem (S.add_mem h1 h0) h3
    · apply ha
      apply mul_mem_degree_two
      have : (2 : ZMod p) • a = (G (a + a₀) + (a + a₀)) - (G a - a) - (G a₀ + a₀) := by
        rw [map_add]
        module
      rw [this]
      exact S.sub_mem (S.sub_mem h3 h1) h0

private lemma prime_nsmul_zmod_vector {p : ℕ} [Fact p.Prime] (a : Fin 2 → ZMod p) : p • a = 0 := by
  ext i
  simp [nsmul_eq_mul]

private lemma nonzero_torsion_image_eq {F : Type} [Field F] {W : WeierstrassCurve F}
    {p : ℕ} [Fact p.Prime] {e e₀ : (Fin 2 → ZMod p) →+ GeometricPoints W}
    (he₀ : IsTorsionBasis W p e₀)
    (he : IsTorsionBasis W p e) :
    (Finset.univ.erase 0).image e₀ = (Finset.univ.erase 0).image e := by
  have key : ∀ e' : (Fin 2 → ZMod p) →+ GeometricPoints W, IsTorsionBasis W p e' →
      ∀ T, T ∈ (Finset.univ.erase 0).image e' ↔ T ≠ 0 ∧ p • T = 0 := by
    intro e' heBound2 T
    simp only [Finset.mem_image, Finset.mem_erase, Finset.mem_univ, and_true]
    constructor
    · rintro ⟨a, ha, rfl⟩
      refine ⟨fun h => ha (heBound2.1 (by rw [h, map_zero])), ?_⟩
      rw [← map_nsmul, prime_nsmul_zmod_vector, map_zero]
    · rintro ⟨hT, hpT⟩
      obtain ⟨a, rfl⟩ := heBound2.2 T hpT
      exact ⟨a, fun h => hT (by rw [h, map_zero]), rfl⟩
  ext T
  rw [key e₀ he₀, key e he]

private lemma torsion_product_basis_independent {F : Type} [Field F] {W : WeierstrassCurve F}
    {p : ℕ} [Fact p.Prime] {e e₀ : (Fin 2 → ZMod p) →+ GeometricPoints W}
    (he₀ : IsTorsionBasis W p e₀)
    (he : IsTorsionBasis W p e) (f : GeometricPoints W → AlgebraicClosure F) :
    ∏ a ∈ Finset.univ.erase 0, f (e₀ a) = ∏ a ∈ Finset.univ.erase 0, f (e a) := by
  rw [← Finset.prod_image (f := f) (g := e₀) (by intro x _ y _ hxy; exact he₀.1 hxy),
    ← Finset.prod_image (f := f) (g := e) (by intro x _ y _ hxy; exact he.1 hxy),
    nonzero_torsion_image_eq he₀ he]

private lemma one_lt_absNorm_real {F : Type} [Field F] [NumberField F] (w : HeightOneSpectrum (𝓞 F)) :
    (1 : ℝ) < Ideal.absNorm w.asIdeal := by
  have h0 : Ideal.absNorm w.asIdeal ≠ 0 := by
    rw [Ne, Ideal.absNorm_eq_zero_iff]
    exact w.ne_bot
  have h1 : Ideal.absNorm w.asIdeal ≠ 1 := by
    rw [Ne, Ideal.absNorm_eq_one_iff]
    exact w.isPrime.ne_top
  exact_mod_cast (show 1 < Ideal.absNorm w.asIdeal by omega)

theorem local_torsion_bound_of_symmetries : BadReductionLineReduction := by
  intro hPointEstimate2 hZetaExists2 hPhiExists hReduce9 hTorsionVal2 hTB F _ _ W p _ w e hΔ hFifth hwp he hUpperEstimate
  obtain ⟨v, D, hValEq3⟩ := hPointEstimate2 F w
  obtain ⟨hna, -, hFamily6, hFamilyAux22, -⟩ := id hValEq3
  have hp : p.Prime := Fact.out
  have hp0 : (p : F) ≠ 0 := Nat.cast_ne_zero.mpr hp.ne_zero
  have hOrdPPos : 0 < projectiveVanishingOrder w (p : F) := by
    have h0 : w.valuation F (p : F) ≠ 0 := (Valuation.ne_zero_iff _).mpr hp0
    have h1 : WithZero.log (w.valuation F (p : F)) <
        WithZero.log (1 : WithZero (Multiplicative ℤ)) :=
      (WithZero.log_lt_log h0 one_ne_zero).mpr hwp
    simp only [WithZero.log_one] at h1
    simp only [projectiveVanishingOrder]
    omega
  have hP : (25 : ℤ) ≤ (p : ℤ) ^ 2 := by
    have : (5 : ℤ) ≤ p := by exact_mod_cast hFifth
    nlinarith
  have hOrdJNeg : projectiveVanishingOrder w (jInv2 W) < 0 := by
    by_contra h
    push Not at h
    nlinarith
  have hj0 : jInv2 W ≠ 0 := by
    intro h
    rw [h] at hOrdJNeg
    simp [projectiveVanishingOrder] at hOrdJNeg
  set q : ℝ := (Ideal.absNorm w.asIdeal : ℝ) with hqDef
  have hq : 1 < q := one_lt_absNorm_real w
  have hvAux4 : v (algebraMap F _ (jInv2 W)) = q ^ (-projectiveVanishingOrder w (jInv2 W)) := hFamily6 _ hj0
  have hValJGt : 1 < v (algebraMap F _ (jInv2 W)) := by
    rw [hvAux4]
    exact one_lt_zpow₀ hq (by omega)
  have hvp : v (p : AlgebraicClosure F) = q ^ (-projectiveVanishingOrder w (p : F)) := by
    rw [← map_natCast (algebraMap F (AlgebraicClosure F))]
    exact hFamily6 _ hp0
  have hValPLt : v (p : AlgebraicClosure F) < 1 := by
    rw [hvp]
    exact zpow_lt_one_of_neg₀ hq (by omega)
  have hJNe1728 : jInv2 W ≠ 1728 := by
    intro h
    have h1 := nonarch_natCast_le_one2 hna 1728
    rw [h, map_ofNat] at hValJGt
    push_cast at h1
    linarith
  obtain ⟨-, -, φ, hPhiNonzero, hPhiSpec21⟩ := hPhiExists F W hΔ hj0 hJNe1728
  have growthLabelNode : LocalBInvariantConditions v ((curveWithJInvariant2 (jInv2 W)).baseChange (AlgebraicClosure F)) ∧
      v ((curveWithJInvariant2 (jInv2 W)).baseChange (AlgebraicClosure F)).b₈ =
        (v (algebraMap F _ (jInv2 W)))⁻¹ := by
    rw [j_model_baseChange]
    exact j_model_local_bound_and_b8 hna hValJGt
  set e' : (Fin 2 → ZMod p) →+ GeometricPoints (curveWithJInvariant2 (jInv2 W)) :=
    φ.toAddMonoidHom.comp e with hCompDef
  have heBound2 : Function.Injective e' := φ.injective.comp he.1
  have hAddOrder3 : ∀ a, a ≠ 0 → addOrderOf (e a) = p := fun a ha => by
    rw [addOrderOf_injective e he.1 a]
    exact addOrderOf_eq_prime (prime_nsmul_zmod_vector a) ha
  have hDivBound : ∀ a, a ≠ 0 →
      (∀ c : ZMod p,
        truncatedXSize v ((curveWithJInvariant2 (jInv2 W)).baseChange (AlgebraicClosure F)) (e' (c • a)) = 1) →
      v (algebraMap F _ (jInv2 W)) ^ (p - 1) ≤
        v (normalizedTorsionProduct (W.baseChange (AlgebraicClosure F)) p (e a)) := by
    intro a ha hpos
    have hValEq : addOrderOf (e' a) = p := by
      rw [addOrderOf_injective e' heBound2 a]
      exact addOrderOf_eq_prime (prime_nsmul_zmod_vector a) ha
    have h := hTorsionVal2 (AlgebraicClosure F) v
      ((curveWithJInvariant2 (jInv2 W)).baseChange (AlgebraicClosure F)) p (e' a) hna
      growthLabelNode.1 hp hFifth hValPLt hValEq (fun k => by
        rw [← map_nsmul, ← Nat.cast_smul_eq_nsmul (ZMod p)]
        exact hpos _)
    rw [hPhiSpec21 p (e a) (hAddOrder3 a ha)]
    rw [growthLabelNode.2, inv_pow] at h
    have hPos4 : 0 < v (algebraMap F _ (jInv2 W)) ^ (p - 1) := by positivity
    rw [le_mul_inv_iff₀ hPos4, one_mul] at h
    exact h
  rcases hReduce9 (AlgebraicClosure F) v ((curveWithJInvariant2 (jInv2 W)).baseChange (AlgebraicClosure F)) p e'
    hna growthLabelNode.1
    (by omega) heBound2 with imported_bound_spec | ⟨u, hu, hSAux, hAgreement⟩
  · exfalso
    obtain ⟨e₀, he₀, hProdBound⟩ := hTB F W p hΔ (by omega)
    rw [torsion_product_basis_independent he₀ he] at hProdBound
    have hWitness := congrArg v hProdBound
    rw [map_one, map_mul, map_pow, map_prod] at hWitness
    have hb : ∀ a ∈ Finset.univ.erase (0 : Fin 2 → ZMod p),
        v (algebraMap F _ (jInv2 W)) ^ (p - 1) ≤
          v (normalizedTorsionProduct (W.baseChange (AlgebraicClosure F)) p (e a)) :=
      fun a ha => hDivBound a (Finset.ne_of_mem_erase ha) (fun c => imported_bound_spec _)
    have hle := Finset.prod_le_prod₀ (fun a _ => by positivity) hb
    rw [Finset.prod_const, Finset.card_erase_of_mem (Finset.mem_univ _), Finset.card_univ,
      Fintype.card_fun, ZMod.card, Fintype.card_fin] at hle
    have hMapLe := mul_le_mul_of_nonneg_left hle
      (by positivity : (0 : ℝ) ≤ v (p : AlgebraicClosure F) ^ (12 * (p - 1)))
    rw [hWitness, hvp, hvAux4, ← pow_mul, ← zpow_natCast, ← zpow_natCast, ← zpow_mul, ← zpow_mul,
      ← zpow_add₀ (by positivity)] at hMapLe
    have hExp : 0 < -projectiveVanishingOrder w (p : F) * ((12 * (p - 1) : ℕ) : ℤ) +
        -projectiveVanishingOrder w (jInv2 W) * (((p - 1) * (p ^ 2 - 1) : ℕ) : ℤ) := by
      have h1 : 1 ≤ p := by omega
      have h2 : 1 ≤ p ^ 2 := Nat.one_le_pow _ _ (by omega)
      push_cast [Nat.cast_sub h1, Nat.cast_sub h2]
      have h3 : (0 : ℤ) < (p : ℤ) - 1 := by
        have : (5 : ℤ) ≤ p := by exact_mod_cast hFifth
        omega
      nlinarith
    exact absurd hMapLe (not_le.mpr (one_lt_zpow₀ hq hExp))
  · refine ⟨v, D, u, hValEq3, hu, hDivBound u hu hSAux, ?_,
      fun ζ hζ => hZetaExists2 F w p v D ζ hp hValEq3 hwp hζ⟩
    intro σ hσ
    have hValSigma := hFamilyAux22 σ hσ
    obtain ⟨s, hs, hPhiSpec⟩ := hPhiNonzero σ
    have hTorsion : ∀ a, ∃ b, e b = galoisAction W σ (e a) := fun a => by
      obtain ⟨b, hb⟩ := he.2 (galoisAction W σ (e a)) (by
        rw [← map_nsmul, ← map_nsmul, prime_nsmul_zmod_vector, map_zero, map_zero])
      exact ⟨b, hb⟩
    choose g hg using hTorsion
    let G : (Fin 2 → ZMod p) →+ (Fin 2 → ZMod p) :=
      { toFun := g
        map_zero' := he.1 (by rw [hg, map_zero, map_zero])
        map_add' := fun a b => he.1 (by rw [map_add, hg, hg, hg, map_add, map_add]) }
    have hpos : ∀ a,
        truncatedXSize v ((curveWithJInvariant2 (jInv2 W)).baseChange (AlgebraicClosure F)) (e' (g a)) =
        truncatedXSize v ((curveWithJInvariant2 (jInv2 W)).baseChange (AlgebraicClosure F)) (e' a) := fun a => by
      change truncatedXSize _ _ (φ (e (g a))) = truncatedXSize _ _ (φ (e a))
      rw [hg, hPhiSpec, local_point_size_sign_invariant _ _ hs, local_point_size_galois_invariant (curveWithJInvariant2
          (jInv2 W)) v σ hValSigma]
    obtain ⟨s', hs', hG⟩ := exists_uniform_sign_mod_span (by omega) G u (fun a => hAgreement (g a) a (hpos a))
    refine ⟨s', hs', fun a => ?_⟩
    obtain ⟨c, hc⟩ := hG a
    exact ⟨c, by rw [← hg]; exact congrArg e hc⟩

end ArithmeticResults
