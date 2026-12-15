/- Reading edition
Establishes local point size identities, scalar rigidity of line-preserving additive maps
and determinant formulas for alternating products, then combines auxiliary hypotheses in a
torsion argument.
-/

module
public import P.Consequences.T.TorsionLineStabilizerPrimeBound
public import P.Consequences.C.CyclotomicLocalDegreeBounds
public import P.Consequences.N.NonarchimedeanLargeJModelLemma
public import P.Consequences.L.LocalDiscriminantBoundFromTorsion

@[expose] public section

namespace ArithmeticResults
namespace TorsionReduction

open IsDedekindDomain NumberField WeierstrassCurve Module Matrix
open scoped Classical

private def detPair {p : ℕ} (x y : Fin 2 → ZMod p) : ZMod p := x 0 * y 1 - x 1 * y 0

private theorem add_hom_map_zmod_smul {p : ℕ} [Fact p.Prime] (f : (Fin 2 → ZMod p) →+ (Fin 2 → ZMod p))
    (k : ZMod p) (x : Fin 2 → ZMod p) : f (k • x) = k • f x := by
  obtain ⟨n, rfl⟩ := ZMod.natCast_zmod_surjective k
  rw [Nat.cast_smul_eq_nsmul, Nat.cast_smul_eq_nsmul, map_nsmul]

private theorem wedge_scaled_vec_mul {p : ℕ} (t : ZMod p) (x y : Fin 2 → ZMod p)
    (M : Matrix (Fin 2) (Fin 2) (ZMod p)) :
    detPair (![x 0, t * x 1] ᵥ* M) (![y 0, t * y 1] ᵥ* M) = t * detPair x y * M.det := by
  simp [detPair, Matrix.vecMul, dotProduct, Fin.sum_univ_two, Matrix.det_fin_two]; ring

private theorem exists_add_hom_lift_of_torsion {p : ℕ} [Fact p.Prime] {G : Type} [AddCommGroup G]
    (e₁ : (Fin 2 → ZMod p) →+ G) (h₁ : Function.Injective e₁)
    (h₁' : ∀ T : G, p • T = 0 → T ∈ e₁.range) (e₂ : (Fin 2 → ZMod p) →+ G) (φ : G →+ G) :
    ∃ f : (Fin 2 → ZMod p) →+ (Fin 2 → ZMod p), ∀ a, e₁ (f a) = φ (e₂ a) := by
  have hmem : ∀ a, ∃ b, e₁ b = φ (e₂ a) := by
    intro a
    apply h₁'
    have : p • a = 0 := by funext i; simp
    rw [← map_nsmul, ← map_nsmul, this, map_zero, map_zero]
  choose g hg using hmem
  refine ⟨{ toFun := g, map_zero' := h₁ ?_, map_add' := fun a b => h₁ ?_ }, hg⟩
  · rw [hg, map_zero, map_zero, map_zero]
  · rw [hg, map_add e₂, map_add φ, map_add e₁, hg, hg]

private theorem exists_admissible_theta_parameters (p : ℕ) (hp : p.Prime) (hPow20 : 20 ≤ p) :
    ∃ n s k, admissibleParams p n s k := by
  have h2 : p % 2 = 1 := by
    by_contra h
    have := hp.eq_one_or_self_of_dvd 2 (Nat.dvd_of_mod_eq_zero (by omega))
    omega
  have h3 : p % 3 ≠ 0 := by
    intro h
    have := hp.eq_one_or_self_of_dvd 3 (Nat.dvd_of_mod_eq_zero h)
    omega
  unfold admissibleParams
  have hAuxBound : p % 8 = 1 ∨ p % 8 = 3 ∨ p % 8 = 5 ∨ p % 8 = 7 := by omega
  have hTLe : p % 3 = 1 ∨ p % 3 = 2 := by omega
  rcases hTLe with hTLe | hTLe
  · rcases hAuxBound with hAuxBound | hAuxBound | hAuxBound | hAuxBound
    · exact ⟨7, 17, 10, by omega, by omega, by omega⟩
    · exact ⟨13, 17, 10, by omega, by omega, by omega⟩
    · exact ⟨19, 17, 10, by omega, by omega, by omega⟩
    · exact ⟨1, 17, 10, by omega, by omega, by omega⟩
  · rcases hAuxBound with hAuxBound | hAuxBound | hAuxBound | hAuxBound
    · exact ⟨7, 1, 2, by omega, by omega, by omega⟩
    · exact ⟨13, 1, 2, by omega, by omega, by omega⟩
    · exact ⟨19, 1, 2, by omega, by omega, by omega⟩
    · exact ⟨1, 1, 2, by omega, by omega, by omega⟩

section Loop

variable {K : Type} [Field K] (v : AbsoluteValue K ℝ) (mappedPoly : WeierstrassCurve K)

private theorem local_size_zero (h : LocalBInvariantConditions v mappedPoly) : truncatedXSize v mappedPoly 0 = 1 := by
  have : √(v mappedPoly.b₈) ≤ 1 := Real.sqrt_le_one.mpr h.2.2.2.1.le
  simp [truncatedXSize, this]

private theorem local_size_bounds (h : LocalBInvariantConditions v mappedPoly) (P : mappedPoly.toAffine.Point) :
    √(v mappedPoly.b₈) ≤ truncatedXSize v mappedPoly P ∧ truncatedXSize v mappedPoly P ≤ 1 ∧ 0 < truncatedXSize v mappedPoly P := by
  have hAuxBound : 0 < v mappedPoly.b₈ := (v.pos_iff).mpr h.2.2.2.2
  have hs : √(v mappedPoly.b₈) ≤ 1 := Real.sqrt_le_one.mpr h.2.2.2.1.le
  refine ⟨le_max_right _ _, max_le (min_le_right _ _) hs, ?_⟩
  exact (Real.sqrt_pos.mpr hAuxBound).trans_le (le_max_right _ _)

variable (hL : TruncatedXAdditionLaw) (hWitness : IsNonarchimedean v) (h : LocalBInvariantConditions v mappedPoly)
include hL hWitness h

private theorem local_size_add_of_size_one (P Q : mappedPoly.toAffine.Point) (hQ : truncatedXSize v mappedPoly Q = 1) :
    truncatedXSize v mappedPoly (P + Q) = truncatedXSize v mappedPoly P := by
  obtain ⟨hs, hs1, hs0⟩ := local_size_bounds v mappedPoly h P
  have hDistEq := hL K v mappedPoly hWitness h P Q _ 1 rfl hQ.symm
  have hAuxBound : v mappedPoly.b₈ / (truncatedXSize v mappedPoly P * 1) ≤ truncatedXSize v mappedPoly P * 1 := by
    rw [mul_one, div_le_iff₀ hs0]
    have := mul_le_mul hs hs (Real.sqrt_nonneg _) hs0.le
    rwa [Real.mul_self_sqrt (v.nonneg _)] at this
  rw [min_eq_left hs1, max_eq_right hs1, div_one, max_eq_left hAuxBound, mul_one] at hDistEq
  have hm : truncatedXSize v mappedPoly (P + Q) ∈
      ({truncatedXSize v mappedPoly (P + Q), truncatedXSize v mappedPoly (P - Q)} : Multiset ℝ) := by simp
  rw [hDistEq] at hm
  simpa using hm

private theorem local_size_neg (Q : mappedPoly.toAffine.Point) :
    truncatedXSize v mappedPoly (-Q) = truncatedXSize v mappedPoly Q := by
  obtain ⟨hs, hs1, hs0⟩ := local_size_bounds v mappedPoly h Q
  have hDistEq := hL K v mappedPoly hWitness h 0 Q 1 _ (local_size_zero v mappedPoly h).symm rfl
  have hAuxBound : v mappedPoly.b₈ / (1 * truncatedXSize v mappedPoly Q) ≤ 1 * truncatedXSize v mappedPoly Q := by
    rw [one_mul, div_le_iff₀ hs0]
    have := mul_le_mul hs hs (Real.sqrt_nonneg _) hs0.le
    rwa [Real.mul_self_sqrt (v.nonneg _)] at this
  rw [min_eq_right hs1, max_eq_left hs1, div_one, max_eq_left hAuxBound, one_mul] at hDistEq
  have hm : truncatedXSize v mappedPoly (0 - Q) ∈
      ({truncatedXSize v mappedPoly (0 + Q), truncatedXSize v mappedPoly (0 - Q)} : Multiset ℝ) := by simp
  rw [hDistEq] at hm
  simpa using hm

private theorem size_add_or_sub_one_of_eq (P Q : mappedPoly.toAffine.Point)
    (hPQ : truncatedXSize v mappedPoly P = truncatedXSize v mappedPoly Q) :
    truncatedXSize v mappedPoly (P + Q) = 1 ∨ truncatedXSize v mappedPoly (P - Q) = 1 := by
  obtain ⟨-, -, hs0⟩ := local_size_bounds v mappedPoly h P
  have hDistEq := hL K v mappedPoly hWitness h P Q _ _ rfl rfl
  rw [← hPQ, min_self, max_self, div_self hs0.ne'] at hDistEq
  have hm : (1 : ℝ) ∈ ({1, max (truncatedXSize v mappedPoly P * truncatedXSize v mappedPoly P)
      (v mappedPoly.b₈ / (truncatedXSize v mappedPoly P * truncatedXSize v mappedPoly P))} : Multiset ℝ) := by simp
  rw [← hDistEq] at hm
  simp at hm
  rcases hm with hm | hm
  · exact Or.inl hm.symm
  · exact Or.inr hm.symm

end Loop

variable {F : Type} [Field F] [NumberField F]

omit [NumberField F] in
private theorem galois_action_x_rep (W : WeierstrassCurve F)
    (σ : AlgebraicClosure F ≃ₐ[F] AlgebraicClosure F) (P : GeometricPoints W) :
    (galoisAction W σ P).xRep 0 = σ (P.xRep 0) := by
  cases P with
  | zero =>
    rw [show (Affine.Point.zero : GeometricPoints W) = 0 from rfl, map_zero]
    simp
  | some h => simp [galoisAction, WeierstrassCurve.Affine.Point.map_some]


private theorem scalar_of_preserves_lines {p : ℕ} [Fact p.Prime] (f : (Fin 2 → ZMod p) →+ (Fin 2 → ZMod p))
    (hf : ∀ a, ∃ c : ZMod p, f a = c • a) : ∃ c : ZMod p, ∀ a, f a = c • a := by
  obtain ⟨c₀, h₀⟩ := hf ![1, 0]
  obtain ⟨c₁, h₁⟩ := hf ![0, 1]
  obtain ⟨c₂, h₂⟩ := hf (![1, 0] + ![0, 1])
  rw [map_add, h₀, h₁] at h₂
  have e₀ := congrFun h₂ 0
  have e₁ := congrFun h₂ 1
  simp at e₀ e₁
  refine ⟨c₀, fun a => ?_⟩
  have ha : a = a 0 • (![1, 0] : Fin 2 → ZMod p) + a 1 • ![0, 1] := by
    funext i; fin_cases i <;> simp
  rw [ha, map_add, add_hom_map_zmod_smul, add_hom_map_zmod_smul, h₀, h₁, e₀, e₁]
  funext i; fin_cases i <;> simp <;> ring

private theorem wedge_smul_smul {p : ℕ} (c : ZMod p) (x y : Fin 2 → ZMod p) :
    detPair (c • x) (c • y) = c * c * detPair x y := by
  simp [detPair]; ring

open CyclotomicLocalBounds LargeJReduction LocalTorsionDiscriminant in
theorem torsion_reduction_of_auxiliary_bounds : TorsionReduction := by
  intro hL hCoverSupport hTB hGalois hTheta18 hWeil hMod F _ _ W p K hΔ hp hp20 hK hUpperEstimate hMapIdentity
  obtain ⟨w, hw, hwj⟩ := hUpperEstimate
  have : Fact p.Prime := ⟨hp⟩
  have hp0 : (p : F) ≠ 0 := Nat.cast_ne_zero.mpr hp.ne_zero
  have hOrdPPos : 0 < projectiveVanishingOrder w (p : F) := by
    have h1 : w.valuation F (p : F) ≠ 0 := by simpa using hp0
    have h2 := hw
    rw [← WithZero.exp_log h1, ← WithZero.exp_zero, WithZero.exp_lt_exp] at h2
    unfold projectiveVanishingOrder; omega
  have hj : projectiveVanishingOrder w (jInv2 W) < 0 := by
    have h1 : w.valuation F (jInv2 W) ≠ 0 := fun h => by rw [h] at hwj; exact absurd hwj (by simp)
    have h2 := hwj
    rw [← WithZero.exp_log h1, ← WithZero.exp_zero, WithZero.exp_lt_exp] at h2
    unfold projectiveVanishingOrder; omega
  have hdAux2 : 0 < finrank F K := Module.finrank_pos
  have hDetNe6 : 0 < finrank ℚ F := Module.finrank_pos
  have he := prime_vanishing_order_le_finrank w p hp
  by_contra hcon
  push Not at hcon
  have hCompatibility : (12 : ℤ) * finrank F K * finrank ℚ F < p := by exact_mod_cast hcon
  obtain ⟨v, hWitness, hFamily6, hRam⟩ := exists_abs_with_fixed_root_bound w p hp hw
  set N : ℝ := (Ideal.absNorm w.asIdeal : ℝ) with hNSpec
  have hN1 : 1 < N := by
    have := NumberField.HeightOneSpectrum.one_lt_absNorm w
    rw [hNSpec]; exact_mod_cast this
  have hj0 : jInv2 W ≠ 0 := by
    intro h; rw [h] at hj; simp [projectiveVanishingOrder] at hj
  have hvAux4 : v (algebraMap F _ (jInv2 W)) = N ^ (-projectiveVanishingOrder w (jInv2 W)) := hFamily6 _ hj0
  have hvp : v (p : AlgebraicClosure F) = N ^ (-projectiveVanishingOrder w (p : F)) := by
    rw [← hFamily6 _ hp0, map_natCast (algebraMap F (AlgebraicClosure F))]
  have hValJGt : 1 < v (algebraMap F _ (jInv2 W)) := by rw [hvAux4]; exact one_lt_zpow₀ hN1 (by omega)
  obtain ⟨hExponentPos, hLeMul3, r, hDiscNeZero, hu2, growthLabelNode, hEvalNeZero4, e, heBound2⟩ :=
      exists_equivalent_model_of_large_jInv hCoverSupport v hWitness W hΔ hValJGt
  have hoff : ∃ T : GeometricPoints hExponentPos, p • T = 0 ∧
      truncatedXSize v (hExponentPos.baseChange (AlgebraicClosure F)) T ≠ 1 := by
    by_contra imported_bound_spec
    push Not at imported_bound_spec
    have h := prime_pow_le_disc_pow_of_torsion_bound hTB v hWitness hExponentPos hDiscNeZero growthLabelNode p
        (by omega) imported_bound_spec
    have hValDelta : v (algebraMap F (AlgebraicClosure F) hExponentPos.Δ) = N ^ (projectiveVanishingOrder w (jInv2 W)) := by
      rw [eq_inv_of_mul_eq_one_left hEvalNeZero4, hvAux4, _root_.zpow_neg, inv_inv]
    rw [hvp, hValDelta, ← zpow_natCast, ← zpow_natCast, ← _root_.zpow_mul, ← _root_.zpow_mul,
      zpow_le_zpow_iff_right₀ hN1] at h
    have e1 : ((p - 1 : ℕ) : ℤ) = (p : ℤ) - 1 := by
      rw [Nat.cast_sub (by omega)]; simp
    have e2 : ((p ^ 2 - 1 : ℕ) : ℤ) = (p : ℤ) ^ 2 - 1 := by
      rw [Nat.cast_sub (Nat.one_le_pow _ _ hp.pos)]; simp
    push_cast [Nat.cast_mul, e1, e2] at h
    have hpos : (0 : ℤ) < (p : ℤ) - 1 := by have := hp.one_lt; omega
    have h3 : ((p : ℤ) ^ 2 - 1) * (-projectiveVanishingOrder w (jInv2 W)) ≤ 12 * projectiveVanishingOrder w (p : F) := by
      by_contra h4
      push Not at h4
      nlinarith
    have h5 : ((p : ℤ) ^ 2 - 1) ≤ ((p : ℤ) ^ 2 - 1) * (-projectiveVanishingOrder w (jInv2 W)) := by
      have : (0 : ℤ) ≤ (p : ℤ) ^ 2 - 1 := by nlinarith
      nlinarith
    have h6 : (1 : ℤ) ≤ finrank F K := by exact_mod_cast hdAux2
    nlinarith
  obtain ⟨ten_pow_eight_le_T, hNsmulZero, hT0⟩ := hoff
  set mappedPoly := hExponentPos.baseChange (AlgebraicClosure F) with hWAux
  have hx : ∀ X : GeometricPoints W, X ≠ 0 → (e.symm X).xRep 0 =
      (X.xRep 0 - algebraMap F _ r) / algebraMap F _ hLeMul3 := by
    intro X hX
    have h := heBound2 (e.symm X) (by simpa using hX)
    rw [e.apply_symm_apply] at h
    have hu : algebraMap F (AlgebraicClosure F) hLeMul3 ≠ 0 := by simpa using hu2
    rw [h]; field_simp; ring
  have hinv : ∀ σ : AlgebraicClosure F ≃ₐ[F] AlgebraicClosure F, (∀ y, v (σ y) = v y) →
      ∀ P, truncatedXSize v mappedPoly (e.symm (galoisAction W σ P)) = truncatedXSize v mappedPoly (e.symm P) := by
    intro σ hσ P
    by_cases hP : P = 0
    · rw [hP, map_zero]
    have hSigmaP : galoisAction W σ P ≠ 0 := by
      intro h
      apply hP
      cases P with
      | zero => rfl
      | some hP' => simp [galoisAction, WeierstrassCurve.Affine.Point.map_some] at h
    have hSigmaX : (e.symm (galoisAction W σ P)).xRep 0 = σ ((e.symm P).xRep 0) := by
      rw [hx _ hSigmaP, hx _ hP, galois_action_x_rep, map_div₀, map_sub, σ.commutes, σ.commutes]
    unfold truncatedXSize
    rw [hSigmaX, hσ]
  obtain ⟨n, s, k, hIter⟩ := exists_admissible_theta_parameters p hp hp20
  obtain ⟨κ, hκ⟩ := hTheta18 n hIter.1
  obtain ⟨ρ, hρ⟩ := hWeil p (by omega)
  have : Algebra.IsAlgebraic ℚ (AlgebraicClosure F) := Algebra.IsAlgebraic.trans ℚ F _
  let ι : AlgebraicClosure F →+* ℂ :=
    (IsAlgClosed.lift (M := ℂ) (R := ℚ) (S := AlgebraicClosure F)).toRingHom
  have hc : ι (algebraMap F _ W.c₄) ^ 3 ≠ ι (algebraMap F _ W.c₆) ^ 2 := by
    intro h
    have hrel := congrArg (fun x => ι (algebraMap F (AlgebraicClosure F) x)) W.c_relation
    simp only [map_mul, map_sub, map_pow, map_ofNat] at hrel
    rw [h, sub_self, mul_eq_zero] at hrel
    rcases hrel with h' | h'
    · norm_num at h'
    · exact hΔ (by simpa using h')
  obtain ⟨τ, μ, -, hCongr3, -⟩ := hMod _ _ hc
  obtain ⟨eg, hAtZero3, ζ, hbg, -, hζ, hact⟩ := hGalois F W p n s k κ ρ ι τ μ hΔ (by omega) hIter hκ hρ hCongr3
  have hCharPow : ζ ^ p = 1 := by
    apply ι.injective
    rw [map_pow, hζ, ← AddChar.map_nsmul_eq_pow, map_one ι]
    simp
  have : NeZero p := ⟨hp.ne_zero⟩
  have hζ1 : ζ ≠ 1 := by
    intro h
    have h' := hζ
    rw [h, map_one, ← AddChar.map_zero_eq_one (ZMod.stdAddChar (N := p))] at h'
    exact one_ne_zero (ZMod.injective_stdAddChar h').symm
  let S : AddSubgroup (Fin 2 → ZMod p) :=
    { carrier := {a | truncatedXSize v mappedPoly (e.symm (eg a)) = 1}
      add_mem' := fun {a b} ha hb => by
        simp only [Set.mem_ofPred_eq, map_add] at *
        rw [local_size_add_of_size_one v mappedPoly hL hWitness growthLabelNode _ _ hb, ha]
      zero_mem' := by simp [local_size_zero v mappedPoly growthLabelNode]
      neg_mem' := fun {a} ha => by
        simp only [Set.mem_ofPred_eq, map_neg] at *
        rw [local_size_neg v mappedPoly hL hWitness growthLabelNode, ha] }
  have hMemS : ∀ a, a ∈ S ↔ truncatedXSize v mappedPoly (e.symm (eg a)) = 1 := fun a => Iff.rfl
  obtain ⟨a₀, ha₀⟩ := hbg.2 (e ten_pow_eight_le_T) (by rw [← map_nsmul, hNsmulZero, map_zero])
  have haZeroNotMem : a₀ ∉ S := by
    rw [hMemS, ha₀, e.symm_apply_apply]
    exact hT0
  have hOff2 : ∀ (c : ZMod p) (a : Fin 2 → ZMod p), a ∈ S → c • a ∈ S := by
    intro c a ha
    obtain ⟨m, rfl⟩ := ZMod.natCast_zmod_surjective c
    rw [Nat.cast_smul_eq_nsmul]; exact S.nsmul_mem ha m
  have hfix : ∀ σ ∈ K.fixingSubgroup, (∀ y, v (σ y) = v y) → σ ζ = ζ := by
    intro σ hSigmaBase hσ
    obtain ⟨t, g, hSigmaZeta, hg, -⟩ := hact σ
    obtain ⟨f, hf⟩ := exists_add_hom_lift_of_torsion eg hbg.1 hbg.2 eg (galoisAction W σ)
    have hSAux : ∀ a, ∃ c : ZMod p, f a = c • a := by
      intro a
      have hpa : p • eg a = 0 := by
        rw [← map_nsmul]
        have : p • a = 0 := by funext i; simp
        rw [this, map_zero]
      obtain ⟨m, hm⟩ := AddSubgroup.mem_zmultiples_iff.mp (hMapIdentity σ hSigmaBase (eg a) hpa)
      refine ⟨(m : ZMod p), hbg.1 ?_⟩
      rw [hf, ← hm, Int.cast_smul_eq_zsmul, map_zsmul]
    obtain ⟨c, hc⟩ := scalar_of_preserves_lines f hSAux
    have hpPow : (c - 1) • a₀ ∈ S ∨ (c + 1) • a₀ ∈ S := by
      have heq : truncatedXSize v mappedPoly (e.symm (eg (f a₀))) =
          truncatedXSize v mappedPoly (e.symm (eg a₀)) := by
        rw [hf, hinv σ hσ]
      rcases size_add_or_sub_one_of_eq v mappedPoly hL hWitness growthLabelNode _ _ heq with h1 | h1
      · right
        rw [hMemS, add_smul, one_smul, ← hc, map_add, map_add]
        exact h1
      · left
        rw [hMemS, sub_smul, one_smul, ← hc, map_sub, map_sub]
        exact h1
    have hc1 : c = 1 ∨ c = -1 := by
      rcases hpPow with h | h
      · left
        by_contra h1
        apply haZeroNotMem
        have := hOff2 (c - 1)⁻¹ _ h
        rwa [smul_smul, inv_mul_cancel₀ (sub_ne_zero.mpr h1), one_smul] at this
      · right
        by_contra h1
        apply haZeroNotMem
        have h2 : c + 1 ≠ 0 := fun h3 => h1 (eq_neg_of_add_eq_zero_left h3)
        have := hOff2 (c + 1)⁻¹ _ h
        rwa [smul_smul, inv_mul_cancel₀ h2, one_smul] at this
    have hfg : ∀ a, f a = ![a 0, t * a 1] ᵥ* g.1 := by
      intro a
      apply hbg.1
      rw [hf, hg]
    have ht : c * c = t := by
      have h1 := wedge_scaled_vec_mul t ![1, 0] ![0, 1] g.1
      rw [← hfg, ← hfg, hc, hc, wedge_smul_smul, Matrix.SpecialLinearGroup.det_coe] at h1
      simpa [detPair] using h1
    have htLower : t = 1 := by
      rw [← ht]; rcases hc1 with h | h <;> simp [h]
    rw [hSigmaZeta, htLower, ZMod.val_one, pow_one]
  have h1 := hRam K hK ζ hCharPow hζ1 hfix
  have h6 : (1 : ℤ) ≤ finrank F K := by exact_mod_cast hdAux2
  have h7 : (1 : ℤ) ≤ finrank ℚ F := by exact_mod_cast hDetNe6
  nlinarith

end TorsionReduction
end ArithmeticResults
