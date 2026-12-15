/- Reading edition
Analyzes ordinary addition on base Witt coordinates to extract homogeneous Frobenius lifts
from derivatives and establish the univariate grid vanishing criterion.
-/

import P.Elimination.W.WittEliminationReductionFramework
import P.CoordinateModels.F.FrobeniusDescentForWittPolynomials
import P.CoordinateModels.D.DepthReductionViaFrobeniusEmbedding
import P.CoordinateModels.W.WittAdditionPullbackVariables
import P.CoordinateModels.W.WittTaylorOperatorsAndTranslation

section

open MvPolynomial Finsupp
noncomputable section
namespace ArithmeticCore.PolynomialElimination
open AuxiliaryTheory.CoordinateModels.WittPolynomials

namespace LowestLayerExtraction

variable {p : ℕ} [Fact p.Prime] {ι : Type} {dep : ι → ℕ} {K : Type} [Field K]

def ordinaryAdditionPullback : CoordPolynomial K dep →ₐ[K] MvPolynomial (CoordIndex dep) (CoordPolynomial K dep) := aeval fun v => C (X v) + X v

omit [Fact p.Prime] in
theorem ordinary_addition_coeff_zero (F : CoordPolynomial K dep) : (ordinaryAdditionPullback F).coeff 0 = F := by
  rw [← constantCoeff_eq]
  induction F using MvPolynomial.induction_on with
  | C k => simp [ordinaryAdditionPullback]
  | add f g hf hg => rw [map_add, map_add, hf, hg]
  | mul_X f v hf => rw [map_mul, map_mul, hf]; simp [ordinaryAdditionPullback]

theorem witt_addition_eq_ordinary_of_lowest {G : CoordPolynomial K dep} (hG : G ∈ supported K {v : CoordIndex dep | v.1.2 = 0}) :
    wittAdditionPullback p dep K G = ordinaryAdditionPullback G := by
  obtain ⟨G', rfl⟩ := (AlgHom.mem_range _).1
    (show G ∈ (rename ((↑) : {v : CoordIndex dep | v.1.2 = 0} → CoordIndex dep)).range by
        rwa [← supported_eq_range_rename])
  suffices e : (wittAdditionPullback p dep K).comp (rename Subtype.val) = ordinaryAdditionPullback.comp (rename Subtype.val) from
    DFunLike.congr_fun e G'
  refine algHom_ext fun v => ?_
  obtain ⟨v, hWitness⟩ := v
  have hv' : v.1.2 = 0 := hWitness
  have hu := AdditionPullback.witt_variable_coeff_of_lt (p := p) (K := K) v
  have hu' := AdditionPullback.witt_variable_coeff_of_lt (p := p) (K := CoordPolynomial K dep) v
  rw [hv'] at hu hu'
  rw [AlgHom.comp_apply, AlgHom.comp_apply, rename_X, AdditionPullback.additionPullback_X_eq_coeff_sum, hv',
      WittVector.add_coeff_zero,
    WittVector.map_coeff, hu, hu', ordinaryAdditionPullback, aeval_X]

omit [Fact p.Prime] in
theorem ordinary_addition_monomial_lead (β : WittMultiIndex dep) :
    (∀ j, (ordinaryAdditionPullback (monomial β (1 : K))).coeff j ≠ 0 → j ≤ β) ∧
        (ordinaryAdditionPullback (monomial β (1 : K))).coeff β = 1 := by
  classical
  have step : ∀ (γ : WittMultiIndex dep) (a : CoordIndex dep),
      ((∀ j, (ordinaryAdditionPullback (monomial γ (1 : K))).coeff j ≠ 0 → j ≤ γ) ∧
          (ordinaryAdditionPullback (monomial γ (1 : K))).coeff γ = 1) →
      ((∀ j, (ordinaryAdditionPullback (monomial (γ + single a 1) (1 : K))).coeff j ≠ 0 → j ≤ γ + single a 1) ∧
        (ordinaryAdditionPullback (monomial (γ + single a 1) (1 : K))).coeff (γ + single a 1) = 1) := by
    intro γ a ⟨hs, ht⟩
    have hc : ∀ j, (ordinaryAdditionPullback (monomial (γ + single a 1) (1 : K))).coeff j =
        (ordinaryAdditionPullback (monomial γ (1 : K))).coeff j * X a +
          if a ∈ j.support then (ordinaryAdditionPullback (monomial γ (1 : K))).coeff (j - single a 1) else 0 := by
      intro j
      rw [monomial_add_single, pow_one, map_mul, ordinaryAdditionPullback, aeval_X, ← ordinaryAdditionPullback, mul_add,
          AddMonoidAlgebra.coeff_add, Finsupp.add_apply, mul_comm,
        coeff_C_mul, mul_comm, coeff_mul_X']
    refine ⟨fun j hj => ?_, ?_⟩
    · rw [hc] at hj
      by_cases h1 : (ordinaryAdditionPullback (monomial γ (1 : K))).coeff j = 0
      · rw [h1, zero_mul, zero_add] at hj
        split_ifs at hj with ha
        · have := hs _ hj
          rw [tsub_le_iff_right] at this
          exact this
        · exact absurd rfl hj
      · exact (hs j h1).trans le_self_add
    · have hn : ¬ γ + single a 1 ≤ γ := fun h => by
        have := h a
        simp at this
      have ha : a ∈ (γ + single a 1).support := by simp
      rw [hc, add_tsub_cancel_right, by_contra fun h => hn (hs _ h), zero_mul, zero_add]
      simp only [ha, ite_true, ht]
  induction β using Finsupp.induction with
  | zero =>
    rw [monomial_zero', C_1, map_one]
    refine ⟨fun j hj => ?_, AddMonoidAlgebra.coeff_one_zero⟩
    rw [coeff_one] at hj
    split_ifs at hj with h
    · exact h ▸ le_rfl
    · exact absurd rfl hj
  | single_add a b f _ hb ih =>
    clear hb
    rw [add_comm]
    induction b with
    | zero => simpa using ih
    | succ b ihb =>
      rw [single_add, ← add_assoc]
      exact step _ a ihb

omit [Fact p.Prime] in
theorem coeff_mul_of_dvd_support {σ A : Type} [CommSemiring A] {q : ℕ} {β : σ →₀ ℕ} (hβ : ∀ v, β v < q)
    (P Q : MvPolynomial σ A) (hQ : ∀ k ∈ Q.support, ∀ v, q ∣ k v) : (P * Q).coeff β =
        P.coeff β * Q.coeff 0 := by
  classical
  rw [coeff_mul, Finset.sum_eq_single (β, 0)]
  · rintro ⟨j, k⟩ hjk hNonzero
    have hjk : j + k = β := by simpa using hjk
    by_cases hk : k = 0
    · subst hk
      exact absurd (by simpa using hjk) hNonzero
    by_cases hc : Q.coeff k = 0
    · rw [hc, mul_zero]
    obtain ⟨v, hWitness⟩ := Finsupp.ne_iff.1 hk
    have h1 := Nat.le_of_dvd (Nat.pos_of_ne_zero hWitness) (hQ k (MvPolynomial.mem_support_iff.2 hc) v)
    have h2 : k v ≤ β v := by rw [← hjk]; simp
    exact absurd (hβ v) (by omega)
  · intro h
    simp at h

theorem pow_dvd_addition_monomial_support [CharP K p] (i : ℕ) (b : WittMultiIndex dep) (c : K) {k : WittMultiIndex dep}
    (hk : k ∈ (ordinaryAdditionPullback (monomial (PolynomialElimination.up id (fun _ => p ^ i) b) c)).support)
    (v : CoordIndex dep) :
    p ^ i ∣ k v := by
  let φK : CoordPolynomial K dep →ₐ[K] CoordPolynomial K dep := aeval fun v => X v ^ p ^ i
  let coordEndomorphism : MvPolynomial (CoordIndex dep) (CoordPolynomial K dep) →ₐ[CoordPolynomial K dep] MvPolynomial (CoordIndex dep) (CoordPolynomial K dep) :=
    aeval fun v => X v ^ p ^ i
  let χ : CoordPolynomial K dep →ₐ[K] MvPolynomial (CoordIndex dep) (CoordPolynomial K dep) := aeval fun v => C (X v ^ p ^ i) + X v
  have hK : monomial (PolynomialElimination.up id (fun _ => p ^ i) b) c = φK (monomial b c) :=
    (PolynomialElimination.map_monomial_of_map_X_pow (f := id) (fun v => aeval_X _ _) b c).symm
  have hc : ordinaryAdditionPullback.comp φK = (coordEndomorphism.restrictScalars K).comp χ := by
    refine algHom_ext fun v => ?_
    simp only [AlgHom.comp_apply, AlgHom.restrictScalars_apply, φK, coordEndomorphism, χ, aeval_X, map_pow,
        ordinaryAdditionPullback, map_add,
      aeval_C, algebraMap_eq]
    rw [add_pow_char_pow, ← map_pow]
  rw [hK, ← AlgHom.comp_apply, hc, AlgHom.comp_apply, AlgHom.restrictScalars_apply] at hk
  obtain ⟨a, -, rfl⟩ := PolynomialElimination.exists_up_of_mem_map_support (f := id) (e := fun _ => p ^ i) (φ := coordEndomorphism)
    (fun v => aeval_X _ _) hk
  rw [show v = id v from rfl, PolynomialElimination.up_apply_image Function.injective_id]
  exact dvd_mul_right _ _

def indexMod (q : ℕ) (a : WittMultiIndex dep) : WittMultiIndex dep := a.mapRange (· % q) (Nat.zero_mod q)

omit [Fact p.Prime] in
theorem index_mod_le (q : ℕ) (a : WittMultiIndex dep) : indexMod q a ≤ a := fun v => by
  simp only [indexMod, mapRange_apply]
  exact Nat.mod_le _ _

theorem addition_coeff_mod_pow [Finite ι] [CharP K p] {m : ℕ} {β : WittMultiIndex dep} (hβ : ∀ v, β v < p ^ m)
    (a : WittMultiIndex dep) (c : K) :
    (ordinaryAdditionPullback (monomial a c)).coeff β =
      (ordinaryAdditionPullback (monomial (indexMod (p ^ m) a) (1 : K))).coeff β * monomial
          (a - indexMod (p ^ m) a) c := by
  obtain ⟨b, hb⟩ := PolynomialElimination.exists_up_of_ne_zero (f := id) (e := fun _ => p ^ m)
      (b := a - indexMod (p ^ m) a)
    Function.injective_id (fun w hw => absurd ⟨w, rfl⟩ hw) fun v => by
      simp only [id, tsub_apply, indexMod, mapRange_apply]
      exact Nat.dvd_sub_mod _
  have hm : monomial a c = monomial (indexMod (p ^ m) a) (1 : K) * monomial
      (a - indexMod (p ^ m) a) c := by
    rw [monomial_mul_monomial, add_tsub_cancel_of_le (index_mod_le _ a), one_mul]
  rw [hm, map_mul, ← hb, coeff_mul_of_dvd_support hβ _ _ fun k hk v =>
      pow_dvd_addition_monomial_support m b c hk v,
    ordinary_addition_coeff_zero]

end LowestLayerExtraction

open LowestLayerExtraction in
theorem homogeneousLiftFromLevelZero : BaseHomogeneousLiftExtraction := by
  classical
  intro p _ K _ _ r m G γ hG hs hγ
  have hPPowPos : 0 < p ^ m := pow_pos (Fact.out : p.Prime).pos m
  have hOffZeroLevelVanish : ∀ a ∈ G.support, ∀ w : CoordIndex (constantDepth r (m + 1)), w.1.2 ≠ 0 → a w = 0 := fun a ha w hw =>
    by_contra fun h => hw (mem_supported.1 hs
        (Finset.mem_coe.2 ((mem_vars_iff_mem_support w).2 ⟨a, ha, Finsupp.mem_support_iff.2 h⟩)))
  obtain ⟨β, hBetaMemImage, hBetaMaximal⟩ := Finset.exists_maximal ((support_nonempty.2 hG).image (indexMod (p ^ m)))
  obtain ⟨a₀, ha₀, hImageAZeroEqBeta⟩ := Finset.mem_image.1 hBetaMemImage
  have hBetaLtPow : ∀ v, β v < p ^ m := fun v => by
    rw [← hImageAZeroEqBeta]
    simp only [indexMod, mapRange_apply]
    exact Nat.mod_lt _ hPPowPos
  have hBetaLePreimage : ∀ {a}, indexMod (p ^ m) a = β → β ≤ a := fun h => h ▸ index_mod_le _ _
  set H := ∑ a ∈ G.support.filter (fun a => indexMod (p ^ m) a = β),
      monomial (a - β) (G.coeff a) with hHDef
  have hD : D p K β G = H := by
    rw [diff_eq_coeff_addition_pullback, witt_addition_eq_ordinary_of_lowest hs]
    conv_lhs => rw [G.as_sum]
    rw [map_sum, coeff_sum, hHDef, Finset.sum_filter]
    refine Finset.sum_congr rfl fun a ha => ?_
    rw [addition_coeff_mod_pow hBetaLtPow]
    split_ifs with h
    · rw [h, (ordinary_addition_monomial_lead β).2, one_mul]
    · rw [by_contra fun h' => h ((hBetaMaximal (Finset.mem_image_of_mem _ ha)
          ((ordinary_addition_monomial_lead _).1 β h')).antisymm
        ((ordinary_addition_monomial_lead _).1 β h')), zero_mul]
  have hHs : ∀ b ∈ H.support, ∃ a ∈ G.support, indexMod (p ^ m) a = β ∧ b = a - β := fun b hb => by
    obtain ⟨a, ha, hb'⟩ := Finset.mem_biUnion.1 (support_sum hb)
    exact ⟨a, (Finset.mem_filter.1 ha).1, (Finset.mem_filter.1 ha).2,
      Finset.mem_singleton.1 (support_monomial_subset hb')⟩
  have hHNeZero : H ≠ 0 := by
    have hc : H.coeff (a₀ - β) = G.coeff a₀ := by
      rw [hHDef, coeff_sum, Finset.sum_eq_single a₀]
      · exact (coeff_monomial _ _ _).trans (ite_eq_left rfl)
      · intro a ha hNonzero
        refine (coeff_monomial _ _ _).trans (ite_eq_right fun he => hNonzero ?_)
        rw [← tsub_add_cancel_of_le (hBetaLePreimage (Finset.mem_filter.1 ha).2), he,
            tsub_add_cancel_of_le (hBetaLePreimage hImageAZeroEqBeta)]
      · exact fun h => absurd (Finset.mem_filter.2 ⟨ha₀, hImageAZeroEqBeta⟩) h
    exact fun h => MvPolynomial.mem_support_iff.1 ha₀ (by rw [← hc, h]; simp)
  have h0 : ∀ l, 1 ≤ constantDepth r (m + 1) l := fun _ => Nat.le_add_left 1 m
  have hFrobeniusLiftX : ∀ l, wittFrobeniusSubstitution p (constantDepth r (m + 1)) K (X l) =
      X (PolynomialElimination.map_const_bot h0 l) ^ (fun l => p ^ (constantDepth r (m + 1) l - 1)) l := fun l => by
    rw [wittFrobeniusSubstitution, aeval_X, ← PolynomialElimination.witt_variable_coeff_of_lt (p := p) (PolynomialElimination.map_const_bot h0 l)]
    rfl
  obtain ⟨h, hh, hsupp⟩ := PolynomialElimination.exists_preimage_of_support_in_range hFrobeniusLiftX (R := H) fun b hb => by
    obtain ⟨a, ha, hLe4, rfl⟩ := hHs b hb
    refine PolynomialElimination.exists_up_of_ne_zero (fun l l' hl =>
        congrArg (fun w : CoordIndex (constantDepth r (m + 1)) => w.1.1) hl)
      (fun w hw => ?_) fun l => ?_
    · have hw0 : w.1.2 ≠ 0 := fun h => hw ⟨w.1.1, Subtype.ext (Prod.ext rfl h.symm)⟩
      rw [tsub_apply, hOffZeroLevelVanish a ha w hw0, zero_tsub]
    · rw [tsub_apply, ← hLe4]
      simp only [constantDepth, Nat.add_sub_cancel, indexMod, mapRange_apply]
      exact Nat.dvd_sub_mod _
  have hIndexWeightEq : ∀ b ∈ H.support, indexWeight p 1 b = γ - indexWeight p 1 β := fun b hb => by
    obtain ⟨a, ha, hLe4, rfl⟩ := hHs b hb
    have e : indexWeight p 1 a = indexWeight p 1 (a - β) + indexWeight p 1 β := by
      conv_lhs => rw [← tsub_add_cancel_of_le (hBetaLePreimage hLe4)]
      exact map_add _ _ _
    have := mem_exactWeight_iff.1 hγ a ha
    linarith
  have hSupportWeight : ∀ a ∈ h.support, (Finsupp.weight (1 : Fin r → ℕ) a : ℝ) = γ - indexWeight p 1 β :=
      fun a ha => by
    rw [← PolynomialElimination.indexWeight_up_base (p := p) h0]
    exact hIndexWeightEq _ (hsupp a ha)
  have hNonzero : h ≠ 0 := by
    rintro rfl
    exact hHNeZero (by rw [← hh, map_zero])
  obtain ⟨a₁, ha₁⟩ := support_nonempty.2 hNonzero
  refine ⟨β, h, Finsupp.weight (1 : Fin r → ℕ) a₁, ?_, hNonzero, fun b hb => ?_, ?_, hh.trans hD.symm⟩
  ·
    have hBetaSupportLevelZero : ∀ v ∈ β.support, v.1.2 = 0 := fun v hWitness => by_contra fun h =>
      Finsupp.mem_support_iff.1 hWitness (Nat.eq_zero_of_le_zero
          ((hBetaLePreimage hImageAZeroEqBeta v).trans (hOffZeroLevelVanish a₀ ha₀ v h).le))
    have hBetaTermLeOne : ∀ v ∈ β.support, (β v : ℝ) * ((1 : Fin r → ℝ) v.1.1 * coordWeight p v) ≤ 1 := fun v hWitness => by
      have hp : (0 : ℝ) < p := Nat.cast_pos.2 (Fact.out : p.Prime).pos
      have hle : (β v : ℝ) * p ≤ (p : ℝ) ^ (m + 1) := by
        rw [pow_succ]
        exact_mod_cast Nat.mul_le_mul_right p (hBetaLtPow v).le
      simp only [Pi.one_apply, one_mul, coordWeight, hBetaSupportLevelZero v hWitness, zero_add, pow_one, constantDepth]
      rw [← mul_div_assoc, div_le_one (by positivity)]
      exact hle
    have hcard : β.support.card ≤ r := by
      refine (Finset.card_le_card_of_injOn (fun v => v.1.1) (t := Finset.univ)
          (fun _ _ => Finset.mem_coe.2
        (Finset.mem_univ _)) fun v hWitness v' hv' he => Subtype.ext (Prod.ext he ?_)).trans (by simp)
      rw [hBetaSupportLevelZero v (Finset.mem_coe.1 hWitness), hBetaSupportLevelZero v' (Finset.mem_coe.1 hv')]
    calc indexWeight p 1 β = ∑ v ∈ β.support, (β v : ℝ) * ((1 : Fin r → ℝ) v.1.1 * coordWeight p v) := by
          rw [indexWeight, Finsupp.weight_apply, Finsupp.sum]
          exact Finset.sum_congr rfl fun v _ => nsmul_eq_mul _ _
      _ ≤ ∑ _v ∈ β.support, (1 : ℝ) := Finset.sum_le_sum hBetaTermLeOne
      _ ≤ r := by
          rw [Finset.sum_const, nsmul_eq_mul, mul_one]
          exact_mod_cast hcard
  · exact_mod_cast (hSupportWeight b (MvPolynomial.mem_support_iff.2 hb)).trans (hSupportWeight a₁ ha₁).symm
  · rw [hSupportWeight a₁ ha₁]
    linarith [PolynomialElimination.unit_index_weight_nonneg (p := p) β]

end ArithmeticCore.PolynomialElimination

end

end

section

open MvPolynomial Finsupp
noncomputable section
namespace ArithmeticCore.PolynomialElimination
open AuxiliaryTheory.CoordinateModels.WittPolynomials

private def zeroWittCoord (m : ℕ) : CoordIndex (constantDepth 1 (m + 1)) := ⟨(0, 0), Nat.succ_pos m⟩

private theorem eq_lowest_coord_of_level_zero {m : ℕ} {v : CoordIndex (constantDepth 1 (m + 1))} (h : v.1.2 = 0) : v = zeroWittCoord m := by
  obtain ⟨⟨l, j⟩, hWitness⟩ := v
  simp only at h
  subst h
  obtain rfl : l = 0 := Subsingleton.elim _ _
  rfl

private theorem coeff_aeval_lowest_coord {K : Type} [Field K] (m : ℕ) (g : Polynomial K) (k : ℕ) :
    (Polynomial.aeval (X (zeroWittCoord m) : CoordPolynomial K (constantDepth 1 (m + 1))) g).coeff (single (zeroWittCoord m) k) =
        g.coeff k := by
  induction g using Polynomial.induction_on' with
  | add f g hf hg =>
    simp only [map_add, AddMonoidAlgebra.coeff_add, Pi.add_apply, Finsupp.coe_add, hf, hg,
        Polynomial.coeff_add]
  | monomial n a =>
    rw [Polynomial.aeval_monomial, algebraMap_eq, X_pow_eq_monomial, C_mul_monomial, coeff_monomial,
      Polynomial.coeff_monomial, mul_one]
    exact if_congr (Finsupp.single_injective _).eq_iff rfl rfl

private theorem index_weight_single_lowest (p : ℕ) [Fact p.Prime] (m k : ℕ) :
    indexWeight p 1 (single (zeroWittCoord m) k) = k / (p : ℝ) ^ m := by
  have hp : (p : ℝ) ≠ 0 := Nat.cast_ne_zero.2 (Fact.out : p.Prime).ne_zero
  rw [indexWeight, weight_single, coordWeight, nsmul_eq_mul, Pi.one_apply, one_mul]
  simp only [zeroWittCoord, constantDepth, zero_add, pow_succ]
  field_simp

theorem oneSlotGridVanishing : BaseUnivariateGridVanishing := by
  intro p _ K _ _ m B θ R hB hθ hR hIndexWeightEq hind
  set v0 := zeroWittCoord m
  set f : Polynomial K := MvPolynomial.aeval (fun _ => Polynomial.X) R with hfDef
  have hAevalEqR : Polynomial.aeval (X v0 : CoordPolynomial K (constantDepth 1 (m + 1))) f = R := by
    have := hom_congr_vars (f₁ := ((Polynomial.aeval (X v0 : CoordPolynomial K (constantDepth 1 (m + 1)))).comp
      (MvPolynomial.aeval fun _ => Polynomial.X) :
          CoordPolynomial K (constantDepth 1 (m + 1)) →ₐ[K] CoordPolynomial K (constantDepth 1 (m + 1))).toRingHom)
      (f₂ := RingHom.id _) (p₁ := R) (p₂ := R) (by ext; simp) (fun i hi _ => ?_) rfl
    · simpa [hfDef] using this
    · have hi' : i.1.2 = 0 := (mem_supported.1 hR) hi
      rw [eq_lowest_coord_of_level_zero hi']
      simp [v0]
  by_contra hNonzero
  have hf : f ≠ 0 := fun h => hNonzero (by rw [← hAevalEqR, h, map_zero])
  have hp : (p : ℝ) ≠ 0 := Nat.cast_ne_zero.2 (Fact.out : p.Prime).ne_zero
  have hq : (0 : ℝ) < (p : ℝ) ^ m := by positivity
  have hDegreeBound : (f.natDegree : ℝ) ≤ (p : ℝ) ^ m * (B * θ) := by
    have hmem : single v0 f.natDegree ∈ R.support := by
      rw [MvPolynomial.mem_support_iff, ← hAevalEqR, coeff_aeval_lowest_coord]
      exact Polynomial.leadingCoeff_ne_zero.2 hf
    have := ((mem_restrictSupport_iff _).1 hIndexWeightEq) hmem
    rw [Set.mem_ofPred_eq, index_weight_single_lowest, div_le_iff₀ hq] at this
    linarith
  set k : ℕ := ⌊(p : ℝ) ^ m * θ⌋₊ + 1 with hk2
  have hk : (p : ℝ) ^ m * θ < k := by rw [hk2, Nat.cast_add_one]; exact Nat.lt_floor_add_one _
  have hdvd : ∀ i : Fin (B + 1), (Polynomial.X - Polynomial.C ((i : ℕ) : K)) ^ k ∣ f := by
    intro i
    have hi := hind (fun _ => ((i : ℕ) : ℤ)) fun _ =>
        ⟨by positivity, by exact_mod_cast Nat.lt_succ_iff.1 i.2⟩
    rw [translatedWeightAbove, Submodule.mem_comap] at hi
    have hEvalR : translateWitt _ K (integerWittPoint p K fun _ => ((i : ℕ) : ℤ)) R =
        Polynomial.aeval (X v0 : CoordPolynomial K (constantDepth 1 (m + 1))) (Polynomial.taylor ((i : ℕ) : K) f) := by
      rw [← hAevalEqR, ← Polynomial.aeval_algHom_apply, Polynomial.taylor_apply, Polynomial.aeval_comp]
      refine congrArg (Polynomial.aeval · f) ?_
      have hc : (integerWittPoint p K (fun _ : Fin 1 => ((i : ℕ) : ℤ)) 0).coeff 0 = ((i : ℕ) : K) := by
        rw [integerWittPoint]
        exact (map_intCast (WittVector.constantCoeff (p := p) (R := K)) _).trans (by push_cast; rfl)
      rw [translateWitt, ev, aeval_X]
      change ((CoordinateFamily.map (C : K →+* CoordPolynomial K (constantDepth 1 (m + 1))) (integerWittPoint p K fun _ => ((i : ℕ) : ℤ)) +
        wittVariables p (constantDepth 1 (m + 1)) K : CoordinateFamily p (Fin 1) (CoordPolynomial K (constantDepth 1 (m + 1)))) 0).coeff 0 = _
      rw [Pi.add_apply, WittVector.add_coeff_zero, CoordinateFamily.map, WittVector.map_coeff, hc,
          Polynomial.aeval_add,
        Polynomial.aeval_X, Polynomial.aeval_C, algebraMap_eq,
        add_comm (C ((i : ℕ) : K))]
      rfl
    rw [AlgHom.toLinearMap_apply, hEvalR] at hi
    have hT : Polynomial.taylor ((i : ℕ) : K) f ≠ 0 := mt (Polynomial.taylor_eq_zero _ _).1 hf
    have hMultiplicityLower : k ≤ f.rootMultiplicity ((i : ℕ) : K) := by
      rw [Polynomial.rootMultiplicity_eq_natTrailingDegree, ← Polynomial.taylor_apply]
      have hmem : single v0 (Polynomial.taylor ((i : ℕ) : K) f).natTrailingDegree ∈
          (Polynomial.aeval (X v0 : CoordPolynomial K (constantDepth 1 (m + 1)))
              (Polynomial.taylor ((i : ℕ) : K) f)).support := by
        rw [MvPolynomial.mem_support_iff, coeff_aeval_lowest_coord]
        exact mt Polynomial.trailingCoeff_eq_zero.1 hT
      have := ((mem_restrictSupport_iff _).1 hi) hmem
      rw [Set.mem_ofPred_eq, index_weight_single_lowest, lt_div_iff₀ hq] at this
      exact Nat.succ_le_of_lt ((Nat.floor_lt (by positivity)).2 (by linarith))
    exact (pow_dvd_pow _ hMultiplicityLower).trans (Polynomial.pow_rootMultiplicity_dvd f _)
  have hProdDvd : ∏ i : Fin (B + 1), (Polynomial.X - Polynomial.C ((i : ℕ) : K)) ^ k ∣ f := by
    refine Fintype.prod_dvd_of_coprime (fun a b hab => ?_) hdvd
    refine IsCoprime.pow (Polynomial.pairwise_coprime_X_sub_C
        (s := fun i : Fin (B + 1) => ((i : ℕ) : K))
      (fun a b h => ?_) hab)
    have := (CharP.natCast_eq_natCast K p).1 h
    exact Fin.ext (Nat.ModEq.eq_of_lt_of_lt this (by omega) (by omega))
  have hle := Polynomial.natDegree_le_of_dvd hProdDvd hf
  rw [Polynomial.natDegree_prod_of_monic _ _ fun i _ => (Polynomial.monic_X_sub_C _).pow k] at hle
  simp only [Polynomial.natDegree_pow, Polynomial.natDegree_X_sub_C, mul_one, Finset.sum_const,
    Finset.card_univ, Fintype.card_fin, smul_eq_mul] at hle
  have hle' : ((B + 1 : ℕ) : ℝ) * k ≤ f.natDegree := by exact_mod_cast hle
  have hPowMulThetaNonneg : 0 ≤ (p : ℝ) ^ m * θ := by positivity
  push_cast at hle'
  nlinarith

end ArithmeticCore.PolynomialElimination

end

end
