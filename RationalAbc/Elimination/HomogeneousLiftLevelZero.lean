import RationalAbc.Certificates.Lift
import RationalAbc.Certificates.Ideal
import Mathlib

/-!
# Homogeneous lift of a polynomial supported at level zero

Project 11, P.M26972. Original mathematics: Alpöge–Anonymous–Claude.
On level-zero variables Witt expansion is ordinary translation. Choose a
maximal residue exponent modulo p^m. Its coefficient derivative isolates
a nonzero block whose exponents are divisible by p^m. Recover the
ordinary homogeneous form using the existing lift and exponent-image
lemmas. The derivative budget is at most the number of slots.
-/

open MvPolynomial Finsupp
open RationalAbcReading.WeightedCount RationalAbcReading.WeightedCount.Support
open RationalAbcReading.Auxiliary RationalAbcReading.Certificates
noncomputable section
namespace RationalAbcReading.Elimination

-- Project 11 · P.M00775 · lines 64–68
def HomogeneousLiftFromLevelZero : Prop :=
  ∀ (p : ℕ) [Fact p.Prime] (K : Type) [Field K] [CharP K p] (r m : ℕ) (G : WittCoordinatePolynomial K (constantDepth r (m + 1))) (γ : ℝ), G ≠ 0 →
    G ∈ MvPolynomial.supported K {v | v.1.2 = 0} → G ∈ exactWeight p _ K 1 γ →
    ∃ (I : WittMultiIndex (constantDepth r (m + 1))) (h : MvPolynomial (Fin r) K) (δ : ℕ), indexWeight p 1 I ≤ r ∧ h ≠ 0 ∧ h.IsHomogeneous δ ∧
      (δ : ℝ) ≤ γ ∧ liftForm p _ K h = wittDerivative p K I G

namespace OrdinaryShift

variable {p : ℕ} [Fact p.Prime] {ι : Type} {dep : ι → ℕ} {K : Type} [Field K]

-- Project 11 · P.M26972 · line 16 · adapted
def ordinaryShift : WittCoordinatePolynomial K dep →ₐ[K] MvPolynomial (WittCoordIdx dep) (WittCoordinatePolynomial K dep) := aeval fun v => C (X v) + X v

omit [Fact p.Prime] in
-- Project 11 · P.M26972 · line 19 · adapted
theorem constant_coeff_shift (F : WittCoordinatePolynomial K dep) : (ordinaryShift F).coeff 0 = F := by
  rw [← constantCoeff_eq]
  induction F using MvPolynomial.induction_on with
  | C k => simp [ordinaryShift]
  | add f g hf hg => rw [map_add, map_add, hf, hg]
  | mul_X f v hf => rw [map_mul, map_mul, hf]; simp [ordinaryShift]

-- Project 11 · P.M26972 · line 26 · adapted
theorem expand_eq_shift_of_levelZero {G : WittCoordinatePolynomial K dep} (hG : G ∈ MvPolynomial.supported K {v : WittCoordIdx dep | v.1.2 = 0}) :
    expandAtSum p dep K G = ordinaryShift G := by
  obtain ⟨G', rfl⟩ := (AlgHom.mem_range _).1
    (show G ∈ (rename ((↑) : {v : WittCoordIdx dep | v.1.2 = 0} → WittCoordIdx dep)).range by rwa [← supported_eq_range_rename])
  suffices e : (expandAtSum p dep K).comp (rename Subtype.val) = ordinaryShift.comp (rename Subtype.val) from
    DFunLike.congr_fun e G'
  refine algHom_ext fun v => ?_
  obtain ⟨v, hv⟩ := v
  have hv' : v.1.2 = 0 := hv
  have hu := Coord.coeff_index (p := p) (K := K) v
  have hu' := Coord.coeff_index (p := p) (K := WittCoordinatePolynomial K dep) v
  rw [hv'] at hu hu'
  rw [AlgHom.comp_apply, AlgHom.comp_apply, rename_X, Auxiliary.expand_X, hv', WittVector.add_coeff_zero,
    WittVector.map_coeff, hu, hu', ordinaryShift, aeval_X]

omit [Fact p.Prime] in
-- Project 11 · P.M26972 · line 42 · adapted
theorem shift_monomial_triangular (β : WittMultiIndex dep) :
    (∀ j, (ordinaryShift (monomial β (1 : K))).coeff j ≠ 0 → j ≤ β) ∧ (ordinaryShift (monomial β (1 : K))).coeff β = 1 := by
  classical
  have step : ∀ (γ : WittMultiIndex dep) (a : WittCoordIdx dep),
      ((∀ j, (ordinaryShift (monomial γ (1 : K))).coeff j ≠ 0 → j ≤ γ) ∧ (ordinaryShift (monomial γ (1 : K))).coeff γ = 1) →
      ((∀ j, (ordinaryShift (monomial (γ + single a 1) (1 : K))).coeff j ≠ 0 → j ≤ γ + single a 1) ∧
        (ordinaryShift (monomial (γ + single a 1) (1 : K))).coeff (γ + single a 1) = 1) := by
    intro γ a ⟨hs, ht⟩
    have hc : ∀ j, (ordinaryShift (monomial (γ + single a 1) (1 : K))).coeff j =
        (ordinaryShift (monomial γ (1 : K))).coeff j * X a +
          if a ∈ j.support then (ordinaryShift (monomial γ (1 : K))).coeff (j - single a 1) else 0 := by
      intro j
      rw [monomial_add_single, pow_one, map_mul, ordinaryShift, aeval_X, ← ordinaryShift, mul_add, AddMonoidAlgebra.coeff_add, Finsupp.add_apply, mul_comm,
        coeff_C_mul, mul_comm, coeff_mul_X']
    refine ⟨fun j hj => ?_, ?_⟩
    · rw [hc] at hj
      by_cases h1 : (ordinaryShift (monomial γ (1 : K))).coeff j = 0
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
-- Project 11 · P.M26972 · line 90 · adapted
theorem coeff_mul_divisible_exponents {σ A : Type} [CommSemiring A] {q : ℕ} {β : σ →₀ ℕ} (hβ : ∀ v, β v < q)
    (P Q : MvPolynomial σ A) (hQ : ∀ k ∈ Q.support, ∀ v, q ∣ k v) : (P * Q).coeff β = P.coeff β * Q.coeff 0 := by
  classical
  rw [coeff_mul, Finset.sum_eq_single (β, 0)]
  · rintro ⟨j, k⟩ hjk hNe
    have hjk : j + k = β := by simpa using hjk
    by_cases hk : k = 0
    · subst hk
      exact absurd (by simpa using hjk) hNe
    by_cases hc : Q.coeff k = 0
    · rw [hc, mul_zero]
    obtain ⟨v, hv⟩ := Finsupp.ne_iff.1 hk
    have h1 := Nat.le_of_dvd (Nat.pos_of_ne_zero hv) (hQ k (MvPolynomial.mem_support_iff.2 hc) v)
    have h2 : k v ≤ β v := by rw [← hjk]; simp
    exact absurd (hβ v) (by omega)
  · intro h
    simp at h

-- Project 11 · P.M26972 · line 108 · adapted
theorem shift_power_support_divisible [CharP K p] (i : ℕ) (b : WittMultiIndex dep) (c : K) {k : WittMultiIndex dep}
    (hk : k ∈ (ordinaryShift (monomial (raiseIndex id (fun _ => p ^ i) b) c)).support) (v : WittCoordIdx dep) :
    p ^ i ∣ k v := by
  let φK : WittCoordinatePolynomial K dep →ₐ[K] WittCoordinatePolynomial K dep := aeval fun v => X v ^ p ^ i
  let outerPower : MvPolynomial (WittCoordIdx dep) (WittCoordinatePolynomial K dep) →ₐ[WittCoordinatePolynomial K dep] MvPolynomial (WittCoordIdx dep) (WittCoordinatePolynomial K dep) :=
    aeval fun v => X v ^ p ^ i
  let χ : WittCoordinatePolynomial K dep →ₐ[K] MvPolynomial (WittCoordIdx dep) (WittCoordinatePolynomial K dep) := aeval fun v => C (X v ^ p ^ i) + X v
  have hK : monomial (raiseIndex id (fun _ => p ^ i) b) c = φK (monomial b c) :=
    (Certificates.map_monomial (f := id) (fun v => aeval_X _ _) b c).symm
  have hc : ordinaryShift.comp φK = (outerPower.restrictScalars K).comp χ := by
    refine algHom_ext fun v => ?_
    simp only [AlgHom.comp_apply, AlgHom.restrictScalars_apply, φK, outerPower, χ, aeval_X, map_pow, ordinaryShift, map_add,
      aeval_C, algebraMap_eq]
    rw [add_pow_char_pow, ← map_pow]
  rw [hK, ← AlgHom.comp_apply, hc, AlgHom.comp_apply, AlgHom.restrictScalars_apply] at hk
  obtain ⟨a, -, rfl⟩ := Certificates.support_image (f := id) (e := fun _ => p ^ i) (φ := outerPower)
    (fun v => aeval_X _ _) hk
  rw [show v = id v from rfl, raiseIndex_apply Function.injective_id]
  exact dvd_mul_right _ _

-- Project 11 · P.M26972 · line 128 · adapted
def residueIndex (q : ℕ) (a : WittMultiIndex dep) : WittMultiIndex dep := a.mapRange (· % q) (Nat.zero_mod q)

omit [Fact p.Prime] in
-- Project 11 · P.M26972 · line 131 · adapted
theorem residueIndex_le (q : ℕ) (a : WittMultiIndex dep) : residueIndex q a ≤ a := fun v => by
  simp only [residueIndex, mapRange_apply]
  exact Nat.mod_le _ _

-- Project 11 · P.M26972 · line 135 · adapted
theorem coeff_shift_residue [Finite ι] [CharP K p] {m : ℕ} {β : WittMultiIndex dep} (hβ : ∀ v, β v < p ^ m)
    (a : WittMultiIndex dep) (c : K) :
    (ordinaryShift (monomial a c)).coeff β =
      (ordinaryShift (monomial (residueIndex (p ^ m) a) (1 : K))).coeff β * monomial (a - residueIndex (p ^ m) a) c := by
  obtain ⟨b, hb⟩ := exists_raiseIndex (f := id) (e := fun _ => p ^ m) (b := a - residueIndex (p ^ m) a)
    Function.injective_id (fun w hw => absurd ⟨w, rfl⟩ hw) fun v => by
      simp only [id, tsub_apply, residueIndex, mapRange_apply]
      exact Nat.dvd_sub_mod _
  have hm : monomial a c = monomial (residueIndex (p ^ m) a) (1 : K) * monomial (a - residueIndex (p ^ m) a) c := by
    rw [monomial_mul_monomial, add_tsub_cancel_of_le (residueIndex_le _ a), one_mul]
  rw [hm, map_mul, ← hb, coeff_mul_divisible_exponents hβ _ _ fun k hk v => shift_power_support_divisible m b c hk v,
    constant_coeff_shift]

end OrdinaryShift

open OrdinaryShift in
-- Project 11 · P.M26972 · line 151 · adapted
theorem homogeneous_lift_from_level_zero : HomogeneousLiftFromLevelZero := by
  classical
  intro p _ K _ _ r m G γ hG hs hγ
  have hqPos : 0 < p ^ m := pow_pos (Fact.out : p.Prime).pos m
  have hLevelZero : ∀ a ∈ G.support, ∀ w : WittCoordIdx (constantDepth r (m + 1)), w.1.2 ≠ 0 → a w = 0 := fun a ha w hw =>
    by_contra fun h => hw (mem_supported.1 hs (Finset.mem_coe.2 ((mem_vars_iff_mem_support w).2 ⟨a, ha, Finsupp.mem_support_iff.2 h⟩)))
  obtain ⟨β, hβMem, hβMax⟩ := Finset.exists_maximal ((support_nonempty.2 hG).image (residueIndex (p ^ m)))
  obtain ⟨a₀, ha₀, ha₀Residue⟩ := Finset.mem_image.1 hβMem
  have hβSmall : ∀ v, β v < p ^ m := fun v => by
    rw [← ha₀Residue]
    simp only [residueIndex, mapRange_apply]
    exact Nat.mod_lt _ hqPos
  have hβLe : ∀ {a}, residueIndex (p ^ m) a = β → β ≤ a := fun h => h ▸ residueIndex_le _ _
  set H := ∑ a ∈ G.support.filter (fun a => residueIndex (p ^ m) a = β), monomial (a - β) (G.coeff a) with hHdef
  have hD : wittDerivative p K β G = H := by
    rw [wittDerivative_eq_coeff, expand_eq_shift_of_levelZero hs]
    conv_lhs => rw [G.as_sum]
    rw [map_sum, coeff_sum, hHdef, Finset.sum_filter]
    refine Finset.sum_congr rfl fun a ha => ?_
    rw [coeff_shift_residue hβSmall]
    split_ifs with h
    · rw [h, (shift_monomial_triangular β).2, one_mul]
    · rw [by_contra fun h' => h ((hβMax (Finset.mem_image_of_mem _ ha) ((shift_monomial_triangular _).1 β h')).antisymm
        ((shift_monomial_triangular _).1 β h')), zero_mul]
  have hHs : ∀ b ∈ H.support, ∃ a ∈ G.support, residueIndex (p ^ m) a = β ∧ b = a - β := fun b hb => by
    obtain ⟨a, ha, hb'⟩ := Finset.mem_biUnion.1 (support_sum hb)
    exact ⟨a, (Finset.mem_filter.1 ha).1, (Finset.mem_filter.1 ha).2,
      Finset.mem_singleton.1 (support_monomial_subset hb')⟩
  have hHne : H ≠ 0 := by
    have hc : H.coeff (a₀ - β) = G.coeff a₀ := by
      rw [hHdef, coeff_sum, Finset.sum_eq_single a₀]
      · exact (coeff_monomial _ _ _).trans (ite_eq_left rfl)
      · intro a ha hNe
        refine (coeff_monomial _ _ _).trans (ite_eq_right fun he => hNe ?_)
        rw [← tsub_add_cancel_of_le (hβLe (Finset.mem_filter.1 ha).2), he, tsub_add_cancel_of_le (hβLe ha₀Residue)]
      · exact fun h => absurd (Finset.mem_filter.2 ⟨ha₀, ha₀Residue⟩) h
    exact fun h => MvPolynomial.mem_support_iff.1 ha₀ (by rw [← hc, h]; simp)
  have h0 : ∀ l, 1 ≤ constantDepth r (m + 1) l := fun _ => Nat.le_add_left 1 m
  have hLiftX : ∀ l, liftForm p (constantDepth r (m + 1)) K (X l) =
      X (headIndex h0 l) ^ (fun l => p ^ (constantDepth r (m + 1) l - 1)) l := fun l => by
    rw [liftForm, aeval_X, ← Coord.coeff_index (p := p) (headIndex h0 l)]
    rfl
  obtain ⟨h, hh, hsupp⟩ := exists_preimage hLiftX (R := H) fun b hb => by
    obtain ⟨a, ha, haResidue, rfl⟩ := hHs b hb
    refine exists_raiseIndex (fun l l' hl => congrArg (fun w : WittCoordIdx (constantDepth r (m + 1)) => w.1.1) hl)
      (fun w hw => ?_) fun l => ?_
    · have hw0 : w.1.2 ≠ 0 := fun h => hw ⟨w.1.1, Subtype.ext (Prod.ext rfl h.symm)⟩
      rw [tsub_apply, hLevelZero a ha w hw0, zero_tsub]
    · rw [tsub_apply, ← haResidue]
      simp only [constantDepth, Nat.add_sub_cancel, residueIndex, mapRange_apply]
      exact Nat.dvd_sub_mod _
  have hHweight : ∀ b ∈ H.support, indexWeight p 1 b = γ - indexWeight p 1 β := fun b hb => by
    obtain ⟨a, ha, haResidue, rfl⟩ := hHs b hb
    have e : indexWeight p 1 a = indexWeight p 1 (a - β) + indexWeight p 1 β := by
      conv_lhs => rw [← tsub_add_cancel_of_le (hβLe haResidue)]
      exact map_add _ _ _
    have := mem_exactWeight_iff.1 hγ a ha
    linarith
  have hFormWeight : ∀ a ∈ h.support, (Finsupp.weight (1 : Fin r → ℕ) a : ℝ) = γ - indexWeight p 1 β := fun a ha => by
    rw [← weight_lift (p := p) h0]
    exact hHweight _ (hsupp a ha)
  have hNe : h ≠ 0 := by
    rintro rfl
    exact hHne (by rw [← hh, map_zero])
  obtain ⟨a₁, ha₁⟩ := support_nonempty.2 hNe
  refine ⟨β, h, Finsupp.weight (1 : Fin r → ℕ) a₁, ?_, hNe, fun b hb => ?_, ?_, hh.trans hD.symm⟩
  ·
    have hβLevelZero : ∀ v ∈ β.support, v.1.2 = 0 := fun v hv => by_contra fun h =>
      Finsupp.mem_support_iff.1 hv (Nat.eq_zero_of_le_zero ((hβLe ha₀Residue v).trans (hLevelZero a₀ ha₀ v h).le))
    have hTermLe : ∀ v ∈ β.support, (β v : ℝ) * ((1 : Fin r → ℝ) v.1.1 * coordWeight p v) ≤ 1 := fun v hv => by
      have hp : (0 : ℝ) < p := Nat.cast_pos.2 (Fact.out : p.Prime).pos
      have hle : (β v : ℝ) * p ≤ (p : ℝ) ^ (m + 1) := by
        rw [pow_succ]
        exact_mod_cast Nat.mul_le_mul_right p (hβSmall v).le
      simp only [Pi.one_apply, one_mul, coordWeight, hβLevelZero v hv, zero_add, pow_one, constantDepth]
      rw [← mul_div_assoc, div_le_one (by positivity)]
      exact hle
    have hcard : β.support.card ≤ r := by
      refine (Finset.card_le_card_of_injOn (fun v => v.1.1) (t := Finset.univ) (fun _ _ => Finset.mem_coe.2
        (Finset.mem_univ _)) fun v hv v' hv' he => Subtype.ext (Prod.ext he ?_)).trans (by simp)
      rw [hβLevelZero v (Finset.mem_coe.1 hv), hβLevelZero v' (Finset.mem_coe.1 hv')]
    calc indexWeight p 1 β = ∑ v ∈ β.support, (β v : ℝ) * ((1 : Fin r → ℝ) v.1.1 * coordWeight p v) := by
          rw [indexWeight, Finsupp.weight_apply, Finsupp.sum]
          exact Finset.sum_congr rfl fun v _ => nsmul_eq_mul _ _
      _ ≤ ∑ _v ∈ β.support, (1 : ℝ) := Finset.sum_le_sum hTermLe
      _ ≤ r := by
          rw [Finset.sum_const, nsmul_eq_mul, mul_one]
          exact_mod_cast hcard
  · exact_mod_cast (hFormWeight b (MvPolynomial.mem_support_iff.2 hb)).trans (hFormWeight a₁ ha₁).symm
  · rw [hFormWeight a₁ ha₁]
    linarith [unitWeight_nonneg (p := p) β]

end RationalAbcReading.Elimination
