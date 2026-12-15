/- Reading edition
Builds sets of polynomial formulas representing multiplication by any integer on the
group, proves closure under differences, and establishes Zariski closure, specialisation
and stabilizer facts used to scale stabilizer inclusions.
-/

module
public import P.Consequences.S.StabilizersDifferentialsAndArithmeticDescent
public import P.Consequences.S.SpecialisationLocusInterface

@[expose] public section

noncomputable section
namespace ArithmeticResults.LogCotangent2
open MvPolynomial importedLogForms

namespace SelfStepsFromUnitMultiplier
variable (S : ProductCompatibility) {K : Type} [Field K] [Algebra S.k K] [Algebra S.E K] [IsScalarTower S.k S.E K]

abbrev HasInterpolationFormula (S : ProductCompatibility) : Type :=
  (Fin (S.r + 1) → MvPolynomial (Fin (S.r + 1)) S.k) × MvPolynomial (Fin (S.r + 1)) S.k

def isMulFormulaSet (n : ℤ) (Φ : Set (HasInterpolationFormula S)) : Prop :=
  ∀ (M : Type) [Field M] [Algebra S.k M] (p : S.G.RationalPoint2 M) (x : Fin (S.r + 1) → M), p.Has2 x →
    (∃ φ ∈ Φ, aeval x φ.2 ≠ 0) ∧ ∀ φ ∈ Φ, aeval x φ.2 ≠ 0 → (n • p).Has2 fun l => aeval x (φ.1 l)

def diffFormulaSet (Φ Ψ : Set (HasInterpolationFormula S)) : Set (HasInterpolationFormula S) :=
  {χ | ∃ φ ∈ Φ, ∃ ψ ∈ Ψ, ∃ j l, χ = (fun l' => bind₁ (Sum.elim φ.1 ψ.1) (S.G.law j l'),
    φ.2 * ψ.2 * bind₁ (Sum.elim φ.1 ψ.1) (S.G.law j l))}

private theorem aeval_bind_sumElim {M : Type} [Field M] [Algebra S.k M] (x : Fin (S.r + 1) → M)
    (f g : Fin (S.r + 1) → MvPolynomial (Fin (S.r + 1)) S.k) (q : MvPolynomial (Fin (S.r + 1) ⊕ Fin (S.r + 1)) S.k) :
    aeval x (bind₁ (Sum.elim f g) q) = aeval (Sum.elim (fun l => aeval x (f l)) fun l => aeval x (g l)) q := by
  have h : (fun i => aeval x (Sum.elim f g i)) = Sum.elim (fun l => aeval x (f l)) fun l => aeval x (g l) := by
    funext i
    cases i <;> rfl
  rw [aeval_bind₁, h]

theorem isMulFormulaSet_sub {n m : ℤ} {Φ Ψ : Set (HasInterpolationFormula S)} (hΦ : isMulFormulaSet S n Φ) (hΨ : isMulFormulaSet S m Ψ) :
    isMulFormulaSet S (n - m) (diffFormulaSet S Φ Ψ) := by
  intro M _ _ p x hx
  obtain ⟨⟨φ, hφ, hPhiNonneg⟩, hPhiMap4⟩ := hΦ M p x hx
  obtain ⟨⟨ψ, hψ, hPsiNonneg⟩, hFactor12⟩ := hΨ M p x hx
  refine ⟨?_, ?_⟩
  · obtain ⟨j, l, hjl⟩ := S.G.complete M _ _ _ _ (hPhiMap4 φ hφ hPhiNonneg) (hFactor12 ψ hψ hPsiNonneg)
    refine ⟨_, ⟨φ, hφ, ψ, hψ, j, l, rfl⟩, ?_⟩
    simp only [map_mul, aeval_bind_sumElim]
    exact mul_ne_zero (mul_ne_zero hPhiNonneg hPsiNonneg) hjl
  · rintro _ ⟨φ', hφ', ψ', hψ', j, l, rfl⟩ h0
    simp only [map_mul, aeval_bind_sumElim] at h0
    have h1 := S.G.sound M _ _ _ _ (hPhiMap4 φ' hφ' (left_ne_zero_of_mul (left_ne_zero_of_mul h0)))
      (hFactor12 ψ' hψ' (right_ne_zero_of_mul (left_ne_zero_of_mul h0))) j l (right_ne_zero_of_mul h0)
    simp only [sub_zsmul, ← sub_eq_add_neg, aeval_bind_sumElim]
    exact h1

theorem isMulFormulaSet_one : isMulFormulaSet S 1 {((fun l => X l), 1)} := by
  intro M _ _ p x hx
  refine ⟨⟨_, rfl, by simp⟩, ?_⟩
  rintro _ rfl -
  simpa using hx

theorem exists_isMulFormulaSet (n : ℤ) : ∃ Φ, isMulFormulaSet S n Φ := by
  have h1 := isMulFormulaSet_one S
  have h0 := isMulFormulaSet_sub S h1 h1
  rw [sub_self] at h0
  have hm := isMulFormulaSet_sub S h0 h1
  rw [zero_sub] at hm
  induction n using Int.induction_on with
  | zero => exact ⟨_, h0⟩
  | succ i ih =>
    obtain ⟨Φ, hΦ⟩ := ih
    have h := isMulFormulaSet_sub S hΦ hm
    rw [sub_neg_eq_add] at h
    exact ⟨_, h⟩
  | pred i ih =>
    obtain ⟨Φ, hΦ⟩ := ih
    exact ⟨_, isMulFormulaSet_sub S hΦ h1⟩

private theorem aeval_eq_zero_iff_of_homogeneous {M : Type} [Field M] [Algebra S.k M] [Algebra S.E M] {P : S.G.RationalPoint2 M}
    {x y : Fin (S.r + 1) → M} (hx : P.Has2 x) (hy : P.Has2 y) {q : MvPolynomial (Fin (S.r + 1)) S.E} {e : ℕ}
    (hq : q.IsHomogeneous e) : aeval x q = 0 ↔ aeval y q = 0 := by
  obtain ⟨u, hu, rfl⟩ := hx.exists_finite_approx_smul hy
  rw [SpecialisationsClosedUnderSubAdd.aeval_smul_of_is_homogeneous4 hq, mul_eq_zero, or_iff_right (pow_ne_zero _ hu)]

theorem aeval_eq_zero_of_zariskiClosure {A : Set (S.G.RationalPoint2 S.E)} {P : S.G.RationalPoint2 K} (hA : S.zariskiDominated A P)
    {ξ : Fin (S.r + 1) → K} {b : Fin (S.r + 1)} (hξ : P.Has2 ξ) (hb : ξ b = 1) (Q : MvPolynomial (Fin (S.r + 1)) S.E)
    (hQ : ∀ p ∈ A, ∀ x, p.Has2 x → x b = 1 → aeval x Q = 0) : aeval ξ Q = 0 := by
  obtain ⟨q, hq, hRealization⟩ := exists_homogeneous_chart_extension Q b Q.totalDegree le_rfl
  have hXq := (isHomogeneous_X S.E b).mul hq
  have h := hA _ _ hXq fun p hp => by
    by_cases h0 : p.1.rep b = 0
    · simp [h0]
    · have hx := (RationalPoint2.has_rep p).smul (inv_ne_zero h0)
      have hxb : ((p.1.rep b)⁻¹ • p.1.rep) b = 1 := by simp [h0]
      rw [aeval_eq_zero_iff_of_homogeneous S (RationalPoint2.has_rep p) hx hXq, map_mul, hRealization S.E _ hxb,
          hQ p hp _ hx hxb, mul_zero]
  rw [aeval_eq_zero_iff_of_homogeneous S (RationalPoint2.has_rep P) hξ hXq, map_mul, hRealization K ξ hb, aeval_X, hb, one_mul] at h
  exact h

theorem zariskiClosure_zsmul {A : Set (S.G.RationalPoint2 S.E)} {P : S.G.RationalPoint2 K} (hA : S.zariskiDominated A P) (n : ℤ) :
    S.zariskiDominated ((n • ·) '' A) (n • P) := by
  intro q e hq hEvalZero
  obtain ⟨Φ, hΦ⟩ := exists_isMulFormulaSet S n
  obtain ⟨o, ξ, ho, hξ⟩ := RationalPoint2.exists_normalized_rep S.homogeneous P
  obtain ⟨⟨φ, hφ, hPhiNonneg⟩, hUnique3⟩ := hΦ K P ξ hξ
  set Q : MvPolynomial (Fin (S.r + 1)) S.E :=
    map (algebraMap S.k S.E) φ.2 * bind₁ (fun l => map (algebraMap S.k S.E) (φ.1 l)) q with hQ
  have hGeneralAux3 : ∀ {M : Type} [Field M] [Algebra S.k M] [Algebra S.E M] [IsScalarTower S.k S.E M]
      (x : Fin (S.r + 1) → M), aeval x Q = aeval x φ.2 * aeval (fun l => aeval x (φ.1 l)) q := by
    intro M _ _ _ _ x
    simp only [hQ, map_mul, aeval_map_algebraMap, aeval_bind₁]
  have h0 : aeval ξ Q = 0 := aeval_eq_zero_of_zariskiClosure S hA hξ ho.2.1 Q fun p hp x hx _ => by
    rw [hGeneralAux3]
    by_cases hg : aeval x φ.2 = 0
    · rw [hg, zero_mul]
    · have hnp := (hΦ S.E p x hx).2 φ hφ hg
      rw [(aeval_eq_zero_iff_of_homogeneous S (RationalPoint2.has_rep _) hnp hq).1 (hEvalZero _ ⟨p, hp, rfl⟩), mul_zero]
  rw [hGeneralAux3, mul_eq_zero, or_iff_right hPhiNonneg] at h0
  exact (aeval_eq_zero_iff_of_homogeneous S (RationalPoint2.has_rep _) (hUnique3 φ hφ hPhiNonneg) hq).2 h0

private theorem exists_specialisation_subgroup {L : Type} [Field L] [Algebra S.k L] [Algebra S.E L]
    [IsScalarTower S.k S.E L] {P : S.G.RationalPoint2 K} {p : S.G.RationalPoint2 L} (h : P.Specialises2 S.E p) :
    ∃ J : AddSubgroup (S.G.RationalPoint2 K × S.G.RationalPoint2 L), (P, p) ∈ J ∧ (∀ c, (S.const K c, S.const L c) ∈ J) ∧
      ∀ Q q, (Q, q) ∈ J → Q.Specialises2 S.E q := by
  obtain ⟨b, ξ, x, hHas, hpx, -, -, hs⟩ := h.local_model_log_estimate S.homogeneous
  obtain ⟨φ, hφ⟩ := SpecialisationsClosedUnderSubAdd.exists_lift_of_relations (E := S.E) ξ x hs
  let A := (aeval ξ : MvPolynomial (Fin (S.r + 1)) S.E →ₐ[S.E] K).range
  obtain ⟨J, hIndexJ, hc⟩ := S.exists_coupling A.val Subtype.val_injective φ
  refine ⟨J, (hIndexJ P p).2 ⟨fun l => ⟨ξ l, X l, aeval_X ξ l⟩, hHas, ?_⟩, hc, fun Q q hQ => ?_⟩
  · convert hpx using 1
    funext l
    exact hφ l
  · obtain ⟨z, h1, h2⟩ := (hIndexJ Q q).1 hQ
    exact RationalPoint2.specialises_of_common_coordinates A.val Subtype.val_injective φ z h1 h2

theorem specialises_add_const {L : Type} [Field L] [Algebra S.k L] [Algebra S.E L] [IsScalarTower S.k S.E L]
    {P : S.G.RationalPoint2 K} {p : S.G.RationalPoint2 L} (h : P.Specialises2 S.E p) (c : S.G.RationalPoint2 S.E) :
    (P + S.const K c).Specialises2 S.E (p + S.const L c) := by
  obtain ⟨J, hP, hc, hIndexJ⟩ := exists_specialisation_subgroup S h
  exact hIndexJ _ _ (J.add_mem hP (hc c))

theorem const_self_eq (c : S.G.RationalPoint2 S.E) : S.const S.E c = c :=
  (S.G.map_has_coords S.homogeneous _ (RationalPoint2.has_rep c)).ext (by simpa using RationalPoint2.has_rep c)

theorem divisible_le_stabilizer_nsmul {P : S.G.RationalPoint2 K} (hP : S.Generates2 P) {S₀ : AddSubgroup (S.G.RationalPoint2 S.E)}
    (hSZero : S₀ ≤ S.specialisationStabilizer P) (hDivEq2 : isDivisibleSubgroup S₀) {R : ℕ} (hR : R ≠ 0) :
        S₀ ≤ S.specialisationStabilizer (R • P) := by
  intro s hs
  obtain ⟨s', hs', rfl⟩ := hDivEq2 R hR s hs
  obtain ⟨τ, hτ⟩ := ProductCompatibility.Generates2.exists_stabilizer_galois_action S hP
  rw [S.mem_stabilizer_iff2]
  intro p hp
  set b : S.specialisationStabilizer P := ⟨s', hSZero hs'⟩
  have hb : (b : S.G.RationalPoint2 S.E) = s' := rfl
  have hMapEq12 : S.G.map S.homogeneous ((τ (.ofAdd b) : K →ₐ[S.E] K).restrictScalars S.k) (R • P) =
      R • P + S.const K (R • s') := by
    rw [map_nsmul, hτ, hb, nsmul_add, ← map_nsmul]
  rw [← S.locus_map_eq (τ (.ofAdd b) : K →ₐ[S.E] K) (R • P), hMapEq12]
  have h := specialises_add_const S (P := R • P) (p := p) hp (R • s')
  rwa [const_self_eq] at h

theorem logDeriv_nsmul (D : Derivation S.E K K) (P : S.G.RationalPoint2 K) (n : ℕ) :
    S.logDerivative D (n • P) = n • S.logDerivative D P := by
  funext a
  simp only [ProductCompatibility.logDerivative, map_nsmul, Pi.smul_apply]

end SelfStepsFromUnitMultiplier

open SelfStepsFromUnitMultiplier in
theorem stabilizer_scaling_holds : SelfStepsFromUnitMultiplier := by
  intro h1 R hR S K _ _ _ _ P hP S₀ hSZero hDivEq2 F hF T A hA hx
  haveI : CharZero K := charZero_of_injective_algebraMap (algebraMap S.E K).injective
  obtain ⟨K₀, P₀, hP₀, hMapEq12⟩ := S.exists_generating_model (R • P)
  have hloc : S.specialisations P₀ = S.specialisations (R • P) := by rw [← hMapEq12, S.locus_map_eq]
  have hstab : S.specialisationStabilizer P₀ = S.specialisationStabilizer (R • P) := by
    unfold ProductCompatibility.specialisationStabilizer
    rw [hloc]
  have hspec : (R • P).Specialises2 S.E P₀ := by
    rw [← hMapEq12]
    exact RationalPoint2.specialises_of_common_coordinates K₀.val K₀.val.toRingHom.injective (AlgHom.id S.E K₀) P₀.1.rep
      (S.G.map_has_coords S.homogeneous _ (RationalPoint2.has_rep P₀)) (RationalPoint2.has_rep P₀)
  have hDense2 : S.isDenseSpecialisationSet P₀ ((R • ·) '' A) := by
    refine ⟨?_, fun q e hq hEvalZero => hspec q e hq ?_⟩
    · rintro _ ⟨x, hxA, rfl⟩
      show R • x ∈ S.specialisations P₀
      rw [hloc]
      have h := S.specialises_zsmul (P := P) (p := x) (hA.1 hxA) R
      have h' : (R • P).Specialises2 S.E (R • x) := by simpa only [natCast_zsmul] using h
      exact h'
    · have h := zariskiClosure_zsmul S hA.2 R
      simp only [natCast_zsmul] at h
      exact h q e hq hEvalZero
  have hlBound := h1 S K₀ P₀ hP₀ S₀ (by rw [hstab]; exact divisible_le_stabilizer_nsmul S hP hSZero hDivEq2 hR) hDivEq2 F hF T _ hDense2
    (by
      rintro _ ⟨x, hxA, rfl⟩
      refine ⟨fun τ hτ => ?_, fun O hO => ?_⟩
      · rw [one_smul]
        exact (hx x hxA).1 τ hτ
      · rw [one_smul]
        exact (hx x hxA).2 O hO)
  intro lam hLamBound D
  have hRBound : (R : K) ≠ 0 := Nat.cast_ne_zero.2 hR
  have hDerivSum : ∀ v : Fin S.ω.g → S.E,
      (∃ D₀ : Derivation S.E K₀ K₀, S.logDerivative D₀ P₀ = fun a => algebraMap S.E K₀ (v a)) → ∑ a, lam a * v a = 0 := by
    rintro v hWitness
    obtain ⟨D₁, hDBound⟩ := (S.exists_derivation_map_iff K₀.val P₀ v).2 hWitness
    rw [hMapEq12, logDeriv_nsmul] at hDBound
    have hv' := hLamBound (fun a => v a / R) ⟨D₁, funext fun a => by
      have h := congrFun hDBound a
      simp only [Pi.smul_apply, nsmul_eq_mul] at h
      show S.logDerivative D₁ P a = algebraMap S.E K (v a / R)
      rw [map_div₀, map_natCast, eq_div_iff hRBound, ← h, mul_comm]⟩
    have hRNe : (R : S.E) ≠ 0 := Nat.cast_ne_zero.2 hR
    simp only [mul_div_assoc', ← Finset.sum_div, div_eq_zero_iff, hRNe, or_false] at hv'
    exact hv'
  have hD := hlBound lam hDerivSum
  have key : ∀ v ∈ Submodule.span K
      (Set.range fun (D₀ : Derivation S.E K₀ K₀) (_ : Unit) a => K₀.val (S.logDerivative D₀ P₀ a)),
      ∑ a, lam a • v () a = 0 := by
    intro v hWitness
    induction hWitness using Submodule.span_induction with
    | mem v hWitness =>
      obtain ⟨D₀, rfl⟩ := hWitness
      have h := congrArg K₀.val (hD D₀)
      simp only [Algebra.smul_def, map_sum, map_mul, AlgHom.commutes, map_zero] at h ⊢
      exact h
    | zero => simp
    | add v w _ _ hWitness hw => simp only [Pi.add_apply, smul_add, Finset.sum_add_distrib, hWitness, hw, add_zero]
    | smul c v _ hWitness =>
      have h : ∑ a, lam a • (c • v) () a = c * ∑ a, lam a • v () a := by
        rw [Finset.mul_sum]
        refine Finset.sum_congr rfl fun a _ => ?_
        simp only [Pi.smul_apply, smul_eq_mul, Algebra.smul_def]
        ring
      rw [h, hWitness, mul_zero]
  have hmem := (S.derivation_values_span_iff K₀.val (fun _ : Unit => P₀) fun _ => S.logDerivative D (R • P)).1
    ⟨D, fun _ => by rw [hMapEq12]⟩
  have h : ∑ a, lam a • S.logDerivative D (R • P) a = 0 := key _ hmem
  have hsplit : ∑ a, lam a • S.logDerivative D (R • P) a = (R : K) * ∑ a, lam a • S.logDerivative D P a := by
    rw [Finset.mul_sum]
    refine Finset.sum_congr rfl fun a _ => ?_
    have h2 : S.logDerivative D (R • P) a = (R : K) * S.logDerivative D P a := by
      rw [logDeriv_nsmul, Pi.smul_apply, nsmul_eq_mul]
    rw [h2, Algebra.smul_def, Algebra.smul_def]
    ring
  rw [hsplit] at h
  exact (mul_eq_zero.1 h).resolve_left hRBound

end ArithmeticResults.LogCotangent2
