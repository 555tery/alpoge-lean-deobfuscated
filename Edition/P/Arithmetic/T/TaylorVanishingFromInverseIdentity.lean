/- Reading edition
Derives Taylor vanishing from the truncated inverse identity, using Teichmüller scaling of
monomials, compatibility of Witt evaluation and inverse numerators with ring maps, and
support control of addition pullbacks.
-/

module
public import P.Arithmetic.T.TaylorOperatorBoundStatements
public import Q.AdditionalResults.T.TeichmullerScalingAndFilteredWitt

@[expose] public section

open scoped BigOperators
noncomputable section
namespace ArithmeticCore.UniformSelection.IsSplitGadget
open AuxiliaryTheory AuxiliaryTheory.CoordinateModels.WittPolynomials MvPolynomial ArithmeticCore.UniformSelection.SplitGadget ArithmeticCore.UniformSelection.Core

section
variable {p : ℕ} [Fact p.Prime] {K : Type} [Field K]

private theorem index_weight_eq_scaled_perturbation {n : ℕ} {ι : Type} (a : WittMultiIndex fun _ : ι => n) :
    indexWeight p 1 a = (frobeniusWeight2 p a : ℝ) * ((p : ℝ) / (p : ℝ) ^ n) := by
  rw [indexWeight, frobeniusWeight2, Finsupp.weight_apply, Finsupp.weight_apply, Finsupp.sum, Finsupp.sum, Nat.cast_sum,
    Finset.sum_mul]
  refine Finset.sum_congr rfl fun v _ => ?_
  simp only [coordWeight, Pi.one_apply, one_mul, nsmul_eq_mul, smul_eq_mul, Nat.cast_mul, Nat.cast_pow]
  ring

private theorem perturbationWeight_le {n : ℕ} {ι : Type} (hn : 0 < n) {a : WittMultiIndex fun _ : ι => n} {b : ℕ}
    (h : indexWeight p 1 a ≤ b) : frobeniusWeight2 p a ≤ p ^ (n - 1) * b := by
  rw [index_weight_eq_scaled_perturbation] at h
  obtain ⟨m, rfl⟩ : ∃ m, n = m + 1 := ⟨n - 1, by omega⟩
  have hp : (0 : ℝ) < p := by exact_mod_cast (Fact.out : p.Prime).pos
  simp only [Nat.add_sub_cancel]
  have e : (frobeniusWeight2 p a : ℝ) * ((p : ℝ) / (p : ℝ) ^ (m + 1)) = (frobeniusWeight2 p a : ℝ) / (p : ℝ) ^ m := by
    rw [pow_succ]
    field_simp
  rw [e, div_le_iff₀ (by positivity)] at h
  exact_mod_cast (by linarith : (frobeniusWeight2 p a : ℝ) ≤ (p : ℝ) ^ m * b)

private theorem ev_teichmuller_mul_monomial {ι : Type} {dep : ι → ℕ} {S : Type} [CommRing S] [Algebra K S] (c : S)
    (y : CoordinateFamily p ι S) (a : WittMultiIndex dep) :
    ev K dep (fun l => WittVector.teichmuller p c * y l) (monomial a 1) =
      c ^ frobeniusWeight2 p a * ev K dep y (monomial a 1) := by
  simp only [ev, aeval_monomial, map_one, one_mul, WittAuxiliary.teichmuller_mul_coeff2, mul_pow, Finsupp.prod,
    Finset.prod_mul_distrib]
  congr 1
  rw [frobeniusWeight2, Finsupp.weight_apply, Finsupp.sum, ← Finset.prod_pow_eq_pow_sum]
  refine Finset.prod_congr rfl fun v _ => ?_
  rw [← pow_mul, smul_eq_mul, mul_comm]

private theorem map_witt_eval4 {S S' : Type} [CommRing S] [Algebra K S] [CommRing S'] [Algebra K S']
    (φ : S →ₐ[K] S') {γ : Type} (z : γ → WittVector p S) (P : MvPolynomial γ (WittVector p K)) :
    evalWittPolynomial p K (fun a => WittVector.map (φ : S →+* S') (z a)) P =
      WittVector.map (φ : S →+* S') (evalWittPolynomial p K z P) := by
  have h : evalWittPolynomial p K (fun a => WittVector.map (φ : S →+* S') (z a)) =
      (WittVector.map (φ : S →+* S')).comp (evalWittPolynomial p K z) := by
    refine MvPolynomial.ringHom_ext (fun c => ?_) (fun i => ?_)
    · simp only [RingHom.comp_apply, evalWittPolynomial, coe_eval₂Hom, eval₂_C]
      ext j
      simp [WittVector.map_coeff]
    · simp [evalWittPolynomial]
  exact RingHom.congr_fun h P

private theorem map_witt_inverse_numerator {S S' : Type} [CommRing S] [CommRing S'] (f : S →+* S') (m : ℕ)
    (D : WittVector p S) : WittVector.map f (wittInverseNumerator m D) = wittInverseNumerator m (WittVector.map f D) := by
  simp [wittInverseNumerator, map_sum, map_mul, map_pow, map_sub, map_neg, map_one, WittVector.map_teichmuller,
    WittVector.map_coeff]

private theorem mul_coeff_eq_of_truncated_eq {S : Type} [CommRing S] {m : ℕ} {Y T : WittVector p S} (h : WittCoeffAgreement m Y T)
    (η : WittVector p S) {j : ℕ} (hj : j < m) : (η * Y).coeff j = (η * T).coeff j := by
  have ht : WittVector.truncate m Y = WittVector.truncate m T :=
    TruncatedWittVector.ext fun i => by rw [WittVector.coeff_truncate, WittVector.coeff_truncate]; exact h i i.2
  have h2 : WittVector.truncate m (η * Y) = WittVector.truncate m (η * T) := by rw [map_mul, map_mul, ht]
  have h3 := congrArg (fun Z : TruncatedWittVector p m S => Z.coeff ⟨j, hj⟩) h2
  simpa only [WittVector.coeff_truncate] using h3

end

section
variable {p : ℕ} [Fact p.Prime] {K : Type} [Field K] [CharP K p] {n : ℕ} {α β : Type}
  (den : MvPolynomial α (WittVector p K)) (num : β → MvPolynomial α (WittVector p K))

private theorem quotient_correction_under_map (hE : HasTruncatedInverseIdentity) {S : Type} [CommRing S] [Algebra K S] [CharP S p]
    (φ : JetCoeffIndex K n (α ⊕ β) →ₐ[K] S) (l : β) (y : WittVector p S)
    (hy : WittVector.map (φ : JetCoeffIndex K n (α ⊕ β) →+* S) (evaluatedDenominator p K n (β := β) den) * y =
      WittVector.map (φ : JetCoeffIndex K n (α ⊕ β) →+* S) (evalWittPolynomial p K (fun a => wittVariables p _ K (.inl a)) (num l)))
    {j : ℕ} (hj : j < n) :
    φ ((graphSubstitution2 p K n den num (.inr l)).coeff j) =
      (φ ((evaluatedDenominator p K n (β := β) den).coeff 0) ^ n) ^ p ^ j *
        (y - WittVector.map (φ : JetCoeffIndex K n (α ⊕ β) →+* S) (wittVariables p _ K (.inr l))).coeff j := by
  have key : WittVector.map (φ : JetCoeffIndex K n (α ⊕ β) →+* S) (graphSubstitution2 p K n den num (.inr l)) =
      (y - WittVector.map (φ : JetCoeffIndex K n (α ⊕ β) →+* S) (wittVariables p _ K (.inr l))) *
        (WittVector.map (φ : JetCoeffIndex K n (α ⊕ β) →+* S) (evaluatedDenominator p K n (β := β) den) *
          wittInverseNumerator n (WittVector.map (φ : JetCoeffIndex K n (α ⊕ β) →+* S) (evaluatedDenominator p K n (β := β) den))) := by
    simp only [graphSubstitution2, Sum.elim_inr, rel, map_mul, map_neg, map_sub, map_witt_inverse_numerator]
    rw [← hy]
    simp only [evaluatedDenominator]
    ring
  have hEval := hE p S n (WittVector.map (φ : JetCoeffIndex K n (α ⊕ β) →+* S) (evaluatedDenominator p K n (β := β) den))
  have hc : φ ((graphSubstitution2 p K n den num (.inr l)).coeff j) =
      (WittVector.map (φ : JetCoeffIndex K n (α ⊕ β) →+* S) (graphSubstitution2 p K n den num (.inr l))).coeff j :=
    (WittVector.map_coeff _ _ _).symm
  rw [hc, key, mul_coeff_eq_of_truncated_eq hEval _ hj, ← map_pow, mul_comm, WittAuxiliary.teichmuller_mul_coeff2, WittVector.map_coeff]
  all_goals rfl

end

section
variable {p : ℕ} [Fact p.Prime] {K : Type} [Field K] [CharP K p] {n : ℕ} {α β : Type} [Fintype α] [Fintype β]
  (den : MvPolynomial α (WittVector p K)) (num : β → MvPolynomial α (WittVector p K))

private theorem addition_pullback_support_subset {b : ℕ} {A : JetCoeffIndex K n (α ⊕ β)} (hA : A ∈ weightAtMost p _ K 1 b) :
    (wittAdditionPullback p _ K A).support ⊆ indicesWeightAtMost p (fun _ : α ⊕ β => n) b := by
  classical
  intro I hI
  unfold indicesWeightAtMost
  rw [Set.Finite.mem_toFinset]
  show indexWeight p 1 I ≤ b
  by_contra hlt
  push_neg at hlt
  apply MvPolynomial.mem_support_iff.mp hI
  show D p K I A = 0
  by_contra hNonzero
  obtain ⟨a, ha⟩ := MvPolynomial.ne_zero_iff.mp hNonzero
  have h1 := (mem_weightAtMost_iff.1 (deriv_mem_weightedDegLe I hA)) a (MvPolynomial.mem_support_iff.mpr ha)
  have h2 : 0 ≤ indexWeight p (1 : α ⊕ β → ℝ) a := indexWeight_nonneg (fun _ => by simp) a
  linarith

private theorem cleared_taylor_vanishing_under_map (hE : HasTruncatedInverseIdentity) {S : Type} [Field S] [Algebra K S] [CharP S p]
    (φ : JetCoeffIndex K n (α ⊕ β) →ₐ[K] S) (hφ : Function.Injective φ) {b : ℕ} {A : JetCoeffIndex K n (α ⊕ β)} (hn : 0 < n)
    (hden : denominatorFrobeniusPower p K n (β := β) den ≠ 0) (hA : A ∈ weightAtMost p _ K 1 b) (hV : VanishesOnGraph p K n den num A) :
    ∑ I ∈ indicesWeightAtMost p (fun _ : α ⊕ β => n) b, D p K I A * ((evaluatedDenominator p K n (β := β) den).coeff 0 ^
      (n * (p ^ (n - 1) * b - frobeniusWeight2 p I)) * ev K _ (graphSubstitution2 p K n den num) (monomial I 1)) = 0 := by
  have hc0 : (evaluatedDenominator p K n (β := β) den).coeff 0 ≠ 0 := by
    intro h
    apply hden
    show (evaluatedDenominator p K n (β := β) den).coeff 0 ^ p ^ (n - 1) = 0
    rw [h, zero_pow (pow_ne_zero _ (Fact.out : p.Prime).ne_zero)]
  obtain ⟨d0, hD0Eq⟩ : ∃ d0, φ ((evaluatedDenominator p K n (β := β) den).coeff 0) = d0 := ⟨_, rfl⟩
  have hD0NeZero : d0 ≠ 0 := fun h => hc0 (hφ (by rw [hD0Eq, h, map_zero]))
  let X : CoordinateFamily p (α ⊕ β) S := CoordinateFamily.map (φ : JetCoeffIndex K n (α ⊕ β) →+* S) (wittVariables p _ K)
  let mappedDen : WittVector p S := WittVector.map (φ : JetCoeffIndex K n (α ⊕ β) →+* S) (evaluatedDenominator p K n (β := β) den)
  have hCoeffZero : mappedDen.coeff 0 = d0 := by
    rw [WittVector.map_coeff]
    exact hD0Eq
  have hU : IsUnit mappedDen := WittVector.isUnit_of_coeff_zero_ne_zero mappedDen (by rw [hCoeffZero]; exact hD0NeZero)
  let y : β → WittVector p S := fun l =>
    WittVector.map (φ : JetCoeffIndex K n (α ⊕ β) →+* S) (evalWittPolynomial p K (fun a => wittVariables p _ K (.inl a)) (num l)) * ↑hU.unit⁻¹
  have hy : ∀ l, mappedDen * y l =
      WittVector.map (φ : JetCoeffIndex K n (α ⊕ β) →+* S) (evalWittPolynomial p K (fun a => wittVariables p _ K (.inl a)) (num l)) := fun l => by
    show mappedDen * (_ * ↑hU.unit⁻¹) = _
    rw [mul_left_comm, hU.mul_val_inv, mul_one]
  let η : CoordinateFamily p (α ⊕ β) S := Sum.elim 0 fun l => y l - X (.inr l)
  have hxl : (X + η) ∘ Sum.inl = fun a => WittVector.map (φ : JetCoeffIndex K n (α ⊕ β) →+* S) (wittVariables p _ K (.inl a)) := by
    funext a
    simp [η, X, CoordinateFamily.map]
  have hDenEq : evalWittPolynomial p K ((X + η) ∘ Sum.inl) den = mappedDen := by
    rw [hxl, map_witt_eval4]
    all_goals rfl
  have hNumEq : ∀ l, evalWittPolynomial p K ((X + η) ∘ Sum.inl) (num l) =
      WittVector.map (φ : JetCoeffIndex K n (α ⊕ β) →+* S) (evalWittPolynomial p K (fun a => wittVariables p _ K (.inl a)) (num l)) := fun l => by
    rw [hxl, map_witt_eval4]
  have hEvZero : ev K _ (X + η) A = 0 := hV S (X + η) (by rw [hDenEq, hCoeffZero]; exact hD0NeZero) fun l => by
    rw [hDenEq, hNumEq, ← hy l]
    congr 1
    simp [η]
  have hPhiEv : ∀ Q, φ Q = ev K _ X Q := fun Q => by
    have h := ev_map_eq (p := p) φ (wittVariables p (fun _ : α ⊕ β => n) K) Q
    rwa [ev_witt_variables] at h
  have hEvalMonomial : ∀ I : WittMultiIndex fun _ : α ⊕ β => n, φ (ev K _ (graphSubstitution2 p K n den num) (monomial I 1)) =
      (d0 ^ n) ^ frobeniusWeight2 p I * ev K _ η (monomial I 1) := by
    intro I
    rw [ev_map_eq, ← ev_teichmuller_mul_monomial (d0 ^ n) η I]
    congr 1
    refine ev_eq_of_truncate_eq fun l => TruncatedWittVector.ext fun i => ?_
    rw [WittVector.coeff_truncate, WittVector.coeff_truncate]
    rcases l with a | l
    · simp [graphSubstitution2, CoordinateFamily.map, η]
    · rw [show (CoordinateFamily.map (φ : JetCoeffIndex K n (α ⊕ β) →+* S) (graphSubstitution2 p K n den num) (.inr l)).coeff (i : ℕ) =
          φ ((graphSubstitution2 p K n den num (.inr l)).coeff (i : ℕ)) from WittVector.map_coeff _ _ _,
        quotient_correction_under_map den num hE φ l (y l) (hy l) i.2, WittAuxiliary.teichmuller_mul_coeff2, hD0Eq]
      all_goals rfl
  have hP : ∀ I ∈ indicesWeightAtMost p (fun _ : α ⊕ β => n) b, frobeniusWeight2 p I ≤ p ^ (n - 1) * b := fun I hI => by
    unfold indicesWeightAtMost at hI
    rw [Set.Finite.mem_toFinset] at hI
    exact perturbationWeight_le hn hI
  apply hφ
  rw [map_zero, map_sum]
  calc ∑ I ∈ indicesWeightAtMost p (fun _ : α ⊕ β => n) b, φ (D p K I A * ((evaluatedDenominator p K n (β := β) den).coeff 0 ^
        (n * (p ^ (n - 1) * b - frobeniusWeight2 p I)) * ev K _ (graphSubstitution2 p K n den num) (monomial I 1)))
      = ∑ I ∈ indicesWeightAtMost p (fun _ : α ⊕ β => n) b,
          d0 ^ (n * (p ^ (n - 1) * b)) * (ev K _ X (D p K I A) * ev K _ η (monomial I 1)) := by
        refine Finset.sum_congr rfl fun I hI => ?_
        rw [map_mul, map_mul, map_pow, hEvalMonomial I, hPhiEv (D p K I A), hD0Eq]
        have e : n * (p ^ (n - 1) * b - frobeniusWeight2 p I) + n * frobeniusWeight2 p I = n * (p ^ (n - 1) * b) := by
          rw [← mul_add, Nat.sub_add_cancel (hP I hI)]
        rw [← e, pow_add, ← pow_mul d0 n (frobeniusWeight2 p I)]
        ring
    _ = d0 ^ (n * (p ^ (n - 1) * b)) * ev K _ (X + η) A := by
        rw [← Finset.mul_sum, ev_add_taylor X η A (addition_pullback_support_subset hA)]
    _ = 0 := by rw [hEvZero, mul_zero]

end

end ArithmeticCore.UniformSelection.IsSplitGadget

theorem ArithmeticCore.UniformSelection.IsSplitGadget.taylor_vanishing_of_inverse_identity : ArithmeticCore.UniformSelection.IsSplitGadget.TaylorVanishingOfInverseIdentity := by
  intro hE p _ K _ _ n α β _ _ den num b A hn hden hA hV
  haveI : CharP (FractionRing (ArithmeticCore.UniformSelection.SplitGadget.JetCoeffIndex K n (α ⊕ β))) p :=
    charP_of_injective_algebraMap (algebraMap K (FractionRing (ArithmeticCore.UniformSelection.SplitGadget.JetCoeffIndex K n (α ⊕ β)))).injective p
  exact ArithmeticCore.UniformSelection.IsSplitGadget.cleared_taylor_vanishing_under_map den num hE
    (IsScalarTower.toAlgHom K (ArithmeticCore.UniformSelection.SplitGadget.JetCoeffIndex K n (α ⊕ β)) (FractionRing (ArithmeticCore.UniformSelection.SplitGadget.JetCoeffIndex K n (α ⊕ β))))
    (IsFractionRing.injective _ _) hn hden hA hV
