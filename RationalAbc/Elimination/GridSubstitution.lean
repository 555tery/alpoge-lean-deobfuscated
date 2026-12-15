import RationalAbc.LocalEstimate.TranslationWeights
import RationalAbc.Membership.Evaluation

/-!
# Evaluation and upper weights of the Frobenius-adjusted substitution

Original mathematics: Alpöge–Anonymous–Claude, project 11, P.M04901.
The depth correction n - dep l leaves integer Witt points fixed and
rescales the degree bounds by the same power of p. These two lemmas supply the evaluation and upper-degree laws needed
for the grid-extension argument.
-/

open MvPolynomial
open RationalAbcReading.WeightedCount.Support RationalAbcReading.Auxiliary
open RationalAbcReading.WeightedPoint RationalAbcReading.Certificates
open RationalAbcReading.Membership

open RationalAbcReading.LocalEstimate (weightAbove translateWitt translatedWeightAbove
  mem_weightAbove_iff mul_mem_weightAbove mem_translatedWeightAbove_iff_vanish
  translate_zero translate_add support_translate eval_translate)

noncomputable section
namespace RationalAbcReading.Elimination

-- Project 11 · P.M04901 · definition w596062
def gridSubstitution (p n : ℕ) [Fact p.Prime] {d : ℕ} (K : Type) [CommRing K]
    {ι : Type} (dep : ι → ℕ) (Ξ : ι → MvPolynomial (Fin d) ℤ) :
    WittFamily p ι (WittCoordinatePolynomial K (constantDepth d n)) :=
  fun l => (⇑(WittVector.frobenius (p := p) (R := WittCoordinatePolynomial K (constantDepth d n))))^[n - dep l]
    (aeval (wittVariables p (constantDepth d n) K) (Ξ l))

-- Exact three transport conclusions needed from P.M04901:
-- w079847 (evaluation), w288347 (degree), w314584 (vanishing).
def GridSubstitutionLaws : Prop :=
  ∀ (p : ℕ) [Fact p.Prime] (d n : ℕ) (K : Type) [Field K] [CharP K p]
    (ι : Type) [Fintype ι] [DecidableEq ι] (dep : ι → ℕ)
    (Ξ : ι → MvPolynomial (Fin d) ℤ), (∀ l, dep l ≤ n) →
    let S := evalWitt K dep (gridSubstitution p n K dep Ξ)
    (∀ (z : Fin d → ℤ) (R : WittCoordinatePolynomial K dep),
      evalWitt K _ (integerWittPoint p K z) (S R) =
        evalWitt K dep (integerWittPoint p K fun l => eval z (Ξ l)) R) ∧
    (∀ (e₀ : ℕ) (N : ℝ) (R : WittCoordinatePolynomial K dep),
      (∀ l, (Ξ l).totalDegree ≤ e₀) → R ∈ weightAtMost p dep K 1 N →
        S R ∈ weightAtMost p _ K 1 (e₀ * N)) ∧
    (∀ (z : Fin d → ℤ) (θ : ℝ) (R : WittCoordinatePolynomial K dep),
      R ∈ translatedWeightAbove dep K (integerWittPoint p K fun l => eval z (Ξ l)) 1 θ →
        S R ∈ translatedWeightAbove _ K (integerWittPoint p K z) 1 θ)

section IntegerEvaluation
variable {p : ℕ} [Fact p.Prime] {σ : Type}

-- Project 11 · P.M04901 · lines 56–61
theorem map_integer_aeval {A B : Type} [CommRing A] [CommRing B]
    (f : A →+* B) (u : σ → A) (P : MvPolynomial σ ℤ) :
    f (aeval u P) = aeval (fun i => f (u i)) P := by
  induction P using MvPolynomial.induction_on with
  | C a => simp
  | add P Q hP hQ => simp only [map_add, hP, hQ]
  | mul_X P i hP => simp only [map_mul, hP, aeval_X]

-- Project 11 · P.M04901 · lines 63–67
theorem integer_witt_aeval {S : Type} [CommRing S] (z : σ → ℤ)
    (P : MvPolynomial σ ℤ) :
    aeval (integerWittPoint p S z) P = ((eval z P : ℤ) : WittVector p S) := by
  have h := map_integer_aeval (Int.castRingHom (WittVector p S)) z P
  rw [aeval_eq_eval] at h
  exact h.symm

end IntegerEvaluation

section Evaluation
variable {p : ℕ} [Fact p.Prime] {d n : ℕ} {K : Type}
    [Field K] [CharP K p] {ι : Type} {dep : ι → ℕ}
    {Ξ : ι → MvPolynomial (Fin d) ℤ}

-- Project 11 · P.M04901 · lines 97–111 · adapted
set_option maxHeartbeats 1000000 in
theorem grid_substitution_eval (hn : ∀ l, dep l ≤ n) (z : Fin d → ℤ)
    (R : WittCoordinatePolynomial K dep) :
    evalWitt K _ (integerWittPoint p K z)
        (evalWitt K dep (gridSubstitution p n K dep Ξ) R) =
      evalWitt K dep (integerWittPoint p K fun l => eval z (Ξ l)) R := by
  rw [map_evalWitt]
  refine DFunLike.congr_fun (evalWitt_congr fun l => ?_) R
  let E : WittCoordinatePolynomial K (constantDepth d n) →ₐ[K] K :=
    evalWitt K _ (integerWittPoint p K z)
  have htr : WittVector.truncate n (WittVector.map E.toRingHom
      (aeval (wittVariables p (constantDepth d n) K) (Ξ l))) =
      WittVector.truncate n (integerWittPoint p K (fun i => eval z (Ξ i)) l) := by
    change _ = WittVector.truncate n ((eval z (Ξ l) : ℤ) : WittVector p K)
    rw [← integer_witt_aeval (p := p) (S := K) z (Ξ l)]
    rw [map_integer_aeval, map_integer_aeval, map_integer_aeval]
    have hvars : (fun i : Fin d => WittVector.truncate n
        (WittVector.map E.toRingHom (wittVariables p (constantDepth d n) K i))) =
        (fun i : Fin d => WittVector.truncate n (integerWittPoint p K z i)) :=
      funext (fun i => truncate_eval_variables (K := K) (dep := constantDepth d n)
        (integerWittPoint p K z) i)
    rw [hvars]
  refine truncate_eq_iff_lt.2 fun j hj => ?_
  have hj' : (WittVector.map E.toRingHom
      (aeval (wittVariables p (constantDepth d n) K) (Ξ l))).coeff j =
      (integerWittPoint p K (fun i => eval z (Ξ i)) l).coeff j :=
    truncate_eq_iff_lt.1 htr j (hj.trans_le (hn l))
  rw [WittVector.map_coeff] at hj'
  change (WittVector.map E.toRingHom
      ((⇑(WittVector.frobenius (p := p) (R := WittCoordinatePolynomial K (constantDepth d n))))^[n - dep l]
        (aeval (wittVariables p (constantDepth d n) K) (Ξ l)))).coeff j =
      (integerWittPoint p K (fun i => eval z (Ξ i)) l).coeff j
  have hfix : (⇑(WittVector.frobenius (p := p) (R := K)))^[n - dep l]
      (integerWittPoint p K (fun i => eval z (Ξ i)) l) =
      integerWittPoint p K (fun i => eval z (Ξ i)) l := by
    exact Function.iterate_fixed (map_intCast _ _) _
  have hpow := congrArg (fun w : WittVector p K => w.coeff j) hfix
  rw [WittVector.iterate_frobenius_coeff] at hpow
  rw [WittVector.map_coeff, WittVector.iterate_frobenius_coeff, map_pow, hj', hpow]

end Evaluation

section UpperWeight
variable {p : ℕ} [Fact p.Prime] {d n : ℕ} {K : Type}
    [Field K] [CharP K p] {ι : Type} [Fintype ι] [DecidableEq ι]
    {dep : ι → ℕ} {Ξ : ι → MvPolynomial (Fin d) ℤ}

-- Project 11 · P.M04901 · lines 115–123
theorem grid_scaled_slot_sum (hn : ∀ l, dep l ≤ n) (a : WittMultiIndex dep) :
    ((∑ l, (p : ℤ) ^ (n - dep l) * (slotDegree p a l : ℤ) : ℤ) : ℝ) * p =
      indexWeight p 1 a * (p : ℝ) ^ n := by
  have hp : (p : ℝ) ≠ 0 := by exact_mod_cast (Fact.out : p.Prime).ne_zero
  rw [indexWeight_eq_sum]
  push_cast
  rw [Finset.sum_mul, Finset.sum_mul]
  refine Finset.sum_congr rfl fun l _ => ?_
  rw [pow_sub₀ _ hp (hn l), Pi.one_apply]
  field_simp

-- Project 11 · P.M04901 · lines 130–149 · adapted
theorem grid_substitution_weight (hn : ∀ l, dep l ≤ n) {e₀ : ℕ}
    (hΞ : ∀ l, (Ξ l).totalDegree ≤ e₀) {N : ℝ} {R : WittCoordinatePolynomial K dep}
    (hR : R ∈ weightAtMost p dep K 1 N) :
    evalWitt K dep (gridSubstitution p n K dep Ξ) R ∈
      weightAtMost p _ K 1 (e₀ * N) := by
  have hp : (0 : ℝ) < p := by exact_mod_cast (Fact.out : p.Prime).pos
  let Φ := digitFiltration p (constantDepth d n) K n Finset.univ
  have hm : Monotone Φ.F := filtration_mono
  have h : evalWitt K dep (gridSubstitution p n K dep Ξ) R ∈
      Φ.F ⌊e₀ * N * (p : ℝ) ^ n / p⌋ := by
    refine evalWitt_mem_filtration Φ hm (fun c => filtration_constant c)
      (g := fun l => (e₀ : ℤ) * (p : ℤ) ^ (n - dep l))
      (fun l j hj => ?_) fun a ha => ?_
    · have hu : ∀ i : Fin d, DegreeBound Φ 1 n
          (wittVariables p (constantDepth d n) K i) := by
        intro i
        simpa [Φ, constantDepth] using
          (variableWeight (p := p) (K := K) (dep := constantDepth d n)
            (n := n) Finset.univ i n)
      have hdeg := weight_of_totalDegree hm zero_le_one hu (hΞ l) j (hj.le.trans (hn l))
      change ((⇑(WittVector.frobenius (p := p)
        (R := WittCoordinatePolynomial K (constantDepth d n))))^[n - dep l]
          (aeval (wittVariables p (constantDepth d n) K) (Ξ l))).coeff j ∈ _
      rw [WittVector.iterate_frobenius_coeff]
      convert Φ.pow hdeg (p ^ (n - dep l)) using 2 <;> push_cast <;> ring
    · rw [Int.le_floor, le_div_iff₀ hp]
      simp only [mul_assoc]
      rw [← Finset.mul_sum, Int.cast_mul, mul_assoc, grid_scaled_slot_sum hn, Int.cast_natCast]
      exact mul_le_mul_of_nonneg_left
        (mul_le_mul_of_nonneg_right (mem_weightAtMost_iff.1 hR a ha) (by positivity))
        (Nat.cast_nonneg _)
  have h' := weightAtMost_of_filtration (fun _ : Fin d => le_rfl) h
  rw [indicator_univ] at h'
  refine mem_weightAtMost_iff.2 fun a ha =>
    (mem_weightAtMost_iff.1 h' a ha).trans ?_
  rw [div_le_iff₀ (by positivity), ← le_div_iff₀ hp]
  exact Int.floor_le _

end UpperWeight

end RationalAbcReading.Elimination
