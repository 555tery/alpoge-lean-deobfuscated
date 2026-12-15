/- Reading edition
Combines digit expansions modulo pⁿ with distance estimates for finite box sums and
averages to derive the continuity bound for a single Witt row.
-/

import P.NumberFields.W.WittShearsUnitsAndFrameContinuity

open scoped NNReal BigOperators
noncomputable section
namespace ArithmeticCore.NumberFields.AuxiliaryEstimates.Frames2
open AuxiliaryTheory AuxiliaryTheory.EffectiveMixedShimuraModelForm MetricCone ArithmeticCore.NumberFields
    ArithmeticCore.NumberFields.AuxiliaryEstimates
open AuxiliaryTheory.PrimeCoordinates (PrimeFieldClosure)

namespace SingleRowBoundOfAveraging

section Witt
variable {p : ℕ} [Fact p.Prime]

theorem coeff_zero_eq_of_prime_pow_dvd_sub {x y : ResidueClosureWittVectors p} {n : ℕ} (hn : 0 < n) (h : (p :
    ResidueClosureWittVectors p) ^ n ∣ x - y) :
    x.coeff 0 = y.coeff 0 := by
  obtain ⟨z, hz⟩ := h
  have e := congrArg WittVector.constantCoeff hz
  rw [map_sub, map_mul, map_pow, map_natCast, CharP.cast_eq_zero, zero_pow hn.ne', zero_mul,
      sub_eq_zero,
    WittVector.constantCoeff_apply, WittVector.constantCoeff_apply] at e
  exact e

theorem isFrame_of_prime_pow_congr {A σ : Type} {w w' : Matrix σ A (ResidueClosureWittVectors p)} (hw : IsFrame2 w) {n : ℕ}
    (hn : 0 < n)
    (h : ∀ α l, (p : ResidueClosureWittVectors p) ^ n ∣ w α l - w' α l) : IsFrame2 w' := by
  have e : (fun α l => (w α l).coeff 0) = fun α l => (w' α l).coeff 0 := by
    funext α l
    exact coeff_zero_eq_of_prime_pow_dvd_sub hn (h α l)
  unfold IsFrame2
  rw [← e]
  exact hw

theorem isFrame_singleRowMatrix_of_eq_one {A : Type} {r : A → ResidueClosureWittVectors p} (a : A) (ha : r a = 1) :
    IsFrame2 (singleRowMatrix r) := by
  refine linearIndependent_unique_iff.2 fun h => ?_
  have := congrFun h a
  simp [singleRowMatrix, ha] at this

theorem exists_digit_row_with_sum_identity (hEAux5 : teichmullerExpansionModPow) {A : Type} [Fintype A] [DecidableEq A] (n : ℕ)
    (r : A → ResidueClosureWittVectors p) :
    ∃ (L : ℕ) (k : Fin L → A) (c : Fin L → ℕ) (t : Fin L → PrimeFieldClosure p),
      (∀ a, (p : ResidueClosureWittVectors p) ^ n ∣ r a - teichmullerDigitRow k c t a) ∧ ∀ f : A → ℝ, ∑ q, f (k q) = n * ∑ a,
          f a := by
  choose T hT using fun a => hEAux5 p n (r a)
  let e := Fintype.equivFin (A × Fin n)
  refine ⟨Fintype.card (A × Fin n), fun q => (e.symm q).1, fun q => (e.symm q).2,
    fun q => T (e.symm q).1 (e.symm q).2, fun a => ?_, fun f => ?_⟩
  · have hs : teichmullerDigitRow (fun q => (e.symm q).1) (fun q => ((e.symm q).2 : ℕ))
        (fun q => T (e.symm q).1 (e.symm q).2) a =
        ∑ c ∈ Finset.range n, (p : ResidueClosureWittVectors p) ^ c * WittVector.teichmuller p (T a c) := by
      simp only [teichmullerDigitRow, Finset.sum_apply]
      rw [Equiv.sum_comp e.symm (fun q : A × Fin n =>
        (Pi.single q.1 ((p : ResidueClosureWittVectors p) ^ (q.2 : ℕ) * WittVector.teichmuller p (T q.1 q.2)) : A →
            ResidueClosureWittVectors p) a),
        Fintype.sum_prod_type, Finset.sum_eq_single a, ← Fin.sum_univ_eq_sum_range]
      · simp
      · intro b _ hb
        simp [Ne.symm hb]
      · simp
    rw [hs]
    exact hT a
  · rw [Equiv.sum_comp e.symm (fun q : A × Fin n => f q.1), Fintype.sum_prod_type]
    simp [Finset.mul_sum]

end Witt

section Cone
variable {X : Type} [MetricSpace X] [MetricCone X] [CompleteCATZeroSpace X]

theorem dist_finset_box_sum_le {σ : Type} (s : Finset σ) (u v : σ → X) :
    dist (PrimeCoordinates.coneSum s u) (PrimeCoordinates.coneSum s v) ≤ ∑ i ∈ s, dist (u i) (v i) := by
  unfold PrimeCoordinates.coneSum
  rw [← Finset.sum_map_toList s fun i => dist (u i) (v i)]
  generalize s.toList = m
  induction m with
  | nil => simp
  | cons a m ih =>
    simp only [List.map_cons, List.foldr_cons, List.sum_cons]
    exact (dist_box_eq_of_compatible _ _ _ _).trans (add_le_add le_rfl ih)

theorem dist_box_average_le2 {N : ℕ} (x y : Fin (N + 1) → X) {D : ℝ} (h : ∀ i, dist (x i) (y i) ≤ D) :
    dist (PrimeCoordinates.coneSum Finset.univ fun i => ((N + 1 : ℕ) : ℝ≥0)⁻¹ • x i)
      (PrimeCoordinates.coneSum Finset.univ fun i => ((N + 1 : ℕ) : ℝ≥0)⁻¹ • y i) ≤ D := by
  refine (dist_finset_box_sum_le _ _ _).trans ?_
  simp only [MetricCone.dist_smul_smul]
  calc ∑ i, (((N + 1 : ℕ) : ℝ≥0)⁻¹ : ℝ≥0) * dist (x i) (y i)
      ≤ ∑ _i : Fin (N + 1), (((N + 1 : ℕ) : ℝ≥0)⁻¹ : ℝ≥0) * D :=
        Finset.sum_le_sum fun i _ => mul_le_mul_of_nonneg_left (h i) (by positivity)
    _ = D := by
        rw [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul, ← mul_assoc]
        push_cast
        field_simp

end Cone

theorem le_of_vanishing_sq_errors {d D B : ℝ}
    (h : ∀ N : ℕ, ∃ a b : ℝ, d ≤ a + D + b ∧ a ^ 2 * ((N : ℝ) + 1) ≤ B ∧ b ^ 2 * ((N : ℝ) + 1) ≤
        B) : d ≤ D := by
  by_contra hlt
  rw [not_le] at hlt
  have he : 0 < d - D := by linarith
  obtain ⟨N, hN⟩ := exists_nat_gt (4 * B / (d - D) ^ 2)
  obtain ⟨a, b, hd, ha, hb⟩ := h N
  have h0 : (d - D) ^ 2 ≤ (a + b) ^ 2 := pow_le_pow_left₀ he.le (by linarith) 2
  have h1 : (d - D) ^ 2 ≤ 2 * a ^ 2 + 2 * b ^ 2 := by nlinarith [sq_nonneg (a - b)]
  have hs : (0 : ℝ) < N + 1 := by positivity
  have h2 := mul_le_mul_of_nonneg_right h1 hs.le
  rw [div_lt_iff₀ (by positivity)] at hN
  nlinarith

section Rule
variable {p : ℕ} [Fact p.Prime] [NeZero p] {W : PrimeCoordinates.ResidueClosureModel p} {n : ℕ} {ζ : PrimePowerCombination W n}
  {ξ : WittFrameCombination W n}

theorem single_row_zero_left_eq (hT : WittFrameBaseLaws ζ ξ) {A B : Type} [Fintype A] [DecidableEq A] [Fintype B]
    [DecidableEq B]
    (Z : A → SampleDomain → ZMod (p ^ n)) (V : B → SampleDomain → ZMod (p ^ n)) (hSumNondeg3 : Uniform2 fun ω α => Sum.elim Z V α ω)
    (g : B → ResidueClosureWittVectors p) (hg : IsFrame2 (singleRowMatrix g)) (a : Unit × Fin n → ℝ≥0) :
    ξ (Sum.elim Z V) (singleRowMatrix (Sum.elim 0 g)) a = ξ V (singleRowMatrix g) a := by
  have hV : Uniform2 fun ω b => V b ω := hSumNondeg3.reindex3 (i := Sum.inr) Sum.inr_injective
  let M : Matrix B (A ⊕ B) ℤ := Matrix.of fun b γ => if γ = Sum.inr b then 1 else 0
  have hSumElim : ∀ b ω, ∑ γ, (M b γ : ZMod (p ^ n)) * Sum.elim Z V γ ω = V b ω := by
    intro b ω
    simp [M]
  have hMatMapEq : singleRowMatrix g * M.map (Int.cast : ℤ → ResidueClosureWittVectors p) = singleRowMatrix (Sum.elim 0 g) := by
    refine Matrix.ext fun u γ => ?_
    rcases γ with γ | γ <;> simp [M, singleRowMatrix, Matrix.mul_apply, Matrix.map_apply, Matrix.of_apply]
  have h := hT.pull (Sum.elim Z V) M (singleRowMatrix g) a hSumNondeg3 (by simp only [hSumElim]; exact hV) hg
  simp only [hSumElim, hMatMapEq] at h
  exact h.symm

omit [NeZero p] in
theorem single_row_eq_auxiliaryWittRow {A B : Type} [DecidableEq A] [DecidableEq B] (b : B) (k : A) (c : ℕ)
    (t : PrimeFieldClosure p) :
    singleRowMatrix (Sum.elim (Pi.single k ((p : ResidueClosureWittVectors p) ^ c * WittVector.teichmuller p t))
        (Pi.single b 1)) =
      teichmullerPairRow b k c t := by
  refine Matrix.ext fun u x => ?_
  rcases x with x | x <;> simp [singleRowMatrix, teichmullerPairRow, Pi.single_apply]

theorem dist_auxiliaryRowBoxSum_le_sum (hT : WittFrameBaseLaws ζ ξ) {A : Type} [Fintype A] [DecidableEq A]
    (Z Z' : A → SampleDomain → ZMod (p ^ n))
    {N L : ℕ} (V : Fin (N + 1) × Fin L → SampleDomain → ZMod (p ^ n)) (hSumNondeg3 : Uniform2 fun ω α => Sum.elim Z V α ω)
    (hNondegenerate6 : Uniform2 fun ω α => Sum.elim Z' V α ω) (hL : 0 < L) (k : Fin L → A) (c : Fin L → ℕ)
    (t : Fin L → PrimeFieldClosure p)
    (j : Fin n) (i : Fin (N + 1)) {D : Fin L → ℝ}
    (hD : ∀ q, dist (ξ (Sum.elim Z V) (teichmullerPairRow (i, q) (k q) (c q) (t q)) (Pi.single ((), j) 1))
      (ξ (Sum.elim Z' V) (teichmullerPairRow (i, q) (k q) (c q) (t q)) (Pi.single ((), j) 1)) ≤ D q) :
    dist (auxiliaryRowBoxSum ξ Z V k c t j i) (auxiliaryRowBoxSum ξ Z' V k c t j i) ≤ ∑ q, D q := by
  have hg := isFrame_singleRowMatrix_of_eq_one
    (r := fun q : Fin (N + 1) × Fin L => if q.1 = i then (1 : ResidueClosureWittVectors p) else 0) (i, ⟨0, hL⟩) (by simp)
  unfold auxiliaryRowBoxSum
  beta_reduce
  rw [single_row_zero_left_eq hT Z V hSumNondeg3 _ hg, single_row_zero_left_eq hT Z' V hNondegenerate6 _ hg]
  refine (dist_box_eq_of_compatible _ _ _ _).trans ?_
  rw [dist_self, zero_add]
  refine (dist_finset_box_sum_le _ _ _).trans (Finset.sum_le_sum fun q _ => ?_)
  rw [single_row_eq_auxiliaryWittRow]
  exact hD q

end Rule

end SingleRowBoundOfAveraging

theorem single_row_bound_of_averaging : SingleRowBoundOfAveraging := by
  intro hlim hEAux5 hIntegralZero hVanish p _ _ W n ζ ξ κ hn hp hex hT hfr κ₁ l hz A _ _ Z Z' v j fibreInterpInt hZ' hv2
  beta_reduce at hfr hz ⊢
  obtain ⟨L, k, c, t, htSpec, hsum⟩ := SingleRowBoundOfAveraging.exists_digit_row_with_sum_identity hEAux5 n (v ())
  have hcong : ∀ α q, (p : ResidueClosureWittVectors p) ^ n ∣ v α q - singleRowMatrix (teichmullerDigitRow k c t) α q :=
      fun _ q => htSpec q
  have hv' : IsFrame2 (singleRowMatrix (teichmullerDigitRow k c t)) := SingleRowBoundOfAveraging.isFrame_of_prime_pow_congr hv2 hn hcong
  have hL : 0 < L := by
    rcases Nat.eq_zero_or_pos L with h | h
    · subst h
      exact absurd (funext fun q => by simp [singleRowMatrix, teichmullerDigitRow]) (hv'.ne_zero ())
    · exact h
  rw [hT.congr Z v _ _ fibreInterpInt hv2 hcong, hT.congr Z' v _ _ hZ' hv2 hcong]
  have e : 4 * ((l : ℝ) * n) * ∑ α, √(PrimeCoordinates.H fun ω => Z α ω - Z' α ω) =
      ∑ q, 4 * (l : ℝ) * √(PrimeCoordinates.H fun ω => Z (k q) ω - Z' (k q) ω) := by
    rw [hsum fun α => 4 * (l : ℝ) * √(PrimeCoordinates.H fun ω => Z α ω - Z' α ω), ← Finset.mul_sum]
    ring
  rw [e]
  refine SingleRowBoundOfAveraging.le_of_vanishing_sq_errors (B := L * ((j : ℝ) + 1) * κ) fun N => ?_
  obtain ⟨V, hSumNondeg3, hNondegenerate6, hVSpec⟩ := hT.remove_basic_tensor (B := Fin (N + 1) × Fin L) Z Z' fibreInterpInt hZ'
  have h1 := hIntegralZero p W n ζ ξ κ hfr Z N L V k c t j hSumNondeg3 hv'
  have h2 := hIntegralZero p W n ζ ξ κ hfr Z' N L V k c t j hNondegenerate6 hv'
  have hN : (0 : ℝ) < N + 1 := by positivity
  rw [le_div_iff₀ hN] at h1 h2
  have hmid := SingleRowBoundOfAveraging.dist_box_average_le2 (auxiliaryRowBoxSum ξ Z V k c t j)
      (auxiliaryRowBoxSum ξ Z' V k c t j) fun i =>
    SingleRowBoundOfAveraging.dist_auxiliaryRowBoxSum_le_sum hT Z Z' V hSumNondeg3 hNondegenerate6 hL k c t j i
      (D := fun q => 4 * (l : ℝ) * √(PrimeCoordinates.H fun ω => Z (k q) ω - Z' (k q) ω)) fun q =>
        hVanish hlim p W n ζ ξ κ hn hp hex hT hfr κ₁ l hz Z Z' V hSumNondeg3 hNondegenerate6 hVSpec (i, q) (k q)
            (c q) (t q) j
  refine ⟨_, _, ?_, h1, h2⟩
  refine (dist_triangle4 _ _ _ _).trans (add_le_add (add_le_add le_rfl hmid)
      (le_of_eq (dist_comm _ _)))

end ArithmeticCore.NumberFields.AuxiliaryEstimates.Frames2
