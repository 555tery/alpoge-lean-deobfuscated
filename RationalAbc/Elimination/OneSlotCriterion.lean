import RationalAbc.Elimination.OneSlotGrid
import RationalAbc.Elimination.IdealPowerDerivative
import RationalAbc.Membership.Weights

/-!
# One-slot zero criterion for all Witt levels

Original mathematics: Alpöge–Anonymous–Claude, project 11.
Raise the polynomial to a sufficiently large power and round its upper
weight and derivative budget. The level-zero reduction produces a nonzero
polynomial in a controlled ideal power; the derivative bound preserves
vanishing at every grid point. The level-zero grid criterion then gives a
contradiction. The level-zero reduction is still an explicit hypothesis.
-/

open MvPolynomial Finsupp
open RationalAbcReading.WeightedCount.Support RationalAbcReading.Auxiliary
open RationalAbcReading.WeightedPoint RationalAbcReading.Certificates
open RationalAbcReading.Membership

noncomputable section
namespace RationalAbcReading.Elimination

-- Project 11 · P.M18430 · line 7
def gridBound (d n M : ℕ) : ℕ := (n - 1).factorial * (2 * n * d * M + 1) ^ n

-- Project 11 · P.M18430 · lines 20–23
def GridZeroCriterion (d : ℕ) : Prop :=
  ∀ (n M p : ℕ) [Fact p.Prime], gridBound d n M < p → ∀ (K : Type) [Field K] [IsAlgClosed K] [CharP K p] (θ : ℝ)
    (Q : WittCoordinatePolynomial K (constantDepth d n)), 0 < θ → Q ∈ weightAtMost p _ K 1 (M * θ) →
    (∀ ω : Fin d → ℤ, (∀ i, 0 ≤ ω i ∧ ω i ≤ gridBound d n M) → Q ∈ vanishingAt _ K (integerWittPoint p K ω) 1 θ) → Q = 0

-- Project 11 · P.M00775 · lines 58–62
def LevelZeroReduction : Prop :=
  ∀ (p : ℕ) [Fact p.Prime] (K : Type) [Field K] [IsAlgClosed K] [CharP K p] (r m : ℕ) (Q : WittCoordinatePolynomial K (constantDepth r (m + 1)))
    (γ δ e : ℕ), Q ≠ 0 → Q ∈ weightAtMost p _ K 1 γ → 0 < δ → δ ≤ γ → γ + 1 ≤ e * δ → (r * m).factorial * e ^ (r * m) ≤ p →
    ∃ (ρ : ℕ) (R : WittCoordinatePolynomial K (constantDepth r (m + 1))), 0 < ρ ∧ R ≠ 0 ∧ R ∈ supported K {v | v.1.2 = 0} ∧
      R ∈ derivativeIdeal p ((2 * (r * m) + 1) * δ) Q ^ ρ ∧ R ∈ weightAtMost p _ K 1 (γ * (r * m).factorial * e ^ (r * m) * ρ : ℕ)

-- Project 11 · P.M00775 · line 90
def OneSlotCriterionReduction : Prop := LevelZeroReduction → IdealPowerDerivativeBound → OneSlotGridVanishing → GridZeroCriterion 1

section Vanishing
variable {p : ℕ} [Fact p.Prime] {ι : Type} {dep : ι → ℕ} {K : Type} [Field K]
    {Q R : WittCoordinatePolynomial K dep} {ω : ι → ℝ} {γ γ' : ℝ}

-- Project 11 · P.M28137 · line 93
theorem mem_weightAbove_iff : Q ∈ weightAbove p dep K ω γ ↔
    ∀ a ∈ Q.support, γ < indexWeight p ω a := Iff.rfl

-- Project 11 · P.M28137 · lines 113–116
theorem mul_mem_weightAbove (h : Q ∈ weightAbove p dep K ω γ)
    (h' : R ∈ weightAtLeast p dep K ω γ') :
    Q * R ∈ weightAbove p dep K ω (γ + γ') := by
  intro a ha
  obtain ⟨b, hb, c, hc, rfl⟩ := support_product ha
  exact (add_lt_add_of_lt_of_le (mem_weightAbove_iff.1 h b hb)
    (mem_weightAtLeast_iff.1 h' c hc)).trans_eq (indexWeight_add ω b c).symm

-- Project 11 · P.M28137 · lines 197–201 · adapted
theorem mem_vanishingAt_iff {y : WittFamily p ι K} :
    Q ∈ vanishingAt dep K y ω γ ↔ ∀ I : WittMultiIndex dep,
      indexWeight p ω I ≤ γ → evalWitt K dep y (wittDerivative p K I Q) = 0 := by
  change translateWitt dep K y Q ∈ weightAbove p dep K ω γ ↔ _
  rw [mem_weightAbove_iff]
  refine forall_congr' fun I => ?_
  rw [MvPolynomial.mem_support_iff]
  have hcoeff : (translateWitt dep K y Q).coeff I =
      evalWitt K dep y (wittDerivative p K I Q) :=
    evalWitt_derivative y I Q
  rw [hcoeff, ← not_le, not_imp_not]

end Vanishing

variable {p : ℕ} [Fact p.Prime] {K : Type} [Field K] {n : ℕ}

-- Project 11 · P.M93701 · lines 10–28 · adapted
private theorem zero_of_weight_zero_and_vanishing {Q : WittCoordinatePolynomial K (constantDepth 1 n)} {y : WittFamily p (Fin 1) K} {θ : ℝ} (hθ : 0 < θ)
    (hQ : Q ∈ weightAtMost p _ K 1 0) (hy : Q ∈ vanishingAt _ K y 1 θ) : Q = 0 := by
  have hC : Q = C (Q.coeff 0) := by
    refine totalDegree_eq_zero_iff_eq_C.1 ((totalDegree_eq_zero_iff _ _).2 fun a ha v => ?_)
    by_contra hv
    have h1 := mem_weightAtMost_iff.1 hQ a ha
    have h2 : (a v : ℝ) * coordWeight p v ≤ indexWeight p 1 a := by
      rw [indexWeight, Finsupp.weight_apply, Finsupp.sum]
      have hmem : v ∈ a.support := Finsupp.mem_support_iff.2 hv
      refine le_trans (le_of_eq ?_) (Finset.single_le_sum
        (f := fun i => a i • ((1 : Fin 1 → ℝ) i.1.1 * coordWeight p i)) (fun i _ => ?_) hmem)
      · simp [nsmul_eq_mul]
      · exact nsmul_nonneg (by simpa using (coordWeight_pos (p := p) i).le) _
    have h3 : 0 < (a v : ℝ) * coordWeight p v :=
      mul_pos (Nat.cast_pos.2 (Nat.pos_of_ne_zero hv)) (coordWeight_pos v)
    linarith
  have h0 := (mem_vanishingAt_iff.1 hy) 0 (by simpa [indexWeight] using hθ.le)
  rw [derivative_zero, Module.End.one_apply, hC, evalWitt, aeval_C, Algebra.algebraMap_self, RingHom.id_apply] at h0
  rw [hC, h0, C_0]

-- Project 11 · P.M93701 · lines 30–36 · adapted
private theorem pow_mem_weightAtMost {ι : Type} {dep : ι → ℕ} {Q : WittCoordinatePolynomial K dep} {γ : ℝ} (h : Q ∈ weightAtMost p dep K 1 γ) {k : ℕ}
    (hk : 1 ≤ k) : Q ^ k ∈ weightAtMost p dep K 1 (k * γ) := by
  induction k, hk using Nat.le_induction with
  | base => simpa using h
  | succ k _ ih =>
    rw [pow_succ, Nat.cast_succ, add_mul, one_mul]
    exact mul_mem_weightAtMost ih h

-- Project 11 · P.M93701 · lines 38–44 · adapted
private theorem pow_mem_weightAbove {ι : Type} {dep : ι → ℕ} {Q : WittCoordinatePolynomial K dep} {θ : ℝ} (h : Q ∈ weightAbove p dep K 1 θ) {k : ℕ}
    (hk : 1 ≤ k) : Q ^ k ∈ weightAbove p dep K 1 (k * θ) := by
  induction k, hk using Nat.le_induction with
  | base => simpa using h
  | succ k _ ih =>
    rw [pow_succ, Nat.cast_succ, add_mul, one_mul]
    exact mul_mem_weightAbove ih (mem_weightAtLeast_iff.2 fun a ha => (mem_weightAbove_iff.1 h a ha).le)

-- Project 11 · P.M93701 · lines 46–129 · adapted
theorem one_slot_zero_criterion_of_reduction : OneSlotCriterionReduction := by
  intro hReduce hI hL n M p _ hB K _ _ _ θ Q hθ hQ hGrid
  have hg0 : ∀ i, (0 : ℤ) ≤ (0 : Fin 1 → ℤ) i ∧ (0 : Fin 1 → ℤ) i ≤ gridBound 1 n M := fun _ =>
    ⟨le_rfl, Nat.cast_nonneg _⟩
  rcases Nat.eq_zero_or_pos n with rfl | hn
  · have : IsEmpty (WittCoordIdx (constantDepth 1 0)) := ⟨fun v => Nat.not_lt_zero _ v.2⟩
    refine zero_of_weight_zero_and_vanishing hθ (mem_weightAtMost_iff.2 fun a _ => ?_) (hGrid 0 hg0)
    rw [Subsingleton.elim a 0]
    simp [indexWeight]
  rcases Nat.eq_zero_or_pos M with rfl | hM
  · exact zero_of_weight_zero_and_vanishing hθ (by simpa using hQ) (hGrid 0 hg0)
  obtain ⟨m, rfl⟩ : ∃ m, n = m + 1 := ⟨n - 1, by omega⟩
  by_contra hNonzero
  set N : ℝ := 2 * ((m : ℝ) + 1) with hN
  have hNpos : 0 < N := by positivity
  have hM1 : (1 : ℝ) ≤ M := by exact_mod_cast hM
  obtain ⟨i, hi⟩ : ∃ i : ℕ, N * M + 3 ≤ i * θ / N := by
    refine ⟨⌈(N * M + 3) * N / θ⌉₊, ?_⟩
    rw [le_div_iff₀ hNpos, ← div_le_iff₀ hθ]
    exact Nat.le_ceil _
  set x : ℝ := i * θ / N with hx
  have hNx : N * x = i * θ := by rw [hx]; field_simp
  have hx0 : 0 ≤ x := by linarith [show (0 : ℝ) ≤ N * M by positivity]
  have hi1 : 1 ≤ i := by
    by_contra h
    have : i = 0 := by omega
    rw [hx, this] at hi
    simp at hi
    linarith [show (0 : ℝ) ≤ N * M by positivity]
  set δ := ⌊x⌋₊ with hδ
  set γ := ⌈(M : ℝ) * (i * θ)⌉₊ with hγ
  obtain ⟨e, he⟩ : ∃ e, e = 2 * (m + 1) * M + 1 := ⟨_, rfl⟩
  have heR : (e : ℝ) = N * M + 1 := by rw [he, hN]; push_cast; ring
  have hFloorLe : (δ : ℝ) ≤ x := Nat.floor_le hx0
  have hFloorLt : x - 1 < δ := Nat.sub_one_lt_floor x
  have hCeilLe : (M : ℝ) * (i * θ) ≤ γ := Nat.le_ceil _
  have hCeilLt : (γ : ℝ) < M * (i * θ) + 1 := Nat.ceil_lt_add_one (by positivity)
  have hδ1 : 0 < δ := Nat.le_floor (by push_cast; linarith [show (0 : ℝ) ≤ N * M by positivity])
  have hDeltaGamma : δ ≤ γ := by
    have h1 : x ≤ N * x := le_mul_of_one_le_left hx0 (by rw [hN]; linarith [(Nat.cast_nonneg m : (0 : ℝ) ≤ m)])
    have h2 : i * θ ≤ (M : ℝ) * (i * θ) := le_mul_of_one_le_left (by positivity) hM1
    exact_mod_cast hFloorLe.trans (h1.trans (hNx.le.trans (h2.trans hCeilLe)))
  have hBox : γ + 1 ≤ e * δ := by
    have h1 : (e : ℝ) * (x - 1) < e * δ := mul_lt_mul_of_pos_left hFloorLt (by rw [heR]; positivity)
    have h2 : (e : ℝ) * (x - 1) = M * (i * θ) + x - (N * M + 1) := by rw [heR, ← hNx]; ring
    have : ((γ + 1 : ℕ) : ℝ) < (e * δ : ℕ) := by push_cast; linarith
    exact_mod_cast this.le
  have hBe : gridBound 1 (m + 1) M = m.factorial * e ^ (m + 1) := by simp [gridBound, he]
  have hp : (1 * m).factorial * e ^ (1 * m) ≤ p := by
    rw [one_mul]
    refine le_trans ?_ (hBe ▸ hB).le
    exact Nat.mul_le_mul_left _ (Nat.pow_le_pow_right (by omega) (by omega))
  have hQi : Q ^ i ∈ weightAtMost p _ K 1 (γ : ℝ) := by
    refine mem_weightAtMost_iff.2 fun a ha => (mem_weightAtMost_iff.1 (pow_mem_weightAtMost hQ hi1) a ha).trans ?_
    calc (i : ℝ) * (M * θ) = M * (i * θ) := by ring
      _ ≤ γ := hCeilLe
  obtain ⟨ρ, R, hρ, hR0, hRs, hIdealPower, hRWeight⟩ :=
    hReduce p K 1 m (Q ^ i) γ δ e (pow_ne_zero _ hNonzero) hQi hδ1 hDeltaGamma hBox hp
  refine hR0 (hL p K m (gridBound 1 (m + 1) M) (ρ * δ) R hB (by positivity) hRs ?_ fun ω hω => ?_)
  · refine mem_weightAtMost_iff.2 fun a ha => (mem_weightAtMost_iff.1 hRWeight a ha).trans ?_
    have hGammaBound : γ ≤ e * δ := by omega
    have : γ * (1 * m).factorial * e ^ (1 * m) * ρ ≤ gridBound 1 (m + 1) M * (ρ * δ) := by
      rw [hBe, one_mul]
      calc γ * m.factorial * e ^ m * ρ ≤ e * δ * m.factorial * e ^ m * ρ := by gcongr
        _ = m.factorial * e ^ (m + 1) * (ρ * δ) := by ring
    exact_mod_cast this
  ·
    set q := RingHom.ker (evalWitt K (constantDepth 1 (m + 1)) (integerWittPoint p K ω)) with hq
    have hPowerVanish : Q ^ i ∈ vanishingAt _ K (integerWittPoint p K ω) 1 (i * θ) := by
      refine Submodule.mem_comap.2 ?_
      rw [AlgHom.toLinearMap_apply, map_pow]
      exact pow_mem_weightAbove (Submodule.mem_comap.1 (hGrid ω hω)) hi1
    have hIdealLe : ∀ c : ℝ, c ≤ i * θ → derivativeIdeal p c (Q ^ i) ≤ q := by
      intro c hc
      refine Ideal.span_le.2 ?_
      rintro _ ⟨I, hI, rfl⟩
      exact RingHom.mem_ker.2 ((mem_vanishingAt_iff.1 hPowerVanish) I (hI.trans hc))
    have hc : ((2 * (((1 : ℕ) : ℝ) * m) + 1) * δ : ℝ) + δ ≤ i * θ := by
      have h1 := mul_le_mul_of_nonneg_left hFloorLe hNpos.le
      calc _ = N * δ := by rw [hN]; push_cast; ring
        _ ≤ N * x := h1
        _ = i * θ := hNx
    have hix := hI p K 1 (m + 1) q (Q ^ i) R _ δ ρ hρ (hIdealLe _ hc) hIdealPower
    exact mem_vanishingAt_iff.2 fun I hI' => RingHom.mem_ker.1 (hix I hI')

-- The derivative-ideal power estimate and the level-zero grid theorem
-- are already standalone candidates. The support reduction remains open.
theorem one_slot_zero_criterion (reduce : LevelZeroReduction) : GridZeroCriterion 1 :=
  one_slot_zero_criterion_of_reduction reduce ideal_power_derivative_bound one_slot_grid_vanishing

end RationalAbcReading.Elimination
