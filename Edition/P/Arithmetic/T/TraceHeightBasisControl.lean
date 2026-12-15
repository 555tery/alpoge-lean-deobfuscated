/- Reading edition
Combines trace coefficient bounds and coordinate reconstruction matrices to control a
basis by an integer whose logarithm grows linearly with the trace height bound.
-/

module
public import P.Arithmetic.E.EisensteinMonomialCoordinateInversion
public import P.Arithmetic.F.FrameTraceAndMonomialBounds
public import P.Arithmetic.B.BoundedLatticeBasisMinima

@[expose] public section

noncomputable section

open Polynomial IntermediateField Module NumberField IsDedekindDomain StatementData
open scoped Polynomial.Bivariate

namespace ArithmeticCore.FrobeniusProjectiveFiltration

variable {F K : Type} [Field F] [NumberField F] [Field K] [Algebra F K] {Φ : Type}

private def basisControlFactor (m n D B : ℕ) : ℕ :=
  n.factorial ^ (n + 1) * ((m + 1) * (⌈lagrangeCoeffConstant B⌉₊ + 1) * (n + 1) * (n ^ 2 * 2 ^ n * (n * D + 1) + 1) ^ (n + 1))

private theorem factorial_pow_dvd_basis_control {m n D B j : ℕ} (hj : j ≤ n + 1) :
    n.factorial ^ j ∣ basisControlFactor m n D B :=
  (pow_dvd_pow _ hj).mul_right _

private theorem valuation_nat_cast_le_one (l : HeightOneSpectrum (𝓞 F)) (q : ℕ) : l.valuation F (q : F) ≤ 1 := by
  simpa using l.valuation_le_one (q : 𝓞 F)

private theorem basis_control_factor_bounds (m n D B N₁ N₂ : ℕ) (hN₁ : 0 < N₁) (hN₂ : 0 < N₂) :
    max 1 ((n : ℝ) ^ 2 * 2 ^ n * ((n * D + 1) * N₁)) ≤ ((basisControlFactor m n D B * N₁ ^ (n + 1) * N₂ : ℕ) : ℝ) ∧
      (m : ℝ) * ((N₂ : ℝ) * (lagrangeCoeffConstant B * n * max 1 ((n : ℝ) ^ 2 * 2 ^ n * ((n * D + 1) * N₁)) ^ (n - 1))) ≤
        ((basisControlFactor m n D B * N₁ ^ (n + 1) * N₂ : ℕ) : ℝ) := by
  set A : ℝ := max 1 ((n : ℝ) ^ 2 * 2 ^ n * ((n * D + 1) * N₁))
  set Q : ℕ := n ^ 2 * 2 ^ n * (n * D + 1) + 1
  set R : ℕ := (m + 1) * (⌈lagrangeCoeffConstant B⌉₊ + 1) * (n + 1) * Q ^ (n + 1)
  have hQ : 1 ≤ Q := Nat.le_add_left _ _
  have hR : Q ^ (n + 1) ≤ R := Nat.le_mul_of_pos_left _ (by positivity)
  have hRs : R ≤ basisControlFactor m n D B := Nat.le_mul_of_pos_left _ (by positivity)
  have hN₁' : (1 : ℝ) ≤ N₁ := by exact_mod_cast hN₁
  have hA : A ≤ (Q * N₁ : ℕ) := by
    refine max_le (by exact_mod_cast Nat.one_le_iff_ne_zero.2 (by positivity)) ?_
    simp only [Q]; push_cast; nlinarith [show (0 : ℝ) ≤ (n : ℝ) ^ 2 * 2 ^ n * (n * D + 1) by positivity]
  have hNUpper : Q * N₁ ≤ Q ^ (n + 1) * N₁ ^ (n + 1) :=
    Nat.mul_le_mul (Nat.le_self_pow (by omega) _) (Nat.le_self_pow (by omega) _)
  have hImage : Q * N₁ ≤ basisControlFactor m n D B * N₁ ^ (n + 1) * N₂ :=
    (hNUpper.trans (Nat.mul_le_mul_right _ (hR.trans hRs))).trans (Nat.le_mul_of_pos_right _ hN₂)
  refine ⟨hA.trans (by exact_mod_cast hImage), ?_⟩
  have hPowActMem : A ^ (n - 1) ≤ (Q : ℝ) ^ (n + 1) * (N₁ : ℝ) ^ (n + 1) := by
    refine (pow_le_pow_left₀ (zero_le_one.trans (le_max_left _ _)) hA _).trans ?_
    rw [← mul_pow]
    exact_mod_cast Nat.pow_le_pow_right (Nat.mul_pos (by omega) hN₁) (by omega)
  have hν : lagrangeCoeffConstant B ≤ ⌈lagrangeCoeffConstant B⌉₊ + 1 := by linarith [Nat.le_ceil (lagrangeCoeffConstant B)]
  have h0 : 0 ≤ lagrangeCoeffConstant B := zero_le_one.trans (one_le_lagrangeCoeffConstant B)
  calc (m : ℝ) * (N₂ * (lagrangeCoeffConstant B * n * A ^ (n - 1)))
      ≤ ((m : ℝ) + 1) * (N₂ * (((⌈lagrangeCoeffConstant B⌉₊ : ℝ) + 1) * ((n : ℝ) + 1) * ((Q : ℝ) ^ (n + 1) * (N₁ : ℝ) ^ (n + 1)))) := by
        gcongr <;> first | assumption | linarith
    _ = (R * N₁ ^ (n + 1) * N₂ : ℕ) := by simp only [R]; push_cast; ring
    _ ≤ (basisControlFactor m n D B * N₁ ^ (n + 1) * N₂ : ℕ) := by gcongr

private theorem basis_control_of_trace_and_inverse [Finite Φ] {S : FrameSystem F K Φ} {E : Submodule F K}
    {m n D B k : ℕ} {b : Fin m → K} (hB : n * D ≤ B) (hE : S.FrameBounds E k n D) (hli : LinearIndependent F b)
    (hSpan : Submodule.span F (Set.range b) = E) {γ : Φ → Fin m → Fin m → ℕ} {I : Φ → Fin m → ℕ}
    {P : Φ → Matrix (Fin m) (Fin m) F} (hγ : ∀ c r, ∑ a, γ c r a < n)
    (hx : ∀ c (x : Fin m → F) a,
      x a = ∑ r, P c a r * (S.frame c).trivializedProductTraceCoeff k b (γ c r) (I c r) (∑ e, x e • b e))
    {N₁ N₂ : ℕ} (hN₁ : 0 < N₁) (hN₂ : 0 < N₂)
    (h₁ : ∀ (l : HeightOneSpectrum (𝓞 F)) c a (j i : ℕ), j < n →
      l.valuation F (N₁ * ((S.frame c).tracePoly ((S.frame c).triv k (b a) ^ (j + 1))).coeff i) ≤ 1)
    (h₁' : ∀ (v : InfinitePlace F) c a (j i : ℕ), j < n →
      v (((S.frame c).tracePoly ((S.frame c).triv k (b a) ^ (j + 1))).coeff i) ≤ N₁)
    (h₂ : ∀ (l : HeightOneSpectrum (𝓞 F)) c a r, l.valuation F (N₂ * P c a r) ≤ 1)
    (h₂' : ∀ (v : InfinitePlace F) c a r, v (P c a r) ≤ N₂) :
    BoundedLatticeBasis E (S.levelLattice E k) (S.norm B k) (basisControlFactor m n D B * N₁ ^ (n + 1) * N₂) b := by
  have hMul3 : ∀ a, b a ∈ E := fun a => hSpan ▸ Submodule.subset_span (Set.mem_range_self a)
  obtain ⟨hRAux3, hRFour⟩ := basis_control_factor_bounds m n D B N₁ N₂ hN₁ hN₂
  set M := basisControlFactor m n D B * N₁ ^ (n + 1) * N₂ with hM
  have hball : ∀ l a, ((n.factorial * N₁ : ℕ) : F) • b a ∈ S.localLattice E k l := fun l a =>
    FrameSystem.factorial_smul_mem_of_trace_bounds hE (hMul3 a) fun c j i hj => h₁ l c a j i hj
  obtain ⟨q₁, hq₁⟩ : n.factorial * N₁ ∣ M :=
    (mul_dvd_mul (by simpa using factorial_pow_dvd_basis_control (m := m) (D := D) (B := B) (j := 1) (by omega))
      (dvd_pow_self N₁ (Nat.succ_ne_zero n))).mul_right _
  obtain ⟨q₂, hq₂⟩ : N₂ * (n.factorial * N₁) ^ (n - 1) ∣ M := by
    rw [mul_pow, mul_comm N₂, hM]
    exact mul_dvd_mul (mul_dvd_mul (factorial_pow_dvd_basis_control (by omega)) (pow_dvd_pow _ (by omega))) dvd_rfl
  have hnorm : ∀ v a, S.norm B k v (b a) ≤ max 1 ((n : ℝ) ^ 2 * 2 ^ n * ((n * D + 1) * N₁)) := fun v a =>
    FrameSystem.norm_le_of_trace_coeff_bounds hE (hMul3 a) fun c j i hj => h₁' v c a j i hj
  have hMulEvalBound : 0 < basisControlFactor m n D B := by unfold basisControlFactor; positivity
  refine ⟨Nat.mul_pos (Nat.mul_pos hMulEvalBound (pow_pos hN₁ _)) hN₂, hli, hSpan, fun s hs =>
      FrameSystem.mem_of_mem_unit_sublattice hs, fun a => ?_, fun x hxs a => ?_,
    fun v a => (hnorm v a).trans hRAux3, fun v x a => ?_⟩
  · refine FrameSystem.mem_unit_sublattice_iff.2 fun l => ?_
    have : (M : F) • b a = (q₁ : F) • ((n.factorial * N₁ : ℕ) : F) • b a := by
      rw [smul_smul, hq₁]; push_cast; ring_nf
    rw [this]
    exact FrameSystem.smul_mem_local_lattice (valuation_nat_cast_le_one l q₁) (hball l a)
  · have hs := FrameSystem.mem_unit_sublattice_iff.1 hxs
    suffices hVal2 : ∀ l : HeightOneSpectrum (𝓞 F), l.valuation F ((M : F) * x a) ≤ 1 by
      obtain ⟨z, hz⟩ := HeightOneSpectrum.mem_integers_of_valuation_le_one (R := 𝓞 F) F _ hVal2
      exact ⟨z, hz⟩
    intro l
    obtain ⟨c, hc⟩ := S.cellNonempty l
    have hsum : l.valuation F ((N₂ : F) * ((n.factorial * N₁ : ℕ) : F) ^ (n - 1) * x a) ≤ 1 := by
      rw [hx c x a, Finset.mul_sum]
      refine Valuation.map_sum_le _ fun r _ => ?_
      have := FrameSystem.scaled_eisenstein_valuation_le_one (hball l) hc (hs l) (by positivity) (hγ c r) (I c r)
      calc _ = l.valuation F (N₂ * P c a r) * l.valuation F (((n.factorial * N₁ : ℕ) : F) ^ (n - 1) *
            (S.frame c).trivializedProductTraceCoeff k b (γ c r) (I c r) (∑ e, x e • b e)) := by rw [← map_mul]; ring_nf
        _ ≤ 1 := mul_le_one' (h₂ l c a r) this
    have : (M : F) * x a = q₂ * ((N₂ : F) * ((n.factorial * N₁ : ℕ) : F) ^ (n - 1) * x a) := by
      rw [hq₂]; push_cast; ring
    rw [this, map_mul]
    exact mul_le_one' (valuation_nat_cast_le_one l q₂) hsum
  · obtain ⟨c, hc⟩ := S.vertNonempty v
    have hStepEq2 : ∑ i, x i • b i ∈ E := Submodule.sum_mem _ fun i _ => E.smul_mem _ (hMul3 i)
    have hns := FrameSystem.norm_nonneg2 (S := S) (B := B) (k := k) (v := v) (∑ i, x i • b i)
    rw [hx c x a]
    calc v (∑ r, P c a r * _) ≤ ∑ r, v (P c a r * (S.frame c).trivializedProductTraceCoeff k b (γ c r) (I c r) (∑ e, x e • b e)) :=
          v.1.sum_le _ _
      _ ≤ ∑ _r : Fin m, (N₂ : ℝ) * (lagrangeCoeffConstant B * n * max 1 ((n : ℝ) ^ 2 * 2 ^ n * ((n * D + 1) * N₁)) ^ (n - 1) *
            S.norm B k v (∑ i, x i • b i)) := Finset.sum_le_sum fun r _ => by
          rw [map_mul]
          exact mul_le_mul (h₂' v c a r) (FrameSystem.eisenstein_abs_le_of_norm_bounds hE hB hMul3 (le_max_left _ _) (hnorm v) hc hStepEq2
            (hγ c r) (I c r)) (apply_nonneg _ _) (by positivity)
      _ = m * (N₂ * (lagrangeCoeffConstant B * n * max 1 ((n : ℝ) ^ 2 * 2 ^ n * ((n * D + 1) * N₁)) ^ (n - 1))) *
            S.norm B k v (∑ i, x i • b i) := by simp only [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]; ring
      _ ≤ M * S.norm B k v (∑ i, x i • b i) := mul_le_mul_of_nonneg_right hRFour hns

theorem FrameSystem.exists_basis_control_of_trace_height (Φ : Type) [Finite Φ] (m n D B d : ℕ) (hB : n * D ≤ B) : ∃ C : ℝ, 0 ≤ C ∧
    ∀ (F K : Type) [Field F] [NumberField F] [Field K] [Algebra F K] (S : FrameSystem F K Φ) (E : Submodule F K)
      (k : ℕ) (b : Fin m → K) (H : ℝ), finrank ℚ F = d → 0 ≤ H → S.FrameBounds E k n D → LinearIndependent F b →
      Submodule.span F (Set.range b) = E →
      (∀ c (γ : Fin m → ℕ), ∑ a, γ a ≤ n → ∀ i,
        ht (((S.frame c).tracePoly (∏ a, (S.frame c).triv k (b a) ^ γ a)).coeff i) ≤ H) →
      ∃ M : ℕ, Real.log M ≤ C * (H + 1) ∧ BoundedLatticeBasis E (S.levelLattice E k) (S.norm B k) M b := by
  classical
  have := Fintype.ofFinite Φ
  obtain ⟨C₁, hC₁, hCoord⟩ := exists_bounded_eisenstein_inversion m
  have hL := Real.log_natCast_nonneg (basisControlFactor m n D B)
  refine ⟨Real.log (basisControlFactor m n D B) +
    (n + 1) * (d * (Fintype.card (Φ × Fin m × Fin n × Fin (n * D + 1)) + 1) + 1) +
    (d * (Fintype.card (Φ × Fin m × Fin m) + 1) * C₁ + 1), by positivity, ?_⟩
  intro F K _ _ _ _ S E k b H hd hH hE hli hSpan hHeight
  have hMul3 : ∀ a, b a ∈ E := fun a => hSpan ▸ Submodule.subset_span (Set.mem_range_self a)
  have hex : ∀ c, ∃ (γ : Fin m → Fin m → ℕ) (i : Fin m → ℕ) (P : Matrix (Fin m) (Fin m) F),
      (∀ r, ∑ a, γ r a < n) ∧ (∀ a r, ht (P a r) ≤ C₁ * (H + 1)) ∧
        ∀ (x : Fin m → F) a, x a = ∑ r, P a r * (S.frame c).trivializedProductTraceCoeff k b (γ r) (i r) (∑ e, x e • b e) :=
    fun c => hCoord F K (S.frame c) k n D b H hH (hE.degree_le c) hli (fun a => hE.isBounded c _ (hMul3 a)) (hHeight c)
  choose γ I P hγ hP hx using hex
  have hPowBound8 : ∀ c a (j : ℕ), (∏ a', (S.frame c).triv k (b a') ^ (Pi.single a j : Fin m → ℕ) a') =
      (S.frame c).triv k (b a) ^ j := fun c a j => by
    rw [Fintype.prod_eq_single a fun a' h => by simp [h]]; simp
  have hZeroTerm : ∀ c a j i, j < n → n * D < i →
      ((S.frame c).tracePoly ((S.frame c).triv k (b a) ^ (j + 1))).coeff i = 0 := fun c a j i hj hi =>
    Polynomial.coeff_eq_zero_of_natDegree_lt ((((hE.isBounded c _ (hMul3 a)).pow (j + 1)).tracePoly_natDegree_le).trans_lt
      ((Nat.mul_le_mul_right D hj).trans_lt hi))
  obtain ⟨N₁, hN₁, hLogFirst, hval₁, hFirstSpec4⟩ := exists_bounded_common_denominator2
    (fun q : Φ × Fin m × Fin n × Fin (n * D + 1) =>
      ((S.frame q.1).tracePoly ((S.frame q.1).triv k (b q.2.1) ^ ((q.2.2.1 : ℕ) + 1))).coeff q.2.2.2) hH fun q => by
    have := hHeight q.1 (Pi.single q.2.1 ((q.2.2.1 : ℕ) + 1))
      (by rw [Fintype.sum_eq_single q.2.1 fun a h => by simp [h]]; simp) q.2.2.2
    rwa [hPowBound8] at this
  obtain ⟨N₂, hN₂, hLogSecond, hval₂, hSecondSpec3⟩ := exists_bounded_common_denominator2
    (fun q : Φ × Fin m × Fin m => P q.1 q.2.1 q.2.2) (by positivity) fun q => hP q.1 q.2.1 q.2.2
  refine ⟨basisControlFactor m n D B * N₁ ^ (n + 1) * N₂, ?_, basis_control_of_trace_and_inverse hB hE hli hSpan hγ hx hN₁ hN₂
    (fun l c a j i hj => ?_) (fun v c a j i hj => ?_) (fun l c a r => hval₂ l (c, a, r)) fun v c a r => hSecondSpec3 v (c, a, r)⟩
  · rw [hd] at hLogFirst hLogSecond
    have hn₁ : (0 : ℝ) < N₁ := by exact_mod_cast hN₁
    have hn₂ : (0 : ℝ) < N₂ := by exact_mod_cast hN₂
    have hs : (0 : ℝ) < basisControlFactor m n D B := by
      exact_mod_cast Nat.mul_pos (by positivity) (by positivity)
    push_cast
    rw [Real.log_mul (by positivity) hn₂.ne', Real.log_mul hs.ne' (by positivity), Real.log_pow]
    push_cast
    have h1 := mul_le_mul_of_nonneg_left hLogFirst (by positivity : (0 : ℝ) ≤ (n : ℝ) + 1)
    nlinarith [mul_nonneg hL hH, (by positivity : (0 : ℝ) ≤ (n + 1) * (d * (Fintype.card (Φ × Fin m × Fin n × Fin (n *
        D + 1)) + 1))), mul_nonneg (by positivity : (0 : ℝ) ≤ n + 1) hH,
      mul_nonneg (by positivity : (0 : ℝ) ≤ (n + 1) * (d * (Fintype.card (Φ × Fin m × Fin n × Fin (n * D + 1)) + 1))) hH]
  · by_cases hi : i ≤ n * D
    · exact hval₁ l (c, a, ⟨j, hj⟩, ⟨i, by omega⟩)
    · rw [hZeroTerm c a j i hj (by omega), mul_zero, map_zero]; exact zero_le
  · by_cases hi : i ≤ n * D
    · exact hFirstSpec4 v (c, a, ⟨j, hj⟩, ⟨i, by omega⟩)
    · rw [hZeroTerm c a j i hj (by omega), map_zero]; positivity

end ArithmeticCore.FrobeniusProjectiveFiltration
