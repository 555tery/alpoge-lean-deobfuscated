/- Reading edition
Uses prime valuations of determinants of vectors in submodules to show an increasing chain
of saturated modules containing D-multiples stabilizes within δ times the number of prime
factors of D.
-/

module

public import P.Arithmetic.E.EffectivePolynomialAlgebraFramework
public import Mathlib.LinearAlgebra.Matrix.Adjugate
public import Mathlib.RingTheory.Polynomial.UniqueFactorization
public import Mathlib.RingTheory.UniqueFactorizationDomain.NormalizedFactors
public import Mathlib.Algebra.MvPolynomial.NoZeroDivisors

@[expose] public section

noncomputable section
namespace ArithmeticCore.Specialization12
open UniqueFactorizationMonoid Matrix

namespace DeterminantValuation

variable {A : Type*} [CommRing A] {δ : ℕ}

def columnDeterminants (N : Submodule A (Fin δ → A)) : Set A :=
  {μ | ∃ B : Matrix (Fin δ) (Fin δ) A, (∀ k, (fun i => B i k) ∈ N) ∧ B.det = μ}

def IsDeterminedAtPrimes (N : Submodule A (Fin δ → A)) : Prop :=
  ∀ x : Fin δ → A, (∀ π : A, Prime π → ∃ a, ¬π ∣ a ∧ a • x ∈ N) → x ∈ N

def minDeterminantOrder (q : A) (N : Submodule A (Fin δ → A)) : ℕ :=
  sInf {n | ∃ μ ∈ columnDeterminants N, μ ≠ 0 ∧ ¬q ^ (n + 1) ∣ μ}

theorem det_set_mono {N N' : Submodule A (Fin δ → A)} (h : N ≤ N') : columnDeterminants N ⊆ columnDeterminants N' :=
  fun _ ⟨B, hB, hDetAux4⟩ => ⟨B, fun k => h (hB k), hDetAux4⟩

theorem mul_vec_mem_of_columns_mem {N : Submodule A (Fin δ → A)} {B : Matrix (Fin δ) (Fin δ) A}
    (hB : ∀ k, (fun i => B i k) ∈ N) (c : Fin δ → A) : B *ᵥ c ∈ N := by
  have : B *ᵥ c = ∑ k, c k • fun i => B i k := by
    ext i
    simp [Matrix.mulVec, dotProduct, Finset.sum_apply, mul_comm]
  rw [this]
  exact Submodule.sum_mem _ fun k _ => N.smul_mem _ (hB k)

theorem pow_mem_det_set {N : Submodule A (Fin δ → A)} {D : A} (hD : ∀ c, D • c ∈ N) : D ^ δ ∈ columnDeterminants N :=
  ⟨D • (1 : Matrix (Fin δ) (Fin δ) A), fun k => hD fun i => (1 : Matrix (Fin δ) (Fin δ) A) i k, by
    simp⟩

theorem pow_val_dvd_of_mem {q μ : A} {N : Submodule A (Fin δ → A)} (hμ : μ ∈ columnDeterminants N) : q ^ minDeterminantOrder q N ∣ μ := by
  by_contra h
  have h0 : μ ≠ 0 := by rintro rfl; exact h (dvd_zero _)
  have hpos : minDeterminantOrder q N ≠ 0 := by intro h'; rw [h', pow_zero] at h; exact h (one_dvd _)
  have : minDeterminantOrder q N ≤ minDeterminantOrder q N - 1 := Nat.sInf_le ⟨μ, hμ, h0, by rwa [Nat.sub_add_cancel (Nat.one_le_iff_ne_zero.2 hpos)]⟩
  omega

variable [IsDomain A] [UniqueFactorizationMonoid A] [NormalizationMonoid A] [DecidableEq A]

theorem exponent_le_mul_count_of_pow_dvd_pow {D q : A} (hD0 : D ≠ 0) (hq : q ∈ normalizedFactors D) {k : ℕ} (h : q ^ k ∣ D ^ δ) :
    k ≤ δ * (normalizedFactors D).count q := by
  have hq5 := irreducible_of_normalized_factor q hq
  have h' := (dvd_iff_normalizedFactors_le_normalizedFactors (pow_ne_zero k hq5.ne_zero)
    (pow_ne_zero δ hD0)).1 h
  rw [hq5.normalizedFactors_pow, normalize_normalized_factor q hq, normalizedFactors_pow] at h'
  have := Multiset.le_iff_count.1 h' q
  rwa [Multiset.count_replicate_self, Multiset.count_nsmul] at this

theorem count_mem_val_set {D q : A} (hD0 : D ≠ 0) (hq : q ∈ normalizedFactors D) {N : Submodule A (Fin δ → A)}
    (hD : ∀ c, D • c ∈ N) : δ * (normalizedFactors D).count q ∈ {n | ∃ μ ∈ columnDeterminants N, μ ≠ 0 ∧ ¬q ^ (n + 1) ∣ μ} :=
  ⟨D ^ δ, pow_mem_det_set hD, pow_ne_zero δ hD0, fun h => by have := exponent_le_mul_count_of_pow_dvd_pow hD0 hq h; omega⟩

theorem val_le_count {D q : A} (hD0 : D ≠ 0) (hq : q ∈ normalizedFactors D) {N : Submodule A (Fin δ → A)}
    (hD : ∀ c, D • c ∈ N) : minDeterminantOrder q N ≤ δ * (normalizedFactors D).count q :=
  Nat.sInf_le (count_mem_val_set hD0 hq hD)

theorem val_antitone {D q : A} (hD0 : D ≠ 0) (hq : q ∈ normalizedFactors D) {N N' : Submodule A (Fin δ → A)}
    (hD : ∀ c, D • c ∈ N) (h : N ≤ N') : minDeterminantOrder q N' ≤ minDeterminantOrder q N := by
  obtain ⟨μ, hμ, h0, hdvd⟩ := Nat.sInf_mem ⟨_, count_mem_val_set hD0 hq hD⟩
  exact Nat.sInf_le ⟨μ, det_set_mono h hμ, h0, hdvd⟩

theorem exists_val_lt_of_strict {D : A} (hD0 : D ≠ 0) {N N' : Submodule A (Fin δ → A)} (hD : ∀ c, D • c ∈ N)
    (hIntegral76 : IsDeterminedAtPrimes N) (hle : N ≤ N') (hNonzero : ¬N' ≤ N) :
    ∃ q ∈ normalizedFactors D, minDeterminantOrder q N' < minDeterminantOrder q N := by
  by_contra hcon
  push Not at hcon
  obtain ⟨x, hSizeBound14, hxFamily⟩ := SetLike.not_le_iff_exists.1 hNonzero
  refine hxFamily (hIntegral76 x fun π hπ => ?_)
  by_cases hPiEq4 : π ∣ D
  swap
  · exact ⟨D, hPiEq4, hD x⟩
  obtain ⟨q, hq, hPiLtOne⟩ := exists_mem_normalizedFactors_of_dvd hD0 hπ.irreducible hPiEq4
  have hqPos2 : q ≠ 0 := (irreducible_of_normalized_factor q hq).ne_zero
  have hWitness : minDeterminantOrder q N' = minDeterminantOrder q N := le_antisymm (val_antitone hD0 hq hD hle) (hcon q hq)
  obtain ⟨μ, ⟨B, hB, rfl⟩, -, hnd⟩ := Nat.sInf_mem ⟨_, count_mem_val_set hD0 hq hD (N := N)⟩
  have hCramerDvd : ∀ k, q ^ minDeterminantOrder q N ∣ cramer B x k := by
    intro k
    rw [cramer_apply, ← hWitness]
    refine pow_val_dvd_of_mem ⟨B.updateCol k x, fun l => ?_, rfl⟩
    by_cases hl : l = k
    · subst hl
      convert hSizeBound14 using 1
      funext i
      exact updateCol_self
    · convert hle (hB l) using 1
      funext i
      exact updateCol_ne hl
  choose d hd using hCramerDvd
  obtain ⟨μ₀, hμ₀⟩ : q ^ minDeterminantOrder q N ∣ B.det := by
    rw [← hWitness]
    exact pow_val_dvd_of_mem (det_set_mono hle ⟨B, hB, rfl⟩)
  refine ⟨μ₀, fun h => hnd ?_, ?_⟩
  · rw [hμ₀, pow_succ]
    exact mul_dvd_mul_left _ (hPiLtOne.symm.dvd.trans h)
  · have hc : cramer B x = q ^ minDeterminantOrder q N • d := by
      funext k
      simp [hd k]
    have key : q ^ minDeterminantOrder q N • (μ₀ • x) = q ^ minDeterminantOrder q N • (B *ᵥ d) := by
      rw [smul_smul, ← hμ₀, ← mulVec_cramer, hc, mulVec_smul]
    rw [smul_right_injective (Fin δ → A) (pow_ne_zero _ hqPos2) key]
    exact mul_vec_mem_of_columns_mem hB d

theorem chain_stabilizes_bounded {D : A} (hD0 : D ≠ 0) (N : ℕ → Submodule A (Fin δ → A)) (hmono : Monotone N)
    (hD : ∀ j c, D • c ∈ N j) (hIntegral76 : ∀ j, IsDeterminedAtPrimes (N j)) :
    ∃ j ≤ δ * Multiset.card (normalizedFactors D), N (j + 1) ≤ N j := by
  by_contra h
  push Not at h
  obtain ⟨T, hT⟩ : ∃ T, T = (normalizedFactors D).toFinset := ⟨_, rfl⟩
  set K := δ * Multiset.card (normalizedFactors D)
  have step : ∀ j ≤ K + 1, (∑ q ∈ T, minDeterminantOrder q (N j)) + j ≤ ∑ q ∈ T, minDeterminantOrder q (N 0) := by
    intro j
    induction j with
    | zero => intro _; simp
    | succ j ih =>
      intro hj
      have hlt : (∑ q ∈ T, minDeterminantOrder q (N (j + 1))) < ∑ q ∈ T, minDeterminantOrder q (N j) :=
        Finset.sum_lt_sum (fun q hq => val_antitone hD0 (Multiset.mem_toFinset.1 (hT ▸ hq)) (hD j) (hmono j.le_succ))
          (by
            obtain ⟨q, hq, hlt⟩ := exists_val_lt_of_strict hD0 (hD j) (hIntegral76 j) (hmono j.le_succ) (h j (by omega))
            exact ⟨q, hT ▸ Multiset.mem_toFinset.2 hq, hlt⟩)
      have := ih (by omega)
      omega
  have hbound : (∑ q ∈ T, minDeterminantOrder q (N 0)) ≤ K := by
    calc (∑ q ∈ T, minDeterminantOrder q (N 0)) ≤ ∑ q ∈ T, δ * (normalizedFactors D).count q :=
          Finset.sum_le_sum fun q hq => val_le_count hD0 (Multiset.mem_toFinset.1 (hT ▸ hq)) (hD 0)
      _ = K := by rw [hT, ← Finset.mul_sum, Multiset.toFinset_sum_count_eq]
  have := step (K + 1) le_rfl
  omega

end DeterminantValuation

open MvPolynomial in
theorem card_factors_le_total_degree {τ K : Type*} [Field K] [NormalizationMonoid (MvPolynomial τ K)]
    {D : MvPolynomial τ K} (hD0 : D ≠ 0) : Multiset.card (normalizedFactors D) ≤ D.totalDegree := by
  have hdeg : ∀ q : MvPolynomial τ K, Irreducible q → 1 ≤ q.totalDegree := by
    intro q hq
    refine Nat.one_le_iff_ne_zero.2 fun h0 => hq.not_isUnit ?_
    rw [totalDegree_eq_zero_iff_eq_C] at h0
    have hc : q.coeff 0 ≠ 0 := fun hc => hq.ne_zero (by rw [h0, hc, C_0])
    rw [h0]
    exact hc.isUnit.map C
  have key : ∀ s : Multiset (MvPolynomial τ K), (∀ q ∈ s, Irreducible q) →
      s.prod ≠ 0 ∧ Multiset.card s ≤ s.prod.totalDegree := by
    intro s
    induction s using Multiset.induction_on with
    | empty => intro _; simp
    | cons a s ih =>
      intro hs
      have ha := hs a (Multiset.mem_cons_self a s)
      obtain ⟨h0, hle⟩ := ih fun q hq => hs q (Multiset.mem_cons_of_mem hq)
      rw [Multiset.prod_cons, Multiset.card_cons, totalDegree_mul_of_isDomain ha.ne_zero h0]
      exact ⟨mul_ne_zero ha.ne_zero h0, by have := hdeg a ha; omega⟩
  obtain ⟨h0, hle⟩ := key _ fun q hq => irreducible_of_normalized_factor q hq
  obtain ⟨u, hu⟩ := prod_normalizedFactors hD0
  have := totalDegree_mul_of_isDomain h0 u.ne_zero
  rw [hu] at this
  omega

theorem bounded_module_chain_stabilizes : BoundedModuleChainStabilization := by
  intro τ L _ _ _ δ e D M hinj _ hD0 hmono he hCramerDvd hDAux6
  classical
  let _ : NormalizationMonoid (MvPolynomial τ ℚ) :=
    (UniqueFactorizationMonoid.strongNormalizationMonoid).toNormalizationMonoid
  let φ : (Fin δ → MvPolynomial τ ℚ) →ₗ[MvPolynomial τ ℚ] L :=
    { toFun := fun c => ∑ i, c i • e i
      map_add' := fun c c' => by simp [add_smul, Finset.sum_add_distrib]
      map_smul' := fun a c => by simp [Finset.smul_sum, smul_smul] }
  have hφ : ∀ c, φ c = ∑ i, c i • e i := fun _ => rfl
  have hD' : algebraMap (MvPolynomial τ ℚ) L D ≠ 0 := fun h => hD0 (hinj (h.trans (map_zero _).symm))
  have hBoxEq : ∀ x y : L, D • x = D • y → x = y := by
    intro x y h
    rw [Algebra.smul_def, Algebra.smul_def] at h
    exact mul_left_cancel₀ hD' h
  have hF : ∀ j c, φ c ∈ M j := fun j c =>
    hmono (Nat.zero_le j) (by rw [hφ]; exact Submodule.sum_mem _ fun i _ => Submodule.smul_mem _ _ (he i))
  let N : ℕ → Submodule (MvPolynomial τ ℚ) (Fin δ → MvPolynomial τ ℚ) := fun j =>
    Submodule.comap φ (Submodule.map (D • LinearMap.id) (M j))
  have hN : ∀ j c, c ∈ N j ↔ ∃ x ∈ M j, D • x = φ c := by
    intro j c
    simp [N, Submodule.mem_comap, Submodule.mem_map]
  have hMonotone2 : Monotone N := fun i j hij c hc => by
    obtain ⟨x, hx, h⟩ := (hN i c).1 hc
    exact (hN j c).2 ⟨x, hmono hij hx, h⟩
  have hND : ∀ j c, D • c ∈ N j := fun j c => (hN j _).2 ⟨φ c, hF j c, (map_smul φ D c).symm⟩
  have hNSpec8 : ∀ j, DeterminantValuation.IsDeterminedAtPrimes (N j) := by
    intro j c hc
    set x := (algebraMap (MvPolynomial τ ℚ) L D)⁻¹ * φ c
    have hx : D • x = φ c := by
      rw [Algebra.smul_def, ← mul_assoc, mul_inv_cancel₀ hD', one_mul]
    refine (hN j c).2 ⟨x, hCramerDvd j x fun π hπ => ?_, hx⟩
    obtain ⟨a, ha, hac⟩ := hc π hπ
    obtain ⟨y, hy, hya⟩ := (hN j _).1 hac
    refine ⟨a, ha, ?_⟩
    have : y = a • x := hBoxEq _ _ (by rw [hya, map_smul, ← hx, smul_comm])
    rw [← this]
    exact hy
  obtain ⟨j, hj, hle⟩ := DeterminantValuation.chain_stabilizes_bounded hD0 N hMonotone2 hND hNSpec8
  refine ⟨j, hj.trans (Nat.mul_le_mul_left δ (card_factors_le_total_degree hD0)), fun x hx => ?_⟩
  obtain ⟨c, hc⟩ := (Submodule.mem_span_range_iff_exists_fun _).1 (hDAux6 (j + 1) x hx)
  obtain ⟨y, hy, hyc⟩ := (hN j c).1 (hle ((hN (j + 1) c).2 ⟨x, hx, by rw [hφ, hc]⟩))
  have hxy : y = x := hBoxEq _ _ (by rw [hyc, hφ, hc])
  rw [← hxy]
  exact hy

end ArithmeticCore.Specialization12
