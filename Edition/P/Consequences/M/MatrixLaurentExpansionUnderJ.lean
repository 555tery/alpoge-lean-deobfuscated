/- Reading edition
Derives the Laurent coefficients of a matrix form multiplied by j by reindexing a sparse
convolution and proves that bounded denominators are preserved.
-/

module
public import P.Consequences.M.MatrixModularFormsAndPrincipalParts

@[expose] public section

namespace ArithmeticResults

open UpperHalfPlane Matrix Real Function.Periodic
open scoped MatrixGroups

variable {p : ℕ} [Fact p.Prime]

private lemma q_param_one_eq_pow3 (z : ℂ) : qParam ((1 : ℕ) : ℝ) z = qParam (p : ℝ) z ^ p := by
  have hp : (p : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr (Fact.out : p.Prime).ne_zero
  simp only [qParam, ← Complex.exp_nat_mul, Nat.cast_one, Complex.ofReal_one,
    Complex.ofReal_natCast]
  congr 1
  field_simp

private lemma summable_norm_q_series_of_summable {h : ℝ} (hh : 0 < h) {φ : ℕ → ℂ}
    (hφ : ∀ τ : ℍ, Summable fun n => φ n * qParam h τ ^ n) (τ : ℍ) :
    Summable fun n => ‖φ n * qParam h τ ^ n‖ := by
  set s : ℝ := τ.im / 2 with hsDef2
  have hs : 0 < s := by have := τ.im_pos; positivity
  let τ' : ℍ := ⟨(τ : ℂ) - s * Complex.I, by simp [hsDef2]; linarith [τ.im_pos]⟩
  set r := qParam h (s * Complex.I)
  have hr : ‖r‖ < 1 := norm_qParam_lt_one hh (by simpa using hs)
  have hsplit : qParam h τ = qParam h τ' * r := by
    simp only [qParam, r, ← Complex.exp_add]
    congr 1
    change _ = 2 * π * Complex.I * ((τ : ℂ) - s * Complex.I) / h + _
    ring
  obtain ⟨M, hM⟩ := ((hφ τ').tendsto_atTop_zero.norm).bddAbove_range
  refine Summable.of_nonneg_of_le (fun n => norm_nonneg _) (fun n => ?_)
    ((summable_geometric_of_lt_one (norm_nonneg r) hr).mul_left M)
  rw [hsplit, mul_pow, ← mul_assoc, norm_mul, norm_pow]
  exact mul_le_mul_of_nonneg_right (hM ⟨n, rfl⟩) (by positivity)

private lemma reindex_sparse_laurent_convolution (a : ℕ → ℂ) {c : ℤ → ℂ} {A : ℕ}
    (hc : ∀ m : ℤ, m < -(A : ℤ) → c m = 0) (n : ℕ) :
    ∑ k ∈ Finset.range (n + 1), (if p ∣ k then a (k / p) else 0) * c (((n - k : ℕ) : ℤ) - A) =
      ∑ k ∈ Finset.range (n + 1), a k * c ((n : ℤ) - A - p * k) := by
  have hp : 0 < p := (Fact.out : p.Prime).pos
  set G : ℕ → ℂ := fun i => (if p ∣ i then a (i / p) else 0) * c (((n - i : ℕ) : ℤ) - A)
  have hsub : n / p + 1 ≤ n + 1 := Nat.succ_le_succ (Nat.div_le_self n p)
  have hL : ∑ k ∈ Finset.range (n / p + 1), G (p * k) = ∑ k ∈ Finset.range (n + 1), G k := by
    refine (Finset.sum_map (Finset.range (n / p + 1)) ⟨(p * ·), mul_right_injective₀ hp.ne'⟩ G).symm.trans
      (Finset.sum_subset (fun i hi => ?_) (fun i hi hni => ?_))
    · obtain ⟨k, hk, rfl⟩ := Finset.mem_map.mp hi
      simp only [Finset.mem_range, Function.Embedding.coeFn_mk] at hk ⊢
      have := (Nat.le_div_iff_mul_le hp).mp (Nat.lt_succ_iff.mp hk)
      linarith [mul_comm k p]
    · suffices hnd : ¬ p ∣ i by simp [G, hnd]
      rintro ⟨k, rfl⟩
      refine hni (Finset.mem_map.mpr ⟨k, ?_, rfl⟩)
      simp only [Finset.mem_range] at hi ⊢
      exact Nat.lt_succ_of_le ((Nat.le_div_iff_mul_le hp).mpr (by linarith [mul_comm k p]))
  have hR : ∑ k ∈ Finset.range (n / p + 1), a k * c ((n : ℤ) - A - p * k) =
      ∑ k ∈ Finset.range (n + 1), a k * c ((n : ℤ) - A - p * k) := by
    refine Finset.sum_subset (Finset.range_subset_range.mpr hsub) (fun k _ hk => ?_)
    simp only [Finset.mem_range, not_lt] at hk
    have hlt : n < p * k := by
      have := (Nat.div_lt_iff_lt_mul hp).mp (Nat.lt_of_succ_le hk)
      linarith [mul_comm k p]
    rw [hc _ (by exact_mod_cast (by omega : (n : ℤ) - A - p * k < -(A : ℤ))), mul_zero]
  rw [← hL, ← hR]
  refine Finset.sum_congr rfl fun k hk => ?_
  have hk' : p * k ≤ n := by
    have := (Nat.le_div_iff_mul_le hp).mp (Nat.lt_succ_iff.mp (Finset.mem_range.mp hk))
    linarith [mul_comm k p]
  simp only [G, dvd_mul_right, ite_true, Nat.mul_div_cancel_left k hp, Nat.cast_sub hk',
    Nat.cast_mul]
  ring_nf

theorem HasMatrixLaurentExpansion.j_mul {a : ℕ → ℤ} (ha : HasShiftedQExpansion2 1 1 modularJ (fun k => (a k : ℂ)))
    {F : Matrix (Fin 2) (Fin 2) (ZMod p) → ℍ → ℂ} {A : ℕ} {c : ℤ → Matrix (Fin 2) (Fin 2) (ZMod p) →
        ℂ} (hF : HasMatrixLaurentExpansion F A c) :
    HasMatrixLaurentExpansion (fun X τ => modularJ τ * F X τ) (A + p) (fun m X =>
      ∑ k ∈ Finset.range ((m + A + p).toNat + 1), (a k : ℂ) * c (m + p - p * (k : ℤ)) X) := by
  have hp : 0 < p := (Fact.out : p.Prime).pos
  intro X
  obtain ⟨hFId, hLow4, hcong⟩ := hF X
  refine ⟨⟨ha.1.mul hFId.1, fun τ => ?_⟩, fun m hm => ?_, fun m hm => ?_⟩
  · set T := qParam (p : ℝ) τ with hT
    set b : ℕ → ℂ := fun i => if p ∣ i then (a (i / p) : ℂ) else 0
    set f : ℕ → ℂ := fun i => b i * T ^ i
    set g : ℕ → ℂ := fun n => c ((n : ℤ) - A) X * T ^ n
    have hinj : Function.Injective (p * · : ℕ → ℕ) := mul_right_injective₀ hp.ne'
    have hout : ∀ i ∉ Set.range (p * · : ℕ → ℕ), b i = 0 := by
      rintro i hi
      suffices hnd : ¬ p ∣ i by simp [b, hnd]
      rintro ⟨k, rfl⟩
      exact hi ⟨k, rfl⟩
    have hcomp : ∀ (t : ℍ), (fun k => (a k : ℂ) * qParam ((1 : ℕ) : ℝ) t ^ k) =
        (fun i => b i * qParam (p : ℝ) t ^ i) ∘ (p * ·) := by
      intro t
      funext k
      simp only [Function.comp_apply, b, dvd_mul_right, ite_true, Nat.mul_div_cancel_left k hp,
        q_param_one_eq_pow3 (p := p), ← pow_mul]
    have hSumAux14 : HasSum f (T ^ p * modularJ τ) := by
      have h1 := ha.2 τ
      rw [hcomp, q_param_one_eq_pow3 (p := p), pow_one] at h1
      exact (hinj.hasSum_iff fun i hi => by simp [f, hout i hi]).mp h1
    have hfNorm : Summable fun i => ‖f i‖ := by
      have h1 := summable_norm_q_series_of_summable (by norm_num) (fun t => (ha.2 t).summable) τ
      have h2 : (fun k => ‖(a k : ℂ) * qParam ((1 : ℕ) : ℝ) τ ^ k‖) =
          (fun i => ‖f i‖) ∘ (p * ·) := by
        funext k
        have hk := congrFun (hcomp τ) k
        simp only [Function.comp_apply] at hk ⊢
        rw [hk]
      rw [h2] at h1
      exact (hinj.summable_iff fun i hi => by simp [f, hout i hi]).mp h1
    have hgNormSummable : Summable fun n => ‖g n‖ :=
      summable_norm_q_series_of_summable (by exact_mod_cast hp) (fun t => ((hF X).1.2 t).summable) τ
    have hProdBound := hasSum_sum_range_mul_of_summable_norm hfNorm hgNormSummable
    rw [hSumAux14.tsum_eq, (hFId.2 τ).tsum_eq] at hProdBound
    convert hProdBound using 1
    · funext n
      have hPointwise : ∀ k ∈ Finset.range (n + 1), f k * g (n - k) =
          (b k * c (((n - k : ℕ) : ℤ) - A) X) * T ^ n := by
        intro k hk
        have hUpper13 : k ≤ n := Nat.lt_succ_iff.mp (Finset.mem_range.mp hk)
        simp only [f, g]
        rw [show T ^ n = T ^ k * T ^ (n - k) by rw [← pow_add, Nat.add_sub_cancel' hUpper13]]
        ring
      rw [Finset.sum_congr rfl hPointwise, ← Finset.sum_mul,
        reindex_sparse_laurent_convolution (fun k => (a k : ℂ)) (c := fun m => c m X) (fun m hm => hLow4 m hm) n]
      congr 1
      have htBound6 : ((n : ℤ) - ((A + p : ℕ) : ℤ) + A + p).toNat = n := by omega
      simp only [htBound6]
      refine Finset.sum_congr rfl fun k _ => ?_
      congr 2
      push_cast
      ring
    · ring
  · have h0 : (m + A + p).toNat = 0 := by push_cast at hm; omega
    simp only [h0, zero_add, Finset.sum_range_one, Nat.cast_zero, mul_zero, sub_zero]
    rw [hLow4 _ (by push_cast at hm; omega), mul_zero]
  · refine Finset.sum_eq_zero fun k _ => ?_
    rw [hcong, mul_zero]
    simpa [ZMod.natCast_self] using hm

theorem IsBoundedDenominatorMatrixForm.j_mul (hGen4 : jSurjectiveOrbits) {a : ℕ → ℤ}
    (ha : HasShiftedQExpansion2 1 1 modularJ (fun k => (a k : ℂ))) {F : Matrix (Fin 2) (Fin 2) (ZMod p) → ℍ → ℂ}
    (hF : IsBoundedDenominatorMatrixForm F) : IsBoundedDenominatorMatrixForm (fun X τ => modularJ τ * F X τ) := by
  obtain ⟨⟨-, hS⟩, A, d, c, hd, hc, hz⟩ := hF
  choose z hz using hz
  have hj : ∀ τ : ℍ, modularJ (ModularGroup.S • τ) = modularJ τ := fun τ =>
    ((hGen4.2 τ (ModularGroup.S • τ)).2 ⟨ModularGroup.S, rfl⟩).symm
  have hE := hc.j_mul ha
  refine ⟨⟨⟨_, _, hE⟩, fun X τ => ?_⟩, A + p, d, _, hd, hE, fun m X =>
    ⟨∑ k ∈ Finset.range ((m + A + p).toNat + 1), a k * z (m + p - p * k) X, ?_⟩⟩
  · simp only [hj, hS, matrixFourierTransform, Finset.mul_sum]
    exact Finset.sum_congr rfl fun Y _ => by ring
  · push_cast
    rw [Finset.sum_div]
    refine Finset.sum_congr rfl fun k _ => ?_
    rw [hz]
    ring

end ArithmeticResults
