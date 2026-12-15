/- Reading edition
Combines Fourier identities and Fricke expansions to solve an even linear system,
realizing annihilating functionals as q-series near the cusp with polynomial j-derivative
pairings.
-/

module
public import P.Consequences.C.ConvolutionAsPolynomialJDerivative
public import P.Consequences.F.FrickeInterpolationOfEvenMatrixFunctions
import P.Consequences.M.MatrixQExpansionsAndModularDerivatives

@[expose] public section

namespace ArithmeticResults

open UpperHalfPlane Matrix Real
open scoped MatrixGroups

section Linear

variable {ι : Type*} [Fintype ι] [DecidableEq ι] [InvolutiveNeg ι] {H H' : ι → ι → ℂ} {v w : ι → ℂ}

private def oddDelta (Z X : ι) : ℂ := (if X = Z then 1 else 0) - if X = -Z then 1 else 0

private theorem sum_odd_delta_mul (Z : ι) (w : ι → ℂ) : ∑ X, oddDelta Z X * w X = w Z - w (-Z) := by
  simp [oddDelta, sub_mul, Finset.sum_sub_distrib]

private theorem augmented_mul_vec_iff_even_solution (hH : ∀ Z, H (-Z) = H Z) (hWitness : ∀ Z, v (-Z) = v Z) :
    (Matrix.of fun Z X => H Z X + oddDelta Z X) *ᵥ w = v ↔
      (∀ X, w (-X) = w X) ∧ ∀ Z, ∑ X, H Z X * w X = v Z := by
  have key : ∀ Z, ((Matrix.of fun Z X => H Z X + oddDelta Z X) *ᵥ w) Z =
      ∑ X, H Z X * w X + (w Z - w (-Z)) := fun Z => by
    simp only [Matrix.mulVec, dotProduct, Matrix.of_apply, add_mul, Finset.sum_add_distrib,
      sum_odd_delta_mul]
  refine ⟨fun h => ?_, fun h => funext fun Z => by rw [key, h.2, h.1, sub_self, add_zero]⟩
  have h1 : ∀ Z, ∑ X, H Z X * w X + (w Z - w (-Z)) = v Z := fun Z =>
    (key Z).symm.trans (congrFun h Z)
  have h2 : ∀ X, w (-X) = w X := fun X => by
    have ha := h1 X
    have hb := h1 (-X)
    rw [hH, hWitness, neg_neg] at hb
    linear_combination (hb - ha) / 2
  exact ⟨h2, fun Z => by simpa [h2] using h1 Z⟩

private theorem augmented_det_ne_zero_iff_even_kernel (hH : ∀ Z, H (-Z) = H Z) :
    (Matrix.of fun Z X => H Z X + oddDelta Z X).det ≠ 0 ↔
      ∀ w : ι → ℂ, (∀ X, w (-X) = w X) → (∀ Z, ∑ X, H Z X * w X = 0) → w = 0 := by
  rw [Ne, ← Matrix.exists_mulVec_eq_zero_iff]
  simp only [augmented_mul_vec_iff_even_solution (v := 0) hH fun _ => rfl, Pi.zero_apply]
  push Not
  exact ⟨fun h w h1 h2 => by_contra fun h0 => (h w h0 h1).elim fun Z hDataZ => hDataZ (h2 Z),
    fun h w h0 h1 => by_contra fun hn => h0 (h w h1 (by simpa using hn))⟩

private theorem augmented_inv_mul_vec_iff_even (hH : ∀ Z, H (-Z) = H Z) (hWitness : ∀ Z, v (-Z) = v Z)
    (hD : (Matrix.of fun Z X => H Z X + oddDelta Z X).det ≠ 0) :
    (Matrix.of fun Z X => H Z X + oddDelta Z X)⁻¹ *ᵥ v = w ↔
      (∀ X, w (-X) = w X) ∧ ∀ Z, ∑ X, H Z X * w X = v Z := by
  have hu := isUnit_iff_ne_zero.mpr hD
  rw [← augmented_mul_vec_iff_even_solution hH hWitness]
  constructor <;> rintro rfl
  · rw [Matrix.mulVec_mulVec, Matrix.mul_nonsing_inv _ hu, Matrix.one_mulVec]
  · rw [Matrix.mulVec_mulVec, Matrix.nonsing_inv_mul _ hu, Matrix.one_mulVec]

private theorem augmented_det_ne_zero_of_factor (hH : ∀ Z, H (-Z) = H Z) (hHReal : ∀ Z, H' (-Z) = H' Z)
    (L : (ι → ℂ) → ι → ℂ) (hL : ∀ w Z, ∑ X, H' Z X * w X = ∑ X, H Z X * L w X)
    (heven : ∀ w, (∀ X, w (-X) = w X) → ∀ X, L w (-X) = L w X) (hinj : ∀ w, L w = 0 → w = 0)
    (hD : (Matrix.of fun Z X => H Z X + oddDelta Z X).det ≠ 0) :
    (Matrix.of fun Z X => H' Z X + oddDelta Z X).det ≠ 0 :=
  (augmented_det_ne_zero_iff_even_kernel hHReal).mpr fun w hw h0 =>
    hinj w ((augmented_det_ne_zero_iff_even_kernel hH).mp hD _ (heven w hw) fun Z => (hL w Z).symm.trans (h0 Z))

end Linear

section HolomorphicDivision

open scoped Manifold

variable {ι : Type*} [Fintype ι] [DecidableEq ι] {M : ι → ι → ℍ → ℂ} {V : ι → ℍ → ℂ}

private theorem mdiff_det_of_entries (hM : ∀ i k, MDiff (M i k)) :
    MDiff fun τ : ℍ => (Matrix.of fun i k => M i k τ).det := by
  have : (fun τ : ℍ => (Matrix.of fun i k => M i k τ).det) =
      ∑ σ : Equiv.Perm ι, (fun _ => ((Equiv.Perm.sign σ : ℤ) : ℂ)) * ∏ i, M (σ i) i := by
    funext τ
    simp [Matrix.det_apply', Finset.sum_apply, Finset.prod_apply]
  rw [this]
  exact MDifferentiable.sum fun σ _ =>
    mdifferentiable_const.mul (MDifferentiable.prod fun i _ => hM _ _)

private theorem mdifferentiable_at_inv_mul_vec (hM : ∀ i k, MDiff (M i k)) (hV : ∀ i, MDiff (V i))
    (k : ι) {τ : ℍ} (hτ : (Matrix.of fun i k => M i k τ).det ≠ 0) :
    MDifferentiableAt 𝓘(ℂ) 𝓘(ℂ)
      (fun τ : ℍ => ((Matrix.of fun i k => M i k τ)⁻¹ *ᵥ fun i => V i τ) k) τ := by
  have : (fun τ : ℍ => ((Matrix.of fun i k => M i k τ)⁻¹ *ᵥ fun i => V i τ) k) =
      (fun τ : ℍ => (Matrix.of fun i k => M i k τ).det)⁻¹ *
        fun τ : ℍ => (Matrix.of fun i l => (if l = k then V i else M i l) τ).det := by
    funext τ
    rw [Matrix.inv_def, Ring.inverse_eq_inv', Matrix.smul_mulVec,
      ← Matrix.cramer_eq_adjugate_mulVec, Pi.smul_apply, Matrix.cramer_apply, smul_eq_mul,
      Pi.mul_apply, Pi.inv_apply]
    congr 2
    ext i l
    by_cases h : l = k <;> simp [h]
  rw [this]
  refine ((mdiff_det_of_entries hM τ).inv hτ).mul (mdiff_det_of_entries (fun i l => ?_) τ)
  split_ifs
  exacts [hV i, hM i l]

end HolomorphicDivision

section Series

open Function.Periodic

private theorem has_sum_of_increased_shift {c : ℤ → ℂ} {A K : ℕ} (hc : ∀ m : ℤ, m < -(A : ℤ) → c m = 0)
    (hAK : A ≤ K) {q s : ℂ} (h : HasSum (fun n : ℕ => c ((n : ℤ) - A) * q ^ n) (q ^ A * s)) :
    HasSum (fun n : ℕ => c ((n : ℤ) - K) * q ^ n) (q ^ K * s) := by
  obtain ⟨B, rfl⟩ := Nat.exists_eq_add_of_le hAK
  have hz : ∑ i ∈ Finset.range B, c ((i : ℤ) - ((A + B : ℕ) : ℤ)) * q ^ i = 0 := by
    refine Finset.sum_eq_zero fun i hi => ?_
    rw [hc _ (by simp only [Finset.mem_range] at hi; push_cast; omega), zero_mul]
  refine (hasSum_nat_add_iff' B).mp ?_
  rw [hz, sub_zero]
  convert h.mul_left (q ^ B) using 1
  · funext n
    rw [show ((n + B : ℕ) : ℤ) - ((A + B : ℕ) : ℤ) = (n : ℤ) - A by push_cast; ring, pow_add]
    ring
  · ring

private theorem has_sum_insert_zeros {N : ℕ} (hN : 0 < N) {u : ℕ → ℂ} {q s : ℂ}
    (h : HasSum (fun k => u k * (q ^ N) ^ k) s) :
    HasSum (fun n => (if N ∣ n then u (n / N) else 0) * q ^ n) s := by
  refine ((mul_right_injective₀ hN.ne').hasSum_iff fun n hn => ?_).mp ?_
  · rw [ite_eq_right, zero_mul]
    rintro ⟨k, rfl⟩
    exact hn ⟨k, rfl⟩
  · convert h using 1
    funext k
    simp [Nat.mul_div_cancel_left k hN, pow_mul]

variable {ι : Type*} [Fintype ι] {N E : ℕ} {g : ℕ → ι → ℂ}

private def HasShiftedConvolution (N E : ℕ) (g : ℕ → ι → ℂ) (f : ι → ℍ → ℂ) (Ψ : ℍ → ℂ) : Prop :=
  ∃ (φ : ι → ℕ → ℂ) (ψ : ℕ → ℂ),
    (∀ k (τ : ℍ), HasSum (fun n => φ k n * qParam N τ ^ n) (qParam N τ ^ E * f k τ)) ∧
    (∀ τ : ℍ, HasSum (fun n => ψ n * qParam N τ ^ n) (qParam N τ ^ E * Ψ τ)) ∧
    ∀ n, ∑ k, ∑ m ∈ Finset.range (n + 1), φ k (n - m) * g m k = ψ n

private theorem HasShiftedConvolution.sum_smul2 {κ : Type*} [Fintype κ] {f : κ → ι → ℍ → ℂ} {Ψ : κ → ℍ → ℂ}
    (h : ∀ i, HasShiftedConvolution N E g (f i) (Ψ i)) (a : κ → ℂ) :
    HasShiftedConvolution N E g (fun k τ => ∑ i, a i * f i k τ) fun τ => ∑ i, a i * Ψ i τ := by
  choose φ ψ hφ hψ hg using h
  refine ⟨fun k n => ∑ i, a i * φ i k n, fun n => ∑ i, a i * ψ i n, fun k τ => ?_, fun τ => ?_,
    fun n => ?_⟩
  · simpa only [Finset.sum_mul, Finset.mul_sum, mul_assoc, mul_left_comm (qParam N τ ^ E)] using
      hasSum_sum fun i (_ : i ∈ Finset.univ) => (hφ i k τ).mul_left (a i)
  · simpa only [Finset.sum_mul, Finset.mul_sum, mul_assoc, mul_left_comm (qParam N τ ^ E)] using
      hasSum_sum fun i (_ : i ∈ Finset.univ) => (hψ i τ).mul_left (a i)
  · simp only [← hg, Finset.sum_mul, Finset.mul_sum, mul_assoc]
    rw [Finset.sum_comm (s := (Finset.univ : Finset κ))]
    exact Finset.sum_congr rfl fun k _ => Finset.sum_comm

private theorem HasShiftedConvolution.add_odd_delta [DecidableEq ι] [InvolutiveNeg ι] {f : ι → ℍ → ℂ}
    {Ψ : ℍ → ℂ} (h : HasShiftedConvolution N E g f Ψ) (hg : ∀ m X, g m (-X) = g m X) (Z : ι) :
    HasShiftedConvolution N E g (fun X τ => f X τ + oddDelta Z X) Ψ := by
  obtain ⟨φ, ψ, hφ, hψ, hfg⟩ := h
  refine ⟨fun X n => φ X n + (if n = E then 1 else 0) * oddDelta Z X, ψ, fun X τ => ?_, hψ,
    fun n => ?_⟩
  · have h1 : HasSum (fun n => (if n = E then 1 else 0) * oddDelta Z X * qParam N τ ^ n)
        (qParam N τ ^ E * oddDelta Z X) := by
      convert hasSum_single (f := fun n => (if n = E then 1 else 0) * oddDelta Z X * qParam N τ ^ n)
        E (fun n hn => by simp [hn]) using 1
      simp [mul_comm]
    simpa only [add_mul, mul_add] using (hφ X τ).add h1
  · simp only [add_mul, Finset.sum_add_distrib, hfg, mul_assoc]
    rw [Finset.sum_comm]
    simp only [← Finset.mul_sum, sum_odd_delta_mul, hg, sub_self, mul_zero, Finset.sum_const_zero,
      add_zero]

end Series

variable {p : ℕ} [Fact p.Prime]

section Fourier

private theorem trace_adjugate_pairing_comm (X Y : Matrix (Fin 2) (Fin 2) (ZMod p)) :
    traceAdjugatePairing X Y = traceAdjugatePairing Y X := by
  simp [traceAdjugatePairing, Matrix.adjugate_fin_two, Matrix.trace_fin_two, Matrix.mul_apply, Fin.sum_univ_two]
  ring

private theorem trace_adjugate_pairing_neg_left (X Y : Matrix (Fin 2) (Fin 2) (ZMod p)) :
    traceAdjugatePairing (-X) Y = -traceAdjugatePairing X Y := by
  simp [traceAdjugatePairing]

private theorem matrix_fourier_sum_swap (f w : Matrix (Fin 2) (Fin 2) (ZMod p) → ℂ) :
    ∑ X, matrixFourierTransform f X * w X = ∑ X, f X * matrixFourierTransform w X := by
  simp only [matrixFourierTransform, Finset.mul_sum, Finset.sum_mul]
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun X _ => Finset.sum_congr rfl fun Y _ => ?_
  rw [trace_adjugate_pairing_comm]
  ring

private theorem matrix_fourier_even {w : Matrix (Fin 2) (Fin 2) (ZMod p) → ℂ} (hw : ∀ X, w (-X) = w X)
    (X : Matrix (Fin 2) (Fin 2) (ZMod p)) : matrixFourierTransform w (-X) = matrixFourierTransform w X := by
  unfold matrixFourierTransform
  congr 1
  refine Fintype.sum_equiv (Equiv.neg _) _ _ fun Y => ?_
  rw [Equiv.neg_apply, hw, trace_adjugate_pairing_neg_left, trace_adjugate_pairing_comm X (-Y), trace_adjugate_pairing_neg_left, trace_adjugate_pairing_comm Y]

private theorem matrix_fourier_twice (hL : MatrixFourierIdentities)
    (w : Matrix (Fin 2) (Fin 2) (ZMod p) → ℂ) (X : Matrix (Fin 2) (Fin 2) (ZMod p)) :
    matrixFourierTransform (matrixFourierTransform w) X = w (-X) := by
  rw [← (hL p).1 w X]
  simp only [matrixFourierTransform, Finset.mul_sum]
  refine Finset.sum_congr rfl fun Y _ => Finset.sum_congr rfl fun Z _ => ?_
  ring

private theorem det_neg_fin_two2 (X : Matrix (Fin 2) (Fin 2) (ZMod p)) : (-X).det = X.det := by
  rw [Matrix.det_neg]
  simp

private theorem modular_S_smul_twice (τ : ℍ) : ModularGroup.S • (ModularGroup.S • τ) = τ := by
  rw [modular_S_smul, modular_S_smul]
  ext
  simp

private theorem std_add_char_mul_neg (a : ZMod p) : ZMod.stdAddChar a * ZMod.stdAddChar (-a) = 1 := by
  rw [← AddChar.map_add_eq_mul, add_neg_cancel, AddChar.map_zero_eq_one]

private theorem HasMatrixLaurentExpansion.modular_T_transform {F : Matrix (Fin 2) (Fin 2) (ZMod p) → ℍ → ℂ} {A : ℕ}
    {c : ℤ → Matrix (Fin 2) (Fin 2) (ZMod p) → ℂ} (h : HasMatrixLaurentExpansion F A c)
    (X : Matrix (Fin 2) (Fin 2) (ZMod p)) (τ : ℍ) :
    F X (ModularGroup.T • τ) = ZMod.stdAddChar (-X.det) * F X τ := by
  obtain ⟨⟨-, hs⟩, -, hcong⟩ := h X
  have hζ : ∀ n : ℕ, rootOfUnity p ^ n = ZMod.stdAddChar (n : ZMod p) := fun n => by
    rw [rootOfUnity, ← AddChar.map_nsmul_eq_pow, nsmul_one]
  have h1 := hs (ModularGroup.T • τ)
  rw [q_param_modular_T] at h1
  have h2 := (hs τ).mul_left (ZMod.stdAddChar ((A : ZMod p) - X.det))
  have h3 : (rootOfUnity p * Function.Periodic.qParam p τ) ^ A * F X (ModularGroup.T • τ) =
      ZMod.stdAddChar ((A : ZMod p) - X.det) * (Function.Periodic.qParam p τ ^ A * F X τ) := by
    refine h1.unique ?_
    convert h2 using 1
    funext n
    by_cases hn : (((n : ℤ) - A : ℤ) : ZMod p) = -X.det
    · rw [mul_pow, hζ, show (A : ZMod p) - X.det = n by push_cast at hn; linear_combination -hn]
      ring
    · simp [hcong _ hn]
  have h4 : ZMod.stdAddChar (A : ZMod p) * Function.Periodic.qParam p τ ^ A ≠ 0 :=
    mul_ne_zero (left_ne_zero_of_mul_eq_one (std_add_char_mul_neg _))
      (pow_ne_zero _ (Function.Periodic.qParam_ne_zero _))
  refine mul_left_cancel₀ h4 ?_
  rw [mul_pow, hζ, sub_eq_add_neg, AddChar.map_add_eq_mul] at h3
  linear_combination h3

end Fourier

section Estimates26

open Function.Periodic Filter
open scoped Manifold

variable {g : ℕ → Matrix (Fin 2) (Fin 2) (ZMod p) → ℂ}

private theorem qParam_one_eq_pow2 (z : ℂ) : qParam (1 : ℕ) z = qParam (p : ℝ) z ^ p := by
  have hp : (p : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr (Fact.out : p.Prime).ne_zero
  simp only [qParam, ← Complex.exp_nat_mul, Nat.cast_one, Complex.ofReal_one,
    Complex.ofReal_natCast]
  congr 1
  field_simp

private theorem shifted_convolution_of_deriv_coeffs {F : Matrix (Fin 2) (Fin 2) (ZMod p) → ℍ → ℂ} {A d K : ℕ}
    {c : ℤ → Matrix (Fin 2) (Fin 2) (ZMod p) → ℂ} (hc : HasMatrixLaurentExpansion F A c)
    (hg : ∀ (m : ℕ) X, (m : ZMod p) ≠ X.det → g m X = 0) {P : Polynomial ℂ} {b : ℕ → ℂ}
    (hb : HasShiftedQExpansion2 1 d (fun τ => P.eval (modularJ τ)) b)
    (hNondeg : ∀ n : ℤ, matrixPairingCoefficient A c g n = if 0 ≤ n + d then n * b (n + d).toNat else 0)
    (hK : A + d ≤ K) : HasShiftedConvolution p (p * K) g F (normalizedJPolynomialDerivative P) := by
  have hp : 0 < p := (Fact.out : p.Prime).pos
  have hAK : A ≤ p * K := (le_of_add_le_left hK).trans (Nat.le_mul_of_pos_left K hp)
  refine ⟨fun X n => c ((n : ℤ) - (p * K : ℕ)) X,
    fun n => if p ∣ n then matrixPairingCoefficient A c g (((n / p : ℕ) : ℤ) - K) else 0,
    fun X τ => has_sum_of_increased_shift (c := fun m => c m X) (hc X).2.1 hAK ((hc X).1.2 τ), fun τ => ?_,
    fun n => ?_⟩
  · refine has_sum_insert_zeros hp (u := fun k => matrixPairingCoefficient A c g ((k : ℤ) - K)) ?_
    rw [pow_mul, ← qParam_one_eq_pow2]
    refine has_sum_of_increased_shift (A := d) (fun m hm => ?_) (le_of_add_le_right hK) ?_
    · rw [hNondeg, ite_eq_right (by omega)]
    · simpa [hNondeg] using hasSum_normalized_j_poly_deriv hb τ
  · beta_reduce
    split_ifs with hn
    · obtain ⟨s, rfl⟩ := hn
      rw [Nat.mul_div_cancel_left s hp, matrixPairingCoefficient]
      refine Finset.sum_congr rfl fun X _ => ?_
      have hLeK3 : (A : ℤ) ≤ p * K := by exact_mod_cast hAK
      have hs : (0 : ℤ) ≤ p * s := by positivity
      have e : ((s : ℤ) - K) * p = p * s - p * K := by ring
      rw [e]
      symm
      refine (Finset.sum_subset (Finset.range_subset_range.mpr (by
        have : ((p * s : ℕ) : ℤ) = p * s := Nat.cast_mul p s
        omega)) fun m _ hm => ?_).trans (Finset.sum_congr rfl fun m hm => ?_)
      · rw [(hc X).2.1 _ (by simp only [Finset.mem_range] at hm; omega), zero_mul]
      · rw [Nat.cast_sub (Nat.lt_succ_iff.mp (Finset.mem_range.mp hm))]
        push_cast
        ring_nf
    · refine Finset.sum_eq_zero fun X _ => Finset.sum_eq_zero fun m hm => ?_
      by_cases hm' : (m : ZMod p) = X.det
      · rw [(hc X).2.2 _ fun h => hn ?_, zero_mul]
        rw [Nat.cast_sub (Nat.lt_succ_iff.mp (Finset.mem_range.mp hm))] at h
        push_cast at h
        rw [← ZMod.natCast_eq_zero_iff]
        rw [ZMod.natCast_self] at h
        linear_combination h + hm'
      · rw [hg m X hm', mul_zero]

private structure ModularConvolutionPair (g : ℕ → Matrix (Fin 2) (Fin 2) (ZMod p) → ℂ)
    (f : Matrix (Fin 2) (Fin 2) (ZMod p) → ℍ → ℂ) (Ψ : ℍ → ℂ) : Prop where
  hFDiff : ∀ X, MDiff (f X)
  hPsiDiff4 : MDiff Ψ
  hFTransformS : ∀ X τ, f X (ModularGroup.S • τ) = matrixFourierTransform (fun Y => f Y τ) X
  hFTransformT : ∀ X τ, f X (ModularGroup.T • τ) = ZMod.stdAddChar (-X.det) * f X τ
  hPsiTransformS : ∀ τ, Ψ (ModularGroup.S • τ) = (τ : ℂ) ^ 2 * Ψ τ
  hPsiTransformT : ∀ τ, Ψ (ModularGroup.T • τ) = Ψ τ
  hStage : ∀ᶠ K in atTop, HasShiftedConvolution p (p * K) g f Ψ

private theorem ModularConvolutionPair.sum_smul2 {κ : Type*} [Fintype κ]
    {f : κ → Matrix (Fin 2) (Fin 2) (ZMod p) → ℍ → ℂ} {Ψ : κ → ℍ → ℂ}
    (h : ∀ i, ModularConvolutionPair g (f i) (Ψ i)) (a : κ → ℂ) :
    ModularConvolutionPair g (fun X τ => ∑ i, a i * f i X τ) fun τ => ∑ i, a i * Ψ i τ where
  hFDiff X := by
    convert MDifferentiable.sum fun i (_ : i ∈ Finset.univ) =>
      (mdifferentiable_const (c := a i)).mul ((h i).hFDiff X) using 1
    funext τ
    simp
  hPsiDiff4 := by
    convert MDifferentiable.sum fun i (_ : i ∈ Finset.univ) =>
      (mdifferentiable_const (c := a i)).mul (h i).hPsiDiff4 using 1
    funext τ
    simp
  hFTransformS X τ := by
    simp only [(h _).hFTransformS, matrixFourierTransform, Finset.mul_sum]
    rw [Finset.sum_comm]
    exact Finset.sum_congr rfl fun Y _ => Finset.sum_congr rfl fun i _ => by ring
  hFTransformT X τ := by simp only [(h _).hFTransformT, Finset.mul_sum, mul_left_comm (a _)]
  hPsiTransformS τ := by simp only [(h _).hPsiTransformS, Finset.mul_sum, mul_left_comm (a _)]
  hPsiTransformT τ := by simp only [(h _).hPsiTransformT]
  hStage := (eventually_all.mpr fun i => (h i).hStage).mono fun _ hK => HasShiftedConvolution.sum_smul2 hK a

variable {lam : (ℕ × Matrix (Fin 2) (Fin 2) (ZMod p) →₀ ℚ) →ₗ[ℚ] ℚ}

private theorem functional_entries_even_det_supported (hLamBound : ∀ P ∈ matrixPrincipalPartSpan p ⊔ matrixIndexRelationSpan p, lam P = 0) :
    (∀ m X, functionalBasisCoefficient lam m (-X) = functionalBasisCoefficient lam m X) ∧
      ∀ (m : ℕ) X, (m : ZMod p) ≠ X.det → functionalBasisCoefficient lam m X = 0 := by
  refine ⟨fun m X => ?_, fun m X hm => ?_⟩
  · have := hLamBound _ (Submodule.mem_sup_right (Submodule.subset_span (Or.inr ⟨m, X, rfl⟩)))
    rw [map_sub, sub_eq_zero] at this
    rw [functionalBasisCoefficient, functionalBasisCoefficient, this]
  · rw [functionalBasisCoefficient, hLamBound _ (Submodule.mem_sup_right
      (Submodule.subset_span (Or.inl ⟨m, X, hm, rfl⟩))), Rat.cast_zero]

private theorem IsBoundedDenominatorMatrixForm.exists_modular_convolution_pair (hL : MatrixFourierIdentities) (hGen4 : jSurjectiveOrbits) {a : ℕ → ℤ}
    (ha : HasShiftedQExpansion2 1 1 modularJ fun k => (a k : ℂ)) (ha0 : a 0 = 1)
    (hLamBound : ∀ P ∈ matrixPrincipalPartSpan p ⊔ matrixIndexRelationSpan p, lam P = 0)
    {F : Matrix (Fin 2) (Fin 2) (ZMod p) → ℍ → ℂ} (hF : IsBoundedDenominatorMatrixForm F) :
    ∃ P : Polynomial ℂ, ModularConvolutionPair (functionalBasisCoefficient lam) F (normalizedJPolynomialDerivative P) := by
  obtain ⟨A, c, hc⟩ := hF.1.1
  obtain ⟨P, b, hb, hNondeg⟩ := exists_polynomial_j_deriv_coeffs hGen4 ha ha0 lam hLamBound hF hc
  exact ⟨P, fun X => (hc X).1.1, mdiff_normalized_j_poly_deriv hb.1, hF.1.2, hc.modular_T_transform,
    normalized_j_poly_deriv_S hGen4 hb.1, normalized_j_poly_deriv_T hGen4, (eventually_ge_atTop _).mono fun K hK =>
      shifted_convolution_of_deriv_coeffs hc (functional_entries_even_det_supported hLamBound).2 hb hNondeg hK⟩

private theorem exists_even_system_nonsingular_at (hL : MatrixFourierIdentities) (hW : frickeInvariance)
    (hE : frickeIntegralExpansion) (hG : frickeGaloisAction) (hS : wpDifferenceUnits) (hIndexJ : latticeJEqJ)
    (hGen4 : jSurjectiveOrbits) {a : ℕ → ℤ} (ha : HasShiftedQExpansion2 1 1 modularJ fun k => (a k : ℂ)) (ha0 : a 0 = 1)
    (hLamBound : ∀ P ∈ matrixPrincipalPartSpan p ⊔ matrixIndexRelationSpan p, lam P = 0) :
    ∃ (H : Matrix (Fin 2) (Fin 2) (ZMod p) → Matrix (Fin 2) (Fin 2) (ZMod p) → ℍ → ℂ)
      (V : Matrix (Fin 2) (Fin 2) (ZMod p) → ℍ → ℂ), (∀ Z, ModularConvolutionPair (functionalBasisCoefficient lam) (H Z) (V Z)) ∧
      (∀ Z, H (-Z) = H Z) ∧ (∀ Z, V (-Z) = V Z) ∧
      ∃ τ, (Matrix.of fun Z X => H Z X τ + oddDelta Z X).det ≠ 0 := by
  obtain ⟨τ₁, hτ₁⟩ := hGen4.1 1
  have key : ∀ v : Matrix (Fin 2) (Fin 2) (ZMod p) → ℂ,
      ∃ (f : Matrix (Fin 2) (Fin 2) (ZMod p) → ℍ → ℂ) (Ψ : ℍ → ℂ),
        (∀ X, v (-X) = v X) → ModularConvolutionPair (functionalBasisCoefficient lam) f Ψ ∧ ∀ X, f X τ₁ = v X := by
    intro v
    by_cases hWitness : ∀ X, v (-X) = v X
    · obtain ⟨n, F, s, hF, hs⟩ := even_matrix_function_fricke_span hW hE hG hS hIndexJ
        (τ₁ := τ₁) (by rw [hτ₁]; norm_num) (by rw [hτ₁]; norm_num) v hWitness
      choose P hP using fun i => (hF i).exists_modular_convolution_pair hL hGen4 ha ha0 hLamBound
      exact ⟨_, _, fun _ => ⟨ModularConvolutionPair.sum_smul2 hP s, hs⟩⟩
    · exact ⟨0, 0, fun h => absurd h hWitness⟩
  choose f Ψ hf using key
  let v : Matrix (Fin 2) (Fin 2) (ZMod p) → Matrix (Fin 2) (Fin 2) (ZMod p) → ℂ := fun Z X =>
    (if X = Z then 1 else 0) + if X = -Z then 1 else 0
  have hWitness : ∀ Z X, v Z (-X) = v Z X := fun Z X => by
    simp only [v, neg_eq_iff_eq_neg (a := X), neg_neg, add_comm]
  have hv' : ∀ Z, v (-Z) = v Z := fun Z => funext fun X => by simp only [v, neg_neg, add_comm]
  refine ⟨fun Z => f (v Z), fun Z => Ψ (v Z), fun Z => (hf _ (hWitness Z)).1,
    fun Z => congrArg f (hv' Z), fun Z => congrArg Ψ (hv' Z), τ₁, ?_⟩
  have : (Matrix.of fun Z X => f (v Z) X τ₁ + oddDelta Z X) = Matrix.diagonal fun _ => 2 := by
    ext Z X
    rw [Matrix.of_apply, (hf _ (hWitness Z)).2, Matrix.diagonal_apply]
    simp only [v, oddDelta, eq_comm (a := Z)]
    split_ifs <;> norm_num
  rw [this, Matrix.det_diagonal]
  exact Finset.prod_ne_zero_iff.mpr fun _ _ => two_ne_zero

end Estimates26

open scoped Manifold in
theorem exists_holomorphic_realization (hL : MatrixFourierIdentities) (hW : frickeInvariance) (hE : frickeIntegralExpansion) (hG : frickeGaloisAction) (hS : wpDifferenceUnits) (hIndexJ : latticeJEqJ)
    (hGen4 : jSurjectiveOrbits) {a : ℕ → ℤ} (ha : HasShiftedQExpansion2 1 1 modularJ (fun k => (a k : ℂ))) (ha0 : a 0 = 1) (lam : (ℕ × Matrix (Fin 2) (Fin 2) (ZMod p) →₀ ℚ) →ₗ[ℚ] ℚ) (hLamBound : ∀ P ∈ matrixPrincipalPartSpan p ⊔ matrixIndexRelationSpan p, lam P = 0) :
    ∃ (D : ℍ → ℂ) (G : Matrix (Fin 2) (Fin 2) (ZMod p) → ℍ → ℂ), MDiff D ∧ (∃ τ, D τ ≠ 0) ∧
      (∀ X τ, D τ ≠ 0 → MDifferentiableAt 𝓘(ℂ) 𝓘(ℂ) (G X) τ) ∧
      (∀ τ, D τ ≠ 0 ↔ D (ModularGroup.S • τ) ≠ 0) ∧ (∀ τ, D τ ≠ 0 ↔ D (ModularGroup.T • τ) ≠ 0) ∧
      (∀ X τ, D τ ≠ 0 → G X (ModularGroup.S • τ) =
        (τ : ℂ) ^ 2 * (((p : ℂ) ^ 2)⁻¹ * ∑ Y, ZMod.stdAddChar (-traceAdjugatePairing X Y) * G Y τ)) ∧
      (∀ X τ, D τ ≠ 0 → G X (ModularGroup.T • τ) = ZMod.stdAddChar X.det * G X τ) ∧
      (∀ F, IsBoundedDenominatorMatrixForm F → ∃ P : Polynomial ℂ, ∀ τ, D τ ≠ 0 →
        ∑ X, F X τ * G X τ = normalizedJPolynomialDerivative P τ) ∧
      ∃ y₀ : ℝ, ∀ τ : ℍ, y₀ < τ.im → D τ ≠ 0 ∧
        ∀ X, HasSum (fun m => functionalBasisCoefficient lam m X * Function.Periodic.qParam p τ ^ m) (G X τ) := by
  obtain ⟨H, V, hEntropyBound3, hH, hV, τ₀, hTauHalf⟩ :=
    exists_even_system_nonsingular_at hL hW hE hG hS hIndexJ hGen4 ha ha0 hLamBound
  have hp : 0 < p := (Fact.out : p.Prime).pos
  have hHReal : ∀ τ Z, (fun X => H (-Z) X τ) = fun X => H Z X τ := fun τ Z => by rw [hH]
  have hSolution : ∀ τ w, (Matrix.of fun Z X => H Z X τ + oddDelta Z X).det ≠ 0 →
      ((Matrix.of fun Z X => H Z X τ + oddDelta Z X)⁻¹ *ᵥ (fun Z => V Z τ) = w ↔
        (∀ X, w (-X) = w X) ∧ ∀ Z, ∑ X, H Z X τ * w X = V Z τ) :=
    fun τ w => augmented_inv_mul_vec_iff_even (hHReal τ) fun Z => congrFun (hV Z) τ
  have hM : ∀ Z X, MDiff fun τ => H Z X τ + oddDelta Z X := fun Z X =>
    ((hEntropyBound3 Z).hFDiff X).add mdifferentiable_const
  obtain ⟨K, hK⟩ := (Filter.eventually_all.mpr fun Z => (hEntropyBound3 Z).hStage).exists
  choose μ ν hμ hν hg using fun Z => (hK Z).add_odd_delta (functional_entries_even_det_supported hLamBound).1 Z
  have hSumTransformS : ∀ τ w Z, ∑ X, H Z X (ModularGroup.S • τ) * w X = ∑ X, H Z X τ * matrixFourierTransform w X :=
    fun τ w Z => by simp only [(hEntropyBound3 Z).hFTransformS, matrix_fourier_sum_swap]
  have hSumTransformT : ∀ (τ : ℍ) (w : Matrix (Fin 2) (Fin 2) (ZMod p) → ℂ) Z,
      ∑ X, H Z X (ModularGroup.T • τ) * (ZMod.stdAddChar X.det * w X) = ∑ X, H Z X τ * w X :=
    fun τ w Z => Finset.sum_congr rfl fun X _ => by
      rw [(hEntropyBound3 Z).hFTransformT]
      linear_combination H Z X τ * w X * std_add_char_mul_neg X.det
  have hNonzero : ∀ b : ZMod p, ZMod.stdAddChar b ≠ 0 := fun b =>
    left_ne_zero_of_mul_eq_one (std_add_char_mul_neg b)
  have hDLe2 : ∀ τ, (Matrix.of fun Z X => H Z X τ + oddDelta Z X).det ≠ 0 →
      (Matrix.of fun Z X => H Z X (ModularGroup.S • τ) + oddDelta Z X).det ≠ 0 := fun τ =>
    augmented_det_ne_zero_of_factor (hHReal τ) (hHReal _) matrixFourierTransform (hSumTransformS τ) (fun _ => matrix_fourier_even)
      fun w hw => funext fun X => by
        have := matrix_fourier_twice hL w (-X)
        rw [hw, neg_neg] at this
        simpa [matrixFourierTransform] using this.symm
  have hDT : ∀ τ, (Matrix.of fun Z X => H Z X τ + oddDelta Z X).det ≠ 0 ↔
      (Matrix.of fun Z X => H Z X (ModularGroup.T • τ) + oddDelta Z X).det ≠ 0 := fun τ =>
    ⟨augmented_det_ne_zero_of_factor (hHReal τ) (hHReal _) (fun w X => ZMod.stdAddChar (-X.det) * w X)
      (fun w Z => Finset.sum_congr rfl fun X _ => by rw [(hEntropyBound3 Z).hFTransformT]; ring)
      (fun w hw X => by rw [hw, det_neg_fin_two2])
      fun w hw => funext fun X => (mul_eq_zero.mp (congrFun hw X)).resolve_left (hNonzero _),
    augmented_det_ne_zero_of_factor (hHReal _) (hHReal τ) (fun w X => ZMod.stdAddChar X.det * w X)
      (fun w Z => (hSumTransformT τ w Z).symm) (fun w hw X => by rw [hw, det_neg_fin_two2])
      fun w hw => funext fun X => (mul_eq_zero.mp (congrFun hw X)).resolve_left (hNonzero _)⟩
  refine ⟨fun τ => (Matrix.of fun Z X => H Z X τ + oddDelta Z X).det,
    fun X τ => ((Matrix.of fun Z X => H Z X τ + oddDelta Z X)⁻¹ *ᵥ fun Z => V Z τ) X,
    mdiff_det_of_entries hM, ⟨τ₀, hTauHalf⟩,
    fun X τ hτ => mdifferentiable_at_inv_mul_vec hM (fun Z => (hEntropyBound3 Z).hPsiDiff4) X hτ,
    fun τ => ⟨hDLe2 τ, fun h => by simpa only [modular_S_smul_twice] using hDLe2 _ h⟩, hDT,
    fun X τ hτ => ?_, fun X τ hτ => ?_, fun F hF => ?_, eventually_hasSum_inv_mulVec hp hμ hν hg hTauHalf⟩
  · obtain ⟨heven, hNondeg⟩ := (hSolution τ _ hτ).mp rfl
    beta_reduce
    generalize (Matrix.of fun Z X => H Z X τ + oddDelta Z X)⁻¹ *ᵥ (fun Z => V Z τ) = w at *
    have := (hSolution _ (fun X => (τ : ℂ) ^ 2 * matrixFourierTransform w X) (hDLe2 τ hτ)).mpr
      ⟨fun X => by rw [matrix_fourier_even heven], fun Z => by
        simp only [mul_left_comm _ ((τ : ℂ) ^ 2), ← Finset.mul_sum]
        rw [hSumTransformS, (hEntropyBound3 Z).hPsiTransformS, ← hNondeg]
        simp only [matrix_fourier_twice hL, heven]⟩
    rw [this]
    beta_reduce
    rw [← matrix_fourier_even heven, matrixFourierTransform]
    simp only [trace_adjugate_pairing_neg_left]
  · obtain ⟨heven, hNondeg⟩ := (hSolution τ _ hτ).mp rfl
    beta_reduce
    generalize (Matrix.of fun Z X => H Z X τ + oddDelta Z X)⁻¹ *ᵥ (fun Z => V Z τ) = w at *
    exact congrFun ((hSolution _ (fun X => ZMod.stdAddChar X.det * w X) ((hDT τ).mp hτ)).mpr
      ⟨fun X => by rw [heven, det_neg_fin_two2], fun Z => by rw [hSumTransformT, hNondeg, (hEntropyBound3 Z).hPsiTransformT]⟩) X
  · obtain ⟨P, hP⟩ := hF.exists_modular_convolution_pair hL hGen4 ha ha0 hLamBound
    obtain ⟨K', φ, ψ, hφ, hψ, hfg⟩ := hP.hStage.exists
    exact ⟨P, fun τ hτ => dot_inv_mulVec_eq_of_convolution hp hμ hν hg hφ hψ hfg hτ⟩

end ArithmeticResults
