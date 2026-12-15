/- Reading edition
Combines controlled approximations for word-indexed tensor products into approximations
for powers of a direct sum tensor, with a logarithmic valuation allowance for the number
of words.
-/

module

public import P.Auxiliary.P.PlanarHalfPerimeterFacts

@[expose] public section

open Finset Filter Topology
noncomputable section
namespace AuxiliaryTheory.PlanarValuation.SigmaTensorApproximation
variable {P ι : Type} {X : P → Type} [Fintype P] [DecidableEq P] [∀ s, Fintype (X s)] [Fintype ι] [DecidableEq ι]

def wordTensor (a : ι → (∀ s, X s) → ℚ) {n : ℕ} (w : Fin n → ι) (z : ∀ s, Fin n → X s) : ℚ :=
  ∏ k, a (w k) fun s => z s k

def wordSigmaTensor {n : ℕ} (B : (Fin n → ι) → (∀ s, Fin n → X s) → ℚ) (z : ∀ s, Fin n → Σ _ : ι, X s) : ℚ :=
  sigmaTensor (X := fun _ s => Fin n → X s) B fun s => ⟨fun k => (z s k).1, fun k => (z s k).2⟩

variable [Nonempty P] {n : ℕ}

omit [∀ s, Fintype (X s)] in
theorem word_sigma_tensor_apply (B : (Fin n → ι) → (∀ s, Fin n → X s) → ℚ) (w : Fin n → ι) (x : ∀ s, Fin n → X s) :
    wordSigmaTensor B (fun s k => ⟨w k, x s k⟩) = B w x :=
  sigmaTensor_mk (W := fun _ s => Fin n → X s) B w x

omit [∀ s, Fintype (X s)] [Nonempty P] in
theorem common_word_or_zero (z : ∀ s, Fin n → Σ _ : ι, X s) :
    (∃ (w : Fin n → ι) (x : ∀ s, Fin n → X s), z = fun s k => ⟨w k, x s k⟩) ∨
      ((∀ B, wordSigmaTensor B z = 0) ∧ ∀ a : ι → (∀ s, X s) → ℚ, scale2 n (sigmaTensor (X := fun _ => X) a) z = 0) := by
  refine or_iff_not_imp_left.2 fun hz => ⟨fun B => by_contra fun h => hz ?_, fun a => by_contra fun h => hz ?_⟩
  · obtain ⟨w, x, hx⟩ := exists_mk_of_sigmaTensor_ne_zero h
    refine ⟨w, fun s k => (z s k).2, funext fun s => funext fun k => ?_⟩
    rw [← show (z s k).1 = w k from congrFun (congrArg Sigma.fst (congrFun hx s)) k]
  · choose w x hx using fun k => exists_mk_of_sigmaTensor_ne_zero (prod_ne_zero_iff.1 h k (mem_univ k))
    exact ⟨w, fun s k => x k s, funext fun s => funext fun k => congrFun (hx k) s⟩

omit [∀ s, Fintype (X s)] in
theorem sigma_tensor_pow_apply (a : ι → (∀ s, X s) → ℚ) (w : Fin n → ι) (x : ∀ s, Fin n → X s) :
    scale2 n (sigmaTensor (X := fun _ => X) a) (fun s k => ⟨w k, x s k⟩) = wordTensor a w x :=
  prod_congr rfl fun k _ => sigmaTensor_mk (W := fun _ => X) a (w k) fun s => x s k

omit [Nonempty P] in
theorem word_sigma_tensor_val_le {Q : Type} (F : TensorValuation Q) (B : (Fin n → ι) → (∀ s, Fin n → X s) → ℚ) (p : P → Q) {s : ℝ}
    (hB : ∀ w, B w ≠ 0 → F.val (mkLabeled (B w) p) ≤ s) (h0 : wordSigmaTensor B ≠ 0) :
    F.val (mkLabeled (wordSigmaTensor B) p) ≤ s + F.g p * (n * Real.log (Fintype.card ι)) := by
  have hs : 0 ≤ s := by
    by_contra hs
    obtain rfl : B = 0 := funext fun w => by_contra fun hw => hs ((F.nonneg2 _).trans (hB w hw))
    exact h0 (funext fun z => by simp [wordSigmaTensor, sigmaTensor])
  have h := F.val_pi_le (W := fun _ s => Fin n → X s) B p hs fun w => by
    by_cases hw : B w = 0
    · rwa [hw, F.zero]
    · exact hB w hw
  rw [Fintype.card_fun, Fintype.card_fin, Nat.cast_pow, Real.log_pow] at h
  refine (F.upper_companion (RatRestricts.sub' (S := wordSigmaTensor B) ?_ fun _ => ?_) p).trans h
  · exact fun _ z => ⟨fun k => (z k).1, fun k => (z k).2⟩
  · rfl

def ControlledApprox (F : Flat) (p : P → EuclideanPlane) (A B : (∀ s, X s) → ℚ) (N : ℚ) (E s : ℝ) : Prop :=
  Integral B ∧ (∀ z, |(B z : ℝ)| ≤ Real.exp E) ∧ (∀ z, ∃ k : ℤ, A z - B z = N * k) ∧ (B ≠ 0 → F.val (mkLabeled B p) ≤ s)

theorem controlled_approx_sigma_tensor_pow {F : Flat} {p : P → EuclideanPlane} {a : ι → (∀ s, X s) →
    ℚ} {B : (Fin n → ι) → (∀ s, Fin n → X s) → ℚ}
    {N : ℚ} {E s : ℝ} (h : ∀ w, ControlledApprox F p (wordTensor a w) (B w) N E s) :
    ControlledApprox F p (scale2 n (sigmaTensor (X := fun _ => X) a)) (wordSigmaTensor B) N E
      (s + Flat.halfSupportIntegral p * (n * Real.log (Fintype.card ι))) := by
  refine ⟨fun z => ?_, fun z => ?_, fun z => ?_, fun h0 => ?_⟩
  · exact Integral.sigmaTensor (W := fun _ s => Fin n → X s) (fun w => (h w).1) _
  · obtain ⟨w, x, rfl⟩ | ⟨hz, -⟩ := common_word_or_zero z
    · rw [word_sigma_tensor_apply]; exact (h w).2.1 x
    · rw [hz, Rat.cast_zero, abs_zero]; exact (Real.exp_pos E).le
  · obtain ⟨w, x, rfl⟩ | ⟨hz, hz'⟩ := common_word_or_zero z
    · rw [word_sigma_tensor_apply, sigma_tensor_pow_apply]; exact (h w).2.2.1 x
    · exact ⟨0, by simp [hz, hz']⟩
  · rw [← F.g_eq_half_support_integral]
    exact word_sigma_tensor_val_le F.toTensorValuation B p (fun w => (h w).2.2.2) h0

theorem modular_approx_sigma_tensor {F : Flat} (hF : F.PositivelyHomogeneous) (p : P → EuclideanPlane) (a : ι →
    (∀ s, X s) → ℚ) {t : ℝ} (ht : 0 ≤ t)
    (S : Finset ℕ) {s H c : ℝ} (b : ℕ → ℕ → ℕ)
    (hApprox23 : ∀ n > 0, ∀ ℓ ∈ S, ∀ w : Fin n → ι, ∃ B, ControlledApprox F p (wordTensor a w) B (ℓ ^ b n ℓ) (H * n) (s * n))
    (hMod3 : ∀ n > 0, ∀ (w : Fin n → ι) z, |(wordTensor a w z : ℝ)| * Real.exp (c * n) ≤ ∏ ℓ ∈ S, (ℓ : ℝ) ^ b n ℓ) :
    F.ModularTensorApproximation (mkLabeled (sigmaTensor (X := fun _ => X) a) fun s => t • p s) S
      (t * (s + Flat.halfSupportIntegral p * Real.log (Fintype.card ι))) H c := by
  refine ((eventually_gt_atTop 0).mono fun n hn => ?_).frequently
  choose! B hB using hApprox23 n hn
  refine ⟨b n, fun ℓ => wordSigmaTensor (B ℓ), fun ℓ hℓ => ?_, fun z => ?_⟩
  · obtain ⟨h1, h2, h3, h4⟩ := controlled_approx_sigma_tensor_pow (hB ℓ hℓ)
    refine ⟨h1, h2, h3, fun h0 => (hF (mkLabeled (wordSigmaTensor (B ℓ)) p) t ht).trans_le ?_⟩
    exact (mul_le_mul_of_nonneg_left (h4 h0) ht).trans_eq (by ring)
  · obtain ⟨w, x, rfl⟩ | ⟨-, hz⟩ := common_word_or_zero (X := X) (ι := ι) z
    · exact (sigma_tensor_pow_apply a w x).symm ▸ hMod3 n hn w x
    · rw [show scale2 n _ z = 0 from hz a, Rat.cast_zero, abs_zero, zero_mul]
      positivity

end AuxiliaryTheory.PlanarValuation.SigmaTensorApproximation
