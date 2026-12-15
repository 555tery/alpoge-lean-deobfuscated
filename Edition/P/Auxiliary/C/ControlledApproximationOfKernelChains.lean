/- Reading edition
Develops approximation modulo integers with bounded low-rank corrections, combines local
kernel replacements along finite chains, and extends product expansions subject to
stagewise count limits.
-/

module

public import P.Auxiliary.T.TruncatedProductsAndSeparationRank
import P.Auxiliary.F.FiniteTransferRecursion
import P.Auxiliary.B.BranchStateIndicatorElimination

@[expose] public section

namespace AuxiliaryTheory.SignedSumProduct
open Finset FiniteConstructions Classical
open Fintype (card)
noncomputable section
open W (F)

def Frame.ρ (Frame2 : Frame) (h i : ℕ) : ℝ := 2 * (2 * (Frame2.D * h) + 1) ^ i

section
variable {Z T Row Col : Type} [Fintype Z] [Fintype T]
structure KernelTestBounds (D i c : ℕ) (n : ℝ) (L : Row → Col → Z → T → T → LaurentPoly) : Prop where
  f670928 : ∀ xl rightPoint z hTLeL tr, VarsInRange 0 i (L xl rightPoint z hTLeL tr)
  norm : ∀ xl rightPoint, ∑ z, ∑ hTLeL, ∑ tr, norm2 D (L xl rightPoint z hTLeL tr) ≤ 2 ^ c
  left : HasRankAtMost n fun (p : Row × T) (q : Col × Z × T) => L p.1 q.1 q.2.1 p.2 q.2.2
  right : HasRankAtMost n fun (p : Row × Z × T) (q : Col × T) => L p.1 q.1 p.2.1 p.2.2 q.2
def contractKernel (L : Row → Col → Z → T → T → LaurentPoly) (Φ : Z → T → T → LaurentPoly) (xl : Row) (rightPoint : Col) : LaurentPoly :=
  ∑ z, ∑ hTLeL, ∑ tr, L xl rightPoint z hTLeL tr * Φ z hTLeL tr
end

def IsCompatible2 {Row Col : Type} [Fintype Col] (s h k : ℕ) (r : ℝ) (A B : Row → Col → ℚ) : Prop :=
  ∃ correction : Matrix Row Col ℚ, (correction.rank : ℝ) ≤ r ∧ (∀ x y, |correction x y| ≤ k * 2 ^ (h + 1)) ∧
    ∀ x y, IsNearInteger (2 * k / 2 ^ s) (A x y) (B x y + correction x y)

namespace IsCompatible2
variable {Row Col : Type} [Fintype Col] {s h k k' : ℕ} {r r' : ℝ} {A B C : Row → Col → ℚ}
lemma mono (H : IsCompatible2 s h k r A B) (e : r ≤ r') : IsCompatible2 s h k r' A B := H.imp fun _ a => ⟨a.1.trans e, a.2⟩
lemma of_entrywise_approx (hr : 0 ≤ r) (H : ∀ x y, IsNearInteger (2 * k / 2 ^ s) (A x y) (B x y)) : IsCompatible2 s h k r A B :=
  ⟨0, by simpa using hr, fun x y => by simp only [Matrix.zero_apply, abs_zero]; positivity,
    fun x y => by simpa using H x y⟩
lemma of_pointwise_eq (hr : 0 ≤ r) (H : ∀ x y, A x y = B x y) : IsCompatible2 s h k r A B :=
  of_entrywise_approx hr fun x y => H x y ▸ IsNearInteger.refl2 (by positivity) _
lemma congr {A' B' : Row → Col → ℚ} (H : IsCompatible2 s h k r A B) (e : ∀ x y, A' x y = A x y) (e' : ∀ x y, B' x y = B x y) :
    IsCompatible2 s h k r A' B' := by
  rwa [show A' = A from funext₂ e, show B' = B from funext₂ e']
lemma trans (H : IsCompatible2 s h k r A B) (H' : IsCompatible2 s h k' r' B C) : IsCompatible2 s h (k + k') (r + r') A C := by
  obtain ⟨M, r1, a1, c1⟩ := H
  obtain ⟨M', r2, a2, c2⟩ := H'
  refine ⟨M' + M, ?_, fun x y => ?_, fun x y => ?_⟩
  · have : ((M' + M).rank : ℝ) ≤ M'.rank + M.rank := by exact_mod_cast matrix_rank_add_le M' M
    linarith
  · have := abs_add_le (M' x y) (M x y)
    rw [Matrix.add_apply, Nat.cast_add, add_mul]
    linarith [a1 x y, a2 x y]
  · rw [Matrix.add_apply, ← add_assoc]
    refine ((c1 x y).trans ((c2 x y).add_right2 _)).mono (le_of_eq ?_)
    push_cast
    ring
end IsCompatible2

lemma Frame.rho_nonneg2 (Frame2 : Frame) (h i : ℕ) : 0 ≤ Frame2.ρ h i := by
  unfold Frame.ρ
  positivity
lemma Frame.rho_mono_stage (Frame2 : Frame) (h : ℕ) {i j : ℕ} (e : i ≤ j) : Frame2.ρ h i ≤ Frame2.ρ h j :=
  mul_le_mul_of_nonneg_left (pow_le_pow_right₀ (le_add_of_nonneg_left (by positivity)) e) zero_le_two

section
variable {Z T Row Col : Type} [Fintype Z] [Fintype T] {D i i' c c' m : ℕ} {n : ℝ} {L : Row → Col → Z → T → T → LaurentPoly}
  {Φ : Z → T → T → LaurentPoly}
lemma KernelTestBounds.mono (H : KernelTestBounds D i c n L) (e : i ≤ i') (e' : c ≤ c') : KernelTestBounds D i' c' n L :=
  ⟨fun xl rightPoint z a b => (H.f670928 xl rightPoint z a b).mono le_rfl e,
    fun xl rightPoint => (H.norm xl rightPoint).trans (pow_le_pow_right₀ one_le_two e'), H.left, H.right⟩
lemma KernelTestBounds.nonneg2 (H : KernelTestBounds D i c n L) : 0 ≤ n := H.left.nonneg2
private lemma KernelTestBounds.correction_rank_bound_nonneg (H : KernelTestBounds D i c n L) (Frame2 : Frame) (h j k : ℕ) :
    0 ≤ k * Frame2.ρ h j * n * card T / 2 ^ Frame2.Δ := by
  have := H.nonneg2
  have := Frame2.rho_nonneg2 h j
  positivity
lemma KernelTestBounds.contract_support_bound (H : KernelTestBounds D i c n L) (e : i ≤ i') (he : ∀ z a b, VarsInRange 0 i' (Φ z a b)) (xl rightPoint) :
    VarsInRange 0 i' (contractKernel L Φ xl rightPoint) :=
  VarsInRange.sum2 fun z _ => VarsInRange.sum2 fun a _ => VarsInRange.sum2 fun b _ => ((H.f670928 xl rightPoint z a b).mono le_rfl e).mul (he z a b)
private lemma contract_eq_sum_triples (xl rightPoint) : contractKernel L Φ xl rightPoint = ∑ q : Z × T × T, L xl rightPoint q.1 q.2.1 q.2.2 * Φ q.1 q.2.1 q.2.2 := by
  simp only [contractKernel, Fintype.sum_prod_type]
private lemma KernelTestBounds.norm' (H : KernelTestBounds D i c n L) (xl rightPoint) : ∑ q : Z × T × T, norm2 D (L xl rightPoint q.1 q.2.1 q.2.2) ≤ 2 ^ c := by
  simpa only [Fintype.sum_prod_type] using H.norm xl rightPoint
lemma KernelTestBounds.norm_contract_le (H : KernelTestBounds D i c n L) (hn : ∀ z a b, norm2 D (Φ z a b) ≤ 2 ^ m) (xl rightPoint) :
    norm2 D (contractKernel L Φ xl rightPoint) ≤ 2 ^ (c + m) := by
  rw [contract_eq_sum_triples]
  refine (norm_sum_le2 _ _).trans ?_
  simpa using sum_norm_mul_le_pow_add (M := fun q (_ : Unit) => Φ q.1 q.2.1 q.2.2) (H.norm' xl rightPoint) fun q => by
    simpa using hn _ _ _
private lemma contract_sum_mul_eq_sum_prod {Y : Type} [Fintype Y] (M G : Z → T → T → Y → LaurentPoly) (xl rightPoint) :
    contractKernel L (fun z a b => ∑ y, M z a b y * G z a b y) xl rightPoint = ∑ q : (Z × T × T) × Y,
      L xl rightPoint q.1.1 q.1.2.1 q.1.2.2 * M q.1.1 q.1.2.1 q.1.2.2 q.2 * G q.1.1 q.1.2.1 q.1.2.2 q.2 := by
  simp only [contractKernel, Fintype.sum_prod_type, mul_sum, mul_assoc]
private lemma KernelTestBounds.sum_norm_mul_le_two_pow_add {Y : Type} [Fintype Y] (H : KernelTestBounds D i c n L) {M : Z → T → T → Y → LaurentPoly}
    (hn : ∀ z a b, ∑ y, norm2 D (M z a b y) ≤ 2 ^ m) (xl rightPoint) : ∑ q : (Z × T × T) × Y,
      norm2 D (L xl rightPoint q.1.1 q.1.2.1 q.1.2.2 * M q.1.1 q.1.2.1 q.1.2.2 q.2) ≤ 2 ^ (c + m) := by
  rw [Fintype.sum_prod_type]
  exact sum_norm_mul_le_pow_add (L := fun q : Z × T × T => L xl rightPoint q.1 q.2.1 q.2.2)
    (M := fun q y => M q.1 q.2.1 q.2.2 y) (H.norm' xl rightPoint) fun q => hn q.1 q.2.1 q.2.2
private lemma KernelTestBounds.contract_separation_left {n' : ℝ} (H : KernelTestBounds D i c n L) (hl : HasRankAtMost n' fun a (q : Z × T) => Φ q.1 a q.2) :
    HasRankAtMost (n * n') (contractKernel L Φ) :=
  (H.left.mul (hl.comp Prod.snd Prod.snd)).sum2.congr fun xl rightPoint => by
    simp only [contractKernel, Fintype.sum_prod_type]
    exact sum_comm
private lemma KernelTestBounds.contract_separation_right {n' : ℝ} (H : KernelTestBounds D i c n L) (hr : HasRankAtMost n' fun (q : Z × T) b => Φ q.1 q.2 b) :
    HasRankAtMost (n * n') (contractKernel L Φ) :=
  (H.right.mul (hr.comp Prod.snd Prod.snd)).sum2.congr fun xl rightPoint => by simp only [contractKernel, Fintype.sum_prod_type]
private lemma KernelTestBounds.filtered_contract_rank_and_abs_le [Fintype Row] [Fintype Col] {H : ℕ → ℕ} {h : ℕ} {n' : ℝ} (hL : KernelTestBounds D i c n L) (hD : 0 < D)
    (hi : 1 ≤ i) (he : ∀ z a b, VarsInRange 0 i (Φ z a b)) (hn : ∀ z a b, norm2 D (Φ z a b) ≤ 2 ^ m) (hc : c + m ≤ h)
    (hw : HasRankAtMost n' (contractKernel L Φ)) :
    ((Matrix.of fun x y => frameEval H i (contractKernel L Φ x y)).rank : ℝ) ≤ (2 * (D * h) + 1) ^ i * n' ∧
      ∀ x y, |frameEval H i (contractKernel L Φ x y)| ≤ 2 ^ h := by
  have hn' x y : norm2 D (contractKernel L Φ x y) ≤ 2 ^ h := (hL.norm_contract_le hn x y).trans (pow_le_pow_right₀ one_le_two hc)
  refine ⟨?_, fun x y => ?_⟩
  · simpa only [Nat.cast_mul, frameEval] using
      rank_filtered_matrix_le (d := D * h) (PrefixBounded H i) _ hw (hL.contract_support_bound le_rfl he) fun x y e => stage_sequence_length_le hD (hn' x y)
  · exact_mod_cast (abs_truncEval_le_norm (H := H) hi (hL.contract_support_bound le_rfl he x y)).trans (hn' x y)
end

section
variable {Z Z' T T' A Row Col : Type} [Fintype Z] [Fintype Z'] [Fintype T] [Fintype T'] [Fintype A] {D i c m : ℕ}
  {n : ℝ} {L : Row → Col → Z' → T' × T → T' × T → LaurentPoly} {M : Z' → T' → T' → A → LaurentPoly}
private def pushforwardTestKernel (L : Row → Col → Z' → T' × T → T' × T → LaurentPoly) (M : Z' → T' → T' → A → LaurentPoly)
    (r : Z' → T' → T' → A → Z) (xl : Row) (rightPoint : Col) (z : Z) (a b : T) : LaurentPoly :=
  weightPushforward (fun q : (Z' × T' × T') × A => L xl rightPoint q.1.1 (q.1.2.1, a) (q.1.2.2, b) * M q.1.1 q.1.2.1 q.1.2.2 q.2)
    (fun q => r q.1.1 q.1.2.1 q.1.2.2 q.2) z

private lemma contract_eq_contract_pushforward (r : Z' → T' → T' → A → Z) (Φ : Z → T → T → LaurentPoly) (xl rightPoint) :
    contractKernel L (fun z a b => ∑ y, M z a.1 b.1 y * Φ (r z a.1 b.1 y) a.2 b.2) xl rightPoint = contractKernel (pushforwardTestKernel L M r) Φ xl rightPoint := by
  rw [contract_sum_mul_eq_sum_prod, sum_extract_paired_coordinates, contractKernel]
  refine Eq.symm ((sum_rotate_three _).trans ?_)
  simp only [pushforwardTestKernel, sum_weight_pushforward_mul]

private lemma KernelTestBounds.weighted_sum2 (H : KernelTestBounds D i c n L) (r : Z' → T' → T' → A → Z) (he : ∀ z a b y, VarsInRange 0 i (M z a b y))
    (hn : ∀ z a b, ∑ y, norm2 D (M z a b y) ≤ 2 ^ m) : KernelTestBounds D i (c + m) (card T' * n) (pushforwardTestKernel L M r) where
  f670928 xl rightPoint z a b := support_range_weight_pushforward (fun _ => (H.f670928 _ _ _ _ _).mul (he _ _ _ _)) _ _
  norm xl rightPoint := by
    have := H.sum_norm_mul_le_two_pow_add (M := fun z a b y => M z a.1 b.1 y) (fun z a b => hn z a.1 b.1) xl rightPoint
    rw [sum_extract_paired_coordinates] at this
    rw [sum_rotate_three]
    exact (sum_le_sum fun a _ => sum_le_sum fun b _ => sum_norm_weight_pushforward_le _ _).trans this
  left := (HasRankAtMost.pairing_radical_bound fun a' : T' => HasRankAtMost.sum_right_coordinate (Y' := Z' × T' × A)
      ((H.left.comp (fun p => (p.1, a', p.2)) fun q => (q.1.1, q.2.1, q.2.2.1, q.1.2.2)).mul_right2 fun q =>
        M q.2.1 a' q.2.2.1 q.2.2.2 * indicator2 (q.1.2.1 = r q.2.1 a' q.2.2.1 q.2.2.2))).congr fun p q => by
    simp only [pushforwardTestKernel, weightPushforward, Fintype.sum_prod_type, mul_comm (indicator2 _), mul_assoc]
    exact sum_comm
  right := (HasRankAtMost.pairing_radical_bound fun b' : T' => HasRankAtMost.sum_right_coordinate (Y' := Z' × T' × A)
      ((H.right.swap.comp (fun q => (q.1, b', q.2)) fun p => (p.1.1, p.2.1, p.2.2.1, p.1.2.2)).mul_right2 fun p =>
        M p.2.1 p.2.2.1 b' p.2.2.2 * indicator2 (p.1.2.1 = r p.2.1 p.2.2.1 b' p.2.2.2))).swap.congr fun p q => by
    simp only [pushforwardTestKernel, weightPushforward, Fintype.sum_prod_type, mul_comm (indicator2 _), mul_assoc]
    exact (sum_rotate_three _).symm
end

def kernelApprox (Frame2 : Frame) (h i k c : ℕ) {Z T : Type} [Fintype Z] [Fintype T] (Φ Φ' : Z → T → T → LaurentPoly) : Prop :=
  ∀ (Row Col : Type) [Fintype Row] [Fintype Col] (n : ℝ) (L : Row → Col → Z → T → T → LaurentPoly), KernelTestBounds Frame2.D i c n L →
    IsCompatible2 Frame2.s h k (k * Frame2.ρ h (i + k) * n * card T / 2 ^ Frame2.Δ)
      (fun xl rightPoint => frameEval Frame2.H i (contractKernel L Φ xl rightPoint)) fun xl rightPoint => frameEval Frame2.H (i + k) (contractKernel L Φ' xl rightPoint)

namespace kernelApprox
variable {Frame2 : Frame} {h i k k' c c' : ℕ} {Z Z' T T' : Type} [Fintype Z] [Fintype Z'] [Fintype T] [Fintype T']
  {Φ Φ' finalKernel : Z → T → T → LaurentPoly}
lemma refl2 (Φ : Z → T → T → LaurentPoly) : kernelApprox Frame2 h i 0 c Φ Φ :=
  fun _ _ _ _ _ _ hL => .of_pointwise_eq (hL.correction_rank_bound_nonneg ..) fun _ _ => rfl
lemma mono (H : kernelApprox Frame2 h i k c Φ Φ') (e : c' ≤ c) : kernelApprox Frame2 h i k c' Φ Φ' :=
  fun _ _ _ _ n L hL => H _ _ n L (hL.mono le_rfl e)
lemma congr {Ψ leftMap} (H : kernelApprox Frame2 h i k c Φ Φ') (e : ∀ z a b, Ψ z a b = Φ z a b) (e' : ∀ z a b, leftMap z a b = Φ' z a b) :
    kernelApprox Frame2 h i k c Ψ leftMap := by
  rwa [show Ψ = Φ from funext₃ e, show leftMap = Φ' from funext₃ e']
lemma trans (H : kernelApprox Frame2 h i k c Φ Φ') (H' : kernelApprox Frame2 h (i + k) k' c Φ' finalKernel) : kernelApprox Frame2 h i (k + k') c Φ finalKernel := by
  intro Row Col _ _ n L hL
  rw [← add_assoc]
  refine ((H _ _ n L hL).trans (H' _ _ n L (hL.mono (Nat.le_add_right ..) le_rfl))).mono ?_
  have := hL.nonneg2
  rw [Nat.cast_add, add_mul, add_mul, add_mul, add_div]
  gcongr
  exact Frame2.rho_mono_stage h (Nat.le_add_right ..)
lemma trivial_extension {h'} (hF : Frame2.Flat i (i + k) h') (he : ∀ z a b, VarsInRange 0 i (Φ z a b)) : kernelApprox Frame2 h i k c Φ Φ :=
  fun _ _ _ _ _ _ hL => .of_pointwise_eq (hL.correction_rank_bound_nonneg ..) fun xl rightPoint => (evaluation_eq_of_flat_interval hF (hL.contract_support_bound le_rfl he xl rightPoint)).symm
lemma step_of_flat_evaluation {m h'} (hF : Frame2.Flat i (i + 1) h') (hE : ∀ z a b, AgreesOffVar i (Φ' z a b) (Φ z a b))
    (he : ∀ z a b, VarsInRange 0 (i + 1) (Φ' z a b)) (hn : ∀ z a b, norm2 Frame2.D (Φ' z a b) ≤ 2 ^ m) (hc : c + m + Frame2.s ≤ h') :
    kernelApprox Frame2 h i 1 c Φ Φ' := by
  refine fun _ _ _ _ n L hL => .of_entrywise_approx (hL.correction_rank_bound_nonneg ..) fun xl rightPoint => ?_
  have e : frameEval Frame2.H i (contractKernel L Φ xl rightPoint) = frameEval Frame2.H i (contractKernel L Φ' xl rightPoint) := by
    have := (AgreesOffVar.sum2 (s := univ) fun z _ => AgreesOffVar.sum2 (s := univ) fun a _ => AgreesOffVar.sum2 (s := univ) fun b _ =>
      (AgreesOffVar.refl2 (L xl rightPoint z a b)).mul (hE z a b)).frameEval (H := Frame2.H) 1
    simpa only [one_mul, contractKernel] using this.symm
  rw [e]
  refine (trunc (s := Frame2.s) (hL.contract_support_bound i.le_succ he xl rightPoint) (hL.norm_contract_le hn xl rightPoint) ?_).mono ?_
  · exact hc.trans (hF.height_bounds le_rfl i.lt_succ_self).2.2
  · gcongr
    norm_num
lemma exists_common_frame_coordinates {Y U : Type} [Fintype Y] [Fintype U] {m u σ h' : ℕ} {p : GadgetParams} (hF : Frame2.Flat i (i + 1) h')
    (L : Z → T → T → Y → LaurentPoly) (I : Z → T → T → Y → U → Prop) (g : Z → T → T → Y → U → TriState → LaurentPoly)
    (hL : ∀ z a b y, VarsInRange 0 i (L z a b y)) (hn : ∀ z a b, ∑ y, norm2 Frame2.D (L z a b y) ≤ 2 ^ m)
    (hg : ∀ z a b y u, IsSplitGadget Frame2.D i p (I z a b y u) (g z a b y u)) (hU : card U ≤ u)
    (hc : c + m + u * (p.m + 2) + Frame2.s ≤ h') (hp : p.AdmissibleScale h' u σ) :
    kernelApprox Frame2 h i 1 c (fun z a b => ∑ y, L z a b y * ∏ u, indicator2 (I z a b y u))
      fun z a b => ∑ y, L z a b y * ∑ st : U → TriState, indicator2 (boundedBranchCounts σ st) * ∏ u, g z a b y u (st u) := by
  refine fun _ _ _ _ n L' hL' => .of_entrywise_approx (hL'.correction_rank_bound_nonneg ..) fun xl rightPoint => ?_
  obtain ⟨h1, h2, h3⟩ := hF.height_bounds le_rfl i.lt_succ_self
  rw [contract_sum_mul_eq_sum_prod, contract_sum_mul_eq_sum_prod, Nat.cast_one, mul_one]
  exact filtered_truncation_mod_one _ (fun q : (Z × T × T) × Y => I q.1.1 q.1.2.1 q.1.2.2 q.2) (fun q => g q.1.1 q.1.2.1 q.1.2.2 q.2)
    h1 h2 h3 (fun q => (hL'.f670928 _ _ _ _ _).mul (hL _ _ _ _)) (hL'.sum_norm_mul_le_two_pow_add hn xl rightPoint) (fun q u => hg ..) hU hc hp
lemma drop {m : ℕ} {dropPoly right2 : Z → T → T → LaurentPoly} (hF : Frame2.Flat i (i + 1) h)
    (e : ∀ z a b, Φ z a b = Φ' z a b + dropPoly z a b + right2 z a b)
    (he : ∀ z a b, VarsInRange 0 i (Φ' z a b) ∧ VarsInRange 0 i (dropPoly z a b) ∧ VarsInRange 0 i (right2 z a b))
    (hn : ∀ z a b, norm2 Frame2.D (dropPoly z a b) ≤ 2 ^ m ∧ norm2 Frame2.D (right2 z a b) ≤ 2 ^ m) (hc : c + m ≤ h)
    (hl : HasRankAtMost (card T / 2 ^ Frame2.Δ) fun a (q : Z × T) => dropPoly q.1 a q.2)
    (hr : HasRankAtMost (card T / 2 ^ Frame2.Δ) fun (q : Z × T) b => right2 q.1 q.2 b) : kernelApprox Frame2 h i 1 c Φ Φ' := by
  intro Row Col _ _ n L hL
  obtain ⟨r1, a1⟩ := hL.filtered_contract_rank_and_abs_le (H := Frame2.H) Frame2.D_pos hF.1 (fun z a b => (he z a b).2.1) (fun z a b => (hn z a b).1) hc
    (hL.contract_separation_left hl)
  obtain ⟨r2, a2⟩ := hL.filtered_contract_rank_and_abs_le (H := Frame2.H) Frame2.D_pos hF.1 (fun z a b => (he z a b).2.2) (fun z a b => (hn z a b).2) hc
    (hL.contract_separation_right hr)
  refine ⟨(.of fun x y => frameEval Frame2.H i (contractKernel L dropPoly x y)) + .of fun x y => frameEval Frame2.H i (contractKernel L right2 x y), ?_,
    fun x y => ?_, fun x y => ?_⟩
  · refine (Nat.cast_le.2 (matrix_rank_add_le _ _)).trans ?_
    have := hL.nonneg2
    calc _ ≤ Frame2.ρ h i * n * card T / 2 ^ Frame2.Δ := by
          rw [Nat.cast_add, Frame.ρ]
          refine (add_le_add r1 r2).trans (le_of_eq ?_)
          ring
      _ ≤ _ := by
          rw [Nat.cast_one, one_mul]
          gcongr
          exact Frame2.rho_mono_stage h i.le_succ
  · refine (abs_add_le _ _).trans ((add_le_add (a1 x y) (a2 x y)).trans (le_of_eq ?_))
    push_cast
    ring
  · have split : contractKernel L Φ x y = contractKernel L Φ' x y + (contractKernel L dropPoly x y + contractKernel L right2 x y) := by
      simp only [contractKernel, e, mul_add, sum_add_distrib, add_assoc]
    simp only [Matrix.add_apply, Matrix.of_apply]
    rw [evaluation_eq_of_flat_interval hF (hL.contract_support_bound le_rfl (fun z a b => (he z a b).1) x y), split, frameEval, weightedEval_add, weightedEval_add]
    exact IsNearInteger.refl2 (by positivity) _
lemma weighted_sum2 {A : Type} [Fintype A] {m : ℕ} (H : kernelApprox Frame2 h i k (c + m) Φ Φ') (M : Z' → T' → T' → A → LaurentPoly)
    (r : Z' → T' → T' → A → Z) (he : ∀ z a b y, VarsInRange 0 i (M z a b y))
    (hn : ∀ z a b, ∑ y, norm2 Frame2.D (M z a b y) ≤ 2 ^ m) :
    kernelApprox Frame2 h i k c (fun z (a b : T' × T) => ∑ y, M z a.1 b.1 y * Φ (r z a.1 b.1 y) a.2 b.2)
      fun z a b => ∑ y, M z a.1 b.1 y * Φ' (r z a.1 b.1 y) a.2 b.2 := by
  intro Row Col _ _ n L hL
  refine ((H _ _ _ _ (hL.weighted_sum2 r he hn)).congr (fun xl rightPoint => ?_) fun xl rightPoint => ?_).mono (le_of_eq ?_)
  · rw [contract_eq_contract_pushforward]
  · rw [contract_eq_contract_pushforward]
  · rw [Fintype.card_prod, Nat.cast_mul]
    ring
lemma reindex_endpoints (H : kernelApprox Frame2 h i k c Φ Φ') (e : T' ≃ T) :
    kernelApprox Frame2 h i k c (fun z a b => Φ z (e a) (e b)) fun z a b => Φ' z (e a) (e b) := by
  intro Row Col _ _ n L hL
  have hp (Ψ : Z → T → T → LaurentPoly) xl rightPoint : contractKernel L (fun z a b => Ψ z (e a) (e b)) xl rightPoint =
      contractKernel (fun xl rightPoint z a b => L xl rightPoint z (e.symm a) (e.symm b)) Ψ xl rightPoint := by
    simp only [contractKernel, ← e.sum_comp, e.symm_apply_apply]
  have hL' : KernelTestBounds Frame2.D i c n fun xl rightPoint z a b => L xl rightPoint z (e.symm a) (e.symm b) :=
    ⟨fun _ _ _ _ _ => hL.f670928 _ _ _ _ _, fun xl rightPoint => by
      simpa only [← e.sum_comp, e.symm_apply_apply] using hL.norm xl rightPoint,
    hL.left.comp (fun p : Row × T => (p.1, e.symm p.2)) fun q : Col × Z × T => (q.1, q.2.1, e.symm q.2.2),
    hL.right.comp (fun p : Row × Z × T => (p.1, p.2.1, e.symm p.2.2)) fun q : Col × T => (q.1, e.symm q.2)⟩
  rw [Fintype.card_congr e]
  exact (H _ _ n _ hL').congr (fun xl rightPoint => by rw [hp]) fun xl rightPoint => by rw [hp]
end kernelApprox

def joinedRays {Γ CellAssignment O T Row Col : Type} [Fintype Γ] [Fintype CellAssignment] {B : ℕ} (e : Fin B → (CellAssignment ≃ O × T))
    (Ll : Γ → Row → CellAssignment → LaurentPoly) (Lr : Γ → Col → CellAssignment → LaurentPoly) (squareSlot : Fin B → Γ × O × O → T → T → LaurentPoly) (xl : Row) (rightPoint : Col) : LaurentPoly :=
  ∑ γ, ∑ sg : Fin (B + 1) → CellAssignment, Ll γ xl (sg 0) * Lr γ rightPoint (sg (.last B)) *
    ∏ c, squareSlot c (γ, (e c (sg c.castSucc)).1, (e c (sg c.succ)).1) (e c (sg c.castSucc)).2 (e c (sg c.succ)).2

section
variable {Γ CellAssignment O T Row Col : Type} [Fintype Γ] [Fintype CellAssignment] [Fintype O] [Fintype T]
private def reindexCellKernel (e : CellAssignment ≃ O × T) (C : Γ × O × O → T → T → LaurentPoly) (γ : Γ) (s s' : CellAssignment) : LaurentPoly :=
  C (γ, (e s).1, (e s').1) (e s).2 (e s').2
private def endpointTestKernel (e : CellAssignment ≃ O × T) (Ll : Γ → Row → CellAssignment → LaurentPoly) (R : Γ → Col → CellAssignment → LaurentPoly) (xl : Row) (rightPoint : Col)
    (z : Γ × O × O) (a b : T) : LaurentPoly := Ll z.1 xl (e.symm (z.2.1, a)) * R z.1 rightPoint (e.symm (z.2.2, b))

private lemma sum_eq_sum_endpoint_states {K : Type} [AddCommMonoid K] (e : CellAssignment ≃ O × T) (G : Γ → CellAssignment → CellAssignment → K) :
    ∑ z : Γ × O × O, ∑ a, ∑ b, G z.1 (e.symm (z.2.1, a)) (e.symm (z.2.2, b)) = ∑ γ, ∑ s, ∑ s', G γ s s' := by
  simp only [← e.symm.sum_comp, Fintype.sum_prod_type]
  exact sum_congr rfl fun γ _ => sum_congr rfl fun o _ => sum_comm

private lemma contract_endpoint_test_eq (e : CellAssignment ≃ O × T) (Ll : Γ → Row → CellAssignment → LaurentPoly) (R : Γ → Col → CellAssignment → LaurentPoly)
    (C : Γ × O × O → T → T → LaurentPoly) (xl rightPoint) :
    contractKernel (endpointTestKernel e Ll R) C xl rightPoint = ∑ γ, ∑ s', (∑ s, Ll γ xl s * reindexCellKernel e C γ s s') * R γ rightPoint s' := by
  simp only [sum_mul]
  rw [sum_congr rfl fun γ _ => sum_comm, ← sum_eq_sum_endpoint_states e]
  simp only [contractKernel, endpointTestKernel, reindexCellKernel, e.apply_symm_apply, mul_right_comm]

private lemma endpoint_test_bounds {D i g a b : ℕ} (e : CellAssignment ≃ O × T) {Ll : Γ → Row → CellAssignment → LaurentPoly} {R : Γ → Col → CellAssignment → LaurentPoly}
    (e1 : ∀ γ x s, VarsInRange 0 i (Ll γ x s)) (e2 : ∀ γ x s, VarsInRange 0 i (R γ x s)) (n1 : ∀ γ x s, norm2 D (Ll γ x s) ≤ 2 ^ a)
    (degreeBound4 : ∀ γ x s, norm2 D (R γ x s) ≤ 2 ^ b) (hΓ : card Γ ≤ 2 ^ g) (hS : card CellAssignment ≤ 2 ^ g) :
    KernelTestBounds D i (g + g + g + (a + b)) (card (Γ × O)) (endpointTestKernel e Ll R) where
  f670928 _ _ _ _ _ := (e1 _ _ _).mul (e2 _ _ _)
  norm xl rightPoint := by
    refine (sum_eq_sum_endpoint_states e fun γ s s' => norm2 D (Ll γ xl s * R γ rightPoint s')).le.trans ?_
    simp only [← Fintype.sum_prod_type']
    refine sum_norm_le_of_card_bound ?_ fun q => norm_mul_le_pow_add (n1 _ _ _) (degreeBound4 _ _ _)
    simp only [Fintype.card_prod, pow_add, ← mul_assoc]
    gcongr
  left := HasRankAtMost.index (fun (j : Γ × O) (p : Row × T) => Ll j.1 p.1 (e.symm (j.2, p.2)))
    (fun q : Col × (Γ × O × O) × T => R q.2.1.1 q.1 (e.symm (q.2.1.2.2, q.2.2))) fun q => (q.2.1.1, q.2.1.2.1)
  right := (HasRankAtMost.index (fun (j : Γ × O) (q : Col × T) => R j.1 q.1 (e.symm (j.2, q.2)))
    (fun p : Row × (Γ × O × O) × T => Ll p.2.1.1 p.1 (e.symm (p.2.1.2.1, p.2.2)))
    fun p => (p.2.1.1, p.2.1.2.2)).swap.congr fun _ _ => mul_comm _ _

private lemma controlled_approx_chain_recursion {Frame2 : Frame} [Fintype Row] [Fintype Col] {B h i k c l m g : ℕ} (e : Fin B → (CellAssignment ≃ O × T))
    (Ll : Γ → Row → CellAssignment → LaurentPoly) (Lr : Γ → Col → CellAssignment → LaurentPoly) (squareSlot rightSlot : Fin B → Γ × O × O → T → T → LaurentPoly)
    (H : ∀ j, kernelApprox Frame2 h (i + j.1 * k) k c (squareSlot j) (rightSlot j))
    (e1 : ∀ γ x s, VarsInRange 0 i (Ll γ x s)) (e2 : ∀ γ x s, VarsInRange 0 i (Lr γ x s)) (hExpEqPow2 : ∀ j z a b, VarsInRange 0 i (squareSlot j z a b))
    (hPenaltyBound : ∀ j z a b, VarsInRange 0 (i + (j.1 + 1) * k) (rightSlot j z a b))
    (n1 : ∀ γ x s, norm2 Frame2.D (Ll γ x s) ≤ 2 ^ l) (degreeBound4 : ∀ γ x s, norm2 Frame2.D (Lr γ x s) ≤ 2 ^ m)
    (sampleDegrees : ∀ j z a b, norm2 Frame2.D (squareSlot j z a b) ≤ 2 ^ m) (hRightNormBound : ∀ j z a b, norm2 Frame2.D (rightSlot j z a b) ≤ 2 ^ m)
    (hΓ : card Γ ≤ 2 ^ g) (hS : card CellAssignment ≤ 2 ^ g) (hc : l + 2 * g + B * (g + m) ≤ c) :
    IsCompatible2 Frame2.s h (B * k) (B * k * Frame2.ρ h (i + B * k) * card Γ * card CellAssignment / 2 ^ Frame2.Δ)
      (fun xl rightPoint => frameEval Frame2.H i (∑ γ, ∑ s, Ll γ xl s * transfer2 (fun j => reindexCellKernel (e j) (squareSlot j) γ) (Lr γ rightPoint) s))
      fun xl rightPoint => frameEval Frame2.H (i + B * k)
        (∑ γ, ∑ s, Ll γ xl s * transfer2 (fun j => reindexCellKernel (e j) (rightSlot j) γ) (Lr γ rightPoint) s) := by
  induction B generalizing i l Ll with
  | zero => exact .of_pointwise_eq (by simp) fun xl rightPoint => by simp [transfer2]
  | succ B ih =>
    have first := H 0 _ _ _ _ ((endpoint_test_bounds (e 0)
      (R := fun γ rightPoint => transfer2 (fun j : Fin B => reindexCellKernel (e j.succ) (squareSlot j.succ) γ) (Lr γ rightPoint)) e1
      (fun γ x s => transfer_support_bounds (fun _ _ _ => hExpEqPow2 _ _ _ _) (e2 γ x) s) n1
      (fun γ x s => transfer_norm_bound hS (fun _ _ _ => sampleDegrees _ _ _ _) (degreeBound4 γ x) s) hΓ hS).mono (Nat.le_add_right ..)
      (by rw [add_one_mul] at hc; omega))
    have hk : i ≤ i + k := Nat.le_add_right ..
    have hTailInduction := ih (i := i + k) (l := g + (l + m)) (fun j => e j.succ)
      (fun γ xl s' => ∑ s, Ll γ xl s * reindexCellKernel (e 0) (rightSlot 0) γ s s') (fun j => squareSlot j.succ) (fun j => rightSlot j.succ)
      (fun j => by convert H j.succ using 1; rw [Fin.val_succ]; ring)
      (fun γ x s' => VarsInRange.sum2 fun s _ => ((e1 _ _ _).mono le_rfl hk).mul ((hPenaltyBound 0 _ _ _).mono le_rfl (by simp)))
      (fun γ x s => (e2 γ x s).mono le_rfl hk) (fun j z a b => (hExpEqPow2 _ z a b).mono le_rfl hk)
      (fun j z a b => (hPenaltyBound j.succ z a b).mono le_rfl (by rw [Fin.val_succ]; exact le_of_eq (by ring)))
      (fun γ x s' => (norm_sum_le2 _ _).trans
        (sum_norm_le_of_card_bound hS fun s => norm_mul_le_pow_add (n1 _ _ _) (hRightNormBound 0 _ _ _)))
      (fun j => sampleDegrees j.succ) (fun j => hRightNormBound j.succ) (by rw [add_one_mul] at hc; omega)
    simp only [contract_endpoint_test_eq, Fin.val_zero, zero_mul, add_zero] at first
    simp only [sum_mul_transfer_succ]
    rw [show (B + 1) * k = k + B * k by ring, ← add_assoc]
    refine (first.trans hTailInduction).mono ?_
    rw [Fintype.card_congr (e 0), Fintype.card_prod, Fintype.card_prod]
    have := Frame2.rho_mono_stage h (Nat.le_add_right (i + k) (B * k))
    calc _ ≤ k * Frame2.ρ h (i + k + B * k) * (card Γ * card O : ℕ) * card T / 2 ^ Frame2.Δ + _ := by gcongr
      _ = _ := by
        push_cast
        ring
end

theorem controlled_approx_line_family {Frame2 : Frame} {Γ CellAssignment O T Row Col : Type} [Fintype Γ] [Fintype CellAssignment] [Fintype O] [Fintype T] [Fintype Row]
    [Fintype Col] {B h i k c m g : ℕ} (e : Fin B → (CellAssignment ≃ O × T)) (Ll : Γ → Row → CellAssignment → LaurentPoly) (Lr : Γ → Col → CellAssignment → LaurentPoly)
    (squareSlot rightSlot : Fin B → Γ × O × O → T → T → LaurentPoly) (H : ∀ j, kernelApprox Frame2 h (i + j.1 * k) k c (squareSlot j) (rightSlot j))
    (e1 : ∀ γ x s, VarsInRange 0 i (Ll γ x s)) (e2 : ∀ γ x s, VarsInRange 0 i (Lr γ x s)) (hExpEqPow2 : ∀ j z a b, VarsInRange 0 i (squareSlot j z a b))
    (hPenaltyBound : ∀ j z a b, VarsInRange 0 (i + (j.1 + 1) * k) (rightSlot j z a b))
    (n1 : ∀ γ x s, norm2 Frame2.D (Ll γ x s) ≤ 2 ^ m) (degreeBound4 : ∀ γ x s, norm2 Frame2.D (Lr γ x s) ≤ 2 ^ m)
    (sampleDegrees : ∀ j z a b, norm2 Frame2.D (squareSlot j z a b) ≤ 2 ^ m) (hRightNormBound : ∀ j z a b, norm2 Frame2.D (rightSlot j z a b) ≤ 2 ^ m)
    (hΓ : card Γ ≤ 2 ^ g) (hS : card CellAssignment ≤ 2 ^ g) (hc : (B + 2) * (g + m) ≤ c) :
    IsCompatible2 Frame2.s h (B * k) (B * k * Frame2.ρ h (i + B * k) * card Γ * card CellAssignment / 2 ^ Frame2.Δ)
      (fun xl rightPoint => frameEval Frame2.H i (joinedRays e Ll Lr squareSlot xl rightPoint))
      fun xl rightPoint => frameEval Frame2.H (i + B * k) (joinedRays e Ll Lr rightSlot xl rightPoint) := by
  have hl (C : Fin B → Γ × O × O → T → T → LaurentPoly) xl rightPoint : joinedRays e Ll Lr C xl rightPoint =
      ∑ γ, ∑ s, Ll γ xl s * transfer2 (fun j => reindexCellKernel (e j) (C j) γ) (Lr γ rightPoint) s :=
    sum_congr rfl fun γ _ => path_sum_eq_transfer (Ll γ xl) (fun j => reindexCellKernel (e j) (C j) γ) (Lr γ rightPoint)
  simp only [hl]
  exact controlled_approx_chain_recursion e Ll Lr squareSlot rightSlot H e1 e2 hExpEqPow2 hPenaltyBound n1 degreeBound4 sampleDegrees hRightNormBound hΓ hS (by rw [add_mul] at hc; omega)

def left_independent_input_proof {R : Type} [Fintype R] (component2 : R → Option (ℕ × Bool)) (κ : R → F) (j : ℕ × Bool) : ℕ :=
  #{r | component2 r = some j ∧ κ r = 1}

structure ProductExpansionParams where
  Frame2 : Frame
  h : ℕ
  i₀ : ℕ
  Q : ℕ
  c : ℕ
  σ : ℕ

def boundedProductExpansion (p : ProductExpansionParams) (k : ℕ) {X R : Type} [Fintype X] [Fintype R] (f : X → LaurentPoly) (component2 : R → Option (ℕ × Bool))
    (V : (R → F) → X → LaurentPoly) : Prop :=
  (∀ r j, component2 r = some j → p.i₀ ≤ j.1 ∧ j.1 < p.i₀ + k) ∧
  ∀ (Q : Type) [Fintype Q], card Q ≤ p.Q → ∀ L : (Q → X) → LaurentPoly, (∀ x, VarsInRange 0 p.i₀ (L x)) →
    ∑ x, norm2 p.Frame2.D (L x) ≤ 2 ^ p.c →
    IsNearInteger (2 * k / 2 ^ p.Frame2.s) (frameEval p.Frame2.H p.i₀ (∑ x, L x * ∏ q, f (x q)))
      (frameEval p.Frame2.H (p.i₀ + k) (∑ x, L x * ∑ κ : Q → R → F, indicator2 (∀ j, ∑ q, left_independent_input_proof component2 (κ q) j ≤ p.σ) *
        ∏ q, V (κ q) (x q)))

namespace boundedProductExpansion
variable {p : ProductExpansionParams} {k : ℕ} {X R R' : Type} [Fintype X] [Fintype R] [Fintype R'] {f : X → LaurentPoly}
  {component2 : R → Option (ℕ × Bool)} {V : (R → F) → X → LaurentPoly}
lemma refl2 (f : X → LaurentPoly) : boundedProductExpansion p 0 (R := Empty) f nofun fun _ => f := by
  refine ⟨nofun, fun Q _ _ L _ _ => ?_⟩
  have e (x : Q → X) : ∑ κ : Q → Empty → F, indicator2 (∀ j, ∑ q, left_independent_input_proof nofun (κ q) j ≤ p.σ) * ∏ q, f (x q) =
      ∏ q, f (x q) := by
    rw [Fintype.sum_eq_single (fun _ => nofun) fun _ h => absurd (Subsingleton.elim _ _) h, bool_indicator_of_true (by simp [left_independent_input_proof]),
      one_mul]
  simp only [e]
  exact IsNearInteger.refl2 (by simp) _
lemma trivial_extension (H : boundedProductExpansion p k f component2 V) (hF : p.Frame2.Flat p.i₀ (p.i₀ + k + 1) p.h) (he : ∀ κ x, VarsInRange 0 (p.i₀ + k) (V κ x)) :
    boundedProductExpansion p (k + 1) f component2 V := by
  refine ⟨fun r j e => ⟨(H.1 r j e).1, (H.1 r j e).2.trans (by omega)⟩, fun Q _ hQ L hL hn => ?_⟩
  obtain ⟨h1, h2, h3⟩ := hF.height_bounds (Nat.le_add_right _ k) (Nat.lt_succ_self _)
  rw [← add_assoc, truncEval_succ_eq h1 (VarsInRange.sum2 fun x _ => ((hL x).mono le_rfl (Nat.le_add_right ..)).mul
    (VarsInRange.sum2 fun κ _ => (IsSign.indicator2 _).f670928.mul (VarsInRange.abelianProd fun q _ => he _ _))) (h2.trans h3)]
  refine (H.2 Q hQ L hL hn).mono ?_
  gcongr
  omega
private lemma stage_count_extend {U B : Type} [Fintype U] [Fintype B] (component2 : R → Option (ℕ × Bool)) (n : ℕ)
    (ω : R ⊕ U × (Bool ⊕ B) → F) (j : ℕ × Bool) :
    left_independent_input_proof (Sum.elim component2 fun r => r.2.elim (fun c => some (n, c)) fun _ => none) ω j =
      left_independent_input_proof component2 (fun r => ω (.inl r)) j + if j.1 = n then #{u | ω (.inr (u, .inl j.2)) = 1} else 0 := by
  obtain ⟨a, c⟩ := j
  simp only [left_independent_input_proof, card_filter, Fintype.sum_sum_type, Fintype.sum_prod_type, Sum.elim_inl, Sum.elim_inr,
    Fintype.sum_bool]
  congr 1
  by_cases h : a = n
  · cases c <;> simp [h]
  · simp [h, Ne.symm h]
private lemma extended_count_bound_iff {Q U B : Type} [Fintype Q] [Fintype U] [Fintype B] {n σ : ℕ}
    (hl : ∀ r j, component2 r = some j → j.1 < n) (ω : Q → R ⊕ U × (Bool ⊕ B) → F) :
    (∀ j, ∑ q, left_independent_input_proof (Sum.elim component2 fun r => r.2.elim (fun c => some (n, c)) fun _ => none) (ω q) j ≤ σ) ↔
      (∀ j, ∑ q, left_independent_input_proof component2 (fun r => ω q (.inl r)) j ≤ σ) ∧
        ∀ c, #{v : Q × U | ω v.1 (.inr (v.2, .inl c)) = 1} ≤ σ := by
  have hLeftEvalZero q c : left_independent_input_proof component2 (fun r => ω q (.inl r)) (n, c) = 0 :=
    card_eq_zero.2 (filter_eq_empty_iff.2 fun r _ h => (hl r _ h.1).false)
  have new c : #{v : Q × U | ω v.1 (.inr (v.2, .inl c)) = 1} = ∑ q, #{u | ω q (.inr (u, .inl c)) = 1} := by
    simp only [card_filter, Fintype.sum_prod_type]
  simp only [stage_count_extend, new]
  refine ⟨fun h => ⟨fun j => (sum_le_sum fun q _ => Nat.le_add_right ..).trans (h j), fun c => ?_⟩, fun h j => ?_⟩
  · simpa [hLeftEvalZero] using h (n, c)
  · obtain ⟨a, c⟩ := j
    by_cases e : a = n
    · simpa [e, hLeftEvalZero] using h.2 c
    · simpa [e] using h.1 (a, c)
theorem exists_power_series_correction (H : boundedProductExpansion p k f component2 V) {A U B : Type} [Fintype A] [Fintype U] [Fintype B] {m u : ℕ} {t : GadgetParams}
    (hF : p.Frame2.Flat p.i₀ (p.i₀ + k + 1) p.h) (M : (R → F) → X → A → LaurentPoly) (I : (R → F) → X → A → U → Prop)
    (g : (R → F) → X → A → U → TriState → LaurentPoly) (g' : (R → F) → X → A → U → (Bool ⊕ B → F) → LaurentPoly)
    (hV : ∀ κ x, V κ x = ∑ a, M κ x a * ∏ u, indicator2 (I κ x a u))
    (hM : ∀ κ x a, VarsInRange 0 (p.i₀ + k) (M κ x a)) (hn : ∀ x, ∑ κ, ∑ a, norm2 p.Frame2.D (M κ x a) ≤ 2 ^ m)
    (hg : ∀ κ x a u, IsSplitGadget p.Frame2.D (p.i₀ + k) t (I κ x a u) (g κ x a u))
    (hg' : ∀ κ x a u s, g κ x a u s = ∑ b : Bool ⊕ B → F, indicator2 (∀ c, b (.inl c) = indicator2 (s = some c)) * g' κ x a u b)
    (hz : ∀ κ x a u b, b (.inl false) = 1 → b (.inl true) = 1 → g' κ x a u b = 0)
    (hU : card U ≤ u) (hc : p.c + p.Q * m + p.Q * u * (t.m + 2) + p.Frame2.s ≤ p.h) (ht : t.AdmissibleScale p.h (p.Q * u) p.σ) :
    boundedProductExpansion p (k + 1) (R := R ⊕ U × (Bool ⊕ B)) f
      (Sum.elim component2 fun r => r.2.elim (fun c => some (p.i₀ + k, c)) fun _ => none)
      fun ω x => ∑ a, M (fun r => ω (.inl r)) x a * ∏ u, g' (fun r => ω (.inl r)) x a u fun b => ω (.inr (u, b)) := by
  refine ⟨?_, fun Q _ hQ L hL hn' => ?_⟩
  · rintro (r | ⟨u, c | b⟩) j e
    · exact ⟨(H.1 r j e).1, (H.1 r j e).2.trans (by omega)⟩
    · obtain rfl := Option.some.inj e
      exact ⟨Nat.le_add_right .., Nat.lt_succ_self _⟩
    · cases e
  obtain ⟨h1, h2, h3⟩ := hF.height_bounds (Nat.le_add_right _ k) (Nat.lt_succ_self _)
  let N (x : Q → X) (y : (Q → R → F) × (Q → A)) : LaurentPoly :=
    indicator2 (∀ j, ∑ q, left_independent_input_proof component2 (y.1 q) j ≤ p.σ) * ∏ q, M (y.1 q) (x q) (y.2 q)
  have hN x : ∑ y, norm2 p.Frame2.D (N x y) ≤ 2 ^ (p.Q * m) := by
    refine le_trans (sum_le_sum fun y _ => ?_) (sum_prod_norm_le_pow_mul hQ fun q => hn (x q))
    exact norm_mul_le2.trans ((mul_le_of_le_one_left (normOf_nonneg _ _) (norm_indicator_le_one _)).trans (norm_prod_le _ _))
  have shift_step := filtered_truncation_mod_one (H := p.Frame2.H) (c := p.c + p.Q * m) (u := p.Q * u)
    (fun y : (Q → X) × (Q → R → F) × (Q → A) => L y.1 * N y.1 y.2)
    (fun y (v : Q × U) => I (y.2.1 v.1) (y.1 v.1) (y.2.2 v.1) v.2)
    (fun y v => g (y.2.1 v.1) (y.1 v.1) (y.2.2 v.1) v.2) h1 h2 h3
    (fun y => ((hL _).mono le_rfl (Nat.le_add_right ..)).mul ((IsSign.indicator2 _).f670928.mul (VarsInRange.abelianProd fun q _ => hM _ _ _)))
    (by rw [Fintype.sum_prod_type]; exact sum_norm_mul_le_pow_add (L := L) (M := N) hn' hN) (fun y v => hg _ _ _ _)
    (by rw [Fintype.card_prod]; exact Nat.mul_le_mul hQ hU) hc ht
  refine (IsNearInteger.trans (H.2 Q hQ L hL hn') ?_).mono (ε := _ + 2 / 2 ^ p.Frame2.s) (le_of_eq (by push_cast; ring))
  rw [← add_assoc]
  convert shift_step using 2
  · simp only [hV, N, ← sum_prod_pi, prod_mul_distrib, Fintype.sum_prod_type, Fintype.prod_prod_type, mul_sum,
      mul_assoc]
  · rw [Fintype.sum_prod_type]
    refine sum_congr rfl fun x _ => ?_
    simp only [mul_assoc, ← mul_sum]
    congr 1
    have flags (y : (Q → R → F) × (Q → A)) := sum_bounded_states_eq_sum_flags p.σ
      (fun v : Q × U => g (y.1 v.1) (x v.1) (y.2 v.1) v.2) (fun v => g' (y.1 v.1) (x v.1) (y.2 v.1) v.2)
      (fun v => hg' _ _ _ _) fun v => hz _ _ _ _
    simp only [flags, extended_count_bound_iff fun r j e => (H.1 r j e).2]
    refine (sum_split_assignment fun (κ : Q → R → F) (β : Q × U → Bool ⊕ B → F) =>
      indicator2 ((∀ j, ∑ q, left_independent_input_proof component2 (κ q) j ≤ p.σ) ∧ ∀ c, #{v | β v (.inl c) = 1} ≤ p.σ) *
        ∏ q, ∑ a, M (κ q) (x q) a * ∏ u, g' (κ q) (x q) a u (β (q, u))).trans ?_
    rw [Fintype.sum_prod_type]
    refine sum_congr rfl fun κ _ => ?_
    simp only [N, ← sum_prod_pi, prod_mul_distrib, Fintype.prod_prod_type, mul_sum, ← indicator_mul]
    rw [sum_comm]
    exact sum_congr rfl fun a _ => sum_congr rfl fun β _ => by ring
theorem rw (H : boundedProductExpansion p k f component2 V) {Z T Y Q : Type} [Fintype Z] [Fintype T] [Fintype Y] [Fintype Q] {h c m : ℕ}
    (hQ : card Q ≤ p.Q) (M : Z → T → T → Y → LaurentPoly) (r : Z → T → T → Y → Q → X)
    (he : ∀ z a b y, VarsInRange 0 p.i₀ (M z a b y)) (hn : ∀ z a b, ∑ y, norm2 p.Frame2.D (M z a b y) ≤ 2 ^ m) (hc : c + m ≤ p.c) :
    kernelApprox p.Frame2 h p.i₀ k c (fun z a b => ∑ y, M z a b y * ∏ q, f (r z a b y q))
      fun z a b => ∑ y, M z a b y * ∑ κ : Q → R → F, indicator2 (∀ j, ∑ q, left_independent_input_proof component2 (κ q) j ≤ p.σ) *
        ∏ q, V (κ q) (r z a b y q) := by
  refine fun _ _ _ _ n L hL => .of_entrywise_approx (hL.correction_rank_bound_nonneg ..) fun xl rightPoint => ?_
  have := H.2 Q hQ (weightPushforward (fun q : (Z × T × T) × Y => L xl rightPoint q.1.1 q.1.2.1 q.1.2.2 * M q.1.1 q.1.2.1 q.1.2.2 q.2)
    fun q => r q.1.1 q.1.2.1 q.1.2.2 q.2) (support_range_weight_pushforward (fun _ => (hL.f670928 _ _ _ _ _).mul (he _ _ _ _)) _)
    ((sum_norm_weight_pushforward_le _ _).trans ((hL.sum_norm_mul_le_two_pow_add hn xl rightPoint).trans (pow_le_pow_right₀ one_le_two hc)))
  rw [sum_weight_pushforward_mul, sum_weight_pushforward_mul] at this
  rwa [contract_sum_mul_eq_sum_prod, contract_sum_mul_eq_sum_prod]
end boundedProductExpansion

end
end AuxiliaryTheory.SignedSumProduct
