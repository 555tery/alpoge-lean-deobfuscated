/- Reading edition
Defines unipotent operators compatible with a graded flag and binomial conjugates by
diagonal weights, computing their graded blocks via binomial coefficients and bounding how
they shift upper tails.
-/

module

public import P.PrimeCoordinates.S.SL2ActionOnGradedFiltrations
public import P.Auxiliary.S.SaturatedFamilyGradedJetIdentities
public import P.PrimeCoordinates.B.BlockCalculusForIntegerGradings

@[expose] public section

open scoped BigOperators
noncomputable section
namespace AuxiliaryTheory.PrimeCoordinates.GradedUnipotent
open LocalModels
variable {K : Type} [Field K] {M : FiniteRankModel.{0} K}

structure UnipotentFlag (G : IntegerGrading M) (P : ℤ → M.Sub Unit) (u w : M.toSubmoduleModel.endomorphismAlgebra) : Prop where
  anti : Antitone P
  localPairScore : ∀ (n : ℕ) j, (P j).mapEnd (G.subst_computed_inputs (binomialSequence K (-1) 0 n)) ≤ P (j - n)
  flag : ∀ i, (G.upperTail i).mapEnd u = P i
  mul_inv : u * w = 1
  inv_mul : w * u = 1
  up : ∀ a b, b < a → G.π a * u * G.π b = 0
  lowerZero : ∀ a b, b < a → G.π a * w * G.π b = 0
  diag : ∀ a, G.π a * u * G.π a = G.π a

def binomialConjugate (G : IntegerGrading M) (u : M.toSubmoduleModel.endomorphismAlgebra) (n : ℕ) :
    M.toSubmoduleModel.endomorphismAlgebra :=
  ∑ p ∈ Finset.HasAntidiagonal.antidiagonal n, G.subst_computed_inputs (binomialSequence K (-1) 0 p.1) * u *
      G.subst_computed_inputs (binomialSequence K 1 0 p.2)

variable {G : IntegerGrading M} {P : ℤ → M.Sub Unit} {u w : M.toSubmoduleModel.endomorphismAlgebra}

theorem block_binomialConjugate (n : ℕ) (a b : ℤ) :
    G.π a * binomialConjugate G u n * G.π b = ((Ring.choose (b - a) n : ℤ) : K) • (G.π a * u * G.π b) := by
  rw [binomialConjugate, Finset.mul_sum, Finset.sum_mul, sub_eq_neg_add, Ring.add_choose_eq n (Commute.all _ _)]
  simp only [block_diag_mul_diag, binomialSequence, Int.cast_sum, Int.cast_mul, Finset.sum_smul, neg_mul, one_mul, add_zero]

namespace UnipotentFlag
variable (h : UnipotentFlag G P u w)
include h

theorem block_binomialConjugate_eq_zero (n : ℕ) {a b : ℤ} (hab : b - n < a) : G.π a * binomialConjugate G u n * G.π b = 0 := by
  rw [block_binomialConjugate]
  rcases lt_or_ge b a with hb | hb
  · rw [h.up a b hb, smul_zero]
  · obtain ⟨m, hm⟩ := Int.eq_ofNat_of_zero_le (sub_nonneg.2 hb)
    rw [hm, Ring.choose_natCast, Nat.choose_eq_zero_of_lt (by omega)]
    simp

theorem upperTail_map_binomialConjugate_le (n : ℕ) (j : ℤ) : (G.upperTail j).mapEnd (w * binomialConjugate G u n) ≤
    G.upperTail (j - n) := by
  have le : (G.upperTail j).mapEnd (binomialConjugate G u n) ≤ P (j - n) := SubmoduleModel.Sub.endoMap_sum_le fun p hp => by
    rw [SubmoduleModel.Sub.mapEnd_mul, SubmoduleModel.Sub.mapEnd_mul]
    refine (SubmoduleModel.Sub.map_end_mono _ ((SubmoduleModel.Sub.map_end_mono _ (stab_diagonal_upperTail G _ j)).trans
        (h.flag j).le)).trans ?_
    exact (h.localPairScore p.1 j).trans (h.anti
      (by have := Finset.HasAntidiagonal.mem_antidiagonal.1 hp; omega))
  rw [SubmoduleModel.Sub.mapEnd_mul]
  refine (SubmoduleModel.Sub.map_end_mono w le).trans ?_
  rw [← h.flag, ← SubmoduleModel.Sub.mapEnd_mul, h.inv_mul, SubmoduleModel.Sub.mapEnd_one]

theorem block_inv_mul_binomialConjugate_eq_zero (n : ℕ) {a b : ℤ} (hab : a ≠ b - n) : G.π a * (w *
    binomialConjugate G u n * G.π b) = 0 := by
  rcases lt_or_gt_of_ne hab with hab | hab
  · refine proj_mul_eq_zero_of_upperTail G ?_ hab
    rw [endoRange_mul]
    exact (SubmoduleModel.Sub.map_end_mono _ (G.range_proj_le_upperTail le_rfl)).trans (h.upperTail_map_binomialConjugate_le n b)
  · rw [mul_assoc, ← mul_assoc]
    refine mul_eq_zero_of_proj G fun d => ?_
    rcases lt_or_ge d a with hd | hd
    · rw [h.lowerZero a d hd, zero_mul]
    · rw [mul_assoc, ← mul_assoc (G.π d), h.block_binomialConjugate_eq_zero n (hab.trans_le hd), mul_zero]

theorem block_u_proj_u (n : ℕ) (a b : ℤ) : G.π a * u * G.π (b - n) * u * G.π b =
    ((Ring.choose (b - a) n : ℤ) : K) • (G.π a * u * G.π b) := by
  have hConjugateFactorization : ∀ c, G.π c * binomialConjugate G u n * G.π b = G.π c * u * G.π (b - n) * (w *
      binomialConjugate G u n * G.π b) := fun c => by
    rw [← mul_eq_proj_mul_of_single G (b - n) fun d hd => by rw [mul_assoc, h.block_inv_mul_binomialConjugate_eq_zero n hd, mul_zero]]
    calc G.π c * binomialConjugate G u n * G.π b = G.π c * (u * w) * binomialConjugate G u n * G.π b := by rw [h.mul_inv, mul_one]
      _ = _ := by noncomm_ring
  have lead := hConjugateFactorization (b - n)
  rw [h.diag, block_binomialConjugate, sub_sub_cancel, Ring.choose_natCast, Nat.choose_self, Nat.cast_one, Int.cast_one,
    one_smul] at lead
  rw [← block_binomialConjugate, hConjugateFactorization, mul_assoc _ (G.π (b - n)) (w * _ * _), ← lead]
  noncomm_ring

theorem exists_edge_slope_lower_bound (α : K) : ∃ f : M.toSubmoduleModel.endomorphismAlgebra,
    ∀ a b, G.π a * f * G.π b = α ^ (b - a).toNat • (G.π a * u * G.π b) := by
  rcases eq_or_ne α 0 with rfl | hα
  · refine ⟨1, fun a b => ?_⟩
    rcases lt_trichotomy a b with hab | rfl | hab
    · rw [mul_one, G.trace_zero_on_real_span a b hab.ne, zero_pow (by omega), zero_smul]
    · simp [h.diag, G.idem]
    · rw [mul_one, G.trace_zero_on_real_span a b hab.ne', h.up a b hab, smul_zero]
  · refine ⟨G.subst_computed_inputs (fun i => α ^ (-i)) * u * G.subst_computed_inputs fun i => α ^ i, fun a b => ?_⟩
    rw [block_diag_mul_diag]
    rcases lt_or_ge b a with hb | hb
    · rw [h.up a b hb, smul_zero, smul_zero]
    · rw [← zpow_add₀ hα, ← zpow_natCast, Int.toNat_of_nonneg (sub_nonneg.2 hb), neg_add_eq_sub]

theorem map_add_eq_mul_of_graded_blocks {f : K → M.toSubmoduleModel.endomorphismAlgebra}
    (hf : ∀ α a b, G.π a * f α * G.π b = α ^ (b - a).toNat • (G.π a * u * G.π b)) (α β : K) :
    f (α + β) = f α * f β := by
  refine ext_blocks G fun a b => ?_
  have term : ∀ c, G.π a * f α * G.π c * (f β * G.π b) =
      (α ^ (c - a).toNat * β ^ (b - c).toNat) • (G.π a * u * G.π c * u * G.π b) := fun c => by
    calc _ = G.π a * f α * G.π c * (G.π c * f β * G.π b) := by
          rw [← mul_assoc, ← mul_assoc, ← mul_assoc, mul_assoc _ (G.π c) (G.π c), G.idem]
      _ = _ := by
          rw [hf, hf, smul_mul_smul_comm, ← mul_assoc, ← mul_assoc, mul_assoc _ (G.π c) (G.π c), G.idem]
  have out : ∀ c, c < a ∨ b < c → G.π a * f α * G.π c * (f β * G.π b) = 0 := fun c hc => by
    rw [term]
    rcases hc with hc | hc
    · rw [h.up a c hc, zero_mul, zero_mul, smul_zero]
    · rw [mul_assoc, mul_assoc, ← mul_assoc (G.π c), h.up c b hc, mul_zero, smul_zero]
  rw [hf, ← mul_assoc, mul_assoc _ (f β)]
  rcases lt_or_ge b a with hb | hb
  · rw [h.up a b hb, smul_zero, mul_eq_zero_of_proj G fun c => out c (by omega)]
  obtain ⟨m, rfl⟩ : ∃ m : ℕ, b = a + m := ⟨(b - a).toNat, by omega⟩
  rw [mul_eq_sum_proj_mul G ((Finset.range (m + 1)).image fun l : ℕ => a + l) fun c hc => out c ?_,
    Finset.sum_image fun l _ l' _ e => by simpa using e, add_sub_cancel_left, Int.toNat_natCast, add_pow,
    Finset.sum_smul]
  · refine Finset.sum_congr rfl fun l hl => ?_
    obtain ⟨n, rfl⟩ := Nat.exists_eq_add_of_le (Finset.mem_range_succ_iff.1 hl)
    have := h.block_u_proj_u n a (a + (l + n : ℕ))
    rw [show a + (l + n : ℕ) - n = a + l by omega, add_sub_cancel_left, Ring.choose_natCast] at this
    rw [term, this, smul_smul, add_sub_cancel_left, show a + (l + n : ℕ) - (a + l) = n by omega, Int.toNat_natCast,
      Int.toNat_natCast, Nat.add_sub_cancel_left, Int.cast_natCast, Nat.choose_symm_add]
  · by_contra hc'
    exact hc (Finset.mem_image.2 ⟨(c - a).toNat, Finset.mem_range.2 (by omega), by omega⟩)
end UnipotentFlag

structure VectorFiltrationSystem (G : IntegerGrading M) (P : ℤ → M.Sub Unit) (U : ℕ →
    M.toSubmoduleModel.endomorphismAlgebra) (u : K → M.toSubmoduleModel.endomorphismAlgebra) : Prop where
  zero : U 0 = 1
  deg : ∀ i (l : ℕ), G.π i * U l = U l * G.π (i + l)
  low : ∀ α i (l : ℕ), G.π i * u α * G.π (i + l) = α ^ l • (U l * G.π (i + l))
  up : ∀ α i j, j < i → G.π i * u α * G.π j = 0
  add : ∀ α β, u (α + β) = u α * u β
  flag : ∀ i, (G.upperTail i).mapEnd (u 1) = P i
  diagonal_equalizer_stable : ∀ T, (∀ i, Stab (G.π i) T) → (∀ i, IsSplitAlong (P i) (G.lowerTail i) T) → ∀ l, Stab (U l) T

theorem exists_rounded_family (G : IntegerGrading M) {P : ℤ → M.Sub Unit} (anti : Antitone P) (c : ∀ i, IsCompl (P i) (G.lowerTail i))
    (k : ∀ (n : ℕ) j, (P j).mapEnd (G.subst_computed_inputs (binomialSequence K (-1) 0 n)) ≤ P (j - n)) : ∃ U u,
        VectorFiltrationSystem G P U u := by
  obtain ⟨G', ge, lt⟩ := exists_grading_with_upperTails G anti c
  obtain ⟨u, hu⟩ := G.exists_compatible_realization G'.π
  obtain ⟨w, hw⟩ := G'.exists_compatible_realization G.π
  have h : UnipotentFlag G P u w := ⟨anti, k, fun i => (upperTail_map_eq lt hu i).trans (ge i),
    mul_eq_one_of_proj (fun i => (lt i).symm) hw hu, mul_eq_one_of_proj lt hu hw, fun _ _ => block_u_eq_zero_of_lt lt hu,
    fun _ _ => block_w_eq_zero_of_lt lt hw, block_u_diag lt hu⟩
  choose f hf using h.exists_edge_slope_lower_bound
  choose U hU using fun l : ℕ => G.exists_compatible_realization fun j => G.π (j - l) * u
  refine ⟨U, f, G.ext_mul_proj fun j => ?_, fun i l => G.ext_mul_proj fun j => ?_, fun α i l => ?_, fun α i j hij => ?_,
    h.map_add_eq_mul_of_graded_blocks hf, fun i => ?_, fun T hT hP l => G.stab_of_stab_blocks fun i j => ?_⟩
  · rw [hU, Nat.cast_zero, sub_zero, h.diag, one_mul]
  · rw [mul_assoc, mul_assoc, hU, ← mul_assoc, ← mul_assoc]
    rcases eq_or_ne (i + l) j with rfl | hj
    · rw [G.idem (i + l), hU, add_sub_cancel_right, G.idem]
    · rw [G.trace_zero_on_real_span _ _ hj, G.trace_zero_on_real_span i _ (by omega), zero_mul, zero_mul, mul_zero]
  · rw [hf, hU, add_sub_cancel_left, add_sub_cancel_right, Int.toNat_natCast]
  · rw [hf, h.up i j hij, smul_zero]
  · rw [← h.flag, ext_blocks G (f := f 1) (g := u) fun a b => by rw [hf, one_pow, one_smul]]
  · have hT' := (G'.stab_proj_iff_split_tails T).2 fun i => by rw [ge, lt]; exact hP i
    rw [mul_assoc, hU, mul_assoc, hu]
    exact (hT i).mul ((hT _).mul ((hT' j).mul (hT j)))

end AuxiliaryTheory.PrimeCoordinates.GradedUnipotent
