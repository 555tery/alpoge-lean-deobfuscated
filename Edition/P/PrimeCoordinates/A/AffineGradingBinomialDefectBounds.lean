/- Reading edition
Combines binomial coefficient identities, complementary rounded filtration steps, and
dimension estimates to bound the relative defect of a graded operator between shifted
filtration steps.
-/

module

public import P.PrimeCoordinates.T.ThreePointFiltrationDefectAveraging
public import P.PrimeCoordinates.G.GradedProjectionErrorSubspace
public import P.PrimeCoordinates.P.PrimePowerBinomialIdentities
public import P.Auxiliary.O.OppositeFiltrationComplements
public import P.PrimeCoordinates.S.SL2ActionOnGradedFiltrations

@[expose] public section

open scoped BigOperators NNReal
noncomputable section
namespace AuxiliaryTheory.PrimeCoordinates.BinomialFiltrationBounds
open LocalModels FiniteRankModel MetricCone
variable {K : Type} [Field K] {M : FiniteRankModel.{0} K}

section Integer
variable (p : ℕ) [Fact p.Prime] [CharP K p]

theorem choose_prime_power_block_eq {q J k n i : ℕ} (hn : n < p ^ J) {H : ℤ}
    (h₁ : (p ^ q : ℕ) * ((p ^ J * k : ℕ) - H - 1) ≤ (i : ℤ)) (h₂ : (i : ℤ) < (p ^ q : ℕ) * ((p ^ J * k : ℕ) - H)) :
    ((i.choose (p ^ q * n) : ℕ) : K) = binomialSequence K (-1) (-1) n H := by
  have hq : (0 : ℤ) < (p ^ q : ℕ) := by exact_mod_cast pow_pos (Fact.out : p.Prime).pos q
  have hDivEq : (i : ℤ) / (p ^ q : ℕ) = -1 * H + -1 + (p ^ J * k : ℕ) :=
    (Int.ediv_eq_iff_of_pos hq).2 ⟨by linarith, by linarith⟩
  rw [binomialSequence, ← cast_choose_add_prime_pow_mul K p _ hn k, ← hDivEq, ← cast_int_choose_prime_pow_mul,
      Ring.choose_natCast, Int.cast_natCast]

variable (T : FiltrationConfiguration M) (G : IntegerGrading M) {Lower : ℤ → M.Sub Unit} {N : ℤ} {q J k n W : ℕ}

theorem map_val_le_shift_sup_error (h₁ : ∀ i, G.lowerTail i ≤ Lower i) (h₂ : ∀ i, Lower i ≤ G.lowerTail (i + 1)) (hn : n < p ^ J)
    (hR : T.R = p ^ q * (p ^ J * k))
    (hNegOne2 : ∀ H ∈ Finset.Ico (-N) N, T.x₀.step (((p ^ q : ℕ) * (H + 1) : ℤ)) ≤ G.upperTail (H + 1))
    (hDivisorSpec : ∀ H ∈ Finset.Ico (-N) N, T.x'.step ((1 - ((p ^ q : ℕ) * H + W) : ℤ)) ≤ Lower H) {d : ℕ} (hd : d ≤ W)
    (l : ℤ) : (Val T.A T.A' T.P (2 * T.R + d) l).mapEnd (G.subst_computed_inputs (binomialSequence K (-1) (-1) n)) ≤
      T.P (l - (p ^ q * n : ℕ)) ⊔ errorSubspace G Lower N := by
  rintro _ ⟨y, hy, rfl⟩
  obtain ⟨f, hf, hy⟩ := mem_val_iff.1 (mem_iff_apply_unit_mem_to_submodule.1 hy)
  obtain ⟨hf, hFCondition⟩ := mem_coefficientSpace_iff.1 hf
  have hSubMemError : (G.subst_computed_inputs (binomialSequence K (-1) (-1) n)).1 (∑ i, f i) - co (p ^ q *
      n) f ∈ toSubmodule2 (errorSubspace G Lower N) := by
    refine weighted_subst_error_mem G h₁ h₂ fun H hH i => ?_
    have hRCast : (T.R : ℤ) = (p ^ q : ℕ) * (p ^ J * k : ℕ) := by exact_mod_cast hR
    rcases le_or_gt ((p ^ q : ℕ) * (H + 1) : ℤ) (T.R - i) with hi | hi
    · exact .inl (toSubmodule_mono ((T.x₀.anti (by exact_mod_cast hi)).trans (hNegOne2 H hH)) (hf i).1)
    rcases le_or_gt (T.R - i + d : ℤ) ((p ^ q : ℕ) * H + W) with hi' | hi'
    · refine .inr (.inl (toSubmodule_mono ((T.x'.anti ?_).trans (hDivisorSpec H hH)) (hf i).2))
      have : (1 - ((p ^ q : ℕ) * H + W) : ℤ) ≤ T.R - (2 * T.R + d - 1 - i : ℕ) := by have := i.2; omega
      exact_mod_cast this
    · have : (d : ℤ) ≤ W := by exact_mod_cast hd
      exact .inr (.inr (choose_prime_power_block_eq p hn (by linarith) (by linarith)))
  have := add_mem (toSubmodule_mono (le_sup_left (b := errorSubspace G Lower N)) (hFCondition (p ^ q * n)))
      (toSubmodule_mono le_sup_right hSubMemError)
  rwa [add_sub_cancel, hy] at this
end Integer

theorem rel_map_le_dim_sub_add (f : M.toSubmoduleModel.endomorphismAlgebra) {Y P P' B : M.Sub Unit} (hY :
    Y ≤ P) (h : Y.mapEnd f ≤ P' ⊔ B) :
    ValuedLattice.rel (P.mapEnd f : M.Sub Unit) P' ≤ size2 P - size2 Y + size2 B := by
  refine (ValuedLattice.rel_triangle (L := M.Sub Unit) _ (Y.mapEnd f) _).trans (add_le_add ?_ ?_)
  · rw [ValuedLattice.rel, inf_eq_right.2 (SubmoduleModel.Sub.map_end_mono f hY)]
    exact dim_endoMap_sub_le f hY
  · refine (ValuedLattice.rel_mono_left h _).trans ?_
    rw [ValuedLattice.rel_eq_val_sup_sub, sup_right_comm, sup_idem, val_eq_dim, val_eq_dim]
    linarith [dim_sup_le_add P' B]

theorem normalize_trunc_step (R : ℕ) (z : M.F) (m : ℤ) :
    (normalizeTrunc R z).step m = if m ≤ -R then ⊤ else if m ≤ R then z.step m else ⊥ := by
  rw [normalizeTrunc, Filtration2.step_discretize, Filtration2.step_truncate]
  simp only [sub_zero, div_one, Int.ceil_intCast, one_mul, zero_add, NNReal.coe_natCast]
  norm_cast

theorem normalizeTrunc_step_le {R : ℕ} (z : M.F) {m : ℤ} (h : -R < m) : (normalizeTrunc R z).step m ≤ z.step m := by
  rw [normalize_trunc_step, ite_eq_right h.not_ge]
  split_ifs
  exacts [le_rfl, bot_le]

theorem step_le_normalizeTrunc {R : ℕ} (z : M.F) {m : ℤ} (h : m ≤ R) : z.step m ≤ (normalizeTrunc R z).step m := by
  rw [normalize_trunc_step, ite_eq_left h]
  split_ifs
  exacts [le_top, le_rfl]

structure AffineWeightedSystem (M : FiniteRankModel.{0} K) where
  L₀ : M.F
  L' : M.F
  L₁ : M.F
  G : IntegerGrading M
  h : ℝ
  compl : ∀ a, IsCompl (L₀.step a) (L'.step (-a))
  ge : ∀ i : ℤ, G.upperTail i = L₀.step (i * h)
  lt : ∀ i : ℤ, G.lowerTail i = L'.step (-(i * h))

namespace AffineWeightedSystem
variable (S : AffineWeightedSystem M)

theorem shifted_steps_isCompl {Λ : ℝ≥0} (hΛ : Λ ≠ 0) (R : ℕ) (m : ℤ) :
    IsCompl ((normalizeTrunc R (Λ • S.L₀)).step m) ((normalizeTrunc R ((Λ • S.L').translate2 1)).step (1 - m)) := by
  rw [show 1 - (m : ℝ) = (1 - m : ℤ) by push_cast; rfl, normalize_trunc_step, normalize_trunc_step]
  rcases le_or_gt m (-R) with h | h
  · rw [ite_eq_left h, ite_eq_right (by omega), ite_eq_right (by omega)]
    exact isCompl_top_bot
  rcases le_or_gt m R with h' | h'
  · rw [ite_eq_right h.not_ge, ite_eq_left h', ite_eq_right (by omega), ite_eq_left (by omega), Filtration2.step_translate,
      Filtration2.smul_step_of_ne_zero hΛ, Filtration2.smul_step_of_ne_zero hΛ, show (((1 - m : ℤ) : ℝ) - 1) / Λ =
          -(m / Λ) by push_cast; ring]
    exact S.compl _
  · rw [ite_eq_right h.not_ge, ite_eq_right h'.not_ge, ite_eq_left (by omega)]
    exact isCompl_bot_top

def component2 {Λ : ℝ≥0} (hΛ : Λ ≠ 0) (R : ℕ) : FiltrationConfiguration M :=
  ⟨normalizeTrunc R (Λ • S.L₀), normalizeTrunc R ((Λ • S.L').translate2 1), normalizeTrunc R (Λ • S.L₁), R,
      boundedBy_rounded_truncation _ _,
    boundedBy_rounded_truncation _ _, boundedBy_rounded_truncation _ _, S.shifted_steps_isCompl hΛ R⟩

def Lower (θ : ℝ) (H : ℤ) : M.Sub Unit := S.L'.step (-(H * S.h + θ))

variable (p : ℕ) [Fact p.Prime] [CharP K p] [Infinite K]

theorem rel_binomial_map_le_norm_defect {Λ : ℝ≥0} (hΛ : Λ ≠ 0) {θ β : ℝ} {q J k n W R : ℕ} {N : ℤ} (hQ : ((p ^ q : ℕ) : ℝ) = Λ * S.h)
    (hW : (W : ℝ) = Λ * θ) (hMonic10 : 0 < W) (hWLePow : W ≤ p ^ q) (hn : n < p ^ J) (hR : R = p ^ q * (p ^ J * k))
    (hN : (p ^ q : ℕ) * N ≤ R) (hβ : |⌊Λ * β⌋| + 2 * W + (p ^ q * n : ℕ) ≤ R) {v : K × K} (hWitness : v ≠ 0) :
    ValuedLattice.rel ((S.L₁.step β).mapEnd (S.G.subst_computed_inputs (binomialSequence K (-1) (-1) n)) :
        M.Sub Unit) (S.L₁.step (β - n * S.h - θ)) ≤
      (norm2 (S.component2 hΛ R).x₁ ^ 2 - norm2 ((S.component2 hΛ R).exists_geometric_base_change.supportFiltration.eval2
          v) ^ 2) / 2 / W ^ 2 + size2 (errorSubspace S.G (S.Lower θ) N) := by
  have hLambdaPos : (0 : ℝ) < Λ := NNReal.coe_pos.2 (pos_iff_ne_zero.2 hΛ)
  have hThetaNonneg : 0 ≤ θ := (mul_nonneg_iff_of_pos_left hLambdaPos).1 (hW ▸ W.cast_nonneg)
  have hThetaLeH : θ ≤ S.h := le_of_mul_le_mul_left (by rw [← hW, ← hQ]; exact_mod_cast hWLePow) hLambdaPos
  have hPowPosInt : (0 : ℤ) < (p ^ q : ℕ) := by exact_mod_cast hMonic10.trans_le hWLePow
  have hWCastLe : (W : ℤ) ≤ (p ^ q : ℕ) := by exact_mod_cast hWLePow
  obtain ⟨hβ₁, hFloorLeAbs⟩ := abs_le.1 (le_refl |⌊Λ * β⌋|)
  obtain ⟨s₀, hs₀⟩ : ∃ s₀ : ℕ, (s₀ : ℤ) = R - ⌊Λ * β⌋ := ⟨_, Int.toNat_of_nonneg (by omega)⟩
  set T := S.component2 hΛ R with hT
  obtain ⟨a, ha, u, hu, hcol⟩ := T.exists_window_entry_le_norm_gap hWitness (s₀ := s₀) hMonic10 (show _ ≤ 4 * R by omega)
  set l : ℤ := T.R - (s₀ + a : ℕ) with hl
  have hl' : l = ⌊Λ * β⌋ - a := by rw [hl, Nat.cast_add, hs₀, show T.R = R from rfl]; ring
  have main := map_val_le_shift_sup_error p T S.G (Lower := S.Lower θ) (N := N) (W := W)
    (fun i => (S.lt i).le.trans (S.L'.anti (by linarith)))
    (fun i => (S.L'.anti (by push_cast; linarith)).trans (S.lt (i + 1)).ge) hn hR
    (fun H hH => ?_) (fun H hH => ?_) (Nat.succ_le_of_lt hu) l
  · have low : S.L₁.step β ≤ T.P l := by
      refine le_trans ?_ (step_le_normalizeTrunc (Λ • S.L₁) (by omega))
      rw [Filtration2.smul_step_of_ne_zero hΛ]
      refine S.L₁.anti ((div_le_iff₀' hLambdaPos).2 (le_trans ?_ (Int.floor_le _)))
      exact_mod_cast (by omega : l ≤ ⌊Λ * β⌋)
    have high : T.P (l - (p ^ q * n : ℕ)) ≤ S.L₁.step (β - n * S.h - θ) := by
      refine (normalizeTrunc_step_le (Λ • S.L₁) (by omega)).trans ?_
      rw [Filtration2.smul_step_of_ne_zero hΛ]
      refine S.L₁.anti ((le_div_iff₀' hLambdaPos).2 ?_)
      have : ((⌊Λ * β⌋ + 1 - W : ℤ) : ℝ) ≤ l := by exact_mod_cast (by omega : ⌊Λ * β⌋ + 1 - W ≤ l)
      have := Int.lt_floor_add_one (Λ * β)
      rw [Int.cast_sub, Int.cast_natCast, Nat.cast_mul, hQ]
      push_cast at *
      linarith
    refine (ValuedLattice.rel_mono_left (SubmoduleModel.Sub.map_end_mono _ low) _).trans ((ValuedLattice.rel_anti_right _ high).trans
      ((rel_map_le_dim_sub_add _ (val_le_step _ _) main).trans (add_le_add ?_ le_rfl)))
    exact (le_div_iff₀' (by positivity)).2 hcol
  · have hH := Finset.mem_Ico.1 hH
    refine (normalizeTrunc_step_le (Λ • S.L₀) (by nlinarith)).trans (le_of_eq ?_)
    rw [Filtration2.smul_step_of_ne_zero hΛ, S.ge, Int.cast_mul, Int.cast_natCast, hQ]
    congr 1
    field_simp
  · have hH := Finset.mem_Ico.1 hH
    refine (normalizeTrunc_step_le _ (by nlinarith)).trans (le_of_eq ?_)
    rw [Filtration2.step_translate, Filtration2.smul_step_of_ne_zero hΛ, Lower, Int.cast_sub, Int.cast_add,
        Int.cast_mul, Int.cast_natCast,
      Int.cast_natCast, hQ, hW]
    congr 1
    field_simp
    simp

end AffineWeightedSystem
end AuxiliaryTheory.PrimeCoordinates.BinomialFiltrationBounds
