/- Reading edition
Derives monotonicity and growth estimates for iterated shift bounds, verifies inverse
cancellation at suitable points, and bounds logarithmic Jacobian size after four
iterations.
-/

module
public import P.Arithmetic.L.LocalAndGlobalFormHeightConditions
public import P.Arithmetic.P.PairHeightTransferPreliminaries

public section

namespace ArithmeticCore.EffectiveTranscendence
open StatementData MvPolynomial ArithmeticCore.V ArithmeticCore.V.Vojta ArithmeticCore.V.Main7 ArithmeticCore.EffectiveHeights.LiftedPairHeightBounds

variable {a : ℕ} {G G' : ℕ → ℕ}

namespace ShiftChainCondition

theorem val_add_le (h : ShiftChainCondition a G) (b : ℕ) : a + b + 2 ≤ G b := (Nat.le_self_pow (by norm_num) _).trans (h.pow_four_le b)

theorem iterate_mono_in_count (h : ShiftChainCondition a G) {i j b b' : ℕ} (hij : i ≤ j) (hb : b ≤ b') : G^[i] b ≤ G^[j] b' :=
  have le : id ≤ G := fun x => le_trans (by change x ≤ a + x + 2; omega) (h.val_add_le x)
  (h.mono.iterate i hb).trans (Function.monotone_iterate_of_id_le le hij b')

theorem le_growth_iterate (h : ShiftChainCondition a G) (i b : ℕ) : b ≤ G^[i] b := h.iterate_mono_in_count (Nat.zero_le i) le_rfl

theorem add_le_iterate (h : ShiftChainCondition a G) (i b : ℕ) : b + i ≤ G^[i] b := by
  induction i with
  | zero => simp
  | succ i ih =>
    have := h.val_add_le (G^[i] b)
    rw [Function.iterate_succ_apply']
    omega

theorem growth_le_step (h : ShiftChainCondition a G) {x i b : ℕ} (hx : x ≤ G^[i] b) : G x ≤ G^[i + 1] b := by
  rw [Function.iterate_succ_apply']
  exact h.mono hx

theorem twice_pow_le (h : ShiftChainCondition a G) {x i b : ℕ} (hx : x ≤ a + G^[i] b + 2) : x ^ 4 ≤ G^[i + 1] b := by
  rw [Function.iterate_succ_apply']
  exact (Nat.pow_le_pow_left hx 4).trans (h.pow_four_le _)

theorem arithmetic_bounds_le_next_iterate (h : ShiftChainCondition a G) {x y i b : ℕ} (hx : x ≤ a + G^[i] b) (hy : y ≤ a + G^[i] b) :
    4 * (x * y + x + y + 1) ≤ G^[i + 1] b := by
  refine le_trans ?_ (h.twice_pow_le le_rfl)
  generalize a + G^[i] b = t at hx hy
  have h₁ : (x + 1) * (y + 1) ≤ (t + 2) * (t + 2) := Nat.mul_le_mul (by omega) (by omega)
  have h₂ : 2 * 2 ≤ (t + 2) * (t + 2) := Nat.mul_le_mul (by omega) (by omega)
  calc 4 * (x * y + x + y + 1) = 2 * 2 * ((x + 1) * (y + 1)) := by ring
    _ ≤ (t + 2) * (t + 2) * ((t + 2) * (t + 2)) := Nat.mul_le_mul h₂ h₁
    _ = (t + 2) ^ 4 := by ring

theorem val_inv_of_alg_of_size_ne_zero (h : ShiftChainCondition a G) {K F τ : Type} [Field K] [CharZero K] [Field F] [Fintype τ] {y : τ → K}
    (hy : AlgebraicIndependent ℚ y) {g s : ℕ} (hs : G g ≤ s) {z : RationalPoint2 K F} (hz : ContainsAlgebraicElementsOfSize s y z) {x : K}
    (hx : AlgOfSize2 g y x) (hx₀ : x ≠ 0) : z.val x * z.val x⁻¹ = 1 := by
  have inv := (h.independence3 ⟨K, τ, y, hy⟩ g x x hx hx).2.2.2.1
  have hg : g ≤ s := le_trans (by have := h.val_add_le g; omega) hs
  have h₁ := hz x (alg_of_size_mono2 hg hx)
  have h₂ := hz x⁻¹ (alg_of_size_mono2 hs inv)
  rw [val_eq_phi_of_mem23 z h₁, val_eq_phi_of_mem23 z h₂, ← map_mul, ← map_one z.φ]
  exact congrArg z.φ (Subtype.ext (mul_inv_cancel₀ hx₀))

theorem alg_of_size_log_jacobian5 (h : ShiftChainCondition a G) {P : Pair} {T : Fin P.n → Fin (P.M + 1)} (hT : IsBoundedCoordinateBasis a P T)
    (hD : ExplicitBoundsAndTwoVarietyInputs.IsAdmissiblePair2 P T) {g : ℕ} {u : Fin P.n → P.K} (hu : ∀ l, AlgOfSize2 g (P.x ∘ T) (u l)) :
    AlgOfSize2 (G^[4] g) (P.x ∘ T) (P.logJacobian2 u) := by
  have law := h.field P.K P.n (P.x ∘ T) hT.1 hT.2.1
  have am := h.independence3 ⟨P.K, Fin P.n, P.x ∘ T, hT.1.1⟩
  have entry : ∀ i j, AlgOfSize2 (G (G (G g))) (P.x ∘ T) (P.shiftDerivation j (u i) / u i) := fun i j => by
    obtain ⟨-, -, -, inv, -, int⟩ := am g (u i) (u i) (hu i) (hu i)
    have shiftDerivation := law.deriv (G g) (P.shiftDerivation j) (u i) (fun l => by
      change AlgOfSize2 _ _ (P.shiftDerivation j (P.x (T l)))
      rw [hD l j]
      split_ifs
      · simpa using int 1 Nat.one_le_two_pow
      · simpa using int 0 (Nat.zero_le _)) (alg_of_size_mono2 (h.le_growth_iterate 1 g) (hu i))
    rw [div_eq_mul_inv]
    exact (am _ _ _ shiftDerivation (alg_of_size_mono2 (h.le_growth_iterate 1 _) inv)).2.1
  exact law.det _ _ fun i j => entry _ _

end ShiftChainCondition

namespace ForwardStep

theorem le (h : ForwardStep a G G') {i b b' : ℕ} (hi : i ≤ 99) (hb : b ≤ b') : G^[i] b ≤ G' b' :=
  (h.1.iterate_mono_in_count hi hb).trans (h.2 b')

theorem iterate_growth_le_tower (h : ForwardStep a G G') {i L : ℕ} (hi : i ≤ 99 * L) (b : ℕ) : G^[i] b ≤ G'^[L] b := by
  refine (h.1.iterate_mono_in_count hi le_rfl).trans ?_
  rw [Function.iterate_mul]
  exact (h.1.mono.iterate 99).iterate_le_of_le h.2 L b

end ForwardStep

end ArithmeticCore.EffectiveTranscendence
