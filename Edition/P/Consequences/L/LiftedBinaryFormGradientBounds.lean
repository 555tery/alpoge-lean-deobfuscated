/- Reading edition
Uses a factorial estimate for a lifted growth function to obtain uniform divisibility and
size bounds for binary form gradients.
-/

module
public import P.Consequences.Q.QuantitativeIntegralAndThueStatements
import P.Vojta.G.GrowthIterationAndJumpClosure
import P.Consequences.B.BinaryFormGradientResultantBounds

@[expose] public section

noncomputable section
namespace ArithmeticResults.Integral
open NumberField Height Module Polynomial StatementData ArithmeticCore.V.Vojta ArithmeticResults.RelativeHeightBounds
    ArithmeticResults.Curves2

private lemma factorial_power_bound_of_lift {G G' : ℕ → ℕ} (hGG' : Lift G G') (m : ℕ) (hm : 2 ≤ m) :
    4 * m * m * (m + m).factorial * (m + 1) ^ (m + m) + (m + m) ≤ G' (m + 1) := by
  obtain ⟨-, -, -, hmono, hBounded2, -⟩ := growth_closure_properties_hold G hGG'.1
  set n := m + 1
  have h0 : n ≤ G^[0] n := le_rfl
  have h1 : n ≤ G^[1] n := hmono 0 1 n n (by omega) le_rfl
  have h2 : n ≤ G^[2] n := hmono 0 2 n n (by omega) le_rfl
  have hLeAux2 : n + n ≤ G^[1] n := (hBounded2 0 n n n h0 h0).1
  have hPowLe9 : 2 ^ n ≤ G^[1] n := (hBounded2 0 n n n h0 h0).2.2.2.1
  have hArith2 : 2 ^ n * n ≤ G^[2] n := (hBounded2 1 n _ _ hPowLe9 h1).2.1
  have h3a : 2 ^ n * n * n ≤ G^[3] n := (hBounded2 2 n _ _ hArith2 h2).2.1
  have h2f : (n + n).factorial ≤ G^[2] n := (hBounded2 1 n _ _ hLeAux2 hLeAux2).2.2.2.2.1
  have hFactBound : 2 ^ n * n * n * (n + n).factorial ≤ G^[4] n :=
    (hBounded2 3 n _ _ h3a (h2f.trans (hmono 2 3 n n (by omega) le_rfl))).2.1
  have h2p : n ^ (n + n) ≤ G^[2] n := (hBounded2 1 n _ _ h1 hLeAux2).2.2.1
  have hFifthIterate : 2 ^ n * n * n * (n + n).factorial * n ^ (n + n) ≤ G^[5] n :=
    (hBounded2 4 n _ _ hFactBound (h2p.trans (hmono 2 4 n n (by omega) le_rfl))).2.1
  have hGrowthEstimate8 : 2 ^ n * n * n * (n + n).factorial * n ^ (n + n) + (n + n) ≤ G^[6] n :=
    (hBounded2 5 n _ _ hFifthIterate (hLeAux2.trans (hmono 1 5 n n (by omega) le_rfl))).1
  have h4 : 4 ≤ 2 ^ n := by
    calc 4 = 2 ^ 2 := by norm_num
      _ ≤ 2 ^ n := Nat.pow_le_pow_right (by norm_num) (by omega)
  have hf : (m + m).factorial ≤ (n + n).factorial := Nat.factorial_le (by omega)
  have hp : (m + 1) ^ (m + m) ≤ n ^ (n + n) := Nat.pow_le_pow_right (by omega) (by omega)
  calc 4 * m * m * (m + m).factorial * (m + 1) ^ (m + m) + (m + m)
      ≤ 2 ^ n * n * n * (n + n).factorial * n ^ (n + n) + (n + n) := by
        gcongr <;> omega
    _ ≤ G^[6] n := hGrowthEstimate8
    _ ≤ G^[99] n := hmono 6 99 n n (by omega) le_rfl
    _ ≤ G' n := hGG'.2 n

theorem gradient_bounds_of_lift : LiftedBinaryFormGradientBounds := by
  intro G G' hGG' n hn
  obtain ⟨m, rfl⟩ : ∃ m, n = m + 1 := ⟨n - 1, by omega⟩
  simp only [Nat.add_sub_cancel]
  intro φ H hsq hH
  exact binary_gradient_bounds_explicit m (by omega) _ (factorial_power_bound_of_lift hGG' m (by omega)) φ H hsq hH

end ArithmeticResults.Integral
