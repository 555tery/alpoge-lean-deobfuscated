/- Reading edition
Defines numerical bounds for rational coordinates, presentation inputs and certificate
codes using the height parameter and integer multiplication table.
-/

import Mathlib

namespace PeriodLatticeRealization.PeriodEncodingEnumeration

def coordinateBound2 (D R c : ℕ) : ℕ := c * D.factorial * (c * D * R ^ (2 * D) + 1) ^ D

def enumerationBound2 (A : ℕ) : ℕ :=
  let N := (2 * A + 1) ^ (A + 1) * A
  let D := A ^ N
  let R := (N + 1) * (N * D ^ 2 + 1) ^ N * (A.factorial * (A + 1))
  D + (2 * R) ^ D + coordinateBound2 D R A.factorial

def fieldSearchBound {n : ℕ} (T : Fin n → Matrix (Fin n) (Fin n) ℤ) (H : ℕ) : ℕ :=
  enumerationBound2 (H + n + (2 * (∑ i, ∑ j, ∑ k, (T i j k).natAbs + 1)) ^ n)

end PeriodLatticeRealization.PeriodEncodingEnumeration
