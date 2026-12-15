import RationalAbc.LocalEstimate.Division
import RationalAbc.LocalEstimate.Transfer
import P.M57609

/-!
# Local division and transfer at the original types

Local division uses only definitions. For transfer, the source and the
reading edition have separate inductive types for constraints and expressions.
Read the original tree once and check both interpretations by induction.
-/

noncomputable section

namespace RationalAbcReading.Original

open w439130 w439130.w873140
open w357961.w560388 (w689164)
open LocalEstimate

-- Project 11 · P.M48219 · lines 56–111 · adapted
theorem localDivision : w895858 :=
  local_division

section
variable {ι V : Type}

def readConstraints :
    w689164 (w667447 ι V) → LatticeExpression (Constraint ι V)
  | .atom (.t z T θ) => .atom (.atPoint z T θ)
  | .atom (.c ω γ) => .atom (.weightCut ω γ)
  | .sup x y => .sup (readConstraints x) (readConstraints y)
  | .inf x y => .inf (readConstraints x) (readConstraints y)

variable [DecidableEq ι] (p : ℕ) [Fact p.Prime]
  (dep : ι → ℕ) (N e : ℝ) (y : V → ι → ℤ) (K : w689164 (w667447 ι V))

private theorem read_truncated :
    w949381.w465421 p dep N y K = truncatedConstraints p dep N y (readConstraints K) := by
  induction K with
  | atom a => cases a <;> rfl
  | sup x y hx hy => exact congrArg₂ (· ⊓ ·) hx hy
  | inf x y hx hy => exact congrArg₂ (· ⊔ ·) hx hy

private theorem read_cutoff :
    w451021 p dep N ((1 - e) * N)
        (((K.map (w300223 e)).map (G.w984794 y)).map (w124723 e)) =
      cutoffConstraints p dep N ((1 - e) * N)
        ((((readConstraints K).map (rescaleConstraint e)).map (mapPoint y)).map
          (adjustThreshold e)) := by
  induction K with
  | atom a => cases a <;> rfl
  | sup x y hx hy => exact congrArg₂ (· ⊓ ·) hx hy
  | inf x y hx hy => exact congrArg₂ (· ⊔ ·) hx hy

end

-- Project 11 · P.M13441 · lines 8–36 · adapted
theorem transferCongruentPoints : w553517 := by
  intro p _ ι V _ _ dep N e y y' K hy F hF
  rw [read_truncated] at hF
  rw [read_cutoff]
  exact transfer_congruent_points p ι V dep N e y y' (readConstraints K) hy F hF

end RationalAbcReading.Original
