import Integration.LocalArithmetic
import RationalAbc.LocalEstimate.LiftLength
import RationalAbc.LocalEstimate.LowWeightProjection
import P.M57609

/-!
# Low-weight projections in the original lift

The proof in P.M79791 only uses the grid and polynomial action of the
lift, and the degree and linearity laws of the projections. Read those
operators in the original endomorphism algebra. Check that forgetting the
bundling of the subspaces respects both lattice operations.
-/

noncomputable section

namespace RationalAbcReading.Original

open w439130 w439130.w873140
open w357961.w560388 (w689164)
open w357961.w560388.w779380 (w646443)
open w357961.v747052
open LocalEstimate

-- Project 11 · P.M45432 · lines 6–36 · adapted
-- The two modular identities and monotonicity specialize the lattice argument.
open w357961.w322504 in
theorem liftLengthBounds : w093435 := by
  intro p _ B _ _ j Ω N κ η r X P G τ L S S' hS
  exact lift_length_bounds w553964 w553964 w863387 w863387 w367611.monotone
    (X.v436134 P) (X.M P) L.lift η L.mono L.lift_inf L.length S S' hS

section
variable {ι : Type} [DecidableEq ι]

omit [DecidableEq ι] in
private theorem read_admissible (K : w689164 (w667447 ι (ι → ℤ))) :
    K.v783589 v732368 → (readConstraints K).everyAtom admissible := by
  induction K with
  | atom a => cases a <;> exact id
  | sup x y hx hy | inf x y hx hy => exact fun h => ⟨hx h.1, hy h.2⟩

private theorem read_adjusted (p : ℕ) [Fact p.Prime] (dep : ι → ℕ)
    (N N' e : ℝ) (K : w689164 (w667447 ι (ι → ℤ))) :
    w451021 p dep N N' (K.map (w124723 e)) =
      cutoffConstraints p dep N N' ((readConstraints K).map (adjustThreshold e)) := by
  induction K with
  | atom a => cases a <;> rfl
  | sup x y hx hy => exact congrArg₂ (· ⊓ ·) hx hy
  | inf x y hx hy => exact congrArg₂ (· ⊔ ·) hx hy

end

-- Project 11 · P.M79791 · lines 311–363 · adapted
-- The standalone proof supplies its own scale inequalities.
theorem lowWeightProjectionVanishes : w371672 := by
  intro _ liftBounds p _ ι _ _ dep n a e σ S ρ z K U hK hCover hU hUK c hc
  obtain ⟨-, -, -, hO, hWeight⟩ := liftBounds p ι dep n a e σ S
  obtain ⟨π, hd⟩ := S.dist
  let b := Fintype.card (WeightedCount.Support.WittCoordIdx dep)
  let P := boxParameters b n a e σ
  let originalBox := v394629 b n a e σ
  let D : ProjectionData p dep S.Z.N.tov747052.w775052 := ⟨S.Z.G.π, S.Z.ϱ⟩
  let projections : D.Projections ⌈P.N⌉₊ := ⟨ρ.π, ρ.degree, ρ.linear⟩
  let O := (S.Z.L.lift (S.X.v129527 originalBox)).1
  let Cspace := fun ω γ => (S.Z.L.lift (w185648 S.X.tow207321
    originalBox (.c ω γ))).1
  have sizes : ScaleConditions b n a e σ :=
    ⟨S.sizes.blocks, S.sizes.order, S.sizes.w938749, S.sizes.tail, S.sizes.w865349⟩
  obtain ⟨hNp, hNh, hT⟩ := projection_cutoffs dep sizes S.prime
  have eval_eq : ∀ J : w689164 (w667447 ι (ι → ℤ)),
      (J.eval S.Z.v452872).1 = (readConstraints J).eval (D.liftConstraint P S.E O Cspace) := by
    intro J
    induction J with
    | atom a => cases a <;> rfl
    | sup x y hx hy => exact congrArg₂ (· ⊔ ·) hx hy
    | inf x y hx hy => exact congrArg₂ (· ⊓ ·) hx hy
  have dual : Duality p dep (w646443 p) π S.E :=
    ⟨hd.surj, hd.ker, hd.w265309, hd.w905348, hd.w278090⟩
  apply Subtype.ext
  refine low_weight_projection_vanishes (P := P) (e := e) (O := O) (Cspace := Cspace)
    dual projections hNh hNp hO hWeight hT z (readConstraints K) U.1
    (read_admissible K hK) ?_ hU ?_ c hc
  · change _ ≤ cutoffConstraints p dep P.N ((1 - e) * P.N)
        ((readConstraints K).map (adjustThreshold e)) ⊔ _
    rw [← read_adjusted]
    exact hCover
  · rw [← eval_eq]
    exact hUK

end RationalAbcReading.Original
