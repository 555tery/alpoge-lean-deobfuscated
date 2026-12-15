import Mathlib.Basic.Real.Basic
import Mathlib.Order.Interval.Set.Basic
import Mathlib.Tactic.Linarith

/-!
# Length distortion under an approximate lift

On the interval between the base and the ceiling, the length of a lift
is the original length minus the base length, up to a one-sided error η.
Subtract two such estimates to control relative length. The two modular
identities then bound the error in preserving a join by 2η.
-/

namespace RationalAbcReading.LocalEstimate

-- Project 11 · P.M57609 · lines 33–38 · adapted
-- Project 11 · P.M45432 · lines 6–36 · adapted
-- Use only the lattice and length laws of the two spaces. Write relative
-- length as a difference throughout, expanding the definition in P.M01175.
theorem lift_length_bounds {L L' : Type} [Lattice L] [Lattice L']
    (length : L → ℝ) (lifted : L' → ℝ)
    (sourceMod : ∀ x y, length (x ⊔ y) + length (x ⊓ y) = length x + length y)
    (targetMod : ∀ x y, lifted (x ⊔ y) + lifted (x ⊓ y) = lifted x + lifted y)
    (sourceMono : Monotone length)
    (base ceiling : L) (lift : L → L') (η : ℝ) (hmono : Monotone lift)
    (hLiftInf : ∀ x y, base ≤ y → lift (x ⊓ y) = lift x ⊓ lift y)
    (hlength : ∀ x, lifted (lift x) - (length (x ⊓ ceiling) - length (x ⊓ base)) ∈ Set.Icc 0 η)
    (S S' : L) (hS : S ≤ ceiling) :
    (base ≤ S → base ≤ S' → S' ≤ ceiling →
      |length S - length (S ⊓ S') - (lifted (lift S) - lifted (lift S ⊓ lift S'))| ≤ η ∧
      lifted (lift (S ⊔ S')) - lifted (lift (S ⊔ S') ⊓ (lift S ⊔ lift S')) ≤ 2 * η) ∧
    (S' ≤ S → lifted (lift S) - lifted (lift S') ≤ length S - length S' + η) := by
  have e1 := hlength S
  rw [inf_eq_left.2 hS] at e1
  refine ⟨fun h0 hbase hS' => ?_, fun hle => ?_⟩
  · have e2 := hlength S'
    have hJoin := hlength (S ⊔ S')
    have hMeet := hlength (S ⊓ S')
    rw [inf_eq_right.2 h0] at e1
    rw [inf_eq_left.2 hS', inf_eq_right.2 hbase] at e2
    rw [inf_eq_left.2 (sup_le hS hS'), inf_eq_right.2 (h0.trans le_sup_left)] at hJoin
    rw [inf_eq_left.2 (inf_le_left.trans hS), inf_eq_right.2 (le_inf h0 hbase)] at hMeet
    simp only [Set.mem_Icc] at e1 e2 hJoin hMeet
    have hinf : lift (S ⊓ S') = lift S ⊓ lift S' := hLiftInf S S' hbase
    have hsup : lift S ⊔ lift S' ≤ lift (S ⊔ S') :=
      sup_le (hmono le_sup_left) (hmono le_sup_right)
    have m1 := sourceMod S S'
    have hLiftMod := targetMod (lift S) (lift S')
    rw [← hinf] at hLiftMod
    refine ⟨?_, ?_⟩
    · rw [← hinf, abs_le]
      constructor <;> linarith
    · rw [inf_eq_right.2 hsup]
      linarith
  · have e2 := hlength S'
    rw [inf_eq_left.2 (hle.trans hS)] at e2
    simp only [Set.mem_Icc] at e1 e2
    have hK : length (S' ⊓ base) ≤ length (S ⊓ base) := sourceMono (inf_le_inf_right _ hle)
    linarith

end RationalAbcReading.LocalEstimate
