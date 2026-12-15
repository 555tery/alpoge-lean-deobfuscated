/- Reading edition
Proves arithmetic closure properties of computable monotone functions and constructs a
computable monotone majorant exceeding the identity for every computable natural number
function.
-/

import P.ExplicitBounds.A.AlgebraicHomomorphismsOfGeometricPoints

section
open ArithBounds.Embedding6 ArithBounds.CoordinateBoundParameters
namespace ArithBounds.EffectiveBounds.UniformCoordinateBounds

open NumberField Matrix Complex

def IsComputableGrowthBound (Φ : ℕ → ℕ) : Prop := Computable Φ ∧ Monotone Φ ∧ ∀ n, n < Φ n

end ArithBounds.EffectiveBounds.UniformCoordinateBounds

end

namespace ArithBounds.EffectiveBounds.ComputableOperations

open NumberField Polynomial Module IntermediateField

theorem computable_nat_pow5 {f g : ℕ → ℕ} (hf : Computable f) (hg : Computable g) :
    Computable fun n => f n ^ g n := PrimitiveRecursiveBounds.primrec_nat_pow4.to_comp.comp hf hg

theorem computable_nat_add5 {f g : ℕ → ℕ} (hf : Computable f) (hg : Computable g) :
    Computable fun n => f n + g n := Primrec.nat_add.to_comp.comp hf hg

theorem computable_nat_mul5 {f g : ℕ → ℕ} (hf : Computable f) (hg : Computable g) :
    Computable fun n => f n * g n := Primrec.nat_mul.to_comp.comp hf hg

end ArithBounds.EffectiveBounds.ComputableOperations

section
open ArithBounds.Embedding6
namespace ArithBounds.EffectiveBounds.UniformCoordinateBounds

open NumberField Matrix Complex

def IsComputableMonotone (Φ : ℕ → ℕ) : Prop := Computable Φ ∧ Monotone Φ

variable {f g : ℕ → ℕ}

theorem IsComputableGrowthBound.to_computable_monotone (h : IsComputableGrowthBound f) : IsComputableMonotone f := ⟨h.1, h.2.1⟩

theorem computable_monotone_const2 (k : ℕ) : IsComputableMonotone fun _ => k :=
  ⟨.const _, monotone_const⟩

theorem computable_monotone_id2 : IsComputableMonotone fun n => n := ⟨.id, monotone_id⟩

theorem IsComputableMonotone.add (h : IsComputableMonotone f) (k : IsComputableMonotone g) :
    IsComputableMonotone fun n => f n + g n :=
    ⟨ComputableOperations.computable_nat_add5 h.1 k.1, h.2.add k.2⟩

theorem IsComputableMonotone.mul (h : IsComputableMonotone f) (k : IsComputableMonotone g) :
    IsComputableMonotone fun n => f n * g n :=
  ⟨ComputableOperations.computable_nat_mul5 h.1 k.1, fun _ _ e =>
    Nat.mul_le_mul (h.2 e) (k.2 e)⟩

theorem IsComputableMonotone.pow (h : IsComputableMonotone f) (k : IsComputableMonotone g) :
    IsComputableMonotone fun n => (f n + 1) ^ g n :=
  ⟨ComputableOperations.computable_nat_pow5 (ComputableOperations.computable_nat_add5 h.1
    (.const 1)) k.1, fun _ _ e =>
    (Nat.pow_le_pow_left (Nat.succ_le_succ (h.2 e)) _).trans (Nat.pow_le_pow_right (Nat.succ_pos _)
      (k.2 e))⟩

end ArithBounds.EffectiveBounds.UniformCoordinateBounds

end

namespace ArithBounds.EffectiveBounds.UniformCoordinateBounds

open NumberField Matrix Complex

theorem exists_computable_growth_majorant {Φ : ℕ → ℕ} (h : Computable Φ) :
    ∃ Ψ, IsComputableGrowthBound Ψ ∧ ∀ m n, m ≤ n → Φ m ≤ Ψ n := by
  let Ψ (n : ℕ) : ℕ := Nat.rec (Φ 0 + 1) (fun n x => x + Φ (n + 1) + 1) n
  have s (n) : Ψ (n + 1) = Ψ n + Φ (n + 1) + 1 := rfl
  have m : Monotone Ψ := monotone_nat_of_le_succ fun n => by rw [s]; omega
  refine ⟨Ψ, ⟨Computable.nat_rec .id (.const _) (h := fun _ x => x.2 + Φ (x.1 + 1) + 1)
    (show Computable fun y : ℕ × ℕ × ℕ => y.2.2 + Φ (y.2.1 + 1) + 1 by fun_prop), m, fun n => ?_⟩,
    fun a n e => le_trans ?_ (m e)⟩
  · induction n with
    | zero => exact Nat.succ_pos _
    | succ n ih => rw [s]; omega
  · cases a
    · exact Nat.le_succ _
    · rw [s]; omega

end ArithBounds.EffectiveBounds.UniformCoordinateBounds
