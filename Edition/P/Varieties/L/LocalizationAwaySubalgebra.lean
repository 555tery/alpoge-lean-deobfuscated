/- Reading edition
Defines the subalgebra of elements made integral by powers of a fixed element, shows it is
a localization away from that element and is stable under suitable derivations.
-/

import Mathlib

set_option autoImplicit false
namespace ProjectiveVarieties2.PrincipalOpen
variable {k E : Type} [Field k] [Field E] [Algebra k E] (A : Subalgebra k E) {e : E} (he : e ∈ A)

def awaySubalgebra : Subalgebra k E where
  carrier := {x | ∃ n : ℕ, e ^ n * x ∈ A}
  mul_mem' := fun {x y} ⟨m, a⟩ ⟨n, b⟩ => ⟨m + n, by convert mul_mem a b using 1; ring⟩
  add_mem' := fun {x y} ⟨m, a⟩ ⟨n, b⟩ => ⟨m + n, by convert add_mem (mul_mem (pow_mem he n) a) (mul_mem (pow_mem he m) b) using 1; ring⟩
  algebraMap_mem' c := ⟨0, mul_mem (pow_mem he 0) (A.algebraMap_mem c)⟩

theorem le : A ≤ awaySubalgebra A he := fun _ h => ⟨0, mul_mem (pow_mem he 0) h⟩

theorem awaySubalgebra_le {B : Subalgebra k E} (h : A ≤ B) (e0 : e ≠ 0) (hi : e⁻¹ ∈ B) : awaySubalgebra A he ≤ B := fun x ⟨n, a⟩ => by
  have := mul_mem (pow_mem hi n) (h a)
  rwa [inv_pow, inv_mul_cancel_left₀ (pow_ne_zero n e0)] at this

theorem bounded_images_form_sublattice (e0 : e ≠ 0) (D : Derivation k E E) (h : ∀ a ∈ A, D a ∈ A) (h' : D e / e ∈ A) : ∀ x ∈ awaySubalgebra A he, D x ∈ awaySubalgebra A he := by
  rintro x ⟨n, a⟩
  refine ⟨n + 1, ?_⟩
  convert sub_mem (h _ (mul_mem he a)) (mul_mem (natCast_mem A (n + 1)) (mul_mem h' (mul_mem he a))) using 1
  rw [← mul_assoc, ← pow_succ', D.leibniz, D.leibniz_pow]
  simp only [smul_eq_mul, nsmul_eq_mul, Nat.add_sub_cancel]
  field_simp
  ring

theorem isLocalization_away_awaySubalgebra (e0 : e ≠ 0) : @IsLocalization.Away A _ ⟨e, he⟩ (awaySubalgebra A he) _ (Subalgebra.inclusion (le A he)).toRingHom.toAlgebra := by
  let _ := (Subalgebra.inclusion (le A he)).toRingHom.toAlgebra
  refine IsLocalization.Away.mk _ (IsUnit.of_mul_eq_one ⟨e⁻¹, 1, ?_⟩ (Subtype.ext (mul_inv_cancel₀ e0)))
    (fun ⟨x, n, a⟩ => ⟨n, ⟨_, a⟩, Subtype.ext (mul_comm x (e ^ n))⟩) fun a b h => ⟨0, congrArg _ (Subalgebra.inclusion_injective _ h)⟩
  rw [pow_one, mul_inv_cancel₀ e0]
  exact one_mem A

end ProjectiveVarieties2.PrincipalOpen
