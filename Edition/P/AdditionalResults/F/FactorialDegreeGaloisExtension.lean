/- Reading edition
Embeds a finite separable extension into a Galois extension of at most factorial degree
and specializes the bound to number fields.
-/

import P.Hypersurfaces.A.ArithmeticHeightAndDescentStatements
set_option autoImplicit false

open Polynomial Module
theorem SmoothHypersurfaces2.IsGaloisClosure.exists_galois_extension_finrank_le_factorial (F L : Type) [Field F] [Field L] [Algebra F L] [FiniteDimensional F L] [Algebra.IsSeparable F L] : ∃ (L' : Type) (_ : Field L') (_ : Algebra F L') (_ : L →+* L'),
    IsGalois F L' ∧ FiniteDimensional F L' ∧ finrank F L' ≤ (finrank F L).factorial := by
  have b := Field.powerBasisOfFiniteOfSeparable F L
  have s : (minpoly F b.gen).Separable := Algebra.IsSeparable.isSeparable F b.gen
  have := Fact.mk (SplittingField.splits (minpoly F b.gen))
  have c := card_rootSet_eq_natDegree s this.out
  rw [b.natDegree_minpoly, ← b.finrank] at c
  obtain ⟨y, hy⟩ := Fintype.card_pos_iff.1 (c ▸ finrank_pos)
  refine ⟨_, inferInstance, inferInstance, (b.lift y (aeval_eq_zero_of_mem_rootSet hy)).toRingHom, IsGalois.of_separable_splitting_field s, inferInstance, ?_⟩
  rw [← Gal.card_of_separable s, ← c, Fintype.card_eq_nat_card, ← Nat.card_perm]
  exact Nat.card_le_card_of_injective _ (Gal.galActionHom_injective _ _)
theorem SmoothHypersurfaces2.IsGaloisClosure.embed2 (r : ℕ) (L : Type) [Field L] [NumberField L] (h : finrank ℚ L ≤ r) :
    ∃ (L' : Type) (_ : Field L') (_ : NumberField L') (_ : Algebra L L'), IsGalois ℚ L' ∧ finrank ℚ L' ≤ r.factorial := by
  obtain ⟨L', _, i, f, g, d, l⟩ := SmoothHypersurfaces2.IsGaloisClosure.exists_galois_extension_finrank_le_factorial ℚ L
  have := charZero_of_injective_ringHom f.injective
  obtain rfl : i = DivisionRing.toRatAlgebra := Subsingleton.elim _ _
  exact ⟨L', inferInstance, {}, f.toAlgebra, g, l.trans (Nat.factorial_le h)⟩
theorem SmoothHypersurfaces2.exists_uniform_galois_degree_bound : SmoothHypersurfaces2.BoundedGaloisExtensionDegree := fun r => ⟨_, SmoothHypersurfaces2.IsGaloisClosure.embed2 r⟩
