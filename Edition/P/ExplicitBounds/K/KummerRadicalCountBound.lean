/- Reading edition
In a finite extension M/K of characteristic zero, bounds the number of distinct classes
modulo Kˣ represented by nonzero elements whose ℓ-th powers lie in K by ℓ^[M:K], for
positive ℓ.
-/

import P.ExplicitBounds.D.DiscriminantStatementDefinitions

section

noncomputable section

namespace ArithBounds.FieldCounting.DiscriminantTools.RadicalClassesPerExtensionBound
open CountingFields2

open Module Polynomial

variable {K M : Type} [Field K] [CharZero K] [Field M] [Algebra K M] [FiniteDimensional K M]

theorem mem_range_of_conj_eq {E : Type} [Field E] [IsAlgClosed E] [Algebra K E] (t : M)
    (σ₀ : M →ₐ[K] E) (h : ∀ σ : M →ₐ[K] E, σ t = σ₀ t) : t ∈ (algebraMap K M).range := by
  classical
  have hint : IsIntegral K t := Algebra.IsIntegral.isIntegral t
  have hsep : (minpoly K t).Separable := (minpoly.irreducible hint).separable
  have hsplit : ((minpoly K t).map (algebraMap K E)).Splits := IsAlgClosed.splits _
  have key : ∀ z ∈ (minpoly K t).rootSet E, z = σ₀ t := by
    intro z hz
    rw [mem_rootSet] at hz
    obtain ⟨φ, hφ⟩ := IntermediateField.exists_algHom_of_splits_of_aeval
      (fun s : M => ⟨Algebra.IsIntegral.isIntegral s, IsAlgClosed.splits _⟩) hz.2
    rw [← hφ, h φ]
  have hsub : Subsingleton ((minpoly K t).rootSet E) :=
    ⟨fun a b => Subtype.ext ((key a a.2).trans (key b b.2).symm)⟩
  have h1 : (minpoly K t).natDegree ≤ 1 := by
    rw [← card_rootSet_eq_natDegree hsep hsplit]
    exact Fintype.card_le_one_iff_subsingleton.mpr hsub
  have h0 : 0 < (minpoly K t).natDegree := minpoly.natDegree_pos hint
  exact minpoly.natDegree_eq_one_iff.mp (by omega)

theorem card_nthRoots_one_le {E : Type} [Field E] (l : ℕ) :
    Nat.card (nthRootsFinset l (1 : E)) ≤ l := by
  classical
  rw [Nat.card_eq_fintype_card, Fintype.card_coe, nthRootsFinset_def]
  exact (Multiset.toFinset_card_le _).trans (card_nthRoots l 1)

theorem le_power_bound (ι : Type) [Fintype ι] (l : ℕ) (θ : ι → M) (hl : 0 < l)
    (hθ : ∀ i, θ i ≠ 0 ∧ θ i ^ l ∈ (algebraMap K M).range)
    (hinj : ∀ i j, θ i / θ j ∈ (algebraMap K M).range → i = j) :
    Fintype.card ι ≤ l ^ finrank K M := by
  classical
  let E := AlgebraicClosure M
  let σ₀ : M →ₐ[K] E := IsScalarTower.toAlgHom K M E
  let S := nthRootsFinset l (1 : E)
  have hThetaMapNeZero : ∀ i (σ : M →ₐ[K] E), σ (θ i) ≠ 0 := fun i σ => (map_ne_zero σ).mpr (hθ i).1
  have hmem : ∀ i (σ : M →ₐ[K] E), σ (θ i) / σ₀ (θ i) ∈ S := by
    intro i σ
    obtain ⟨a, ha⟩ := (hθ i).2
    rw [mem_nthRootsFinset hl, div_pow, ← map_pow, ← map_pow, ← ha, AlgHom.commutes,
      AlgHom.commutes, div_self]
    rw [← AlgHom.commutes σ₀, ha, map_pow]
    exact pow_ne_zero _ (hThetaMapNeZero i σ₀)
  let f : ι → ((M →ₐ[K] E) → S) := fun i σ => ⟨σ (θ i) / σ₀ (θ i), hmem i σ⟩
  have hf : Function.Injective f := by
    intro i j hij
    apply hinj
    refine mem_range_of_conj_eq (E := E) _ σ₀ fun σ => ?_
    have h := congrArg (fun g => ((g σ : S) : E)) hij
    simp only [f] at h
    rw [map_div₀, map_div₀, div_eq_div_iff (hThetaMapNeZero j σ) (hThetaMapNeZero j σ₀)]
    rw [div_eq_div_iff (hThetaMapNeZero i σ₀) (hThetaMapNeZero j σ₀)] at h
    linear_combination h
  have hfin : Finite (M →ₐ[K] E) := by
    apply Nat.finite_of_card_ne_zero
    rw [AlgHom.natCard_of_splits K M E (fun _ => IsAlgClosed.splits _)]
    exact Module.finrank_pos.ne'
  calc Fintype.card ι = Nat.card ι := Nat.card_eq_fintype_card.symm
    _ ≤ Nat.card ((M →ₐ[K] E) → S) := Nat.card_le_card_of_injective f hf
    _ = Nat.card S ^ Nat.card (M →ₐ[K] E) := Nat.card_fun
    _ ≤ l ^ Nat.card (M →ₐ[K] E) := Nat.pow_le_pow_left (card_nthRoots_one_le l) _
    _ ≤ l ^ finrank K M := Nat.pow_le_pow_right hl (card_algHom_le_finrank K M E)

end ArithBounds.FieldCounting.DiscriminantTools.RadicalClassesPerExtensionBound

namespace ArithBounds.FieldCounting.DiscriminantTools
open CountingFields2

theorem kummer_count_bound_holds : RadicalClassesPerExtensionBound := by
  intro K M ι _ _ _ _ _ _ l θ hl hθ hinj
  exact RadicalClassesPerExtensionBound.le_power_bound ι l θ hl hθ hinj

end ArithBounds.FieldCounting.DiscriminantTools
