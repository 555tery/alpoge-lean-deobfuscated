/- Reading edition
Proves that block homogeneity is preserved by renaming and coefficient maps, and that
directional derivatives satisfy linearity, act on variables, commute with renaming and
with partial specialisation.
-/

import P.AdditionalResults.B.BlockHomogeneousTangentSetup

namespace Bound3

open HeightFunctions MvPolynomial NumberField Height Module Function Set

variable {ι ι' σ B B' Z R F : Type} [DecidableEq B] [DecidableEq B'] [CommRing R] [CommRing F] [Algebra R F]

omit [Algebra R F] in
private theorem eval2_isWeightedHomogeneous {M M' : Type} [AddCommMonoid M] [AddCommMonoid M'] {w : ι → M} {w' : ι' → M'}
    (T : M →+ M') (g : R →+* F) {h : ι → MvPolynomial ι' F} (hh : ∀ l, (h l).IsWeightedHomogeneous w' (T (w l)))
    {G : MvPolynomial ι R} {k : M} (hG : G.IsWeightedHomogeneous w k) :
    (eval₂ (C.comp g) h G).IsWeightedHomogeneous w' (T k) := by
  refine IsWeightedHomogeneous.sum _ _ _ fun d hd => ?_
  rw [← hG (mem_support_iff.1 hd), Finsupp.weight_apply, Finsupp.sum, map_sum]
  refine IsWeightedHomogeneous.C_mul (IsWeightedHomogeneous.prod _ _ _ fun l _ => ?_) _
  rw [map_nsmul]
  exact (hh l).pow _

theorem structure_constant_bound_mono {β : ι → B} {m n : ℕ} {G : MvPolynomial ι ℤ} (h : Small2 β m G) (hn : m ≤ n) : Small2 β n G :=
  ⟨h.1, h.2.1.trans hn, fun α => (h.2.2 α).trans hn⟩

theorem IsBlockHomogeneous.rename [Fintype B] {β : ι → B} {β' : ι' → B'} {φ : ι → ι'} (ψ : B → B') (hφ : ∀ l, β' (φ l) = ψ (β l))
    {G : MvPolynomial ι R} (h : IsBlockHomogeneous β G) : IsBlockHomogeneous β' (rename φ G) := by
  obtain ⟨k, hk⟩ := h
  let T : (B → ℕ) →ₗ[ℕ] B' → ℕ := Fintype.linearCombination ℕ fun b => Pi.single (ψ b) 1
  refine ⟨T k, ?_⟩
  rw [rename_eq_aeval, aeval_def, algebraMap_eq]
  refine eval2_isWeightedHomogeneous T.toAddMonoidHom (RingHom.id R) (fun l => ?_) hk
  rw [show T.toAddMonoidHom (Pi.single (β l) 1) = Pi.single (β' (φ l)) 1 by simp [T, hφ]]
  exact isWeightedHomogeneous_X R _ (φ l)

omit [Algebra R F] in
theorem IsBlockHomogeneous.map {β : ι → B} (φ : R →+* F) {G : MvPolynomial ι R} (h : IsBlockHomogeneous β G) : IsBlockHomogeneous β (map φ G) := by
  obtain ⟨k, hk⟩ := h
  refine ⟨k, fun d hd => hk fun e => hd ?_⟩
  rw [coeff_map, e, map_zero]

theorem blockHomogeneous_unit_iff {G : MvPolynomial ι R} : IsBlockHomogeneous (fun _ => ()) G ↔ ∃ k, G.IsHomogeneous k := by
  have key (d : ι →₀ ℕ) : Finsupp.weight (fun _ => (Pi.single () 1 : Unit → ℕ)) d () = Finsupp.weight 1 d := by
    simp [Finsupp.weight_apply, Finsupp.sum]
  refine ⟨fun ⟨k, hk⟩ => ⟨k (), fun d hd => ?_⟩, fun ⟨k, hk⟩ => ⟨fun _ => k, fun d hd => funext fun _ => ?_⟩⟩
  · rw [← key, hk hd]
  · exact (key d).trans (hk hd)

theorem small_rename_of_injective [Fintype B] {β : ι → B} {β' : ι' → B'} {φ : ι → ι'} (ψ : B → B') (hφ : ∀ l, β' (φ l) = ψ (β l))
    (hi : Injective φ) {n : ℕ} {G : MvPolynomial ι ℤ} (h : Small2 β n G) : Small2 β' n (rename φ G) := by
  refine ⟨IsBlockHomogeneous.rename ψ hφ h.1, (totalDegree_rename_le φ G).trans h.2.1, fun α => ?_⟩
  by_cases e : ∃ u : ι →₀ ℕ, u.mapDomain φ = α
  · obtain ⟨u, rfl⟩ := e
    rw [coeff_rename_mapDomain φ hi]
    exact h.2.2 u
  · rw [coeff_rename_eq_zero φ G α fun u hu => absurd ⟨u, hu⟩ e]
    exact Nat.zero_le n

private theorem derivAlong_C [Fintype ι] (x w : ι → F) (c : R) : residueRatio x w (C c) = 0 := by
  simp [residueRatio]

private theorem derivAlong_add [Fintype ι] (x w : ι → F) (p q : MvPolynomial ι R) :
    residueRatio x w (p + q) = residueRatio x w p + residueRatio x w q := by
  simp [residueRatio, mul_add, Finset.sum_add_distrib]

private theorem slope_mul_block_matrix [Fintype ι] (x w : ι → F) (p q : MvPolynomial ι R) :
    residueRatio x w (p * q) = aeval x p * residueRatio x w q + aeval x q * residueRatio x w p := by
  simp only [residueRatio, Derivation.leibniz, smul_eq_mul, map_add, map_mul, Finset.mul_sum, ← Finset.sum_add_distrib]
  exact Finset.sum_congr rfl fun l _ => by ring

private theorem derivAlong_X [Fintype ι] (x w : ι → F) (l : ι) : residueRatio x w (X l : MvPolynomial ι R) = w l := by
  classical
  simp [residueRatio, pderiv_X, Pi.single_apply, apply_ite (aeval x)]

theorem derivAlong_rename [Fintype ι] [Fintype ι'] (φ : ι → ι') (x w : ι' → F) (G : MvPolynomial ι R) :
    residueRatio x w (rename φ G) = residueRatio (x ∘ φ) (w ∘ φ) G := by
  induction G using MvPolynomial.induction_on with
  | C c => rw [rename_C, derivAlong_C, derivAlong_C]
  | add p q hp hq => rw [map_add, derivAlong_add, derivAlong_add, hp, hq]
  | mul_X p l hp => simp [slope_mul_block_matrix, derivAlong_X, hp, aeval_rename]

theorem aeval_specialize3 (z : Z → F) (x : ι → F) (G : MvPolynomial (Z ⊕ ι) ℤ) :
    aeval x (stableLead z G) = aeval (Sum.elim z x) G := by
  induction G using MvPolynomial.induction_on with
  | C c => simp [stableLead]
  | add p q hp hq => simpa [stableLead] using congrArg₂ (· + ·) hp hq
  | mul_X p l hp =>
    unfold stableLead at hp ⊢
    rw [map_mul, map_mul, map_mul, hp]
    cases l <;> simp

theorem derivAlong_specialize [Fintype Z] [Fintype ι] (z : Z → F) (x w : ι → F) (G : MvPolynomial (Z ⊕ ι) ℤ) :
    residueRatio x w (stableLead z G) = residueRatio (Sum.elim z x) (Sum.elim 0 w) G := by
  induction G using MvPolynomial.induction_on with
  | C c => rw [stableLead, aeval_C, MvPolynomial.algebraMap_apply, derivAlong_C, derivAlong_C]
  | add p q hp hq =>
    unfold stableLead at hp hq ⊢
    rw [map_add, derivAlong_add, derivAlong_add, hp, hq]
  | mul_X p l hp =>
    have e := aeval_specialize3 z x p
    unfold stableLead at hp e ⊢
    rw [map_mul, slope_mul_block_matrix, slope_mul_block_matrix, hp, e, derivAlong_X, aeval_X]
    cases l <;> simp [derivAlong_C, derivAlong_X]

theorem totalDegree_specialize_le2 (z : Z → F) (G : MvPolynomial (Z ⊕ ι) ℤ) : (stableLead z G).totalDegree ≤ G.totalDegree := by
  rw [stableLead, aeval_def, eval₂_eq]
  refine totalDegree_finsetSum_le fun d hd => (totalDegree_mul _ _).trans ?_
  rw [MvPolynomial.algebraMap_apply, totalDegree_C, zero_add]
  refine (totalDegree_finsetProd _ _).trans (le_trans (Finset.sum_le_sum fun l _ => ?_) (le_totalDegree hd))
  refine (totalDegree_pow _ _).trans (mul_le_of_le_one_right' ?_)
  cases l with
  | inl i => simp
  | inr i => exact (isHomogeneous_X F i).totalDegree_le

theorem IsBlockHomogeneous.stableLead {r : ℕ} (z : Z → F) {G : MvPolynomial (Z ⊕ Fin r × ι) ℤ} (h : IsBlockHomogeneous glue2 G) :
    IsBlockHomogeneous Prod.fst (stableLead z G) := by
  obtain ⟨k, hk⟩ := h
  let T : (Option (Fin r) → ℕ) →+ Fin r → ℕ := (LinearMap.funLeft ℕ ℕ some).toAddMonoidHom
  refine ⟨T k, ?_⟩
  rw [Bound3.stableLead, aeval_def, Subsingleton.elim (algebraMap ℤ _) (C.comp (Int.castRingHom F))]
  refine eval2_isWeightedHomogeneous T (Int.castRingHom F) (fun l => ?_) hk
  cases l with
  | inl i =>
    rw [show T (Pi.single (glue2 (.inl i : Z ⊕ Fin r × ι)) 1) = 0 from
      funext fun j => by simp [T, glue2, LinearMap.funLeft_apply]]
    exact isWeightedHomogeneous_C _ (z i)
  | inr v =>
    rw [show T (Pi.single (glue2 (.inr v : Z ⊕ Fin r × ι)) 1) = Pi.single v.1 1 from
      funext fun j => by simp [T, glue2, LinearMap.funLeft_apply, Pi.single_apply]]
    exact isWeightedHomogeneous_X F _ v

end Bound3
