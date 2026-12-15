/- Reading edition
Develops proportionality of vectors after applying a field automorphism, relating it to
symmetric chart actions, Galois lifts, and differentiability of matrix-vector maps for
uniformization arguments.
-/

import Mathlib
set_option autoImplicit false

namespace CanonicalHeights2.P.ComplexUniformization2
open MvPolynomial Matrix
variable {I J : Type} (σ : ℂ ≃+* ℂ)
def IsConjugateProportional (x y : I → ℂ) : Prop := ∃ κ : ℂ, (fun i => σ (x i)) = κ • y
variable {σ} {x y y' : I → ℂ}
theorem nz (h : x ≠ 0) : (fun i => σ (x i)) ≠ 0 := fun z => h (funext fun i => (map_eq_zero σ).1 (congrFun z i))
theorem IsConjugateProportional.right (h : IsConjugateProportional σ x y) (e : ∃ c : ℂ, y = c • y') : IsConjugateProportional σ x y' := by
  obtain ⟨κ, h⟩ := h
  obtain ⟨c, rfl⟩ := e
  exact ⟨κ * c, h.trans (smul_smul _ _ _)⟩
theorem IsConjugateProportional.left (h : IsConjugateProportional σ x y) (c : ℂ) : IsConjugateProportional σ (c • x) y := by
  obtain ⟨κ, h⟩ := h
  exact ⟨σ c * κ, funext fun i => (map_mul σ c (x i)).trans ((congrArg (σ c * ·) (congrFun h i)).trans (mul_assoc _ _ _).symm)⟩
theorem conjProportional_smul_iff {c c' : ℂ} (h : c ≠ 0) (h' : c' ≠ 0) : IsConjugateProportional σ (c • x) (c' • y) ↔ IsConjugateProportional σ x y :=
  ⟨fun o => inv_smul_smul₀ h x ▸ (o.left c⁻¹).right ⟨c', rfl⟩, fun o => (o.left c).right ⟨c'⁻¹, (inv_smul_smul₀ h' y).symm⟩⟩
theorem IsConjugateProportional.exists_smul_of_common_nonzero_source (x0 : x ≠ 0) (h : IsConjugateProportional σ x y) (h' : IsConjugateProportional σ x y') : ∃ c : ℂ, y = c • y' := by
  obtain ⟨κ, h⟩ := h
  obtain ⟨κ', h'⟩ := h'
  exact ⟨κ⁻¹ * κ', by rw [mul_smul, ← h', h, inv_smul_smul₀ (left_ne_zero_of_smul (h ▸ nz x0))]⟩
theorem curve_valuation_ratio_cases {k : Type} [Field k] {e : k →+* ℂ} {γ : k → k} (h : ∀ z, σ (e z) = e (γ z)) {η η' : I → k} (p : ∃ c : k, c ≠ 0 ∧ η' = c • (γ ∘ η)) : IsConjugateProportional σ (e ∘ η) (e ∘ η') := by
  obtain ⟨c, c0, rfl⟩ := p
  exact ⟨e c⁻¹, funext fun i => by simp [h, c0]⟩
theorem upper_companion (k : IntermediateField ℚ (AlgebraicClosure ℚ)) (e : AlgebraicClosure ℚ →+* ℂ) (h : ∀ c : k, σ (e c) = e c) :
    ∃ γ : AlgebraicClosure ℚ ≃ₐ[k] AlgebraicClosure ℚ, ∀ z, σ (e z) = e (γ z) := by
  let _ := e.toAlgebra
  exact ⟨AlgEquiv.restrictNormal ({ σ with commutes' := h } : ℂ ≃ₐ[k] ℂ) _, fun z => (AlgEquiv.restrictNormal_commutes ({ σ with commutes' := h } : ℂ ≃ₐ[k] ℂ) _ z).symm⟩

theorem conjugate_proportional_iff_map_eq {T W : Type} {mem : T → I → Prop} {val : T → I → I → ℂ} (h0 : ∀ P, ∃ j, mem P j) (h1 : ∀ P j, mem P j → val P j j = 1) (h2 : ∀ P j i, mem P j → val P j i ≠ 0 → mem P i)
    (h4 : ∀ P Q j, mem P j → mem Q j → (∀ i, val P j i = val Q j i) → P = Q) {u : W → T} {Θ : W → I → ℂ} (t : ∀ w i, mem (u w) i → ∃ κ : ℂ, κ ≠ 0 ∧ Θ w = κ • val (u w) i)
    {S : T → T} (hS : ∀ P i, mem P i → mem (S P) i ∧ ∀ l, val (S P) i l = σ (val P i l)) (w w' : W) : IsConjugateProportional σ (Θ w) (Θ w') ↔ S (u w) = u w' := by
  obtain ⟨i, p⟩ := h0 (u w)
  obtain ⟨κ, hKappaMem, e⟩ := t w i p
  obtain ⟨q, r⟩ := hS _ i p
  have k : ∀ j, mem (u w') j → (IsConjugateProportional σ (Θ w) (Θ w') ↔ ∃ c : ℂ, val (S (u w)) i = c • val (u w') j) := fun j o => by
    obtain ⟨κ', hKappaMem2, e'⟩ := t w' j o
    rw [e, e', conjProportional_smul_iff hKappaMem hKappaMem2, funext r]
    rfl
  refine ⟨fun o => ?_, fun o => (k i (o ▸ q)).2 ⟨1, by rw [o, one_smul]⟩⟩
  obtain ⟨j, p'⟩ := h0 (u w')
  obtain ⟨c, a⟩ := (k j p').1 o
  have p'' := h2 _ j i p' (right_ne_zero_of_mul (((congrFun a i).symm.trans (h1 _ i q)).trans_ne one_ne_zero))
  obtain ⟨c, a⟩ := (k i p'').1 o
  have := congrFun a i
  rw [Pi.smul_apply, h1 _ i q, h1 _ i p'', smul_eq_mul, mul_one] at this
  rw [← this, one_smul] at a
  exact h4 _ _ i q p'' (congrFun a)

theorem exists_linear_map_sub_sum_with_matrix {A B g h ι κ : Type} [Fintype h] [Fintype κ] [AddCommGroup A] [AddCommGroup B] [Module ℚ A] [Module ℚ B] (p : A →+ g → ℂ) (p' : B → h → ℂ) (φ : ι → B →ₗ[ℚ] A)
    (l : ∀ i, ∃ N : Matrix g h ℂ, ∀ b, p (φ i b) = N *ᵥ p' b) (o : ι) (t : κ → ι) (a : κ → ℤ) : ∃ χ : B →ₗ[ℚ] A, (∀ b, χ b = φ o b - ∑ j, a j • φ (t j) b) ∧
      ∃ N : Matrix g h ℂ, ∀ b, p (χ b) = N *ᵥ p' b := by
  choose N hN using l
  exact ⟨φ o - ∑ j, a j • φ (t j), fun b => by simp, N o - ∑ j, a j • N (t j), fun b => by simp [hN, sub_mulVec, sum_mulVec, smul_mulVec, -zsmul_eq_mul]⟩
theorem torsion_eq_iff_mod_eq {A T κ : Type} [Fintype κ] [AddCommGroup A] [AddCommGroup T] (π : A →+ T) (S : T →+ T) {x x' : A} {y y' : κ → A} (a : κ → ℤ) (h : S (π x) = π x')
    (h' : ∀ j, S (π (y j)) = π (y' j)) : S (π (x - ∑ j, a j • y j)) = π (x' - ∑ j, a j • y' j) := by
  simp only [map_sub, map_sum, map_zsmul, h, h']
theorem single_nat_add_sub_sum_cast_add {A : Type} [AddCommGroup A] (v : A) (a : Fin 4 → ℤ) :
    (Pi.single 4 v : Fin 8 → A) ((0 : Fin 4).natAdd 4) - ∑ j : Fin 4, a j • (Pi.single 4 v : Fin 8 → A) (j.castAdd 4) = v := by
  rw [Finset.sum_eq_zero fun j _ => by rw [Pi.single_eq_of_ne (by revert j; decide), smul_zero], sub_zero]
  exact Pi.single_eq_same (M := fun _ : Fin 8 => A) 4 v
theorem one2 {A B : Type} [AddCommGroup A] [AddCommGroup B] [Module ℚ A] [Module ℚ B] (ψ : Fin 8 → A →ₗ[ℚ] B) (v : A) : ∑ i, ψ i ((Pi.single 4 v : Fin 8 → A) i) = ψ 4 v := by
  rw [Finset.sum_eq_single 4 (fun i _ n => by rw [Pi.single_eq_of_ne n, map_zero]) (by simp), Pi.single_eq_same]
theorem differentiable_mulVec {g h : ℕ} (N : Matrix (Fin g) (Fin h) ℂ) : Differentiable ℂ fun z : Fin h → ℂ => N *ᵥ z := (LinearMap.toContinuousLinearMap N.mulVecLin).differentiable

variable {G : ℕ} (Λ : AddSubgroup (Fin G → ℂ)) [Fintype I] [Fintype J]
def IsNondegenerateTheta (β : (Fin G → ℂ) → I → ℂ) : Prop := Differentiable ℂ β ∧ (∀ z, β z ≠ 0) ∧ ∀ z, ∀ l ∈ Λ, ∃ c : ℂ, β (z + l) = c • β z
def approxClosure (X : (Fin G → ℂ) → J → ℂ) : Prop := ∀ (I : Type) [Fintype I] (β : (Fin G → ℂ) → I → ℂ), IsNondegenerateTheta Λ β → ∀ p ≠ 0, ∀ p' ≠ 0,
  (∀ m : MvPolynomial (J ⊕ I) ℂ, (∀ z (s s' : ℂ), eval (Sum.elim (s • X z) (s' • β z)) m = 0) → eval (Sum.elim p p') m = 0) → ∃ z, (∃ c : ℂ, p = c • X z) ∧ ∃ c : ℂ, p' = c • β z
variable {Λ} {X : (Fin G → ℂ) → J → ℂ} {D : Set (Fin G → ℂ)} (cl : approxClosure Λ X) (d : Differentiable ℂ X) (n : ∀ z, X z ≠ 0) (inj : ∀ z w, (∃ c : ℂ, X z = c • X w) ↔ z - w ∈ Λ) (hD : Dense D)
include cl d n inj hD
theorem extend_conjugate_relation_from_dense {α β : (Fin G → ℂ) → I → ℂ} (a : IsNondegenerateTheta Λ α) (b : IsNondegenerateTheta Λ β) (h : ∀ z ∈ D, ∃ z', IsConjugateProportional σ (X z) (X z') ∧ IsConjugateProportional σ (α z) (β z')) (z : Fin G → ℂ) :
    (∃ z', IsConjugateProportional σ (X z) (X z')) ∧ ∀ z', IsConjugateProportional σ (X z) (X z') → IsConjugateProportional σ (α z) (β z') := by
  obtain ⟨w, h1, h2⟩ := cl I β b _ (nz (σ := σ) (n z)) _ (nz (σ := σ) (a.2.1 z)) fun m hm => by
    have e : ∀ z, eval (Sum.elim (fun i => σ (X z i)) fun i => σ (α z i)) m = σ (eval (Sum.elim (X z) (α z)) (MvPolynomial.map (σ.symm : ℂ →+* ℂ) m)) := fun z => by
      refine Eq.trans ?_ (MvPolynomial.map_eval (σ : ℂ →+* ℂ) _ _).symm
      rw [MvPolynomial.map_map, RingEquiv.comp_symm, MvPolynomial.map_id, Sum.comp_elim]
      rfl
    rw [e, map_eq_zero]
    have c0 : Continuous fun z => Sum.elim (X z) (α z) := continuous_pi (Sum.forall.2
      ⟨fun i => (continuous_apply i).comp d.continuous, fun i => (continuous_apply i).comp a.1.continuous⟩)
    refine congrFun (Continuous.ext_on hD (f := fun z => eval (Sum.elim (X z) (α z)) (MvPolynomial.map (σ.symm : ℂ →+* ℂ) m)) (g := fun _ => 0)
      ((continuous_eval (MvPolynomial.map (σ.symm : ℂ →+* ℂ) m)).comp c0) continuous_const fun z o => ?_) z
    obtain ⟨z', ⟨s, h1⟩, s', h2⟩ := h z o
    exact (map_eq_zero σ).1 ((e z).symm.trans (by rw [h1, h2, hm]))
  refine ⟨⟨w, h1⟩, fun z' o => IsConjugateProportional.right h2 ?_⟩
  have := b.2.2 z' _ ((inj _ _).1 (IsConjugateProportional.exists_smul_of_common_nonzero_source (n z) h1 o))
  rwa [add_sub_cancel] at this
theorem sub2 (h : ∀ z ∈ D, ∀ w ∈ D, ∃ z' w', IsConjugateProportional σ (X z) (X z') ∧ IsConjugateProportional σ (X w) (X w') ∧ IsConjugateProportional σ (X (z - w)) (X (z' - w'))) {z z' w w' : Fin G → ℂ}
    (hz : IsConjugateProportional σ (X z) (X z')) (hw : IsConjugateProportional σ (X w) (X w')) : IsConjugateProportional σ (X (z - w)) (X (z' - w')) := by
  have g1 : ∀ w, IsNondegenerateTheta Λ fun z => X (z - w) := fun w => ⟨d.comp (differentiable_id.sub_const w), fun _ => n _, fun z l o => (inj _ _).2 (by simpa using o)⟩
  have g2 : ∀ z, IsNondegenerateTheta Λ fun w => X (z - w) := fun z => ⟨d.comp (differentiable_id.const_sub z), fun _ => n _, fun w l o => (inj _ _).2 (by simpa using o)⟩
  refine (extend_conjugate_relation_from_dense cl d n inj hD (g2 z) (g2 z') (fun w o => ?_) w).2 w' hw
  obtain ⟨w', -, hw, -⟩ := h w o w o
  refine ⟨w', hw, (extend_conjugate_relation_from_dense cl d n inj hD (g1 w) (g1 w') (fun z o' => ?_) z).2 z' hz⟩
  obtain ⟨z', w'', a, b, c⟩ := h z o' w o
  exact ⟨z', a, c.right ((inj _ _).2 (by simpa using (inj _ _).1 (IsConjugateProportional.exists_smul_of_common_nonzero_source (n w) hw b)))⟩

end CanonicalHeights2.P.ComplexUniformization2
