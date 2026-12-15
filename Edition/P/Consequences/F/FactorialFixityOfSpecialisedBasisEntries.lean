/- Reading edition
Transfers a rational matrix action to specialised spanning vectors and applies factorial
automorphism stability to fix every coordinate of a normalised basis.
-/

module
public import P.Consequences.U.UniformBoundsForArithmeticPointActions

@[expose] public section

noncomputable section
namespace ArithmeticResults.LogCotangent2.FramePeriodReduction

open Matrix

private theorem map_rat_matrix_mul_vec2 {S S' : Type} [CommRing S] [CommRing S'] [Algebra ℚ S] [Algebra ℚ S']
    {n : Type} [Fintype n] (f : S →+* S') (M : Matrix n n ℚ) (x : n → S) :
    (fun p => f ((M.map (algebraMap ℚ S) *ᵥ x) p)) = M.map (algebraMap ℚ S') *ᵥ fun p => f (x p) := by
  funext p
  have h : (M.map (algebraMap ℚ S)).map f = M.map (algebraMap ℚ S') := by
    ext a b
    exact RingHom.congr_fun (RingHom.ext_rat (f.comp (algebraMap ℚ S)) (algebraMap ℚ S')) (M a b)
  rw [RingHom.map_mulVec, h]
  rfl

private theorem specialised_basis_image_mem_matrix_span {E Ω N : Type} [Field E] [CharZero E] [Field Ω] [CharZero Ω] [Fintype N] [DecidableEq N] (σ : E ≃+* E)
    (s : Ω ≃+* Ω) (A : Matrix N N ℚ) (hA : IsUnit A) (V : Submodule Ω (N → Ω))
    (hV : ∀ v ∈ V, ∃ u ∈ V, (fun i => s (v i)) = (A.map (algebraMap ℚ Ω)).mulVec u) (R : Subalgebra ℚ Ω)
    (φ : R →ₐ[ℚ] E) {m : ℕ} (e : Fin m → N → Ω) (pivot7 : Fin m → N) (heMem7 : ∀ t, e t ∈ V)
    (hExpand26 : ∀ v ∈ V, v = ∑ t, v (pivot7 t) • e t)
    (heR : ∀ t i, e t i ∈ R) (hsMem4 : ∀ t i, s (e t i) ∈ R)
    (hShiftEq15 : ∀ t i, φ ⟨s (e t i), hsMem4 t i⟩ = σ (φ ⟨e t i, heR t i⟩)) (t : Fin m) :
    ∃ c : Fin m → E, (fun i => σ (φ ⟨e t i, heR t i⟩)) =
      A.map (algebraMap ℚ E) *ᵥ ∑ t', c t' • fun i => φ ⟨e t' i, heR t' i⟩ := by
  have hInv13 : (A⁻¹).map (algebraMap ℚ Ω) * A.map (algebraMap ℚ Ω) = 1 := by
    rw [← Matrix.map_mul, Matrix.nonsing_inv_mul _ ((Matrix.isUnit_iff_isUnit_det A).mp hA),
      Matrix.map_one _ (map_zero _) (map_one _)]
  obtain ⟨u, huV, hsu⟩ := hV (e t) (heMem7 t)
  have hu : u = (A⁻¹).map (algebraMap ℚ Ω) *ᵥ fun i => s (e t i) := by
    rw [hsu, Matrix.mulVec_mulVec, hInv13, Matrix.one_mulVec]
  set isJacobianMinor : N → R := (A⁻¹).map (algebraMap ℚ R) *ᵥ fun q => ⟨s (e t q), hsMem4 t q⟩
  have hUnitPow : ∀ p, (isJacobianMinor p : Ω) = u p := by
    intro p
    rw [hu]
    exact congrFun (map_rat_matrix_mul_vec2 (R.val : R →+* Ω) A⁻¹ fun q => ⟨s (e t q), hsMem4 t q⟩) p
  set xR : N → R := ∑ t', isJacobianMinor (pivot7 t') • fun i => (⟨e t' i, heR t' i⟩ : R) with hSumDef5
  have hx : (fun p => (R.val : R →+* Ω) (xR p)) = u := by
    rw [hExpand26 u huV]
    funext p
    simp only [hSumDef5, Finset.sum_apply, Pi.smul_apply, smul_eq_mul, map_sum, map_mul]
    exact Finset.sum_congr rfl fun x _ => by rw [← hUnitPow]; rfl
  have hsMulVec : ∀ i, (⟨s (e t i), hsMem4 t i⟩ : R) = (A.map (algebraMap ℚ R) *ᵥ xR) i := by
    intro i
    apply Subtype.ext
    have h := congrFun (map_rat_matrix_mul_vec2 (R.val : R →+* Ω) A xR) i
    rw [hx, ← hsu] at h
    exact h.symm
  refine ⟨fun t' => φ (isJacobianMinor (pivot7 t')), ?_⟩
  funext i
  rw [← hShiftEq15, hsMulVec i]
  have h := congrFun (map_rat_matrix_mul_vec2 (φ : R →+* E) A xR) i
  refine h.trans (congrArg (fun w => (A.map (algebraMap ℚ E) *ᵥ w) i) ?_)
  funext p
  simp only [hSumDef5, Finset.sum_apply, Pi.smul_apply, smul_eq_mul, map_sum, map_mul]
  rfl

theorem factorial_pow_fixes_specialised_basis {G : ℕ → ℕ} (hStability : FactorialAutomorphismStability G) {E Ω N : Type} [Field E] [CharZero E] [IsAlgClosed E]
    [Field Ω] [CharZero Ω] [Fintype N] [DecidableEq N] (σ : E ≃+* E) (hσ : ∀ a, ∃ j : ℕ, j ≠ 0 ∧ (σ ^ j) a = a)
    (s : Ω ≃+* Ω) (A : Matrix N N ℚ) (hA : IsUnit A) (V : Submodule Ω (N → Ω))
    (hV : ∀ v ∈ V, ∃ u ∈ V, (fun i => s (v i)) = (A.map (algebraMap ℚ Ω)).mulVec u) (R : Subalgebra ℚ Ω)
    (φ : R →ₐ[ℚ] E) {m : ℕ} (e : Fin m → N → Ω) (pivot7 : Fin m → N) (heMem7 : ∀ t, e t ∈ V)
    (hPivot : ∀ t t', e t (pivot7 t') = if t = t' then 1 else 0) (hExpand26 : ∀ v ∈ V, v = ∑ t, v (pivot7 t) • e t)
    (heR : ∀ t i, e t i ∈ R) (hsMem4 : ∀ t i, s (e t i) ∈ R)
    (hShiftEq15 : ∀ t i, φ ⟨s (e t i), hsMem4 t i⟩ = σ (φ ⟨e t i, heR t i⟩)) (t : Fin m) (i : N) :
    (σ ^ (G (Fintype.card N)).factorial) (φ ⟨e t i, heR t i⟩) = φ ⟨e t i, heR t i⟩ := by
  set f : Fin m → N → E := fun t i => φ ⟨e t i, heR t i⟩ with hfDef
  choose c hc using specialised_basis_image_mem_matrix_span σ s A hA V hV R φ e pivot7 heMem7 hExpand26 heR hsMem4 hShiftEq15
  have hT : ∀ v ∈ Submodule.span E (Set.range f), ∃ u ∈ Submodule.span E (Set.range f),
      (fun p => σ (v p)) = A.map (algebraMap ℚ E) *ᵥ u := by
    intro v hWitness
    obtain ⟨a, rfl⟩ := (Submodule.mem_span_range_iff_exists_fun E).mp hWitness
    refine ⟨∑ k, σ (a k) • ∑ l, c k l • f l, Submodule.sum_mem _ fun k _ => Submodule.smul_mem _ _
      (Submodule.sum_mem _ fun l _ => Submodule.smul_mem _ _ (Submodule.subset_span (Set.mem_range_self l))), ?_⟩
    rw [Matrix.mulVec_sum]
    funext p
    simp only [Matrix.mulVec_smul, ← hc, Finset.sum_apply, Pi.smul_apply, smul_eq_mul, map_sum, map_mul, hfDef]
  have hIndexJ := hStability E σ hσ N A hA _ hT (f t) (Submodule.subset_span (Set.mem_range_self t))
  obtain ⟨d, hd⟩ := (Submodule.mem_span_range_iff_exists_fun E).mp hIndexJ
  have hDualEval : ∀ k l, f k (pivot7 l) = if k = l then 1 else 0 := by
    intro k l
    have h : (⟨e k (pivot7 l), heR k (pivot7 l)⟩ : R) = if k = l then 1 else 0 := by
      apply Subtype.ext
      change e k (pivot7 l) = _
      rw [hPivot k l]
      split_ifs <;> rfl
    simp only [hfDef, h]
    split_ifs <;> simp
  have hdl : ∀ l, d l = if t = l then 1 else 0 := by
    intro l
    have h := congrFun hd (pivot7 l)
    simp only [Finset.sum_apply, Pi.smul_apply, smul_eq_mul, hDualEval, mul_ite, mul_one, mul_zero,
      Finset.sum_ite_eq', Finset.mem_univ, ite_true] at h
    rw [h]
    split_ifs <;> simp
  have h := congrFun hd i
  simp only [Finset.sum_apply, Pi.smul_apply, smul_eq_mul, hdl, ite_mul, one_mul, zero_mul,
    Finset.sum_ite_eq, Finset.mem_univ, ite_true] at h
  exact h.symm

end ArithmeticResults.LogCotangent2.FramePeriodReduction
