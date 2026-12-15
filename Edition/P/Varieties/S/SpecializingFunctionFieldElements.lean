/- Reading edition
Transfers polynomial identities in a function field to complex points via algebra
homomorphisms, so elements become ratios of evaluations on the hypersurface where a
discriminant is nonzero.
-/

import Mathlib

noncomputable section

open MvPolynomial

namespace ProjectiveVarieties2.GeometricBaseChangeProof
variable {E : Type} [Field E] [Algebra ℂ E] {p m : ℕ} {A : Subalgebra ℂ E}

theorem coe_aeval_subalgebra3 (y : Fin m → A) (P : MvPolynomial (Fin m) ℂ) : ((aeval y P : A) : E) = aeval (fun i => (y i : E)) P := comp_aeval_apply y A.val P

theorem exists_mvPolynomial_aeval_eq2 {y : Fin m → A} (h : A = Algebra.adjoin ℂ (Set.range fun i => (y i : E))) (a : A) : ∃ P : MvPolynomial (Fin m) ℂ, aeval y P = a := by
  have : (a : E) ∈ (aeval (R := ℂ) fun i => (y i : E)).range := by
    rw [← Algebra.adjoin_range_eq_range_aeval]
    exact h.le a.2
  obtain ⟨P, hP⟩ := this
  exact ⟨P, Subtype.ext ((coe_aeval_subalgebra3 y P).trans hP)⟩

theorem rescaleUnit (A : Subalgebra ℂ E) [IsFractionRing A E] (s : E) : ∃ a b : A, b ≠ 0 ∧ (a : E) = b * s := by
  obtain ⟨a, b, hb, rfl⟩ := IsFractionRing.div_surjective A s
  have hBNeZero2 := nonZeroDivisors.ne_zero hb
  exact ⟨a, b, hBNeZero2, (mul_div_cancel₀ _ fun h => hBNeZero2 (Subtype.ext h)).symm⟩

theorem survives [IsFractionRing A E] {y : Fin m → A} (h : A = Algebra.adjoin ℂ (Set.range fun i => (y i : E))) (s : E) :
    ∃ a b : MvPolynomial (Fin m) ℂ, aeval (fun i => (y i : E)) b ≠ 0 ∧ aeval (fun i => (y i : E)) a = aeval (fun i => (y i : E)) b * s := by
  obtain ⟨a, b, hBNeZero2, e⟩ := rescaleUnit A s
  obtain ⟨a, rfl⟩ := exists_mvPolynomial_aeval_eq2 h a
  obtain ⟨b, rfl⟩ := exists_mvPolynomial_aeval_eq2 h b
  exact ⟨a, b, fun z => hBNeZero2 (Subtype.ext ((coe_aeval_subalgebra3 y b).trans z)), by rwa [coe_aeval_subalgebra3, coe_aeval_subalgebra3] at e⟩

theorem transfer (τ : Fin p → A) {t : E} {a b : A} (e : (a : E) = b * t) (φ : A →ₐ[ℂ] ℂ) (hb : φ b ≠ 0) (S : Polynomial (MvPolynomial (Fin p) ℂ)) (x : A)
    (h : S.eval₂ (aeval fun i => (τ i : E) : _ →ₐ[ℂ] E).toRingHom t = x) : S.eval₂ (eval fun i => φ (τ i)) (φ a / φ b) = φ x := by
  obtain ⟨k, w, p, q⟩ : ∃ (k : ℕ) (w : A), (w : E) = b ^ k * S.eval₂ (aeval fun i => (τ i : E) : _ →ₐ[ℂ] E).toRingHom t ∧
      φ w = φ b ^ k * S.eval₂ (eval fun i => φ (τ i)) (φ a / φ b) := by
    clear h
    induction S using Polynomial.induction_on' with
    | add S S' u v =>
      obtain ⟨k, w, p, q⟩ := u
      obtain ⟨k', w', p', q'⟩ := v
      refine ⟨k + k', w * b ^ k' + w' * b ^ k, ?_, ?_⟩
      · push_cast
        rw [p, p', Polynomial.eval₂_add]
        ring
      · simp only [map_add, map_mul, map_pow, q, q', Polynomial.eval₂_add]
        ring
    | monomial n c =>
      refine ⟨n, aeval τ c * a ^ n, ?_, ?_⟩
      · rw [Subalgebra.coe_mul, Subalgebra.coe_pow, coe_aeval_subalgebra3, e, Polynomial.eval₂_monomial, mul_pow, mul_left_comm]
        rfl
      · rw [map_mul, map_pow, comp_aeval_apply, Polynomial.eval₂_monomial, mul_left_comm, ← mul_pow, mul_div_cancel₀ _ hb]
        rfl
  have : w = b ^ k * x := Subtype.ext (by rw [p, h]; simp)
  rw [this, map_mul, map_pow] at q
  exact (mul_left_cancel₀ (pow_ne_zero k hb) q).symm

theorem exists_algebraic_function_representation [IsFractionRing A E] {τ : Fin p → A} {y : Fin m → A} (gen : A = Algebra.adjoin ℂ (Set.range fun i => (y i : E))) {t : E} {Δ : MvPolynomial (Fin p) ℂ}
    {P : Polynomial (MvPolynomial (Fin p) ℂ)} {W : Set ((Fin p → ℂ) × ℂ)} (hW : ∀ q, q ∈ W ↔ P.eval₂ (eval q.1) q.2 = 0 ∧ eval q.1 Δ ≠ 0)
    (hDeltaNeZero3 : aeval (fun i => (τ i : E)) Δ ≠ 0) (P0 : P.eval₂ (aeval fun i => (τ i : E) : _ →ₐ[ℂ] E).toRingHom t = 0) {R : Subalgebra ℂ E} (h : A ≤ R)
    (ev : (Fin p → ℂ) × ℂ → R →ₐ[ℂ] ℂ) (hEvalMem15 : ∀ S : Polynomial (MvPolynomial (Fin p) ℂ), ∃ hS : S.eval₂ (aeval fun i => (τ i : E) : _ →ₐ[ℂ] E).toRingHom t ∈ R,
      ∀ q ∈ W, ev q ⟨_, hS⟩ = S.eval₂ (eval q.1) q.2) (S : Fin m → Polynomial (MvPolynomial (Fin p) ℂ))
    (hS : ∀ i, (S i).eval₂ (aeval fun i => (τ i : E) : _ →ₐ[ℂ] E).toRingHom t = aeval (fun i => (τ i : E)) Δ * y i) {g₀ : A} (hGNeZero5 : g₀ ≠ 0) (gi : (g₀ : E)⁻¹ ∈ R) :
    ∃ e : (Fin p → ℂ) × ℂ → A →ₐ[ℂ] ℂ, (∀ q a, e q a = ev q (Subalgebra.inclusion h a)) ∧
      (∀ q ∈ W, e q g₀ ≠ 0 ∧ (∀ i, e q (τ i) = q.1 i) ∧ ∀ i, e q (y i) * eval q.1 Δ = (S i).eval₂ (eval q.1) q.2) ∧
      (∃ g₁ : A, g₁ ≠ 0 ∧ ∀ φ : A →ₐ[ℂ] ℂ, φ g₁ ≠ 0 → ∃ q ∈ W, e q = φ) ∧ ∀ T : Polynomial (MvPolynomial (Fin p) ℂ), ∃ f g : A, g ≠ 0 ∧
        (∀ q ∈ W, e q f = e q g * T.eval₂ (eval q.1) q.2) ∧ (f = 0 → ∀ q ∈ W, T.eval₂ (eval q.1) q.2 = 0) := by
  obtain ⟨e, he⟩ : ∃ e : (Fin p → ℂ) × ℂ → A →ₐ[ℂ] ℂ, ∀ q a, e q a = ev q (Subalgebra.inclusion h a) := ⟨fun q => (ev q).comp (Subalgebra.inclusion h), fun _ _ => rfl⟩
  have key : ∀ (T : Polynomial (MvPolynomial (Fin p) ℂ)) (x : A), T.eval₂ (aeval fun i => (τ i : E) : _ →ₐ[ℂ] E).toRingHom t = x → ∀ q ∈ W,
      e q x = T.eval₂ (eval q.1) q.2 := fun T x a q hq => by
    obtain ⟨b, c⟩ := hEvalMem15 T
    rw [he, ← c q hq]
    exact congrArg (ev q) (Subtype.ext a.symm)
  have k1_2 : ∀ q ∈ W, ∀ i, e q (τ i) = q.1 i := fun q hq i => by simpa using key (Polynomial.C (X i)) (τ i) (by simp) q hq
  have hS' : ∀ i, (S i).eval₂ (aeval fun i => (τ i : E) : _ →ₐ[ℂ] E).toRingHom t = (y i * aeval τ Δ : A) := fun i => by
    rw [hS, Subalgebra.coe_mul, coe_aeval_subalgebra3, mul_comm]
  have dl : ∀ φ : A →ₐ[ℂ] ℂ, φ (aeval τ Δ) = eval (fun i => φ (τ i)) Δ := fun φ => comp_aeval_apply τ φ Δ
  have k2 : ∀ q ∈ W, ∀ i, e q (y i) * eval q.1 Δ = (S i).eval₂ (eval q.1) q.2 := fun q hq i => by
    rw [← key _ _ (hS' i) q hq, map_mul, dl, funext (k1_2 q hq)]
  refine ⟨e, he, fun q hq => ⟨?_, k1_2 q hq, k2 q hq⟩, ?_, fun T => ?_⟩
  · have : Subalgebra.inclusion h g₀ * ⟨_, gi⟩ = 1 := Subtype.ext (mul_inv_cancel₀ fun z => hGNeZero5 (Subtype.ext z))
    rw [he]
    exact left_ne_zero_of_mul_eq_one (by rw [← map_mul, this, map_one])
  · obtain ⟨a, b, hBNeZero2, exists_fourth_roots⟩ := rescaleUnit A t
    refine ⟨b * aeval τ Δ, mul_ne_zero hBNeZero2 fun z => hDeltaNeZero3 (by rw [← coe_aeval_subalgebra3, z]; rfl), fun φ hφ => ?_⟩
    rw [map_mul, mul_ne_zero_iff, dl] at hφ
    have hq := (hW (fun i => φ (τ i), φ a / φ b)).2 ⟨(transfer τ exists_fourth_roots φ hφ.1 P 0 P0).trans (map_zero φ), hφ.2⟩
    refine ⟨_, hq, AlgHom.ext fun x => ?_⟩
    obtain ⟨x, rfl⟩ := exists_mvPolynomial_aeval_eq2 gen x
    rw [comp_aeval_apply, comp_aeval_apply]
    congr 2
    funext i
    exact mul_right_cancel₀ hφ.2 ((k2 _ hq i).trans ((transfer τ exists_fourth_roots φ hφ.1 _ _ (hS' i)).trans (by rw [map_mul, dl])))
  · obtain ⟨b, c⟩ := hEvalMem15 T
    obtain ⟨f, g, hGNeZero5, fg⟩ := rescaleUnit A (T.eval₂ (aeval fun i => (τ i : E) : _ →ₐ[ℂ] E).toRingHom t)
    refine ⟨f, g, hGNeZero5, fun q hq => ?_, fun z q hq => ?_⟩
    · rw [he, he, ← c q hq, ← map_mul]
      exact congrArg (ev q) (Subtype.ext fg)
    · rw [z] at fg
      exact (key T 0 ((mul_eq_zero.1 fg.symm).resolve_left fun z => hGNeZero5 (Subtype.ext z)) q hq).symm.trans (map_zero _)

theorem norm_le_one_add_sum_sq (ξ : Fin p → ℂ) (j : Fin p) : ‖ξ j‖ ≤ 1 + ∑ i, ‖ξ i‖ ^ 2 := by
  have := Finset.single_le_sum (f := fun i => ‖ξ i‖ ^ 2) (fun i _ => sq_nonneg _) (Finset.mem_univ j)
  nlinarith [sq_nonneg (‖ξ j‖ - 1)]

end ProjectiveVarieties2.GeometricBaseChangeProof
