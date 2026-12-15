/- Reading edition
Defines weighted tensor degenerations using local integer polynomials and proves
preservation under tensor powers, restricted pullbacks, renaming, and weight truncation.
-/

module

public import P.Auxiliary.W.WeightedValuationsFromFrequencyProfiles

@[expose] public section

open Finset
noncomputable section
namespace AuxiliaryTheory.PlanarValuation
variable {V : Type} {X Y Z : V → Type} [Fintype V] [DecidableEq V] [∀ v, Fintype (X v)] [∀ v, Fintype (Y v)]
  [∀ v, Fintype (Z v)]

set_option linter.unusedSectionVars false

def polynomialLocalApply (A : ∀ v, X v → Y v → Polynomial ℤ) (T : (∀ v, Y v) → ℚ) (x : ∀ v, X v) : Polynomial ℚ :=
  ∑ z : ∀ v, Y v, (∏ v, (A v (x v) (z v)).map (Int.castRingHom ℚ)) * Polynomial.C (T z)

theorem degeneration_iff_factorization {A : ∀ v, X v → Y v → Polynomial ℤ} {e : ℕ} {S : (∀ v, X v) → ℚ} {T : (∀ v, Y v) → ℚ} :
    IntDegeneratesWith A e S T ↔ ∀ x, ∃ q : Polynomial ℚ, polynomialLocalApply A T x = Polynomial.X ^ e * q ∧ q.coeff 0 = S x := by
  refine forall_congr' fun x => ⟨fun h => ?_, ?_⟩
  · obtain ⟨q, hq⟩ : Polynomial.X ^ e ∣ polynomialLocalApply A T x :=
      Polynomial.X_pow_dvd_iff.2 fun d hd => (h d hd.le).trans (ite_eq_right hd.ne)
    refine ⟨q, hq, ?_⟩
    have he : (polynomialLocalApply A T x).coeff e = S x := (h e le_rfl).trans (ite_eq_left rfl)
    rw [← he, hq, Polynomial.coeff_X_pow_mul']
    simp
  · rintro ⟨q, hq, h0⟩ i hi
    change (polynomialLocalApply A T x).coeff i = _
    rw [hq, Polynomial.coeff_X_pow_mul']
    rcases hi.eq_or_lt with rfl | hi
    · simpa using h0
    · rw [ite_eq_right hi.not_ge, ite_eq_right hi.ne]

theorem IntDegeneratesWith.of_polynomial_apply_eq {A : ∀ v, X v → Y v → Polynomial ℤ} {B : ∀ v, X v → Z v → Polynomial ℤ} {e : ℕ}
    {S : (∀ v, X v) → ℚ} {T : (∀ v, Y v) → ℚ} {U : (∀ v, Z v) → ℚ} (h : IntDegeneratesWith A e S T)
    (hB : ∀ x, polynomialLocalApply B U x = polynomialLocalApply A T x) : IntDegeneratesWith B e S U := by
  rw [degeneration_iff_factorization] at h ⊢
  simpa only [hB] using h

theorem IntDegeneratesWith.ne_zero_of_ne_zero {A : ∀ v, X v → Y v → Polynomial ℤ} {e : ℕ} {S : (∀ v, X v) → ℚ} {T : (∀ v, Y v) → ℚ}
    (h : IntDegeneratesWith A e S T) (h0 : S ≠ 0) : T ≠ 0 := by
  rintro rfl
  exact h0 (funext fun x => by simpa using (h x e le_rfl).symm)

theorem polynomial_local_apply_tensor_pow (A : ∀ v, X v → Y v → Polynomial ℤ) (T : (∀ v, Y v) → ℚ) (n : ℕ) (x : ∀ v, Fin n → X v) :
    polynomialLocalApply (fun v (a : Fin n → X v) (b : Fin n → Y v) => ∏ i, A v (a i) (b i)) (scale2 n T) x =
      ∏ i, polynomialLocalApply A T fun v => x v i := by
  simp only [polynomialLocalApply, Fintype.prod_sum]
  refine Fintype.sum_equiv (Equiv.piComm fun v (_ : Fin n) => Y v) _ _ fun z => ?_
  simp only [scale2, Polynomial.map_prod, map_prod, prod_mul_distrib]
  rw [prod_comm]
  rfl

theorem IntDegeneratesWith.scale2 {A : ∀ v, X v → Y v → Polynomial ℤ} {e : ℕ} {S : (∀ v, X v) → ℚ} {T : (∀ v, Y v) → ℚ}
    (h : IntDegeneratesWith A e S T) (n : ℕ) :
    IntDegeneratesWith (fun v (a : Fin n → X v) (b : Fin n → Y v) => ∏ i, A v (a i) (b i)) (e * n) (scale2 n S) (scale2 n T) := by
  rw [degeneration_iff_factorization] at h ⊢
  choose q hq h0 using h
  refine fun x => ⟨∏ i, q fun v => x v i, ?_, ?_⟩
  · simp only [polynomial_local_apply_tensor_pow, hq, prod_mul_distrib, prod_const, card_univ, Fintype.card_fin, pow_mul]
  · simp only [Polynomial.coeff_zero_prod, h0, AuxiliaryTheory.scale2]

def WeightedDegeneration (S : (∀ v, X v) → ℚ) (ws : (∀ v, X v) → ℝ) (T : (∀ v, Y v) → ℚ) (wt : (∀ v, Y v) → ℝ) : Prop :=
  ∃ (A : ∀ v, X v → Y v → Polynomial ℤ) (e : ℕ), IntDegeneratesWith A e S T ∧
    ∀ x z, T z ≠ 0 → (∀ v, A v (x v) (z v) ≠ 0) → ws x ≤ wt z

namespace WeightedDegeneration
variable {S : (∀ v, X v) → ℚ} {ws : (∀ v, X v) → ℝ} {T : (∀ v, Y v) → ℚ} {wt : (∀ v, Y v) → ℝ}

theorem of_local_vertex_factors (A : ∀ v, X v → Y v → ℤ) (h : ∀ x, S x = localApply (fun v a b => (A v a b : ℚ)) T x)
    (hw : ∀ x z, T z ≠ 0 → (∀ v, A v (x v) (z v) ≠ 0) → ws x ≤ wt z) : WeightedDegeneration S ws T wt := by
  refine ⟨fun v a b => Polynomial.C (A v a b), 0, degeneration_iff_factorization.2 fun x => ⟨Polynomial.C (S x), ?_, by simp⟩,
    fun x z hz hA => hw x z hz fun v => by simpa using hA v⟩
  simp [polynomialLocalApply, h x, localApply, map_sum, map_prod]

theorem refl2 (T : (∀ v, Y v) → ℚ) (wt : (∀ v, Y v) → ℝ) : WeightedDegeneration T wt T wt := by
  classical
  refine of_local_vertex_factors (fun _ a b => if a = b then 1 else 0) (fun x => ?_) fun x z _ hA => ?_
  · rw [localApply, sum_eq_single x (fun y _ hy => ?_) (by simp)]
    · simp
    · obtain ⟨v, hWitness⟩ := Function.ne_iff.1 hy
      rw [prod_eq_zero (mem_univ v) (by simp [hWitness.symm]), zero_mul]
  · rw [show x = z from funext fun v => by simpa using hA v]

theorem scale2 (h : WeightedDegeneration S ws T wt) (n : ℕ) :
    WeightedDegeneration (scale2 n S) (fun x => ∑ i, ws fun v => x v i) (scale2 n T) fun z => ∑ i, wt fun v => z v i := by
  obtain ⟨A, e, hA, hw⟩ := h
  exact ⟨_, _, hA.scale2 n, fun x z hz hx => sum_le_sum fun i _ =>
    hw _ _ (prod_ne_zero_iff.1 hz i (mem_univ i)) fun v => prod_ne_zero_iff.1 (hx v) i (mem_univ i)⟩

theorem comap2 (h : WeightedDegeneration S ws T wt) (f : ∀ v, Z v → X v) (p : ∀ v, Z v → Prop) {R : (∀ v, Z v) → ℚ} {wr : (∀ v, Z v) → ℝ}
    (hR : ∀ x, (∀ v, p v (x v)) → R x = S fun v => f v (x v)) (hSizePos2 : ∀ x, ¬(∀ v, p v (x v)) → R x = 0)
    (hr : ∀ x, (∀ v, p v (x v)) → wr x ≤ ws fun v => f v (x v)) : WeightedDegeneration R wr T wt := by
  classical
  obtain ⟨A, e, hA, hw⟩ := h
  refine ⟨fun v a b => if p v a then A v (f v a) b else 0, e, ?_, fun x z hz hx => ?_⟩
  · rw [degeneration_iff_factorization] at hA ⊢
    intro x
    by_cases hp : ∀ v, p v (x v)
    · simpa only [polynomialLocalApply, hp, ite_true, hR x hp] using hA fun v => f v (x v)
    · refine ⟨0, ?_, by simp [hSizePos2 x hp]⟩
      obtain ⟨v, hWitness⟩ := not_forall.1 hp
      rw [mul_zero]
      exact sum_eq_zero fun z _ => by rw [prod_eq_zero (mem_univ v) (by simp [hWitness]), zero_mul]
  · have hp : ∀ v, p v (x v) := fun v => by_contra fun hWitness => hx v (ite_eq_right hWitness)
    exact (hr x hp).trans (hw _ z hz fun v => by simpa only [hp, ite_true] using hx v)

theorem rename (h : WeightedDegeneration S ws T wt) (e : ∀ v, Z v ≃ Y v) {U : (∀ v, Z v) → ℚ} {realWeight : (∀ v, Z v) → ℝ}
    (hU : ∀ z, U z = T fun v => e v (z v)) (hu : ∀ z, (wt fun v => e v (z v)) ≤ realWeight z) :
        WeightedDegeneration S ws U realWeight := by
  obtain ⟨A, d, hA, hw⟩ := h
  refine ⟨fun v a b => A v a (e v b), d, hA.of_polynomial_apply_eq fun x => ?_, fun x z hz hx =>
    (hw x _ (hU z ▸ hz) hx).trans (hu z)⟩
  exact Fintype.sum_equiv (Equiv.piCongrRight e) _ _ fun z => by rw [hU]; rfl

theorem cut2 {w : ℝ} (h : WeightedDegeneration S (fun _ => w) T wt) {U : (∀ v, Y v) → ℚ} (hU : ∀ z, w ≤ wt z → U z = T z)
    (hZeroBelowWeight : ∀ z, wt z < w → U z = 0) : ∃ (A : ∀ v, X v → Y v → Polynomial ℤ) (e : ℕ), IntDegeneratesWith A e S U := by
  obtain ⟨A, e, hA, hw⟩ := h
  refine ⟨A, e, hA.of_polynomial_apply_eq fun x => sum_congr rfl fun z _ => ?_⟩
  rcases le_or_gt w (wt z) with hz | hz
  · rw [hU z hz]
  · by_cases hT : T z = 0
    · rw [hZeroBelowWeight z hz, hT]
    · obtain ⟨v, hWitness⟩ := not_forall.1 fun hx => (hw x z hT hx).not_gt hz
      rw [prod_eq_zero (mem_univ v) (by simp [not_not.1 hWitness]), zero_mul, zero_mul]

end WeightedDegeneration
end AuxiliaryTheory.PlanarValuation
