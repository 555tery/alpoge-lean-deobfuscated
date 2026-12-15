/- Reading edition
Shows that pointwise value domination yields eventual restriction of tensor powers with
subexponential overhead, and extends a valuation to a disjoint sum bounded by a weighted
mixture of pulled-back valuations.
-/

module

public import P.Auxiliary.T.TensorValuationDistanceInequalities
import P.Auxiliary.S.SubexponentialDiagonalRestriction
import P.Auxiliary.F.FirstMomentTensorValuationExtensions

@[expose] public section

open Finset Filter Topology

namespace AuxiliaryTheory

variable {V V' : Type} {X Y Z : V → Type} [Fintype V] [DecidableEq V] [∀ v, Fintype (X v)] [∀ v, Fintype (Y v)]
  [∀ v, Fintype (Z v)]

theorem RatRestricts.eventually_restricts_tensorPow [Nonempty V] {S : (∀ v, X v) → ℚ} {T : (∀ v, Y v) → ℚ} (h0 : T ≠ 0)
    (h : ∀ F : TensorValuation V, F.val (mkLabeled S id) ≤ F.val (mkLabeled T id)) {η : ℝ} (hη : 0 < η) :
    ∀ᶠ n : ℕ in atTop, ∃ J : ℕ, (J : ℝ) ≤ Real.exp (η * n) ∧
      RatRestricts (scale2 n S) (tensor2 (diagonalIndicator (A := Fin J) univ) (scale2 n T)) :=
  TensorValuationExtension.eventually_restricts_exp_bound h0 h hη

namespace TensorValuation
variable {P : Type} (F : TensorValuation P)

theorem exists_mixture_extension {Z Ω : Type} [Fintype Ω] (w : Ω → ℝ) (hw : ∀ ω, 0 ≤ w ω) (hw1 : ∑ ω, w ω = 1) (σ : Ω → Z → P) :
    ∃ G : TensorValuation (P ⊕ Z), G.comap2 Sum.inl = F ∧
      ∀ x : LabeledTensor (P ⊕ Z), G.val x ≤ ∑ ω, w ω * (F.comap2 (Sum.elim id (σ ω))).val x := by
  rcases isEmpty_or_nonempty P with hP | hP
  exacts [TensorValuationExtension.exists_firstMoment_extension_empty F σ hw1,
      TensorValuationExtension.exists_firstMoment_extension_nonempty F σ hw hw1]

theorem isBetweenAt_of_affine (T : (∀ v, X v) → ℚ) (y y' m : V → P) {r : ℝ} (hr : r ∈ Set.Icc (0 : ℝ) 1)
    (h : ∀ v, F.d (y v) (m v) = r * F.d (y v) (y' v) ∧ F.d (m v) (y' v) = (1 - r) * F.d (y v) (y' v)) :
    F.val (mkLabeled T m) ≤ (1 - r) * F.val (mkLabeled T y) + r * F.val (mkLabeled T y') := by
  obtain ⟨G, hG, hle⟩ := F.exists_mixture_extension (Z := V) (fun b : Bool => cond b r (1 - r))
    (fun b => by cases b <;> simp [hr.1, hr.2]) (by simp) fun b => cond b y' y
  have hInlDistEq : ∀ p q, G.d (.inl p) (.inl q) = F.d p q := fun p q => by rw [← hG, comap_d]
  have hd : ∀ a b, G.d a b ≤ r * F.d (Sum.elim id y' a) (Sum.elim id y' b) +
      (1 - r) * F.d (Sum.elim id y a) (Sum.elim id y b) := fun a b => by
    have := div_le_div_of_nonneg_right (hle (mkLabeled (diagonalIndicator (A := Bool) univ) ![a, b])) (Real.log_nonneg one_le_two)
    rw [Fintype.sum_bool, add_div, mul_div_assoc, mul_div_assoc] at this
    rw [← F.comap_d, ← F.comap_d]
    exact this
  have hz : ∀ v, G.d (.inr v) (.inl (m v)) = 0 := fun v => by
    have h₁ : G.d (.inl (y v)) (.inr v) ≤ r * F.d (y v) (y' v) := by simpa [F.d_self] using hd (.inl (y v)) (.inr v)
    have h₂ : G.d (.inr v) (.inl (y' v)) ≤ (1 - r) * F.d (y v) (y' v) := by
      simpa [F.d_self] using hd (.inr v) (.inl (y' v))
    have hTriangleViaInr := G.d_triangle (.inl (y v)) (.inr v) (.inl (y' v))
    rw [hInlDistEq] at hTriangleViaInr
    have cn := G.dist_sq_le_of_segment (x := .inl (y v)) (v := .inl (y' v)) (c := .inr v) hr (by rw [hInlDistEq]; linarith)
      (by rw [hInlDistEq]; linarith) (.inl (m v))
    rw [hInlDistEq, hInlDistEq, hInlDistEq, (h v).1, F.d_comm (y' v), (h v).2] at cn
    exact pow_eq_zero_iff two_ne_zero |>.1 (le_antisymm (by linarith) (sq_nonneg _))
  have hInrComparison := G.val_le_move_all T Sum.inr (Sum.inl ∘ m) (fun _ => univ) fun _ _ _ => mem_univ _
  have hBoolSumLe := hle (mkLabeled T Sum.inr)
  rw [Fintype.sum_bool] at hBoolSumLe
  simp only [Function.comp, hz, mul_zero, sum_const_zero, add_zero] at hInrComparison
  calc F.val (mkLabeled T m) = G.val (mkLabeled T (Sum.inl ∘ m)) := by rw [← hG]; rfl
    _ ≤ G.val (mkLabeled T Sum.inr) := hInrComparison
    _ ≤ r * F.val (mkLabeled T y') + (1 - r) * F.val (mkLabeled T y) := hBoolSumLe
    _ = _ := add_comm ..

end TensorValuation

end AuxiliaryTheory
