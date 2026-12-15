/- Reading edition
Extends weights by zero, computes Gram products of disjoint auxiliary copies, and
constructs intermediate scales satisfying the separation conditions for coordinate
updates.
-/

module

public import P.Auxiliary.C.ConeInvarianceUnderSeparatedShears

@[expose] public section

open Filter Topology Asymptotics MeasureTheory
open scoped NNReal BigOperators

namespace AuxiliaryTheory.EffectiveMixedShimuraModelForm.Interlacing
open Function (update update_of_ne)

variable {R : GrowthScale} {σ : Type} [Fintype σ] {m : ℕ}

def ext {n : ℕ} (m : ℕ) (a : σ × Fin n → ℝ≥0) (p : (σ ⊕ Fin m × Fin 2) × Fin n) : ℝ≥0 :=
  Sum.elim (fun β => a (β, p.2)) 0 p.1

def copyFiltration {n : ℕ} (σ : Type) (y : Fin 2 → Fin n → ℝ≥0) (l : Fin m) (p : (σ ⊕ Fin m × Fin 2) × Fin n) : ℝ≥0 :=
  Sum.elim 0 (fun k => if k.1 = l then y k.2 p.2 else 0) p.1

variable (W : HeightModel R) {V : σ ⊕ Fin m × Fin 2 → IntegerProcess}

theorem K_ext_eq_restrict (h : HeightModel.StructuralData R V) (a : σ × Fin R.n → ℝ≥0) : W.K V (ext m a) = W.K (V ∘ Sum.inl) a :=
  W.combination_comp_embedding V Function.Embedding.inl _ h.1 h.2 (by rintro ⟨β | k, j⟩ hp <;> simp_all [ext])

theorem gram_K_copy_filtration (h : HeightModel.StructuralData R V) (y : Fin 2 → Fin R.n → ℝ≥0) (l l' : Fin m) :
    pairing2 (W.K V (copyFiltration σ y l)) (W.K V (copyFiltration σ y l')) = if l = l' then
      ∑ b, ∑ j : Fin R.n, ∑ j' : Fin R.n, (y b j : ℝ) * y b j' * ((min (j : ℕ) j' + 1) * W.κ) else 0 := by
  rw [W.gram_combination_eq_sum h, Fintype.sum_sum_type, Fintype.sum_prod_type, Finset.sum_eq_single l
      (fun k _ hk => by simp [copyFiltration, hk])
    (by simp)]
  by_cases e : l = l' <;> simp [copyFiltration, e]

theorem K_copy_filtration_update_inl [DecidableEq σ] {α : σ} {Z : IntegerProcess} (h : HeightModel.StructuralData R V)
    (h' : HeightModel.StructuralData R (update V (.inl α) Z))
    (y : Fin 2 → Fin R.n → ℝ≥0) (l : Fin m) : W.K (update V (.inl α) Z) (copyFiltration σ y l) = W.K V (copyFiltration σ y l) :=
  W.combination_congr_on_support h' h _ (by
    rintro (β | k) ⟨j, hj⟩
    exacts [absurd rfl hj, update_of_ne Sum.inr_ne_inl _ _])

noncomputable def intermediatePairScales (R : GrowthScale) (w' : ℕ → ℝ) : Fin 2 → ℕ → ℝ :=
  ![fun i => w' i + 3 * Real.log (R.J i), fun i => w' i + Real.log (R.J i)]

theorem intermediate_pair_scale_admissible {u : ℕ → ℕ} {w w' : ℕ → ℝ} (hw : R.AdmissibleLogWidth w) (hw' : R.AdmissibleLogWidth w')
    (h2 : ∀ᶠ i in (R.U : Filter ℕ), w' i + Real.log (u i) + 5 * Real.log (R.J i) ≤ w i) (b : Fin 2) :
    R.AdmissibleLogWidth (intermediatePairScales R w' b) := by
  refine scale_of_eventually_between hw' hw ?_
  filter_upwards [h2, eventually_log_J_nonneg] with i h₁ h₂
  have h₃ := Real.log_natCast_nonneg (u i)
  fin_cases b <;> simp only [intermediatePairScales, Fin.zero_eta, Fin.mk_one, Matrix.cons_val_zero, Matrix.cons_val_one] <;>
    constructor <;> linarith

omit [Fintype σ] in
theorem separation_of_intermediate_pair {u : ℕ → ℕ} {z : σ → ℕ → ℝ} {α γ : σ} (hNonzero : α ≠ γ)
    (h1 : ∀ᶠ i in (R.U : Filter ℕ), Real.log (u i) + Real.log (R.J i) ≤ z γ i)
    (h2 : ∀ᶠ i in (R.U : Filter ℕ), z γ i + Real.log (u i) + 5 * Real.log (R.J i) ≤ z α i) (l : Fin m) :
    TranscendenceBasisAlgSize R u (Sum.elim z fun k : Fin m × Fin 2 => intermediatePairScales R (z γ) k.2)
        (.inl α) (.inr (l, 0)) (.inr (l, 1))
      (.inl γ) where
  alpha_ne_p := Sum.inl_ne_inr
  alpha_ne_q := Sum.inl_ne_inr
  alpha_ne_gamma := Sum.inl_injective.ne hNonzero
  p_ne_q := by simp
  q_ne_gamma := Sum.inr_ne_inl
  pair := by
    filter_upwards [h1, eventually_log_J_nonneg] with i h₁ h₂
    change z γ i + 3 * Real.log (R.J i) = z γ i + Real.log (R.J i) + 2 * Real.log (R.J i) ∧
      Real.log (u i) + Real.log (R.J i) ≤ z γ i + Real.log (R.J i)
    constructor <;> linarith
  top := by
    filter_upwards [h2, eventually_log_J_nonneg] with i h₁ h₂
    change z γ i + 3 * Real.log (R.J i) + Real.log (u i) + Real.log (R.J i) ≤ z α i
    linarith
  low := Eventually.of_forall fun _ => le_rfl

end AuxiliaryTheory.EffectiveMixedShimuraModelForm.Interlacing
