/- Reading edition
Rewrites rational spans of filtrations as integer column spans, deduces convergence of
dimensions from convergence of integral statistics, and shows these statistics are
invariant under dimension preserving maps.
-/

module

public import P.Auxiliary.I.IntegratedColumnDimensionCalculus

@[expose] public section

open MeasureTheory Filter Topology
noncomputable section
namespace AuxiliaryTheory.GaussianLimits
universe u

variable {ρ κ : Type} [Fintype ρ] [Fintype κ] {A : Type}

private theorem exists_integer_span_presentation (Z : A → Prop) (v : Matrix ρ κ ℚ) (a : κ → Option (A × ℝ)) :
    ∃ (v' : Matrix ρ κ ℤ) (a' : κ → Option ({a // ¬Z a} × ℝ)), ∀ (P : FiniteRankModel.{u} ℚ) (y : A → P.F),
      (∀ a, Z a → y a = 0) → SubmoduleModel.Sub.span_bounded_elements_eq_top v (fun k => (a k).elim ⊤ (indexedStep y)) =
        columnSpan v' fun k => (a' k).elim ⊤ (indexedStep fun a => y a.1) := by
  classical
  obtain ⟨w, hw⟩ := exists_int_matrix_combine.{u} v
  refine ⟨fun j k => if ∃ p ∈ a k, Z p.1 ∧ 0 < p.2 then 0 else w j k,
    fun k => (a k).bind fun p => if h : Z p.1 then none else some (⟨p.1, h⟩, p.2), fun P y hy => ?_⟩
  rw [hw, ← columnSpan_eq_span_cast]
  refine iSup_congr fun k => ?_
  beta_reduce
  rcases a k with _ | ⟨x, b⟩
  · simp
  by_cases hx : Z x
  · rcases le_or_gt b 0 with hb | hb
    · simp [hx, hb, hb.not_gt, indexedStep, hy x hx, Filtration2.zero_step]
    · simp only [hx, hb, hb.not_ge, indexedStep, hy x hx, Filtration2.zero_step, Option.elim_some, Option.mem_def,
        Option.some.injEq, exists_eq_left', and_self, ite_true, ite_false, Int.cast_zero, SubmoduleModel.Sub.mapVector,
        SubmoduleModel.Sub.map_bot2]
      exact (SubmoduleModel.Sub.map_zero2 _).symm
  · simp [hx, indexedStep]

theorem tendsto_dim_span_of_tendsto {I : Type*} (l : Filter I) (M : I → FiniteRankModel.{u} ℚ) (hM : ∀ i, (M i).mass2 = 1)
    (y : ∀ i, A → (M i).F) (N : FiniteRankModel.{u} ℚ) (hN : N.mass2 = 1) (z : A → N.F) (Z : A → Prop) {a₀ : A} (h₀ : Z a₀)
    (hy : ∀ i a, Z a → y i a = 0) (hz : ∀ a, Z a → z a = 0) (hInPolar : ∀ a, ¬Z a → ∀ b, (z a).extendedGroupLaw {b} = 0)
    (h : ∀ {ρ κ : Type} [Fintype ρ] [DecidableEq ρ] [Fintype κ] (v : Matrix ρ κ ℤ) (a : κ → A) (β : κ → ℝ),
      HasStandardBasisColumns v → Tendsto (fun i => integratedStepDimension v (fun k =>
          y i (a k)) β) l (𝓝 (integratedStepDimension v (fun k => z (a k)) β)))
    (v : Matrix ρ κ ℚ) (a : κ → Option (A × ℝ)) :
    Tendsto (fun i => FiniteRankModel.size2 (M := M i) (SubmoduleModel.Sub.span_bounded_elements_eq_top v fun k =>
        (a k).elim ⊤ (indexedStep (y i)))) l
      (𝓝 (FiniteRankModel.size2 (M := N) (SubmoduleModel.Sub.span_bounded_elements_eq_top v fun k => (a k).elim ⊤ (indexedStep z)))) := by
  obtain ⟨v', a', e⟩ := exists_integer_span_presentation.{u} Z v a
  rw [e N z hz]
  refine (tendsto_column_dim_of_integral_limits (A := {a // ¬Z a}) l M hM (fun i a => y i a.1) N hN (fun a => z a.1)
    (fun a => hInPolar a.1 a.2) (fun w c β hw => ?_) v' a').congr fun i => by rw [e (M i) (y i) (hy i)]
  have read : ∀ {P : FiniteRankModel.{u} ℚ} (x : A → P.F), x a₀ = 0 →
      (fun k => (c k).elim 0 fun a => x a.1) = fun k => x ((c k).elim a₀ Subtype.val) := fun x hx =>
    funext fun k => by cases c k <;> simp [hx]
  rw [read z (hz a₀ h₀)]
  exact (h w _ β hw).congr fun i => by rw [read (y i) (hy i a₀ h₀)]

theorem integral_stat_map_eq {K : Type} [Field K] {M N : FiniteRankModel.{u} K} {φ :
    M.toSubmoduleModel.Hom N.toSubmoduleModel} (hφ : FiniteRankModel.PreservesDim φ)
    (v : Matrix ρ κ ℤ) (y : κ → M.F) (β : κ → ℝ) :
    integratedStepDimension v (fun k => FiniteRankModel.mapFiltration φ (hφ Unit) (y k)) β = integratedStepDimension v y β := by
  refine integral_congr_ae (.of_forall fun b => ?_)
  simp only [normalizedStepDimension, columnSpan_eq_span_cast, SubmoduleModel.Sub.span_bounded_elements_eq_top,
      FiniteRankModel.isoTransfer_step, ← φ.app_vectorImage, ← φ.app_finset_sup, hφ ρ]

end AuxiliaryTheory.GaussianLimits
