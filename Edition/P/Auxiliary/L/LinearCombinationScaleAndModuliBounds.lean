/- Reading edition
Derives asymptotic budget limits, box-law distributions, and modular equidistribution
bounds for integer-scaled linear combinations of random variables, and constructs
compatible group action sets for pairwise coprime block moduli.
-/

module

public import P.Auxiliary.B.BoxLawShiftsAndModularEquidistribution
import P.Auxiliary.A.AsymptoticBoxTransformations
import P.Auxiliary.U.UniformResiduesAndCoordinateStabilizers

@[expose] public section

open Filter Topology Asymptotics MeasureTheory
open scoped NNReal BigOperators

namespace AuxiliaryTheory.EffectiveMixedShimuraModelForm

namespace GrowthScale
open ModularEquidistribution BoxDistributions
variable {R : GrowthScale} {κ τ : Type} [Fintype κ] [Fintype τ]
structure AdmissiblePathPair (R : GrowthScale) (X Y : κ → IntegerProcess) (W : τ → IntegerProcess) (x y : ℕ →
    ℝ) (w : τ → ℕ → ℝ) (u : ℕ → ℕ) : Prop where
  hCoordFamily : R.JointBoxLaw (Sum.elim X (Sum.elim Y W)) (Sum.elim (fun _ => x) (Sum.elim (fun _ => y) w))
  eventually_eq_add_log : ∀ᶠ i in (R.U : Filter ℕ), x i = y i + 2 * Real.log (R.J i)
  eventually_log_bound : ∀ᶠ i in (R.U : Filter ℕ), 2 ≤ u i ∧ Real.log (u i) + Real.log (R.J i) ≤ y i
  depth : 0 < R.budget fun i => Real.log (u i)
  yBound3 : R.AdmissibleLogWidth y
  size : R.AdmissibleLogWidth fun i => x i + Real.log (u i)
variable {X Y : κ → IntegerProcess} {W : τ → IntegerProcess} {x y w u}

private theorem AdmissiblePathPair.tendsto_log_u_div_J (h : R.AdmissiblePathPair X Y W x y w u) : Tendsto (fun i =>
    Real.log (u i) / R.J i)
    (R.U : Filter ℕ) (𝓝 (R.budget fun i => Real.log (u i))) := by
  obtain ⟨c, -, hc⟩ := h.yBound3.2
  refine (ExpBounded.tendsto_log_div ⟨c, ?_⟩).1
  filter_upwards [hc, h.eventually_log_bound, eventually_one_le_log_J] with i hc hu hIndexJ
  have hu0 : (0 : ℝ) < u i := by exact_mod_cast hu.1.trans_lt' two_pos
  rw [Int.cast_natCast, Nat.abs_cast, ← Real.log_le_iff_le_exp hu0]
  linarith [hu.2]

private theorem AdmissiblePathPair.tendsto_x_div_J (h : R.AdmissiblePathPair X Y W x y w u) :
    Tendsto (fun i => x i / R.J i) (R.U : Filter ℕ) (𝓝 (R.budget y)) := by
  have := h.yBound3.tendsto_pairing.add (tendsto_log_J_div_J.const_mul 2)
  rw [mul_zero, add_zero] at this
  refine this.congr' (h.eventually_eq_add_log.mono fun i hi => ?_)
  simp only [hi, add_div, mul_div_assoc]

private theorem AdmissiblePathPair.tendsto_add_log_u_div_J (h : R.AdmissiblePathPair X Y W x y w u) {z : ℕ → ℝ} {t : ℝ}
    (hz : Tendsto (fun i => z i / R.J i) (R.U : Filter ℕ) (𝓝 t)) :
    Tendsto (fun i => (z i + Real.log (u i)) / R.J i) (R.U : Filter ℕ) (𝓝 (t + R.budget fun i => Real.log (u i))) := by
  simpa only [add_div] using hz.add h.tendsto_log_u_div_J

private theorem AdmissiblePathPair.tendsto_sub_log_u_div_J (h : R.AdmissiblePathPair X Y W x y w u) {z : ℕ → ℝ} {t : ℝ}
    (hz : Tendsto (fun i => z i / R.J i) (R.U : Filter ℕ) (𝓝 t)) :
    Tendsto (fun i => (z i - Real.log (u i)) / R.J i) (R.U : Filter ℕ) (𝓝 (t - R.budget fun i => Real.log (u i))) := by
  simpa only [sub_div] using hz.sub h.tendsto_log_u_div_J

private theorem AdmissiblePathPair.eventually_exp_y_bounds (h : R.AdmissiblePathPair X Y W x y w u) : ∀ᶠ i in (R.U : Filter ℕ), 1 ≤ u i ∧
    R.J i * u i ≤ Real.exp (y i) ∧ R.J i * ((1 : ℕ) * Real.exp (y i)) ≤ u i * Real.exp (x i) := by
  filter_upwards [h.eventually_eq_add_log, h.eventually_log_bound, eventually_one_le_log_J, eventually_J_pos] with i hx hu hl hIndexJ
  have hu0 : (0 : ℝ) < u i := by exact_mod_cast hu.1.trans_lt' two_pos
  have hlu := Real.log_natCast_nonneg (u i)
  rw [Nat.cast_one, one_mul, ← Real.exp_log hu0, ← Real.exp_log hIndexJ, ← Real.exp_add, ← Real.exp_add, ← Real.exp_add,
    Real.exp_le_exp, Real.exp_le_exp]
  exact ⟨by omega, by linarith [hu.2], by linarith⟩

private theorem AdmissiblePathPair.eventually_exp_x_bounds (h : R.AdmissiblePathPair X Y W x y w u) : ∀ᶠ i in (R.U : Filter ℕ), 1 ≤ u i ∧
    R.J i * u i ≤ Real.exp (x i) ∧ R.J i * ((1 : ℕ) * Real.exp (x i)) ≤ u i * Real.exp (y i) := by
  have h3 := tendsto_log_J_div_J (R := R).const_mul 3
  rw [mul_zero] at h3
  filter_upwards [h.eventually_eq_add_log, h.eventually_log_bound, eventually_one_le_log_J, eventually_J_pos,
      h3.eventually_lt h.tendsto_log_u_div_J h.depth]
    with i hx hu hl hIndexJ hd
  have hu0 : (0 : ℝ) < u i := by exact_mod_cast hu.1.trans_lt' two_pos
  rw [← mul_div_assoc, div_lt_div_iff_of_pos_right hIndexJ] at hd
  rw [Nat.cast_one, one_mul, ← Real.exp_log hu0, ← Real.exp_log hIndexJ, ← Real.exp_add, ← Real.exp_add, ← Real.exp_add,
    Real.exp_le_exp, Real.exp_le_exp]
  exact ⟨by omega, by linarith [hu.2], by linarith⟩

private theorem AdmissiblePathPair.y_add_log_u_admissible (h : R.AdmissiblePathPair X Y W x y w u) :
    R.AdmissibleLogWidth fun i => y i + Real.log (u i) := by
  obtain ⟨c, hc, hx⟩ := h.size.2
  refine ⟨?_, c, hc, ?_⟩
  · filter_upwards [h.yBound3.1] with i hi using hi.trans (le_add_of_nonneg_right (Real.log_natCast_nonneg _))
  · filter_upwards [hx, h.eventually_eq_add_log, eventually_one_le_log_J] with i h₁ h₂ h₃
    linarith

private theorem constantLift_one_smul (Z : IntegerProcess) : constantLift (fun _ => 1) • Z = Z := by
  funext i ω
  simp

theorem AdmissiblePathPair.box_law_add_smul_right (h : R.AdmissiblePathPair X Y W x y w u) (k : κ) :
    R.BoxLaw (X k + constantLift u • Y k) fun i => y i + Real.log (u i) := by
  have := box_of_coprime_linear_form h.hCoordFamily (α := .inr (.inl k)) (γ := .inl k) (by simp) (a := fun _ => 1)
    (Eventually.of_forall fun i => Nat.coprime_one_left (u i)) h.eventually_exp_x_bounds h.y_add_log_u_admissible
  rwa [constantLift_one_smul, add_comm] at this
theorem AdmissiblePathPair.box_law_smul_left_add (h : R.AdmissiblePathPair X Y W x y w u) (k : κ) :
    R.BoxLaw (constantLift u • X k + Y k) fun i => x i + Real.log (u i) := by
  have := box_of_coprime_linear_form h.hCoordFamily (α := .inl k) (γ := .inr (.inl k)) (by simp) (a := fun _ => 1)
    (Eventually.of_forall fun i => Nat.coprime_one_left (u i)) h.eventually_exp_y_bounds h.size
  rwa [constantLift_one_smul] at this
theorem AdmissiblePathPair.budget_relations (h : R.AdmissiblePathPair X Y W x y w u) : R.budget (fun i =>
    Real.log (u i)) ≤ R.budget y ∧ R.budget x = R.budget y ∧
    R.budget (fun i => x i + Real.log (u i)) = R.budget y + R.budget (fun i => Real.log (u i)) ∧
    R.budget (fun i => y i + Real.log (u i)) = R.budget y + R.budget fun i => Real.log (u i) := by
  refine ⟨le_of_tendsto_of_tendsto h.tendsto_log_u_div_J h.yBound3.tendsto_pairing ?_, ultralimit_eq_of_tendsto h.tendsto_x_div_J,
    ultralimit_eq_of_tendsto (h.tendsto_add_log_u_div_J h.tendsto_x_div_J), ultralimit_eq_of_tendsto
        (h.tendsto_add_log_u_div_J h.yBound3.tendsto_pairing)⟩
  filter_upwards [h.eventually_log_bound, eventually_one_le_log_J, eventually_J_pos] with i hu hl hIndexJ
  exact div_le_div_of_nonneg_right (by linarith [hu.2]) hIndexJ.le
theorem AdmissiblePathPair.mod_equidist_add_smul_right (h : R.AdmissiblePathPair X Y W x y w u) :
    R.UniformResiduesBelowDepth (Sum.elim (fun k => X k + constantLift u • Y k) (Sum.elim Y W))
      (Sum.elim (fun _ => R.budget y + R.budget fun i => Real.log (u i))
        (Sum.elim (fun _ => R.budget y - R.budget fun i => Real.log (u i)) fun β => R.budget (w β))) := by
  have hswap : R.JointBoxLaw (Sum.elim Y (Sum.elim X W)) (Sum.elim (fun _ => y) (Sum.elim (fun _ => x) w)) := by
    let e : κ ⊕ κ ⊕ τ → κ ⊕ κ ⊕ τ := Sum.elim (fun k => .inr (.inl k)) (Sum.elim .inl fun β => .inr (.inr β))
    have he : Function.Involutive e := by rintro (k | k | β) <;> rfl
    convert h.hCoordFamily.comp ⟨e, he.injective⟩ using 1 <;> funext s <;> rcases s with k | k | β <;> rfl
  simpa only [add_comm (X _)] using
    paired_linear_form_mod_estimate hswap h.eventually_exp_x_bounds (h.tendsto_add_log_u_div_J h.yBound3.tendsto_pairing)
        (h.tendsto_sub_log_u_div_J h.tendsto_x_div_J)
theorem AdmissiblePathPair.mod_equidist_smul_left_add (h : R.AdmissiblePathPair X Y W x y w u) :
    R.UniformResiduesBelowDepth (Sum.elim (fun k => constantLift u • X k + Y k) (Sum.elim X W))
      (Sum.elim (fun _ => R.budget y + R.budget fun i => Real.log (u i))
        (Sum.elim (fun _ => R.budget y - R.budget fun i => Real.log (u i)) fun β => R.budget (w β))) :=
  paired_linear_form_mod_estimate h.hCoordFamily h.eventually_exp_y_bounds (h.tendsto_add_log_u_div_J h.tendsto_x_div_J)
      (h.tendsto_sub_log_u_div_J h.yBound3.tendsto_pairing)
theorem exists_coprime_block_actions {σ ι : Type} [Fintype σ] [DecidableEq κ] [DecidableEq ι] {Z : σ →
    IntegerProcess} (l : ∀ α i, Loc (Z α i))
    (matrixBlock : σ → ι) (c : κ → ι) (Q : κ → ℕ → ℕ) (hQ : ∀ᶠ i in (R.U : Filter ℕ), (∀ b, 2 ≤ Q b i) ∧
      Pairwise fun b b' => Nat.Coprime (Q b i) (Q b' i))
    (hu : R.UniformResidues Z fun α i => ∏ b with c b = matrixBlock α, Q b i) :
    ∃ H : κ → Set ProjectiveVarieties2, DisjointCoordinateStabilizers H ∧ ∀ b, ∀ g ∈ H b, ∀ α, matrixBlock α =
        c b → R.CompatibleOrder (Q b) (Z α) (g • Z α) := by
  obtain ⟨idx⟩ := nonempty_embedding_nat (κ × σ)
  let I : κ → ℕ → Finset CoordSlot := fun b i => Finset.univ.image fun α => PrimeCoordinates.digitIndex (Q b i) (idx (b, α))
  choose! g hg using fun i (hi : (∀ b, 2 ≤ Q b i) ∧ Pairwise fun b b' => Nat.Coprime (Q b i) (Q b' i)) =>
    local_model_log_estimate matrixBlock c (fun α => l α i) hi.1 hi.2 idx
  refine ⟨_, ⟨g, I, fun i b b' hb => ?_, fun _ => rfl⟩, fun b h hh α hα => ?_⟩
  · refine Finset.disjoint_left.2 fun m hm hm' => ?_
    obtain ⟨α, -, rfl⟩ := Finset.mem_image.1 hm
    obtain ⟨α', -, e⟩ := Finset.mem_image.1 hm'
    exact hb (congrArg Prod.fst (idx.injective (congrArg Prod.snd e))).symm
  · refine (IsInverseScaleError.const_mul2 hu 2).mono' (Eventually.of_forall fun _ => measureReal_nonneg) (hQ.mono fun i hi => ?_)
    exact hg i hi b α hα (h i) fun ω => hh i ω _ (Finset.mem_image_of_mem _ (Finset.mem_univ α))
end GrowthScale

end AuxiliaryTheory.EffectiveMixedShimuraModelForm
