/- Reading edition
Studies norms realized as ultralimits of pair exponentials, proving uniqueness, scale and
height behavior, a lower bound under height scaling, and existence of a multiplicative
product realization.
-/

module

public import P.Auxiliary.I.IdentityColumnInterpolationBound
public import P.Auxiliary.D.DiagonalUltrafilterLimitRelations
import P.Auxiliary.T.TaggedRankDualityAndScaling

@[expose] public section

open Finset Filter Topology
open scoped NNReal ENNReal
noncomputable section
namespace AuxiliaryTheory.PlanarValuation.UltralimitNorms

section unique
variable {F : Flat} {S C R : Type} {𝒰 : Filter S} {𝒜 : S → Type} [∀ σ, Fintype (𝒜 σ)] {s s' : ℝ}
  {u : C → ∀ σ, Compatibility (𝒜 σ)} {t : R → ∀ σ, Compatibility (𝒜 σ)} {r r' : TaggedMatrixRank C R}

theorem norm_eq_of_realizes [𝒰.NeBot] (h : ConvergesToForm F 𝒰 s u t r) (h' : ConvergesToForm F 𝒰 s u t r') {ι κ : Type} [Fintype ι]
    [Fintype κ] (b : κ → Tag R) (a : ι → Tag C) (m : Matrix κ ι ℚ) : (r.N b a m : ℝ) = r'.N b a m :=
  tendsto_nhds_unique (h b a m) (h' b a m)

theorem realizes_of_triangle [𝒰.NeBot] (h : ConvergesToForm F 𝒰 s u t r) (h' : ConvergesToForm F 𝒰 s u t r')
    (h'' : ConvergesToForm F 𝒰 s' u t r') :
    ConvergesToForm F 𝒰 s' u t r := by
  intro ι κ _ _ b a m
  rw [norm_eq_of_realizes h h']
  exact h'' b a m
end unique

attribute [local irreducible] ConvergesToForm

structure Setup2 (F : Flat) {S C : Type} (𝒱 : Ultrafilter S) {𝒜 : S → Type} [∀ σ, Fintype (𝒜 σ)]
    (u : C → ∀ σ, Compatibility (𝒜 σ)) (c₀ : C) (r : TaggedMatrixRank C Unit) : Prop where
  nonempty : ∀ᶠ σ in (𝒱 : Filter S), Nonempty (𝒜 σ)
  radius2 : BoundedSupport (𝒱 : Filter S) u
  input_bound_double_exp : BoundedPairing F (𝒱 : Filter S) u fun (_ : Unit) σ => Compatibility.basis2 (𝒜 σ)
  plain : ∀ᶠ σ in (𝒱 : Filter S), (u c₀ σ).IsBasis2
  convergesToForm : ConvergesToForm F (A := fun z : ℕ × S => 𝒜 z.2) (ultrafilterProd hyperUltrafilter 𝒱 : Filter (ℕ × S)) 1 (scaledSeq u)
    (fun _ z => Compatibility.basis2 (𝒜 z.2)) r

section FiniteTypes
variable {A B : Type} [Fintype A] [Fintype B]

theorem trivial_radius_eq_zero : (Compatibility.basis2 A).radius2 = 0 := by simp [Compatibility.radius2, Compatibility.basis2]

theorem identity_scale_eqv_identity {e : Compatibility A} (h : e.IsBasis2) {t : ℝ} (ht : 0 ≤ t) : (e.scale_transfer_props t).IsBasis2 :=
  ⟨(h.1.scale_transfer_props ht).trans (Compatibility.identity_scale_eqv_identity t).1,
      (Compatibility.identity_scale_eqv_identity t).2.trans (h.2.scale_transfer_props ht)⟩

theorem identity_mul_eqv_identity {e : Compatibility A} {e' : Compatibility B} (h : e.IsBasis2) (h' :
    e'.IsBasis2) : (e.mul e').IsBasis2 :=
  ⟨(h.1.mul h'.1).trans Compatibility.identity_mul_eqv_identity.1, Compatibility.identity_mul_eqv_identity.2.trans (h.2.mul h'.2)⟩

theorem pair_trivial_ex_eq_one (F : Flat) [Nonempty A] {e : Compatibility A} (h : e.IsBasis2) :
    (pair2 1 (Compatibility.basis2 A) e).ex F 1 = 1 :=
  (le_antisymm ((pair_mono (.refl2 _) h.1).ex_le F one_pos) ((pair_mono (.refl2 _) h.2).ex_le F one_pos)).trans
    (ex_identity_pair_eq_one F zero_le_one 1)
end FiniteTypes

variable {F : Flat} {S C : Type} {𝒱 : Ultrafilter S} {𝒜 : S → Type} [∀ σ, Fintype (𝒜 σ)]
  {u : C → ∀ σ, Compatibility (𝒜 σ)} {c₀ : C} {r : TaggedMatrixRank C Unit}

theorem exists_eigen_of_tagged_limits (hF : F.PositivelyHomogeneous) (hu : BoundedSupport (𝒱 : Filter S) u)
    (hb : BoundedPairing F (𝒱 : Filter S) u fun (_ : Unit) σ => Compatibility.basis2 (𝒜 σ)) : ∃ r : TaggedMatrixRank C Unit, r.IsEigen ∧
      ∀ s > (0 : ℝ), ConvergesToForm F (A := fun z : ℕ × S => 𝒜 z.2) (ultrafilterProd hyperUltrafilter 𝒱 : Filter (ℕ × S)) s (scaledSeq u)
        (fun _ z => Compatibility.basis2 (𝒜 z.2)) r := by
  obtain ⟨r, hr, h⟩ := exists_limit_relation hF hu (fun _ => ⟨0, Eventually.of_forall fun _ => trivial_radius_eq_zero.le⟩) hb
  exact ⟨r, hr, fun s hs => ConvergesToForm.congr F hs (h s hs) (fun _ => Eventually.of_forall fun _ => ⟨.refl2 _, .refl2 _⟩)
    fun _ => Eventually.of_forall fun _ => Compatibility.identity_scale_eqv_identity _⟩

namespace Setup2
variable (hF : F.PositivelyHomogeneous) (W : Setup2 F 𝒱 u c₀ r)
include W

include hF in
theorem realizes_all_scales {s : ℝ} (hs : 0 < s) : ConvergesToForm F (A := fun z : ℕ × S =>
    𝒜 z.2) (ultrafilterProd hyperUltrafilter 𝒱 : Filter (ℕ × S)) s
    (scaledSeq u) (fun _ z => Compatibility.basis2 (𝒜 z.2)) r := by
  obtain ⟨r', -, h⟩ := exists_eigen_of_tagged_limits hF W.radius2 W.input_bound_double_exp
  exact realizes_of_triangle W.convergesToForm (h 1 one_pos) (h s hs)

include hF in
theorem norm_shift_height {ι κ : Type} [Fintype ι] [Fintype κ] (b : κ → Tag Unit) (a : ι → C) (m : Matrix κ ι ℚ) (c : ℝ) :
    (r.N b (fun i => ⟨a i, c⟩) m : ℝ) = Real.exp c * r.N b (fun i => ⟨a i, 0⟩) m := by
  obtain ⟨r', stackedShiftMatrix, h⟩ := exists_eigen_of_tagged_limits hF W.radius2 W.input_bound_double_exp
  rw [norm_eq_of_realizes W.convergesToForm (h 1 one_pos), norm_eq_of_realizes W.convergesToForm (h 1 one_pos), ← stackedShiftMatrix.col]
  simp only [Function.comp_def, Tag.up, zero_add]

theorem eventually_nonempty : ∀ᶠ z in (ultrafilterProd hyperUltrafilter 𝒱 : Filter (ℕ × S)), Nonempty (𝒜 z.2) :=
  eventually_ultrafilterProd_iff.2 (Eventually.of_forall fun _ => W.nonempty)

theorem eventually_plain : ∀ᶠ z in (ultrafilterProd hyperUltrafilter 𝒱 : Filter (ℕ × S)), (scaledSeq u c₀ z).IsBasis2 :=
  eventually_ultrafilterProd_iff.2 (Eventually.of_forall fun _ => W.plain.mono fun _ h => identity_scale_eqv_identity h (by positivity))

theorem one_eq_exp : r.one2 ⟨(), 0⟩ ⟨c₀, 0⟩ = 1 := by
  refine tendsto_nhds_unique (W.convergesToForm.one2 F c₀ ()) (tendsto_const_nhds.congr' ?_)
  filter_upwards [W.eventually_plain, W.eventually_nonempty] with z hz hA
  exact (pair_trivial_ex_eq_one F hz).symm

include hF in
theorem norm_height_scale_lower {l : ℝ} (h0 : 0 < l) (h1 : l < 1) {ι ρ : Type} [Fintype ι] [Fintype ρ] [DecidableEq ρ]
    (a : ι → Tag C) (v : Matrix ρ ι ℚ) :
    l * (r.N (fun _ : ρ => ⟨(), 0⟩) a v + Fintype.card ρ -
      r.N (fun _ : ρ => ⟨(), 0⟩) (Sum.elim a fun _ : ρ => ⟨c₀, 0⟩) (Matrix.fromCols v 1)) ≤
      r.N (fun _ : ρ => ⟨(), 0⟩) (fun i => ⟨(a i).c, l * (a i).h⟩) v := by
  classical
  have frob := identity_column_gain_interpolation F W.eventually_nonempty W.radius2.scaled W.eventually_plain h0 h1
      (W.realizes_all_scales hF h0)
    W.convergesToForm a v
  have hD : (0 : ℝ) ≤ r.N (fun _ : ρ => ⟨(), 0⟩) (Sum.elim a fun _ : ρ => ⟨c₀, 0⟩) (Matrix.fromCols v 1) -
      r.N (fun _ : ρ => ⟨(), 0⟩) a v := by
    have := r.col (fun _ : ρ => ⟨(), 0⟩) (Sum.elim a fun _ : ρ => ⟨c₀, 0⟩) a (Matrix.fromCols v 1)
      (Matrix.fromRows 1 0) (by
        rintro (i | r) i' hi
        · obtain rfl : i = i' := not_not.1 fun hNe => hi (Matrix.one_apply_ne hNe)
          exact le_rfl
        · exact absurd rfl hi)
    rw [Matrix.fromCols_mul_fromRows, Matrix.mul_one, Matrix.mul_zero, add_zero] at this
    exact sub_nonneg.2 (NNReal.coe_le_coe.2 this)
  have mean := Real.geom_mean_le_arith_mean2_weighted (sub_nonneg.2 h1.le) h0.le
    (Nat.cast_nonneg (Fintype.card ρ)) hD (sub_add_cancel 1 l)
  rw [div_one] at frob
  linarith

include hF in
theorem exists_quotient_lift : ∃ r₂ : TaggedMatrixRank (C × C) Unit,
    Setup2 F 𝒱 (fun (c : C × C) σ => (u c.1 σ).mul (u c.2 σ)) (c₀, c₀) r₂ ∧
    ∀ {ι ρ ι' ρ' : Type} [Fintype ι] [Fintype ρ] [Fintype ι'] [Fintype ρ'] (a : ι → Tag C) (v : Matrix ρ ι ℚ)
      (a' : ι' → Tag C) (v' : Matrix ρ' ι' ℚ),
      r₂.N (fun _ : ρ × ρ' => ⟨(), 0⟩) (fun i : ι × ι' => (a i.1).mul (a' i.2)) (Matrix.kroneckerMap (· * ·) v v') =
        r.N (fun _ => ⟨(), 0⟩) a v * r.N (fun _ => ⟨(), 0⟩) a' v' := by
  have radius2 : BoundedSupport (𝒱 : Filter S) fun (c : C × C) σ => (u c.1 σ).mul (u c.2 σ) := fun c => by
    obtain ⟨B, hB⟩ := W.radius2 c.1
    obtain ⟨B', hB'⟩ := W.radius2 c.2
    exact ⟨max B B', (hB.and hB').mono fun σ h => (Compatibility.radius_mul ..).trans_le (max_le_max h.1 h.2)⟩
  have input_bound_double_exp : BoundedPairing F (𝒱 : Filter S) (fun (c : C × C) σ => (u c.1 σ).mul (u c.2 σ))
      fun (_ : Unit) σ => Compatibility.basis2 (𝒜 σ × 𝒜 σ) := fun c _ => by
    obtain ⟨B, hB⟩ := W.input_bound_double_exp c.1 ()
    obtain ⟨B', hB'⟩ := W.input_bound_double_exp c.2 ()
    refine ⟨B * B', fun η hη => ((hB η hη).and (hB' η hη)).mono fun σ h => ?_⟩
    refine le_trans ?_ (mul_le_mul h.1 h.2 (WeightedTensor.ex_nonneg ..) ((WeightedTensor.ex_nonneg ..).trans h.1))
    rw [← pair_ex_mul, TaggedRankDuality.scale_mul]
    exact (pair_mono ((Compatibility.identity_scale_eqv_identity η).1.trans (identity_mul_eqv_identity
        (Compatibility.identity_scale_eqv_identity η) (Compatibility.identity_scale_eqv_identity η)).2)
      (.refl2 _)).ex_le F one_pos
  obtain ⟨r₂, -, h₂⟩ := exists_eigen_of_tagged_limits hF radius2 input_bound_double_exp
  refine ⟨r₂, ⟨W.nonempty.mono fun _ _ => inferInstance, radius2, input_bound_double_exp, W.plain.mono fun _ h =>
      identity_mul_eqv_identity h h,
    h₂ 1 one_pos⟩, fun a v a' v' => ?_⟩
  have scaled : VanishingRadius (A := fun z : ℕ × S => 𝒜 z.2) (ultrafilterProd hyperUltrafilter 𝒱 : Filter (ℕ × S))
      fun (_ : Unit) z => Compatibility.basis2 (𝒜 z.2) := fun _ => by simpa only [trivial_radius_eq_zero] using tendsto_const_nhds
  have pulled : ConvergesToForm F (A := fun z : ℕ × S => 𝒜 z.2 × 𝒜 z.2) (ultrafilterProd hyperUltrafilter 𝒱 : Filter (ℕ × S)) 1
      (fun (c : C × C) z => (scaledSeq u c.1 z).mul (scaledSeq u c.2 z))
      (fun (_ : Unit × Unit) z => (Compatibility.basis2 (𝒜 z.2)).mul (Compatibility.basis2 (𝒜 z.2)))
      (r₂.pull (Tag.mapLattice id) (Tag.mapLattice fun _ => ())) := by
    refine ConvergesToForm.congr F one_pos ((h₂ 1 one_pos).pull F id fun _ => ())
      (fun c => Eventually.of_forall fun z => ?_)
      fun _ => Eventually.of_forall fun _ => ⟨Compatibility.identity_mul_eqv_identity.2, Compatibility.identity_mul_eqv_identity.1⟩
    rw [scaledSeq, scaledSeq, ← TaggedRankDuality.scale_mul]
    exact ⟨.refl2 _, .refl2 _⟩
  have product := ConvergesToForm.mul F one_pos W.convergesToForm W.convergesToForm pulled
    W.radius2.scaled scaled W.radius2.scaled scaled (W.eventually_nonempty.mono fun _ h => ⟨h, h⟩)
    (fun _ => ⟨(), 0⟩) a v (fun _ => ⟨(), 0⟩) a' v'
  exact (congrArg (fun h => r₂.N (fun _ => ⟨(), h⟩) _ _) (add_zero 0).symm).trans product
end Setup2

end AuxiliaryTheory.PlanarValuation.UltralimitNorms
