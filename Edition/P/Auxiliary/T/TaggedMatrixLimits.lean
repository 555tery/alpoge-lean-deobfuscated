/- Reading edition
Combines uniform vanishing bounds and convergence estimates to establish matrix
inequalities and exponential shift laws for tagged limits, then constructs a structure
realizing those limits.
-/

module

public import P.Auxiliary.M.MatrixPairingEstimates

@[expose] public section

open Finset Filter Topology
open scoped NNReal
noncomputable section
namespace AuxiliaryTheory.PlanarValuation.TaggedMatrixLimits
variable {S C R ι ι' κ κ' : Type} [Fintype ι] [Fintype ι'] [Fintype κ] [Fintype κ'] {𝒜 : S → Type}
  [∀ σ, Fintype (𝒜 σ)] (F : Flat) {𝒰 : Filter S} {s : ℝ}

omit [∀ σ, Fintype (𝒜 σ)] in
theorem exists_small_scale_logFormatSize {u : C → ∀ σ, Compatibility (𝒜 σ)} (hu : VanishingRadius 𝒰 u) (c : ι → C) :
    ∃ ρ : S → ℝ, Tendsto ρ 𝒰 (𝓝 0) ∧ (∀ σ, 0 ≤ ρ σ) ∧ ∀ σ i l, ‖(u (c i) σ).d l‖ ≤ ρ σ := by
  have h0 (σ i) : 0 ≤ (u (c i) σ).radius2 := Real.iSup_nonneg fun _ => norm_nonneg _
  refine ⟨fun σ => ∑ i, (u (c i) σ).radius2, by simpa using tendsto_finsetSum univ fun i _ => hu (c i),
    fun σ => sum_nonneg fun i _ => h0 σ i, fun σ i l => ?_⟩
  exact (le_ciSup (f := fun l => ‖(u (c i) σ).d l‖) (Finite.bddAbove_range _) l).trans
    (single_le_sum (fun i _ => h0 σ i) (mem_univ i))

omit [∀ σ, Fintype (𝒜 σ)] in
theorem exists_common_vanishing_bound {u : C → ∀ σ, Compatibility (𝒜 σ)} {t : R → ∀ σ, Compatibility (𝒜 σ)} (hu :
    VanishingRadius 𝒰 u) (ht : VanishingRadius 𝒰 t)
    (c : ι → C) (r : κ → R) : ∃ ρ : S → ℝ, Tendsto ρ 𝒰 (𝓝 0) ∧ (∀ σ, 0 ≤ ρ σ) ∧
      (∀ σ i l, ‖(u (c i) σ).d l‖ ≤ ρ σ) ∧ ∀ σ k l, ‖(t (r k) σ).d l‖ ≤ ρ σ := by
  obtain ⟨ρ, h, h0, hρ⟩ := exists_small_scale_logFormatSize hu c
  obtain ⟨ρ', h', hRhoNonneg, hRhoLeLam⟩ := exists_small_scale_logFormatSize ht r
  exact ⟨fun σ => ρ σ + ρ' σ, by simpa using h.add h', fun σ => add_nonneg (h0 σ) (hRhoNonneg σ),
    fun σ i l => (hρ σ i l).trans (le_add_of_nonneg_right (hRhoNonneg σ)),
    fun σ k l => (hRhoLeLam σ k l).trans (le_add_of_nonneg_left (h0 σ))⟩

theorem tendsto_mul_exp_of_tendsto_zero {f ρ : S → ℝ} {x : ℝ} (hf : Tendsto f 𝒰 (𝓝 x)) (h : Tendsto ρ 𝒰 (𝓝 0)) (c : ℝ) :
    Tendsto (fun σ => f σ * Real.exp (Real.pi * ρ σ * c / s)) 𝒰 (𝓝 x) := by
  simpa using hf.mul (((h.const_mul Real.pi).mul_const c).div_const s).rexp

theorem tendsto_ex_add_four_mul (hs : 0 < s) {P : S → WeightedTensor} {x : ℝ} (hP : Tendsto (fun σ => (P σ).ex F s) 𝒰 (𝓝 x))
    {ρ : S → ℝ} (h : Tendsto ρ 𝒰 (𝓝 0)) (h0 : ∀ σ, 0 ≤ ρ σ) :
    Tendsto (fun σ => (P σ).ex F (s + 4 * ρ σ)) 𝒰 (𝓝 x) := by
  have hG : Tendsto (fun σ => s / (s + 4 * ρ σ)) 𝒰 (𝓝 1) := by
    simpa [hs.ne', Pi.div_def] using
      (tendsto_const_nhds (x := s)).div ((h.const_mul 4).const_add s) (by simpa using hs.ne')
  have := hP.rpow hG (Or.inr one_pos)
  rw [Real.rpow_one] at this
  exact this.congr fun σ => (WeightedTensor.ex_change_scale F hs (by linarith [h0 σ]) _).symm

variable (s) (u : C → ∀ σ, Compatibility (𝒜 σ)) (t : R → ∀ σ, Compatibility (𝒜 σ))

def scaledGermValuation (b : κ → Tag R) (a : ι → Tag C) (m : Matrix κ ι ℚ) (σ : S) : WeightedTensor :=
  matrixPair s (fun k => (t (b k).c σ).up (-(s * (b k).h))) (fun i => (u (a i).c σ).up (s * (a i).h)) m

variable (𝒰) in
def HasTaggedMatrixLimit (b : κ → Tag R) (a : ι → Tag C) (m : Matrix κ ι ℚ) (x : ℝ) : Prop :=
  Tendsto (fun σ => (scaledGermValuation s u t b a m σ).ex F s) 𝒰 (𝓝 x)

variable {F s u t} {b : κ → Tag R} {a : ι → Tag C} {m m' : Matrix κ ι ℚ} {x y z : ℝ}

theorem eventually_abs_ex_le_of_pair_bounds (hs : 0 < s) (hu : VanishingRadius 𝒰 u) (ht : VanishingRadius 𝒰 t)
    (hb : ∀ c r, ∃ B : ℝ, ∀ᶠ σ in 𝒰, (pair2 s (t r σ) (u c σ)).ex F s ≤ B) (b : κ → Tag R) (a : ι → Tag C)
    (m : Matrix κ ι ℚ) : ∃ B : ℝ, ∀ᶠ σ in 𝒰, |(scaledGermValuation s u t b a m σ).ex F s| ≤ B := by
  choose B hB using hb
  obtain ⟨ρ, h, h0, hρ, hRhoLeLam⟩ := exists_common_vanishing_bound hu ht (fun i => (a i).c) fun k => (b k).c
  have h2 : 0 < 2 * s := by linarith
  refine ⟨(∑ k, ∑ i, Real.exp ((-(s * (b k).h) + s * (a i).h) / (2 * s)) * B (a i).c (b k).c ^ (s / (2 * s))) ^
    (2 * s / s), ?_⟩
  filter_upwards [h.eventually_le_const (show (0 : ℝ) < s / 4 by linarith),
    eventually_all.2 fun k => eventually_all.2 fun i => hB (a i).c (b k).c] with σ hσ hσ'
  have hle := matrix_pair_ex_le_sum_pair_ex F (fun k => (t (b k).c σ).up (-(s * (b k).h)))
    (fun i => (u (a i).c σ).up (s * (a i).h)) hs.le m (h0 σ) (hRhoLeLam σ) (hρ σ) (by linarith) h2
  rw [abs_of_nonneg (WeightedTensor.ex_nonneg ..), WeightedTensor.ex_change_scale F h2 hs]
  refine Real.rpow_le_rpow (WeightedTensor.ex_nonneg ..) (hle.trans (sum_le_sum fun k _ => sum_le_sum fun i _ => ?_))
    (div_pos h2 hs).le
  rw [pair_ex_up, WeightedTensor.ex_change_scale F hs h2]
  exact mul_le_mul_of_nonneg_left (Real.rpow_le_rpow (WeightedTensor.ex_nonneg ..) (hσ' k i) (div_pos hs h2).le)
    (Real.exp_pos _).le

omit [∀ σ, Fintype (𝒜 σ)] in
private theorem up_le_of_eq_of_le (e : C → ∀ σ, Compatibility (𝒜 σ)) (σ : S) {c c' : C} (h : c = c') {x x' : ℝ} (hx : x ≤ x') :
    ((e c σ).up x).Reaches ((e c' σ).up x') :=
  h ▸ ((Compatibility.Loc.refl2 _).up hx).commutant_bound_of_pow_sub (Compatibility.DirectionsIncluded.refl2 (e c σ))

variable [𝒰.NeBot]

theorem HasTaggedMatrixLimit.mapVector (hs : 0 < s) (hu : VanishingRadius 𝒰 u) {a' : ι' → Tag C} {q : Matrix ι ι' ℚ}
    (hq : ∀ i i', q i i' ≠ 0 → a' i' ≤ a i) (h : HasTaggedMatrixLimit F 𝒰 s u t b a m x) (h' :
        HasTaggedMatrixLimit F 𝒰 s u t b a' (m * q) y) :
    y ≤ x := by
  obtain ⟨ρ, hρ, h0, hd⟩ := exists_small_scale_logFormatSize hu fun i => (a i).c
  exact le_of_tendsto_of_tendsto' h' (tendsto_mul_exp_of_tendsto_zero h hρ _) fun σ => matrix_pair_ex_mul_right_le F _ _ _ m q
    (fun i i' e => up_le_of_eq_of_le u σ (hq i i' e).1 (mul_le_mul_of_nonneg_left (hq i i' e).2 hs.le)) (h0 σ) (hd σ) hs

theorem HasTaggedMatrixLimit.row (hs : 0 < s) (ht : VanishingRadius 𝒰 t) {b' : κ' → Tag R} {p : Matrix κ' κ ℚ}
    (hp : ∀ k' k, p k' k ≠ 0 → b k ≤ b' k') (h : HasTaggedMatrixLimit F 𝒰 s u t b a m x) (h' :
        HasTaggedMatrixLimit F 𝒰 s u t b' a (p * m) y) :
    y ≤ x := by
  obtain ⟨ρ, hρ, h0, hd⟩ := exists_small_scale_logFormatSize ht fun k => (b k).c
  exact le_of_tendsto_of_tendsto' h' (tendsto_mul_exp_of_tendsto_zero h hρ _) fun σ => matrix_pair_ex_mul_left_le F _ _ _ m p
    (fun k' k e => up_le_of_eq_of_le t σ (hp k' k e).1.symm (neg_le_neg (mul_le_mul_of_nonneg_left (hp k' k e).2 hs.le)))
    (h0 σ) (hd σ) hs

theorem HasTaggedMatrixLimit.add (hs : 0 < s) (hu : VanishingRadius 𝒰 u) (ht : VanishingRadius 𝒰 t) (h :
    HasTaggedMatrixLimit F 𝒰 s u t b a m x)
    (h' : HasTaggedMatrixLimit F 𝒰 s u t b a m' y) (h'' : HasTaggedMatrixLimit F 𝒰 s u t b a (m + m') z) : z ≤ x + y := by
  obtain ⟨ρ, hρ, h0, hd, hd'⟩ := exists_common_vanishing_bound hu ht (fun i => (a i).c) fun k => (b k).c
  refine le_of_tendsto_of_tendsto' (tendsto_ex_add_four_mul F hs h'' hρ h0)
    ((tendsto_ex_add_four_mul F hs h hρ h0).add (tendsto_ex_add_four_mul F hs h' hρ h0)) fun σ => ?_
  have := matrix_pair_ex_sum_le F (fun k => (t (b k).c σ).up (-(s * (b k).h))) (fun i => (u (a i).c σ).up (s * (a i).h))
    hs.le (fun j : Bool => cond j m m') (h0 σ) (hd' σ) (hd σ) le_rfl (by linarith [h0 σ])
  rwa [Fintype.sum_bool, Fintype.sum_bool] at this

theorem HasTaggedMatrixLimit.chain_of_normal (hs : 0 < s) (ρ : κ → Bool) (γ : ι → Bool) (hm : ∀ k i, m k i ≠ 0 → ρ k = γ i)
    (h : HasTaggedMatrixLimit F 𝒰 s u t b a (fun k i => if ρ k = true then m k i else 0) x)
    (h' : HasTaggedMatrixLimit F 𝒰 s u t b a (fun k i => if ρ k = false then m k i else 0) y) (h'' :
        HasTaggedMatrixLimit F 𝒰 s u t b a m z) :
    x + y ≤ z := by
  refine le_of_tendsto_of_tendsto' (Tendsto.add h h') h'' fun σ => ?_
  have := sum_block_ex_le_matrix_pair_ex F (fun k => (t (b k).c σ).up (-(s * (b k).h))) (fun i => (u (a i).c σ).up (s * (a i).h))
    m ρ γ hm hs
  rwa [Fintype.sum_bool] at this

theorem HasTaggedMatrixLimit.min_weight_part_le (hs : 0 < s) (ρ : κ → ℕ) (γ : ι → ℕ) (e : ℕ) (hm : ∀ k i, m k i ≠ 0 → e ≤ ρ k + γ i)
    (h : HasTaggedMatrixLimit F 𝒰 s u t b a (fun k i => if ρ k + γ i = e then m k i else 0) x) (h' :
        HasTaggedMatrixLimit F 𝒰 s u t b a m y) :
    x ≤ y :=
  le_of_tendsto_of_tendsto' h h' fun _ => minimum_degree_ex_le F _ _ m ρ γ e hm hs

theorem HasTaggedMatrixLimit.shift (hs : 0 < s) (c d : ℝ) (h : HasTaggedMatrixLimit F 𝒰 s u t b a m x)
    (h' : HasTaggedMatrixLimit F 𝒰 s u t (Tag.up d ∘ b) (Tag.up c ∘ a) m y) : y = Real.exp (c - d) * x := by
  refine tendsto_nhds_unique h' ((h.const_mul _).congr fun σ => ?_)
  have e : (-(s * d) + s * c) / s = c - d := by field_simp; ring
  rw [scaledGermValuation, ← e, ← matrix_pair_ex_up]
  simp only [scaledGermValuation, Compatibility.up, Function.comp, Tag.up, mul_add, neg_add, add_assoc]

open Classical in
private def functionMatrix (f : ι → ι') : Matrix ι ι' ℚ := fun i i' => if f i = i' then 1 else 0

omit [Fintype ι] [Fintype ι'] in
private theorem eq_of_selection_matrix_ne_zero {f : ι → ι'} {i i'} (h : functionMatrix f i i' ≠ 0) : f i = i' :=
    not_not.1 fun e => h (ite_eq_right e)

theorem exists_eigen_of_tagged_limits (hs : 0 < s) (hu : VanishingRadius 𝒰 u) (ht : VanishingRadius 𝒰 t)
    (N : ∀ {ι κ : Type} [Fintype ι] [Fintype κ], (κ → Tag R) → (ι → Tag C) → Matrix κ ι ℚ → ℝ≥0)
    (hN : ∀ {ι κ : Type} [Fintype ι] [Fintype κ] (b : κ → Tag R) (a : ι → Tag C) (m : Matrix κ ι ℚ),
      HasTaggedMatrixLimit F 𝒰 s u t b a m (N b a m)) : ∃ r : TaggedMatrixRank C R, ConvergesToForm F 𝒰 s u t r ∧ r.IsEigen := by
  have sub {ι κ ι' κ' : Type} [Fintype ι] [Fintype κ] [Fintype ι'] [Fintype κ'] (b : κ' → Tag R) (a : ι' → Tag C)
      (m : Matrix κ' ι' ℚ) (f : κ → κ') (e : ι → ι') : (N (b ∘ f) (a ∘ e) (m.submatrix f e) : ℝ) ≤ N b a m := by
    have h : m.submatrix f e = functionMatrix f * m * (functionMatrix e).transpose := by
      classical
      ext k i
      simp [Matrix.mul_apply, functionMatrix]
    rw [h]
    exact (HasTaggedMatrixLimit.mapVector hs hu (fun _ _ h => (congrArg a (eq_of_selection_matrix_ne_zero h)).le) (hN ..) (hN ..)).trans
      (HasTaggedMatrixLimit.row hs ht (fun _ _ h => (congrArg b (eq_of_selection_matrix_ne_zero h)).ge) (hN ..) (hN ..))
  have ext {ι κ ι' κ' : Type} [Fintype ι] [Fintype κ] [Fintype ι'] [Fintype κ'] (b : κ' → Tag R) (a : ι' → Tag C)
      (m : Matrix κ ι ℚ) (f : κ → κ') (e : ι → ι') :
      (N b a ((functionMatrix f).transpose * m * functionMatrix e) : ℝ) ≤ N (b ∘ f) (a ∘ e) m :=
    (HasTaggedMatrixLimit.mapVector hs hu (fun _ _ h => (congrArg a (eq_of_selection_matrix_ne_zero h)).ge) (hN ..) (hN ..)).trans
      (HasTaggedMatrixLimit.row hs ht (fun _ _ h => (congrArg b (eq_of_selection_matrix_ne_zero h)).le) (hN ..) (hN ..))
  refine ⟨⟨N, fun b a => ?_, fun b a a' m q h => HasTaggedMatrixLimit.mapVector hs hu h (hN ..) (hN ..),
    fun b b' a m p h => HasTaggedMatrixLimit.row hs ht h (hN ..) (hN ..), @fun ι ι' κ κ' _ _ _ _ b b' a a' m m' w => ?_⟩, hN,
    fun b a m c => ?_, fun b a m c => ?_⟩
  · exact NNReal.coe_injective (tendsto_nhds_unique (hN b a 0)
      (tendsto_const_nhds.congr fun _ => (matrix_pair_ex_zero F _ _).symm))
  · have lower : (N b a m : ℝ) + N b' a' m' ≤ N (Sum.elim b b') (Sum.elim a a') (Matrix.fromBlocks m 0 0 m') := by
      refine le_trans (add_le_add ?_ ?_) (HasTaggedMatrixLimit.chain_of_normal hs Sum.isLeft Sum.isLeft ?_ (hN ..) (hN ..) (hN ..))
      · exact sub (Sum.elim b b') (Sum.elim a a')
          (fun k i => if k.isLeft = true then Matrix.fromBlocks m 0 0 m' k i else 0) Sum.inl Sum.inl
      · exact sub (Sum.elim b b') (Sum.elim a a')
          (fun k i => if k.isLeft = false then Matrix.fromBlocks m 0 0 m' k i else 0) Sum.inr Sum.inr
      · rintro (k | k) (i | i) <;> simp
    have upper : (N (Sum.elim b b') (Sum.elim a a') (Matrix.fromBlocks m 0 0 m') : ℝ) ≤ N b a m + N b' a' m' := by
      have e : Matrix.fromBlocks m 0 0 m' =
          (functionMatrix (ι' := κ ⊕ κ') Sum.inl).transpose * m * functionMatrix (ι' := ι ⊕ ι') Sum.inl +
          (functionMatrix (ι' := κ ⊕ κ') Sum.inr).transpose * m' * functionMatrix (ι' := ι ⊕ ι') Sum.inr := by
        classical
        ext (k | k) (i | i) <;> simp [Matrix.mul_apply, functionMatrix]
      rw [e]
      exact (HasTaggedMatrixLimit.add hs hu ht (hN ..) (hN ..) (hN ..)).trans (add_le_add (ext ..) (ext ..))
    refine ⟨NNReal.coe_injective (le_antisymm upper lower), lower.trans (HasTaggedMatrixLimit.min_weight_part_le hs
      (Sum.elim (fun _ => 1) fun _ => 0) (Sum.elim (fun _ => 0) fun _ => 1) 1 ?_ ?_ (hN ..))⟩
    · rintro (k | k) (i | i) <;> simp
    · refine (congrArg (HasTaggedMatrixLimit F 𝒰 s u t _ _ · _) ?_).mp (hN _ _ (Matrix.fromBlocks m 0 0 m'))
      ext (k | k) (i | i) <;> simp
  · have e : Tag.up 0 ∘ b = b := funext fun k => Tag.ext rfl (add_zero _)
    simpa using HasTaggedMatrixLimit.shift hs c 0 (hN b a m) (e.symm ▸ hN b (Tag.up c ∘ a) m)
  · have e : Tag.up 0 ∘ a = a := funext fun k => Tag.ext rfl (add_zero _)
    simpa using HasTaggedMatrixLimit.shift hs 0 c (hN b a m) (e.symm ▸ hN (Tag.up c ∘ b) a m)

end AuxiliaryTheory.PlanarValuation.TaggedMatrixLimits
