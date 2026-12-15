/- Reading edition
Combines tensor valuation inequalities with a finite approximation of the unit disk to
obtain asymptotic restriction estimates and quantitative bounds on auxiliary tensors.
-/

module

public import P.Auxiliary.L.LiouvilleGadgetGeometry
public import P.Auxiliary.L.LiouvilleEdgeTensorConstruction

@[expose] public section

open Finset Filter Topology

namespace AuxiliaryTheory

open TensorWordExpansion

namespace Liouville

section
variable {Λ : Type} [Fintype Λ] [DecidableEq Λ] {pos : Λ → EuclideanPlane} {e : CellSide → Λ}

open Classical in
noncomputable def offDiagonalPairs (e : CellSide → Λ) : Finset (Λ × Λ) := {z | z.1 ≠ z.2 ∧ NotOppositePair e z.1 z.2}

theorem mem_distinct_related_pairs {p q : Λ} : (p, q) ∈ offDiagonalPairs e ↔ p ≠ q ∧ NotOppositePair e p q := by simp [offDiagonalPairs]

theorem offDiagonalPairs_nonempty (he : ∀ l, pos (e l) = referencePoint l) : (offDiagonalPairs e).Nonempty := by
  refine ⟨(e (0, true), e (1, true)), mem_distinct_related_pairs.2 ⟨fun h => ?_, notOppositePair_cross he _ _⟩⟩
  simpa using point_embedding_injective ((he _).symm.trans ((congrArg pos h).trans (he _)))

theorem asympRestricts_of_valuation_bounds (he : ∀ l, pos (e l) = referencePoint l) (Q : Type) [Fintype Q] [DecidableEq Q] [Nonempty Q]
    {X Y : Λ → Type} [∀ p, Fintype (X p)] [∀ p, Fintype (Y p)] {x : (∀ p, X p) → ℚ} {b : (∀ p, Y p) → ℚ}
    (hx : Integral x ∧ x ≠ 0) (hb : Integral b ∧ b ≠ 0) {ι : Type} {A : ι → Λ → Type} [∀ i p, Fintype (A i p)]
    (ℓ : ∀ i, (∀ p, A i p) → ℚ) (a : ℝ) (ρ : ι → ℝ)
    (hParameterBound5 : ∀ f : TensorValuation Λ, ∃ s : ℝ, 0 ≤ s ∧ (∀ z ∈ offDiagonalPairs e, f.d z.1 z.2 ≤ s * dist (pos z.1) (pos z.2)) ∧
      ∀ i, ℓ i ≠ 0 → a * f.val (mkLabeled (ℓ i) id) + ρ i * s ≤ f.val (mkLabeled b id))
    (h : ∀ f : TensorValuation Λ, f.asympMonotoneAll → (∀ p q, NotOppositePair e p q → f.d p q ≤ dist (pos p) (pos q)) →
      (∀ i, ℓ i ≠ 0 → a * f.val (mkLabeled (ℓ i) id) + ρ i ≤ f.val (mkLabeled b id)) →
      (∑ i, f.d (e (i, true)) (e (i, false))) * Real.log (Fintype.card Q) ≤ f.val (mkLabeled x id) + f.val (mkLabeled b id)) :
    AsympRestricts GrowthClass.allFunctions (push e (oppositeSideDelta Q)) (tensor2 x b) := by
  have : Nonempty Λ := ⟨e (0, true)⟩
  refine AsympRestricts.eventually_restricts_tensorPow (hx.1.tensor2 hb.1) (tensor_ne_zero hx.2 hb.2) fun f hf => ?_
  rw [f.push', f.mul _ _ _ hx.2 hb.2]
  refine (val_oppositeDelta_le f e Q).trans ?_
  obtain ⟨s, hs, hd, hDistBound⟩ := hParameterBound5 f
  have hd' : ∀ p q, NotOppositePair e p q → f.d p q ≤ s * dist (pos p) (pos q) := fun p q hpq => by
    by_cases hp : p = q
    · rw [hp, f.d_self, dist_self, mul_zero]
    · exact hd (p, q) (mem_distinct_related_pairs.2 ⟨hp, hpq⟩)
  rcases hs.eq_or_lt with rfl | hs
  · have h1 := mul_le_mul_of_nonneg_right (sum_opposite_dist_le he f le_rfl hd') (Real.log_natCast_nonneg (Fintype.card Q))
    linarith [f.nonneg2 (mkLabeled x id), f.nonneg2 (mkLabeled b id)]
  have h1 := h (f.scale_transfer_props s⁻¹ (inv_nonneg.2 hs.le)) (TensorValuation.AsympMonotone.scale_transfer_props hf _ _)
    (fun p q hpq => by rw [TensorValuation.scale_d, inv_mul_le_iff₀ hs]; exact hd' p q hpq) fun i hi => by
      rw [TensorValuation.scale_val, TensorValuation.scale_val, le_inv_mul_iff₀ hs]
      refine le_trans (le_of_eq ?_) (hDistBound i hi)
      field_simp
  simp only [TensorValuation.scale_val, TensorValuation.scale_d, ← mul_sum, ← mul_add, mul_assoc] at h1
  exact le_of_mul_le_mul_left h1 (inv_pos.2 hs)

end

theorem exists_nat_log_between {y : ℝ} (hy : 0 < y) : ∃ w : ℕ, 2 ≤ w ∧ y ≤ Real.log w ∧ Real.log w ≤ y + 1 := by
  have h1 := Real.one_lt_exp_iff.2 hy
  have h2 := Nat.le_ceil (Real.exp y)
  refine ⟨⌈Real.exp y⌉₊, Nat.one_lt_cast.1 (h1.trans_le h2), (Real.le_log_iff_exp_le (by linarith)).2 h2,
    (Real.log_le_iff_le_exp (by linarith)).2 ((Nat.ceil_lt_add_one (by linarith)).le.trans ?_)⟩
  rw [Real.exp_add]
  nlinarith [Real.add_one_le_exp 1]

theorem exists_small_scale_logFormatSize {ι : Type} [Fintype ι] (l : ι → LabeledTensor EuclideanPlane) {δ κ :
    ℝ} (hδ : 0 < δ) (hκ : 0 < κ) :
    ∃ κ' > 0, 4 * κ' ≤ κ ∧ ∀ i, 4 * (κ' * (l i).logFormatSize) ≤ δ := by
  have h0 : ∀ i, 0 ≤ (l i).logFormatSize := fun i => (l i).bound_self.nonneg2
  have hS : 0 ≤ ∑ i, (l i).logFormatSize := sum_nonneg fun i _ => h0 i
  refine ⟨min (κ / 4) (δ / (4 * (∑ i, (l i).logFormatSize + 1))), by positivity,
    (le_div_iff₀' four_pos).1 (min_le_left ..), fun i => ?_⟩
  have h1 := (le_div_iff₀ (by positivity)).1 (min_le_right (κ / 4) (δ / (4 * (∑ i, (l i).logFormatSize + 1))))
  have h2 : 0 ≤ min (κ / 4) (δ / (4 * (∑ i, (l i).logFormatSize + 1))) := by positivity
  have h3 := mul_le_mul_of_nonneg_left (single_le_sum (fun i _ => h0 i) (mem_univ i)) h2
  linarith

theorem exists_finite_planar_restriction_data (F : Flat) (hF : F.asympMonotoneAll) (hF' : F.PositivelyHomogeneous)
    {ι : Type} [Fintype ι] [DecidableEq ι]
    (l : ι → LabeledTensor EuclideanPlane) (hl : ∀ i v, ‖(l i).y v‖ ≤ 1) {i₀ : ι} (h₀ : (l i₀).T ≠ 0) [Subsingleton (l i₀).V]
    {δ κ : ℝ} (hδ : 0 < δ) (hκ : 0 < κ) :
    ∃ (Λ : Type) (_ : Fintype Λ) (_ : DecidableEq Λ) (pos : Λ → EuclideanPlane) (e : CellSide → Λ) (π : EuclideanPlane →
        Λ) (ϱ : ℕ) (B : ℝ),
      (∀ l, pos (e l) = referencePoint l) ∧ (∀ p, ‖p‖ ≤ 1 → dist p (pos (π p)) ≤ κ) ∧ 0 < ϱ ∧
      (ϱ * Fintype.card Λ : ℝ) ≤ B ∧
      ∀ (x : LabeledTensor EuclideanPlane) (N v : ℝ), Integral x.T → x.T ≠ 0 → (∀ u, ‖x.y u‖ ≤ 1) → 1 ≤ N → x.logFormatSize ≤ N →
        (∀ G : Flat, G.asympMonotoneAll → G.PositivelyHomogeneous → (∀ i, G.val (l i) ≤ F.val (l i) + δ) → v ≤ G.val x) →
        ∃ (w : ℕ) (Y : Λ → Type) (_ : ∀ p, Fintype (Y p)) (b : (∀ p, Y p) → ℚ), 2 ≤ w ∧ Integral b ∧
          AsympRestricts GrowthClass.allFunctions (push e (oppositeSideDelta (Fin w))) (tensor2 (scale2 ϱ (push (π ∘ x.y) x.T)) b) ∧
          ∑ p, Real.log (Fintype.card (Y p)) ≤ B * N ∧ (∀ z, |(b z : ℝ)| ≤ Real.exp (B * N)) ∧
          Real.log w ≤ B * N ∧ F.val (mkLabeled b pos) ≤ 32 * Real.log w - ϱ * (v - κ * N) := by
  obtain ⟨κ', hκ', hKappaSmall, hKappaDelta⟩ := exists_small_scale_logFormatSize l hδ hκ
  obtain ⟨γ, hγ, hcases⟩ := flat_near_gadget_trichotomy F l hl hκ' hKappaDelta
  obtain ⟨Λ, _, _, pos, e, π, hpos, he, hπ⟩ := exists_fine_grid_net hκ'
  have : Nonempty Λ := ⟨e (0, true)⟩
  choose q hq hint using fun i => exists_integral_scaling (l i).T
  have hq' : ∀ i, (q i : ℚ) ≠ 0 := fun i => Nat.cast_ne_zero.2 (hq i).ne'
  set ℓ : ∀ i, (Λ → ∀ v, (l i).X v) → ℚ := fun i => push (π ∘ (l i).y) ((q i : ℚ) • (l i).T)
  have hℓ : ∀ (f : TensorValuation Λ) i, f.val (mkLabeled (ℓ i) id) = f.val (mkLabeled (l i).T (π ∘ (l i).y)) := fun f i =>
    (f.push' _ _ _).trans (f.smul (hq' i) _ _)
  have hEllNeZero : ℓ i₀ ≠ 0 := push_ne_zero (smul_ne_zero (hq' i₀) h₀) _
  have hValZero : ∀ f : TensorValuation Λ, f.val (mkLabeled (ℓ i₀) id) = 0 := fun f =>
    (hℓ f i₀).trans (f.preservesRelation2 _ _ fun u v => by rw [Subsingleton.elim u v])
  obtain ⟨c, hc, hCSpec⟩ := exists_liouville_witness (A := fun i _ => ∀ v, (l i).X v) (E := offDiagonalPairs e)
    (len := fun z => dist (pos z.1) (pos z.2)) (ℓ := ℓ) (F.comap2 pos) (offDiagonalPairs_nonempty he)
    (fun z hz => dist_pos.2 (hpos.ne (mem_distinct_related_pairs.1 hz).1)) (fun z _ => by rw [TensorValuation.comap_d, F.distEq])
    (fun i => (hint i).push _) hEllNeZero
  obtain ⟨ϱ, hRhoGt⟩ := exists_nat_gt (2 * c / κ)
  have hRhoPos : (0 : ℝ) < ϱ := lt_of_le_of_lt (by positivity) hRhoGt
  rw [div_lt_iff₀ hκ] at hRhoGt
  set M := ∑ i, (F.comap2 pos).val (mkLabeled (ℓ i) id)
  have hM : ∀ i, (F.comap2 pos).val (mkLabeled (ℓ i) id) ≤ M := fun i =>
    single_le_sum (f := fun i => (F.comap2 pos).val (mkLabeled (ℓ i) id)) (fun i _ => TensorValuation.nonneg2 _ _) (mem_univ i)
  have hMNonneg : 0 ≤ M := (TensorValuation.nonneg2 _ _).trans (hM i₀)
  set α := 4 * ϱ / δ + 1 with hα
  have hα0 : 0 < α := by positivity
  set t := ϱ / γ + ϱ + α * M with ht
  have hTPos : 0 < t := by positivity
  have hB₁ : (0 : ℝ) ≤ ϱ * Fintype.card Λ := by positivity
  have hB₂ : 0 ≤ c * (32 * (t + 1) + α + 1) := by positivity
  refine ⟨Λ, inferInstance, inferInstance, pos, e, π, ϱ, ϱ * Fintype.card Λ + (t + 1) + c * (32 * (t + 1) + α + 1),
    he, fun p hp => (hπ p hp).1.trans (by linarith), Nat.cast_pos.1 hRhoPos, by linarith,
    fun x N v hx hx0 hy hN hxFamily hv => ?_⟩
  have hNPos : 0 < N := by linarith
  obtain ⟨w, hw, hw₁, hw₂⟩ := exists_nat_log_between (mul_pos hTPos hNPos)
  have hKappaNNonneg : 0 ≤ 2 * κ' * N := by positivity
  have hVLeN : v ≤ N := by
    have := F.val_le_of_ball (x.bound_self.mono hxFamily) 0 zero_le_one fun u => by simpa [F.distEq] using hy u
    linarith [hv F hF hF' fun i => by linarith]
  obtain ⟨u, hu0, huv, hULeN, hu⟩ : ∃ u, 0 ≤ u ∧ v - 2 * κ' * N ≤ u ∧ u ≤ N ∧
      ∀ r, 0 ≤ r → v - 2 * κ' * N ≤ r → u ≤ r :=
    ⟨max 0 (v - 2 * κ' * N), le_max_left .., le_max_right .., max_le hNPos.le (by linarith), fun _ => max_le⟩
  have hRhoULe : ϱ * u ≤ ϱ * N := by gcongr
  have hRhoUNonneg : 0 ≤ ϱ * u := by positivity
  set a := ⌈4 * ϱ / δ * N⌉₊
  have ha₁ : ϱ * N ≤ a * (δ / 4) := by
    have := mul_le_mul_of_nonneg_right (Nat.le_ceil (4 * ϱ / δ * N)) (by positivity : 0 ≤ δ / 4)
    refine le_trans (le_of_eq ?_) this
    field_simp
  have ha₂ : a ≤ α * N := (Nat.ceil_lt_add_one (by positivity)).le.trans (by rw [hα]; linarith)
  have hRhoNLe : ϱ * N ≤ γ * Real.log w := by
    have h1 : ϱ / γ * N ≤ t * N := by gcongr; rw [ht]; linarith [mul_nonneg hα0.le hMNonneg]
    have h2 := mul_le_mul_of_nonneg_left (h1.trans hw₁) hγ.le
    rwa [← mul_assoc, mul_div_cancel₀ _ hγ.ne'] at h2
  have hΓ : ∀ i, a * (F.comap2 pos).val (mkLabeled (ℓ i) id) ≤ 32 * Real.log w - ϱ * u := fun i => by
    have h1 := mul_le_mul ha₂ (hM i) (TensorValuation.nonneg2 _ _) (by positivity)
    have h2 : 0 ≤ ϱ / γ * N := by positivity
    have h3 := Real.log_natCast_nonneg w
    rw [ht] at hw₁
    linarith
  obtain ⟨Y, _, b, hb, hBMem, hY, hbz, hBDist, hParameterBound5⟩ := hCSpec a _ hΓ
  have hsize : c * (32 * Real.log w - ϱ * u + a + 1) ≤
      (ϱ * Fintype.card Λ + (t + 1) + c * (32 * (t + 1) + α + 1)) * N := by
    have h1 : c * (32 * Real.log w - ϱ * u + a + 1) ≤ c * ((32 * (t + 1) + α + 1) * N) := by
      gcongr
      linarith
    have h2 : 0 ≤ (ϱ * Fintype.card Λ + (t + 1)) * N := by positivity
    linarith
  refine ⟨w, Y, inferInstance, b, hw, hb, ?_, hY.trans hsize, fun z => (hbz z).trans (Real.exp_le_exp.2 hsize),
    ?_, ?_⟩
  · have : Nonempty (Fin w) := ⟨⟨0, by omega⟩⟩
    refine asympRestricts_of_valuation_bounds he _ ⟨(hx.push _).scale2 _, tensorPow_ne_zero (push_ne_zero hx0 _) _⟩ ⟨hb,
        hBMem⟩ ℓ a _ hParameterBound5
      fun f hf hd hfb => ?_
    have hx' : 0 ≤ f.val (mkLabeled x.T (π ∘ x.y)) := f.nonneg2 _
    have hRhoFNonneg : 0 ≤ ϱ * f.val (mkLabeled x.T (π ∘ x.y)) := by positivity
    have hLogWNonneg := Real.log_natCast_nonneg w
    have hMulLogLe := mul_le_mul_of_nonneg_right (sum_opposite_dist_le (s := 1) he f zero_le_one (by simpa using hd)) hLogWNonneg
    have hgauge := hfb i₀ hEllNeZero
    rw [hValZero, hValZero] at hgauge
    rw [f.pow, f.push', Fintype.card_fin, Function.id_comp]
    rcases hcases Λ pos e π he hπ x N v hy hxFamily hv f hf hd with h | ⟨i, h⟩ | h
    ·
      linarith [mul_le_mul_of_nonneg_right h hLogWNonneg]
    ·
      have h' : (F.comap2 pos).val (mkLabeled (ℓ i) id) + δ / 4 ≤ f.val (mkLabeled (ℓ i) id) := by rwa [hℓ, hℓ]
      have hi : ℓ i ≠ 0 := fun h0 => by
        rw [h0, f.zero, TensorValuation.zero] at h'
        linarith
      linarith [hfb i hi, mul_le_mul_of_nonneg_left h' a.cast_nonneg]
    ·
      linarith [mul_le_mul_of_nonneg_left (hu _ hx' h) hRhoPos.le]
  · have : 0 ≤ (ϱ * Fintype.card Λ + c * (32 * (t + 1) + α + 1)) * N := by positivity
    linarith
  · have h1 : ϱ * κ ≤ ϱ * κ * N := le_mul_of_one_le_right (by positivity) hN
    have h2 := mul_le_mul_of_nonneg_left huv hRhoPos.le
    have h3 := mul_le_mul_of_nonneg_left hKappaSmall (by positivity : 0 ≤ ϱ * N)
    have h4 : F.val (mkLabeled b pos) ≤ 32 * Real.log w - ϱ * u + c := hBDist
    linarith

end Liouville

end AuxiliaryTheory
