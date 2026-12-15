/- Reading edition
Constructs symplectic projections onto complex-stable real subspaces and obtains a common
lattice denominator when the complementary lattice image meets compact sets finitely.
-/

import P.Periods.S.SymplecticBidualityAndThetaSeparation
import P.Periods.T.ThetaSectionsAndTorsionNonvanishing

section

open ArithBounds.CoordinateBoundParameters
namespace Reduction24

open Matrix

variable {g c : ℕ}

structure IsSymplecticProjection (Ω : Matrix (Fin g) (Fin g) ℂ) (e : RealCoordinatePair (Fin g) →ₗ[ℝ] RealCoordinatePair
    (Fin g)) : Prop where
  linear : ∃ N : Matrix (Fin g) (Fin g) ℂ, ∀ a, periodMap Ω (e a) = N *ᵥ periodMap Ω a
  adjoint : ∀ a b, symplecticPairing3 (e a) b = symplecticPairing3 a (e b)
  idempotent : ∀ a, e (e a) = e a

structure IsPrimitiveSymplecticEmbedding (Ω : Matrix (Fin g) (Fin g) ℂ) (Ω' : Matrix (Fin c) (Fin c) ℂ)
    (T : RealCoordinatePair (Fin c) →ₗ[ℝ] RealCoordinatePair (Fin g)) :
    Prop where
  isPeriodMatrix : IsPeriodMatrix Ω'
  linear : ∃ A : Matrix (Fin g) (Fin c) ℂ, ∀ a, periodMap Ω (T a) = A *ᵥ periodMap Ω' a
  form : ∀ a b, symplecticPairing3 (T a) (T b) = symplecticPairing3 a b
  integral : ∀ a l, T a = integerToRealPair l → ∃ l', a = integerToRealPair l'

def integerLattice3 (g : ℕ) : AddSubgroup (RealCoordinatePair (Fin g)) :=
  (AddMonoidHom.mk' integerToRealPair lattice_cast_add).range

def symplecticDual (Λ : AddSubgroup (RealCoordinatePair (Fin g))) : AddSubgroup (RealCoordinatePair (Fin g)) where
  carrier := {b | IsInDualLattice Λ b}
  add_mem' := IsInDualLattice.add
  zero_mem' _ _ := ⟨0, by simp [symplecticPairing3]⟩
  neg_mem' h l hl := (h l hl).elim fun n e => ⟨-n, by rw [symplectic_neg_left, e, Int.cast_neg]⟩

def ThetaZeroLocusProjection : Prop :=
  ∀ (g N : ℕ) (Ω : Matrix (Fin g) (Fin g) ℂ) (H : AddSubgroup (RealCoordinatePair (Fin g)))
  (S : Set (RealCoordinatePair (Fin g) → ℂ)), IsPeriodMatrix Ω → Even N → N ≠ 0 →
    (∀ F ∈ S, PeriodicThetaForm N Ω 1 F) → (∀ x, x ∈ H ↔ ∀ F ∈ S, F x = 0) →
  ∃ e, IsSymplecticProjection Ω e ∧ (∀ x, e x ∈ H) ∧
    ∀ x ∈ H, ∃ l, (relationDegree2 g N ^ 2).factorial • (x - e x) = (N : ℝ) • integerToRealPair l

end Reduction24

end

section

open ArithBounds.CoordinateBoundParameters
namespace Reduction24

open Matrix Filter Topology

variable {g c N q δ : ℕ} {Ω : Matrix (Fin g) (Fin g) ℂ} {Ω' : Matrix (Fin c) (Fin c) ℂ}
  {e : RealCoordinatePair (Fin g) →ₗ[ℝ] RealCoordinatePair (Fin g)} {T : RealCoordinatePair (Fin c) →ₗ[ℝ] RealCoordinatePair
    (Fin g)} {Λ : AddSubgroup (RealCoordinatePair (Fin g))}

theorem IsHolomorphicAtIdentity.zero_on_imaginary_line_of_zero_on_line {k : ℝ} {F : RealCoordinatePair (Fin g) → ℂ} (hF : IsThetaForm Ω k F)
    {v w : RealCoordinatePair (Fin g)}
    (hw : periodMap Ω w = Complex.I • periodMap Ω v) (zero : ∀ t : ℝ, F (t • v) = 0) (t : ℝ) :
      F (t • w) = 0 := by
  obtain ⟨f, hf, h⟩ := hF
  have hAnalytic2 : AnalyticOnNhd ℂ (fun z : ℂ => f (z • periodMap Ω v)) Set.univ := fun z _ =>
    (hf.comp (differentiable_id.smul_const _)).analyticAt z
  have real : ∀ s : ℝ, f ((s : ℂ) • periodMap Ω v) = 0 := fun s => by
    have := zero s
    rw [h, period_map_smul] at this
    exact (mul_eq_zero.1 this).resolve_left (Complex.exp_ne_zero _)
  have lim : Tendsto (fun s : ℝ => (s : ℂ)) (𝓝[≠] 0) (𝓝[≠] 0) :=
    Complex.continuous_ofReal.continuousWithinAt.tendsto_nhdsWithin (f := fun s : ℝ => (s : ℂ))
      fun s hs => by simpa using hs
  have all := hAnalytic2.eq_of_frequently_eq (g := fun _ => 0) analyticOnNhd_const
    (lim.frequently (Frequently.of_forall real))
  rw [h, period_map_smul, hw, smul_smul, congrFun all (t * Complex.I), mul_zero]

private theorem period_coord_re (a : RealCoordinatePair (Fin g)) (i : Fin g) :
    (periodMap Ω a i).re = (Ω.map Complex.re *ᵥ a.1 + a.2) i := by
  simp [periodMap, complexifyVector, mulVec, dotProduct]

private theorem period_coord_im (a : RealCoordinatePair (Fin g)) (i : Fin g) :
    (periodMap Ω a i).im = (Ω.map Complex.im *ᵥ a.1) i := by
  simp [periodMap, complexifyVector, mulVec, dotProduct]

private theorem period_coords_of_mul_I {a b : RealCoordinatePair (Fin g)}
    (h : periodMap Ω b = Complex.I • periodMap Ω a) :
    Ω.map Complex.re *ᵥ b.1 + b.2 = -(Ω.map Complex.im *ᵥ a.1) ∧
      Ω.map Complex.im *ᵥ b.1 = Ω.map Complex.re *ᵥ a.1 + a.2 :=
  ⟨funext fun i => by rw [← period_coord_re, h, Pi.neg_apply, ← period_coord_im]; simp,
    funext fun i => by rw [← period_coord_im, h, ← period_coord_re]; simp⟩

private theorem sym_mul_I_eq_im_dot_sum (h : IsPeriodMatrix Ω) {a b x y : RealCoordinatePair
    (Fin g)} (hb : periodMap Ω b = Complex.I • periodMap Ω a)
    (hy : periodMap Ω y = Complex.I • periodMap Ω x) :
    symplecticPairing3 b x = b.1 ⬝ᵥ Ω.map Complex.im *ᵥ y.1 + x.1 ⬝ᵥ Ω.map Complex.im *ᵥ a.1 := by
  have s : (Ω.map Complex.re *ᵥ b.1) ⬝ᵥ x.1 = b.1 ⬝ᵥ Ω.map Complex.re *ᵥ x.1 := by
    rw [dotProduct_mulVec, ← mulVec_transpose, (h.1.map _).eq]
  rw [symplecticPairing3, (period_coords_of_mul_I hy).2, eq_sub_of_add_eq' (period_coords_of_mul_I hb).1,
    sub_dotProduct, neg_dotProduct, s,
    dotProduct_add, dotProduct_comm x.1]
  ring

private theorem sym_mul_I_swap (h : IsPeriodMatrix Ω) {a b x y : RealCoordinatePair
    (Fin g)} (hb : periodMap Ω b = Complex.I • periodMap Ω a)
    (hy : periodMap Ω y = Complex.I • periodMap Ω x) :
      symplecticPairing3 b x = symplecticPairing3 y a := by
  have s : ∀ u v : Fin g → ℝ, u ⬝ᵥ Ω.map Complex.im *ᵥ v = v ⬝ᵥ Ω.map Complex.im *ᵥ u :=
    fun u v => by
    rw [dotProduct_mulVec, ← mulVec_transpose, (h.1.map _).eq, dotProduct_comm]
  rw [sym_mul_I_eq_im_dot_sum h hb hy, sym_mul_I_eq_im_dot_sum h hy hb, s b.1,
    s x.1]

private theorem eq_zero_of_sym_mul_I_eq_zero (h : IsPeriodMatrix Ω) {a b : RealCoordinatePair (Fin g)}
    (hb : periodMap Ω b = Complex.I • periodMap Ω a)
    (zero : symplecticPairing3 b a = 0) : a = 0 := by
  have nonneg : ∀ u : Fin g → ℝ, 0 ≤ u ⬝ᵥ Ω.map Complex.im *ᵥ u :=
    fun u => h.2.posSemidef.dotProduct_mulVec_nonneg u
  have eq : ∀ u : Fin g → ℝ, u ⬝ᵥ Ω.map Complex.im *ᵥ u ≤ 0 → u = 0 := fun u hu =>
    by_contra fun hNonzero => (h.2.dotProduct_mulVec_pos hNonzero).not_ge hu
  rw [sym_mul_I_eq_im_dot_sum h hb hb] at zero
  have h₁ := eq a.1 (by linarith [nonneg b.1])
  have h₂ := eq b.1 (by linarith [nonneg a.1])
  have h₃ := (period_coords_of_mul_I hb).2
  rw [h₁, h₂, mulVec_zero, mulVec_zero, zero_add] at h₃
  exact Prod.ext h₁ h₃.symm

private def symplecticForm (g : ℕ) : LinearMap.BilinForm ℝ (RealCoordinatePair (Fin g)) :=
  LinearMap.mk₂ ℝ symplecticPairing3 symplectic_pairing_add_left symplectic_pairing_smul_left
    symplectic_pairing_add_right symplectic_pairing_smul_right

private theorem symplecticForm_apply (a b : RealCoordinatePair (Fin g)) : symplecticForm g a b = symplecticPairing3 a b := rfl

theorem exists_projection_of_complex_stable (h : IsPeriodMatrix Ω) (W : Submodule ℝ (RealCoordinatePair (Fin g)))
    (hW : ∀ v ∈ W, ∀ w, periodMap Ω w = Complex.I • periodMap Ω v → w ∈ W) :
      ∃ e, IsSymplecticProjection Ω e ∧ ∀ x, e x = x ↔ x ∈ W := by
  obtain ⟨P, hP⟩ := h.exists_period_map_equiv
  have hIndexJ : ∀ a, periodMap Ω (P.symm (Complex.I • P a)) = Complex.I • periodMap Ω a :=
    fun a => by
    rw [← hP, P.apply_symm_apply]
  have refl : (symplecticForm g).IsRefl := fun a b hab => by
    rw [symplecticForm_apply] at hab ⊢
    rw [symplectic_pairing_swap, hab, neg_zero]
  have hc : IsCompl W ((symplecticForm g).orthogonal W) :=
    LinearMap.BilinForm.isCompl_orthogonal_of_restrict_nondegenerate refl
      (LinearMap.BilinForm.Nondegenerate.ofSeparatingRight fun x hx =>
        Subtype.ext (eq_zero_of_sym_mul_I_eq_zero h (hIndexJ x) (hx ⟨_, hW x x.2 _ (hIndexJ x)⟩)))
  have hOrthStableI :
    ∀ y ∈ (symplecticForm g).orthogonal W, P.symm (Complex.I • P y) ∈ (symplecticForm g).orthogonal W :=
    fun y hy w hw => by
      rw [symplecticForm_apply, symplectic_pairing_swap, sym_mul_I_swap h (hIndexJ y) (hIndexJ w),
        neg_eq_zero]
      exact hy _ (hW w hw _ (hIndexJ w))
  obtain ⟨e, left, right⟩ : ∃ e : RealCoordinatePair (Fin g) →ₗ[ℝ] RealCoordinatePair (Fin g), (∀ x ∈ W, e x = x) ∧
      ∀ x ∈ (symplecticForm g).orthogonal W, e x = 0 :=
    ⟨W.projection _ hc, fun x => Submodule.projection_apply_of_mem_left hc,
      fun x => Submodule.projection_apply_of_mem_right hc⟩
  have split : ∀ x, ∃ u ∈ W, ∃ v ∈ (symplecticForm g).orthogonal W, u + v = x := fun x =>
    Submodule.mem_sup.1 (hc.sup_eq_top ▸ Submodule.mem_top)
  have mem : ∀ x, e x ∈ W := fun x => by
    obtain ⟨u, hu, v, hWitness, rfl⟩ := split x
    rwa [map_add, left u hu, right v hWitness, add_zero]
  have comm : ∀ z, P (e (P.symm (Complex.I • z))) = Complex.I • P (e (P.symm z)) := fun z => by
    obtain ⟨x, rfl⟩ := P.surjective z
    obtain ⟨u, hu, v, hWitness, rfl⟩ := split x
    rw [P.symm_apply_apply, map_add, smul_add, map_add, map_add, map_add e, left u hu, right v hWitness,
      left _ (hW u hu _ (hIndexJ u)), right _ (hOrthStableI v hWitness), add_zero, add_zero, P.apply_symm_apply]
  let L : (Fin g → ℂ) →ₗ[ℂ] Fin g → ℂ :=
    { toFun := fun z => P (e (P.symm z))
      map_add' := fun _ _ => by simp
      map_smul' := fun c z => by
        have parts : ∀ z : Fin g → ℂ, c • z = c.re • z + c.im • Complex.I • z := fun z => by
          conv_lhs => rw [← c.re_add_im, add_smul, mul_smul, Complex.coe_smul, Complex.coe_smul]
        rw [RingHom.id_apply, parts, parts, ← comm]
        simp }
  refine ⟨e, ⟨⟨LinearMap.toMatrix' L, fun a => ?_⟩, fun a b => ?_, fun a => left _ (mem a)⟩,
    fun x => ⟨fun hx => hx ▸ mem x, left x⟩⟩
  · rw [LinearMap.toMatrix'_mulVec, ← hP]
    simp [L]
  · obtain ⟨u, hu, v, hWitness, rfl⟩ := split a
    obtain ⟨u', hu', v', hv', rfl⟩ := split b
    rw [map_add, map_add, left u hu, right v hWitness, left u' hu', right v' hv', add_zero, add_zero,
      symplectic_pairing_add_left,
      symplectic_pairing_add_right, symplectic_pairing_swap u' v,
        show symplecticPairing3 u v' = 0 from hv' u hu, show symplecticPairing3 u' v = 0 from hWitness u' hu',
      neg_zero]

theorem IsSymplecticProjection.id_sub (h : IsSymplecticProjection Ω e) : IsSymplecticProjection Ω (LinearMap.id - e) := by
  obtain ⟨A, hA⟩ := h.linear
  refine ⟨⟨1 - A, fun a => ?_⟩, fun a b => ?_, fun a => by simp [h.idempotent]⟩
  · rw [LinearMap.sub_apply, LinearMap.id_apply, sub_eq_add_neg, period_map_add, period_map_neg, hA,
      sub_mulVec,
      one_mulVec, sub_eq_add_neg]
  · have := h.adjoint a b
    rw [← symplecticForm_apply, ← symplecticForm_apply] at this ⊢
    simp [this]

private theorem lattice_point_sub (l l' : (Fin g → ℤ) × (Fin g → ℤ)) :
    integerToRealPair (l - l') = integerToRealPair l - integerToRealPair l' := by
  ext <;> simp [integerToRealPair]

private theorem exists_nsmul_sub_lattice_mem_nhds (w : RealCoordinatePair (Fin g)) {U : Set (RealCoordinatePair (Fin g))}
    (hU : U ∈ 𝓝 0) :
    ∃ n : ℕ, n ≠ 0 ∧ ∃ l, n • w - integerToRealPair l ∈ U := by
  let F : ℕ → (Fin g → ℤ) × (Fin g → ℤ) := fun n => (fun i => ⌊(n • w).1 i⌋, fun i => ⌊(n • w).2 i⌋)
  have rowSchedule : ∀ n, n • w - integerToRealPair (F n) ∈ Metric.closedBall (0 : RealCoordinatePair (Fin g)) 1 :=
    fun n => by
    rw [mem_closedBall_zero_iff, Prod.norm_def, max_le_iff, pi_norm_le_iff_of_nonneg zero_le_one,
      pi_norm_le_iff_of_nonneg zero_le_one]
    exact ⟨fun i => (Int.abs_fract.trans_lt (Int.fract_lt_one _)).le,
      fun i => (Int.abs_fract.trans_lt (Int.fract_lt_one _)).le⟩
  obtain ⟨x, -, φ, hφ, lim⟩ := (isCompact_closedBall (0 : RealCoordinatePair (Fin g)) 1).tendsto_subseq rowSchedule
  have := (lim.comp (tendsto_add_atTop_nat 1)).sub lim
  rw [sub_self] at this
  obtain ⟨k, hk⟩ := (this.eventually_mem hU).exists
  have lt : φ k < φ (k + 1) := hφ k.lt_succ_self
  refine ⟨φ (k + 1) - φ k, Nat.sub_ne_zero_of_lt lt, F (φ (k + 1)) - F (φ k), ?_⟩
  convert hk using 1
  rw [lattice_point_sub, sub_nsmul _ lt.le]
  simp only [Function.comp_apply]
  abel

theorem IsSymplecticProjection.exists_denominator_integral2 (h : IsSymplecticProjection Ω e)
    (discrete : ∀ K, IsCompact K →
      {y ∈ K | ∃ l, y = integerToRealPair l - e (integerToRealPair l)}.Finite) :
    ∃ δ : ℕ, δ ≠ 0 ∧ ∀ l, ∃ l', δ • e (integerToRealPair l) = integerToRealPair l' := by
  classical
  obtain ⟨U, hU, fixed⟩ : ∃ U ∈ 𝓝 (0 : RealCoordinatePair (Fin g)), ∀ w, e w = w → ∀ l,
    w - integerToRealPair l ∈ U → e (integerToRealPair l) = integerToRealPair l := by
    have fin := (discrete _ (isCompact_closedBall (0 : RealCoordinatePair (Fin g)) 1)).subset
      (Set.sdiff_subset (t := {0}))
    have cont : Continuous fun x => e x - x := e.continuous_of_finiteDimensional.sub continuous_id
    refine ⟨_, cont.continuousAt.preimage_mem_nhds (by
      simpa only [map_zero, sub_zero] using inter_mem (Metric.closedBall_mem_nhds
        (0 : RealCoordinatePair (Fin g)) one_pos)
        (fin.isClosed.isOpen_compl.mem_nhds fun k => k.2 rfl)), fun w hw l hl => ?_⟩
    rw [Set.mem_preimage, map_sub, hw, sub_sub_sub_cancel_left] at hl
    by_contra hNonzero
    exact hl.2 ⟨⟨hl.1, l, rfl⟩, fun k => hNonzero (sub_eq_zero.1 k).symm⟩
  have span : ∀ y, e y ∈ Submodule.span ℝ {x | e x = x ∧ ∃ l, x = integerToRealPair l} := fun y => by
    refine (Submodule.closed_of_finiteDimensional _).closure_subset
      (Metric.mem_closure_iff.2 fun ε hε => ?_)
    obtain ⟨n, hn, l, hl, hl'⟩ :=
      exists_nsmul_sub_lattice_mem_nhds (e y) (inter_mem hU (Metric.ball_mem_nhds 0 hε))
    have hn' : (1 : ℝ) ≤ n := by exact_mod_cast Nat.pos_of_ne_zero hn
    refine ⟨(n : ℝ)⁻¹ • integerToRealPair l, Submodule.smul_mem _ _ (Submodule.subset_span
      ⟨fixed _ (by rw [map_nsmul, h.idempotent]) l hl, l, rfl⟩), ?_⟩
    rw [mem_ball_zero_iff] at hl'
    rw [dist_eq_norm, ← inv_smul_smul₀ (zero_lt_one.trans_le hn').ne' (e y), ← smul_sub, norm_smul,
      Nat.cast_smul_eq_nsmul]
    exact (mul_le_of_le_one_left (norm_nonneg _) (by
      simpa using inv_le_one_of_one_le₀ hn')).trans_lt hl'
  obtain ⟨b, hb, hs, li⟩ := exists_linearIndependent ℝ {x | e x = x ∧ ∃ l, x = integerToRealPair l}
  have small : ∀ᶠ x in 𝓝 (0 : RealCoordinatePair (Fin g)), ∀ w ∈ b, |symplecticForm g w x| < 1 :=
    (eventually_all_finite li.setFinite).2 fun w _ =>
      (symplecticForm g w).continuous_of_finiteDimensional.abs.continuousAt.eventually_lt
        continuousAt_const (by simp)
  have hSumEstimate4 : ∀ l, ∃ n : ℕ, n ≠ 0 ∧ ∃ l', n • e (integerToRealPair l) = integerToRealPair l' := fun l => by
    obtain ⟨n, hn, l', hl, hl'⟩ := exists_nsmul_sub_lattice_mem_nhds (e (integerToRealPair l)) (inter_mem hU small)
    refine ⟨n, hn, l', sub_eq_zero.1 ?_⟩
    have fix : e (n • e (integerToRealPair l)) = n • e (integerToRealPair l) := by
      rw [map_nsmul, h.idempotent]
    have fix' : e (n • e (integerToRealPair l) - integerToRealPair l') = n • e
      (integerToRealPair l) - integerToRealPair l' := by rw [map_sub, fix, fixed _ fix l' hl]
    have zero : ∀ w ∈ Submodule.span ℝ b,
      symplecticForm g w (n • e (integerToRealPair l) - integerToRealPair l') = 0 := fun w hw => by
      refine Submodule.span_le
        (p := LinearMap.ker ((symplecticForm g).flip (n • e (integerToRealPair l) - integerToRealPair l'))).2
        (fun w hw => ?_) hw
      obtain ⟨hw₁, k, rfl⟩ := hb hw
      have lt := hl' _ hw
      change symplecticForm g (integerToRealPair k) (n • e (integerToRealPair l) - integerToRealPair l') = 0
      rw [map_sub, map_nsmul, symplecticForm_apply, symplecticForm_apply, ← h.adjoint, hw₁,
        symplectic_lattice_pair, symplectic_lattice_pair,
        nsmul_eq_mul] at lt ⊢
      exact_mod_cast Int.abs_lt_one_iff.1 (by exact_mod_cast lt)
    generalize n • e (integerToRealPair l) - integerToRealPair l' = x at fix' zero
    have key := zero _ (hs ▸ span (x.2, -x.1))
    rw [symplecticForm_apply, h.adjoint, fix', symplecticPairing3, neg_dotProduct, sub_neg_eq_add] at key
    have p : ∀ u : Fin g → ℝ, 0 ≤ u ⬝ᵥ u := fun u => Finset.sum_nonneg fun i _ => mul_self_nonneg _
    exact Prod.ext (dotProduct_self_eq_zero.1 (by linarith [p x.1, p x.2]))
      (dotProduct_self_eq_zero.1 (by linarith [p x.1, p x.2]))
  choose n hn m hm using hSumEstimate4
  obtain ⟨s, gen⟩ := Module.Finite.fg_top (R := ℤ) (M := (Fin g → ℤ) × (Fin g → ℤ))
  refine ⟨∏ l ∈ s, n l, Finset.prod_ne_zero_iff.2 fun l _ => hn l, fun l => ?_⟩
  induction (gen ▸ Submodule.mem_top : l ∈ Submodule.span ℤ (s : Set _))
    using Submodule.span_induction with
  | mem l hl =>
    obtain ⟨k, hk⟩ := Finset.dvd_prod_of_mem n hl
    exact ⟨(k : ℤ) • m l, by
      rw [hk, mul_nsmul, hm, lattice_cast_zsmul, Int.cast_natCast, Nat.cast_smul_eq_nsmul]⟩
  | zero => exact ⟨0, by simp [lattice_cast_zero]⟩
  | add l l' _ _ a a' =>
    obtain ⟨k, hk⟩ := a
    obtain ⟨k', hk'⟩ := a'
    exact ⟨k + k', by rw [lattice_cast_add, lattice_cast_add, map_add, smul_add, hk, hk']⟩
  | smul z l _ a =>
    obtain ⟨k, hk⟩ := a
    exact ⟨z • k, by rw [lattice_cast_zsmul, lattice_cast_zsmul, map_smul, smul_comm, hk]⟩

end Reduction24

end
