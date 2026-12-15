/- Reading edition
Proves finiteness results for closed subgroups containing no real lines and bounds the
dimension of periodic theta sections using dual lattice indices.
-/

import P.Periods.C.ComplexStableSubspacesAndLatticeProjections

section

open ArithBounds.CoordinateBoundParameters
namespace Reduction24

open Matrix

theorem finite_inter_compact_of_no_lines {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [FiniteDimensional ℝ E]
    {H : AddSubgroup E} (closed : IsClosed (H : Set E)) (line : ∀ v, (∀ t : ℝ, t • v ∈ H) →
      v = 0) {K : Set E}
    (hK : IsCompact K) : (H ∩ K : Set E).Finite := by
  by_contra infinite
  obtain ⟨x₀, -, acc⟩ :=
    Set.Infinite.exists_accPt_of_subset_isCompact infinite hK Set.inter_subset_right
  have mem : x₀ ∈ (H : Set E) := by
    rw [← closed.closure_eq, mem_closure_iff_nhds]
    intro U hU
    obtain ⟨y, hy, -⟩ := accPt_iff_nhds.mp acc U hU
    exact ⟨y, hy.1, hy.2.1⟩
  have small (k : ℕ) : ∃ y ∈ H, y ≠ 0 ∧ ‖y‖ < 1 / ((k : ℝ) + 1) := by
    obtain ⟨y, hy, ne⟩ :=
      accPt_iff_nhds.mp acc _ (Metric.ball_mem_nhds x₀ (Nat.one_div_pos_of_nat (n := k)))
    exact ⟨y - x₀, H.sub_mem hy.2.1 mem, sub_ne_zero.mpr ne, by simpa [dist_eq_norm] using hy.1⟩
  choose x xH x0 xlt using small
  have pos (k : ℕ) : 0 < ‖x k‖ := norm_pos_iff.mpr (x0 k)
  have sphere (k : ℕ) : ‖x k‖⁻¹ • x k ∈ Metric.sphere (0 : E) 1 := by
    simp [norm_smul, (pos k).ne']
  have : ProperSpace E := FiniteDimensional.proper_real E
  obtain ⟨v, hWitness, φ, hφ, lim⟩ := (isCompact_sphere (0 : E) 1).tendsto_subseq sphere
  have hNormSubseqTendsto : Filter.Tendsto (fun k => ‖x (φ k)‖) Filter.atTop (nhds 0) :=
    (squeeze_zero (fun k => (pos k).le) (fun k => (xlt k).le)
      tendsto_one_div_add_atTop_nhds_zero_nat).comp hφ.tendsto_atTop
  have zero : v = 0 := by
    refine line v fun t => ?_
    have fourierCoeff :
      Filter.Tendsto (fun k => (⌊t / ‖x (φ k)‖⌋ : ℝ) * ‖x (φ k)‖) Filter.atTop (nhds t) := by
      have lower : Filter.Tendsto (fun k => t - ‖x (φ k)‖) Filter.atTop (nhds t) := by
        simpa using hNormSubseqTendsto.const_sub t
      refine tendsto_of_tendsto_of_tendsto_of_le_of_le lower tendsto_const_nhds (fun k =>
        ?_) fun k => ?_
      · have h := mul_le_mul_of_nonneg_right (Int.sub_one_lt_floor (t / ‖x (φ k)‖)).le
          (pos (φ k)).le
        rwa [sub_mul, div_mul_cancel₀ _ (pos _).ne', one_mul] at h
      · have h := mul_le_mul_of_nonneg_right (Int.floor_le (t / ‖x (φ k)‖)) (pos (φ k)).le
        rwa [div_mul_cancel₀ _ (pos _).ne'] at h
    refine closed.mem_of_tendsto (fourierCoeff.smul lim) (Filter.Eventually.of_forall fun k => ?_)
    have h := H.zsmul_mem (xH (φ k)) ⌊t / ‖x (φ k)‖⌋
    rw [← Int.cast_smul_eq_zsmul ℝ] at h
    simpa [smul_smul, mul_assoc, (pos _).ne'] using h
  simp [zero] at hWitness

theorem rel_index_ne_zero_of_lattice_multiple {g n : ℕ} (n₀ : n ≠ 0) {H Λ : AddSubgroup (RealCoordinatePair (Fin g))}
    (closed : IsClosed (H : Set (RealCoordinatePair (Fin g)))) (line : ∀ v, (∀ t : ℝ, t • v ∈ H) →
      v = 0) (le : Λ ≤ H)
    (lattice : ∀ l, n • integerToRealPair l ∈ Λ) : Λ.relIndex H ≠ 0 := by
  have pos_self_pairing : (0 : ℝ) < n := Nat.cast_pos.mpr (Nat.pos_of_ne_zero n₀)
  have := (finite_inter_compact_of_no_lines closed line (isCompact_closedBall
    (0 : RealCoordinatePair (Fin g)) n)).to_subtype
  have bound (a : ℝ) : |a - n * (⌊a / n⌋ : ℝ)| ≤ n := by
    have h₁ := mul_le_mul_of_nonneg_right (Int.sub_one_lt_floor (a / n)).le pos_self_pairing.le
    have h₂ := mul_le_mul_of_nonneg_right (Int.floor_le (a / n)) pos_self_pairing.le
    rw [sub_mul, div_mul_cancel₀ _ pos_self_pairing.ne', one_mul] at h₁
    rw [div_mul_cancel₀ _ pos_self_pairing.ne'] at h₂
    rw [abs_le]
    constructor <;> linarith
  have : Finite (H ⧸ Λ.addSubgroupOf H) := by
    refine Finite.of_surjective
      (fun k : ((H : Set (RealCoordinatePair (Fin g))) ∩ Metric.closedBall 0 n : Set _) =>
        (QuotientAddGroup.mk (⟨k.1, k.2.1⟩ : H) : H ⧸ Λ.addSubgroupOf H)) fun q => ?_
    obtain ⟨x, rfl⟩ := QuotientAddGroup.mk_surjective q
    let l : (Fin g → ℤ) × (Fin g → ℤ) := (fun i => ⌊x.1.1 i / n⌋, fun i => ⌊x.1.2 i / n⌋)
    refine ⟨⟨x.1 - n • integerToRealPair l, H.sub_mem x.2 (le (lattice l)), ?_⟩, ?_⟩
    · rw [mem_closedBall_zero_iff, Prod.norm_def, max_le_iff]
      refine ⟨(pi_norm_le_iff_of_nonneg pos_self_pairing.le).mpr fun i => ?_,
        (pi_norm_le_iff_of_nonneg pos_self_pairing.le).mpr fun i => ?_⟩
      · simpa [integerToRealPair, l] using bound (x.1.1 i)
      · simpa [integerToRealPair, l] using bound (x.1.2 i)
    · rw [QuotientAddGroup.eq, AddSubgroup.mem_addSubgroupOf]
      simpa using lattice l
  exact AddSubgroup.index_ne_zero_of_finite

end Reduction24

end

section

open ArithBounds.CoordinateBoundParameters
namespace Reduction24

open Matrix

variable {g c N q δ : ℕ} {Ω : Matrix (Fin g) (Fin g) ℂ} {Ω' : Matrix (Fin c) (Fin c) ℂ}
  {e : RealCoordinatePair (Fin g) →ₗ[ℝ] RealCoordinatePair (Fin g)} {T : RealCoordinatePair (Fin c) →ₗ[ℝ] RealCoordinatePair
    (Fin g)} {Λ : AddSubgroup (RealCoordinatePair (Fin g))}

private theorem linearIndependent_characters {ι : Type} (y : ι → RealCoordinatePair (Fin g))
    (hy : ∀ i j, y i - y j ∈ symplecticDual Λ → i = j) :
    LinearIndependent ℂ fun i (l : Λ) => expPiI (2 * symplecticPairing3 (y i) l.1) := by
  let χ : ι → Multiplicative Λ →* ℂ := fun i =>
    { toFun := fun l => expPiI (2 * symplecticPairing3 (y i) l.toAdd.1)
      map_one' := by simp [symplecticPairing3, expPiI]
      map_mul' := fun l l' => by simp [symplectic_add_right, mul_add, exp_pi_i_add] }
  suffices inj :
    Function.Injective χ from (linearIndependent_monoidHom (Multiplicative Λ) ℂ).comp χ inj
  refine fun i j e => hy i j fun l hl =>
    is_integer_of_exp_two_pi_i_eq_one (r := symplecticPairing3 (y i - y j) l) ?_
  have e' : expPiI (2 * symplecticPairing3 (y i) l) = expPiI (2 * symplecticPairing3 (y j) l) := by
    simpa only [χ, MonoidHom.coe_mk, OneHom.coe_mk, toAdd_ofAdd] using DFunLike.congr_fun e
      (.ofAdd ⟨l, hl⟩)
  have sum : ((2 * symplecticPairing3 (y i - y j) l : ℝ) : ℂ) + 2 * symplecticPairing3
    (y j) l = 2 * symplecticPairing3 (y i) l := by
    rw [sub_eq_add_neg, symplectic_add_left, symplectic_neg_left]
    push_cast
    ring
  exact mul_right_cancel₀ (exp_pi_i_ne_zero _) ((exp_pi_i_add _ _).symm.trans
    ((congrArg expPiI sum).trans (e'.trans (one_mul _).symm)))

private noncomputable def scaledIntegerToReal (g δ : ℕ) : (Fin g → ℤ) × (Fin g → ℤ) →+ RealCoordinatePair (Fin g) :=
  .mk' (fun l => (δ : ℝ)⁻¹ • integerToRealPair l) fun l l' => by rw [lattice_cast_add, smul_add]

private theorem index_nsmul_range_eq_pow (g δ : ℕ) :
    (nsmulAddMonoidHom (α := (Fin g → ℤ) × (Fin g → ℤ)) δ).range.index = δ ^ (2 * g) := by
  simp [AddSubgroup.index_range_nsmul, two_mul]

private theorem standard_lattice_le_symplectic_dual (le : Λ ≤ integerLattice3 g) :
    integerLattice3 g ≤ symplecticDual Λ := by
  rintro _ ⟨l, rfl⟩ y hy
  obtain ⟨l', rfl⟩ := le hy
  exact ⟨_, symplectic_lattice_pair l l'⟩

private theorem relIndex_mul_index_eq_pow (δ₀ : δ ≠ 0) (le : Λ ≤ integerLattice3 g)
    (exponent : ∀ l, δ • integerToRealPair l ∈ Λ) :
    (integerLattice3 g).relIndex (symplecticDual Λ) * ((symplecticDual Λ).comap (scaledIntegerToReal g δ)).index =
      δ ^ (2 * g) := by
  have δ₁ : (δ : ℝ) ≠ 0 := Nat.cast_ne_zero.2 δ₀
  have h₁ : symplecticDual Λ ≤ (scaledIntegerToReal g δ).range := fun y hy => by
    obtain ⟨l, hl⟩ :=
      exists_int_pair_of_integral_symp2 (x := (δ : ℝ) • y) fun l =>
      (hy _ (exponent l)).elim fun n e => ⟨-n, by
      rw [symplectic_smul_right, ← symplectic_smul_left, symplectic_skew,
        Nat.cast_smul_eq_nsmul, e, Int.cast_neg]⟩
    exact ⟨l, ((eq_inv_smul_iff₀ δ₁).2 hl).symm⟩
  have h₂ : (integerLattice3 g).comap (scaledIntegerToReal g δ) = (nsmulAddMonoidHom δ).range := by
    refine AddSubgroup.ext fun m => exists_congr fun l => ((eq_inv_smul_iff₀ δ₁).trans ?_)
    simp only [AddMonoidHom.mk'_apply, nsmulAddMonoidHom_apply, integerToRealPair, Prod.ext_iff,
      funext_iff, Prod.smul_fst,
      Prod.smul_snd, Pi.smul_apply, smul_eq_mul, nsmul_eq_mul]
    norm_cast
  rw [← index_nsmul_range_eq_pow, ← h₂,
    ← AddSubgroup.relIndex_mul_index (AddSubgroup.comap_mono (standard_lattice_le_symplectic_dual le)),
    AddSubgroup.relIndex_comap, AddSubgroup.map_comap_eq_self h₁]

theorem card_le_of_linearIndependent_thetaForms (h : IsPeriodMatrix Ω) (hN : Even N) (N₀ : N ≠ 0) (q₀ : q ≠ 0) (δ₀ : δ ≠ 0)
    (le : Λ ≤ integerLattice3 g)
    (exponent : ∀ l, δ • integerToRealPair l ∈ Λ) {α : Type} [Fintype α] {F : α → RealCoordinatePair (Fin g) →
      ℂ} (hTranslate6 : ∀ i, IsThetaForm Ω q (F i))
    (period : ∀ i, ∀ l ∈ Λ, twisted_translate q ((N : ℝ) • l) (F i) = F i)
      (hi : LinearIndependent ℂ F) :
    Fintype.card α ≤ (q * N ^ 2) ^ g * (integerLattice3 g).relIndex (symplecticDual Λ) := by
  classical
  have q₁ : (q : ℂ) ≠ 0 := Nat.cast_ne_zero.2 q₀
  have N₁ : (N : ℂ) ≠ 0 := Nat.cast_ne_zero.2 N₀
  have δ₁ : (δ : ℝ) ≠ 0 := Nat.cast_ne_zero.2 δ₀
  have index := relIndex_mul_index_eq_pow δ₀ le exponent
  set D := (symplecticDual Λ).comap (scaledIntegerToReal g δ)
  have D₀ : D.index ≠ 0 := right_ne_zero_of_mul (index ▸ pow_ne_zero _ δ₀)
  let := AddSubgroup.fintypeOfIndexNeZero D₀
  let y : _ ⧸ D → RealCoordinatePair (Fin g) := fun x => scaledIntegerToReal g δ x.out
  let G : (_ ⧸ D) × α → RealCoordinatePair (Fin g) → ℂ :=
    fun p => twisted_translate q ((q * N : ℝ)⁻¹ • y p.1) (F p.2)
  have basic_orbit_sum_eigenidentity : ∀ p, ∀ l ∈ Λ, twisted_translate q ((N : ℝ) • l) (G p) = expPiI
    (2 * symplecticPairing3 (y p.1) l) • G p := fun p l hl => by
    simp only [G]
    conv_rhs => rw [← period p.2 l hl]
    rw [twisted_translate_comp, twisted_translate_comp, smul_smul, ← exp_pi_i_add,
      add_comm ((N : ℝ) • l), symplectic_skew ((N : ℝ) • l), symplectic_smul_left,
      symplectic_smul_right]
    congr 2
    push_cast
    field_simp
    ring
  have sec : ∀ p, PeriodicThetaForm (N * δ) Ω q (G p) := fun p => ⟨(hTranslate6 p.2).twisted_translate h _, fun l => by
    rw [Nat.cast_mul, mul_smul, Nat.cast_smul_eq_nsmul ℝ δ, basic_orbit_sum_eigenidentity p _ (exponent l),
      ← Nat.cast_smul_eq_nsmul ℝ δ,
      show y p.1 = (δ : ℝ)⁻¹ • integerToRealPair p.1.out from rfl, symplectic_smul_left,
        symplectic_smul_right, inv_mul_cancel_left₀ δ₁,
      symplectic_lattice_pair, Complex.ofReal_intCast, exp_pi_i_two_mul_int,
        one_smul]⟩
  have indep : LinearIndependent ℂ G := Fintype.linearIndependent_iff.2 fun c hc => by
    have χ := linearIndependent_characters (Λ := Λ) y fun x x' e => by
      rw [← x.out_eq, ← x'.out_eq]
      exact (QuotientAddGroup.eq.2 (by rwa [AddSubgroup.mem_comap, neg_add_eq_sub, map_sub])).symm
    have zero : ∀ a x, ∑ i, c (x, i) * G (x, i) a = 0 :=
      fun a => Fintype.linearIndependent_iff.1 χ _ (funext fun l => by
      have e := congrArg (expPiI (q * symplecticPairing3 ((N : ℝ) • l.1) a) * ·)
        (congrFun hc (a + (N : ℝ) • l.1))
      have e' : ∀ p, expPiI (q * symplecticPairing3 ((N : ℝ) • l.1) a) * G p
        (a + (N : ℝ) • l.1) = expPiI (2 * symplecticPairing3 (y p.1) l) * G p a :=
        fun p => congrFun (basic_orbit_sum_eigenidentity p l l.2) a
      simp only [Finset.sum_apply, Pi.smul_apply, smul_eq_mul, Finset.mul_sum,
        mul_left_comm (expPiI _), e',
        Fintype.sum_prod_type, Pi.zero_apply, mul_zero] at e
      simpa only [Finset.sum_apply, Pi.smul_apply, smul_eq_mul, Finset.sum_mul, mul_assoc,
        mul_comm (G _ a),
        Pi.zero_apply] using e)
    rintro ⟨x, i⟩
    refine Fintype.linearIndependent_iff.1 hi (fun i => c (x, i)) (funext fun a => ?_) i
    have e := zero (a - (q * N : ℝ)⁻¹ • y x) x
    simp only [G, twisted_translate, sub_add_cancel, mul_left_comm (c _), ← Finset.mul_sum] at e
    simpa using (mul_eq_zero.1 e).resolve_left (exp_pi_i_ne_zero _)
  have count := PeriodicThetaForm.card_le_of_linearIndependent3 h (hN.mul_right δ) (mul_ne_zero N₀ δ₀) q₀ sec indep
  rw [Fintype.card_prod, ← Nat.card_eq_fintype_card, ← AddSubgroup.index, Fintype.card_fin,
    mul_pow N, ← mul_assoc,
    mul_pow, ← pow_mul, ← index, ← mul_assoc, mul_comm D.index] at count
  exact Nat.le_of_mul_le_mul_right count D₀.bot_lt

theorem relIndex_dual_sq_le (δ₀ : δ ≠ 0) (le : Λ ≤ integerLattice3 g) (exponent : ∀ l,
    δ • integerToRealPair l ∈ Λ) :
    (integerLattice3 g).relIndex (symplecticDual Λ) ≠ 0 ∧
      (integerLattice3 g).relIndex (symplecticDual Λ) ^ 2 ≤ Λ.relIndex (symplecticDual Λ) := by
  have h₁ := left_ne_zero_of_mul ((relIndex_mul_index_eq_pow δ₀ le exponent).trans_ne
    (pow_ne_zero _ δ₀))
  have h₂ : Λ.relIndex (integerLattice3 g) ≠ 0 := by
    rw [integerLattice3, ← AddSubgroup.index_comap]
    refine ne_zero_of_dvd_ne_zero ((index_nsmul_range_eq_pow g δ).trans_ne (pow_ne_zero _ δ₀))
      (AddSubgroup.index_dvd_of_le ?_)
    rintro _ ⟨l, rfl⟩
    rw [AddSubgroup.mem_comap, nsmulAddMonoidHom_apply, map_nsmul]
    exact exponent l
  refine ⟨h₁, ?_⟩
  rw [← AddSubgroup.relIndex_mul_relIndex _ _ _ le (standard_lattice_le_symplectic_dual le), sq]
  refine Nat.mul_le_mul_right _ ?_
  let := AddSubgroup.fintypeOfIndexNeZero h₁
  let := AddSubgroup.fintypeOfIndexNeZero h₂
  let L := integerLattice3 g
  have χ := linearIndependent_characters (Λ := L) (fun x : symplecticDual Λ ⧸ L.addSubgroupOf _ =>
    x.out.1) fun x x' e => by
    rw [← x.out_eq, ← x'.out_eq]
    obtain ⟨l, hl⟩ := exists_int_pair_of_integral_symp2 fun l => (e _ ⟨l, rfl⟩).elim fun n e =>
      ⟨-n, by
      rw [symplectic_skew, Int.cast_neg, ← e]
      rfl⟩
    refine (QuotientAddGroup.eq.2 (AddSubgroup.mem_addSubgroupOf.2 ?_)).symm
    exact ⟨l, by simpa [neg_add_eq_sub] using hl.symm⟩
  have indep : LinearIndependent ℂ fun (x : symplecticDual Λ ⧸ L.addSubgroupOf _)
    (z : L ⧸ Λ.addSubgroupOf L) =>
      expPiI (2 * symplecticPairing3 x.out.1 z.out.1) := by
    refine .of_comp (LinearMap.funLeft ℂ ℂ QuotientAddGroup.mk) ?_
    convert χ using 1
    funext x l
    obtain ⟨m, hm⟩ := QuotientAddGroup.mk_out_eq_add (Λ.addSubgroupOf L) l
    obtain ⟨n, hn⟩ := x.out.2 _ m.2
    refine exp_pi_i_eq_of_add_two_int n ?_
    rw [hm, AddSubgroup.coe_add, symplectic_add_right,
      show symplecticPairing3 x.out.1 m.1.1 = n from hn]
    push_cast
    ring
  simpa only [Module.finrank_fintype_fun_eq_card, ← Nat.card_eq_fintype_card, AddSubgroup.relIndex,
    AddSubgroup.index]
    using indep.fintype_card_le_finrank

end Reduction24

end
