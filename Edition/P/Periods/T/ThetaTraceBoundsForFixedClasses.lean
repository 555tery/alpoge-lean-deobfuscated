/- Reading edition
Combines trace tangent height estimates with separation and divisibility hypotheses to
bound the number of fixed classes in an arithmetic theta system.
-/

import P.Periods.T.ThetaRelationsAndHeightCounting
import P.Periods.H.HeightBoundsViaDenseSequences
import P.Periods.T.ThetaTangentMinorsCriterion
import P.Periods.T.TraceDualMinorAndProductHeights
import P.Periods.B.BihomogeneousThetaDeterminantSystem

section

open ArithBounds.NumberFieldHeights3 ArithBounds.CoordinateBoundParameters
namespace Reduction24

open Height Module

variable {g k N c c' : ℕ} {L κ : Type} [Field L] [NumberField L] [IsGalois ℚ L] [Fintype κ]
    {δ ω : κ → L} {i : L →+* ℂ}
  {X : GaloisThetaSystem g k ⊤} (D : X.GaloisFormFamily N i) {a a' : RealCoordinatePair (Fin g)}
    {p y : BoundedCoordinatePair (Fin g) N → L}

private theorem isPeriodicThetaForm_prod {α : Type} {Ω : Matrix (Fin g) (Fin g) ℂ}
    {Λ : AddSubgroup (RationalCoordinatePair (Fin g))} {q : ℕ}
    {F : α → RealCoordinatePair (Fin g) → ℂ} (h : ∀ s, IsPeriodicThetaForm Ω Λ q (F s)) (t : Finset α) :
    IsPeriodicThetaForm Ω Λ (t.card * q) fun a => ∏ s ∈ t, F s a := by
  classical
  induction t using Finset.induction_on with
  | empty =>
    exact ⟨⟨fun _ => 1, differentiable_const _, fun a => by
      simp [expPiI]⟩, fun l _ => funext fun a => by simp [twisted_translate, expPiI]⟩
  | insert s t hs ih =>
    simp only [Finset.prod_insert hs, Finset.card_insert_of_notMem hs, add_mul, one_mul,
      add_comm (_ * q)]
    exact (h s).mul ih

open Classical in
private noncomputable def extendByIdentity3 {β : Type} (J : {s : L ≃ₐ[ℚ] L // s ≠ 1} →
    β) (b : β) (s : L ≃ₐ[ℚ] L) : β :=
  if h : s = 1 then b else J ⟨s, h⟩

omit [IsGalois ℚ L] in
open Classical in
private theorem prod_extendByIdentity {β : Type} (F : (L ≃ₐ[ℚ] L) → β → ℂ) (J : {s : L ≃ₐ[ℚ] L // s ≠ 1} →
    β) (b : β) :
    ∏ s, F s (extendByIdentity3 J b s) = F 1 b * ∏ s, F s.1 (J s) := by
  rw [Fintype.prod_eq_mul_prod_subtype_ne _ 1, extendByIdentity3, dite_eq_left rfl]
  exact congrArg _ (Finset.prod_congr rfl fun s _ => by rw [extendByIdentity3, dite_eq_right s.2])

namespace GaloisThetaSystem.GaloisFormFamily

theorem isLatticeSection_conjugate_prod (u : L ≃ₐ[ℚ] L) (J : (L ≃ₐ[ℚ] L) → BoundedCoordinatePair (Fin g) N) :
    IsPeriodicThetaForm X.Ω X.lattice (finrank ℚ L * N ^ 2) fun a => ∏ s, D.form (u * s) (J s) a := by
  rw [← IsGalois.card_aut_eq_finrank, Nat.card_eq_fintype_card]
  exact isPeriodicThetaForm_prod (fun s => D.latticeSection_product_integral (u * s) (J s)) _

omit [Fintype κ] in
theorem trace_is_lattice_section (δ : κ → L) (v) :
    IsPeriodicThetaForm X.Ω X.lattice (finrank ℚ L * N ^ 2) (D.trace δ v) := by
  have := (latticeSectionSpace X.Ω X.lattice (finrank ℚ L * N ^ 2)).sum_mem (t := Finset.univ) fun u _ =>
    (latticeSectionSpace _ _ _).smul_mem (i (u (δ v.1))) (D.isLatticeSection_conjugate_prod u v.2)
  convert this using 1
  refine Iff.of_eq (congrArg _ (funext fun a => ?_))
  simp [trace]

omit [Fintype κ] in
theorem trace_matches_class_value (δ : κ → L) (hp : ∀ s : L ≃ₐ[ℚ] L, RepresentsPoint3 i (s ∘ p) fun b =>
    D.form s b a) :
    RepresentsPoint3 (algebraMap ℚ ℂ) (log_form_combination_descent δ p) (D.trace δ · a) := by
  choose e e₀ he using hp
  refine ⟨∏ s, e s, Finset.prod_ne_zero_iff.2 fun s _ => e₀ s, funext fun v => ?_⟩
  have h : algebraMap ℚ ℂ (log_form_combination_descent δ p v) = i (algebraMap ℚ L (log_form_combination_descent δ p v)) := by simp
  rw [Pi.smul_apply, Function.comp_apply, h, log_form_combination_descent, trace_eq_sum_automorphisms, map_sum,
    smul_eq_mul,
    Finset.mul_sum]
  refine Finset.sum_congr rfl fun u _ => ?_
  simp only [fun s b => congrFun (he s) b, Pi.smul_apply, smul_eq_mul, Function.comp_apply,
    Finset.prod_mul_distrib,
    map_mul, map_prod, AlgEquiv.mul_apply]
  rw [← Equiv.prod_comp (Equiv.mulLeft u) e]
  exact mul_left_comm _ _ _

private noncomputable def conjugateJetMatrix (a : RealCoordinatePair (Fin g)) (u : L ≃ₐ[ℚ] L) :
    Matrix ((L ≃ₐ[ℚ] L) → BoundedCoordinatePair (Fin g) N) (Option (Fin g)) ℂ :=
  jetMatrix2 (fun J x => ∏ s, D.form (u * s) (J s) x) a

omit [Fintype κ] in
private theorem firstJetMatrix_trace (δ : κ → L) (a : RealCoordinatePair (Fin g)) : jetMatrix2 (D.trace δ) a =
    Matrix.of fun v j => ∑ u : L ≃ₐ[ℚ] L, i (u (δ v.1)) * D.conjugateJetMatrix a u v.2 j := by
  ext v j
  exact firstJetMatrix_weighted_sum (φ := fun u (v : κ × ((L ≃ₐ[ℚ] L) → BoundedCoordinatePair (Fin g) N)) x => ∏ s,
    D.form (u * s) (v.2 s) x)
    (fun u v => (D.isLatticeSection_conjugate_prod u v.2).1) (fun u v => i (u (δ v.1))) a v j

omit [IsGalois ℚ L] in
open Classical in
private theorem exists_jet_minor_eq_tangent (N₀ : N ≠ 0) (a : RealCoordinatePair (Fin g)) :
    ∃ e : ℂ, e ≠ 0 ∧ ∀ J I,
    rowMinor (D.conjugateJetMatrix a 1) (fun t => extendByIdentity3 J (I t)) =
      (∏ s, D.form s.1 (J s) a) ^ (g + 1) * (e * jetMinor N X.Ω ((N : ℝ) • a) I) := by
  obtain ⟨e, e₀, he⟩ := firstJet_scaled_eq_smul_tangent X.isPeriodMatrix N₀ a
  refine ⟨e, e₀, fun J I => ?_⟩
  have h := congrFun (alternating_sum_firstJet_mul (fun b => (D.latticeSection_product_integral 1 b).1)
    (isPeriodicThetaForm_prod (fun s => D.latticeSection_product_integral s.1 (J s)) Finset.univ).1 a) I
  rw [show D.form 1 = fun b x => thetaCoordinate2 N X.Ω ((N : ℝ) • x) b from funext₂ D.triple_form_one, he] at h
  refine Eq.trans (congrArg Matrix.det ?_) h
  ext t j
  simp only [conjugateJetMatrix, jetMatrix2, Matrix.submatrix_apply, Matrix.of_apply, one_mul, ← D.triple_form_one,
    fun x => prod_extendByIdentity fun s b => D.form s b x]

theorem trace_jet_minors_ne_zero (h : BoundedTraceDualFamily c δ ω) (N₀ : N ≠ 0) (hN : Even N) (ne : ∀ s, ∃ b,
    D.form s b a ≠ 0) :
    rowMinor (jetMatrix2 (D.trace δ) a) ≠ 0 := by
  classical
  choose J hIndexJ using ne
  obtain ⟨e, e₀, he⟩ := D.exists_jet_minor_eq_tangent N₀ a
  obtain ⟨I, hI⟩ := Function.ne_iff.1 (even_level_theta_tangent_nonzero N₀ hN X.Ω X.isPeriodMatrix ((N : ℝ) • a))
  rw [firstJetMatrix_trace]
  refine h.trace_minors_ne_zero i (Function.ne_iff.2 ⟨fun t => extendByIdentity3 (fun s => J s.1) (I t), ?_⟩)
  rw [he]
  exact mul_ne_zero (pow_ne_zero _ (Finset.prod_ne_zero_iff.2 fun s _ => hIndexJ s)) (mul_ne_zero e₀ hI)

omit [IsGalois ℚ L] in
private theorem weighted_trace_sum_eq_product (h : BoundedTraceDualFamily c δ ω) (J a) :
    ∑ j, i (ω j) * D.trace δ (j, J) a = ∏ s, D.form s (J s) a := by
  classical
  have key (u : L ≃ₐ[ℚ] L) : ∑ j, i (ω j) * i (u (δ j)) = if u = 1 then 1 else 0 := by
    refine (h.sum_eq i (i.comp u)).trans (if_congr ⟨fun e => AlgEquiv.ext fun x => ?_, fun e =>
      ?_⟩ rfl rfl)
    · exact i.injective (DFunLike.congr_fun e x).symm
    · rw [e]
      rfl
  simp only [trace, Finset.mul_sum, ← mul_assoc]
  rw [Finset.sum_comm]
  simp [← Finset.sum_mul, key]

omit [IsGalois ℚ L] in
theorem theta_proportional_of_trace (h : BoundedTraceDualFamily c δ ω) (ne : ∀ s, ∃ b, D.form s b a ≠ 0) {z : ℂ}
    (e : (D.trace δ · a) = z • (D.trace δ · a')) :
    ∃ z' : ℂ, thetaCoordinate2 N X.Ω ((N : ℝ) • a) = z' • thetaCoordinate2 N X.Ω ((N : ℝ) • a') := by
  classical
  choose J hIndexJ using ne
  have E₀ : ∏ s : {s : L ≃ₐ[ℚ] L // s ≠ 1}, D.form s.1 (J s) a ≠ 0 :=
    Finset.prod_ne_zero_iff.2 fun s _ => hIndexJ s
  refine ⟨z * (∏ s : {s : L ≃ₐ[ℚ] L // s ≠ 1},
    D.form s.1 (J s) a') / ∏ s : {s : L ≃ₐ[ℚ] L // s ≠ 1}, D.form s.1 (J s) a,
    funext fun b => ?_⟩
  have h₁ := D.weighted_trace_sum_eq_product h (extendByIdentity3 (fun s => J s.1) b) a
  simp only [fun v => congrFun e v, Pi.smul_apply, smul_eq_mul, mul_left_comm _ z, ← Finset.mul_sum,
    D.weighted_trace_sum_eq_product h, prod_extendByIdentity fun s b => D.form s b a, prod_extendByIdentity fun s b => D.form s b a',
      D.triple_form_one] at h₁
  rw [Pi.smul_apply, smul_eq_mul, div_mul_eq_mul_div, eq_div_iff E₀, ← h₁]
  ring

theorem trace_tangent_height_lower_bound (h : BoundedTraceDualFamily c δ ω) (N₀ : N ≠ 0) (hN : Even N) (auxiliary_structure_of_components : ThetaTangentHeightInequality g N c')
    (hy : RepresentsPoint3 i y (thetaNullValue N X.Ω)) (hp : ∀ s : L ≃ₐ[ℚ] L, RepresentsPoint3 i (s ∘ p) fun b =>
      D.form s b a) {π}
    (hπ : RepresentsPoint3 (algebraMap ℚ ℂ) π (rowMinor (jetMatrix2 (D.trace δ) a))) :
    logHeight y / finrank ℚ L - (c' + (g + 1) * ((Fintype.card κ + finrank ℚ L) * c) : ℕ) +
      (g + 1) * logHeight (log_form_combination_descent δ p) ≤ logHeight π := by
  classical
  rw [firstJetMatrix_trace] at hπ
  obtain ⟨Y, ⟨u, u₀, hu⟩, hY⟩ := h.exists_minor_coords_of_rat_trace i (D.conjugateJetMatrix a) hπ
  obtain ⟨e, e₀, he⟩ := D.exists_jet_minor_eq_tangent N₀ a
  have hx : RepresentsPoint3 i p (thetaCoordinate2 N X.Ω ((N : ℝ) • a)) := by simpa only [D.triple_form_one] using! hp 1
  choose f f₀ hf using hp
  have t₀ := even_level_theta_tangent_nonzero N₀ hN X.Ω X.isPeriodMatrix ((N : ℝ) • a)
  have p₀ : p ≠ 0 := by
    rintro rfl
    obtain ⟨r, -, hr⟩ := hx
    refine t₀ (funext fun I => Matrix.det_eq_zero_of_column_eq_zero none fun t => ?_)
    simpa [thetaCoordinate2] using congrFun hr (I t)
  obtain ⟨b, hb⟩ := Function.ne_iff.1 p₀
  let E (J : {s : L ≃ₐ[ℚ] L // s ≠ 1} → BoundedCoordinatePair (Fin g) N) : L :=
    ∏ s : {s : L ≃ₐ[ℚ] L // s ≠ 1}, s.1 (p (J s))
  have E₀ : E (fun _ => b) ≠ 0 := Finset.prod_ne_zero_iff.2 fun s _ => by simpa using hb
  have F₀ : ∏ s : {s : L ≃ₐ[ℚ] L // s ≠ 1}, f s.1 ≠ 0 := Finset.prod_ne_zero_iff.2 fun s _ => f₀ s
  have h₁ (J I) : u * i (Y fun t => extendByIdentity3 J (I t)) =
      ((∏ s : {s : L ≃ₐ[ℚ] L // s ≠ 1}, f s.1) * i (E J)) ^ (g + 1) *
        (e * jetMinor N X.Ω ((N : ℝ) • a) I) := by
    refine (congrFun hu _).symm.trans ((he J I).trans ?_)
    simp only [fun s b => congrFun (hf s) b, Pi.smul_apply, smul_eq_mul, Function.comp_apply,
      Finset.prod_mul_distrib,
      E, map_prod]
  let w (I : Option (Fin g) → BoundedCoordinatePair (Fin g) N) : L :=
    (Y fun t => extendByIdentity3 (fun _ => b) (I t)) / E (fun _ => b) ^ (g + 1)
  have h₂ (I) : jetMinor N X.Ω ((N : ℝ) • a) I =
      u / ((∏ s : {s : L ≃ₐ[ℚ] L // s ≠ 1}, f s.1) ^ (g + 1) * e) * i (w I) := by
    have := (map_ne_zero i).2 E₀
    rw [map_div₀, map_pow, div_mul_div_comm, h₁, mul_pow]
    field_simp
  have w₀ : w ≠ 0 := fun z => t₀ (funext fun I => by simp [h₂, z])
  have h₃ (J I) : (Y fun t => extendByIdentity3 J (I t)) = (E ^ (g + 1)) J * w I := by
    refine i.injective (mul_left_cancel₀ u₀ ?_)
    rw [h₁, h₂, map_mul, Pi.pow_apply, map_pow, mul_pow]
    field_simp
  have d₀ : (0 : ℝ) < finrank ℚ L := Nat.cast_pos.2 finrank_pos
  have h₄ : logHeight E + logHeight p = finrank ℚ L * logHeight p := by
    have k (s : L ≃ₐ[ℚ] L) : logHeight (fun b => s (p b)) = logHeight p :=
      (div_left_inj' d₀.ne').1 (normalized_log_height_map (s : L →+* L) p)
    rw [← IsGalois.card_aut_eq_finrank, Nat.card_eq_fintype_card, ← nsmul_eq_mul,
      ← Finset.card_univ, ← Finset.sum_const,
      Fintype.sum_eq_add_sum_subtype_ne _ 1, add_comm,
      logHeight_fun_prod_eq (x := fun (s : {s : L ≃ₐ[ℚ] L // s ≠ 1}) b => s.1 (p b))
        fun s => Function.ne_iff.2 ⟨b, by simpa using hb⟩]
    simp only [k]
  have h₅ := logHeight_comp_le (fun (q : (_ → BoundedCoordinatePair (Fin g) N) × (_ →
    BoundedCoordinatePair (Fin g) N)) t => extendByIdentity3 q.1 (q.2 t)) Y
  simp only [Function.comp_def, h₃] at h₅
  rw [logHeight_fun_mul_eq (Function.ne_iff.2 ⟨fun _ => b, pow_ne_zero _ E₀⟩) w₀,
    logHeight_pow] at h₅
  have h₆ := auxiliary_structure_of_components L i X.Ω _ y p w X.isPeriodMatrix hy hx ⟨_,
    div_ne_zero u₀ (mul_ne_zero (pow_ne_zero _ F₀) e₀), funext h₂⟩
  have h₇ := mul_le_mul_of_nonneg_left (h.logHeight_trace_product_le p) (show (0 : ℝ) ≤ finrank ℚ L *
    (g + 1) by positivity)
  rw [sub_add_eq_add_sub, sub_le_iff_le_add, ← le_sub_iff_add_le, div_le_iff₀ d₀]
  rw [Fintype.card_option, Fintype.card_fin] at hY
  push_cast at h₅ h₇ hY ⊢
  linear_combination h₅ + h₆ + h₇ + hY - (g + 1) * h₄

end GaloisThetaSystem.GaloisFormFamily

end Reduction24

end

section

open ArithBounds.EffectiveBounds ArithBounds.CoordinateBoundParameters
namespace Reduction24

open Height Module

variable {e : ℕ → ℕ} {C : ℕ → ℕ → ℕ} {g k N c r d n : ℕ}

theorem GaloisThetaSystem.VanishingOnFixedImpliesZero2.encard_le_bound (coneMetricMatrix : HeightFunctions.EliminationBound e C) (auxiliary_structure_of_components : ThetaTangentHeightInequality g N c)
    (N₀ : N ≠ 0) (hN : 8 ∣ N)
    {X : GaloisThetaSystem g k ⊤} (sep : X.VanishingOnFixedImpliesZero2 r) (r₀ : r ≠ 0) (hd : d = fixedClassDegreeFactorial g k N)
    (hn : n = fixedClassDimensionBound g k N d) (hr : (separationFactorialArgument e N d n).factorial ∣ r) :
      X.fixedPoints2.encard ≤ ((2 * 3 ^ fixedClassHeightExponent g d n c
      (∑ m ∈ Finset.range (iteratedDegreeCutoff e n (dimensionGrowthFactor n * d + 1)),
        C m 1) + 1) ^ n * (k * N * k) ^ (2 * g) : ℕ) := by
  classical
  have even : Even N := even_iff_two_dvd.2 ((by norm_num : 2 ∣ 8).trans hN)
  obtain ⟨L, _, _, _, i, deg, ⟨D⟩⟩ := X.exists_bounded_finite_data N₀ even
  rw [← hd] at deg
  have d₀ : 0 < finrank ℚ L := finrank_pos
  obtain ⟨δ, ω, frame⟩ := exists_bounded_trace_dual_family L
  have hF : quadraticFactorialBound (finrank ℚ L) ≤ quadraticFactorialBound d := by
    unfold quadraticFactorialBound
    gcongr
  choose a ha using fun m : X.fixedPoints2 => QuotientAddGroup.mk_surjective m.1
  choose p hp using D.value
  have point (b) (hb) : RepresentsPoint3 i (p b hb) (thetaCoordinate2 N X.Ω ((N : ℝ) • rationalToRealPair b)) :=
    (hp b hb 1).imp fun _ h => ⟨h.1, (funext (D.triple_form_one · (rationalToRealPair b))).symm.trans h.2⟩
  have ne (b : RationalCoordinatePair (Fin g)) (hb : (b : RationalCoordinatePair (Fin g) ⧸ X.lattice) ∈ X.fixedPoints2) (s) :
    ∃ l, D.form s l (rationalToRealPair b) ≠ 0 := by
    obtain ⟨κ, -, h⟩ := point b hb
    obtain ⟨κ', hNonzero55, h'⟩ := hp b hb s
    obtain ⟨l, hl⟩ := Function.ne_iff.1 (thetaCoordinates_ne_zero X.isPeriodMatrix even N₀ ((N : ℝ) • rationalToRealPair b))
    exact ⟨l, (congrFun h' l).trans_ne (mul_ne_zero hNonzero55 fun z => hl (by
      simpa [h] using .inr (by simpa using z)))⟩
  have zero : ((0 : RationalCoordinatePair (Fin g)) : RationalCoordinatePair (Fin g) ⧸ X.lattice) ∈ X.fixedPoints2 :=
    fun σ => map_zero _
  have hy : RepresentsPoint3 i (p 0 zero) (thetaNullValue N X.Ω) := by
    convert point 0 zero using 1
    funext b
    rw [theta_coord_eq_translate X.isPeriodMatrix, show rationalToRealPair (0 : RationalCoordinatePair (Fin g)) = 0 by
      ext <;> simp [rationalToRealPair]]
    simp [twisted_translate, thetaNullValue, symplecticPairing3, exp_pi_i_zero]
  choose J hIndexJ using ne 0 zero
  have hE := D.isLatticeSection_conjugate_prod 1 J
  simp only [one_mul] at hE
  have E₀ : (fun x => ∏ s, D.form s (J s) x) ≠ 0 :=
    fun z => Finset.prod_ne_zero_iff.2 (fun s _ => hIndexJ s) (congrFun z _)
  have hS (x) (hx : ∏ s, D.form s (J s) x ≠ 0) : x ∈ {x | ∀ s, ∃ b, D.form s b x ≠ 0} := fun s =>
    ⟨_, Finset.prod_ne_zero_iff.1 hx s (Finset.mem_univ s)⟩
  have theta := D.trace_is_lattice_section δ
  have mem (m : X.fixedPoints2) : (a m : RationalCoordinatePair (Fin g) ⧸ X.lattice) ∈ X.fixedPoints2 := ha m ▸ m.2
  have card : Fintype.card ((Fin (finrank ℚ L) ⊕ Fin (finrank ℚ L)) × ((L ≃ₐ[ℚ] L) →
    BoundedCoordinatePair (Fin g) N)) ≤ n := by
    rw [Fintype.card_prod, Fintype.card_sum, Fintype.card_fin, Fintype.card_fun, card_boundedCoordinatePair,
      Fintype.card_eq_nat_card,
      IsGalois.card_aut_eq_finrank, hn, fixedClassDimensionBound, add_assoc]
    exact (Nat.mul_le_mul (by omega) (Nat.pow_le_pow_right (by positivity) deg)).trans le_self_add
  set h := logHeight (p 0 zero) / finrank ℚ L with hh
  have h₀ : 0 ≤ h := div_nonneg (logHeight_nonneg _) (Nat.cast_nonneg _)
  have low (b) (hb) :
    logHeight (log_form_combination_descent δ (p b hb)) ≤ d * h + ((4 ^ g + 1) * d + d * quadraticFactorialBound d : ℕ) := by
    have h₁ := frame.logHeight_trace_product_le (p b hb)
    have h₂ := theta_log_height_le_constant_height X.isPeriodMatrix N₀ hN (by
      obtain ⟨m, m₀, hm⟩ := exists_nsmul_mem_lattice b
      obtain ⟨l, hl⟩ := mem_lattice_iff_real_int_pair.1 hm
      exact_mod_cast torsion_int_smul (a := rationalToRealPair b) ⟨m, l, m₀, .trans (by
        ext <;> simp [rationalToRealPair]) hl⟩ N) (point b hb) hy
    have h₃ : logHeight (p 0 zero) ≤ d * h := by
      rw [← div_mul_cancel₀ (logHeight (p 0 zero)) (Nat.cast_ne_zero.2 d₀.ne'), mul_comm]
      gcongr
    have h₄ := Nat.cast_le (α := ℝ).2 (add_le_add (Nat.mul_le_mul_left (4 ^ g + 1) deg)
      (Nat.mul_le_mul deg hF))
    rw [Nat.cast_add] at h₄
    linarith
  have key := height_gap_mul_le coneMetricMatrix (n := n) (r := dimensionGrowthFactor n * d + 1) (p := fun (x : {x | ∀ s, ∃ b,
    D.form s b x ≠ 0}) l =>
      D.trace δ l x) (fun x => jetMatrix2 (D.trace δ) x) (GaloisThetaSystem.hasSimultaneousNonvanishing_theta theta hE E₀ hS)
    (fun j Q hQ z x => sum_pderiv_mul_firstJet_eq_zero (fun l => (theta l).1) hQ
      (GaloisThetaSystem.eval_eq_zero_of_vanish_on_nonzero theta hE E₀ hQ fun x hx => z ⟨x, hS x hx⟩) x)
    (fun x => D.trace_jet_minors_ne_zero frame N₀ even x.2)
    (fun f => (GaloisThetaSystem.exists_homogeneous_section_relation theta (by positivity) f).imp fun _ q =>
      ⟨q.1, q.2.1, fun x => q.2.2 x⟩) card
    (by
      rw [hn, fixedClassDimensionBound]
      refine le_trans ?_ (le_add_self.trans le_self_add)
      unfold relationDegree2
      gcongr) (hn ▸ le_add_self)
    (t := fun b : {b : RationalCoordinatePair (Fin g) // (b : RationalCoordinatePair (Fin g) ⧸ X.lattice) ∈ X.fixedPoints2} =>
      ⟨rationalToRealPair b, ne b b.2⟩)
    (fun b => D.trace_matches_class_value δ (hp b b.2))
    (fun j hj Q hQ z x => sep.eval_eq_zero r₀ theta hQ (by positivity)
      (Nat.mul_le_mul hj (Nat.mul_le_mul_right _ deg)) hr (fun b hb => z ⟨b, hb⟩) x)
    (η := h - (c + (g + 1) * (3 * d * quadraticFactorialBound d) : ℕ)) (by
      positivity) (fun b => low b b.2) fun b π hπ => by
      refine le_trans ?_ (D.trace_tangent_height_lower_bound frame N₀ even auxiliary_structure_of_components hy (hp b b.2) hπ)
      gcongr
      rw [Fintype.card_sum, Fintype.card_fin]
      omega
  refine (encard_le_of_height_and_torsion (X.encard_torsion_le (mul_ne_zero X.ne_zero N₀))
    (x := fun m => log_form_combination_descent δ (p _ (mem m))) (fun m z => ?_) (fun m => (low _ (mem m)).trans ?_)
    fun m m' z hz =>
      ?_).trans (Nat.cast_le.2 (Nat.mul_le_mul_right _ (Nat.pow_le_pow_right
        (Nat.succ_pos _) card)))
  · obtain ⟨κ, -, hκ⟩ := D.trace_matches_class_value δ (hp _ (mem m))
    obtain ⟨I, hI⟩ := Function.ne_iff.1 (D.trace_jet_minors_ne_zero frame N₀ even (ne _ (mem m)))
    exact hI (Matrix.det_eq_zero_of_column_eq_zero none fun t => (congrFun hκ (I t)).trans
      (show _ = (0 : ℂ) by simp [z]))
  · rw [fixedClassHeightExponent, Nat.cast_add (d * _), Nat.cast_mul d]
    gcongr
    push_cast at key ⊢
    linarith
  · obtain ⟨κ, -, hκ⟩ := D.trace_matches_class_value δ (hp _ (mem m))
    obtain ⟨κ', hNonzero55, hκ'⟩ := D.trace_matches_class_value δ (hp _ (mem m'))
    obtain ⟨z', hz'⟩ := D.theta_proportional_of_trace frame (ne _ (mem m)) (z := κ * z / κ') (a' :=
      rationalToRealPair (a m')) (by
      rw [hκ, hκ', hz]
      funext v
      simp only [Pi.smul_apply, Function.comp_apply, smul_eq_mul, map_mul, eq_ratCast]
      field_simp)
    obtain ⟨l, hl⟩ := eq_add_lattice_of_theta_proportional X.isPeriodMatrix N₀ even hz'
    rw [← ha, ← ha, ← QuotientAddGroup.mk_sub, ← QuotientAddGroup.mk_nsmul,
      QuotientAddGroup.eq_zero_iff, mul_smul]
    refine X.exponent _ (mem_lattice_iff_real_int_pair.2 ⟨l, ?_⟩)
    rw [← sub_eq_iff_eq_add'.2 hl]
    ext <;> simp [rationalToRealPair, mul_sub]

theorem exists_bound8 (f : ℕ × ℕ → ℕ) :
    ∃ m : ℕ → ℕ, (Computable f → Computable m) ∧ ∀ t g k, g + k ≤ t → f (g, k) ≤ m t :=
  ⟨fun t => ((List.range (t + 1)).map fun g => ((List.range (t + 1)).map fun k =>
    f (g, k)).sum).sum,
    fun hf => BasicComputability.computable_list_nat_sum (BasicComputability.computable_list_map (by
      fun_prop) (BasicComputability.computable_list_nat_sum (BasicComputability.computable_list_map (by
        fun_prop)
      (hf.comp ((Computable.snd.comp .fst).pair .snd))))), fun t g k h =>
    (le_sum_map_range (fun k => f (g, k)) (by omega)).trans (le_sum_map_range
      (fun g => ((List.range (t + 1)).map fun k => f (g, k)).sum) (by omega))⟩

end Reduction24

end
