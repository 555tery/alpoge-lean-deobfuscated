/- Reading edition
Identifies directional derivations with differentiation along complex lines, then uses
analytic continuation to prove translation invariance of zero sets and properness of
certain stabilizers.
-/

import Mathlib
import P.AdditionalResults.M.MultiplicityEstimateReduction
import P.AdditionalResults.S.ShiftedCubicsAndStabilizerCoordinates

set_option autoImplicit false
set_option maxSynthPendingDepth 3

namespace CyclicIsogenyBounds.PeriodMethod.MultiplicityGeometry

open CyclicIsogenyBounds.PeriodMethod CyclicIsogenyBounds.PeriodMethod.Z Filter Topology

noncomputable section

theorem period_lattice_countable3 (L : PeriodPair) : (L.lattice : Set ℂ).Countable := by
  have hs : (L.lattice : Set ℂ) ⊆
      Set.range (fun q : ℤ × ℤ => (q.1 : ℂ) * L.ω₁ + (q.2 : ℂ) * L.ω₂) := by
    intro x hx
    obtain ⟨m, n, e⟩ := PeriodPair.mem_lattice.1 hx
    exact ⟨(m, n), e⟩
  exact (Set.countable_range _).mono hs

theorem one_lt_complex_real_rank : 1 < Module.rank ℝ ℂ := by
  rw [Complex.rank_real_complex]
  norm_num

theorem lattice_compl_preconnected (L : PeriodPair) : IsPreconnected (L.lattice : Set ℂ)ᶜ :=
  ((period_lattice_countable3 L).isConnected_compl_of_one_lt_rank one_lt_complex_real_rank).isPreconnected

theorem lattice_compl_open (L : PeriodPair) : IsOpen (L.lattice : Set ℂ)ᶜ :=
  L.isClosed_lattice.isOpen_compl

theorem has_deriv_at_weierstrass_p2 (L : PeriodPair) {w : ℂ} (hw : w ∉ L.lattice) :
    HasDerivAt (PeriodPair.weierstrassP L) (PeriodPair.derivWeierstrassP L w) w := by
  have hd : DifferentiableAt ℂ (PeriodPair.weierstrassP L) w :=
    (L.differentiableOn_weierstrassP w hw).differentiableAt ((lattice_compl_open L).mem_nhds hw)
  have h := hd.hasDerivAt
  rwa [PeriodPair.deriv_weierstrassP] at h

theorem weierstrass_p_not_constant (L : PeriodPair) (c : ℂ) :
    ¬ ∀ w ∉ L.lattice, PeriodPair.weierstrassP L w = c := by
  intro h
  have hOrderZero := L.order_weierstrassP 0 (zero_mem _)
  have heq : PeriodPair.weierstrassP L =ᶠ[𝓝[≠] 0] fun _ => c := by
    filter_upwards [mem_nhdsWithin_of_mem_nhds (L.compl_lattice_sdiff_singleton_mem_nhds 0),
      self_mem_nhdsWithin] with w hw hw0
    refine h w fun hMem => hw ⟨hMem, hw0⟩
  rw [meromorphicOrderAt_congr heq, (analyticAt_const).meromorphicOrderAt_eq] at hOrderZero
  revert hOrderZero
  cases analyticOrderAt (fun _ : ℂ => c) (0 : ℂ) with
  | top =>
    intro hn
    exact absurd hn (by decide)
  | coe n =>
    intro hn
    have : ((n : ℤ) : WithTop ℤ) = ((-2 : ℤ) : WithTop ℤ) := by simpa using hn
    have := WithTop.coe_injective this
    omega

theorem has_deriv_at_deriv_weierstrass_p4 (L : PeriodPair) {w : ℂ} (hw : w ∉ L.lattice) :
    HasDerivAt (PeriodPair.derivWeierstrassP L)
      (6 * PeriodPair.weierstrassP L w ^ 2 - L.g₂ / 2) w := by
  set U : Set ℂ := (L.lattice : Set ℂ)ᶜ with hU
  have hUo : IsOpen U := lattice_compl_open L
  have hHasDeriv : ∀ u ∈ U, HasDerivAt (PeriodPair.derivWeierstrassP L)
      (deriv (PeriodPair.derivWeierstrassP L) u) u := fun u hu =>
    ((L.differentiableOn_derivWeierstrassP u hu).differentiableAt (hUo.mem_nhds hu)).hasDerivAt
  let h : ℂ → ℂ := fun u =>
    deriv (PeriodPair.derivWeierstrassP L) u - (6 * PeriodPair.weierstrassP L u ^ 2 - L.g₂ / 2)
  have hProdZero : ∀ u ∈ U, PeriodPair.derivWeierstrassP L u * h u = 0 := by
    intro u hu
    have hF : HasDerivAt (fun x => PeriodPair.derivWeierstrassP L x ^ 2 -
        (4 * PeriodPair.weierstrassP L x ^ 3 - L.g₂ * PeriodPair.weierstrassP L x - L.g₃))
        (2 * PeriodPair.derivWeierstrassP L u * deriv (PeriodPair.derivWeierstrassP L) u -
          (4 * (3 * PeriodPair.weierstrassP L u ^ 2 * PeriodPair.derivWeierstrassP L u) -
            L.g₂ * PeriodPair.derivWeierstrassP L u)) u := by
      have h1 := (hHasDeriv u hu).pow 2
      have h2 := has_deriv_at_weierstrass_p2 L hu
      have h3 := ((h2.pow 3).const_mul 4).sub (h2.const_mul L.g₂) |>.sub_const L.g₃
      exact (h1.sub h3).congr_deriv (by ring)
    have hF0 : (fun x => PeriodPair.derivWeierstrassP L x ^ 2 -
        (4 * PeriodPair.weierstrassP L x ^ 3 - L.g₂ * PeriodPair.weierstrassP L x - L.g₃))
        =ᶠ[𝓝 u] fun _ => 0 := by
      filter_upwards [hUo.mem_nhds hu] with x hx
      rw [PeriodPair.derivWeierstrassP_sq L x hx]
      ring
    have := hF.unique ((hasDerivAt_const u (0 : ℂ)).congr_of_eventuallyEq hF0)
    simp only [h]
    linear_combination this / 2
  have han : AnalyticOnNhd ℂ (PeriodPair.derivWeierstrassP L) U :=
    L.analyticOnNhd_derivWeierstrassP
  have hContAt : ∀ u ∈ U, ContinuousAt h u := by
    intro u hu
    have h1 : ContinuousAt (deriv (PeriodPair.derivWeierstrassP L)) u :=
      (han.deriv u hu).continuousAt
    have h2 : ContinuousAt (PeriodPair.weierstrassP L) u := (has_deriv_at_weierstrass_p2 L hu).continuousAt
    exact h1.sub ((h2.pow 2).const_mul 6 |>.sub continuousAt_const)
  have hZeroOnU : ∀ u ∈ U, h u = 0 := by
    intro u hu
    by_contra hNonzero
    have hEventually25 : PeriodPair.derivWeierstrassP L =ᶠ[𝓝 u] 0 := by
      filter_upwards [(hContAt u hu).eventually_ne hNonzero, hUo.mem_nhds hu] with x hx hxU
      have := hProdZero x hxU
      simpa [hx] using this
    have hz := han.eqOn_zero_of_preconnected_of_eventuallyEq_zero (lattice_compl_preconnected L) hu hEventually25
    apply weierstrass_p_not_constant L (PeriodPair.weierstrassP L u)
    intro x hx
    refine hUo.is_const_of_deriv_eq_zero (lattice_compl_preconnected L) L.differentiableOn_weierstrassP
      ?_ hx hu
    intro y hy
    rw [PeriodPair.deriv_weierstrassP]
    exact hz hy
  have := hHasDeriv w hw
  have e : deriv (PeriodPair.derivWeierstrassP L) w =
      6 * PeriodPair.weierstrassP L w ^ 2 - L.g₂ / 2 := sub_eq_zero.1 (hZeroOnU w hw)
  rwa [e] at this

theorem shifted_cubic_derivative_eval (L : PeriodPair) (c x : ℂ) :
    (Polynomial.derivative (ad_cube_zero_real_cast L c)).eval x = 3 * (x + c / 3) ^ 2 - L.g₂ / 4 := by
  simp only [ad_cube_zero_real_cast, Polynomial.derivative_sub, Polynomial.derivative_pow, Polynomial.derivative_add,
    Polynomial.derivative_X, Polynomial.derivative_C, Polynomial.derivative_mul]
  simp

theorem has_deriv_at_line_coordinate {l : ℂ} (Λ : PeriodData l) (z v : Fin 4 → ℂ) (t : ℂ) (ht : avoidsCoordinateLattices Λ (z + t • v))
    (k : Fin 8) :
    HasDerivAt (fun s : ℂ => Λ.energy (z + s • v) k)
      (MvPolynomial.aeval (Λ.energy (z + t • v)) (Λ.coordWeight v (MvPolynomial.X k))) t := by
  have hsplit : (∃ i : Fin 4, k = Fin.castAdd 4 i) ∨ ∃ i : Fin 4, k = Fin.natAdd 4 i := by
    have := k.isLt
    by_cases hk : (k : ℕ) < 4
    · exact Or.inl ⟨⟨k, hk⟩, Fin.ext rfl⟩
    · exact Or.inr ⟨⟨k - 4, by omega⟩, Fin.ext (by simp; omega)⟩
  obtain ⟨i, rfl⟩ | ⟨i, rfl⟩ := hsplit
  · have hi : z i + t * v i ∉ (Λ.matrixBlock i).lattice := by simpa using ht i
    have hBounds2 : HasDerivAt (fun s : ℂ => z i + s * v i) (v i) t := by
      simpa using ((hasDerivAt_id t).mul_const (v i)).const_add (z i)
    have hc := ((has_deriv_at_weierstrass_p2 _ hi).comp t hBounds2).sub_const   (legendreA2Coeff l / 3)
    have e : MvPolynomial.X (Fin.castAdd 4 i) = periodVariable i := rfl
    rw [e, directional_deriv_x, show (fun s : ℂ => Λ.energy (z + s • v) (Fin.castAdd 4 i)) =
      fun s => Λ.shiftedWeierstrassX3 i (z i + s * v i) from funext fun s => by rw [uniformization_x_coordinate]; simp]
    refine hc.congr_deriv ?_
    simp only [map_smul, map_mul, conicParam, MvPolynomial.aeval_X, uniformization_y_coordinate, PeriodData.weierstrassY3, smul_eq_mul,
      Pi.add_apply, Pi.smul_apply, map_ofNat]
    ring
  · have hi : z i + t * v i ∉ (Λ.matrixBlock i).lattice := by simpa using ht i
    have hBounds2 : HasDerivAt (fun s : ℂ => z i + s * v i) (v i) t := by
      simpa using ((hasDerivAt_id t).mul_const (v i)).const_add (z i)
    have hc := ((has_deriv_at_deriv_weierstrass_p4 _ hi).comp t hBounds2).div_const   2
    have e : MvPolynomial.X (Fin.natAdd 4 i) = conicParam i := rfl
    rw [e, directional_deriv_y, show (fun s : ℂ => Λ.energy (z + s • v) (Fin.natAdd 4 i)) =
      fun s => Λ.weierstrassY3 i (z i + s * v i) from funext fun s => by rw [uniformization_y_coordinate]; simp]
    refine hc.congr_deriv ?_
    simp only [map_smul, ← Polynomial.aeval_algHom_apply,  periodVariable, MvPolynomial.aeval_X, uniformization_x_coordinate,
      PeriodData.shiftedWeierstrassX3, PeriodData.toPoint2, Polynomial.coe_aeval_eq_eval, shifted_cubic_derivative_eval, Pi.add_apply, Pi.smul_apply,
      smul_eq_mul]
    ring

theorem hasDerivAt_aeval_line {l : ℂ} (Λ : PeriodData l) (z v : Fin 4 → ℂ) (t : ℂ) (ht : avoidsCoordinateLattices Λ (z + t • v))
    (b : ArithmeticCompatibleForms) :
    HasDerivAt (fun s : ℂ => MvPolynomial.aeval (Λ.energy (z + s • v)) b)
      (MvPolynomial.aeval (Λ.energy (z + t • v)) (Λ.coordWeight v b)) t := by
  induction b using MvPolynomial.induction_on with
  | C a =>
    have h0 : Λ.coordWeight v (MvPolynomial.C a) = 0 := by
      rw [← MvPolynomial.algebraMap_eq]
      exact Derivation.map_algebraMap _ _
    simp only [MvPolynomial.aeval_C, h0, map_zero]
    exact hasDerivAt_const _ _
  | add p q hp hq =>
    have h := hp.add hq
    simp only [map_add]
    exact h
  | mul_X p k hp =>
    have hk := has_deriv_at_line_coordinate Λ z v t ht k
    simp only [map_mul, MvPolynomial.aeval_X, Derivation.leibniz, map_add, smul_eq_mul]
    exact (hp.mul hk).congr_deriv (by ring)

def lineEvaluation {l : ℂ} (Λ : PeriodData l) (z v : Fin 4 → ℂ) (b : ArithmeticCompatibleForms) (s : ℂ) : ℂ :=
  MvPolynomial.aeval (Λ.energy (z + s • v)) b

theorem line_domain_open {l : ℂ} (Λ : PeriodData l) (z v : Fin 4 → ℂ) :
    IsOpen {s : ℂ | avoidsCoordinateLattices Λ (z + s • v)} := by
  have e : {s : ℂ | avoidsCoordinateLattices Λ (z + s • v)} =
      ⋂ i, (fun s : ℂ => z i + s * v i) ⁻¹' ((Λ.matrixBlock i).lattice : Set ℂ)ᶜ := by
    ext s
    simp [avoidsCoordinateLattices]
  rw [e]
  exact isOpen_iInter_of_finite fun i => (lattice_compl_open (Λ.matrixBlock i)).preimage (by fun_prop)

theorem line_domain_preconnected {l : ℂ} (Λ : PeriodData l) (z v : Fin 4 → ℂ) (hz : avoidsCoordinateLattices Λ z) :
    IsPreconnected {s : ℂ | avoidsCoordinateLattices Λ (z + s • v)} := by
  have hs : {s : ℂ | avoidsCoordinateLattices Λ (z + s • v)}ᶜ ⊆
      ⋃ i, (fun w : ℂ => (w - z i) / v i) '' ((Λ.matrixBlock i).lattice : Set ℂ) := by
    intro s hs
    have hs' : ¬ avoidsCoordinateLattices Λ (z + s • v) := hs
    simp only [avoidsCoordinateLattices, not_forall, not_not, Pi.add_apply, Pi.smul_apply, smul_eq_mul] at hs'
    obtain ⟨i, hi⟩ := hs'
    refine Set.mem_iUnion.2 ⟨i, z i + s * v i, hi, ?_⟩
    by_cases hViZero : v i = 0
    · exact absurd (by simpa [hViZero] using hi) (hz i)
    · simp only
      rw [add_sub_cancel_left, mul_div_assoc, div_self hViZero, mul_one]
  have hc := (Set.countable_iUnion fun i => (period_lattice_countable3 (Λ.matrixBlock i)).image
    (fun w : ℂ => (w - z i) / v i)).mono hs
  simpa using (hc.isConnected_compl_of_one_lt_rank one_lt_complex_real_rank).isPreconnected

theorem has_deriv_at_line_evaluation {l : ℂ} (Λ : PeriodData l) (z v : Fin 4 → ℂ) (b : ArithmeticCompatibleForms) (s : ℂ)
    (hs : s ∈ {s : ℂ | avoidsCoordinateLattices Λ (z + s • v)}) :
    HasDerivAt (lineEvaluation Λ z v b) (lineEvaluation Λ z v (Λ.coordWeight v b) s) s :=
  hasDerivAt_aeval_line Λ z v s hs b

theorem iterated_deriv_line_evaluation {l : ℂ} (Λ : PeriodData l) (z v : Fin 4 → ℂ) (b : ArithmeticCompatibleForms) (n : ℕ) :
    Set.EqOn (iteratedDeriv n (lineEvaluation Λ z v b)) (lineEvaluation Λ z v ((Λ.coordWeight v)^[n] b))
      {s : ℂ | avoidsCoordinateLattices Λ (z + s • v)} := by
  induction n with
  | zero => intro s _; simp
  | succ n ih =>
    intro s hs
    rw [iteratedDeriv_succ, Function.iterate_succ_apply']
    have hEventually25 : iteratedDeriv n (lineEvaluation Λ z v b) =ᶠ[𝓝 s] lineEvaluation Λ z v ((Λ.coordWeight v)^[n] b) :=
      Filter.eventuallyEq_of_mem ((line_domain_open Λ z v).mem_nhds hs) ih
    rw [hEventually25.deriv_eq]
    exact (has_deriv_at_line_evaluation Λ z v _ s hs).deriv

theorem iterate_stabilizer_deriv_mem_ideal {l : ℂ} (Λ : PeriodData l) (p : Ideal ArithmeticCompatibleForms) (v : Fin 4 → ℂ) (hWitness : v ∈ Stab Λ p)
    (n : ℕ) : ∀ b ∈ p, (Λ.coordWeight v)^[n] b ∈ p := by
  induction n with
  | zero => intro b hb; simpa using hb
  | succ n ih =>
    intro b hb
    rw [Function.iterate_succ_apply']
    exact hWitness _ (ih b hb)

theorem shifted_weierstrass_x_image_infinite {l : ℂ} (Λ : PeriodData l) (i : Fin 4) :
    (Λ.shiftedWeierstrassX3 i '' ((Λ.matrixBlock i).lattice : Set ℂ)ᶜ).Infinite := by
  intro hfin
  have hcont : ContinuousOn (Λ.shiftedWeierstrassX3 i) ((Λ.matrixBlock i).lattice : Set ℂ)ᶜ := fun w hw =>
    ((has_deriv_at_weierstrass_p2 (Λ.matrixBlock i) hw).continuousAt.sub continuousAt_const).continuousWithinAt
  have hpre := (lattice_compl_preconnected (Λ.matrixBlock i)).image _ hcont
  have hsub := hfin.countable.isTotallyDisconnected _ subset_rfl hpre
  apply weierstrass_p_not_constant (Λ.matrixBlock i) (PeriodPair.weierstrassP (Λ.matrixBlock i) ((Λ.matrixBlock i).ω₁ / 2))
  intro w hw
  have h := hsub ⟨w, hw, rfl⟩ ⟨(Λ.matrixBlock i).ω₁ / 2, (Λ.matrixBlock i).ω₁_div_two_notMem_lattice, rfl⟩
  simpa [PeriodData.shiftedWeierstrassX3] using h

end

end CyclicIsogenyBounds.PeriodMethod.MultiplicityGeometry

namespace CyclicIsogenyBounds.PeriodMethod

open CyclicIsogenyBounds.PeriodMethod.MultiplicityGeometry CyclicIsogenyBounds.PeriodMethod.Z Filter Topology

theorem uniformization_line_derivative : CyclicIsogenyBounds.PeriodMethod.Z.DirectionalEvaluationDerivative := by
  intro l Λ z v t b ht
  exact hasDerivAt_aeval_line Λ z v t ht b

theorem zero_set_stable_under_translation : CyclicIsogenyBounds.PeriodMethod.Z.ZeroSetStableUnderTranslation := by
  intro l Λ p z v hz hWitness hw2
  refine ⟨hw2, fun b hb => ?_⟩
  have hUo := line_domain_open Λ z v
  have hUc := line_domain_preconnected Λ z v hz.1
  have h0 : (0 : ℂ) ∈ {s : ℂ | avoidsCoordinateLattices Λ (z + s • v)} := by
    show avoidsCoordinateLattices Λ (z + (0 : ℂ) • v)
    rw [zero_smul, add_zero]
    exact hz.1
  have h1 : (1 : ℂ) ∈ {s : ℂ | avoidsCoordinateLattices Λ (z + s • v)} := by
    show avoidsCoordinateLattices Λ (z + (1 : ℂ) • v)
    rw [one_smul]
    exact hw2
  have han : AnalyticOnNhd ℂ (lineEvaluation Λ z v b) {s : ℂ | avoidsCoordinateLattices Λ (z + s • v)} :=
    DifferentiableOn.analyticOnNhd
      (fun s hs => (has_deriv_at_line_evaluation Λ z v b s hs).differentiableAt.differentiableWithinAt) hUo
  have hEventually25 : lineEvaluation Λ z v b =ᶠ[𝓝 0] 0 := by
    have htop : analyticOrderAt (lineEvaluation Λ z v b) 0 = ⊤ := by
      rw [ENat.eq_top_iff_forall_ge]
      intro n
      rw [natCast_le_analyticOrderAt_iff_iteratedDeriv_eq_zero (han 0 h0)]
      intro i _
      rw [iterated_deriv_line_evaluation Λ z v b i h0]
      have := hz.2 _ (iterate_stabilizer_deriv_mem_ideal Λ p v hWitness i b hb)
      simpa [lineEvaluation] using this
    exact analyticOrderAt_eq_top.1 htop
  have h := han.eqOn_zero_of_preconnected_of_eventuallyEq_zero hUc h0 hEventually25 h1
  simpa [lineEvaluation] using h

theorem stabilizer_ne_top_of_nonzero_poly : CyclicIsogenyBounds.PeriodMethod.Z.ProperStabilizerOfNonzeroPolynomial := by
  intro l Λ p F hF hDeg hNonzero htop
  obtain ⟨z0, hz0⟩ := hNonzero
  have hVanish : ∀ w : Fin 4 → ℂ, avoidsCoordinateLattices Λ w → MvPolynomial.eval (fun i => Λ.shiftedWeierstrassX3 i (w i)) F = 0 := by
    intro w hw
    have hWitness : w - z0 ∈ Stab Λ p := by
      rw [htop]
      exact Submodule.mem_top
    have e : z0 + (w - z0) = w := by abel
    have hmem := zero_set_stable_under_translation l Λ p z0 (w - z0) hz0 hWitness (by rw [e]; exact hw)
    rw [e] at hmem
    have h := hmem.2 _ hDeg
    rw [embedXVariables, MvPolynomial.aeval_rename,
      show (Λ.energy w ∘ Fin.castAdd 4) = fun i => Λ.shiftedWeierstrassX3 i (w i) from funext fun i => uniformization_x_coordinate Λ w i]
      at h
    simpa using h
  apply hF
  classical
  choose T hT hcard using fun i => (shifted_weierstrass_x_image_infinite Λ i).exists_subset_card_eq (F.degreeOf i + 1)
  refine MvPolynomial.eq_zero_of_eval_zero_at_prod_finset F T (fun i => by rw [hcard]; omega) ?_
  intro x hx
  choose w hw hwx using fun i => hT i (Finset.mem_coe.2 (hx i))
  rw [show x = fun i => Λ.shiftedWeierstrassX3 i (w i) from funext fun i => (hwx i).symm]
  exact hVanish w hw

end CyclicIsogenyBounds.PeriodMethod
