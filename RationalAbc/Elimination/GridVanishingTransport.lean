import RationalAbc.Elimination.GridSubstitution

/-!
# Strict vanishing under the grid substitution

Original mathematics: Alpöge–Anonymous–Claude, project 11, P.M04901.
Follow the original argument: pull the negative digit filtration back
along translation (P.M28137), bound the differences in this filtration,
and apply the original Frobenius and strict weight comparisons.
-/

open MvPolynomial
open RationalAbcReading.WeightedCount.Support RationalAbcReading.Auxiliary
open RationalAbcReading.WeightedPoint RationalAbcReading.Certificates
open RationalAbcReading.Membership

open RationalAbcReading.LocalEstimate (weightAbove translateWitt translatedWeightAbove
  mem_weightAbove_iff mul_mem_weightAbove mem_translatedWeightAbove_iff_vanish
  translate_zero translate_add support_translate eval_translate)

noncomputable section
namespace RationalAbcReading.Elimination

section Difference
variable {p : ℕ} [Fact p.Prime] {S : Type} [CommRing S]
    {Φ : Filtration S} {m : ℕ} {σ : Type}

-- Project 11 · P.M04901 · lines 36–54 · adapted
theorem weight_of_aeval_difference (hm : Monotone Φ.F)
    {u c : σ → WittVector p S} {γ : ℤ} (hγ : γ ≤ 0)
    (hc : ∀ i, DegreeBound Φ 0 m (c i))
    (hu : ∀ i, DegreeBound Φ γ m (u i - c i))
    (P : MvPolynomial σ ℤ) :
    DegreeBound Φ γ m (aeval u P - aeval c P) := by
  have hu0 : ∀ i, DegreeBound Φ 0 m (u i) := fun i => by
    simpa using ((hu i).mono hm hγ).add (hc i)
  induction P using MvPolynomial.induction_on with
  | C a => simpa using (DegreeBound.zero (Φ := Φ) (γ := γ) (m := m) (p := p))
  | add P Q hP hQ =>
    have e : aeval u (P + Q) - aeval c (P + Q) =
        (aeval u P - aeval c P) + (aeval u Q - aeval c Q) := by
      rw [map_add, map_add]; ring
    rw [e]
    exact hP.add hQ
  | mul_X P i hP =>
    have e : aeval u (P * X i) - aeval c (P * X i) =
        (aeval u P - aeval c P) * u i + aeval c P * (u i - c i) := by
      rw [map_mul, map_mul, aeval_X, aeval_X]; ring
    have h0 : DegreeBound Φ 0 m (aeval c P) := by
      simpa using weight_of_totalDegree hm le_rfl hc (le_refl P.totalDegree)
    rw [e]
    exact ((hP.mul (hu0 i)).congr (add_zero γ)).add
      ((h0.mul (hu i)).congr (zero_add γ))

end Difference

section TranslatedFiltration
variable {p : ℕ} [Fact p.Prime] {K : Type} [CommRing K] {ι : Type} {dep : ι → ℕ}

-- Project 11 · P.M28137 · lines 267–272
variable (dep K) in
def translatedNegativeDigitFiltration [DecidableEq ι] (n : ℕ) (T : Finset ι)
    (y : WittFamily p ι K) : Filtration (WittCoordinatePolynomial K dep) where
  F x := ((weightFiltration K fun v : WittCoordIdx dep =>
    -(digitWeight p n T v : ℤ)).F x).comap
      (translateWitt dep K y : WittCoordinatePolynomial K dep →+*
        WittCoordinatePolynomial K dep).toAddMonoidHom
  one := by
    simpa using (weightFiltration K fun v : WittCoordIdx dep =>
      -(digitWeight p n T v : ℤ)).one
  mul := fun ha hb => by
    simpa using (weightFiltration K fun v : WittCoordIdx dep =>
      -(digitWeight p n T v : ℤ)).mul ha hb

-- Project 11 · P.M28137 · lines 297–312
private theorem translate_difference_coeff (y : WittFamily p ι K) (l : ι) {j : ℕ}
    (hj : j < dep l) :
    translateWitt dep K y ((wittVariables p dep K l -
      mapFamily (C : K →+* WittCoordinatePolynomial K dep) y l).coeff j) =
      X (⟨(l, j), hj⟩ : WittCoordIdx dep) := by
  have hC : WittVector.map (translateWitt dep K y : WittCoordinatePolynomial K dep →+*
      WittCoordinatePolynomial K dep) (mapFamily (C : K →+* WittCoordinatePolynomial K dep) y l) =
      mapFamily (C : K →+* WittCoordinatePolynomial K dep) y l := by
    ext1 i
    simp only [mapFamily, WittVector.map_coeff]
    exact (translateWitt dep K y).commutes _
  have hu : WittVector.truncate (dep l)
      (WittVector.map (translateWitt dep K y : WittCoordinatePolynomial K dep →+*
        WittCoordinatePolynomial K dep) (wittVariables p dep K l)) =
      WittVector.truncate (dep l) (mapFamily (C : K →+* WittCoordinatePolynomial K dep) y l +
        wittVariables p dep K l) :=
    truncate_eval_variables (mapFamily (C : K →+* WittCoordinatePolynomial K dep) y +
      wittVariables p dep K) l
  have htr : WittVector.truncate (dep l)
      (WittVector.map (translateWitt dep K y : WittCoordinatePolynomial K dep →+*
        WittCoordinatePolynomial K dep) (wittVariables p dep K l -
          mapFamily (C : K →+* WittCoordinatePolynomial K dep) y l)) =
      WittVector.truncate (dep l) (wittVariables p dep K l) := by
    rw [map_sub, map_sub, hC, hu, map_add, add_sub_cancel_left]
  have hj' := congrArg (TruncatedWittVector.coeff ⟨j, hj⟩) htr
  rw [WittVector.coeff_truncate, WittVector.coeff_truncate, WittVector.map_coeff,
    Coord.coeff_lt_depth hj] at hj'
  exact hj'

-- Project 11 · P.M28137 · lines 314–327
theorem translated_variable_weight [DecidableEq ι] {n : ℕ} (T : Finset ι)
    (y : WittFamily p ι K) (l : ι) {m : ℕ} (hm : m < dep l) :
    DegreeBound (translatedNegativeDigitFiltration dep K n T y)
      (if l ∈ T then -(p : ℤ) ^ (n - dep l) else 0) m
      (wittVariables p dep K l - mapFamily (C : K →+* WittCoordinatePolynomial K dep) y l) := by
  intro j hjm
  have hj : j < dep l := hjm.trans_lt hm
  have hw : (if l ∈ T then -(p : ℤ) ^ (n - dep l) else 0) * (p : ℤ) ^ j =
      -(digitWeight p n T (⟨(l, j), hj⟩ : WittCoordIdx dep) : ℤ) := by
    by_cases hl : l ∈ T
    · simp [digitWeight, hl, pow_add, mul_comm]
    · simp [digitWeight, hl]
  have hX := variable_mem (R := K)
    (fun v : WittCoordIdx dep => -(digitWeight p n T v : ℤ)) ⟨(l, j), hj⟩
  rw [hw]
  change translateWitt dep K y _ ∈
    (weightFiltration K fun v : WittCoordIdx dep => -(digitWeight p n T v : ℤ)).F _
  rw [translate_difference_coeff y l hj]
  exact hX

end TranslatedFiltration

section Vanishing
variable {p : ℕ} [Fact p.Prime] {d n : ℕ} {K : Type} [Field K] [CharP K p]
    {ι : Type} [Fintype ι] [DecidableEq ι] {dep : ι → ℕ}
    {Ξ : ι → MvPolynomial (Fin d) ℤ}

-- Project 11 · P.M04901 · lines 151–186
-- Keep the original pullback filtration and difference before Frobenius.
set_option maxHeartbeats 1000000 in
theorem grid_substitution_vanishing (hn : ∀ l, dep l ≤ n) (z : Fin d → ℤ)
    {θ : ℝ} {R : WittCoordinatePolynomial K dep}
    (hR : R ∈ translatedWeightAbove dep K (integerWittPoint p K fun l => eval z (Ξ l)) 1 θ) :
    evalWitt K dep (gridSubstitution p n K dep Ξ) R ∈
      translatedWeightAbove _ K (integerWittPoint p K z) 1 θ := by
  have hp : (0 : ℝ) < p := by exact_mod_cast (Fact.out : p.Prime).pos
  let A := WittCoordinatePolynomial K (constantDepth d n)
  let Φ := translatedNegativeDigitFiltration (constantDepth d n) K n Finset.univ
    (integerWittPoint p K z)
  have hm : Monotone Φ.F := fun x y hxy Q hQ =>
    weightFiltration_mono _ hxy hQ
  have hK : ∀ c : K, algebraMap K A c ∈ Φ.F 0 := fun c => by
    change translateWitt (constantDepth d n) K (integerWittPoint p K z)
      (algebraMap K A c) ∈ (weightFiltration K fun v : WittCoordIdx (constantDepth d n) =>
        -(digitWeight p n Finset.univ v : ℤ)).F 0
    rw [AlgHom.commutes]
    exact constant_mem _ c
  let η : WittFamily p ι A := fun l =>
    (⇑(WittVector.frobenius (p := p) (R := A)))^[n - dep l]
      (aeval (wittVariables p (constantDepth d n) K) (Ξ l) -
        integerWittPoint p A (fun l => eval z (Ξ l)) l)
  have e : gridSubstitution p n K dep Ξ =
      mapFamily (algebraMap K A) (integerWittPoint p K fun l => eval z (Ξ l)) + η := by
    funext l
    have hc : mapFamily (algebraMap K A) (integerWittPoint p K fun l => eval z (Ξ l)) l =
        integerWittPoint p A (fun l => eval z (Ξ l)) l := map_intCast _ _
    have hfix : (⇑(WittVector.frobenius (p := p) (R := A)))^[n - dep l]
        (integerWittPoint p A (fun l => eval z (Ξ l)) l) =
        integerWittPoint p A (fun l => eval z (Ξ l)) l :=
      Function.iterate_fixed (map_intCast _ _) _
    rw [Pi.add_apply, hc]
    change _ = _ + (⇑(WittVector.frobenius (p := p) (R := A)))^[n - dep l]
      (aeval (wittVariables p (constantDepth d n) K) (Ξ l) -
        integerWittPoint p A (fun l => eval z (Ξ l)) l)
    rw [iterate_map_sub, hfix]
    unfold gridSubstitution
    abel
  have h : evalWitt K dep η (translateWitt dep K
      (integerWittPoint p K fun l => eval z (Ξ l)) R) ∈
      Φ.F (-(⌊θ * (p : ℝ) ^ n / p⌋ + 1)) := by
    refine evalWitt_mem_filtration Φ hm hK (g := fun l => -1 * (p : ℤ) ^ (n - dep l))
      (fun l j hj => ?_) fun a ha => ?_
    · have hj' : j < n := hj.trans_le (hn l)
      have hdiff : DegreeBound Φ (-1) j
          (aeval (wittVariables p (constantDepth d n) K) (Ξ l) -
            aeval (integerWittPoint p A z) (Ξ l)) := by
        refine weight_of_aeval_difference hm (by norm_num) (fun i => intCast_degreeBound _) (fun i => ?_) _
        have hv := translated_variable_weight (p := p) (K := K)
          (dep := constantDepth d n) (n := n) Finset.univ (integerWittPoint p K z) i
          (show j < constantDepth d n i from hj')
        have hc : mapFamily (C : K →+* A) (integerWittPoint p K z) i =
            integerWittPoint p A z i := map_intCast _ _
        simpa [Φ, hc, constantDepth] using hv
      change ((⇑(WittVector.frobenius (p := p) (R := A)))^[n - dep l]
        (aeval (wittVariables p (constantDepth d n) K) (Ξ l) -
          integerWittPoint p A (fun l => eval z (Ξ l)) l)).coeff j ∈ _
      rw [show integerWittPoint p A (fun l => eval z (Ξ l)) l =
          aeval (integerWittPoint p A z) (Ξ l) from (integer_witt_aeval z (Ξ l)).symm,
        WittVector.iterate_frobenius_coeff]
      convert Φ.pow (hdiff j le_rfl) (p ^ (n - dep l)) using 2 <;> push_cast <;> ring
    · simp only [neg_mul, one_mul, Finset.sum_neg_distrib, neg_le_neg_iff]
      rw [Int.add_one_le_iff, Int.floor_lt, div_lt_iff₀ hp, grid_scaled_slot_sum hn]
      exact mul_lt_mul_of_pos_right (mem_weightAbove_iff.1
        (show translateWitt dep K (integerWittPoint p K fun l => eval z (Ξ l)) R ∈
          weightAbove p dep K 1 θ from hR) a ha) (by positivity)
  rw [eval_translate, ← e] at h
  change translateWitt (constantDepth d n) K (integerWittPoint p K z)
    (evalWitt K dep (gridSubstitution p n K dep Ξ) R) ∈ weightAbove p _ K 1 θ
  refine mem_weightAbove_iff.2 fun a ha => ?_
  have h1 := mem_weightFiltration.1
    (show translateWitt (constantDepth d n) K (integerWittPoint p K z)
        (evalWitt K dep (gridSubstitution p n K dep Ξ) R) ∈
        (weightFiltration K fun v : WittCoordIdx (constantDepth d n) =>
          -(digitWeight p n Finset.univ v : ℤ)).F (-(⌊θ * (p : ℝ) ^ n / p⌋ + 1)) from h) a ha
  have h2 : Finsupp.weight (fun v : WittCoordIdx (constantDepth d n) =>
      -(digitWeight p n Finset.univ v : ℤ)) a =
      -((Finsupp.weight (digitWeight p n Finset.univ) a : ℕ) : ℤ) := by
    rw [← weight_cast]
    simp [Finsupp.weight_apply, Finsupp.sum]
  rw [h2, neg_le_neg_iff, Int.add_one_le_iff, Int.floor_lt, div_lt_iff₀ hp,
    Int.cast_natCast, scaled_weight_eq (fun _ : Fin d => le_rfl), indicator_univ] at h1
  exact lt_of_mul_lt_mul_right h1 (by positivity)

end Vanishing

-- The three original transport statements now have proof candidates.
theorem grid_substitution_laws : GridSubstitutionLaws := by
  intro p _ d n K _ _ ι _ _ dep Ξ hn
  exact ⟨fun z R => grid_substitution_eval hn z R,
    fun e₀ N R hΞ hR => grid_substitution_weight hn hΞ hR,
    fun z θ R hR => grid_substitution_vanishing hn z hR⟩

end RationalAbcReading.Elimination
