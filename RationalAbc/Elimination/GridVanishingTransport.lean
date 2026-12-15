import RationalAbc.Elimination.GridSubstitution

/-!
# Strict vanishing under the grid substitution

Original mathematics: Alpöge–Anonymous–Claude, project 11, P.M04901.
Instead of pulling the negative filtration back along translation,
work in the translated variables directly. The difference of the
integer polynomial at the translated variables and its value at the
integer point has negative weight; Frobenius rescales this bound.
-/

open MvPolynomial
open RationalAbcReading.WeightedCount.Support RationalAbcReading.Auxiliary
open RationalAbcReading.WeightedPoint RationalAbcReading.Certificates
open RationalAbcReading.Membership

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

section Translation
variable {p : ℕ} [Fact p.Prime] {K S : Type} [CommRing K] [CommRing S]
    [Algebra K S] {ι : Type} {dep : ι → ℕ}

-- Project 11 · P.M44118 · lines 242–247 · adapted
theorem eval_translateWitt (y : WittFamily p ι K) (x : WittFamily p ι S)
    (R : WittCoordinatePolynomial K dep) :
    evalWitt K dep x (translateWitt dep K y R) =
      evalWitt K dep (mapFamily (algebraMap K S) y + x) R := by
  rw [translateWitt, map_evalWitt, mapFamily_add, mapFamily_comp]
  have hc : (evalWitt K dep x : WittCoordinatePolynomial K dep →+* S).comp C =
      algebraMap K S := (evalWitt K dep x).comp_algebraMap
  rw [hc]
  refine DFunLike.congr_fun (evalWitt_congr fun l => ?_) R
  rw [Pi.add_apply, Pi.add_apply, map_add, map_add, truncate_eval_variables]

end Translation

section Vanishing
variable {p : ℕ} [Fact p.Prime] {d n : ℕ} {K : Type} [Field K] [CharP K p]
    {ι : Type} [Fintype ι] [DecidableEq ι] {dep : ι → ℕ}
    {Ξ : ι → MvPolynomial (Fin d) ℤ}

-- Project 11 · P.M04901 · lines 151–186 · adapted
theorem grid_substitution_vanishing (hn : ∀ l, dep l ≤ n) (z : Fin d → ℤ)
    {θ : ℝ} {R : WittCoordinatePolynomial K dep}
    (hR : R ∈ vanishingAt dep K (integerWittPoint p K fun l => eval z (Ξ l)) 1 θ) :
    evalWitt K dep (gridSubstitution p n K dep Ξ) R ∈
      vanishingAt _ K (integerWittPoint p K z) 1 θ := by
  let A := WittCoordinatePolynomial K (constantDepth d n)
  let E : A →ₐ[K] A := translateWitt _ K (integerWittPoint p K z)
  let Φ := weightFiltration K (fun v : WittCoordIdx (constantDepth d n) =>
    -(digitWeight p n Finset.univ v : ℤ))
  have hm : Monotone Φ.F := weightFiltration_mono _
  let c : Fin d → WittVector p A := integerWittPoint p A z
  let u : Fin d → WittVector p A := c + wittVariables p (constantDepth d n) K
  let y : WittFamily p ι K := integerWittPoint p K (fun l => eval z (Ξ l))
  let η : WittFamily p ι A := fun l =>
    (⇑(WittVector.frobenius (p := p) (R := A)))^[n - dep l]
      (aeval u (Ξ l) - aeval c (Ξ l))
  have hc : ∀ i, DegreeBound Φ 0 n (c i) := fun i => intCast_degreeBound (z i)
  have hu : ∀ i, DegreeBound Φ (-1) n (u i - c i) := by
    intro i j hj
    have e : u i - c i = wittVariables p (constantDepth d n) K i := by
      simp [u, add_comm]
    rw [e]
    by_cases hj' : j < n
    · rw [Coord.coeff_lt_depth (show j < constantDepth d n i from hj')]
      convert variable_mem (fun v : WittCoordIdx (constantDepth d n) =>
        -(digitWeight p n Finset.univ v : ℤ))
        (Coord.index i j (show j < constantDepth d n i from hj')) using 2
      simp [digitWeight, constantDepth, Coord.index]
    · have h0 : (wittVariables p (constantDepth d n) K i).coeff j = 0 := by
        simp [wittVariables, constantDepth, hj']
      rw [h0]
      exact zero_mem _
  have hη : ∀ l, ∀ j < dep l, (η l).coeff j ∈
      Φ.F (-(p : ℤ) ^ (n - dep l) * (p : ℤ) ^ j) := by
    intro l j hj
    have hdiff := weight_of_aeval_difference hm (by norm_num : (-1 : ℤ) ≤ 0)
      hc hu (Ξ l) j (hj.le.trans (hn l))
    change ((⇑(WittVector.frobenius (p := p) (R := A)))^[n - dep l]
      (aeval u (Ξ l) - aeval c (Ξ l))).coeff j ∈ _
    rw [WittVector.iterate_frobenius_coeff]
    convert Φ.pow hdiff (p ^ (n - dep l)) using 2 <;> push_cast <;> ring
  have htr : ∀ i, WittVector.truncate n
      (WittVector.map E.toRingHom (wittVariables p (constantDepth d n) K i)) =
        WittVector.truncate n (u i) := by
    intro i
    change WittVector.truncate n (mapFamily (E : A →+* A)
      (wittVariables p (constantDepth d n) K) i) = _
    have hcast : mapFamily (C : K →+* A) (integerWittPoint p K z) = c := by
      funext k
      exact map_intCast _ _
    change WittVector.truncate n
      (mapFamily (evalWitt K (constantDepth d n)
        (mapFamily (C : K →+* A) (integerWittPoint p K z) +
          wittVariables p (constantDepth d n) K) : A →+* A)
        (wittVariables p (constantDepth d n) K) i) = _
    rw [truncate_eval_variables, hcast]
    rfl
  have hfamily : ∀ l, WittVector.truncate (dep l)
      (mapFamily (E : A →+* A) (gridSubstitution p n K dep Ξ) l) =
      WittVector.truncate (dep l) ((mapFamily (algebraMap K A) y + η) l) := by
    intro l
    have hpoly : WittVector.truncate n
        (WittVector.map E.toRingHom
          (aeval (wittVariables p (constantDepth d n) K) (Ξ l))) =
        WittVector.truncate n (aeval u (Ξ l)) := by
      rw [map_integer_aeval, map_integer_aeval, map_integer_aeval]
      congr 1
      funext i
      exact htr i
    have hconst : aeval c (Ξ l) = mapFamily (algebraMap K A) y l := by
      rw [show c = integerWittPoint p A z from rfl, integer_witt_aeval]
      exact (map_intCast _ _).symm
    have hfix : (⇑(WittVector.frobenius (p := p) (R := A)))^[n - dep l]
        (aeval c (Ξ l)) = aeval c (Ξ l) := by
      rw [show c = integerWittPoint p A z from rfl, integer_witt_aeval]
      exact Function.iterate_fixed (map_intCast _ _) _
    have he : (mapFamily (algebraMap K A) y + η) l =
        (⇑(WittVector.frobenius (p := p) (R := A)))^[n - dep l] (aeval u (Ξ l)) := by
      rw [Pi.add_apply, ← hconst]
      change aeval c (Ξ l) + (⇑(WittVector.frobenius (p := p) (R := A)))^[n - dep l]
        (aeval u (Ξ l) - aeval c (Ξ l)) = _
      rw [iterate_map_sub, hfix]
      abel
    rw [he]
    refine truncate_eq_iff_lt.2 fun j hj => ?_
    have hj' := truncate_eq_iff_lt.1 hpoly j (hj.trans_le (hn l))
    rw [WittVector.map_coeff] at hj'
    change (WittVector.map E.toRingHom
      ((⇑(WittVector.frobenius (p := p) (R := A)))^[n - dep l]
        (aeval (wittVariables p (constantDepth d n) K) (Ξ l)))).coeff j = _
    rw [WittVector.map_coeff, WittVector.iterate_frobenius_coeff,
      WittVector.iterate_frobenius_coeff, map_pow, hj']
  have heval : E (evalWitt K dep (gridSubstitution p n K dep Ξ) R) =
      evalWitt K dep η (translateWitt dep K y R) := by
    rw [map_evalWitt, eval_translateWitt]
    exact DFunLike.congr_fun (evalWitt_congr hfamily) R
  have hp : (0 : ℝ) < p := by exact_mod_cast (Fact.out : p.Prime).pos
  have hF : evalWitt K dep η (translateWitt dep K y R) ∈
      Φ.F (-(⌊θ * (p : ℝ) ^ n / p⌋ + 1)) := by
    refine evalWitt_mem_filtration Φ hm (fun c => constant_mem _ c)
      (g := fun l => -(p : ℤ) ^ (n - dep l)) hη fun a ha => ?_
    have hstrict : θ < indexWeight p 1 a :=
      mem_weightAbove_iff.1 (Submodule.mem_comap.1 hR) a ha
    simp only [neg_mul, Finset.sum_neg_distrib, neg_le_neg_iff]
    rw [Int.add_one_le_iff, Int.floor_lt, div_lt_iff₀ hp, grid_scaled_slot_sum hn]
    exact mul_lt_mul_of_pos_right hstrict (by positivity)
  change E (evalWitt K dep (gridSubstitution p n K dep Ξ) R) ∈
    weightAbove p _ K 1 θ
  rw [heval]
  refine mem_weightAbove_iff.2 fun a ha => ?_
  have h1 := mem_weightFiltration.1 hF a ha
  have hneg : Finsupp.weight (fun v : WittCoordIdx (constantDepth d n) =>
      -(digitWeight p n Finset.univ v : ℤ)) a =
      -((Finsupp.weight (digitWeight p n Finset.univ) a : ℕ) : ℤ) := by
    rw [← weight_cast]
    simp [Finsupp.weight_apply, Finsupp.sum]
  rw [hneg, neg_le_neg_iff, Int.add_one_le_iff, Int.floor_lt, div_lt_iff₀ hp,
    Int.cast_natCast, scaled_weight_eq (fun _ : Fin d => le_rfl),
    indicator_univ] at h1
  exact lt_of_mul_lt_mul_right h1 (by positivity)

end Vanishing

-- The three original transport statements now have proof candidates.
theorem grid_substitution_laws : GridSubstitutionLaws := by
  intro p _ d n K _ _ ι _ _ dep Ξ hn
  exact ⟨fun z R => grid_substitution_eval hn z R,
    fun e₀ N R hΞ hR => grid_substitution_weight hn hΞ hR,
    fun z θ R hR => grid_substitution_vanishing hn z hR⟩

-- Project 11 · P.M78561 · lines 9–23
theorem grid_extension : (∀ d, GridZeroCriterion d) → GridExtension gridBound :=
  grid_extension_of_substitution grid_substitution_laws

theorem grid_extension_from_level_zero (reduce : LevelZeroReduction) :
    GridExtension gridBound :=
  grid_extension (multislot_zero_criterion reduce)

end RationalAbcReading.Elimination
