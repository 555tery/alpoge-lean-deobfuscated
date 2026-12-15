/- Reading edition
Constructs explicit primitive recursive bounds for Witt coordinate elimination and uses
them to supply computable witnesses for the uniform relation estimate.
-/

module
public import P.AbelianHeights.C.ComputableAuxiliaryPolynomialHeightGap
public import P.AbelianHeights.W.WittChartCertificatesAndHeightBounds
public import P.CoordinateModels.W.WittWeightFiltrationsAndAnnihilators
public import P.CoordinateModels.F.FrobeniusDescentForWittPolynomials
public import P.AbelianHeights.T.TruncatedTaylorOperatorFiltration
public import P.AbelianHeights.W.WittCoordinateDerivationsWeights

@[expose] public section

noncomputable section

namespace ArithmeticCore.AbelianHeights2

open AuxiliaryTheory AuxiliaryTheory.CoordinateModels.WittPolynomials MvPolynomial ArithmeticCore ArithmeticCore.AbelianHeights2.WittJetDerivations

section WeightBounds4

variable {ι : Type} [DecidableEq ι] (p : ℕ) [Fact p.Prime] (V : JacobianPresentation ι)

private def eliminateWittCoordinate (i : V.dependent) (F : CoordPolynomial (PrimeCoordinates.PrimeFieldClosure p) (fun _ : ι => 2)) :
    CoordPolynomial (PrimeCoordinates.PrimeFieldClosure p) (fun _ : ι => 2) :=
  taylorOperator p (dualDerivation4 p V i) (zeroCoordinateEmbedding p V.Δ) ((V.differenceChartEquations p i).coeff 0) F

private def eliminateWittCoordinates (L : List V.dependent) (F : CoordPolynomial (PrimeCoordinates.PrimeFieldClosure p) (fun _ : ι => 2)) :
    CoordPolynomial (PrimeCoordinates.PrimeFieldClosure p) (fun _ : ι => 2) :=
  L.foldr (eliminateWittCoordinate p V) F

private def combinedDegreeBound4 : ℕ :=
  ((Finset.univ : Finset V.dependent).sup fun i => (V.eqn i).totalDegree) + V.Δ.totalDegree +
    (Finset.univ : Finset (V.dependent × V.dependent)).sup fun li =>
      (scaledAdjugateEntry V li.1 li.2).totalDegree

private theorem eqn_degree_le_imported_bound (i : V.dependent) : (V.eqn i).totalDegree ≤ combinedDegreeBound4 V := by
  have := Finset.le_sup (f := fun i : V.dependent => (V.eqn i).totalDegree) (Finset.mem_univ i)
  unfold combinedDegreeBound4
  omega

private theorem delta_degree_le_imported_bound : V.Δ.totalDegree ≤ combinedDegreeBound4 V := by
  unfold combinedDegreeBound4
  omega

private theorem adjugate_coeff_degree_le_imported (l i : V.dependent) :
    (scaledAdjugateEntry V l i).totalDegree ≤ combinedDegreeBound4 V := by
  have := Finset.le_sup (f := fun li : V.dependent × V.dependent =>
    (scaledAdjugateEntry V li.1 li.2).totalDegree) (Finset.mem_univ (l, i))
  unfold combinedDegreeBound4
  simp only at this
  omega

omit [DecidableEq ι] in
private theorem weight_at_most_mono26 {ω : ι → ℝ} {γ γ' : ℝ} (h : γ ≤ γ') :
    weightAtMost p (fun _ : ι => 2) (PrimeCoordinates.PrimeFieldClosure p) ω γ ≤ weightAtMost p (fun _ : ι => 2) (PrimeCoordinates.PrimeFieldClosure p) ω γ' :=
  fun _ hQ => mem_weightAtMost_iff.2 fun a ha => (mem_weightAtMost_iff.1 hQ a ha).trans h

private theorem chart_derivation_pow_prime (i : V.dependent) (s : CoordPolynomial (PrimeCoordinates.PrimeFieldClosure p) (fun _ : ι => 2)) :
    dualDerivation4 p V i (s ^ p) = 0 := by
  rw [Derivation.leibniz_pow]
  simp

private theorem elimination_input_weight_bounds {ω : ι → ℝ} (hω : ∀ l, 0 ≤ ω l ∧ ω l ≤ 1) (i : V.dependent) :
    (∀ a x, x ∈ weightAtMost p (fun _ : ι => 2) (PrimeCoordinates.PrimeFieldClosure p) ω a →
      dualDerivation4 p V i x ∈ weightAtMost p (fun _ : ι => 2) (PrimeCoordinates.PrimeFieldClosure p) ω
        (a + (combinedDegreeBound4 V : ℝ) / p)) ∧
    zeroCoordinateEmbedding p V.Δ ∈ weightAtMost p (fun _ : ι => 2) (PrimeCoordinates.PrimeFieldClosure p) ω ((combinedDegreeBound4 V : ℝ) / p) ∧
    (V.differenceChartEquations p i).coeff 0 ∈ weightAtMost p (fun _ : ι => 2) (PrimeCoordinates.PrimeFieldClosure p) ω
      ((combinedDegreeBound4 V : ℝ) / p) := by
  have hp : (0 : ℝ) < p := by exact_mod_cast (Fact.out : p.Prime).pos
  refine ⟨fun a x hx => dualDerivation_mem_weightAtMost p V hω i
    (fun l => adjugate_coeff_degree_le_imported V l i) hx, ?_, ?_⟩
  · exact weight_at_most_mono26 p
      (div_le_div_of_nonneg_right (by exact_mod_cast delta_degree_le_imported_bound V) hp.le)
      (embedding_mem_weightAtMost p hω V.Δ)
  · rw [difference_chart_equations_coeff_zero]
    exact weight_at_most_mono26 p
      (div_le_div_of_nonneg_right (by exact_mod_cast eqn_degree_le_imported_bound V i) hp.le)
      (embedding_mem_weightAtMost p hω (V.eqn i))

private theorem scaled_weight_increments_le_four_mul (d D : ℝ) (hD : 0 ≤ D) :
    d + ((p - 1 : ℕ) : ℝ) * (D / p + 2 * (D / p) + D / p) ≤ d + 4 * D ∧
      d + ((p - 1 : ℕ) : ℝ) * (D / p + D / p) ≤ d + 4 * D := by
  have hp : (0 : ℝ) < p := by exact_mod_cast (Fact.out : p.Prime).pos
  have h1 : ((p - 1 : ℕ) : ℝ) / p ≤ 1 := (div_le_one hp).2 (by exact_mod_cast Nat.sub_le p 1)
  have h0 : 0 ≤ ((p - 1 : ℕ) : ℝ) / p := by positivity
  have e1 : ((p - 1 : ℕ) : ℝ) * (D / p + 2 * (D / p) + D / p) = ((p - 1 : ℕ) : ℝ) / p * (4 * D) := by
    ring
  have e2 : ((p - 1 : ℕ) : ℝ) * (D / p + D / p) = ((p - 1 : ℕ) : ℝ) / p * (2 * D) := by ring
  rw [e1, e2]
  constructor <;> nlinarith

private theorem eliminate_coordinate_weight_le {ω : ι → ℝ} (hω : ∀ l, 0 ≤ ω l ∧ ω l ≤ 1) (i : V.dependent)
    {F : CoordPolynomial (PrimeCoordinates.PrimeFieldClosure p) (fun _ : ι => 2)} {d : ℝ}
    (hF : F ∈ weightAtMost p (fun _ : ι => 2) (PrimeCoordinates.PrimeFieldClosure p) ω d) :
    eliminateWittCoordinate p V i F ∈ weightAtMost p (fun _ : ι => 2) (PrimeCoordinates.PrimeFieldClosure p) ω (d + 4 * combinedDegreeBound4 V) := by
  obtain ⟨hE, hδ, hρ⟩ := elimination_input_weight_bounds p V hω i
  have hD : (0 : ℝ) ≤ (combinedDegreeBound4 V : ℝ) / p := by positivity
  exact weight_at_most_mono26 p (scaled_weight_increments_le_four_mul p d _ (Nat.cast_nonneg _)).1
    (taylorOperator_mem_filtration (p := p) (E := dualDerivation4 p V i) (δ₀ := zeroCoordinateEmbedding p V.Δ)
      (ρ := (V.differenceChartEquations p i).coeff 0) (Filtration2 := fun γ => weightAtMost p (fun _ : ι => 2) (PrimeCoordinates.PrimeFieldClosure p) ω γ)
      (fun _ _ _ _ hx hy => mul_mem_weightAtMost hx hy) (fun _ _ h => weight_at_most_mono26 p h) hD hD hD hδ hρ hE hF)

private theorem eliminate_coordinates_weight_le {ω : ι → ℝ} (hω : ∀ l, 0 ≤ ω l ∧ ω l ≤ 1) (L : List V.dependent)
    {F : CoordPolynomial (PrimeCoordinates.PrimeFieldClosure p) (fun _ : ι => 2)} {d : ℝ}
    (hF : F ∈ weightAtMost p (fun _ : ι => 2) (PrimeCoordinates.PrimeFieldClosure p) ω d) :
    eliminateWittCoordinates p V L F ∈
      weightAtMost p (fun _ : ι => 2) (PrimeCoordinates.PrimeFieldClosure p) ω (d + L.length * (4 * combinedDegreeBound4 V)) := by
  induction L with
  | nil => simpa [eliminateWittCoordinates] using hF
  | cons i L ih =>
    refine weight_at_most_mono26 p (le_of_eq ?_) (eliminate_coordinate_weight_le p V hω i ih)
    simp only [List.length_cons]
    push_cast
    ring

private theorem eliminate_coordinates_add (L : List V.dependent) (F G : CoordPolynomial (PrimeCoordinates.PrimeFieldClosure p) (fun _ : ι => 2)) :
    eliminateWittCoordinates p V L (F + G) = eliminateWittCoordinates p V L F + eliminateWittCoordinates p V L G := by
  induction L with
  | nil => rfl
  | cons i L ih =>
    simp only [eliminateWittCoordinates, List.foldr_cons] at ih ⊢
    rw [ih]
    exact taylorOperator_add _ _ _ _ _ _

private theorem eliminate_coordinates_mul_constant (L : List V.dependent) {s : CoordPolynomial (PrimeCoordinates.PrimeFieldClosure p) (fun _ : ι => 2)}
    (hs : ∀ i, dualDerivation4 p V i s = 0) (F : CoordPolynomial (PrimeCoordinates.PrimeFieldClosure p) (fun _ : ι => 2)) :
    eliminateWittCoordinates p V L (s * F) = s * eliminateWittCoordinates p V L F := by
  induction L with
  | nil => rfl
  | cons i L ih =>
    simp only [eliminateWittCoordinates, List.foldr_cons] at ih ⊢
    rw [ih]
    exact taylorOperator_const_mul _ _ _ _ (hs i) _

private theorem eval_eliminate_coordinates (z : ι → ℤ) (hz : ∀ i, eval z (V.eqn i) = 0)
    (L : List V.dependent) (F : CoordPolynomial (PrimeCoordinates.PrimeFieldClosure p) (fun _ : ι => 2)) :
    ev (PrimeCoordinates.PrimeFieldClosure p) _ (integerWittPoint p (PrimeCoordinates.PrimeFieldClosure p) z) (eliminateWittCoordinates p V L F) =
      (eval z V.Δ : PrimeCoordinates.PrimeFieldClosure p) ^ (2 * (p - 1) * L.length) *
        ev (PrimeCoordinates.PrimeFieldClosure p) _ (integerWittPoint p (PrimeCoordinates.PrimeFieldClosure p) z) F := by
  induction L with
  | nil => simp [eliminateWittCoordinates]
  | cons i L ih =>
    simp only [eliminateWittCoordinates, List.foldr_cons] at ih ⊢
    rw [eliminateWittCoordinate, eval_taylorOperator_of_eval_zero p _ _ _ (Fact.out : p.Prime).pos, ih, eval_integerWittPoint_embedding]
    · rw [List.length_cons]
      ring
    · rw [difference_chart_equations_coeff_zero, eval_integerWittPoint_embedding, hz, Int.cast_zero]

private def hasPartialWittElimination (L : List V.dependent) (d : ℝ) (F : CoordPolynomial (PrimeCoordinates.PrimeFieldClosure p) (fun _ : ι => 2)) :
    Prop :=
  ∃ A B C : V.dependent → CoordPolynomial (PrimeCoordinates.PrimeFieldClosure p) (fun _ : ι => 2),
    (∀ i, A i ∈ weightAtMost p (fun _ : ι => 2) (PrimeCoordinates.PrimeFieldClosure p) 1 d ∧
      B i ∈ weightAtMost p (fun _ : ι => 2) (PrimeCoordinates.PrimeFieldClosure p) 1 d ∧
        C i ∈ weightAtMost p (fun _ : ι => 2) (PrimeCoordinates.PrimeFieldClosure p) 1 d) ∧
    (∀ i ∈ L, A i = 0) ∧
    F = ∑ i, ((V.differenceChartEquations p i).coeff 0 * A i +
      ((V.differenceChartEquations p i).coeff 1 * B i + (V.differenceChartEquations p i).coeff 0 ^ p * C i))

private theorem eliminate_coordinate_zero (i : V.dependent) : eliminateWittCoordinate p V i 0 = 0 := by
  unfold eliminateWittCoordinate
  simpa using taylorOperator_const_mul p (dualDerivation4 p V i) (zeroCoordinateEmbedding p V.Δ)
    ((V.differenceChartEquations p i).coeff 0) (s := 0) (map_zero _) 0

private theorem partial_elimination_cons (i : V.dependent) {L : List V.dependent} {d : ℝ}
    {F : CoordPolynomial (PrimeCoordinates.PrimeFieldClosure p) (fun _ : ι => 2)} (h : hasPartialWittElimination p V L d F) :
    hasPartialWittElimination p V (i :: L) (d + 4 * combinedDegreeBound4 V) (eliminateWittCoordinate p V i F) := by
  obtain ⟨A, B, C, hIndexWeightEq, hL, rfl⟩ := h
  have h1 : ∀ l : ι, (0 : ℝ) ≤ (1 : ι → ℝ) l ∧ (1 : ι → ℝ) l ≤ 1 := fun _ => ⟨zero_le_one, le_rfl⟩
  obtain ⟨hE, hδ, hρ⟩ := elimination_input_weight_bounds p V h1 i
  have hD : (0 : ℝ) ≤ (combinedDegreeBound4 V : ℝ) / p := by positivity
  have hNonnegBound := scaled_weight_increments_le_four_mul p d _ (Nat.cast_nonneg (combinedDegreeBound4 V))
  have hmul : ∀ a b x y, x ∈ weightAtMost p (fun _ : ι => 2) (PrimeCoordinates.PrimeFieldClosure p) 1 a →
      y ∈ weightAtMost p (fun _ : ι => 2) (PrimeCoordinates.PrimeFieldClosure p) 1 b →
        x * y ∈ weightAtMost p (fun _ : ι => 2) (PrimeCoordinates.PrimeFieldClosure p) 1 (a + b) := fun _ _ _ _ hx hy => mul_mem_weightAtMost hx hy
  have hDerivCoeffZero : dualDerivation4 p V i ((V.differenceChartEquations p i).coeff 0) = zeroCoordinateEmbedding p V.Δ := by
    simp [dualDerivation_coeff_zero]
  have hDerivCoeffOne : dualDerivation4 p V i ((V.differenceChartEquations p i).coeff 1) =
      -((V.differenceChartEquations p i).coeff 0 ^ (p - 1) * zeroCoordinateEmbedding p V.Δ) := by
    simp [dualDerivation_coeff_one]
  obtain ⟨Y, hY, hYSpec⟩ := taylorOperator_mul_rho1_decomp (p := p) (E := dualDerivation4 p V i)
    (δ₀ := zeroCoordinateEmbedding p V.Δ) (ρ := (V.differenceChartEquations p i).coeff 0) (ρ₁ := (V.differenceChartEquations p i).coeff 1)
    (Filtration2 := fun γ => weightAtMost p (fun _ : ι => 2) (PrimeCoordinates.PrimeFieldClosure p) 1 γ) hDerivCoeffZero hDerivCoeffOne
    hmul (fun _ _ h => weight_at_most_mono26 p h) hD hD hD hδ hρ hE (hIndexWeightEq i).2.1
  obtain ⟨Z, hZDef⟩ : ∃ Z : CoordPolynomial (PrimeCoordinates.PrimeFieldClosure p) (fun _ : ι => 2), Z = -((((p - 1).factorial :
      PrimeCoordinates.PrimeFieldClosure p)⁻¹) •
    ((-1) ^ p * weightedDerivIterate (dualDerivation4 p V i) (zeroCoordinateEmbedding p V.Δ) (p - 1) (A i))) := ⟨_, rfl⟩
  have hZWeight : Z ∈ weightAtMost p (fun _ : ι => 2) (PrimeCoordinates.PrimeFieldClosure p) 1 (d + 4 * combinedDegreeBound4 V) := by
    have hc := weighted_deriv_iterate_mem_filtration (E := dualDerivation4 p V i) (δ₀ := zeroCoordinateEmbedding p V.Δ)
      (Filtration2 := fun γ => weightAtMost p (fun _ : ι => 2) (PrimeCoordinates.PrimeFieldClosure p) 1 γ) hmul
      (fun _ _ h => weight_at_most_mono26 p h) hδ hE (hIndexWeightEq i).1 (p - 1)
    have hc' := weight_at_most_mono26 p hNonnegBound.2 hc
    rw [hZDef]
    refine Submodule.neg_mem _ (Submodule.smul_mem _ _ ?_)
    rcases neg_one_pow_eq_or (CoordPolynomial (PrimeCoordinates.PrimeFieldClosure p) (fun _ : ι => 2)) p with h | h <;> rw [h]
    · rwa [one_mul]
    · rw [neg_one_mul]
      exact Submodule.neg_mem _ hc'
  refine ⟨fun j => if j = i then 0 else eliminateWittCoordinate p V i (A j), fun j => eliminateWittCoordinate p V i (B j),
    fun j => eliminateWittCoordinate p V i (C j) + if j = i then Z + Y else 0, fun j => ⟨?_, ?_, ?_⟩, ?_, ?_⟩
  · dsimp only
    split_ifs
    · exact Submodule.zero_mem _
    · exact eliminate_coordinate_weight_le p V h1 i (hIndexWeightEq j).1
  · exact eliminate_coordinate_weight_le p V h1 i (hIndexWeightEq j).2.1
  · refine Submodule.add_mem _ (eliminate_coordinate_weight_le p V h1 i (hIndexWeightEq j).2.2) ?_
    split_ifs
    · exact Submodule.add_mem _ hZWeight (weight_at_most_mono26 p hNonnegBound.1 hY)
    · exact Submodule.zero_mem _
  · intro j hj
    rcases List.mem_cons.1 hj with rfl | hj
    · simp
    · simp only [hL j hj, ite_eq_left_iff]
      intro _
      exact eliminate_coordinate_zero p V i
  · unfold eliminateWittCoordinate
    rw [taylorOperator_sum]
    refine Finset.sum_congr rfl fun j _ => ?_
    rw [taylorOperator_add, taylorOperator_add, taylorOperator_const_mul _ _ _ _ (chart_derivation_pow_prime p V i _)]
    by_cases hji : j = i
    · subst hji
      rw [taylorOperator_mul_rho p _ _ _ (Fact.out : p.Prime) hDerivCoeffZero, hYSpec]
      simp only [↓reduceIte]
      rw [← hZDef]
      ring
    · have h0 : dualDerivation4 p V i ((V.differenceChartEquations p j).coeff 0) = 0 := by
        simp [dualDerivation_coeff_zero, Ne.symm hji]
      have hDerivOther : dualDerivation4 p V i ((V.differenceChartEquations p j).coeff 1) = 0 := by
        simp [dualDerivation_coeff_one, Ne.symm hji]
      rw [taylorOperator_const_mul _ _ _ _ h0, taylorOperator_const_mul _ _ _ _ hDerivOther]
      simp only [hji, ↓reduceIte, add_zero]

private theorem partial_elimination_append (L L' : List V.dependent) {d : ℝ}
    {F : CoordPolynomial (PrimeCoordinates.PrimeFieldClosure p) (fun _ : ι => 2)} (h : hasPartialWittElimination p V L' d F) :
    hasPartialWittElimination p V (L ++ L') (d + L.length * (4 * combinedDegreeBound4 V)) (eliminateWittCoordinates p V L F) := by
  induction L with
  | nil => simpa [eliminateWittCoordinates] using h
  | cons i L ih =>
    have := partial_elimination_cons p V i ih
    simp only [eliminateWittCoordinates, List.foldr_cons, List.cons_append, List.length_cons] at this ⊢
    rw [show d + ((L.length + 1 : ℕ) : ℝ) * (4 * (combinedDegreeBound4 V : ℝ)) =
      d + L.length * (4 * combinedDegreeBound4 V) + 4 * combinedDegreeBound4 V by push_cast; ring]
    exact this

end WeightBounds4

private theorem frobenius_lift_x_mem_weight_at_most_one {ι : Type} (p : ℕ) [Fact p.Prime] {ω : ι → ℝ}
    (hω : ∀ l, 0 ≤ ω l ∧ ω l ≤ 1) (u : ι) :
    wittFrobeniusSubstitution p (fun _ : ι => 2) (PrimeCoordinates.PrimeFieldClosure p) (X u) ∈ weightAtMost p (fun _ : ι => 2) (PrimeCoordinates.PrimeFieldClosure p) ω 1 := by
  classical
  rw [frobenius_lift_X7]
  simpa using pow_frobenius_mem_weightAtMost p hω u 1

private theorem witt_generators_mem_relation_space {ι : Type} [DecidableEq ι] (p : ℕ) [Fact p.Prime]
    (V : JacobianPresentation ι) {k' : ℕ} (hk : 1 ≤ k') (i : V.dependent) :
    (V.differenceChartEquations p i).coeff 1 ∈ relationSpace p (PrimeCoordinates.PrimeFieldClosure p) 2 k' (V.differenceChartEquations p) ∧
      (V.differenceChartEquations p i).coeff 0 ^ p ∈ relationSpace p (PrimeCoordinates.PrimeFieldClosure p) 2 k' (V.differenceChartEquations p) := by
  have hp0 : (p : ℝ) ≠ 0 := by exact_mod_cast (Fact.out : p.Prime).ne_zero
  have hWeightSingle : indexWeight p 1 (Finsupp.single (wittOneIndex i) 1) = 1 := by
    simp [indexWeight, Finsupp.weight_single, coordWeight_first]
  have hWeightSinglePow : indexWeight p 1 (Finsupp.single (wittZeroIndex i) p) = 1 := by
    simp [indexWeight, Finsupp.weight_single, coord_weight_zero_coord, hp0]
  have hk' : (1 : ℝ) ≤ k' := by exact_mod_cast hk
  refine ⟨Submodule.mem_map.2 ⟨X (wittOneIndex i), Submodule.mem_inf.2 ⟨mem_weightedDegGeOne.2 ?_, mem_weightAtMost_iff.2 ?_⟩, ?_⟩,
    Submodule.mem_map.2 ⟨X (wittZeroIndex i) ^ p, Submodule.mem_inf.2 ⟨mem_weightedDegGeOne.2 ?_, mem_weightAtMost_iff.2 ?_⟩, ?_⟩⟩
  · intro a ha
    rw [support_X, Finset.mem_singleton] at ha
    rw [ha, hWeightSingle]
  · intro a ha
    rw [support_X, Finset.mem_singleton] at ha
    rw [ha, hWeightSingle]
    exact hk'
  · change ev (PrimeCoordinates.PrimeFieldClosure p) (fun _ : V.dependent => 2) (V.differenceChartEquations p) (X (wittOneIndex i)) = _
    unfold ev
    rw [aeval_X]
    rfl
  · intro a ha
    rw [support_X_pow, Finset.mem_singleton] at ha
    rw [ha, hWeightSinglePow]
  · intro a ha
    rw [support_X_pow, Finset.mem_singleton] at ha
    rw [ha, hWeightSinglePow]
    exact hk'
  · change ev (PrimeCoordinates.PrimeFieldClosure p) (fun _ : V.dependent => 2) (V.differenceChartEquations p)
      (X (wittZeroIndex i) ^ p) = _
    unfold ev
    rw [map_pow, aeval_X]
    rfl

private theorem exists_nonzero_null_of_witt_relation {ι : Type} [DecidableEq ι] (V : JacobianPresentation ι)
    (k T k₁ a p : ℕ) [Fact p.Prime] (τ : ι → ℝ) (hτ : ∀ l, 0 ≤ τ l ∧ τ l ≤ 1) (u : ι) (γ : ℝ)
    (P R : CoordPolynomial (PrimeCoordinates.PrimeFieldClosure p) (fun _ : ι => 2))
    (B : V.dependent → Fin 2 → CoordPolynomial (PrimeCoordinates.PrimeFieldClosure p) (fun _ : ι => 2))
    (hPWeight2 : P ∈ weightAtMost p _ _ 1 k) (hRWeight4 : R ∈ weightAtMost p _ _ 1 k) (hPWeightTau : P ∈ weightAtMost p _ _ τ γ)
    (hB : ∀ i j, B i j ∈ weightAtMost p _ _ 1 k₁)
    (hrel : V.frobeniusDelta p ^ T * (P - wittFrobeniusSubstitution p _ _ (X u) * R) =
      ∑ i, ∑ j, B i j * (V.differenceChartEquations p i).coeff j)
    (z : ι → ℤ) (hz : ∀ i, eval z (V.eqn i) = 0) (hNotDvd21 : ¬ (p : ℤ) ∣ eval z V.Δ)
    (hPz : ev (PrimeCoordinates.PrimeFieldClosure p) _ (integerWittPoint p (PrimeCoordinates.PrimeFieldClosure p) z) P ≠ 0) :
    ∃ P' ∈ null p (PrimeCoordinates.PrimeFieldClosure p) 2 (T * combinedDegreeBound4 V + a * (k + 1) + k₁ +
        Fintype.card V.dependent * (4 * combinedDegreeBound4 V) + 1) (V.differenceChartEquations p) τ
        (fun _ => a * γ +
          ((T * combinedDegreeBound4 V + Fintype.card V.dependent * (4 * combinedDegreeBound4 V) : ℕ) : ℝ))
        (fun _ (_ : Unit) => wittFrobeniusSubstitution p (fun _ : ι => 2) (PrimeCoordinates.PrimeFieldClosure p) (X u) ^ a) 1,
      ev (PrimeCoordinates.PrimeFieldClosure p) _ (integerWittPoint p (PrimeCoordinates.PrimeFieldClosure p) z) P' ≠ 0 := by
  have h1 : ∀ l : ι, (0 : ℝ) ≤ (1 : ι → ℝ) l ∧ (1 : ι → ℝ) l ≤ 1 := fun _ => ⟨zero_le_one, le_rfl⟩
  have hpos : (0 : ℝ) < p := by exact_mod_cast (Fact.out : p.Prime).pos
  obtain ⟨L, hLDef⟩ : ∃ L : List V.dependent, L = (Finset.univ : Finset V.dependent).toList :=
    ⟨_, rfl⟩
  have hLLength : (L.length : ℝ) = Fintype.card V.dependent := by
    rw [hLDef, Finset.length_toList]
    rfl
  have hOmegaBound : ∀ {ω : ι → ℝ}, (∀ l, 0 ≤ ω l ∧ ω l ≤ 1) →
      V.frobeniusDelta p ∈ weightAtMost p (fun _ : ι => 2) (PrimeCoordinates.PrimeFieldClosure p) ω (combinedDegreeBound4 V) := by
    intro ω hω
    rw [frobenius_lift_delta_eq_pow]
    refine weight_at_most_mono26 p ?_ (pow_mem_weight_le (embedding_mem_weightAtMost p hω V.Δ) p)
    have e : (p : ℝ) * ((V.Δ.totalDegree : ℝ) / p) = V.Δ.totalDegree := by field_simp
    rw [e]
    exact_mod_cast delta_degree_le_imported_bound V
  have hDerivFrobPow : ∀ i, dualDerivation4 p V i (wittFrobeniusSubstitution p (fun _ : ι => 2) (PrimeCoordinates.PrimeFieldClosure p) (X u) ^ a) = 0 := by
    intro i
    rw [frobenius_lift_X7, ← pow_mul, mul_comm, pow_mul]
    exact chart_derivation_pow_prime p V i _
  obtain ⟨S, hS⟩ : ∃ S, S = ∑ m ∈ Finset.range a,
      P ^ m * (wittFrobeniusSubstitution p (fun _ : ι => 2) (PrimeCoordinates.PrimeFieldClosure p) (X u) * R) ^ (a - 1 - m) := ⟨_, rfl⟩
  have hDecomp : V.frobeniusDelta p ^ T * P ^ a =
      wittFrobeniusSubstitution p (fun _ : ι => 2) (PrimeCoordinates.PrimeFieldClosure p) (X u) ^ a * (V.frobeniusDelta p ^ T * R ^ a) +
        S * ∑ i, ∑ j, B i j * (V.differenceChartEquations p i).coeff j := by
    have hg := geom_sum₂_mul P (wittFrobeniusSubstitution p (fun _ : ι => 2) (PrimeCoordinates.PrimeFieldClosure p) (X u) * R) a
    rw [← hS] at hg
    rw [← hrel]
    linear_combination (-(V.frobeniusDelta p ^ T)) * hg
  have hSWeight : S ∈ weightAtMost p (fun _ : ι => 2) (PrimeCoordinates.PrimeFieldClosure p) 1 (a * (k + 1)) := by
    rw [hS]
    refine Submodule.sum_mem _ fun m hm => ?_
    have hm' : m < a := Finset.mem_range.1 hm
    have hP1 : P ∈ weightAtMost p (fun _ : ι => 2) (PrimeCoordinates.PrimeFieldClosure p) 1 (k + 1) :=
      weight_at_most_mono26 p (by linarith) hPWeight2
    have hxR : wittFrobeniusSubstitution p (fun _ : ι => 2) (PrimeCoordinates.PrimeFieldClosure p) (X u) * R ∈
        weightAtMost p (fun _ : ι => 2) (PrimeCoordinates.PrimeFieldClosure p) 1 (k + 1) :=
      weight_at_most_mono26 p (by linarith) (mul_mem_weightAtMost (frobenius_lift_x_mem_weight_at_most_one p h1 u) hRWeight4)
    refine weight_at_most_mono26 p ?_ (mul_mem_weightAtMost (pow_mem_weight_le hP1 m) (pow_mem_weight_le hxR (a - 1 - m)))
    have hsum : ((m : ℕ) : ℝ) + ((a - 1 - m : ℕ) : ℝ) ≤ a := by
      exact_mod_cast (by omega : m + (a - 1 - m) ≤ a)
    have hk : (0 : ℝ) ≤ k + 1 := by positivity
    nlinarith [mul_le_mul_of_nonneg_right hsum hk]
  have hstart : hasPartialWittElimination p V [] (a * (k + 1) + k₁) (S * ∑ i, ∑ j, B i j * (V.differenceChartEquations p i).coeff j) := by
    refine ⟨fun i => S * B i 0, fun i => S * B i 1, fun _ => 0,
      fun i => ⟨mul_mem_weightAtMost hSWeight (hB i 0), mul_mem_weightAtMost hSWeight (hB i 1), Submodule.zero_mem _⟩,
      fun i hi => by simp at hi, ?_⟩
    rw [Finset.mul_sum]
    refine Finset.sum_congr rfl fun i _ => ?_
    rw [Fin.sum_univ_two]
    have e0 : ((0 : Fin 2) : ℕ) = 0 := rfl
    have e1 : ((1 : Fin 2) : ℕ) = 1 := rfl
    rw [e0, e1]
    ring
  obtain ⟨A', B', C', hIndexWeightEq, hElimEq, hfin⟩ := partial_elimination_append p V L [] hstart
  have hA : ∀ i, A' i = 0 := fun i => hElimEq i (by simp [hLDef])
  have hElimDecomp : eliminateWittCoordinates p V L (V.frobeniusDelta p ^ T * P ^ a) =
      wittFrobeniusSubstitution p (fun _ : ι => 2) (PrimeCoordinates.PrimeFieldClosure p) (X u) ^ a * eliminateWittCoordinates p V L (V.frobeniusDelta p ^ T * R ^ a) +
        ∑ i, ((V.differenceChartEquations p i).coeff 1 * B' i + (V.differenceChartEquations p i).coeff 0 ^ p * C' i) := by
    rw [hDecomp, eliminate_coordinates_add, eliminate_coordinates_mul_constant p V L hDerivFrobPow, hfin]
    simp [hA]
  have hk : 1 ≤ T * combinedDegreeBound4 V + a * (k + 1) + k₁ +
      Fintype.card V.dependent * (4 * combinedDegreeBound4 V) + 1 := by omega
  have hbound : ∀ x : ℝ, x ≤ a * (k + 1) + k₁ + T * combinedDegreeBound4 V →
      x + L.length * (4 * combinedDegreeBound4 V) ≤ ((T * combinedDegreeBound4 V + a * (k + 1) + k₁ +
        Fintype.card V.dependent * (4 * combinedDegreeBound4 V) + 1 : ℕ) : ℝ) := by
    intro x hx
    rw [hLLength]
    push_cast
    linarith
  have hak : (a : ℝ) * k ≤ a * (k + 1) := by nlinarith [(Nat.cast_nonneg a : (0 : ℝ) ≤ a)]
  have hTDegNonneg : (0 : ℝ) ≤ T * combinedDegreeBound4 V := by positivity
  have hk₁ : (0 : ℝ) ≤ k₁ := by positivity
  have hPWeight3 := eliminate_coordinates_weight_le p V h1 L (mul_mem_weightAtMost (pow_mem_weight_le (hOmegaBound h1) T) (pow_mem_weight_le hPWeight2 a))
  have hRWeight := eliminate_coordinates_weight_le p V h1 L (mul_mem_weightAtMost (pow_mem_weight_le (hOmegaBound h1) T) (pow_mem_weight_le hRWeight4 a))
  have hwt := eliminate_coordinates_weight_le p V hτ L (mul_mem_weightAtMost (pow_mem_weight_le (hOmegaBound hτ) T) (pow_mem_weight_le hPWeightTau a))
  refine ⟨eliminateWittCoordinates p V L (V.frobeniusDelta p ^ T * P ^ a), ?_, ?_⟩
  · refine Submodule.mem_sup_right (Submodule.mem_inf.2 ⟨Submodule.mem_inf.2
      ⟨weight_at_most_mono26 p (hbound _ (by linarith)) hPWeight3, weight_at_most_mono26 p (le_of_eq ?_) hwt⟩,
      Submodule.mem_iInf _ |>.2 fun _ => ?_⟩)
    · rw [hLLength]
      push_cast
      ring
    · rw [hElimDecomp]
      refine Submodule.add_mem _ (Submodule.mul_mem_mul (Submodule.mem_sup_left
        (Submodule.mem_sup_left (Submodule.mem_span_singleton_self _)))
        (weight_at_most_mono26 p (hbound _ (by linarith)) hRWeight)) (Submodule.sum_mem _ fun i _ => ?_)
      refine Submodule.add_mem _ (Submodule.mul_mem_mul (Submodule.mem_sup_left
        (Submodule.mem_sup_right (witt_generators_mem_relation_space p V hk i).1))
        (weight_at_most_mono26 p (hbound _ (by linarith)) (hIndexWeightEq i).2.1))
        (Submodule.mul_mem_mul (Submodule.mem_sup_left
        (Submodule.mem_sup_right (witt_generators_mem_relation_space p V hk i).2))
        (weight_at_most_mono26 p (hbound _ (by linarith)) (hIndexWeightEq i).2.2))
  · rw [eval_eliminate_coordinates p V z hz, map_mul, map_pow, map_pow, frobenius_lift_delta_eq_pow, map_pow, eval_integerWittPoint_embedding]
    have hDeltaNe : (eval z V.Δ : PrimeCoordinates.PrimeFieldClosure p) ≠ 0 := by
      rw [Ne, CharP.intCast_eq_zero_iff (PrimeCoordinates.PrimeFieldClosure p) p]
      exact hNotDvd21
    exact mul_ne_zero (pow_ne_zero _ hDeltaNe)
      (mul_ne_zero (pow_ne_zero _ (pow_ne_zero _ hDeltaNe)) (pow_ne_zero _ hPz))


private theorem total_degree_pderiv_le {σ : Type} (P : MvPolynomial σ ℤ) (i : σ) :
    (pderiv i P).totalDegree ≤ P.totalDegree := by
  classical
  conv_lhs => rw [P.as_sum]
  rw [map_sum]
  refine (totalDegree_finsetSum _ _).trans (Finset.sup_le fun a ha => ?_)
  rw [pderiv_monomial]
  refine (totalDegree_monomial_le _ _).trans (le_trans ?_ (le_totalDegree ha))
  set e : σ →₀ ℕ := a - Finsupp.single i 1 with he
  change ∑ j ∈ e.support, e j ≤ ∑ j ∈ a.support, a j
  calc ∑ j ∈ e.support, e j
      ≤ ∑ j ∈ e.support, a j :=
        Finset.sum_le_sum fun j _ => by rw [he, Finsupp.tsub_apply]; exact Nat.sub_le _ _
    _ ≤ ∑ j ∈ a.support, a j := Finset.sum_le_sum_of_subset Finsupp.support_tsub

private theorem total_degree_det_le_card_mul2 {n σ : Type} [Fintype n] [DecidableEq n]
    (M : Matrix n n (MvPolynomial σ ℤ)) {d : ℕ} (hM : ∀ i j, (M i j).totalDegree ≤ d) :
    M.det.totalDegree ≤ Fintype.card n * d := by
  rw [Matrix.det_apply]
  refine (totalDegree_finsetSum _ _).trans (Finset.sup_le fun π _ => ?_)
  refine (totalDegree_smul_le _ _).trans ((totalDegree_finsetProd _ _).trans ?_)
  calc ∑ i, (M (π i) i).totalDegree ≤ ∑ _i : n, d := Finset.sum_le_sum fun i _ => hM _ _
    _ = Fintype.card n * d := by simp

private def uniformDegreeBound2 (N : ℕ) : ℕ := 3 * N + N * N

private def uniformEliminationCost (N : ℕ) : ℕ := N * uniformDegreeBound2 N + N * (4 * uniformDegreeBound2 N)

private def uniformRelationWeightBound (N a : ℕ) : ℕ := a * (N + 1) + (uniformEliminationCost N + N + 1)

section Size

variable {ι : Type} [Fintype ι] [DecidableEq ι] (V : JacobianPresentation ι)

private theorem card_dependent_le_of_bounded {N : ℕ} (hV : V.HasComplexityAtMost N) :
    Fintype.card V.dependent ≤ N := by
  rw [Fintype.card_coe]
  exact (Finset.card_le_univ _).trans hV.1

private theorem adjugate_coeff_degree_le_of_bounded {N : ℕ} (hV : V.HasComplexityAtMost N) (hΔ : V.Δ ≠ 0)
    (l i : V.dependent) : (scaledAdjugateEntry V l i).totalDegree ≤ N + N * N := by
  have hc : V.Δ = (dependentJacobian2 V).det * discriminantCofactor V := Classical.choose_spec V.dvd2
  have hDetNe : (dependentJacobian2 V).det ≠ 0 := fun h => hΔ (by rw [hc, h, zero_mul])
  have hNe : discriminantCofactor V ≠ 0 := fun h => hΔ (by rw [hc, h, mul_zero])
  have h1 : (discriminantCofactor V).totalDegree ≤ N := by
    have e := totalDegree_mul_of_isDomain hDetNe hNe
    rw [← hc] at e
    have := hV.2.2.1
    omega
  have h2 : ((dependentJacobian2 V).adjugate l i).totalDegree ≤ N * N := by
    rw [Matrix.adjugate_apply]
    refine (total_degree_det_le_card_mul2 _ (d := N) fun r c => ?_).trans
      (Nat.mul_le_mul_right N (card_dependent_le_of_bounded V hV))
    rw [Matrix.updateRow_apply]
    split_ifs
    · rw [Pi.single_apply]
      split_ifs <;> simp
    · exact (total_degree_pderiv_le _ _).trans (hV.2.1 r).1
  exact (totalDegree_mul _ _).trans (Nat.add_le_add h1 h2)

private theorem imported_degree_bound_le_uniform_degree_bound {N : ℕ} (hV : V.HasComplexityAtMost N) (hΔ : V.Δ ≠ 0) :
    combinedDegreeBound4 V ≤ uniformDegreeBound2 N := by
  have h1 : ((Finset.univ : Finset V.dependent).sup fun i => (V.eqn i).totalDegree) ≤ N :=
    Finset.sup_le fun i _ => (hV.2.1 i).1
  have h3 : ((Finset.univ : Finset (V.dependent × V.dependent)).sup fun li =>
      (scaledAdjugateEntry V li.1 li.2).totalDegree) ≤ N + N * N :=
    Finset.sup_le fun li _ => adjugate_coeff_degree_le_of_bounded V hV hΔ li.1 li.2
  have h2 := hV.2.2.1
  unfold combinedDegreeBound4 uniformDegreeBound2
  omega

end Size

private theorem null_mono_of_le2 (p : ℕ) [Fact p.Prime] (K : Type) [Field K] {ι κ φ : Type} (n : ℕ)
    {k k' : ℕ} (hk : k ≤ k') (r : CoordinateFamily p κ (CoordPolynomial K fun _ : ι => n)) (τ : ι → ℝ) {γ γ' : ℕ → ℝ}
    (hγ : ∀ j, γ j ≤ γ' j) (U : ℕ → φ → CoordPolynomial K fun _ : ι => n) :
    ∀ j, null p K n k r τ γ U j ≤ null p K n k' r τ γ' U j
  | 0 => le_rfl
  | j + 1 => by
    have hle : ∀ {ω : ι → ℝ} {c c' : ℝ}, c ≤ c' →
        weightAtMost p (fun _ : ι => n) K ω c ≤ weightAtMost p (fun _ : ι => n) K ω c' :=
      fun h _ hQ => mem_weightAtMost_iff.2 fun a ha => (mem_weightAtMost_iff.1 hQ a ha).trans h
    have hk' : weightAtMost p (fun _ : ι => n) K 1 k ≤ weightAtMost p (fun _ : ι => n) K 1 k' :=
      hle (by exact_mod_cast hk)
    have h0 : relationSpace p K n k r ≤ relationSpace p K n k' r := by
      unfold relationSpace
      exact Submodule.map_mono (inf_le_inf_left _
        fun _ hQ => mem_weightAtMost_iff.2 fun a ha => (mem_weightAtMost_iff.1 hQ a ha).trans (by exact_mod_cast hk))
    have ih := null_mono_of_le2 p K n hk r τ hγ U j
    simp only [null]
    exact sup_le_sup ih (inf_le_inf (inf_le_inf hk' (hle (hγ j)))
      (iInf_mono fun f => mul_le_mul' (sup_le_sup (sup_le_sup le_rfl h0) ih) hk'))

private theorem primrec_uniform_degree_bound : Primrec uniformDegreeBound2 :=
  Primrec.nat_add.comp (Primrec.nat_mul.comp (Primrec.const 3) Primrec.id)
    (Primrec.nat_mul.comp Primrec.id Primrec.id)

private theorem primrec_uniform_elimination_cost : Primrec uniformEliminationCost :=
  Primrec.nat_add.comp (Primrec.nat_mul.comp Primrec.id primrec_uniform_degree_bound)
    (Primrec.nat_mul.comp Primrec.id
      (Primrec.nat_mul.comp (Primrec.const 4) primrec_uniform_degree_bound))

private theorem primrec_uniform_relation_weight_bound : Primrec₂ uniformRelationWeightBound :=
  Primrec.nat_add.comp (Primrec.nat_mul.comp Primrec.snd (Primrec.succ.comp Primrec.fst))
    (Primrec.succ.comp (Primrec.nat_add.comp (primrec_uniform_elimination_cost.comp Primrec.fst) Primrec.fst))

theorem computable_witt_elimination_bounds : computableAuxiliaryBounds := by
  refine ⟨uniformEliminationCost, fun _ => 0, uniformRelationWeightBound, primrec_uniform_elimination_cost.to_comp, Computable.const 0,
    primrec_uniform_relation_weight_bound.to_comp, ?_⟩
  intro ι _ _ V N k T k₁ hV hk hT hk₁ a _ p _ _ τ hτ u γ P R B hPWeight2 hRWeight4 hPWeightTau hB hrel z hz hNotDvd21 hPz
  have hΔ : V.Δ ≠ 0 := fun h => hNotDvd21 (by simp [h])
  have hD := imported_degree_bound_le_uniform_degree_bound V hV hΔ
  have hcard := card_dependent_le_of_bounded V hV
  have h1 := Nat.mul_le_mul hT hD
  have h2 := Nat.mul_le_mul hcard (Nat.mul_le_mul_left 4 hD)
  have h3 := Nat.mul_le_mul_left a (Nat.add_le_add_right hk 1)
  obtain ⟨P', hP', hPEval⟩ :=
    exists_nonzero_null_of_witt_relation V k T k₁ a p τ hτ u γ P R B hPWeight2 hRWeight4 hPWeightTau hB hrel z hz hNotDvd21 hPz
  refine ⟨P', null_mono_of_le2 p (PrimeCoordinates.PrimeFieldClosure p) 2 ?_ (V.differenceChartEquations p) τ ?_ _ 1 hP', hPEval⟩
  · unfold uniformRelationWeightBound uniformEliminationCost
    omega
  · intro _
    have hC : T * combinedDegreeBound4 V + Fintype.card V.dependent * (4 * combinedDegreeBound4 V) ≤
        uniformEliminationCost N := by
      unfold uniformEliminationCost
      omega
    have hC' : ((T * combinedDegreeBound4 V + Fintype.card V.dependent * (4 * combinedDegreeBound4 V) : ℕ) : ℝ) ≤
        uniformEliminationCost N := by exact_mod_cast hC
    linarith

end ArithmeticCore.AbelianHeights2
