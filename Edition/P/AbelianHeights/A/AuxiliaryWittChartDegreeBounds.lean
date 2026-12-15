/- Reading edition
Bounds degrees of specialized chart expressions and Witt coordinate substitutions, then
combines these estimates into a monotone explicit bound for auxiliary variable degrees.
-/

module
public import P.AbelianHeights.C.ChartWittPolynomialClearing
public import P.AbelianHeights.S.SecondWittCoordinateOfPolynomialEvaluation

@[expose] public section

noncomputable section

namespace ArithmeticCore.AbelianHeights2

open MvPolynomial AuxiliaryTheory AuxiliaryTheory.CoordinateModels.WittPolynomials AtlasAssembly

variable {𝒞 : Cone} {d₀ d' : ℕ}

section Setup8

private theorem total_degree_eval2_le_of_support {σ τ R K : Type*} [CommRing R] [CommRing K]
    (φ : R →+* MvPolynomial σ K) (hφ : ∀ r, (φ r).totalDegree = 0) (g : τ → MvPolynomial σ K)
    (F : MvPolynomial τ R) (B : ℕ)
    (hB : ∀ m ∈ F.support, (m.sum fun j k => k * (g j).totalDegree) ≤ B) :
    (eval₂Hom φ g F).totalDegree ≤ B := by
  rw [coe_eval₂Hom, eval₂_eq]
  refine totalDegree_finsetSum_le fun m hm => ?_
  refine (totalDegree_mul _ _).trans ?_
  rw [hφ, zero_add]
  refine (totalDegree_finsetProd _ _).trans
    ((Finset.sum_le_sum fun j _ => totalDegree_pow _ _).trans ?_)
  exact hB m hm

private theorem total_degree_int_cast_eq_zero {σ K : Type*} [CommRing K] (n : ℤ) :
    (Int.castRingHom (MvPolynomial σ K) n).totalDegree = 0 := by
  rw [eq_intCast, ← map_intCast (C : K →+* MvPolynomial σ K)]
  exact totalDegree_C _

private theorem total_degree_polynomial_eval_le {σ K : Type*} [CommRing K]
    (q : Polynomial (MvPolynomial σ K)) (x : MvPolynomial σ K) (A D B : ℕ)
    (hA : ∀ n, (q.coeff n).totalDegree ≤ A) (hD : q.natDegree ≤ D) (hx : x.totalDegree ≤ B) :
    (q.eval x).totalDegree ≤ A + D * B := by
  rw [Polynomial.eval_eq_sum_range]
  refine totalDegree_finsetSum_le fun i hi => ?_
  refine (totalDegree_mul _ _).trans (add_le_add (hA i) ((totalDegree_pow _ _).trans ?_))
  have : i ≤ D := by have := Finset.mem_range.1 hi; omega
  exact Nat.mul_le_mul this hx

private theorem coeff_degree_sum_C_mul_X_pow_le {σ K : Type*} [CommRing K] {d : ℕ}
    (f : Fin d → MvPolynomial σ K) (A : ℕ) (hf : ∀ k, (f k).totalDegree ≤ A) (n : ℕ) :
    ((∑ k : Fin d, Polynomial.C (f k) * Polynomial.X ^ (k : ℕ)).coeff n).totalDegree ≤ A := by
  rw [Polynomial.finsetSum_coeff]
  refine totalDegree_finsetSum_le fun k _ => ?_
  rw [Polynomial.coeff_C_mul_X_pow]
  split_ifs
  · exact hf k
  · simp

private theorem nat_degree_sum_C_mul_X_pow_le {R : Type*} [CommRing R] {d : ℕ} (f : Fin d → R) :
    (∑ k : Fin d, Polynomial.C (f k) * Polynomial.X ^ (k : ℕ)).natDegree ≤ d :=
  Polynomial.natDegree_sum_le_of_forall_le _ _ fun k _ =>
    (Polynomial.natDegree_C_mul_X_pow_le _ _).trans k.2.le

private theorem coeff_degree_monic_sum_le {σ K : Type*} [CommRing K] {d : ℕ}
    (f : Fin d → MvPolynomial σ K) (A : ℕ) (hf : ∀ k, (f k).totalDegree ≤ A) (n : ℕ) :
    ((Polynomial.X ^ d + ∑ k : Fin d, Polynomial.C (f k) * Polynomial.X ^ (k : ℕ)).coeff
      n).totalDegree ≤ A := by
  rw [Polynomial.coeff_add]
  refine (totalDegree_add _ _).trans (max_le ?_ (coeff_degree_sum_C_mul_X_pow_le f A hf n))
  rw [Polynomial.coeff_X_pow]
  split_ifs <;> simp

private theorem nat_degree_monic_sum_le {R : Type*} [CommRing R] {d : ℕ} (f : Fin d → R) :
    (Polynomial.X ^ d + ∑ k : Fin d, Polynomial.C (f k) * Polynomial.X ^ (k : ℕ)).natDegree ≤ d :=
  (Polynomial.natDegree_add_le _ _).trans (max_le (Polynomial.natDegree_X_pow_le d)
    (nat_degree_sum_C_mul_X_pow_le f))

private theorem total_degree_derivative_coeff_le {σ K : Type*} [CommRing K]
    (q : Polynomial (MvPolynomial σ K)) (A : ℕ) (hq : ∀ n, (q.coeff n).totalDegree ≤ A) (n : ℕ) :
    ((Polynomial.derivative q).coeff n).totalDegree ≤ A := by
  rw [Polynomial.coeff_derivative]
  refine (totalDegree_mul _ _).trans ?_
  have h0 : ((n : MvPolynomial σ K) + 1).totalDegree = 0 := by
    rw [← Nat.cast_succ, ← map_natCast (C : K →+* MvPolynomial σ K)]
    exact totalDegree_C _
  rw [h0, add_zero]
  exact hq _

variable (K : Type) [CommRing K] [Nontrivial K]

private theorem total_degree_coord_zero_ratio_le (t : AtlasAssembly 𝒞 d₀ d') :
    (coordZeroRatio K t : AuxWittPoly 𝒞 d₀ d' K).totalDegree ≤ 2 := by
  refine (totalDegree_mul _ _).trans ?_
  simp [wittVar, trueVariable, totalDegree_X]

private theorem total_degree_active_coord_ratio_le (c : Bool) (t : AtlasAssembly 𝒞 d₀ d') :
    (if isCopyCoord c t then coordZeroRatio K t else (0 : AuxWittPoly 𝒞 d₀ d' K)).totalDegree ≤ 2 := by
  split_ifs
  · exact total_degree_coord_zero_ratio_le K t
  · simp

private theorem total_degree_chart_coeff_zero_map_le (c : Bool) (q : CoordPoly 𝒞 d₀ d') :
    (chartCoeffZeroMap K c q).totalDegree ≤ 2 * q.totalDegree := by
  refine total_degree_eval2_le_of_support _ (fun r => total_degree_int_cast_eq_zero r) _ _ _ fun m hm => ?_
  calc (m.sum fun j k => k * (if isCopyCoord c j then coordZeroRatio K j else 0).totalDegree)
      ≤ m.sum fun _ k => k * 2 :=
        Finset.sum_le_sum fun j _ => Nat.mul_le_mul_left _ (total_degree_active_coord_ratio_le K c j)
    _ = 2 * m.sum fun _ k => k := by
        simp only [Finsupp.sum, Finset.mul_sum]; exact Finset.sum_congr rfl fun _ _ => by ring
    _ ≤ 2 * q.totalDegree := Nat.mul_le_mul_left _ (le_totalDegree hm)

private theorem total_degree_chart_eval_le (c : Bool) (q : Polynomial (CoordPoly 𝒞 d₀ d'))
    (x : AuxWittPoly 𝒞 d₀ d' K) (D B : ℕ) (hq : ∀ n, (q.coeff n).totalDegree ≤ 1)
    (hD : q.natDegree ≤ D) (hx : x.totalDegree ≤ B) :
    ((q.map (chartCoeffZeroMap K c)).eval x).totalDegree ≤ 2 + D * B := by
  refine total_degree_polynomial_eval_le _ _ 2 D B (fun n => ?_) ((Polynomial.natDegree_map_le).trans hD) hx
  rw [Polynomial.coeff_map]
  exact (total_degree_chart_coeff_zero_map_le K c _).trans (by have := hq n; omega)

private theorem total_degree_x_le_one (t : AtlasAssembly 𝒞 d₀ d') :
    (X t : CoordPoly 𝒞 d₀ d').totalDegree ≤ 1 := by
  rw [totalDegree_X]

private theorem total_degree_root_variable_le : (falseVariable K : AuxWittPoly 𝒞 d₀ d' K).totalDegree ≤ 1 := by
  simp [falseVariable, totalDegree_X]

private theorem total_degree_specialized_root_le (c : Bool) :
    (specializedRootExpr K c : AuxWittPoly 𝒞 d₀ d' K).totalDegree ≤ d' + 2 := by
  have := total_degree_chart_eval_le K c (embeddingPoly (𝒞 := 𝒞) (d₀ := d₀) c) (falseVariable K) d' 1
    (coeff_degree_sum_C_mul_X_pow_le _ 1 fun k => total_degree_x_le_one _) (nat_degree_sum_C_mul_X_pow_le _)
    (total_degree_root_variable_le K)
  unfold specializedRootExpr
  omega

private theorem total_degree_eval_at_root_le (c : Bool) (q : Polynomial (CoordPoly 𝒞 d₀ d'))
    (hq : ∀ n, (q.coeff n).totalDegree ≤ 1) (hD : q.natDegree ≤ d₀) :
    ((q.map (chartCoeffZeroMap K c)).eval (specializedRootExpr K c)).totalDegree ≤ 2 + d₀ * (d' + 2) :=
  total_degree_chart_eval_le K c q _ d₀ (d' + 2) hq hD (total_degree_specialized_root_le K c)

private theorem minpoly_coeff_total_degree_le (c : Bool) (n : ℕ) :
    ((baseMinpoly (𝒞 := 𝒞) (d₀ := d₀) (d' := d') c).coeff n).totalDegree ≤ 1 :=
  coeff_degree_monic_sum_le _ 1 (fun _ => total_degree_x_le_one _) n

private theorem minpoly_nat_degree_le (c : Bool) :
    (baseMinpoly (𝒞 := 𝒞) (d₀ := d₀) (d' := d') c).natDegree ≤ d₀ := nat_degree_monic_sum_le _

private theorem minpoly_deriv_at_root_degree_le (c : Bool) :
    (minpolyDerivAtRoot K c : AuxWittPoly 𝒞 d₀ d' K).totalDegree ≤ 2 + d₀ * (d' + 2) := by
  have h1 := minpoly_nat_degree_le (𝒞 := 𝒞) (d₀ := d₀) (d' := d') c
  have h2 := Polynomial.natDegree_derivative_le (baseMinpoly (𝒞 := 𝒞) (d₀ := d₀) (d' := d') c)
  exact total_degree_eval_at_root_le K c _ (total_degree_derivative_coeff_le _ 1 (minpoly_coeff_total_degree_le c))
    (by omega)

private theorem theta_expr_coeff_zero_degree_le (c : Bool) (a : 𝒞.θ) :
    (thetaExprCoeffZero K c a : AuxWittPoly 𝒞 d₀ d' K).totalDegree ≤ 2 + d₀ * (d' + 2) :=
  total_degree_eval_at_root_le K c _ (coeff_degree_sum_C_mul_X_pow_le _ 1 fun _ => total_degree_x_le_one _)
    (nat_degree_sum_C_mul_X_pow_le _)

private theorem theta_rep_deriv_at_root_degree_le (c : Bool) (a : 𝒞.θ) :
    (((Polynomial.derivative (thetaRepPoly (𝒞 := 𝒞) (d₀ := d₀) (d' := d') c a)).map
      (chartCoeffZeroMap K c)).eval (specializedRootExpr K c)).totalDegree ≤ 2 + d₀ * (d' + 2) :=
  total_degree_eval_at_root_le K c _ (total_degree_derivative_coeff_le _ 1
      (coeff_degree_sum_C_mul_X_pow_le _ 1 fun _ => total_degree_x_le_one _))
    (by
      have h1 : (thetaRepPoly (𝒞 := 𝒞) (d₀ := d₀) (d' := d') c a).natDegree ≤ d₀ :=
        nat_degree_sum_C_mul_X_pow_le _
      have h2 := Polynomial.natDegree_derivative_le (thetaRepPoly (𝒞 := 𝒞) (d₀ := d₀) (d' := d') c a)
      omega)

private theorem eta_expr_total_degree_le (c : Bool) (j : 𝒞.η) :
    (etaExpr K c j : AuxWittPoly 𝒞 d₀ d' K).totalDegree ≤ d' + 2 := by
  have := total_degree_chart_eval_le K c (polyOfCoeffs12 (𝒞 := 𝒞) (d₀ := d₀) fun k => X (extVarCoord c j k))
    (falseVariable K) d' 1 (coeff_degree_sum_C_mul_X_pow_le _ 1 fun k => total_degree_x_le_one _)
    (nat_degree_sum_C_mul_X_pow_le _) (total_degree_root_variable_le K)
  unfold etaExpr
  omega

private theorem phi_expr_total_degree_le (c : Bool) (f : 𝒞.Φ) :
    (phiExpr K c f : AuxWittPoly 𝒞 d₀ d' K).totalDegree ≤ d' + 2 := by
  have := total_degree_chart_eval_le K c (formCoeffPoly (𝒞 := 𝒞) (d₀ := d₀) c f)
    (falseVariable K) d' 1 (coeff_degree_sum_C_mul_X_pow_le _ 1 fun k => total_degree_x_le_one _)
    (nat_degree_sum_C_mul_X_pow_le _) (total_degree_root_variable_le K)
  unfold phiExpr
  omega

private theorem coord_one_ratio_total_degree_le (p : ℕ) (c : Bool) (t : AtlasAssembly 𝒞 d₀ d') :
    (coordOneRatio K p c t : AuxWittPoly 𝒞 d₀ d' K).totalDegree ≤ 4 * p + 1 := by
  unfold coordOneRatio
  refine (totalDegree_sub _ _).trans (max_le ?_ ?_)
  · refine (totalDegree_mul _ _).trans ?_
    have h1 := totalDegree_pow (trueVariable K : AuxWittPoly 𝒞 d₀ d' K) p
    simp only [wittVar, trueVariable, totalDegree_X] at h1 ⊢
    omega
  · refine (totalDegree_mul _ _).trans ?_
    refine (add_le_add ((totalDegree_mul _ _).trans (add_le_add (totalDegree_pow _ _) le_rfl))
      (totalDegree_pow _ _)).trans ?_
    simp only [wittVar, trueVariable, totalDegree_X]
    omega

private theorem witt_eval_coeff_one_degree_le (p : ℕ) [Fact p.Prime]
    (z : Fin (d₀ + 1) → AuxWittPoly 𝒞 d₀ d' K) (o : Fin (d₀ + 1) → AuxWittPoly 𝒞 d₀ d' K)
    (hz : ∀ k : Fin (d₀ + 1), (k : ℕ) < d₀ → (z k).totalDegree ≤ 2)
    (hz' : ∀ k : Fin (d₀ + 1), ¬ (k : ℕ) < d₀ → (z k).totalDegree = 0)
    (ho : ∀ k, (o k).totalDegree ≤ 4 * p + 1) (c : Bool) :
    (eval₂Hom (Int.castRingHom _) (Sum.elim (Sum.elim z o) fun _ => specializedRootExpr K c)
      (wittEvalCoeffOnePoly p d₀)).totalDegree ≤ (d' + 2) * (p * d₀) + (4 * p + 1) := by
  obtain ⟨hhom, hDegBound, -⟩ := Classical.choose_spec (exists_witt_eval_coeff_one_polynomial d₀ p)
  refine total_degree_eval2_le_of_support _ (fun r => total_degree_int_cast_eq_zero r) _ _ _ fun m hm => ?_
  have hw := hhom (mem_support_iff.1 hm)
  have h1 := hDegBound m hm
  rw [Finsupp.weight_apply, Finsupp.sum_fintype _ _ (by simp)] at hw
  rw [Finsupp.sum_fintype _ _ (by simp)]
  simp only [Fintype.sum_sum_type, Sum.elim_inl, Sum.elim_inr, smul_eq_mul] at hw ⊢
  have hAuxDeg := total_degree_specialized_root_le K (𝒞 := 𝒞) (d₀ := d₀) (d' := d') c
  have e1 : ∀ k : Fin (d₀ + 1), m (Sum.inl (Sum.inl k)) * (z k).totalDegree ≤
      (d' + 2) * (m (Sum.inl (Sum.inl k)) * (d₀ - (k : ℕ))) := by
    intro k
    by_cases hk : (k : ℕ) < d₀
    · have := hz k hk
      have h2 : 1 ≤ d₀ - (k : ℕ) := by omega
      calc m (Sum.inl (Sum.inl k)) * (z k).totalDegree ≤ m (Sum.inl (Sum.inl k)) * (d' + 2) :=
            Nat.mul_le_mul_left _ (by omega)
        _ ≤ m (Sum.inl (Sum.inl k)) * ((d' + 2) * (d₀ - (k : ℕ))) :=
            Nat.mul_le_mul_left _ (Nat.le_mul_of_pos_right _ h2)
        _ = _ := by ring
    · rw [hz' k hk]; simp
  have e2 : ∀ k : Fin (d₀ + 1), m (Sum.inl (Sum.inr k)) * (o k).totalDegree ≤
      (4 * p + 1) * m (Sum.inl (Sum.inr k)) := fun k => by
    rw [mul_comm]; exact Nat.mul_le_mul_right _ (ho k)
  have hMonDeg : m (Sum.inr ()) * (specializedRootExpr K c : AuxWittPoly 𝒞 d₀ d' K).totalDegree ≤
      (d' + 2) * m (Sum.inr ()) := by rw [mul_comm]; exact Nat.mul_le_mul_right _ hAuxDeg
  have s1 := Finset.sum_le_sum fun k (_ : k ∈ Finset.univ) => e1 k
  have s2 := Finset.sum_le_sum fun k (_ : k ∈ Finset.univ) => e2 k
  rw [← Finset.mul_sum] at s1 s2
  have hw' : ∑ k : Fin (d₀ + 1), m (Sum.inl (Sum.inl k)) * (d₀ - (k : ℕ)) + m (Sum.inr ()) ≤
      p * d₀ := by
    have : ∑ k : Fin (d₀ + 1), m (Sum.inl (Sum.inl k)) * (d₀ - (k : ℕ)) +
        ∑ k : Fin (d₀ + 1), m (Sum.inl (Sum.inr k)) * (p * (d₀ - (k : ℕ))) + m (Sum.inr ()) * 1 =
          p * d₀ := by exact_mod_cast hw
    have := Nat.zero_le (∑ k : Fin (d₀ + 1), m (Sum.inl (Sum.inr k)) * (p * (d₀ - (k : ℕ))))
    omega
  have s2' : (4 * p + 1) * ∑ k : Fin (d₀ + 1), m (Sum.inl (Sum.inr k)) ≤ 4 * p + 1 :=
    (Nat.mul_le_mul_left _ h1).trans (by simp)
  calc _ ≤ (d' + 2) * ∑ k : Fin (d₀ + 1), m (Sum.inl (Sum.inl k)) * (d₀ - (k : ℕ)) +
        (4 * p + 1) * ∑ k : Fin (d₀ + 1), m (Sum.inl (Sum.inr k)) + (d' + 2) * m (Sum.inr ()) :=
        add_le_add (add_le_add s1 s2) hMonDeg
    _ ≤ _ := by nlinarith

end Setup8

section Estimates29

variable (K : Type) [CommRing K] [Nontrivial K]

private theorem minpoly_eval_coeff_one_degree_le (p : ℕ) [Fact p.Prime] (c : Bool) :
    (minpolyEvalCoeffOne K p c : AuxWittPoly 𝒞 d₀ d' K).totalDegree ≤ (d' + 2) * (p * d₀) + (4 * p + 1) := by
  refine witt_eval_coeff_one_degree_le K p _ _ (fun k hk => ?_) (fun k hk => ?_) (fun k => ?_) c
  · simp only [minpolyCoeffZero, dite_eq_left hk]; exact total_degree_coord_zero_ratio_le K _
  · simp only [minpolyCoeffZero, dite_eq_right hk, totalDegree_one]
  · unfold minpolyCoeffOne
    split_ifs
    · exact coord_one_ratio_total_degree_le K p c _
    · simp

private theorem theta_rep_eval_coeff_one_degree_le (p : ℕ) [Fact p.Prime] (c : Bool) (a : 𝒞.θ) :
    (thetaRepEvalCoeffOne K p c a : AuxWittPoly 𝒞 d₀ d' K).totalDegree ≤ (d' + 2) * (p * d₀) + (4 * p + 1) := by
  refine witt_eval_coeff_one_degree_le K p _ _ (fun k hk => ?_) (fun k hk => ?_) (fun k => ?_) c
  · simp only [thetaRepCoeffZero, dite_eq_left hk]; exact total_degree_coord_zero_ratio_le K _
  · simp only [thetaRepCoeffZero, dite_eq_right hk, totalDegree_zero]
  · unfold thetaRepCoeffOne
    split_ifs
    · exact coord_one_ratio_total_degree_le K p c _
    · simp

private theorem theta_coeff_one_num_degree_le (p : ℕ) [Fact p.Prime] (c : Bool) (a : 𝒞.θ) :
    (thetaExprCoeffOneNum K p c a : AuxWittPoly 𝒞 d₀ d' K).totalDegree ≤
      p * ((2 + d₀ * (d' + 2)) + (d' + 2) * d₀ + 5) := by
  have hp : 1 ≤ p := (Fact.out : p.Prime).one_lt.le
  have h1 := theta_rep_deriv_at_root_degree_le K (𝒞 := 𝒞) (d₀ := d₀) (d' := d') c a
  have h2 := minpoly_deriv_at_root_degree_le K (𝒞 := 𝒞) (d₀ := d₀) (d' := d') c
  have h3 := minpoly_eval_coeff_one_degree_le K (𝒞 := 𝒞) (d₀ := d₀) (d' := d') p c
  have h4 := theta_rep_eval_coeff_one_degree_le K (𝒞 := 𝒞) (d₀ := d₀) (d' := d') p c a
  unfold thetaExprCoeffOneNum
  refine (totalDegree_add _ _).trans (max_le ?_ ?_)
  · refine (totalDegree_mul _ _).trans ?_
    rw [totalDegree_neg]
    have := (totalDegree_pow
      (((Polynomial.derivative (thetaRepPoly (𝒞 := 𝒞) (d₀ := d₀) (d' := d') c a)).map
        (chartCoeffZeroMap K c)).eval (specializedRootExpr K c)) p)
    have := Nat.mul_le_mul_left p h1
    nlinarith
  · refine (totalDegree_mul _ _).trans ?_
    have := totalDegree_pow (minpolyDerivAtRoot K c : AuxWittPoly 𝒞 d₀ d' K) p
    have := Nat.mul_le_mul_left p h2
    nlinarith

omit [Nontrivial K] in
private theorem homogenized_witt_eval_degree_le {ι : Type} {dep : ι → ℕ} (g : ℕ) (P : CoordPolynomial K dep)
    (G : CoordIndex dep ⊕ Unit → AuxWittPoly 𝒞 d₀ d' K) (Y M W : ℕ)
    (hG : ∀ v, (G (Sum.inl v)).totalDegree ≤ Y + v.1.2 * M)
    (hW : (G (Sum.inr ())).totalDegree ≤ W) :
    (aeval G (homogenizeWittWeight K g P)).totalDegree ≤
      Y * P.totalDegree + M * weightedTotalDegree (fun v : CoordIndex dep => v.1.2) P + g * W := by
  unfold homogenizeWittWeight
  rw [map_sum]
  refine totalDegree_finsetSum_le fun m hm => ?_
  rw [aeval_monomial]
  refine (totalDegree_mul _ _).trans ?_
  rw [show algebraMap K (AuxWittPoly 𝒞 d₀ d' K) (P.coeff m) = C (P.coeff m) from rfl, totalDegree_C,
    zero_add]
  refine (totalDegree_finsetProd _ _).trans
    ((Finset.sum_le_sum fun j _ => totalDegree_pow _ _).trans ?_)
  change (Finsupp.sum (m.mapDomain Sum.inl + Finsupp.single (Sum.inr ()) (g - wittCoordWeight6 m))
    fun j k => k * (G j).totalDegree) ≤ _
  rw [Finsupp.sum_add_index' (fun _ => zero_mul _) (fun _ _ _ => add_mul _ _ _),
    Finsupp.sum_mapDomain_index (fun _ => zero_mul _) (fun _ _ _ => add_mul _ _ _),
    Finsupp.sum_single_index (zero_mul _)]
  have hsum : (m.sum fun v k => k * (G (Sum.inl v)).totalDegree) ≤
      Y * (m.sum fun _ k => k) + M * (m.sum fun v k => k * v.1.2) := by
    simp only [Finsupp.sum, Finset.mul_sum, ← Finset.sum_add_distrib]
    refine Finset.sum_le_sum fun v _ => ?_
    have := hG v
    nlinarith
  have hSumLe : (m.sum fun _ k => k) ≤ P.totalDegree := le_totalDegree hm
  have hw : (m.sum fun v k => k * v.1.2) ≤ weightedTotalDegree (fun v : CoordIndex dep => v.1.2) P := by
    have := le_weightedTotalDegree (fun v : CoordIndex dep => v.1.2) hm
    rw [Finsupp.weight_apply] at this
    simpa [smul_eq_mul] using this
  have he : (g - wittCoordWeight6 m) * (G (Sum.inr ())).totalDegree ≤ g * W :=
    Nat.mul_le_mul (Nat.sub_le _ _) hW
  have := Nat.mul_le_mul_left Y hSumLe
  have := Nat.mul_le_mul_left M hw
  omega

end Estimates29

def auxWittDegreeBound (d₀ d' g e a : ℕ) : ℕ :=
  a * ((d' + 2) + ((2 + d₀ * (d' + 2)) + (d' + 2)) * (e + 1) +
    ((2 + d₀ * (d' + 2)) + (d' + 2) * d₀ + 5) * g + g * (2 + d₀ * (d' + 2))) +
    (2 + d₀ * (d' + 2))

theorem aux_witt_degree_bound_mono {d₀ d' g e a D₀ D' G E A : ℕ} (h₀ : d₀ ≤ D₀) (h' : d' ≤ D')
    (hg : g ≤ G) (he : e ≤ E) (ha : a ≤ A) :
    auxWittDegreeBound d₀ d' g e a ≤ auxWittDegreeBound D₀ D' G E A := by
  unfold auxWittDegreeBound
  gcongr

theorem aux_witt_variable_degree_le (𝒞 : Cone) (d₀ d' g e b a : ℕ) (p : ℕ) [Fact p.Prime]
    (a₀ : 𝒞.θ) (c : Bool) (P : 𝒞.Φ → CoordPolynomial (PrimeCoordinates.PrimeFieldClosure p) 𝒞.depth)
    (hP : 𝒞.IsAdmissibleForms p g e b P) (u : Bool) :
    degreeOf (Sum.inr u)
      (wittWeightedPower (𝒞 := 𝒞) (d₀ := d₀) (d' := d') (PrimeCoordinates.PrimeFieldClosure p) p g a b a₀ c P) ≤
      p * auxWittDegreeBound d₀ d' g e a := by
  unfold auxWittDegreeBound
  refine (degreeOf_le_totalDegree _ _).trans ?_
  set K := PrimeCoordinates.PrimeFieldClosure p
  set Z := d' + 2
  set Y := 2 + d₀ * (d' + 2)
  set L := (2 + d₀ * (d' + 2)) + (d' + 2) * d₀ + 5 with hL
  have hG : ∀ v, (wittChartSubst (𝒞 := 𝒞) (d₀ := d₀) (d' := d') K p c (Sum.inl v)).totalDegree ≤
      (Y + Z) + v.1.2 * (p * L) := by
    rintro ⟨⟨w, l⟩, hl⟩
    rcases w with a' | j
    · change (if l = 0 then thetaExprCoeffZero K c a' else thetaExprCoeffOneNum K p c a').totalDegree ≤ _
      split_ifs with h0
      · exact (theta_expr_coeff_zero_degree_le K c a').trans (by omega)
      · have hl1 : l = 1 := by simp [Cone.depth] at hl; omega
        subst hl1
        exact (theta_coeff_one_num_degree_le              K p c a').trans (by simp [hL])
    · change (etaExpr K c j).totalDegree ≤ _
      exact (eta_expr_total_degree_le K c j).trans (by omega)
  have hW : (wittChartSubst (𝒞 := 𝒞) (d₀ := d₀) (d' := d') K p c (Sum.inr ())).totalDegree ≤ p * Y := by
    simp only [wittChartSubst, Sum.elim_inr]
    exact (totalDegree_pow _ _).trans (Nat.mul_le_mul_left _ (minpoly_deriv_at_root_degree_le K c))
  have hf : ∀ f, (phiExpr K c f ^ p * aeval (wittChartSubst (𝒞 := 𝒞) (d₀ := d₀) (d' := d') K p c)
      (homogenizeWittWeight K g (P f))).totalDegree ≤
      p * (Z + (Y + Z) * (e + 1) + L * g + g * Y) := by
    intro f
    obtain ⟨-, htd, hfDeg⟩ := hP.1 f
    refine (totalDegree_mul _ _).trans ?_
    have h1 : (phiExpr K c f ^ p : AuxWittPoly 𝒞 d₀ d' K).totalDegree ≤ p * Z :=
      (totalDegree_pow _ _).trans (Nat.mul_le_mul_left _ (phi_expr_total_degree_le K c f))
    have h2 := homogenized_witt_eval_degree_le K g (P f) _ (Y + Z) (p * L) (p * Y) hG hW
    have h3 := Nat.mul_le_mul_left (Y + Z) htd
    have h4 := Nat.mul_le_mul_left (p * L) hfDeg
    calc _ ≤ p * Z + ((Y + Z) * (p * (e + 1)) + p * L * g + g * (p * Y)) := by omega
      _ = p * (Z + (Y + Z) * (e + 1) + L * g + g * Y) := by ring
  unfold wittWeightedPower
  refine (totalDegree_mul _ _).trans ?_
  have hs := totalDegree_finsetSum_le (s := Finset.univ) fun f _ => hf f
  have hPowDeg := (totalDegree_pow (∑ f, phiExpr K c f ^ p * aeval (wittChartSubst (𝒞 := 𝒞) (d₀ := d₀)
    (d' := d') K p c) (homogenizeWittWeight K g (P f))) a).trans (Nat.mul_le_mul_left a hs)
  have hPowDegLe : (thetaExprCoeffZero K c a₀ ^ (p - a * b) : AuxWittPoly 𝒞 d₀ d' K).totalDegree ≤ p * Y :=
    (totalDegree_pow _ _).trans (Nat.mul_le_mul (Nat.sub_le _ _) (theta_expr_coeff_zero_degree_le K c a₀))
  calc _ ≤ a * (p * (Z + (Y + Z) * (e + 1) + L * g + g * Y)) + p * Y := add_le_add hPowDeg hPowDegLe
    _ = _ := by ring

end ArithmeticCore.AbelianHeights2
