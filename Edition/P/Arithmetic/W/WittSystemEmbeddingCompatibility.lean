/- Reading edition
Relates trivariate Witt polynomial coordinates to five-variable Witt systems via variable
renaming, proving evaluation compatibility, truncation congruence, weight filtration
membership, and a Frobenius lift identity.
-/

import P.Arithmetic.W.WittCoordinateRelationStatements

noncomputable section
namespace ArithmeticCore.D
open Polynomial AuxiliaryTheory.CoordinateModels.WittPolynomials

theorem weight_map_domain4 {σ τ M : Type} [AddCommMonoid M] (f : σ → τ) (w : τ → M) (u : σ →₀ ℕ) :
    Finsupp.weight w (u.mapDomain f) = Finsupp.weight (w ∘ f) u := by
  simp only [Finsupp.weight_apply]
  exact Finsupp.sum_mapDomain_index (fun i => zero_smul ℕ (w i)) (fun i c₁ c₂ => add_smul c₁ c₂ (w i))

theorem isWeightedHomogeneous_rename_zero_two {R : Type} [CommRing R] (a n : ℕ) {q : MvPolynomial (Fin 2) R}
    (hq : q.IsHomogeneous n) :
    (MvPolynomial.rename ![(0 : Fin 3), 2] q).IsWeightedHomogeneous (hMul7 a) n := by
  intro d hd
  obtain ⟨u, rfl, hu⟩ := MvPolynomial.coeff_rename_ne_zero _ _ _ hd
  have hw : hMul7 a ∘ ![(0 : Fin 3), 2] = 1 := by
    funext i
    fin_cases i <;> rfl
  rw [weight_map_domain4, ← hq hu, hw]

theorem isWeightedHomogeneous_toTrivariate {R : Type} [CommRing R] {a N : ℕ} {G : (MvPolynomial (Fin 2) R)[X]}
    (hG : HomogeneousMonicForm a N G) : (embedCurveThreeVars G).IsWeightedHomogeneous (hMul7 a) (a * N) := by
  rw [embedCurveThreeVars, Polynomial.eval₂_eq_sum_range, hG.deg]
  refine MvPolynomial.IsWeightedHomogeneous.sum _ _ _ fun i hi => ?_
  have hi : i ≤ N := Nat.lt_succ_iff.mp (Finset.mem_range.mp hi)
  have h := (isWeightedHomogeneous_rename_zero_two a _ (hG.hom i hi)).mul
    ((MvPolynomial.isWeightedHomogeneous_X R (hMul7 a) (1 : Fin 3)).pow i)
  have e : a * (N - i) + i • hMul7 a 1 = a * N := by
    change a * (N - i) + i • a = a * N
    rw [smul_eq_mul, mul_comm i a, ← mul_add, Nat.sub_add_cancel hi]
  rw [e] at h
  exact h

theorem map_embed_curve_three_vars {R S : Type} [CommRing R] [CommRing S] (f : R →+* S) (G : (MvPolynomial (Fin 2) R)[X]) :
    MvPolynomial.map f (embedCurveThreeVars G) = embedCurveThreeVars (G.map (MvPolynomial.map f)) := by
  simp only [embedCurveThreeVars]
  rw [Polynomial.hom_eval₂, Polynomial.eval₂_map, MvPolynomial.map_X]
  congr 1
  refine RingHom.ext fun q => ?_
  simp [MvPolynomial.map_rename]

theorem rename_embed3to5_toTrivariate {R : Type} [CommRing R] (G : (MvPolynomial (Fin 2) R)[X]) :
    MvPolynomial.rename firstThreeIndices (embedCurveThreeVars G) = embedCurvePolynomial G := by
  simp only [embedCurveThreeVars, embedCurvePolynomial]
  change (MvPolynomial.rename firstThreeIndices).toRingHom (G.eval₂ _ _) = _
  rw [Polynomial.hom_eval₂]
  congr 1
  · refine RingHom.ext fun q => ?_
    simp only [RingHom.comp_apply, AlgHom.toRingHom_eq_coe, RingHom.coe_coe, MvPolynomial.rename_rename]
    have hx : firstThreeIndices ∘ ![(0 : Fin 3), 2] = ![(0 : Fin 5), 2] := by
      funext i
      fin_cases i <;> rfl
    rw [hx]
  · simp [firstThreeIndices]

section PrimeField
variable {p : ℕ} [Fact p.Prime] {K : Type} [Field K]

theorem map_wittEmbed_genericWitt (j : Fin 3) :
    WittVector.map (embedWittCoordinates K).toRingHom (twoCoordinateWittTriple p K j) =
        wittVariables p depthTwo K (firstThreeIndices j) := by
  refine WittVector.ext fun n => ?_
  rw [WittVector.map_coeff]
  match n with
  | 0 => simp [twoCoordinateWittTriple, wittVariables, embedWittCoordinates, boundedPolyCount_bound]; exact MvPolynomial.rename_X _ _
  | 1 => simp [twoCoordinateWittTriple, wittVariables, embedWittCoordinates, boundedPolyCount_bound]; exact MvPolynomial.rename_X _ _
  | n + 2 => simp [twoCoordinateWittTriple, wittVariables]

theorem map_wittEmbed_comp_map_C :
    (WittVector.map (embedWittCoordinates K).toRingHom).comp (WittVector.map (MvPolynomial.C : K →+* hInitialBound3 K)) =
      WittVector.map (p := p) (MvPolynomial.C : K →+* CoordPolynomial K depthTwo) := by
  refine RingHom.ext fun x => WittVector.ext fun n => ?_
  simp [WittVector.map_coeff, embedWittCoordinates]

theorem wittEmbed_polyCoord_eq_system_zero (G : (MvPolynomial (Fin 2) (WittVector p K))[X]) (m0 : WittVector p K) (i : ℕ) :
    embedWittCoordinates K (ternaryWittCoeff p K G i) = (wittRelationValues p K G m0 0).coeff i := by
  have h : embedWittCoordinates K (ternaryWittCoeff p K G i) = (WittVector.map (embedWittCoordinates K).toRingHom
      (MvPolynomial.eval₂ (WittVector.map MvPolynomial.C) (twoCoordinateWittTriple p K) (embedCurveThreeVars G))).coeff i := by
    rw [WittVector.map_coeff]
    rfl
  have hu : WittVector.map (embedWittCoordinates K).toRingHom ∘ twoCoordinateWittTriple p K =
      wittVariables p depthTwo K ∘ firstThreeIndices :=
    funext fun j => map_wittEmbed_genericWitt j
  rw [h, MvPolynomial.eval₂_comp_left, map_wittEmbed_comp_map_C, hu, wittRelationValues, ← MvPolynomial.eval₂_rename,
    rename_embed3to5_toTrivariate]
  rfl

theorem system_one_coeff_zero (G : (MvPolynomial (Fin 2) (WittVector p K))[X]) (m0 : WittVector p K) :
    (wittRelationValues p K G m0 1).coeff 0 = MvPolynomial.C (wittConstCoeff m0) -
      (MvPolynomial.X (boundedPolyCount_bound 3 0) * MvPolynomial.X (boundedPolyCount_bound 0 0) +
          MvPolynomial.X (boundedPolyCount_bound 4 0) * MvPolynomial.X (boundedPolyCount_bound 2 0)) := by
  have hc : ∀ x : WittVector p (CoordPolynomial K depthTwo), x.coeff 0 = WittVector.constantCoeff x := fun _ => rfl
  have hr : rho2 G m0 1 = MvPolynomial.C m0 - MvPolynomial.X 3 * MvPolynomial.X 0 -
      MvPolynomial.X 4 * MvPolynomial.X 2 := rfl
  rw [wittRelationValues, hr]
  simp only [MvPolynomial.eval₂_sub, MvPolynomial.eval₂_mul, MvPolynomial.eval₂_C, MvPolynomial.eval₂_X]
  rw [hc]
  simp only [map_sub, map_mul]
  simp only [← hc, WittVector.map_coeff]
  rw [sub_sub]
  rfl

omit [Fact p.Prime] in
theorem ev_wittEmbed_eq_eval_proj (ζ : Fin 5 → WittVector p K) (P : hInitialBound3 K) :
    ev K depthTwo ζ (embedWittCoordinates K P) = MvPolynomial.eval (firstThreeWittCoeffs ζ) P := by
  rw [ev, embedWittCoordinates, MvPolynomial.aeval_rename]
  rfl

theorem eval_truncate_eq {R ι : Type} [CommRing R] (n : ℕ) (F : MvPolynomial ι (WittVector p R))
    (s t : ι → WittVector p R) (h : ∀ j, WittVector.truncate n (s j) = WittVector.truncate n (t j)) :
    WittVector.truncate n (MvPolynomial.eval s F) = WittVector.truncate n (MvPolynomial.eval t F) := by
  change WittVector.truncate n (MvPolynomial.eval₂ (RingHom.id _) s F) =
    WittVector.truncate n (MvPolynomial.eval₂ (RingHom.id _) t F)
  rw [MvPolynomial.eval₂_comp_left, MvPolynomial.eval₂_comp_left]
  congr 1
  funext j
  exact h j

theorem eval_proj_polyCoord_eq_zero (G : (MvPolynomial (Fin 2) (WittVector p K))[X]) (m0 : WittVector p K)
    (ζ : Fin 5 → WittVector p K) (hζ : MvPolynomial.eval ζ (rho2 G m0 0) = 0) (i : ℕ) (hi : i < 2) :
    MvPolynomial.eval (firstThreeWittCoeffs ζ) (ternaryWittCoeff p K G i) = 0 := by
  have h1 : (WittVector.map (MvPolynomial.eval (firstThreeWittCoeffs ζ))).comp (WittVector.map (MvPolynomial.C :
      K →+* hInitialBound3 K)) =
      RingHom.id (WittVector p K) := by
    refine RingHom.ext fun x => WittVector.ext fun n => ?_
    simp [WittVector.map_coeff]
  have e1 : MvPolynomial.eval (firstThreeWittCoeffs ζ) (ternaryWittCoeff p K G i) = (MvPolynomial.eval
      (fun j => WittVector.map (MvPolynomial.eval (firstThreeWittCoeffs ζ)) (twoCoordinateWittTriple p K j))
          (embedCurveThreeVars G)).coeff i := by
    rw [ternaryWittCoeff, ← WittVector.map_coeff, MvPolynomial.eval₂_comp_left, h1]
    rfl
  have e2 : MvPolynomial.eval (ζ ∘ firstThreeIndices) (embedCurveThreeVars G) = 0 := by
    rw [← MvPolynomial.eval_rename, rename_embed3to5_toTrivariate]
    exact hζ
  have hMapEval := eval_truncate_eq 2 (embedCurveThreeVars G)
    (fun j => WittVector.map (MvPolynomial.eval (firstThreeWittCoeffs ζ)) (twoCoordinateWittTriple p K j))
        (ζ ∘ firstThreeIndices) fun j => by
      refine TruncatedWittVector.ext fun k => ?_
      rw [WittVector.coeff_truncate, WittVector.coeff_truncate, WittVector.map_coeff]
      fin_cases k <;> simp [twoCoordinateWittTriple, firstThreeWittCoeffs]
  rw [e1, ← WittVector.coeff_truncate _ ⟨i, hi⟩, hMapEval, e2, WittVector.coeff_truncate]
  exact WittVector.zero_coeff _ _ _
end PrimeField

theorem weighted_coordWeight_eq_div_prime (a p : ℕ) (hp : (p : ℝ) ≠ 0) (v : Fin 3 × Fin 2) :
    wt a (firstThreeIndices v.1) * AuxiliaryTheory.CoordinateModels.WittPolynomials.coordWeight p
        (boundedPolyCount_bound (firstThreeIndices v.1) v.2) = (hWidth a p v : ℝ) / p := by
  obtain ⟨j, l⟩ := v
  fin_cases j <;> fin_cases l <;> simp [wt, hMul7, hWidth, firstThreeIndices, boundedPolyCount_bound,
      AuxiliaryTheory.CoordinateModels.WittPolynomials.coordWeight] <;>
    field_simp

theorem unit_coordWeight_le_div_prime (a p : ℕ) (hp : (p : ℝ) ≠ 0) (ha : 1 ≤ a) (v : Fin 3 × Fin 2) :
    (1 : Fin 5 → ℝ) (firstThreeIndices v.1) * AuxiliaryTheory.CoordinateModels.WittPolynomials.coordWeight p
        (boundedPolyCount_bound (firstThreeIndices v.1) v.2) ≤
      (hWidth a p v : ℝ) / p := by
  rw [← weighted_coordWeight_eq_div_prime a p hp v, Pi.one_apply]
  refine mul_le_mul_of_nonneg_right ?_ (by unfold AuxiliaryTheory.CoordinateModels.WittPolynomials.coordWeight; positivity)
  obtain ⟨j, l⟩ := v
  have ha' : (1 : ℝ) ≤ a := by exact_mod_cast ha
  fin_cases j <;> simp [wt, firstThreeIndices, ha']

theorem wittEmbed_mem_weightAtMost {a p : ℕ} [Fact p.Prime] {K : Type} [Field K] (ω : Fin 5 → ℝ)
    (hω : ∀ v : Fin 3 × Fin 2,
      ω (firstThreeIndices v.1) * AuxiliaryTheory.CoordinateModels.WittPolynomials.coordWeight p (boundedPolyCount_bound
          (firstThreeIndices v.1) v.2) ≤ (hWidth a p v : ℝ) / p)
    {e : ℕ} {P : hInitialBound3 K} (hP : P.IsWeightedHomogeneous (hWidth a p) e) :
    embedWittCoordinates K P ∈ weightAtMost p depthTwo K ω ((e : ℝ) / p) := by
  rw [weightAtMost, MvPolynomial.mem_restrictSupport_iff]
  intro m hm
  have hm' : (MvPolynomial.rename (fun v : Fin 3 × Fin 2 => boundedPolyCount_bound (firstThreeIndices v.1) v.2) P).coeff m ≠ 0 :=
    MvPolynomial.mem_support_iff.mp hm
  obtain ⟨u, rfl, hu⟩ := MvPolynomial.coeff_rename_ne_zero _ _ _ hm'
  rw [Set.mem_ofPred_eq, AuxiliaryTheory.CoordinateModels.WittPolynomials.indexWeight, weight_map_domain4, ← hP hu]
  simp only [Finsupp.weight_apply, Finsupp.sum, Nat.cast_sum, smul_eq_mul, Nat.cast_mul, nsmul_eq_mul,
    Finset.sum_div, Function.comp_apply]
  refine Finset.sum_le_sum fun v _ => ?_
  rw [mul_div_assoc]
  exact mul_le_mul_of_nonneg_left (hω v) (Nat.cast_nonneg _)

theorem frobenius_X_zero {p : ℕ} [Fact p.Prime] {K : Type} [Field K] :
    wittFrobeniusSubstitution p depthTwo K (MvPolynomial.X 0) = embedWittCoordinates K (MvPolynomial.X (0, 0)) ^ p := by
  rw [wittFrobeniusSubstitution, MvPolynomial.aeval_X, embedWittCoordinates, MvPolynomial.rename_X]
  simp [wittVariables]
  rfl

theorem witt_embedding_compat_holds : wittCoordinateCompatibility := by
  intro p _ K _ a N G m0 ζ hG
  have hp : (p : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (Fact.out : p.Prime).ne_zero
  exact ⟨isWeightedHomogeneous_toTrivariate hG, map_embed_curve_three_vars wittConstCoeff G, fun i _ =>
      wittEmbed_polyCoord_eq_system_zero G m0 i,
    system_one_coeff_zero G m0, ev_wittEmbed_eq_eval_proj ζ, fun h i hi => eval_proj_polyCoord_eq_zero G m0 ζ h i hi,
    fun ha _ _ hP => ⟨wittEmbed_mem_weightAtMost _ (fun v => (weighted_coordWeight_eq_div_prime a p hp v).le) hP,
      wittEmbed_mem_weightAtMost _ (unit_coordWeight_le_div_prime a p hp ha) hP⟩, frobenius_X_zero⟩

end ArithmeticCore.D
