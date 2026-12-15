/- Reading edition
Transfers polynomial relations and height estimates through residue fields to derive
bounded marked models from plane point height bounds.
-/

import P.Curves.R.ResidueFieldDegreeAndDiscriminantBounds

noncomputable section
namespace ArithmeticCore.SmoothCurveData.MainAssembly
open CategoryTheory AlgebraicGeometry Module NumberField CommRingCat Height MvPolynomial

namespace MarkedModelsOfPlanePointHeight
variable {F E : Type} [Field F] [NumberField F] [Field E] [NumberField E] [Algebra F E] {P : Pair F} {n : ℕ}

theorem residue_field_reduction {Y : Scheme.{0}} {c : Y} {E : Type} [Field E] (ev : Y.presheaf.stalk c →+* E) [IsLocalHom ev] :
    ∃ (κ : Type) (_ : Field κ) (r : Y.presheaf.stalk c →+* κ) (τ : κ →+* E) (q : Spec (.of κ) ⟶ Y), Mono q ∧ q default = c ∧
      τ.comp r = ev ∧ q = Spec.map (ofHom r) ≫ Y.fromSpecStalk c ∧ ∀ (R : Type) [Field R] (i : R →+* κ) Q,
        Spec.map (ofHom i) ≫ Q = q → Function.Surjective i :=
  ⟨Y.residueField c, inferInstance, (Y.residue c).hom, IsLocalRing.ResidueField.lift ev, Y.fromSpecResidueField c,
    inferInstanceAs (Mono (Y.fromSpecResidueField c)), Y.fromSpecResidueField_apply c _,
    IsLocalRing.ResidueField.lift_comp_residue ev, rfl, fun _ _ => surjective_to_field⟩

omit [NumberField F] in
theorem comparison_bound (ext : MilnorWood2.ArithmeticModel.HeightBaseChange2) {κ L : Type} [Field κ] [NumberField κ] [Field L] [NumberField L]
    [Algebra F κ] [FiniteDimensional F κ] (τ : κ →ₐ[F] E) (χ : κ →+* L) (a : κ) :
    logHeight₁ (τ a) ≤ finrank F E * logHeight₁ (χ a) := by
  let := τ.toRingHom.toAlgebra
  let := χ.toAlgebra
  have : IsScalarTower F κ E := .of_algebraMap_eq' τ.comp_algebraMap.symm
  exact (logHeight_one_algebraMap ext E a).trans_le (mul_le_mul (Nat.cast_le.2 ((Nat.le_mul_of_pos_left _ finrank_pos).trans_eq
    (finrank_mul_finrank F κ E))) (.trans_eq (le_mul_of_one_le_left (zero_le_logHeight₁ _) (Nat.one_le_cast.2 finrank_pos))
      (logHeight_one_algebraMap ext L a).symm) (zero_le_logHeight₁ _) (Nat.cast_nonneg _))

omit [NumberField F] in
theorem vanishing_of_vanishing_on_generators {R K L : Type} [CommRing R] [CommRing K] [CommRing L] [Algebra F R] [Algebra F K] [Algebra F L]
    (u : R →ₐ[F] K) (inj : Function.Injective u) (v : R →ₐ[F] L) {G : MvPolynomial (Fin 2) F} {s : Fin 2 → R}
    (h : aeval (fun i => u (s i)) G = 0) : aeval (fun i => v (s i)) G = 0 := by
  rw [← comp_aeval_apply, inj ((comp_aeval_apply s u G).trans (h.trans (map_zero u).symm)), map_zero]

theorem stableLead (Γ : WeightedCopyFamily.BaseIngredients) (σ : P.Split2 E n) {w : σ.C.X} (m : σ.p w ∈ insert P.x.centre2 (P.Δ : Set P.C.X)) :
    ∃ j, ((Fin.cons σ.x σ.y : Fin (n + 1) → σ.C.RationalPoint2) j).centre2 = w := by
  rcases m with m | m
  · obtain ⟨-, e, f, -⟩ := (Γ.curve_base_change_properties F E P.C).2 _ _ σ.change
    have k (t) (h : σ.p t = P.x.centre2) : t = (e P.x).centre2 := (f P.x).le h
    exact ⟨0, (k _ σ.point).trans (k _ m).symm⟩
  · obtain ⟨i, k⟩ := (Set.ext_iff.1 σ.divisor w).1 m
    exact ⟨i.succ, k⟩

theorem values6 (Γ : WeightedCopyFamily.BaseIngredients) (curveParamPoint : WeightedCopyFamily.CurvePointEvaluationProperties) (σ : P.Split2 E n) {S} (good : P.IsGoodOutside2 S) {c : P.C.X}
    (m : c ∈ insert P.x.centre2 (P.Δ : Set P.C.X)) (ev : P.C.X.presheaf.stalk c →+* E) [IsLocalHom ev]
    (const : ∀ a s, algebraMap _ P.C.field s = algebraMap F _ a → ev s = algebraMap F E a)
    {G : MvPolynomial (Fin 2) F} {s : Fin 2 → P.C.X.presheaf.stalk c}
    (h : aeval (fun i => algebraMap _ P.C.field (s i)) G = 0) :
    ∃ (L : Type) (_ : Field L) (_ : NumberField L) (_ : Algebra F L) (a : Fin 2 → L), finrank F L ≤ (n + 1).factorial ∧
      Real.log |(discr L : ℝ)| ≤ finrank F L * (Real.log |(discr F : ℝ)| + ∑ v ∈ S, Real.log (Ideal.absNorm v.asIdeal) +
        finrank ℚ F * Real.log (finrank F L)) ∧ aeval a G = 0 ∧ logHeight₁ (ev (s 0)) ≤ finrank F E * logHeight₁ (a 0) := by
  obtain ⟨j, hj, base⟩ := exists_base_to_stalk_compatible curveParamPoint c
  obtain ⟨κ, _, r, τ, q, _, qc, rfl, fac, min⟩ := residue_field_reduction ev
  let := j.toAlgebra
  let := (r.comp j).toAlgebra
  let r' : P.C.X.presheaf.stalk c →ₐ[F] κ := ⟨r, fun _ => rfl⟩
  let τ' : κ →ₐ[F] E := ⟨τ, fun a => const a (j a) (hj a)⟩
  have : FiniteDimensional F κ := .of_injective τ'.toLinearMap τ.injective
  replace base : q ≫ P.C.hom = Spec.map (ofHom (algebraMap F κ)) := by
    rw [fac, Category.assoc, base]
    exact (Spec.map_comp (ofHom j) (ofHom r)).symm
  obtain ⟨L, i₁, i₂, i₃, χ, deg, small⟩ := field (κ := κ) Γ.hFieldInput4 S fun l o => order base (fun R Q e => eq_top_iff.2
    fun x _ => (min R (algebraMap R κ) Q e x).elim fun y k => Set.mem_of_eq_of_mem k.symm y.2) (Set.mem_of_eq_of_mem qc m) (good l o)
  have d := degree3 base σ.change _ fun w e => stableLead Γ σ (Set.mem_of_eq_of_mem (e.trans qc) m)
  have : NumberField κ := .of_module_finite F κ
  refine ⟨L, i₁, i₂, i₃, fun i => χ.comp r' (s i), deg.trans (Nat.factorial_le d), small, ?_,
    comparison_bound Γ.coneInput2 τ' χ.toRingHom (r (s 0))⟩
  let u : P.C.X.presheaf.stalk c →ₐ[F] P.C.field := ⟨algebraMap _ _, hj⟩
  exact vanishing_of_vanishing_on_generators u (IsFractionRing.injective (P.C.X.presheaf.stalk c) P.C.field) (χ.comp r') h

end MarkedModelsOfPlanePointHeight
open MarkedModelsOfPlanePointHeight

theorem marked_models_of_plane_point_height (Γ : WeightedCopyFamily.BaseIngredients) (St : WeightedCopyFamily.AuxiliaryParameterEstimates) : MarkedModelsOfPlanePointHeight := by
  intro g n hg hLocalNames points d
  have hLocalEquation := St.interpolation2 Γ
  have hLiftResidue2 := St.point_evaluation_fiber Γ hLocalEquation
  obtain ⟨N, A, hLocalNames⟩ := hLocalNames d
  obtain ⟨M, hM⟩ : ∃ M, (n + 1).factorial = M := ⟨_, rfl⟩
  obtain ⟨B, points⟩ := points (d * M) N
  refine ⟨N, 2 * |A| + d * N + |B| * (M * |A| + M * (1 + d * M) + 1), fun F E _ _ _ _ _ P σ S hd gen good => ?_⟩
  obtain ⟨z, G, pl, exists_torsion_mul_eval_ne_zero, ht⟩ := hLocalNames F P.C S hd gen fun l o =>
    let ⟨Y, _, t, i, _, a, b, c, _⟩ := good l o
    ⟨Y, t, i, a, b, c⟩
  have thetaPowerProducts := (Γ.words' F P.C).1
  obtain ⟨z, G, pl, exists_torsion_mul_eval_ne_zero, tr, e⟩ := swap pl exists_torsion_mul_eval_ne_zero ((St.counting_small Γ _ _ N z G).1 pl ⟨thetaPowerProducts.1.imp fun _ h => h.1⟩)
  rw [← e] at ht
  have s0 : 0 ≤ ∑ v ∈ S, Real.log (Ideal.absNorm v.asIdeal) := Finset.sum_nonneg fun _ _ => Real.log_natCast_nonneg _
  have d0 (K : Type) [Field K] [NumberField K] : 0 ≤ Real.log |(discr K : ℝ)| := by
    rw [Real.log_abs]; exact Real.log_intCast_nonneg _
  obtain ⟨x, hx⟩ : ∃ x, x = ∑ v ∈ S, Real.log (Ideal.absNorm v.asIdeal) + Real.log |(discr F : ℝ)| + 1 := ⟨_, rfl⟩
  have rowSchedule (a : ℝ) : bound S a a a = a * x := by rw [bound, hx]; ring
  have x1 : 1 ≤ x := by linarith [d0 F]
  rw [rowSchedule] at ht ⊢
  replace ht := ht.trans (mul_le_mul_of_nonneg_right (le_abs_self A) (by positivity))
  have h0 : 0 ≤ coefficientHeightSum3 G := Finset.sum_nonneg fun _ _ => zero_le_logHeight₁ _
  have p1 : 0 ≤ |B| * (M * |A| + M * (1 + d * M) + 1) * x := by positivity
  have p2 : (d : ℝ) * N ≤ d * N * x := le_mul_of_one_le_right (by positivity) x1
  have hStep16 : (0 : ℝ) ≤ d * N := by positivity
  obtain ⟨i, hMem01, top, loc⟩ := Γ.baseChange7 F E P.C σ.C σ.p σ.change
  obtain ⟨polynomial_bound_of_prod_unit, param_r_bounded⟩ := plane_presentation_algebraic_base_change hMem01 top pl tr
  obtain ⟨w, hw⟩ := (Γ.words' E σ.C).2.2.2
  refine ⟨E, σ.C.field, _, ‹_›, _, _, _, .id _, _, _, fun _ => rfl, by simp, polynomial_bound_of_prod_unit, param_r_bounded, ?_, fun y hy => ?_⟩ <;>
    rw [finrank_self, Nat.cast_one, one_mul]
  · rw [coefficient_height_sum_map Γ.coneInput2]
    exact mul_le_mul_of_nonneg_left (by linarith) (Nat.cast_nonneg _)
  have mem (f) : f ∈ (w y).1 ↔ f ∈ localRing2 y.centre2 := SetLike.ext_iff.1 (hw y) f
  obtain ⟨ρ, _, rc, val⟩ := exists_residue_map_fixing_constants (w y)
  refine ⟨(w y).1, mem, or_iff_not_imp_left.2 fun a => ⟨ρ ⟨_, not_not.1 a⟩, val ⟨_, _⟩, ?_⟩⟩
  by_cases b : i (z 1) ∈ (w y).1
  swap
  · refine (residue_height_le_of_second_coord_pole (St.coeff_height_bound Γ) polynomial_bound_of_prod_unit (w y) rc _ b).trans ?_
    rw [coefficient_height_sum_map Γ.coneInput2, ← finrank_mul_finrank ℚ F E, Nat.cast_mul, mul_left_comm, mul_comm (finrank ℚ F : ℝ),
      mul_assoc, ← mul_add]
    have := mul_le_mul_of_nonneg_right (Nat.cast_le (α := ℝ).2 hd) N.cast_nonneg
    exact mul_le_mul_of_nonneg_left (by linarith) (Nat.cast_nonneg _)
  choose s hs using fun k => (loc _ _).1.1 ((mem (i (z k))).1 (Fin.forall_fin_two (p := fun k => i (z k) ∈ (w y).1).2
    ⟨not_not.1 a, b⟩ k))
  obtain rfl := funext hs
  let u : P.C.X.presheaf.stalk (σ.p y.centre2) →+* (w y).1 := (i.comp (algebraMap _ _)).codRestrict _ fun t =>
    (mem _).2 ((loc _ _).1.2 ⟨t, rfl⟩)
  have : IsLocalHom u := ⟨fun t k => by
    obtain ⟨t', k⟩ := k.exists_right_inv
    replace k : i (algebraMap _ _ t) * t' = 1 := congrArg Subtype.val k
    obtain ⟨v, hWitness⟩ := (loc y.centre2 (algebraMap _ P.C.field t)⁻¹).1.1 ((mem _).1 (by
      rw [map_inv₀, ← eq_inv_of_mul_eq_one_right k]; exact t'.2))
    exact .of_mul_eq_one v (IsFractionRing.injective _ P.C.field (by
      rw [map_mul, hWitness, map_one, mul_inv_cancel₀ fun o => left_ne_zero_of_mul_eq_one k (by rw [o, map_zero])]))⟩
  obtain ⟨L, _, _, _, α, deg, small, on, le⟩ := values6 Γ (St.gram_det Γ hLocalEquation hLiftResidue2) σ good
    (hy.imp (fun k => k ▸ σ.point) fun ⟨j, k⟩ =>
    σ.divisor.ge ⟨j, congrArg _ k⟩) (ρ.comp u) (fun a t k => (congrArg ρ (Subtype.ext ((congrArg i k).trans (hMem01 a)))).trans
      (rc _)) pl.2.2.1
  refine le.trans (mul_le_mul_of_nonneg_left ?_ (Nat.cast_nonneg _))
  let τ : L →+* AlgebraicClosure ℚ := (IsAlgClosed.lift : L →ₐ[ℚ] _).toRingHom
  let := (τ.comp (algebraMap F L)).toAlgebra
  have : Algebra.IsAlgebraic ℚ (AlgebraicClosure ℚ) := AlgebraicClosure.isAlgebraic ℚ
  have : Algebra.IsAlgebraic F (AlgebraicClosure ℚ) := .tower_top (K := ℚ) F
  obtain ⟨⟨D, p, ch⟩, k⟩ := Γ.curve_base_change_properties F (AlgebraicClosure ℚ) P.C
  obtain ⟨i', hiPrime, top', -⟩ := Γ.baseChange7 F _ P.C D p ch
  obtain ⟨liftData2, hLiftSpec13⟩ := plane_presentation_algebraic_base_change hiPrime top' pl tr
  have := Γ.hCompanion4 F _ thetaPowerProducts.1 thetaPowerProducts (AlgebraicClosure ℚ)
  rw [hM] at deg
  have key := points L τ (G.map (algebraMap F L)) D _ α ((finrank_mul_finrank ℚ F L).ge.trans (Nat.mul_le_mul hd deg))
    (by rw [(k D p ch).1, gen]; exact hg) (by rw [map_map]; exact liftData2)
    (by rw [map_map]; exact irreducible_map_of_tensor_domain _ exists_torsion_mul_eval_ne_zero pl.2.2.1 tr) hLiftSpec13 (by rw [MvPolynomial.eval_map]; exact on) 0
  rw [coefficient_height_sum_map Γ.coneInput2] at key
  have m1 : (finrank F L : ℝ) ≤ M := Nat.cast_le.2 deg
  have l1 : finrank ℚ F * Real.log (finrank F L) ≤ d * M * x := (mul_le_mul (Nat.cast_le.2 hd)
    ((Real.log_le_self (Nat.cast_nonneg _)).trans m1) (Real.log_natCast_nonneg _) d.cast_nonneg).trans
      (le_mul_of_one_le_right (by positivity) x1)
  have routing_lower_bound := small.trans ((mul_le_mul_of_nonneg_left (show _ ≤ (1 + d * M) * x by linarith) (Nat.cast_nonneg _)).trans
    (mul_le_mul_of_nonneg_right m1 (by positivity)))
  have routing_index_count_le_two_pow_T := mul_le_mul m1 ht h0 M.cast_nonneg
  have := d0 L
  have := key.trans (mul_le_mul (le_abs_self B) (show _ ≤ (M * |A| + M * (1 + d * M) + 1) * x by linarith)
    (by positivity) (abs_nonneg B))
  linarith

end ArithmeticCore.SmoothCurveData.MainAssembly
