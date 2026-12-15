/- Reading edition
Selects homogeneously independent theta coordinates and uses bounded-degree sampling to
derive equations of controlled height and a height inequality for theta constants.
-/

import P.AdditionalResults.F.FieldwiseTangentMinorInduction
import P.Periods.Q.QuantitativeThetaMatrixDescent
import P.Periods.S.SmallHeightThetaRelations
import P.Periods.T.ThetaTangentHeightInequality
import P.Periods.L.LevelTwoThetaDifferentialCriterion
import P.Periods.T.ThetaRelationsAnnihilateJets

namespace PeriodLatticeRealization

open Transcendence.K Bound3 PolyIntegerPoints MvPolynomial Height Module Function Set

variable {g N c k r : ℕ} {Ω : Matrix (Fin g) (Fin g) ℂ} {F Λ : Type} [Field F] [NumberField F] {i : F →+* ℂ}
  {t : Λ → V (Fin g)} {x : Λ → LayeredIndex (Fin g) N → F} {μ : ℝ} {f : Option (Fin g) → LayeredIndex (Fin g) N}

theorem theta_nonvanishing_of_even_level (N₀ : N ≠ 0) (hN : Even N) : TangentDeterminantNonzero g N := fun Ω h a z => by
  obtain ⟨m, rfl⟩ := hN.two_dvd
  have m₀ : m ≠ 0 := right_ne_zero_of_mul N₀
  have m₁ : (m : ℝ) ≠ 0 := Nat.cast_ne_zero.2 m₀
  let s (u : Fin 2) : Fin (2 * m) := ⟨u * m, Nat.mul_lt_mul_of_pos_right u.2 m₀.bot_lt⟩
  have e (b : LayeredIndex (Fin g) 2) : point2 (s ∘ b.1, s ∘ b.2) = point2 b := by ext <;> simp [point2, s, mul_div_mul_right _ _ m₁]
  refine level_two_tangent_criterion g Ω h a (_root_.funext fun I => Eq.trans ?_ (congrFun z fun j => (s ∘ (I j).1, s ∘ (I j).2)))
  exact congrArg Matrix.det (Matrix.ext fun j l => by simp only [Matrix.submatrix_apply, eventual_base_mem, Matrix.of_apply, e])

variable (N Ω f) in
def NoHomogeneousRelation : Prop :=
  ∀ (Q : MvPolynomial (Option (Fin g)) ℂ) n, Q.IsHomogeneous n → (∀ a, eval (trivialAbelianVariety N Ω a ∘ f) Q = 0) → Q = 0

theorem exists_independent_theta_coordinates (h : CellAssignment Ω) (N₀ : N ≠ 0) (hN : Even N) : ∃ f, NoHomogeneousRelation N Ω f :=
  exists_algebraically_independent_selection (p := trivialAbelianVariety N Ω) (eventual_base_mem N Ω) (theta_simultaneous_nonvanishing h hN id) (fun n Q => relation_gradient_kernel g N n Ω Q h)
    fun a => ne_iff.1 (theta_nonvanishing_of_even_level N₀ hN Ω h a)

variable (N Ω t k) in
def IsZariskiDenseOrbit : Prop := ∀ (Q : MvPolynomial (LayeredIndex (Fin g) N) ℂ) n, n ≤ k → Q.IsHomogeneous n →
  (∀ l, eval (trivialAbelianVariety N Ω (t l)) Q = 0) → ∀ a, eval (trivialAbelianVariety N Ω a) Q = 0

theorem IsZariskiDenseOrbit.exists_relation_polynomials (dense : IsZariskiDenseOrbit N k Ω t) (hk : relationDegree2 g N ≤ k) (h : CellAssignment Ω) (N₀ : N ≠ 0)
    (hN : Even N) (free : NoHomogeneousRelation N Ω f) (hx : ∀ l, LatticeDescription i (x l) (trivialAbelianVariety N Ω (t l))) (μ₀ : 0 ≤ μ)
    (low : ∀ l, logHeight (x l) ≤ μ) : ∃ ρ : LayeredIndex (Fin g) N → (Fin (relationDegree2 g N) → Option (Option (Fin g))) → F,
      logHeight (fun s : _ × _ => ρ s.1 s.2) ≤ projectionBoundConstant g N * (μ + finrank ℚ F) ∧ ∀ b ∉ range f,
        (∀ a, eval (trivialAbelianVariety N Ω a) (map i (equation2 f b (ρ b))) = 0) ∧
          ∃ a, eval (trivialAbelianVariety N Ω a) (pderiv b (map i (equation2 f b (ρ b)))) ≠ 0 := by
  obtain ⟨E, hE⟩ : ∃ E : LayeredIndex (Fin g) N → Option (Option (Fin g)) → _, E = fun b o => o.elim b f := ⟨_, rfl⟩
  choose Q Q₀ hQ hWitness using fun b => exists_homogeneous_chart_numerator h hN N₀ (E b)
  rw [projectionBoundConstant]
  generalize relationDegree2 g N = d at *
  choose R hR hw hs using fun b =>
    exists_relation_pderiv_none_ne_zero (theta_simultaneous_nonvanishing h hN (E b)) none (by subst hE; exact free) _ (Q b) (Q₀ b) (hQ b) (hWitness b)
  choose ρ rho4 hDeriv24 hSwapFixThree hTermLe9 using fun b => exists_small_height_relation i (q := fun a => trivialAbelianVariety N Ω a ∘ E b) (t := t)
    (x := fun l => x l ∘ E b) μ₀ (fun l => (hx l).imp fun c hc => ⟨hc.1, congrArg (· ∘ E b) hc.2⟩)
    (fun l => (logHeight_comp_le _ _).trans (low l)) (fun u hu a => by
      have := dense _ _ hk (genericPoly_isHomogeneous (f := f) b u)
      simp only [equation2, map_sum, map_mul, map_prod, eval_C, eval_X] at this
      subst hE
      exact this hu a) (hR b) (hw b) (hs b)
  subst hE
  refine ⟨ρ, ((log_height_uncurry_le_sum ρ hSwapFixThree).trans (Finset.sum_le_sum fun b _ => hTermLe9 b)).trans ?_, fun b hb => ?_⟩
  · rw [Finset.sum_const, Finset.card_univ, Fintype.card_prod, Fintype.card_fun, Fintype.card_option,
      Fintype.card_option, Fintype.card_fin, Fintype.card_fin, nsmul_eq_mul, ← Nat.cast_pow]
    generalize (g + 2) ^ d = n
    generalize N ^ g * N ^ g = s
    push_cast
    nlinarith [show (0 : ℝ) ≤ s * n * (n * μ + d * finrank ℚ F) by positivity,
      show (0 : ℝ) ≤ d * (μ + finrank ℚ F) by positivity]
  · have e : map i (equation2 f b (ρ b)) =
        rename (fun o : Option (Option (Fin g)) => o.elim b f) (∑ m, C (i (ρ b m)) * ∏ j, X (m j)) := by
      simp only [equation2, map_sum, map_mul, map_prod, rename_C, rename_X, map_C, map_X]
    simp only [e, eval_rename, eval_pderiv_rename_elim hb]
    exact ⟨rho4 b, hDeriv24 b⟩

theorem IsZariskiDenseOrbit.dense_torsion (dense : IsZariskiDenseOrbit N k Ω t) (h : CellAssignment Ω) (hN : Even N) (free : NoHomogeneousRelation N Ω f)
    (hx : ∀ l, LatticeDescription i (x l) (trivialAbelianVariety N Ω (t l))) {D : MvPolynomial (LayeredIndex (Fin g) N) F} {d T : ℕ}
    (hD : D.IsHomogeneous d) (D₀ : ∃ a, eval (trivialAbelianVariety N Ω a) (map i D) ≠ 0) (hk : T + d ≤ k) :
    Bound3.HasDenseRange r T f {y | y ∈ range x ∧ eval y D ≠ 0} := fun S hS hH => by
  by_contra! all
  choose! w hw using fun H m => (hH H m).2
  refine Finset.prod_ne_zero_iff.2 (fun H m => (hH H m).1) (MvPolynomial.funext fun y => ?_)
  rw [map_zero]
  refine IsBlockHomogeneous.eval_eq_zero_of_homogeneous_transfer (S := (· ∘ f) '' {y | y ∈ range x ∧ eval y D ≠ 0}) (T := univ)
    (fun Q n hn hQ z y _ => ?_) ⟨_, IsWeightedHomogeneous.prod S _ w hw⟩ ((totalDegree_finsetProd S _).trans hS)
    (fun u hu => ?_) (fun j l => y (j, l)) fun _ => mem_univ _
  · have hom := hQ.rename_isHomogeneous (f := f)
    rw [map_injective i i.injective ((free _ n (hQ.map i) fun a => by_contra fun ne => ?_).trans (map_zero _).symm),
      map_zero]
    obtain ⟨a, ha⟩ := eval_mul_ne_zero_of_factors h hN id (hom.map i) (hD.map i)
      ⟨a, by rwa [map_rename, eval_rename]⟩ D₀
    refine ha (dense _ _ (by omega) ((hom.map i).mul (hD.map i)) (fun l => ?_) a)
    rw [← map_mul, (hx l).hEvalZero7 (hom.mul hD), map_mul, eval_rename]
    exact mul_eq_zero.2 (or_iff_not_imp_right.2 fun ne => z _ ⟨_, ⟨⟨l, rfl⟩, ne⟩, rfl⟩)
  · choose y hy e using hu
    obtain ⟨H, m, z⟩ := all y hy
    rw [map_prod]
    exact Finset.prod_eq_zero m (by simpa only [← e, comp_apply] using z)

def thetaHeightBoundInput (g N r : ℕ) : ℕ := jetCountBound (projectionBoundConstant g N) g N + r * N ^ (2 * g) + r + projectionBoundConstant g N + 1

def thetaSamplingDegree (e : ℕ → ℕ) (g N r : ℕ) : ℕ := bound e (thetaHeightBoundInput g N r) + (N ^ (2 * g) + 1) * relationDegree2 g N

def thetaHeightMultiplier (g N : ℕ) : ℕ := (jetCountBound (projectionBoundConstant g N) g N + 1) * projectionBoundConstant g N + 1

theorem IsZariskiDenseOrbit.height_bound_of_dense {e : ℕ → ℕ} {s : ℕ → ℝ} {τ : ℝ} (dense : IsZariskiDenseOrbit N (thetaSamplingDegree e g N r) Ω t)
    (auxiliaryValue2 : admissibleExtension F e s) (hτ : ∀ m < bound e (thetaHeightBoundInput g N r), s m ≤ τ) (theta_height_bound : ThetaTangentHeightBound g N c) (h : CellAssignment Ω)
    (N₀ : N ≠ 0) (hN : Even N) (hx : ∀ l, LatticeDescription i (x l) (trivialAbelianVariety N Ω (t l))) (μ₀ : 0 ≤ μ)
    (low : ∀ l, logHeight (x l) ≤ μ) {y : LayeredIndex (Fin g) N → F} (hy : LatticeDescription i y (thetaNullValue N Ω)) :
    r * (logHeight y - c * finrank ℚ F) ≤ thetaHeightMultiplier g N * (μ + finrank ℚ F) + τ := by
  classical
  obtain ⟨f, free⟩ := exists_independent_theta_coordinates h N₀ hN
  obtain ⟨ρ, hz, hρ⟩ := dense.exists_relation_polynomials (le_add_left (Nat.le_mul_of_pos_left _ (Nat.succ_pos _))) h N₀ hN free
    hx μ₀ low
  have hk : relationDegree2 g N ≤ projectionBoundConstant g N := Nat.le_add_left _ _
  rw [thetaSamplingDegree] at dense
  generalize relationDegree2 g N = d at ρ hz hρ hk dense
  have inj : Injective f := fun i j o => X_injective (R := ℂ) (sub_eq_zero.1 (free _ 1
    ((isHomogeneous_X ℂ i).sub (isHomogeneous_X ℂ j)) fun a => by simp [o]))
  have hDataZ : Fintype.card (LayeredIndex (Fin g) N × (Fin d → Option (Option (Fin g)))) ≤ jetCountBound (projectionBoundConstant g N) g N := by
    rw [Fintype.card_prod, card_layeredIndex, Fintype.card_fun, Fintype.card_option, Fintype.card_option, Fintype.card_fin,
      Fintype.card_fin]
    exact Nat.mul_le_mul_left _ (Nat.pow_le_pow_right (by omega) hk)
  have hom (b) := genericPoly_isHomogeneous (f := f) b (ρ b)
  have main := gap_mul_le_of_dense_points (n := thetaHeightBoundInput g N r) (r := r) (R := Lemmas2 d f) (z := fun s : _ × _ => ρ s.1 s.2)
    (η := logHeight y - c * finrank ℚ F) auxiliaryValue2 inj (by rw [card_layeredIndex, thetaHeightBoundInput]; omega) (by rw [thetaHeightBoundInput]; omega)
    (fun b _ => universalPoly_small (by rw [thetaHeightBoundInput]; omega) b) μ₀ (by
      rintro _ ⟨⟨l, rfl⟩, ne⟩
      rw [map_prod, Finset.prod_ne_zero_iff] at ne
      have z (b) (hb : b ∉ range f) := And.intro (((hx l).hEvalZero7 (hom b)).1 ((hρ b hb).1 _))
        (ne ⟨b, hb⟩ (Finset.mem_univ _))
      simp only [specialize_universalPoly]
      refine ⟨nondegenerate_of_simple_roots z, low l, fun v hWitness => ?_⟩
      obtain ⟨κ, hκ, q⟩ := hx l
      have := minors_eq_det_smul_tangentMinors i hκ z hWitness (eventual_base_mem N Ω (t l)) fun b hb j => by
        rw [← q, ← map_genericPoly]
        exact relation_gradient_kernel g N d Ω _ h ((hom b).map i) (hρ b hb).1 _ j
      have := theta_height_bound F i Ω (t l) y _ _ h hy (hx l)
        ⟨_, fun o => theta_nonvanishing_of_even_level N₀ hN Ω h (t l) (this.trans (by rw [o, zero_smul])), this⟩
      rw [Fintype.card_option, Fintype.card_fin]
      push_cast
      linarith)
    (dense.dense_torsion h hN free hx (IsHomogeneous.prod Finset.univ (fun b : {b // b ∉ range f} =>
      pderiv b.1 (equation2 f b.1 (ρ b))) _ fun b _ => (hom b).pderiv)
      ((theta_simultaneous_nonvanishing h hN id {b // b ∉ range f} _ fun b => ⟨⟨_, ((hom b).map i).pderiv⟩, (hρ b b.2).2⟩).imp
        fun a ha => by simpa only [map_prod, Finset.prod_ne_zero_iff, ← pderiv_map, comp_id] using fun b _ => ha b) (by
      rw [Finset.sum_const, Finset.card_univ, smul_eq_mul, ← card_layeredIndex]
      exact add_le_add_right (Nat.mul_le_mul ((Fintype.card_subtype_le _).trans le_self_add) (Nat.sub_le _ _)) _)) hτ
  have := mul_le_mul (add_le_add_left (Nat.cast_le (α := ℝ).2 hDataZ) 1) hz (logHeight_nonneg _) (by positivity)
  rw [thetaHeightMultiplier]
  push_cast
  linarith [show (0 : ℝ) ≤ finrank ℚ F by positivity]

end PeriodLatticeRealization
