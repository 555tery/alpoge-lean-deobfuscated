/- Reading edition
Builds Cramer-type kernel vectors from column minors with homogeneity and annihilation
properties, and shows a cone's asymptotic membership is described by the span of finitely
many homogeneous polynomial vectors.
-/

import P.Hyperbolicity.C.ConeTangentEquationsAndRank

noncomputable section

open MeasureTheory Metric Set Filter Topology Complex

namespace ArithmeticCore.Hyperbolic2.HomogeneousConeGenerators

variable {k N : ℕ}

section Algebra
variable {R : Type}

private def columnMinor2 (g : Fin k → Fin N → R) (β : Fin k → Fin N) : Matrix (Fin k) (Fin k) R :=
  Matrix.of fun a b => g a (β b)

private theorem columnMinor_updateCol (g : Fin k → Fin N → R) (β : Fin k → Fin N) (b : Fin k) (l : Fin N) :
    ((columnMinor2 g β).updateCol b fun a => g a l) = columnMinor2 g (Function.update β b l) := by
  ext a c
  by_cases h : c = b
  · subst h; simp [columnMinor2]
  · simp [columnMinor2, h]

variable [CommRing R]

private def cramerKernelVec (g : Fin k → Fin N → R) (β : Fin k → Fin N) (l : Fin N) : Fin N → R :=
  fun m => (if m = l then (columnMinor2 g β).det else 0) -
    ∑ b, if β b = m then ((columnMinor2 g β).updateCol b fun a => g a l).det else 0

private theorem map_cramerKernelVec {S : Type} [CommRing S] (f : R →+* S) (g : Fin k → Fin N → R)
    (β : Fin k → Fin N) (l m : Fin N) :
    f (cramerKernelVec g β l m) = cramerKernelVec (fun a i => f (g a i)) β l m := by
  simp only [cramerKernelVec, columnMinor_updateCol, map_sub, map_sum, apply_ite f, map_zero, RingHom.map_det]
  rfl

private theorem dotProduct_cramerKernelVec (g : Fin k → Fin N → R) (β : Fin k → Fin N) (l : Fin N) (a : Fin k) :
    g a ⬝ᵥ cramerKernelVec g β l = 0 := by
  have hc : ∀ b, ((columnMinor2 g β).updateCol b fun a => g a l).det =
      (columnMinor2 g β).cramer (fun a => g a l) b := fun b => (Matrix.cramer_apply _ _ _).symm
  have hmul : ∑ x, g a (β x) * (columnMinor2 g β).cramer (fun a => g a l) x = (columnMinor2 g β).det * g a l := by
    have := congrFun (Matrix.mulVec_cramer (columnMinor2 g β) (fun a => g a l)) a
    simpa [Matrix.mulVec, dotProduct, columnMinor2] using this
  have hswap : ∑ m, g a m * ∑ b, (if β b = m then (columnMinor2 g β).cramer (fun a => g a l) b else 0) =
      ∑ b, g a (β b) * (columnMinor2 g β).cramer (fun a => g a l) b := by
    simp_rw [Finset.mul_sum]
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun b _ => ?_
    simp [mul_ite]
  simp only [dotProduct, cramerKernelVec, hc, mul_sub, Finset.sum_sub_distrib, hswap, hmul]
  simp [mul_ite, mul_comm]

private theorem sum_smul_cramerKernelVec (g : Fin k → Fin N → R) (β : Fin k → Fin N) (V : Fin N → R)
    (hV : ∀ a, g a ⬝ᵥ V = 0) : ∑ l, V l • cramerKernelVec g β l = (columnMinor2 g β).det • V := by
  have hc : ∀ l b, ((columnMinor2 g β).updateCol b fun a => g a l).det =
      (columnMinor2 g β).cramer (fun a => g a l) b := fun l b => (Matrix.cramer_apply _ _ _).symm
  have hCramerSumZero : ∀ b, ∑ l, V l * (columnMinor2 g β).cramer (fun a => g a l) b = 0 := by
    intro b
    have : (∑ l, V l • fun a => g a l) = 0 := by
      funext a
      simpa [Finset.sum_apply, dotProduct, mul_comm] using hV a
    have h2 := congrFun (congrArg (columnMinor2 g β).cramer this) b
    simpa [map_sum, map_smul, Finset.sum_apply] using h2
  funext m
  have hswap : ∑ l, V l * ∑ b, (if β b = m then (columnMinor2 g β).cramer (fun a => g a l) b else 0) = 0 := by
    simp_rw [Finset.mul_sum]
    rw [Finset.sum_comm]
    refine Finset.sum_eq_zero fun b _ => ?_
    by_cases h : β b = m
    · simpa [h] using hCramerSumZero b
    · simp [h]
  simp only [Finset.sum_apply, Pi.smul_apply, smul_eq_mul, cramerKernelVec, hc, mul_sub, Finset.sum_sub_distrib, hswap]
  simp [mul_ite, mul_comm]

end Algebra


section Homogeneous
variable {σ : Type}

private theorem det_isHomogeneous (A : Matrix (Fin k) (Fin k) (MvPolynomial σ ℂ)) (w : Fin k → ℕ)
    (hA : ∀ a b, (A a b).IsHomogeneous (w a)) : A.det.IsHomogeneous (∑ a, w a) := by
  rw [Matrix.det_apply]
  refine MvPolynomial.IsHomogeneous.sum _ _ _ fun τ _ => ?_
  have hProdHomog : (∏ i, A (τ i) i).IsHomogeneous (∑ a, w a) := by
    have := MvPolynomial.IsHomogeneous.prod Finset.univ (fun i => A (τ i) i) (fun i => w (τ i))
      (fun i _ => hA _ _)
    rwa [Equiv.sum_comp τ w] at this
  rcases Int.units_eq_one_or (Equiv.Perm.sign τ) with h | h
  · simpa [h] using hProdHomog
  · simpa [h, Units.smul_def] using hProdHomog.neg

private theorem cramerKernelVec_isHomogeneous (g : Fin k → Fin N → MvPolynomial σ ℂ) (w : Fin k → ℕ)
    (hg : ∀ a i, (g a i).IsHomogeneous (w a)) (β : Fin k → Fin N) (l m : Fin N) :
    (cramerKernelVec g β l m).IsHomogeneous (∑ a, w a) := by
  have hMinorDetHomog : ∀ β', (columnMinor2 g β').det.IsHomogeneous (∑ a, w a) :=
    fun β' => det_isHomogeneous _ w fun a b => hg a (β' b)
  unfold cramerKernelVec
  refine MvPolynomial.IsHomogeneous.sub ?_ (MvPolynomial.IsHomogeneous.sum _ _ _ fun b _ => ?_)
  · split_ifs
    · exact hMinorDetHomog β
    · exact MvPolynomial.isHomogeneous_zero ..
  · split_ifs
    · rw [columnMinor_updateCol]; exact hMinorDetHomog _
    · exact MvPolynomial.isHomogeneous_zero ..

end Homogeneous

private theorem cramerKernelVec_eq_zero_of_dependent (g : Fin k → ComplexVec N) (hg : ¬ LinearIndependent ℂ g) (β : Fin k → Fin N)
    (l : Fin N) : cramerKernelVec g β l = 0 := by
  have h0 : ∀ β', (columnMinor2 g β').det = 0 := fun β' => by
    by_contra h
    exact hg (ConeTangentRank.indep_rows_of_nonzero_minor g β' h)
  funext m
  simp [cramerKernelVec, columnMinor_updateCol, h0]

variable {n : ℕ}

theorem exists_homogeneous_cone_generators (C : Cone N n) : ∃ (R e : ℕ) (σ : Fin R → Fin N → MvPolynomial (Fin N) ℂ),
    (∀ i l, (σ i l).IsHomogeneous e) ∧ ∀ y ∈ C.periodPoints2, ∀ V,
      C.IsTangent2 y V ↔ V ∈ Submodule.span ℂ (Set.range fun i l => MvPolynomial.eval y (σ i l)) := by
  classical
  let d : Fin C.count → ℕ := fun j => Classical.choose (C.homogeneous j)
  have hd : ∀ j, (C.eqn j).IsHomogeneous (d j) := fun j => Classical.choose_spec (C.homogeneous j)
  let G : (Fin C.codim → Fin C.count) → Fin C.codim → Fin N → MvPolynomial (Fin N) ℂ :=
    fun μ a l => MvPolynomial.pderiv l (C.eqn (μ a))
  let deg : (Fin C.codim → Fin C.count) → ℕ := fun μ => ∑ a, (d (μ a) - 1)
  let e := Finset.univ.sup deg
  let ι := (Fin C.codim → Fin C.count) × (Fin C.codim → Fin N) × Fin N × Fin N
  let τ : ι → Fin N → MvPolynomial (Fin N) ℂ := fun q m =>
    MvPolynomial.X q.2.2.2 ^ (e - deg q.1) * cramerKernelVec (G q.1) q.2.1 q.2.2.1 m
  refine ⟨Fintype.card ι, e, fun r => τ ((Fintype.equivFin ι).symm r), ?_, ?_⟩
  · intro r m
    show (τ ((Fintype.equivFin ι).symm r) m).IsHomogeneous e
    generalize (Fintype.equivFin ι).symm r = q
    obtain ⟨μ, β, l, i⟩ := q
    have hle : deg μ ≤ e := Finset.le_sup (Finset.mem_univ μ)
    have := (MvPolynomial.isHomogeneous_X_pow (R := ℂ) i (e - deg μ)).mul
      (cramerKernelVec_isHomogeneous (G μ) (fun a => d (μ a) - 1) (fun a i => (hd (μ a)).pderiv) β l m)
    rwa [Nat.sub_add_cancel hle] at this
  · intro y hy V
    have hrange : (Set.range fun r l => MvPolynomial.eval y (τ ((Fintype.equivFin ι).symm r) l)) =
        Set.range fun q l => MvPolynomial.eval y (τ q l) :=
      (Fintype.equivFin ι).symm.surjective.range_comp fun q l => MvPolynomial.eval y (τ q l)
    rw [hrange]
    have hEvalFunEq : ∀ q : ι, (fun m => MvPolynomial.eval y (τ q m)) =
        (y q.2.2.2 ^ (e - deg q.1)) • cramerKernelVec (fun a => evalGradient (C.eqn (q.1 a)) y) q.2.1 q.2.2.1 := by
      intro q
      funext m
      simp only [τ, map_mul, map_pow, MvPolynomial.eval_X, map_cramerKernelVec, Pi.smul_apply, smul_eq_mul]
      rfl
    have hT : ∀ W : ComplexVec N, C.IsTangent2 y W ↔ W ∈ LinearMap.ker (Matrix.of fun j => evalGradient (C.eqn j) y).mulVecLin := by
      intro W
      simp [Cone.IsTangent2, funext_iff, Matrix.mulVec, dotProduct]
    constructor
    · intro hV
      obtain ⟨μ, hμ, -⟩ := ConeTangentRank.exists_local_indep_equations C hy
      obtain ⟨β, hβ⟩ := ConeTangentRank.exists_minor_det_ne_zero_of_independent _ hμ
      obtain ⟨i, hi⟩ : ∃ i, y i ≠ 0 := by
        by_contra h
        exact hy.1 (funext fun i => by_contra fun hi => h ⟨i, hi⟩)
      have hsum := sum_smul_cramerKernelVec (fun a => evalGradient (C.eqn (μ a)) y) β V fun a => hV (μ a)
      have hc : y i ^ (e - deg μ) * (columnMinor2 (fun a => evalGradient (C.eqn (μ a)) y) β).det ≠ 0 :=
        mul_ne_zero (pow_ne_zero _ hi) hβ
      have hV' : V = (y i ^ (e - deg μ) * (columnMinor2 (fun a => evalGradient (C.eqn (μ a)) y) β).det)⁻¹ •
          ∑ l, V l • fun m => MvPolynomial.eval y (τ (μ, β, l, i) m) := by
        simp_rw [hEvalFunEq, smul_comm (V _) (y i ^ _), ← Finset.smul_sum, hsum, smul_smul]
        rw [inv_mul_cancel₀ hc, one_smul]
      rw [hV']
      refine Submodule.smul_mem _ _ (Submodule.sum_mem _ fun l _ => Submodule.smul_mem _ _ ?_)
      exact Submodule.subset_span ⟨(μ, β, l, i), rfl⟩
    · intro hV
      rw [hT]
      refine Submodule.span_le.2 ?_ hV
      rintro _ ⟨q, rfl⟩
      rw [SetLike.mem_coe, ← hT]
      show C.IsTangent2 y (fun m => MvPolynomial.eval y (τ q m))
      rw [hEvalFunEq]
      intro j
      rw [dotProduct_smul]
      by_cases hq : LinearIndependent ℂ fun a => evalGradient (C.eqn (q.1 a)) y
      · have := (ConeTangentRank.tangent_iff_selected_gradients_zero C hy q.1 hq
          (cramerKernelVec (fun a => evalGradient (C.eqn (q.1 a)) y) q.2.1 q.2.2.1)).2
          (fun a => dotProduct_cramerKernelVec (fun a => evalGradient (C.eqn (q.1 a)) y) q.2.1 q.2.2.1 a)
        rw [this j, smul_zero]
      · rw [cramerKernelVec_eq_zero_of_dependent _ hq, dotProduct_zero, smul_zero]

end ArithmeticCore.Hyperbolic2.HomogeneousConeGenerators
