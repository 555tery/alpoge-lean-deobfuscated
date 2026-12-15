/- Reading edition
Constructs a chart tree by inverting the specialized denominator and adjoining a
polynomial root, then establishes its universal mapping property for truncated Witt
vectors.
-/

module
public import P.Arithmetic.V.ValuationModelReductionStatements

@[expose] public section

noncomputable section
namespace ArithmeticCore.UniformSelection.Approximation3
open AuxiliaryTheory AuxiliaryTheory.CoordinateModels.WittPolynomials MvPolynomial ArithmeticCore.UniformSelection.Core

section Evaluation
variable {γ ι : Type}

private theorem map_eval_with_parameters {S S' : Type} [CommRing S] [CommRing S'] (k : S →+* S') (c : γ → ℤ) (x : ι → S)
    (P : MvPolynomial (γ ⊕ ι) ℤ) : k (evalParameters c x P) = evalParameters c (k ∘ x) P := by
  simp only [evalParameters, coe_eval₂Hom]
  rw [hom_eval₂, show k.comp (Int.castRingHom S) = Int.castRingHom S' from RingHom.ext_int _ _]
  congr 1
  funext v
  cases v <;> simp

private theorem map_eval_constraint_expr {S S' : Type} [CommRing S] [CommRing S'] (k : S →+* S') (c : γ → ℤ) (x : ι → S) (Θ : S)
    (a : Polynomial (MvPolynomial (γ ⊕ ι) ℤ)) : k (evalConstraintExpr c x Θ a) = evalConstraintExpr c (k ∘ x) (k Θ) a := by
  simp only [evalConstraintExpr]
  rw [Polynomial.hom_eval₂]
  congr 1
  exact RingHom.ext fun P => map_eval_with_parameters k c x P

theorem aeval_specialized_poly {S : Type} [CommRing S] (c : γ → ℤ) (y : ι → S) (P : MvPolynomial (γ ⊕ ι) ℤ) :
    aeval y (evalParameters c (X : ι → MvPolynomial ι ℤ) P) = evalParameters c y P := by
  have h := map_eval_with_parameters (aeval y : MvPolynomial ι ℤ →ₐ[ℤ] S).toRingHom c X P
  have e : ((aeval y : MvPolynomial ι ℤ →ₐ[ℤ] S).toRingHom ∘ X) = y := funext fun i => aeval_X y i
  rw [e] at h
  exact h

theorem pderiv_specialized_poly (c : γ → ℤ) (o : ι) (P : MvPolynomial (γ ⊕ ι) ℤ) :
    pderiv o (evalParameters c (X : ι → MvPolynomial ι ℤ) P) = evalParameters c X (pderiv (Sum.inr o) P) := by
  classical
  have hX : ∀ v : γ ⊕ ι, pderiv o (evalParameters c (X : ι → MvPolynomial ι ℤ) (X v)) = evalParameters c X (pderiv (Sum.inr o) (X v)) := by
    intro v
    cases v with
    | inl g => simp [evalParameters, pderiv_X, Pi.single_apply]
    | inr i =>
      by_cases h : i = o
      · subst h; simp [evalParameters, pderiv_X]
      · simp [evalParameters, pderiv_X, Pi.single_apply, h]
  induction P using MvPolynomial.induction_on with
  | C a => simp [evalParameters, pderiv_C]
  | add P Q hP hQ => simp only [map_add, hP, hQ]
  | mul_X P v hP => rw [map_mul, pderiv_mul, pderiv_mul, map_add, map_mul, map_mul, hP, hX]

theorem total_degree_specialized_poly_le (c : γ → ℤ) (P : MvPolynomial (γ ⊕ ι) ℤ) :
    (evalParameters c (X : ι → MvPolynomial ι ℤ) P).totalDegree ≤ P.totalDegree := by
  classical
  have hg : ∀ v : γ ⊕ ι, (Sum.elim (fun g => ((c g : ℤ) : MvPolynomial ι ℤ)) X v).totalDegree ≤ 1 := by
    intro v
    cases v with
    | inl g => rw [Sum.elim_inl, ← eq_intCast C (c g), totalDegree_C]; exact zero_le_one
    | inr i => rw [Sum.elim_inr, totalDegree_X]
  conv_lhs => rw [P.as_sum]
  rw [map_sum]
  refine (totalDegree_finsetSum _ _).trans (Finset.sup_le fun m hm => ?_)
  rw [evalParameters, coe_eval₂Hom, eval₂_monomial,
    show (Int.castRingHom (MvPolynomial ι ℤ)) (P.coeff m) = C (P.coeff m) from
      (eq_intCast _ _).trans (eq_intCast C _).symm]
  refine (totalDegree_mul _ _).trans ?_
  rw [totalDegree_C, zero_add, Finsupp.prod]
  refine (totalDegree_finsetProd _ _).trans ((Finset.sum_le_sum fun v _ => ?_).trans (le_totalDegree hm))
  exact (totalDegree_pow _ _).trans (by simpa using Nat.mul_le_mul_left (m v) (hg v))

end Evaluation

section Construction
variable {γ Φ B : Type} {s : ℕ} (𝓜 : ImportedModel γ s Φ B) (c : γ → ℤ)

abbrev specializedDl2 : MvPolynomial (Fin s) ℤ := evalParameters c X 𝓜.dl

abbrev UniversalChartRing : Type :=
  AdjoinRoot (𝓜.W.map ((algebraMap (MvPolynomial (Fin s) ℤ) (Localization.Away (specializedDl2 𝓜 c))).comp (evalParameters c X)))

def chartCoordinate2 (i : Fin s) : UniversalChartRing 𝓜 c :=
  AdjoinRoot.of _ (algebraMap (MvPolynomial (Fin s) ℤ) (Localization.Away (specializedDl2 𝓜 c)) (X i))

def chartGenerator (f : Φ) : UniversalChartRing 𝓜 c :=
  AdjoinRoot.of _ (IsLocalization.Away.invSelf (specializedDl2 𝓜 c)) * evalConstraintExpr c (chartCoordinate2 𝓜 c) (AdjoinRoot.root _) (𝓜.el f)

theorem eval_chart_coordinates (P : MvPolynomial (γ ⊕ Fin s) ℤ) :
    evalParameters c (chartCoordinate2 𝓜 c) P =
      AdjoinRoot.of _ (algebraMap (MvPolynomial (Fin s) ℤ) (Localization.Away (specializedDl2 𝓜 c)) (evalParameters c X P)) :=
  (map_eval_with_parameters ((AdjoinRoot.of _).comp (algebraMap (MvPolynomial (Fin s) ℤ) (Localization.Away (specializedDl2 𝓜 c)))) c X P).symm

theorem chart_root_satisfies_equation : evalConstraintExpr c (chartCoordinate2 𝓜 c) (AdjoinRoot.root _) 𝓜.W = 0 := by
  have e : evalParameters c (chartCoordinate2 𝓜 c) = (AdjoinRoot.of _).comp
      ((algebraMap (MvPolynomial (Fin s) ℤ) (Localization.Away (specializedDl2 𝓜 c))).comp (evalParameters c X)) :=
    RingHom.ext fun P => eval_chart_coordinates 𝓜 c P
  rw [evalConstraintExpr, e, ← Polynomial.eval₂_map]
  exact AdjoinRoot.eval₂_root _

theorem is_unit_chart_denominator : IsUnit (evalParameters c (chartCoordinate2 𝓜 c) 𝓜.dl) := by
  rw [eval_chart_coordinates]
  exact (IsLocalization.Away.algebraMap_isUnit _).map _

theorem denominator_mul_chart_generator (f : Φ) :
    evalParameters c (chartCoordinate2 𝓜 c) 𝓜.dl * chartGenerator 𝓜 c f = evalConstraintExpr c (chartCoordinate2 𝓜 c) (AdjoinRoot.root _) (𝓜.el f) := by
  rw [eval_chart_coordinates, chartGenerator, ← mul_assoc, ← map_mul, IsLocalization.Away.mul_invSelf, map_one, one_mul]

def chartDegreeBound [Fintype Φ] [Fintype B] : ℕ :=
  1 + Finset.univ.sup (fun β => (𝓜.P β).totalDegree) + 𝓜.dl.totalDegree +
    Finset.univ.sup (fun t : Φ × Fin (𝓜.W.natDegree + 1) × Fin (𝓜.W.natDegree + 1) =>
      (((𝓜.el t.1 * Polynomial.X ^ (t.2.1 : ℕ)) %ₘ 𝓜.W).coeff (t.2.2 : ℕ)).totalDegree)

theorem chart_generator_root_pow_expansion (hW : 𝓜.W.Monic) (x : Φ) (a : Fin (𝓜.W.natDegree + 1)) :
    evalParameters c (chartCoordinate2 𝓜 c) 𝓜.dl * chartGenerator 𝓜 c x * AdjoinRoot.root _ ^ (a : ℕ) =
      ∑ b : Fin (𝓜.W.natDegree + 1), evalParameters c (chartCoordinate2 𝓜 c) (((𝓜.el x * Polynomial.X ^ (a : ℕ)) %ₘ 𝓜.W).coeff (b : ℕ)) *
        AdjoinRoot.root _ ^ (b : ℕ) := by
  rw [denominator_mul_chart_generator]
  have hr := Polynomial.modByMonic_add_div (𝓜.el x * Polynomial.X ^ (a : ℕ)) 𝓜.W
  have h1 : evalConstraintExpr c (chartCoordinate2 𝓜 c) (AdjoinRoot.root _) (𝓜.el x) * AdjoinRoot.root _ ^ (a : ℕ) =
      evalConstraintExpr c (chartCoordinate2 𝓜 c) (AdjoinRoot.root _) ((𝓜.el x * Polynomial.X ^ (a : ℕ)) %ₘ 𝓜.W) := by
    have e := congrArg (evalConstraintExpr c (chartCoordinate2 𝓜 c) (AdjoinRoot.root _)) hr
    have hWNeZero : Polynomial.eval₂ (evalParameters c (chartCoordinate2 𝓜 c)) (AdjoinRoot.root _) 𝓜.W = 0 := chart_root_satisfies_equation 𝓜 c
    simp only [evalConstraintExpr, Polynomial.eval₂_add, Polynomial.eval₂_mul, Polynomial.eval₂_X_pow, hWNeZero, zero_mul,
      add_zero] at e ⊢
    exact e.symm
  rw [h1, evalConstraintExpr, Polynomial.eval₂_eq_sum_range' _
    (Nat.lt_succ_of_le (Polynomial.natDegree_modByMonic_le _ hW)), ← Fin.sum_univ_eq_sum_range]

theorem transfer_relation_using_inverses {A : Type} [CommRing A] (phi3 φp a a' b b' w u u' : A) (hph : phi3 * a * u' = -(φp * b * u))
    (ha : a * a' = 1) (hb : b * b' = 1) : phi3 * (b' * w) * u' = -(φp * (a' * w) * u) := by
  linear_combination (a' * b' * w) * hph - (phi3 * b' * w * u') * ha - (φp * a' * w * u) * hb

end Construction

theorem universal_chart_tree_exists : UniversalChartTreeExists := by
  intro γ Φ B _ _ _ s 𝓜
  classical
  refine ⟨chartDegreeBound 𝓜, by unfold chartDegreeBound; omega, fun c hc => ?_⟩
  obtain ⟨-, hinv, hRoot5, hRootAux13, hStep17⟩ := hc (UniversalChartRing 𝓜 c) (chartCoordinate2 𝓜 c) (AdjoinRoot.root _) (chartGenerator 𝓜 c)
    (is_unit_chart_denominator 𝓜 c) (chart_root_satisfies_equation 𝓜 c) (denominator_mul_chart_generator 𝓜 c)
  have hT : (fun i => chartGenerator 𝓜 c (𝓜.fr 𝓜.root i)) = chartCoordinate2 𝓜 c := funext hRoot5
  have hArgEq : ∀ β, 𝓜.arg (chartGenerator 𝓜 c) β =
      fun o : Option (Fin s) => chartGenerator 𝓜 c (o.elim (𝓜.fr (𝓜.par β) (𝓜.pos β)) (𝓜.fr β)) :=
    fun β => funext fun o => by cases o <;> rfl
  have hBounded3 : Finset.univ.sup (fun β => (𝓜.P β).totalDegree) + 𝓜.dl.totalDegree +
      Finset.univ.sup (fun t : Φ × Fin (𝓜.W.natDegree + 1) × Fin (𝓜.W.natDegree + 1) =>
        (((𝓜.el t.1 * Polynomial.X ^ (t.2.1 : ℕ)) %ₘ 𝓜.W).coeff (t.2.2 : ℕ)).totalDegree) < chartDegreeBound 𝓜 := by
    unfold chartDegreeBound; omega
  letI : Algebra ℤ (UniversalChartRing 𝓜 c) := Ring.toIntAlgebra _
  refine ⟨UniversalChartRing 𝓜 c, inferInstance,
    { gen := chartGenerator 𝓜 c
      fr := 𝓜.fr
      fr' := fun β i => 𝓜.inv (𝓜.fr β i)
      inv := fun β i => (hinv (𝓜.fr β i)).1
      root := 𝓜.root
      par := 𝓜.par
      rk := 𝓜.rk
      pos := 𝓜.pos
      rank_le_s := 𝓜.rank_le_s
      base_eq := 𝓜.base_eq
      step := 𝓜.step
      P := fun β => evalParameters c X (𝓜.P β)
      u := 𝓜.u
      u' := 𝓜.u'
      deg := fun β => lt_of_le_of_lt (total_degree_specialized_poly_le c _)
        (lt_of_le_of_lt (Finset.le_sup (f := fun β => (𝓜.P β).totalDegree) (Finset.mem_univ β)) (by omega))
      rel := fun β hβ => by
        obtain ⟨h1, h2, h3, -⟩ := hStep17 β hβ
        rw [hArgEq] at h1 h2 h3
        refine ⟨?_, ?_, ?_⟩
        · rw [aeval_specialized_poly]; exact h1
        · rw [pderiv_specialized_poly, aeval_specialized_poly]; exact h2
        · rw [pderiv_specialized_poly, aeval_specialized_poly]; exact h3
      jac := fun β => chartGenerator 𝓜 c (𝓜.twistedBlock β) * ∏ i, chartGenerator 𝓜 c (𝓜.inv (𝓜.fr β i))
      hJacRoot := by
        show chartGenerator 𝓜 c (𝓜.twistedBlock 𝓜.root) * ∏ i, chartGenerator 𝓜 c (𝓜.inv (𝓜.fr 𝓜.root i)) = 1
        rw [hRootAux13, ← Finset.prod_mul_distrib]
        exact Finset.prod_eq_one fun i _ => by rw [← hRoot5 i]; exact (hinv _).1
      jacStep := fun β hβ => by
        obtain ⟨-, -, -, hph⟩ := hStep17 β hβ
        have hE : ∏ i ∈ Finset.univ.erase (𝓜.pos β), chartGenerator 𝓜 c (𝓜.inv (𝓜.fr (𝓜.par β) i)) =
            ∏ i ∈ Finset.univ.erase (𝓜.pos β), chartGenerator 𝓜 c (𝓜.inv (𝓜.fr β i)) :=
          Finset.prod_congr rfl fun i hi => by rw [(𝓜.step β hβ).2 i (Finset.ne_of_mem_erase hi)]
        show chartGenerator 𝓜 c (𝓜.twistedBlock β) * (∏ i, chartGenerator 𝓜 c (𝓜.inv (𝓜.fr β i))) * chartGenerator 𝓜 c (𝓜.u' β) =
          -(chartGenerator 𝓜 c (𝓜.twistedBlock (𝓜.par β)) * (∏ i, chartGenerator 𝓜 c (𝓜.inv (𝓜.fr (𝓜.par β) i))) * chartGenerator 𝓜 c (𝓜.u β))
        rw [← Finset.mul_prod_erase Finset.univ (fun i => chartGenerator 𝓜 c (𝓜.inv (𝓜.fr β i))) (Finset.mem_univ (𝓜.pos β)),
          ← Finset.mul_prod_erase Finset.univ (fun i => chartGenerator 𝓜 c (𝓜.inv (𝓜.fr (𝓜.par β) i)))
            (Finset.mem_univ (𝓜.pos β)), hE]
        exact transfer_relation_using_inverses _ _ _ _ _ _ _ _ _ hph (hinv _).1 (hinv _).1
      δ := specializedDl2 𝓜 c
      ω := fun a => AdjoinRoot.root _ ^ (a : ℕ)
      atZero := by simp
      bounds8 := ⟨by rw [hT, aeval_specialized_poly]; exact is_unit_chart_denominator 𝓜 c,
        (total_degree_specialized_poly_le c _).trans (by omega)⟩
      table := fun x a => ⟨fun b => evalParameters c X (((𝓜.el x * Polynomial.X ^ (a : ℕ)) %ₘ 𝓜.W).coeff (b : ℕ)),
        fun b => (total_degree_specialized_poly_le c _).trans ((Finset.le_sup
          (f := fun t : Φ × Fin (𝓜.W.natDegree + 1) × Fin (𝓜.W.natDegree + 1) =>
            (((𝓜.el t.1 * Polynomial.X ^ (t.2.1 : ℕ)) %ₘ 𝓜.W).coeff (t.2.2 : ℕ)).totalDegree)
          (Finset.mem_univ (x, a, b))).trans (by omega)),
        by rw [hT]; simp only [specializedDl2, aeval_specialized_poly]; exact chart_generator_root_pow_expansion 𝓜 c 𝓜.monic.1 x a⟩ },
    fun β i => rfl, rfl, fun β => ?_, fun p _ n S _ T Θ hdl hWNeZero => ?_⟩
  · show (chartGenerator 𝓜 c (𝓜.twistedBlock β) * ∏ i, chartGenerator 𝓜 c (𝓜.inv (𝓜.fr β i))) * ∏ i, chartGenerator 𝓜 c (𝓜.fr β i) =
      chartGenerator 𝓜 c (𝓜.twistedBlock β)
    rw [mul_assoc, ← Finset.prod_mul_distrib,
      Finset.prod_eq_one fun i _ => by rw [mul_comm]; exact (hinv _).1, mul_one]
  · have e : (⇑(eval₂Hom (Int.castRingHom (TruncatedWittVector p n S)) T) ∘ (X : Fin s → MvPolynomial (Fin s) ℤ)) = T :=
      funext fun i => by rw [Function.comp_apply, eval₂Hom_X']
    have hφ : ∀ P, eval₂Hom (Int.castRingHom (TruncatedWittVector p n S)) T (evalParameters c X P) = evalParameters c T P := fun P =>
      (map_eval_with_parameters (eval₂Hom (Int.castRingHom (TruncatedWittVector p n S)) T) c X P).trans (congrArg (fun y => evalParameters c y P) e)
    have hu : IsUnit (eval₂Hom (Int.castRingHom (TruncatedWittVector p n S)) T (specializedDl2 𝓜 c)) := by
      rw [specializedDl2, hφ]; exact hdl
    obtain ⟨phiPrime, hφ1⟩ : ∃ phiPrime : Localization.Away (specializedDl2 𝓜 c) →+* TruncatedWittVector p n S,
        ∀ P, phiPrime (algebraMap _ _ P) = eval₂Hom (Int.castRingHom _) T P :=
      ⟨IsLocalization.Away.lift (S := Localization.Away (specializedDl2 𝓜 c)) (specializedDl2 𝓜 c) hu,
        fun P => IsLocalization.Away.lift_eq (specializedDl2 𝓜 c) hu P⟩
    have hRootAux : (𝓜.W.map ((algebraMap (MvPolynomial (Fin s) ℤ) (Localization.Away (specializedDl2 𝓜 c))).comp
        (evalParameters c X))).eval₂ phiPrime Θ = 0 := by
      rw [Polynomial.eval₂_map,
        show phiPrime.comp ((algebraMap (MvPolynomial (Fin s) ℤ) (Localization.Away (specializedDl2 𝓜 c))).comp (evalParameters c X)) =
          evalParameters c T from RingHom.ext fun P => by simp only [RingHom.comp_apply, hφ1, hφ]]
      exact hWNeZero
    obtain ⟨χ, hχ, hChiMap⟩ : ∃ χ : UniversalChartRing 𝓜 c →+* TruncatedWittVector p n S,
        (∀ a, χ (AdjoinRoot.of _ a) = phiPrime a) ∧ χ (AdjoinRoot.root _) = Θ :=
      ⟨AdjoinRoot.lift phiPrime Θ hRootAux, fun a => AdjoinRoot.lift_of _, AdjoinRoot.lift_root _⟩
    have hChi10 : χ ∘ chartCoordinate2 𝓜 c = T := funext fun i => by
      simp only [Function.comp_apply, chartCoordinate2, hχ, hφ1, eval₂Hom_X']
    refine ⟨χ, fun i => ?_, fun f => ?_⟩
    · show χ (chartGenerator 𝓜 c (𝓜.fr 𝓜.root i)) = T i
      rw [hRoot5 i]; exact congrFun hChi10 i
    · show evalParameters c T 𝓜.dl * χ (chartGenerator 𝓜 c f) = evalConstraintExpr c T Θ (𝓜.el f)
      rw [← hChi10, ← hChiMap, ← map_eval_with_parameters, ← map_eval_constraint_expr, ← map_mul, denominator_mul_chart_generator]

end ArithmeticCore.UniformSelection.Approximation3
