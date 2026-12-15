/- Reading edition
Bounds chart degrees, constructs a ring representing specialized chart evaluations in
truncated Witt vectors and derives weighted coordinate duality for sufficiently large
primes.
-/

module
public import P.Arithmetic.U.UniversalChartTreeConstruction
public import P.Arithmetic.W.WittAuxiliaryPolynomialTransfer
public import P.Arithmetic.U.UniformArithmeticBoundTransfers

@[expose] public section

noncomputable section
namespace ArithmeticCore.UniformSelection.Height4.Applications6
open AuxiliaryTheory AuxiliaryTheory.CoordinateModels.WittPolynomials MvPolynomial ArithmeticCore.UniformSelection.Core ArithmeticCore.UniformSelection.Approximation3

section Evaluation
variable {γ ι : Type}

theorem map_specialized_eval2 {S S' : Type} [CommRing S] [CommRing S'] (k : S →+* S') (c : γ → ℤ) (x : ι → S)
    (P : MvPolynomial (γ ⊕ ι) ℤ) : k (evalParameters c x P) = evalParameters c (k ∘ x) P := by
  simp only [evalParameters, coe_eval₂Hom]
  rw [hom_eval₂, show k.comp (Int.castRingHom S) = Int.castRingHom S' from RingHom.ext_int _ _]
  congr 1
  funext v
  cases v <;> simp

theorem map_eval_constraint_expr {S S' : Type} [CommRing S] [CommRing S'] (k : S →+* S') (c : γ → ℤ) (x : ι → S) (Θ : S)
    (a : Polynomial (MvPolynomial (γ ⊕ ι) ℤ)) : k (evalConstraintExpr c x Θ a) = evalConstraintExpr c (k ∘ x) (k Θ) a := by
  simp only [evalConstraintExpr]
  rw [Polynomial.hom_eval₂]
  congr 1
  exact RingHom.ext fun P => map_specialized_eval2 k c x P

end Evaluation

theorem totalDegree_coeff_modByMonic_le {σ : Type} {W : Polynomial (MvPolynomial σ ℤ)} (hW : W.Monic) {b : ℕ}
    (hb : ∀ k, (W.coeff k).totalDegree ≤ b) (n : ℕ) : ∀ (F : Polynomial (MvPolynomial σ ℤ)) (d : ℕ),
      (∀ k, n ≤ k → F.coeff k = 0) → (∀ k, (F.coeff k).totalDegree ≤ d) →
      ∀ k, ((F %ₘ W).coeff k).totalDegree ≤ d + n * b := by
  induction n with
  | zero =>
    intro F d hF _ k
    have zero : F = 0 := Polynomial.ext fun j => hF j (Nat.zero_le j)
    simp [zero]
  | succ n ih =>
    intro F d hF hd k
    by_cases hn : n < W.natDegree
    · rw [(Polynomial.modByMonic_eq_self_iff hW).2]
      · exact (hd k).trans (Nat.le_add_right _ _)
      · rw [Polynomial.degree_eq_natDegree hW.ne_zero]
        exact (Polynomial.degree_lt_iff_coeff_zero _ _).2 fun j hj => hF j (by omega)
    have coeff : ∀ j, (F - W * (Polynomial.C (F.coeff n) * Polynomial.X ^ (n - W.natDegree))).coeff j = F.coeff j -
        if n - W.natDegree ≤ j then W.coeff (j - (n - W.natDegree)) * F.coeff n else 0 := fun j => by
      rw [Polynomial.coeff_sub, ← mul_assoc, Polynomial.coeff_mul_X_pow', Polynomial.coeff_mul_C]
    have target_matches : F %ₘ W = (F - W * (Polynomial.C (F.coeff n) * Polynomial.X ^ (n - W.natDegree))) %ₘ W := by
      rw [Polynomial.sub_modByMonic, Polynomial.self_mul_modByMonic hW, sub_zero]
    rw [target_matches]
    refine (ih _ (d + b) (fun j hj => ?_) (fun j => ?_) k).trans (le_of_eq (by ring))
    · rw [coeff, if_pos (by omega)]
      rcases hj.eq_or_lt with rfl | hj
      · rw [show n - (n - W.natDegree) = W.natDegree by omega, hW.coeff_natDegree, one_mul, sub_self]
      · rw [hF j hj, Polynomial.coeff_eq_zero_of_natDegree_lt (p := W) (by omega), zero_mul, sub_zero]
    · rw [coeff]
      refine (totalDegree_sub _ _).trans (max_le ((hd j).trans (Nat.le_add_right _ _)) ?_)
      split_ifs
      · exact (totalDegree_mul _ _).trans ((Nat.add_le_add (hb _) (hd n)).trans (add_comm b d).le)
      · simp

def uniformChartDegreeBound (b : ℕ) : ℕ := 1 + b + b + (b + (2 * b + 1) * b)

variable {γ Φ B : Type} [Fintype Φ] [Fintype B] {s : ℕ}

theorem chart_degree_le_uniform_bound {𝓜 : ImportedModel γ s Φ B} {b : ℕ} (h : BoundedModel b 𝓜) :
    chartDegreeBound 𝓜 ≤ uniformChartDegreeBound b := by
  obtain ⟨hdl, hW, heAux, -, hP⟩ := h
  refine Nat.add_le_add (Nat.add_le_add (Nat.add_le_add_left (Finset.sup_le fun β _ => (hP β).1) 1) hdl.1)
    (Finset.sup_le fun t _ => totalDegree_coeff_modByMonic_le 𝓜.monic.1 (fun k => (hW.2 k).1) _ _ _
      (fun k hk => ?_) (fun k => ?_) _)
  · have ha := t.2.1.2
    have hd := (heAux t.1).1
    have hρ := hW.1
    rw [Polynomial.coeff_mul_X_pow', if_pos (by omega), Polynomial.coeff_eq_zero_of_natDegree_lt (by omega)]
  · rw [Polynomial.coeff_mul_X_pow']
    split_ifs
    · exact ((heAux t.1).2 _).1
    · simp

theorem exists_witt_chart_representation (𝓜 : ImportedModel γ s Φ B) {g : ℕ} (hg : chartDegreeBound 𝓜 ≤ g) (c : γ → ℤ) (hc : 𝓜.IsGradeExposed c) :
    ∃ (𝒜 : Type) (_ : CommRing 𝒜) (M : ChartTree ℤ 𝒜 s g 𝓜.W.natDegree Φ B),
      (∀ β i, M.fr β i = 𝓜.fr β i) ∧ M.root = 𝓜.root ∧ (∀ β, M.squareInterp β = M.gen (𝓜.twistedBlock β)) ∧
      ∀ (p : ℕ) [Fact p.Prime] (n : ℕ) (S : Type) [CommRing S] (T : Fin s → TruncatedWittVector p n S)
        (Θ : TruncatedWittVector p n S), IsUnit (evalParameters c T 𝓜.dl) → evalConstraintExpr c T Θ 𝓜.W = 0 →
        ∃ χ : 𝒜 →+* TruncatedWittVector p n S, (∀ i, χ (M.gen (𝓜.fr 𝓜.root i)) = T i) ∧
          ∀ f, evalParameters c T 𝓜.dl * χ (M.gen f) = evalConstraintExpr c T Θ (𝓜.el f) := by
  classical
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
      (map_specialized_eval2 (eval₂Hom (Int.castRingHom (TruncatedWittVector p n S)) T) c X P).trans (congrArg (fun y => evalParameters c y P) e)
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
      rw [← hChi10, ← hChiMap, ← map_specialized_eval2, ← map_eval_constraint_expr, ← map_mul, denominator_mul_chart_generator]

theorem exists_weighted_coordinate_duals (hLAuxiliary2 : ∀ (p : ℕ) [Fact p.Prime], ChartTreeReductionBound p (PrimeCoordinates.PrimeFieldClosure p)) (𝓜 : ImportedModel γ s Φ B) (hs : 0 < s)
    {g c' : ℕ} (hg : chartDegreeBound 𝓜 ≤ g) (hc' : 1 ≤ c')
    (hCount : 100 * Fintype.card B * ((𝓜.W.natDegree + 1) * g ^ s) * (2000 * g * s ^ 3) ^ s < 2 ^ c') {l A : ℕ}
    (𝒜 : AuxiliaryModel γ Φ B s A)
    (hA : IsAuxiliaryModel 𝓜 l (4 * c') (2 ^ l * s * (l + 4 * c') + 4 * c') (27 * g * s ^ 2 * (4 * c')) 𝒜) (κ : γ → ℤ)
    (hκ : 𝓜.IsGradeExposed κ) (p : ℕ) [Fact p.Prime] (hp : 2 * 2 ^ l ≤ p) (hAMem : A < p) :
    ∃ (Q₀ : CoordPolynomial (PrimeCoordinates.PrimeFieldClosure p) fun _ : Fin s => 2 ^ l + 1)
      (R : PrimeClassIndex B s A → CoordPolynomial (PrimeCoordinates.PrimeFieldClosure p) fun _ : (Φ ⊕ Unit ⊕ Fin s) ⊕ Option (Fin s) => 2 ^ l + 1),
      Q₀ ≠ 0 ∧ Q₀ ∈ weightAtMost p _ _ 1 (4 * (2 ^ l * s * (l + 4 * c') + 4 * c') : ℕ) ∧
      ∀ f, R f ∈ weightAtMost p _ _ 1 (27 * g * s ^ 2 * (4 * c') + 4 * (2 ^ l * s * (l + 4 * c') + 4 * c') : ℕ) ∧
        R f ∈ weightAtMost p _ _ (Sum.elim 0 1) (4 * (2 ^ l * s * (l + 4 * c') + 4 * c') : ℕ) ∧
        𝒜.CoordDual κ p (2 ^ l + 1) f Q₀ (R f) := by
  obtain ⟨𝒜', _, M, hfr, hRoot5, hNormMul, hχ⟩ := exists_witt_chart_representation 𝓜 hg κ hκ
  have : DecidableEq B := Classical.decEq B
  obtain ⟨Q, hQNonneg, hDegBound2, hQSpec22⟩ := hLAuxiliary2 p ℤ 𝒜' Φ B s g 𝓜.W.natDegree l c' M (Int.castRingHom _) hs hp
    hCount
  have hpPow : (0 : ℝ) < (p : ℝ) ^ 2 ^ l := pow_pos (Nat.cast_pos.2 (Fact.out : p.Prime).pos) _
  have key : ∀ f : PrimeClassIndex B s A, ∃ R : CoordPolynomial (PrimeCoordinates.PrimeFieldClosure p) fun _ : (Φ ⊕ Unit ⊕ Fin s) ⊕ Option (Fin s) => 2 ^ l + 1,
      R ∈ weightAtMost p _ _ 1 (27 * g * s ^ 2 * (4 * c') + 4 * (2 ^ l * s * (l + 4 * c') + 4 * c') : ℕ) ∧
      R ∈ weightAtMost p _ _ (Sum.elim 0 1) (4 * (2 ^ l * s * (l + 4 * c') + 4 * c') : ℕ) ∧
      𝒜.CoordDual κ p (2 ^ l + 1) f Q R := by
    intro f
    have hlocal : M.HasWeightedReduction p (PrimeCoordinates.PrimeFieldClosure p) (Int.castRingHom _) l (2 ^ l)
        (27 * g * s ^ 2 * (4 * c') * p ^ 2 ^ l) (4 * (2 ^ l * s * (l + 4 * c') + 4 * c') * p ^ 2 ^ l) Q f.1 f.exponent17
        f.firstErrorBound (f.scalingExponent l (4 * c') (2 ^ l * s * (l + 4 * c') + 4 * c') * p ^ 2 ^ l) := by
      by_cases hk : f.2.1 = 0
      · have hConstEq : f.firstErrorBound = 0 := by simp [PrimeClassIndex.firstErrorBound, hk]
        by_cases he : f.exponent17 = 0
        · have hN : f.scalingExponent l (4 * c')    (2 ^ l * s * (l + 4 * c') + 4 * c') = 0 := by
            simp [PrimeClassIndex.scalingExponent, hk,      he]
          rw [hConstEq, hN, zero_mul, he]
          exact (hQSpec22 f.1).1
        · have hN : f.scalingExponent l (4 * c')    (2 ^ l * s * (l + 4 * c') + 4 * c') =
              min (l + 4 * c' + ∑ i,        (f.exponent17 i).natAbs) (2 ^ l * s * (l + 4 * c') + 4 * c') := by
            simp [PrimeClassIndex.scalingExponent, hk,      he]
          rw [hConstEq, hN]
          refine (hQSpec22 f.1).2.1 f.exponent17 ?_
          obtain ⟨i, hi⟩ := Function.ne_iff.1 he
          refine ⟨i, fun hdvd => hi (Int.eq_zero_of_abs_lt_dvd hdvd ?_)⟩
          have hb := (f.2.2 i).2
          have hA' : (A : ℤ) < p := by      exact_mod_cast hAMem
          rw [abs_lt]
          simp only [PrimeClassIndex.exponent17]
          constructor <;> linarith [hb.1,   hb.2]
      · have hConstEq : f.firstErrorBound = 1 := by simp [PrimeClassIndex.firstErrorBound, hk]
        have hN : f.scalingExponent l (4 * c') (2   ^ l * s * (l + 4 * c') + 4 * c') = 2 ^ l * s * (l + 4 * c') + 4 * c' := by
          simp [PrimeClassIndex.scalingExponent, hk]
        rw [hConstEq, hN]
        exact (hQSpec22 f.1).2.2 f.exponent17
    obtain ⟨R, h1, h2, h3⟩ := transfer_chart_witt_polynomial 𝓜 𝒜 hA κ hκ p M hfr hRoot5 hNormMul (hχ p (2 ^ l + 1)) Q f _ hlocal
    refine ⟨R, ?_, ?_, h3⟩
    · convert h1 using 2
      rw [eq_div_iff hpPow.ne']
      push_cast
      ring
    · convert h2 using 2
      rw [eq_div_iff hpPow.ne']
      push_cast
      ring
  choose R hR using key
  refine ⟨Q, R, hQNonneg, ?_, hR⟩
  refine mem_weightAtMost_iff.2 fun e he => (mem_weightAtMost_iff.1 hDegBound2 e he).trans (Nat.cast_le.2 ?_)
  have h1 : s * (l + 4 * c' + 1) ≤ 2 * (s * (l + 4 * c')) := by nlinarith
  have h2 : s * (l + 4 * c') ≤ 2 ^ l * s * (l + 4 * c') := by
    rw [mul_assoc]
    exact Nat.le_mul_of_pos_left _ (by positivity)
  linarith

end ArithmeticCore.UniformSelection.Height4.Applications6
