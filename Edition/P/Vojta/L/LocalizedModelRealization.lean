/- Reading edition
Constructs a compatible chart by specializing parameters, inverting the denominator and
adjoining a polynomial root, with uniform degree bounds for the resulting multiplication
table.
-/

module
public import P.Vojta.A.AuxiliaryTowerAndPlaceBoundFramework

@[expose] public section

noncomputable section
namespace ArithmeticCore.V.AuxiliaryTower
open MvPolynomial ArithmeticCore.V
open ArithmeticCore.UniformSelection.Core (ImportedModel)
open ArithmeticCore.UniformSelection.Approximation3 (ChartTree)

namespace RootModel

variable {γ Φ B : Type} {s : ℕ} {Λ : Type} [CommRing Λ] (c : γ → Λ)

def specializeParams3 {ι : Type} : MvPolynomial (γ ⊕ ι) ℤ →+* MvPolynomial ι Λ :=
  eval₂Hom (Int.castRingHom _) (Sum.elim (fun g => C (c g)) X)

theorem eval_params_vars_eq_eval_specialize {ι A : Type} [CommRing A] (f : Λ →+* A) (x : ι → A) (φ : MvPolynomial (γ ⊕ ι) ℤ) :
    evaluationHom2 (f ∘ c) x φ = eval₂ f x (specializeParams3 c φ) := by
  have h : evaluationHom2 (f ∘ c) x = (eval₂Hom f x).comp (specializeParams3 c) := by
    apply MvPolynomial.ringHom_ext
    · intro r
      exact RingHom.congr_fun (RingHom.ext_int ((evaluationHom2 (f ∘ c) x).comp C)
        (((eval₂Hom f x).comp (specializeParams3 c)).comp C)) r
    · rintro (g | i) <;> simp [evaluationHom2, specializeParams3]
  exact RingHom.congr_fun h φ

theorem specialize_pderiv {ι : Type} (o : ι) (φ : MvPolynomial (γ ⊕ ι) ℤ) :
    specializeParams3 c (pderiv (Sum.inr o) φ) = pderiv o (specializeParams3 c φ) := by
  classical
  induction φ using MvPolynomial.induction_on with
  | C a => simp [specializeParams3, pderiv_C]
  | add p q hp hq => simp only [map_add, hp, hq]
  | mul_X p n hp =>
    have hX : specializeParams3 c (pderiv (Sum.inr o) (X n)) = pderiv o (specializeParams3 c (X n)) := by
      rcases n with g | j
      · simp [specializeParams3, pderiv_X, Pi.single_apply]
      · by_cases h : j = o
        · subst h; simp [specializeParams3, pderiv_X]
        · simp [specializeParams3, pderiv_X, Pi.single_apply, h]
    simp only [pderiv_mul, map_add, map_mul, hp, hX]

theorem total_degree_specialize_le {ι : Type} (φ : MvPolynomial (γ ⊕ ι) ℤ) :
    (specializeParams3 c φ).totalDegree ≤ φ.totalDegree := by
  classical
  conv_lhs => rw [φ.as_sum]
  rw [map_sum]
  refine (totalDegree_finsetSum _ _).trans (Finset.sup_le fun d hd => ?_)
  refine le_trans ?_ (le_totalDegree hd)
  rw [monomial_eq, map_mul, Finsupp.prod, map_prod]
  refine (totalDegree_mul _ _).trans ?_
  have hC : (specializeParams3 c (C (φ.coeff d) : MvPolynomial (γ ⊕ ι) ℤ)).totalDegree = 0 := by
    rw [specializeParams3, coe_eval₂Hom, eval₂_C, eq_intCast, ← map_intCast (C : Λ →+* MvPolynomial ι Λ), totalDegree_C]
  rw [hC, zero_add]
  refine (totalDegree_finsetProd _ _).trans ?_
  refine Finset.sum_le_sum fun i _ => ?_
  rw [map_pow]
  refine (totalDegree_pow _ _).trans ?_
  have hX : (specializeParams3 c (X i : MvPolynomial (γ ⊕ ι) ℤ)).totalDegree ≤ 1 := by
    rcases i with g | j
    · simp [specializeParams3]
    · simpa [specializeParams3, X] using totalDegree_monomial_le (Finsupp.single j 1) (1 : Λ)
  calc d i * _ ≤ d i * 1 := Nat.mul_le_mul_left _ hX
    _ = d i := mul_one _

theorem vanishes_on_ideal_comp2 {A : Type} [CommRing A] (k : Λ →+* A) {I : Ideal (MvPolynomial γ ℤ)}
    (hc : VanishesOnIdeal I c) : VanishesOnIdeal I (k ∘ c) := by
  intro g hg
  have h : aeval (k ∘ c) g = k (aeval c g) := by
    rw [aeval_def, aeval_def, eval₂_comp_left]
    congr 1
    exact RingHom.ext_int _ _
  rw [h, hc g hg, map_zero]

variable (𝓜 : ImportedModel γ s Φ B)

def den : MvPolynomial (Fin s) Λ := specializeParams3 c 𝓜.dl

abbrev Loc : Type := Localization.Away (den c 𝓜)

def specializeToLocalization : MvPolynomial (γ ⊕ Fin s) ℤ →+* Loc c 𝓜 := (algebraMap (MvPolynomial (Fin s) Λ) (Loc c 𝓜)).comp (specializeParams3 c)

def localizedPolynomial : Polynomial (Loc c 𝓜) := 𝓜.W.map (specializeToLocalization c 𝓜)

abbrev LocalizedRootAlgebra : Type := AdjoinRoot (localizedPolynomial c 𝓜)

def joinAt : MvPolynomial (γ ⊕ Fin s) ℤ →+* LocalizedRootAlgebra c 𝓜 := (AdjoinRoot.of _).comp (specializeToLocalization c 𝓜)

def baseVariable (i : Fin s) : LocalizedRootAlgebra c 𝓜 := AdjoinRoot.of _ (algebraMap (MvPolynomial (Fin s) Λ) (Loc c 𝓜) (X i))

def doubleLowerThreshold : LocalizedRootAlgebra c 𝓜 := AdjoinRoot.root _

theorem denominator_is_unit : IsUnit (joinAt c 𝓜 𝓜.dl) :=
  (IsLocalization.Away.algebraMap_isUnit (den c 𝓜)).map (AdjoinRoot.of _)

def denominatorInverse : LocalizedRootAlgebra c 𝓜 := ↑(denominator_is_unit c 𝓜).unit⁻¹

def gen (f : Φ) : LocalizedRootAlgebra c 𝓜 := denominatorInverse c 𝓜 * (𝓜.el f).eval₂ (joinAt c 𝓜) (doubleLowerThreshold c 𝓜)

theorem algebra_map_eq_adjoin_root_const (a : Λ) :
    algebraMap Λ (LocalizedRootAlgebra c 𝓜) a = AdjoinRoot.of _ (algebraMap (MvPolynomial (Fin s) Λ) (Loc c 𝓜) (C a)) := by
  rw [AdjoinRoot.algebraMap_eq', RingHom.comp_apply,
    IsScalarTower.algebraMap_apply Λ (MvPolynomial (Fin s) Λ) (Loc c 𝓜), MvPolynomial.algebraMap_eq]

theorem eval_params_vars_eq_join : evaluationHom2 (algebraMap Λ (LocalizedRootAlgebra c 𝓜) ∘ c) (baseVariable c 𝓜) = joinAt c 𝓜 := by
  apply MvPolynomial.ringHom_ext
  · intro r
    exact RingHom.congr_fun (RingHom.ext_int ((evaluationHom2 (algebraMap Λ (LocalizedRootAlgebra c 𝓜) ∘ c) (baseVariable c 𝓜)).comp C)
      ((joinAt c 𝓜).comp C)) r
  · rintro (g | i)
    · simp [evaluationHom2, joinAt, specializeToLocalization, specializeParams3, algebra_map_eq_adjoin_root_const]
    · simp [evaluationHom2, joinAt, specializeToLocalization, specializeParams3, baseVariable]

theorem aeval_specialize {ι A : Type} [CommRing A] [Algebra Λ A] (x : ι → A) (φ : MvPolynomial (γ ⊕ ι) ℤ) :
    aeval x (specializeParams3 c φ) = evaluationHom2 (algebraMap Λ A ∘ c) x φ := by
  rw [aeval_def, eval_params_vars_eq_eval_specialize]

theorem aeval_specialize_base_variables (φ : MvPolynomial (γ ⊕ Fin s) ℤ) :
    aeval (baseVariable c 𝓜) (specializeParams3 c φ) = joinAt c 𝓜 φ := by
  rw [aeval_specialize, eval_params_vars_eq_join]

theorem defining_poly_eval_root_eq_zero : 𝓜.W.eval₂ (joinAt c 𝓜) (doubleLowerThreshold c 𝓜) = 0 := by
  rw [joinAt, ← Polynomial.eval₂_map]
  exact AdjoinRoot.eval₂_root _

theorem denominator_mul_gen (f : Φ) :
    joinAt c 𝓜 𝓜.dl * gen c 𝓜 f = (𝓜.el f).eval₂ (joinAt c 𝓜) (doubleLowerThreshold c 𝓜) := by
  rw [gen, denominatorInverse, ← mul_assoc, IsUnit.mul_val_inv, one_mul]

theorem published_result {I : Ideal (MvPolynomial γ ℤ)} (hModelRel : ModelRelationsHold 𝓜 I) (hc : VanishesOnIdeal I c) :
    IsUnit (evalCoeffPoly (algebraMap Λ (LocalizedRootAlgebra c 𝓜) ∘ c) (baseVariable c 𝓜) (doubleLowerThreshold c 𝓜) (Polynomial.derivative 𝓜.W)) ∧
    (∀ f, gen c 𝓜 f * gen c 𝓜 (𝓜.inv f) = 1) ∧ (∀ i, gen c 𝓜 (𝓜.fr 𝓜.root i) = baseVariable c 𝓜 i) ∧
    gen c 𝓜 (𝓜.twistedBlock 𝓜.root) = ∏ i, baseVariable c 𝓜 i ∧
    ∀ β ≠ 𝓜.root, evaluationHom2 (algebraMap Λ (LocalizedRootAlgebra c 𝓜) ∘ c) (𝓜.arg (gen c 𝓜) β) (𝓜.P β) = 0 ∧
      gen c 𝓜 (𝓜.u β) *
        evaluationHom2 (algebraMap Λ (LocalizedRootAlgebra c 𝓜) ∘ c) (𝓜.arg (gen c 𝓜) β) (pderiv (.inr none) (𝓜.P β)) = 1 ∧
      gen c 𝓜 (𝓜.u' β) * evaluationHom2 (algebraMap Λ (LocalizedRootAlgebra c 𝓜) ∘ c) (𝓜.arg (gen c 𝓜) β)
        (pderiv (.inr (some (𝓜.pos β))) (𝓜.P β)) = 1 ∧
      gen c 𝓜 (𝓜.twistedBlock β) * gen c 𝓜 (𝓜.fr (𝓜.par β) (𝓜.pos β)) * gen c 𝓜 (𝓜.u' β) =
        -(gen c 𝓜 (𝓜.twistedBlock (𝓜.par β)) * gen c 𝓜 (𝓜.fr β (𝓜.pos β)) * gen c 𝓜 (𝓜.u β)) :=
  hModelRel (LocalizedRootAlgebra c 𝓜) (algebraMap Λ (LocalizedRootAlgebra c 𝓜) ∘ c) (baseVariable c 𝓜) (doubleLowerThreshold c 𝓜) (gen c 𝓜)
    (vanishes_on_ideal_comp2 c _ hc) (by rw [eval_params_vars_eq_join]; exact denominator_is_unit c 𝓜)
    (by rw [evalCoeffPoly, eval_params_vars_eq_join]; exact defining_poly_eval_root_eq_zero c 𝓜)
    (fun f => by rw [evalCoeffPoly, eval_params_vars_eq_join]; exact denominator_mul_gen c 𝓜 f)

def elementPowerRemainder (f : Φ) (a : ℕ) : Polynomial (MvPolynomial (γ ⊕ Fin s) ℤ) :=
  (𝓜.el f * Polynomial.X ^ a) %ₘ 𝓜.W

def modelDegreeBound2 [Fintype Φ] [Fintype B] : ℕ :=
  (∑ β, (𝓜.P β).totalDegree) + 𝓜.dl.totalDegree +
    (∑ f, ∑ a : Fin (𝓜.W.natDegree + 1), ∑ b : Fin (𝓜.W.natDegree + 1),
      ((elementPowerRemainder 𝓜 f a).coeff b).totalDegree) + 1

theorem nat_term_le_sum {ι : Type} [Fintype ι] (h : ι → ℕ) (i : ι) : h i ≤ ∑ j, h j :=
  Finset.single_le_sum (fun _ _ => Nat.zero_le _) (Finset.mem_univ i)

theorem den_mul_gen_mul_root_pow_eq_remainder_sum (f : Φ) (a : ℕ) :
    joinAt c 𝓜 𝓜.dl * gen c 𝓜 f * doubleLowerThreshold c 𝓜 ^ a = ∑ b : Fin (𝓜.W.natDegree + 1),
      joinAt c 𝓜 ((elementPowerRemainder 𝓜 f a).coeff b) * doubleLowerThreshold c 𝓜 ^ (b : ℕ) := by
  have hm := 𝓜.monic.1
  have key : (𝓜.el f * Polynomial.X ^ a).eval₂ (joinAt c 𝓜) (doubleLowerThreshold c 𝓜) =
      (elementPowerRemainder 𝓜 f a).eval₂ (joinAt c 𝓜) (doubleLowerThreshold c 𝓜) := by
    conv_lhs => rw [← Polynomial.modByMonic_add_div (𝓜.el f * Polynomial.X ^ a) 𝓜.W]
    rw [Polynomial.eval₂_add, Polynomial.eval₂_mul, defining_poly_eval_root_eq_zero, zero_mul, add_zero]
    rfl
  have h1 : (𝓜.el f).eval₂ (joinAt c 𝓜) (doubleLowerThreshold c 𝓜) * doubleLowerThreshold c 𝓜 ^ a =
      (𝓜.el f * Polynomial.X ^ a).eval₂ (joinAt c 𝓜) (doubleLowerThreshold c 𝓜) := by
    rw [Polynomial.eval₂_mul, Polynomial.eval₂_X_pow]
  have hdeg : (elementPowerRemainder 𝓜 f a).natDegree < 𝓜.W.natDegree + 1 :=
    Nat.lt_succ_of_le (Polynomial.natDegree_modByMonic_le _ hm)
  rw [denominator_mul_gen, h1, key, Polynomial.eval₂_eq_sum_range' (joinAt c 𝓜) hdeg, Finset.sum_range]

section Fintype
variable [Fintype Φ] [Fintype B] {I : Ideal (MvPolynomial γ ℤ)} (hModelRel : ModelRelationsHold 𝓜 I) (hc : VanishesOnIdeal I c)
include hModelRel hc

theorem hJacRoot : gen c 𝓜 (𝓜.twistedBlock 𝓜.root) * ∏ i, gen c 𝓜 (𝓜.inv (𝓜.fr 𝓜.root i)) = 1 := by
  obtain ⟨-, hinv, hRoot5, hph, -⟩ := published_result c 𝓜 hModelRel hc
  rw [hph, ← Finset.prod_mul_distrib]
  refine Finset.prod_eq_one fun i _ => ?_
  rw [← hRoot5 i, hinv]

theorem jacStep (β : B) (hβ : β ≠ 𝓜.root) :
    gen c 𝓜 (𝓜.twistedBlock β) * (∏ i, gen c 𝓜 (𝓜.inv (𝓜.fr β i))) * gen c 𝓜 (𝓜.u' β) =
      -(gen c 𝓜 (𝓜.twistedBlock (𝓜.par β)) * (∏ i, gen c 𝓜 (𝓜.inv (𝓜.fr (𝓜.par β) i))) * gen c 𝓜 (𝓜.u β)) := by
  obtain ⟨-, hinv, -, -, hst⟩ := published_result c 𝓜 hModelRel hc
  obtain ⟨-, -, -, h⟩ := hst β hβ
  have e1 := (Finset.mul_prod_erase Finset.univ (fun i => gen c 𝓜 (𝓜.inv (𝓜.fr β i)))
    (Finset.mem_univ (𝓜.pos β))).symm
  have e2 : ∏ i, gen c 𝓜 (𝓜.inv (𝓜.fr (𝓜.par β) i)) = gen c 𝓜 (𝓜.inv (𝓜.fr (𝓜.par β) (𝓜.pos β))) *
      ∏ i ∈ Finset.univ.erase (𝓜.pos β), gen c 𝓜 (𝓜.inv (𝓜.fr β i)) := by
    rw [← Finset.mul_prod_erase Finset.univ _ (Finset.mem_univ (𝓜.pos β))]
    congr 1
    refine Finset.prod_congr rfl fun i hi => ?_
    rw [(𝓜.step β hβ).2 i (Finset.ne_of_mem_erase hi)]
  rw [e1, e2]
  linear_combination (gen c 𝓜 (𝓜.inv (𝓜.fr (𝓜.par β) (𝓜.pos β))) * gen c 𝓜 (𝓜.inv (𝓜.fr β (𝓜.pos β))) *
      ∏ i ∈ Finset.univ.erase (𝓜.pos β), gen c 𝓜 (𝓜.inv (𝓜.fr β i))) * h -
    (gen c 𝓜 (𝓜.twistedBlock β) * gen c 𝓜 (𝓜.inv (𝓜.fr β (𝓜.pos β))) *
      (∏ i ∈ Finset.univ.erase (𝓜.pos β), gen c 𝓜 (𝓜.inv (𝓜.fr β i))) * gen c 𝓜 (𝓜.u' β)) *
      hinv (𝓜.fr (𝓜.par β) (𝓜.pos β)) -
    (gen c 𝓜 (𝓜.twistedBlock (𝓜.par β)) * gen c 𝓜 (𝓜.inv (𝓜.fr (𝓜.par β) (𝓜.pos β))) *
      (∏ i ∈ Finset.univ.erase (𝓜.pos β), gen c 𝓜 (𝓜.inv (𝓜.fr β i))) * gen c 𝓜 (𝓜.u β)) *
      hinv (𝓜.fr β (𝓜.pos β))

theorem aeval_specialize_root_frame (φ : MvPolynomial (γ ⊕ Fin s) ℤ) :
    aeval (fun i => gen c 𝓜 (𝓜.fr 𝓜.root i)) (specializeParams3 c φ) = joinAt c 𝓜 φ := by
  have h : (fun i => gen c 𝓜 (𝓜.fr 𝓜.root i)) = baseVariable c 𝓜 := funext (published_result c 𝓜 hModelRel hc).2.2.1
  rw [h, aeval_specialize_base_variables]

theorem rel (β : B) (hβ : β ≠ 𝓜.root) :
    aeval (fun o : Option (Fin s) => gen c 𝓜 (o.elim (𝓜.fr (𝓜.par β) (𝓜.pos β)) (𝓜.fr β)))
        (specializeParams3 c (𝓜.P β)) = 0 ∧
      gen c 𝓜 (𝓜.u β) * aeval (fun o : Option (Fin s) => gen c 𝓜 (o.elim (𝓜.fr (𝓜.par β) (𝓜.pos β)) (𝓜.fr β)))
        (pderiv none (specializeParams3 c (𝓜.P β))) = 1 ∧
      gen c 𝓜 (𝓜.u' β) * aeval (fun o : Option (Fin s) => gen c 𝓜 (o.elim (𝓜.fr (𝓜.par β) (𝓜.pos β)) (𝓜.fr β)))
        (pderiv (some (𝓜.pos β)) (specializeParams3 c (𝓜.P β))) = 1 := by
  have hRatioBound2 : (fun o : Option (Fin s) => gen c 𝓜 (o.elim (𝓜.fr (𝓜.par β) (𝓜.pos β)) (𝓜.fr β))) =
      𝓜.arg (gen c 𝓜) β := by
    funext o; cases o <;> rfl
  obtain ⟨h0, h1, h2, -⟩ := (published_result c 𝓜 hModelRel hc).2.2.2.2 β hβ
  rw [hRatioBound2, ← specialize_pderiv, ← specialize_pderiv, aeval_specialize, aeval_specialize, aeval_specialize]
  exact ⟨h0, h1, h2⟩

theorem exists_bounded_representation_mul_pow (x : Φ) (a : Fin (𝓜.W.natDegree + 1)) :
    ∃ μ : Fin (𝓜.W.natDegree + 1) → MvPolynomial (Fin s) Λ, (∀ b, (μ b).totalDegree ≤ modelDegreeBound2 𝓜) ∧
      aeval (fun i => gen c 𝓜 (𝓜.fr 𝓜.root i)) (den c 𝓜) * gen c 𝓜 x * doubleLowerThreshold c 𝓜 ^ (a : ℕ) =
        ∑ b, aeval (fun i => gen c 𝓜 (𝓜.fr 𝓜.root i)) (μ b) * doubleLowerThreshold c 𝓜 ^ (b : ℕ) := by
  refine ⟨fun b => specializeParams3 c ((elementPowerRemainder 𝓜 x a).coeff b), fun b => ?_, ?_⟩
  · have h1 := total_degree_specialize_le c ((elementPowerRemainder 𝓜 x a).coeff b)
    have h2 : ((elementPowerRemainder 𝓜 x a).coeff b).totalDegree ≤ ∑ f, ∑ a : Fin (𝓜.W.natDegree + 1),
        ∑ b : Fin (𝓜.W.natDegree + 1), ((elementPowerRemainder 𝓜 f a).coeff b).totalDegree :=
      (nat_term_le_sum (fun b : Fin _ => ((elementPowerRemainder 𝓜 x a).coeff b).totalDegree) b).trans
        ((nat_term_le_sum (fun a : Fin _ => ∑ b : Fin _, ((elementPowerRemainder 𝓜 x a).coeff b).totalDegree) a).trans
          (nat_term_le_sum (fun f => ∑ a : Fin _, ∑ b : Fin _, ((elementPowerRemainder 𝓜 f a).coeff b).totalDegree) x))
    dsimp only
    unfold modelDegreeBound2
    omega
  · simp only [den, aeval_specialize_root_frame c 𝓜 hModelRel hc]
    exact den_mul_gen_mul_root_pow_eq_remainder_sum c 𝓜 x a

def realizedModel : ChartTree Λ (LocalizedRootAlgebra c 𝓜) s (modelDegreeBound2 𝓜) 𝓜.W.natDegree Φ B where
  gen := gen c 𝓜
  fr := 𝓜.fr
  fr' β i := 𝓜.inv (𝓜.fr β i)
  inv β i := (published_result c 𝓜 hModelRel hc).2.1 _
  root := 𝓜.root
  par := 𝓜.par
  rk := 𝓜.rk
  pos := 𝓜.pos
  rank_le_s := 𝓜.rank_le_s
  base_eq := 𝓜.base_eq
  step := 𝓜.step
  P β := specializeParams3 c (𝓜.P β)
  u := 𝓜.u
  u' := 𝓜.u'
  deg β := by
    have h1 := total_degree_specialize_le c (𝓜.P β)
    have h2 : (𝓜.P β).totalDegree ≤ ∑ β, (𝓜.P β).totalDegree := nat_term_le_sum (fun β => (𝓜.P β).totalDegree) β
    unfold modelDegreeBound2
    omega
  rel := rel c 𝓜 hModelRel hc
  jac β := gen c 𝓜 (𝓜.twistedBlock β) * ∏ i, gen c 𝓜 (𝓜.inv (𝓜.fr β i))
  hJacRoot := hJacRoot c 𝓜 hModelRel hc
  jacStep := jacStep c 𝓜 hModelRel hc
  δ := den c 𝓜
  ω a := doubleLowerThreshold c 𝓜 ^ (a : ℕ)
  atZero := pow_zero _
  bounds8 := by
    refine ⟨?_, ?_⟩
    · show IsUnit (aeval (fun i => gen c 𝓜 (𝓜.fr 𝓜.root i)) (specializeParams3 c 𝓜.dl))
      rw [aeval_specialize_root_frame c 𝓜 hModelRel hc]
      exact denominator_is_unit c 𝓜
    · have := total_degree_specialize_le c 𝓜.dl
      show (specializeParams3 c 𝓜.dl).totalDegree ≤ modelDegreeBound2 𝓜
      unfold modelDegreeBound2
      omega
  table := exists_bounded_representation_mul_pow c 𝓜 hModelRel hc

theorem realized_model_compatible : IsCompatibleChart 𝓜 c (realizedModel c 𝓜 hModelRel hc) := by
  obtain ⟨-, hinv, -⟩ := published_result c 𝓜 hModelRel hc
  refine ⟨rfl, rfl, fun β => ?_, ?_⟩
  · show (gen c 𝓜 (𝓜.twistedBlock β) * ∏ i, gen c 𝓜 (𝓜.inv (𝓜.fr β i))) * ∏ i, gen c 𝓜 (𝓜.fr β i) =
      gen c 𝓜 (𝓜.twistedBlock β)
    rw [mul_assoc, ← Finset.prod_mul_distrib,
      Finset.prod_eq_one (fun i _ => by rw [mul_comm]; exact hinv _), mul_one]
  · intro S _ τ T Θ v hu hW hWitness
    have hChiNeZero : ∀ φ, eval₂Hom τ T (specializeParams3 c φ) = evaluationHom2 (τ ∘ c) T φ := fun φ => (eval_params_vars_eq_eval_specialize c τ T φ).symm
    have hu0 : IsUnit (eval₂Hom τ T (den c 𝓜)) := by rw [den, hChiNeZero]; exact hu
    obtain ⟨sigmaL, hLBound2, hL2⟩ : ∃ sigmaL : Loc c 𝓜 →+* S, sigmaL.comp (specializeToLocalization c 𝓜) = evaluationHom2 (τ ∘ c) T ∧
        ∀ a, sigmaL (algebraMap (MvPolynomial (Fin s) Λ) (Loc c 𝓜) (C a)) = τ a :=
      ⟨IsLocalization.Away.lift (den c 𝓜) hu0,
        RingHom.ext fun φ => by rw [RingHom.comp_apply, specializeToLocalization, RingHom.comp_apply, IsLocalization.Away.lift_eq, hChiNeZero],
        fun a => by rw [IsLocalization.Away.lift_eq]; exact eval₂_C _ _ _⟩
    have hW' : (localizedPolynomial c 𝓜).eval₂ sigmaL Θ = 0 := by
      rw [localizedPolynomial, Polynomial.eval₂_map, hLBound2]
      exact hW
    obtain ⟨χ, hGood2, hθ, halg⟩ : ∃ χ : LocalizedRootAlgebra c 𝓜 →+* S, χ.comp (joinAt c 𝓜) = evaluationHom2 (τ ∘ c) T ∧
        χ (doubleLowerThreshold c 𝓜) = Θ ∧ ∀ a, χ (algebraMap Λ (LocalizedRootAlgebra c 𝓜) a) = τ a :=
      ⟨AdjoinRoot.lift sigmaL Θ hW',
        RingHom.ext fun φ => by rw [RingHom.comp_apply, joinAt, RingHom.comp_apply, AdjoinRoot.lift_of, ← hLBound2]; rfl,
        AdjoinRoot.lift_root hW',
        fun a => by rw [algebra_map_eq_adjoin_root_const, AdjoinRoot.lift_of, hL2]⟩
    refine ⟨χ, halg, fun f => ?_⟩
    have h1 : χ (joinAt c 𝓜 𝓜.dl) * χ (denominatorInverse c 𝓜) = 1 := by
      rw [← map_mul, denominatorInverse, IsUnit.mul_val_inv, map_one]
    have h2 : χ ((𝓜.el f).eval₂ (joinAt c 𝓜) (doubleLowerThreshold c 𝓜)) = evaluationHom2 (τ ∘ c) T 𝓜.dl * v f := by
      rw [Polynomial.hom_eval₂, hθ, hGood2]
      exact (hWitness f).symm
    have h3 : χ (joinAt c 𝓜 𝓜.dl) = evaluationHom2 (τ ∘ c) T 𝓜.dl := by rw [← hGood2]; rfl
    show χ (gen c 𝓜 f) = v f
    rw [gen, map_mul, h2, ← h3, ← mul_assoc, mul_comm (χ (denominatorInverse c 𝓜)), h1, one_mul]

end Fintype
end RootModel

theorem model_realization : modelRealizationStatement := by
  intro γ Φ B _ _ s 𝓜
  refine ⟨RootModel.modelDegreeBound2 𝓜, 𝓜.W.natDegree, fun I hModelRel Λ _ c hc => ?_⟩
  exact ⟨RootModel.LocalizedRootAlgebra c 𝓜, inferInstance, inferInstance, RootModel.realizedModel c 𝓜 hModelRel hc,
    RootModel.realized_model_compatible c 𝓜 hModelRel hc⟩

end ArithmeticCore.V.AuxiliaryTower
