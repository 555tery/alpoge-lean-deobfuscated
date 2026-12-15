/- Reading edition
Reindexes extended Witt coordinates into relation and polynomial variables, using weight
preservation to establish a bounded relation-space membership statement.
-/

module
public import P.Roth.A.AuxiliaryVariableSubstitution

@[expose] public section

noncomputable section
namespace ArithmeticCore.Roth2
open AuxiliaryTheory AuxiliaryTheory.CoordinateModels.WittPolynomials MvPolynomial

def graphRelationCoord (R : ℕ) {n : ℕ} (v : CoordIndex fun _ : Option (Fin 3) => n) : CoordIndex fun _ : FactorRelationIdx R => n :=
  ⟨(Sum.inl 0, v.1.2), v.2⟩

def extendedFactorCoord (R : ℕ) {n : ℕ} (v : CoordIndex fun _ : Option (Fin 3) => n) : CoordIndex fun _ : FactorSystemVar R => n :=
  ⟨(Option.elim v.1.1 (baseCoordIndex R 0) (baseCoordIndex R), v.1.2), v.2⟩

private theorem index_weight_map_domain_of_preserves_weight {p : ℕ} [Fact p.Prime] {ι ι' : Type} {dep : ι →
    ℕ} {depPrime : ι' → ℕ} (ω : ι → ℝ) (ω' : ι' → ℝ)
    (f : CoordIndex dep → CoordIndex depPrime) (a : WittMultiIndex dep)
    (hf : ∀ v ∈ a.support, ω' (f v).1.1 * coordWeight p (f v) = ω v.1.1 * coordWeight p v) :
    indexWeight p ω' (Finsupp.mapDomain f a) = indexWeight p ω a := by
  simp only [indexWeight, Finsupp.weight_apply]
  refine (Finsupp.sum_mapDomain_index
    (h := fun (i : {v : ι' × ℕ // v.2 < depPrime v.1}) (c : ℕ) => c • (ω' i.1.1 * coordWeight p (dep := depPrime) i))
    (fun _ => zero_smul ℕ _) (fun _ _ _ => add_smul _ _ _)).trans ?_
  exact Finsupp.sum_congr fun v hWitness => by rw [hf v hWitness]

private theorem indexWeight_filter_none {p : ℕ} [Fact p.Prime] {n : ℕ} (a : WittMultiIndex fun _ : Option (Fin 3) => n) :
    indexWeight p auxOnlyWeight (a.filter fun v => v.1.1 = none) = indexWeight p auxOnlyWeight a := by
  classical
  conv_rhs => rw [← Finsupp.filter_add_filter_not a (fun v => v.1.1 = none)]
  rw [multiIndexWeight_add]
  suffices h : indexWeight p auxOnlyWeight (a.filter fun v => ¬ v.1.1 = none) = 0 by rw [h, add_zero]
  simp only [indexWeight, Finsupp.weight_apply, Finsupp.sum]
  refine Finset.sum_eq_zero fun v hWitness => ?_
  rw [Finsupp.support_filter, Finset.mem_filter] at hWitness
  have h0 : auxOnlyWeight v.1.1 = 0 := by simp [auxOnlyWeight, hWitness.2]
  rw [h0, zero_mul, smul_zero]

theorem graph_substitution_mem_relation_mul : SubstitutionMemRelation := by
  classical
  intro p _ n d k R F Q E hd _ hExpPow2 hQ
  obtain ⟨hE, hg⟩ := Submodule.mem_inf.1 hQ
  have hd' : (1 : ℝ) ≤ d := by exact_mod_cast hd
  have hMain : ∀ l, auxOnlyWeight l ≤ degreeWeights d l := fun l => by
    unfold auxOnlyWeight degreeWeights; split_ifs <;> linarith
  have hw1 : ∀ l, (1 : Option (Fin 3) → ℝ) l ≤ degreeWeights d l := fun l => by
    unfold degreeWeights; split_ifs <;> simp [hd']
  have hw0 : ∀ l, 0 ≤ degreeWeights d l := fun l => by
    unfold degreeWeights; split_ifs <;> linarith
  rw [Q.as_sum, map_sum]
  refine Submodule.sum_mem _ fun a ha => ?_
  have hOff2 : monomial a (Q.coeff a) = Q.coeff a • monomial a (1 : PrimeCoordinates.PrimeFieldClosure p) := by
    rw [smul_monomial, smul_eq_mul, mul_one]
  rw [hOff2, map_smul]
  refine Submodule.smul_mem _ _ ?_
  have hAMem2 : indexWeight p (degreeWeights d) a = E := mem_exactWeight_iff.1 hE a ha
  have haAux : 1 ≤ indexWeight p auxOnlyWeight a := mem_weightedDegGeOne.1 hg a ha
  set algebraic_coord := a.filter fun v => v.1.1 = none with hFilterDef3
  set sign2 := a.filter fun v => ¬ v.1.1 = none with hFilterNotDef
  have hsplit : indexWeight p (degreeWeights d) a = indexWeight p (degreeWeights d) algebraic_coord +
      indexWeight p (degreeWeights d) sign2 := by
    rw [← multiIndexWeight_add, hFilterDef3, hFilterNotDef, Finsupp.filter_add_filter_not]
  have hWeightNonneg7 : 0 ≤ indexWeight p (degreeWeights d) algebraic_coord := indexWeight_nonneg hw0 algebraic_coord
  have hWeightLe9 : indexWeight p auxOnlyWeight algebraic_coord ≤ k := by
    rw [indexWeight_filter_none]
    exact (indexWeight_mono hMain a).trans (hAMem2.trans_le hExpPow2)
  have hWeightOneLe : indexWeight p 1 sign2 ≤ k := by
    refine (indexWeight_mono hw1 sign2).trans ?_
    linarith
  rw [substitutionHom, aeval_monomial, map_one, one_mul,
    ← Finsupp.prod_filter_mul_prod_filter_not (fun v => v.1.1 = none)]
  refine Submodule.mul_mem_mul ?_ ?_
  ·
    have hdeg : indexWeight p 1 (Finsupp.mapDomain (graphRelationCoord R) algebraic_coord) =
        indexWeight p auxOnlyWeight algebraic_coord := by
      refine index_weight_map_domain_of_preserves_weight auxOnlyWeight 1 (graphRelationCoord R (n :=
          n)) algebraic_coord fun v hWitness => ?_
      rw [hFilterDef3, Finsupp.support_filter, Finset.mem_filter] at hWitness
      have h1 : auxOnlyWeight v.1.1 = 1 := by simp [auxOnlyWeight, hWitness.2]
      rw [h1, Pi.one_apply]
      rfl
    refine Submodule.mem_map.2 ⟨monomial (Finsupp.mapDomain (graphRelationCoord R) algebraic_coord) 1,
      Submodule.mem_inf.2 ⟨mem_weightedDegGeOne.2 fun b hb => ?_, mem_weightAtMost_iff.2 fun b hb => ?_⟩, ?_⟩
    · rw [support_monomial, if_neg one_ne_zero, Finset.mem_singleton] at hb
      subst hb
      rw [hdeg, indexWeight_filter_none]
      exact haAux
    · rw [support_monomial, if_neg one_ne_zero, Finset.mem_singleton] at hb
      subst hb
      rw [hdeg]
      exact hWeightLe9
    · rw [AlgHom.toLinearMap_apply, ev, aeval_monomial, map_one, one_mul,
        Finsupp.prod_mapDomain_index (fun _ => pow_zero _) (fun _ _ _ => pow_add _ _ _)]
      refine Finsupp.prod_congr fun v hWitness => ?_
      rw [hFilterDef3, Finsupp.support_filter, Finset.mem_filter] at hWitness
      obtain ⟨⟨l, j⟩, hj⟩ := v
      obtain rfl : l = none := hWitness.2
      rfl
  ·
    have key : monomial (Finsupp.mapDomain (extendedFactorCoord R) sign2) (1 : PrimeCoordinates.PrimeFieldClosure p) ∈
        weightAtMost p (fun _ : FactorSystemVar R => n) (PrimeCoordinates.PrimeFieldClosure p) 1 k := by
      refine mem_weightAtMost_iff.2 fun b hb => ?_
      rw [support_monomial, if_neg one_ne_zero, Finset.mem_singleton] at hb
      subst hb
      rw [index_weight_map_domain_of_preserves_weight 1 1 (extendedFactorCoord R (n := n)) sign2 fun v _ => rfl]
      exact hWeightOneLe
    convert key using 1
    rw [monomial_eq, C_1, one_mul,
      Finsupp.prod_mapDomain_index (fun _ => pow_zero _) (fun _ _ _ => pow_add _ _ _)]
    refine Finsupp.prod_congr fun v hWitness => ?_
    rw [Finsupp.support_filter, Finset.mem_filter] at hWitness
    obtain ⟨⟨l, j⟩, hj⟩ := v
    obtain ⟨i, rfl⟩ := Option.ne_none_iff_exists'.1 hWitness.2
    rfl

end ArithmeticCore.Roth2
