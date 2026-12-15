/- Reading edition
Defines a weighted-degree filtration on polynomial rings and a generic Witt-vector pair in
auxiliary variables, then bounds weights of evaluated monomials to place products in an
ideal times a weight-bounded submodule.
-/

module
public import P.Arithmetic.W.WittPerturbationAndDivisibilityStatements

@[expose] public section

noncomputable section
namespace ArithmeticCore.Gadget.MonicPolynomialData
open AuxiliaryTheory AuxiliaryTheory.CoordinateModels.WittPolynomials MvPolynomial ArithmeticCore.HeightElimination ArithmeticCore.Gadget

namespace LowWeightTaylorRemainderBound

section slotGradingFiltration
variable {σ K : Type} [CommRing K]

def weightedDegreeFiltration2 (w : σ → ℕ) : WittAuxiliary.Filtration2 (MvPolynomial σ K) where
  F γ :=
    { carrier := {b | ∀ d ∈ b.support, (Finsupp.weight w d : ℤ) = γ}
      zero_mem' := by simp
      add_mem' := fun {a b} ha hb d hd => by
        classical
        exact (Finset.mem_union.1 (support_add hd)).elim (ha d) (hb d)
      neg_mem' := fun {a} ha d hd => ha d (by rwa [support_neg] at hd) }
  one := by
    intro d hd
    rw [← C_1, C_apply] at hd
    rw [Finset.mem_singleton.1 (support_monomial_subset hd)]; simp
  mul := by
    classical
    intro x y a b ha hb d hd
    obtain ⟨d₁, hd₁, d₂, hd₂, rfl⟩ := Finset.mem_add.1 (support_mul a b hd)
    rw [map_add, Nat.cast_add, ha d₁ hd₁, hb d₂ hd₂]

end slotGradingFiltration

theorem pow_mem_filtration4 {S : Type} [CommRing S] (Φ : WittAuxiliary.Filtration2 S) {a : S} {γ : ℤ} (ha : a ∈ Φ.F γ) (n : ℕ) :
    a ^ n ∈ Φ.F (n * γ) := by
  induction n with
  | zero => simpa using Φ.one
  | succ n ih =>
    have h : ((n + 1 : ℕ) : ℤ) * γ = n * γ + γ := by push_cast; ring
    rw [pow_succ, h]; exact Φ.mul ih ha


theorem prod_mem_filtration4 {S τ : Type} [CommRing S] (Φ : WittAuxiliary.Filtration2 S) (s : Finset τ) (f : τ → S) (g : τ → ℤ)
    (h : ∀ t ∈ s, f t ∈ Φ.F (g t)) : ∏ t ∈ s, f t ∈ Φ.F (∑ t ∈ s, g t) := by
  classical
  induction s using Finset.induction_on with
  | empty => simpa using Φ.one
  | insert t s ht ih =>
    rw [Finset.prod_insert ht, Finset.sum_insert ht]
    exact Φ.mul (h t (Finset.mem_insert_self t s)) (ih fun u hu => h u (Finset.mem_insert_of_mem hu))

section degrees
variable {p : ℕ} {ι κ : Type} {dep : ι → ℕ} {depPrime : κ → ℕ} {K : Type} [CommRing K]

theorem one_mem_weight_at_most_zero16 (ω : ι → ℝ) : (1 : CoordPolynomial K dep) ∈ weightAtMost p dep K ω 0 := by
  intro _ ha
  rw [← C_1, C_apply] at ha
  rw [Finset.mem_singleton.1 (support_monomial_subset ha)]
  show Finsupp.weight _ 0 ≤ 0
  simp

theorem mem_weight_le_of_le {ω : ι → ℝ} {γ γ' : ℝ} (hγ : γ ≤ γ') {Q : CoordPolynomial K dep} (h : Q ∈ weightAtMost p dep K ω γ) :
    Q ∈ weightAtMost p dep K ω γ' :=
  fun _ ha => le_trans (h ha) hγ

variable [Fact p.Prime]

theorem prod_mem_weightAtMost3 {τ : Type} {ω : ι → ℝ} (s : Finset τ) (f : τ → CoordPolynomial K dep) (γ : τ → ℝ)
    (h : ∀ t ∈ s, f t ∈ weightAtMost p dep K ω (γ t)) : ∏ t ∈ s, f t ∈ weightAtMost p dep K ω (∑ t ∈ s, γ t) := by
  classical
  induction s using Finset.induction_on with
  | empty => simpa using one_mem_weight_at_most_zero16 ω
  | insert t s ht ih =>
    rw [Finset.prod_insert ht, Finset.sum_insert ht]
    exact mul_mem_weightAtMost (h t (Finset.mem_insert_self t s)) (ih fun u hu => h u (Finset.mem_insert_of_mem hu))

theorem index_weight_one_eq_sum_of_constant_depth {m : ℕ} (hCoordinateDependence : ∀ l, dep l = m + 1) (a : WittMultiIndex dep) :
    indexWeight p 1 a = ∑ v ∈ a.support, (a v : ℝ) * ((p : ℝ) ^ v.1.2 / (p : ℝ) ^ m) := by
  simp only [indexWeight, Finsupp.weight_apply, Finsupp.sum, nsmul_eq_mul, Pi.one_apply, one_mul]
  refine Finset.sum_congr rfl fun v _ => ?_
  rw [coordWeight, hCoordinateDependence, pow_succ, pow_succ]
  rw [mul_div_mul_right _ _ (Nat.cast_ne_zero.2 (Fact.out : p.Prime).ne_zero)]


theorem ev_monomial_mem_weight_at_most2 {m : ℕ} (hCoordinateDependence : ∀ l, dep l = m + 1) {ω' : κ → ℝ} {Λ : ℝ} (x : CoordinateFamily p ι (CoordPolynomial K depPrime))
    (hx : ∀ v : CoordIndex dep, (x v.1.1).coeff v.1.2 ∈ weightAtMost p depPrime K ω' (Λ * (p : ℝ) ^ v.1.2 / (p : ℝ) ^ m))
    (a : WittMultiIndex dep) : ev K dep x (monomial a 1) ∈ weightAtMost p depPrime K ω' (Λ * indexWeight p 1 a) := by
  have h : ev K dep x (monomial a 1) = ∏ v ∈ a.support, (x v.1.1).coeff v.1.2 ^ a v := by
    rw [ev, aeval_monomial, map_one, one_mul, Finsupp.prod]
  rw [h, index_weight_one_eq_sum_of_constant_depth hCoordinateDependence, Finset.mul_sum]
  refine prod_mem_weightAtMost3 _ _ _ fun v _ => ?_
  convert pow_mem_weight_le (hx v) (a v) using 2
  ring

theorem ev_mem_degreeSubmodule {m : ℕ} (hCoordinateDependence : ∀ l, dep l = m + 1) {ω' : κ → ℝ} {Λ γ : ℝ} (hΛ : 0 ≤ Λ) (x : CoordinateFamily p ι (CoordPolynomial K depPrime))
    (hx : ∀ v : CoordIndex dep, (x v.1.1).coeff v.1.2 ∈ weightAtMost p depPrime K ω' (Λ * (p : ℝ) ^ v.1.2 / (p : ℝ) ^ m))
    {Q : CoordPolynomial K dep} (hQ : Q ∈ weightAtMost p dep K 1 γ) : ev K dep x Q ∈ weightAtMost p depPrime K ω' (Λ * γ) := by
  rw [Q.as_sum, map_sum]
  refine Submodule.sum_mem _ fun a ha => ?_
  have hm : monomial a (Q.coeff a) = Q.coeff a • monomial a (1 : K) := by
    rw [smul_monomial, smul_eq_mul, mul_one]
  rw [hm, map_smul]
  exact Submodule.smul_mem _ _ (mem_weight_le_of_le (mul_le_mul_of_nonneg_left (hQ ha) hΛ) (ev_monomial_mem_weight_at_most2 hCoordinateDependence x hx a))

end degrees

section Lemmas2
variable (p : ℕ) [Fact p.Prime] (K : Type) [Field K] (m : ℕ)

abbrev AuxVar3 : Type := CoordIndex (fun _ : Fin 5 => m + 1) ⊕ Fin (m + 1)

def auxVarWeight : AuxVar3 m → ℕ := Sum.elim (fun v => p ^ v.1.2) fun _ => 0

def tailVarWeight : AuxVar3 m → ℕ := Sum.elim (fun _ => 0) fun j => p ^ (j : ℕ)

def genericRhoWitt (j₀ : Fin 5) : WittVector p (MvPolynomial (AuxVar3 m) K) :=
  WittVector.mk p fun j => if h : j < m + 1 then X (Sum.inl ⟨(j₀, j), h⟩) else 0

def genericTailWitt : WittVector p (MvPolynomial (AuxVar3 m) K) :=
  WittVector.mk p fun j => if h : j < m + 1 then X (Sum.inr ⟨j, h⟩) else 0

def genericPair (c' : WittVector p K) (j₀ : Fin 5) : CoordinateFamily p (Fin 2) (MvPolynomial (AuxVar3 m) K) :=
  ![0, WittVector.map C c' * genericRhoWitt p K m j₀ * genericTailWitt p K m]

def auxEvalHom (r : ℕ) (ρ : Fin 5 → MvPolynomial (Constraint r) (WittVector p K)) (w : WittVector p (CoordPolynomial K (auxVarDepth r m))) :
    MvPolynomial (AuxVar3 m) K →ₐ[K] CoordPolynomial K (auxVarDepth r m) :=
  aeval (Sum.elim (fun v => (evaluatedRelations p K r m ρ v.1.1).coeff v.1.2) fun j => w.coeff j)

variable {p K m}

theorem C_mem_filtration_zero {σ : Type} (w : σ → ℕ) (c : K) : C c ∈ (weightedDegreeFiltration2 (K := K) w).F 0 := by
  intro d hd
  rw [C_apply] at hd
  rw [Finset.mem_singleton.1 (support_monomial_subset hd)]
  simp

theorem X_mem_filtration_weight {σ : Type} (w : σ → ℕ) (s : σ) : X s ∈ (weightedDegreeFiltration2 (K := K) w).F (w s) := by
  intro d hd
  have hd' : d ∈ (monomial (Finsupp.single s 1) (1 : K)).support := hd
  rw [Finset.mem_singleton.1 (support_monomial_subset hd'), Finsupp.weight_single, smul_eq_mul, one_mul]

theorem genericPair_hasWittDegreeBound {w : AuxVar3 m → ℕ} (a b : ℤ) (hab : a + b = 1)
    (hrel : ∀ (j₀ : Fin 5) (j : ℕ) (h : j < m + 1), (w (Sum.inl ⟨(j₀, j), h⟩) : ℤ) = a * (p : ℤ) ^ j)
    (hWeightPow2 : ∀ (j : ℕ) (h : j < m + 1), (w (Sum.inr ⟨j, h⟩) : ℤ) = b * (p : ℤ) ^ j)
    (c' : WittVector p K) (j₀ : Fin 5) (l : Fin 2) : WittAuxiliary.HasWittDegreeBound (weightedDegreeFiltration2 w) 1 m (genericPair p K m c' j₀ l) := by
  have hc : WittAuxiliary.HasWittDegreeBound (weightedDegreeFiltration2 (K := K) w) 0 m (WittVector.map C c') := fun j _ => by
    rw [WittVector.map_coeff, zero_mul]; exact C_mem_filtration_zero w _
  have hr : WittAuxiliary.HasWittDegreeBound (weightedDegreeFiltration2 (K := K) w) a m (genericRhoWitt p K m j₀) := fun j hj => by
    simp only [genericRhoWitt, WittVector.coeff_mk, Nat.lt_succ_of_le hj, ↓reduceDIte]
    rw [← hrel j₀ j]
    exact X_mem_filtration_weight w _
  have hw : WittAuxiliary.HasWittDegreeBound (weightedDegreeFiltration2 (K := K) w) b m (genericTailWitt p K m) := fun j hj => by
    simp only [genericTailWitt, WittVector.coeff_mk, Nat.lt_succ_of_le hj, ↓reduceDIte]
    rw [← hWeightPow2 j]
    exact X_mem_filtration_weight w _
  fin_cases l
  · exact WittAuxiliary.HasWittDegreeBound.topPath
  · exact ((hc.mul hr).mul hw).of_eq2 (by rw [zero_add, hab])

end Lemmas2

section auxEvalHom
variable {p : ℕ} [Fact p.Prime] {K : Type} [Field K] {r m : ℕ} {ρ : Fin 5 → MvPolynomial (Constraint r) (WittVector p K)}
  {w : WittVector p (CoordPolynomial K (auxVarDepth r m))} {c' : WittVector p K} {j₀ : Fin 5}

theorem truncate_specialize_genericPair (l : Fin 2) :
    WittVector.truncate (m + 1)
        (CoordinateFamily.map (auxEvalHom p K m r ρ w : MvPolynomial (AuxVar3 m) K →+* CoordPolynomial K (auxVarDepth r m)) (genericPair p K m c' j₀) l) =
      WittVector.truncate (m + 1)
        ((![0, WittVector.map C c' * evaluatedRelations p K r m ρ j₀ * w] : CoordinateFamily p (Fin 2) (CoordPolynomial K (auxVarDepth r m))) l) := by
  fin_cases l
  · simp [CoordinateFamily.map, genericPair]
  · show WittVector.truncate (m + 1) (WittVector.map _ (WittVector.map C c' * genericRhoWitt p K m j₀ * genericTailWitt p K m)) =
      WittVector.truncate (m + 1) (WittVector.map C c' * evaluatedRelations p K r m ρ j₀ * w)
    rw [map_mul, map_mul, map_mul, map_mul, map_mul, map_mul]
    refine congrArg₂ (· * ·) (congrArg₂ (· * ·) ?_ ?_) ?_ <;> refine WittAuxiliary.truncate_eq_iff_coeff.2 fun j hj => ?_
    · simp [auxEvalHom]
    · simp only [genericRhoWitt, auxEvalHom, WittVector.map_coeff, WittVector.coeff_mk, Nat.lt_succ_of_le hj, ↓reduceDIte]
      exact (aeval_X _ _).trans rfl
    · simp [genericTailWitt, auxEvalHom, hj]

theorem ev_monomial_eq_auxEvalHom (I : WittMultiIndex (constantDepth 2 (m + 1))) :
    ev K (constantDepth 2 (m + 1)) (![0, WittVector.map C c' * evaluatedRelations p K r m ρ j₀ * w] : CoordinateFamily p (Fin 2) (CoordPolynomial K (auxVarDepth r m)))
        (monomial I 1) =
      auxEvalHom p K m r ρ w (ev K (constantDepth 2 (m + 1)) (genericPair p K m c' j₀) (monomial I 1)) := by
  rw [ev_map_eq, ev_eq_of_truncate_eq (fun l => (truncate_specialize_genericPair l).symm)]

theorem ev_genericPair_monomial_homogeneous {w' : AuxVar3 m → ℕ} (hWittDegree2 : ∀ l, WittAuxiliary.HasWittDegreeBound (weightedDegreeFiltration2 (K := K) w') 1 m (genericPair p K m c' j₀ l))
    (I : WittMultiIndex (constantDepth 2 (m + 1))) :
    ev K (constantDepth 2 (m + 1)) (genericPair p K m c' j₀) (monomial I 1) ∈
      (weightedDegreeFiltration2 w').F (∑ v ∈ I.support, (I v : ℤ) * (1 * (p : ℤ) ^ v.1.2)) := by
  rw [ev, aeval_monomial, map_one, one_mul, Finsupp.prod]
  exact prod_mem_filtration4 _ _ _ _ fun v _ => pow_mem_filtration4 _ (hWittDegree2 v.1.1 v.1.2 (Nat.lt_succ_iff.1 v.2)) (I v)

theorem generic_pair_support_weight_bound {w' : AuxVar3 m → ℕ} (hWittDegree2 : ∀ l, WittAuxiliary.HasWittDegreeBound (weightedDegreeFiltration2 (K := K) w') 1 m (genericPair p K m c' j₀ l))
    (I : WittMultiIndex (constantDepth 2 (m + 1))) {d : AuxVar3 m →₀ ℕ}
    (hd : d ∈ (ev K (constantDepth 2 (m + 1)) (genericPair p K m c' j₀) (monomial I 1)).support) :
    (Finsupp.weight w' d : ℝ) / (p : ℝ) ^ m = indexWeight p 1 I := by
  have h := congrArg (Int.cast : ℤ → ℝ) (ev_genericPair_monomial_homogeneous hWittDegree2 I d hd)
  push_cast at h
  rw [h, index_weight_one_eq_sum_of_constant_depth (fun _ => rfl), Finset.sum_div]
  refine Finset.sum_congr rfl fun v _ => ?_
  ring

end auxEvalHom

section pairing_radical_bound
variable {p : ℕ} [Fact p.Prime] {K : Type} [Field K] {r m : ℕ} {ρ : Fin 5 → MvPolynomial (Constraint r) (WittVector p K)}
  {w : WittVector p (CoordPolynomial K (auxVarDepth r m))} {c' : WittVector p K} {j₀ : Fin 5}

def leftExponent (d : AuxVar3 m →₀ ℕ) : WittMultiIndex (fun _ : Fin 5 => m + 1) := Finsupp.equivFunOnFinite.symm fun v => d (Sum.inl v)

theorem auxEvalHom_monomial (d : AuxVar3 m →₀ ℕ) :
    auxEvalHom p K m r ρ w (monomial d 1) =
      ev K (fun _ : Fin 5 => m + 1) (evaluatedRelations p K r m ρ) (monomial (leftExponent d) 1) *
        ∏ j : Fin (m + 1), w.coeff j ^ d (Sum.inr j) := by
  rw [auxEvalHom, aeval_monomial, map_one, one_mul, Finsupp.prod_fintype _ _ (fun _ => pow_zero _),
    Fintype.prod_sum_type, ev, aeval_monomial, map_one, one_mul, Finsupp.prod_fintype _ _ (fun _ => pow_zero _)]
  simp [leftExponent]

theorem indexWeight_leftExponent_eq (d : AuxVar3 m →₀ ℕ) :
    indexWeight p 1 (leftExponent d) = (Finsupp.weight (auxVarWeight p m) d : ℝ) / (p : ℝ) ^ m := by
  rw [index_weight_one_eq_sum_of_constant_depth (fun _ => rfl), Finset.sum_subset (Finset.subset_univ _)
    (fun v _ hNotMem => by rw [Finsupp.notMem_support_iff.1 hNotMem, Nat.cast_zero, zero_mul]),
    Finsupp.weight_apply, Finsupp.sum_fintype _ _ (by simp), Fintype.sum_sum_type]
  simp [leftExponent, auxVarWeight, Finset.sum_div, mul_div_assoc]

theorem prod_coeff_pow_mem_weight {Γ : ℝ} (hw : ∀ j ≤ m, w.coeff j ∈ weightAtMost p (auxVarDepth r m) K 1 (Γ * p ^ j / p ^ m))
    (d : AuxVar3 m →₀ ℕ) :
    ∏ j : Fin (m + 1), w.coeff j ^ d (Sum.inr j) ∈
      weightAtMost p (auxVarDepth r m) K 1 (Γ * ((Finsupp.weight (tailVarWeight p m) d : ℝ) / (p : ℝ) ^ m)) := by
  refine mem_weight_le_of_le (le_of_eq ?_)
    (prod_mem_weightAtMost3 Finset.univ _ _ fun j _ => pow_mem_weight_le (hw j (Nat.lt_succ_iff.1 j.2)) (d (Sum.inr j)))
  rw [Finsupp.weight_apply, Finsupp.sum_fintype _ _ (by simp), Fintype.sum_sum_type]
  simp [tailVarWeight, Finset.sum_div, Finset.mul_sum, mul_div_assoc]
  refine Finset.sum_congr rfl fun j _ => ?_
  ring

end pairing_radical_bound

section PrimeCharacteristic
variable {p : ℕ} [Fact p.Prime] {K : Type} [Field K] {r m k : ℕ}
  {ρ : Fin 5 → MvPolynomial (Constraint r) (WittVector p K)} {w : WittVector p (CoordPolynomial K (auxVarDepth r m))} {c' : WittVector p K}
  {j₀ : Fin 5}

theorem ev_monomial_mem_ideal_of_weight {d : AuxVar3 m →₀ ℕ} (h1 : 1 ≤ indexWeight p 1 (leftExponent d)) (hk : indexWeight p 1 (leftExponent d) ≤ k) :
    ev K (fun _ : Fin 5 => m + 1) (evaluatedRelations p K r m ρ) (monomial (leftExponent d) 1) ∈ relationSubmodule2 p K r m k ρ := by
  refine Submodule.mem_map_of_mem (Submodule.mem_inf.2 ⟨fun a ha => ?_, fun a ha => ?_⟩)
  · rw [Finset.mem_singleton.1 (support_monomial_subset ha)]; exact h1
  · rw [Finset.mem_singleton.1 (support_monomial_subset ha)]; exact hk

theorem ev_monomial_mem_relation_mul_weight {Λ Γ D' : ℝ} (hΛ : 0 ≤ Λ) (hΓ : 0 ≤ Γ)
    (hw : ∀ j ≤ m, w.coeff j ∈ weightAtMost p (auxVarDepth r m) K 1 (Γ * p ^ j / p ^ m)) (I : WittMultiIndex (constantDepth 2 (m + 1)))
    (h1 : 1 ≤ indexWeight p 1 I) (hID : indexWeight p 1 I ≤ D') (hD' : D' ≤ k) {Q : CoordPolynomial K (auxVarDepth r m)}
    (hQ : Q ∈ weightAtMost p (auxVarDepth r m) K 1 (Λ * (D' - indexWeight p 1 I))) :
    Q * ev K (constantDepth 2 (m + 1))
        (![0, WittVector.map C c' * evaluatedRelations p K r m ρ j₀ * w] : CoordinateFamily p (Fin 2) (CoordPolynomial K (auxVarDepth r m))) (monomial I 1) ∈
      relationSubmodule2 p K r m k ρ * weightAtMost p (auxVarDepth r m) K 1 ((Λ + Γ) * D') := by
  have hrel := genericPair_hasWittDegreeBound (K := K) (w := auxVarWeight p m) 1 0 (add_zero 1)
    (fun _ j _ => by rw [one_mul]; exact Nat.cast_pow p j) (fun _ _ => by rw [zero_mul]; exact Nat.cast_zero) c' j₀
  have hWeightPow2 := genericPair_hasWittDegreeBound (K := K) (w := tailVarWeight p m) 0 1 (zero_add 1)
    (fun _ _ _ => by rw [zero_mul]; exact Nat.cast_zero) (fun j _ => by rw [one_mul]; exact Nat.cast_pow p j) c' j₀
  rw [ev_monomial_eq_auxEvalHom, (ev K (constantDepth 2 (m + 1)) (genericPair p K m c' j₀) (monomial I 1)).as_sum, map_sum, Finset.mul_sum]
  refine Submodule.sum_mem _ fun d hd => ?_
  have hm : monomial d ((ev K (constantDepth 2 (m + 1)) (genericPair p K m c' j₀) (monomial I 1)).coeff d) =
      (ev K (constantDepth 2 (m + 1)) (genericPair p K m c' j₀) (monomial I 1)).coeff d • monomial d (1 : K) := by
    rw [smul_monomial, smul_eq_mul, mul_one]
  have hIndexWeightEq : indexWeight p 1 (leftExponent d) = indexWeight p 1 I := by rw [indexWeight_leftExponent_eq, generic_pair_support_weight_bound hrel I hd]
  have hWeightBound := prod_coeff_pow_mem_weight hw d
  rw [generic_pair_support_weight_bound hWeightPow2 I hd] at hWeightBound
  rw [hm, map_smul, auxEvalHom_monomial, mul_smul_comm,
    show Q * (ev K (fun _ : Fin 5 => m + 1) (evaluatedRelations p K r m ρ) (monomial (leftExponent d) 1) *
        ∏ j : Fin (m + 1), w.coeff j ^ d (Sum.inr j)) =
      ev K (fun _ : Fin 5 => m + 1) (evaluatedRelations p K r m ρ) (monomial (leftExponent d) 1) *
        ((∏ j : Fin (m + 1), w.coeff j ^ d (Sum.inr j)) * Q) by ring]
  refine Submodule.smul_mem _ _ (Submodule.mul_mem_mul (ev_monomial_mem_ideal_of_weight (hIndexWeightEq ▸ h1) (hIndexWeightEq ▸ hID.trans hD'))
    (mem_weight_le_of_le ?_ (mul_mem_weightAtMost hWeightBound hQ)))
  nlinarith [indexWeight_nonneg (p := p) (ω := (1 : Fin 2 → ℝ)) (fun _ => zero_le_one) I]

end PrimeCharacteristic

end LowWeightTaylorRemainderBound

open LowWeightTaylorRemainderBound in
theorem low_weight_taylor_remainder_bound : LowWeightTaylorRemainderBound := by
  intro p _ K _ r m k ρ j₀ c' P x w D' Λ Γ hP hD' hΛ hΓ hx hw
  rw [ev_add_taylor x _ P (subset_refl _), lowWeightTaylorSum,
    ← Finset.sum_filter_add_sum_filter_not _ (fun I => indexWeight p 1 I < 1), add_sub_cancel_left]
  refine Submodule.sum_mem _ fun I hI => ?_
  have h1 : 1 ≤ indexWeight p 1 I := not_lt.1 (Finset.mem_filter.1 hI).2
  by_cases hID : indexWeight p 1 I ≤ D'
  · exact ev_monomial_mem_relation_mul_weight hΛ hΓ hw I h1 hID hD'
      (ev_mem_degreeSubmodule (fun _ => rfl) hΛ x (fun v => hx v.1.1 v.1.2 (Nat.lt_succ_iff.1 v.2)) (deriv_mem_weightedDegLe I hP))
  · have hDEqZero : D p K I P = 0 := by
      refine MvPolynomial.support_eq_empty.1 (Finset.eq_empty_of_forall_notMem fun a ha => ?_)
      have h : indexWeight p 1 a ≤ D' - indexWeight p 1 I := deriv_mem_weightedDegLe I hP ha
      rw [not_le] at hID
      linarith [indexWeight_nonneg (p := p) (ω := (1 : Fin 2 → ℝ)) (fun _ => zero_le_one) a]
    rw [hDEqZero, map_zero, zero_mul]
    exact zero_mem _

end ArithmeticCore.Gadget.MonicPolynomialData
