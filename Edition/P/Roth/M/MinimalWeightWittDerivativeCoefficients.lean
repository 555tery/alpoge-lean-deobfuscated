/- Reading edition
Combines translation identities with a minimal outside weight argument to express a Witt
derivative coefficient through a derivative of the corresponding two-variable coefficient
polynomial.
-/

module
public import P.Roth.W.WittTwoSlotCoefficientExtraction
public import P.CoordinateModels.W.WittTaylorOperatorsAndTranslation
public import P.CoordinateModels.W.WittAdditionPullbackVariables

@[expose] public section

noncomputable section
namespace ArithmeticCore.Roth2.Subspace2
open AuxiliaryTheory AuxiliaryTheory.CoordinateModels.WittPolynomials MvPolynomial

section Taylor
variable {p : ℕ} [Fact p.Prime] {ι : Type} {dep : ι → ℕ} {K : Type} [CommRing K]
  {S : Type} [CommRing S] [Algebra K S]

private theorem witt_family_map_map {A B E : Type} [CommRing A] [CommRing B] [CommRing E] (g : B →+* E) (f : A →+* B)
    (z : CoordinateFamily p ι A) : CoordinateFamily.map g (CoordinateFamily.map f z) = CoordinateFamily.map (g.comp f) z := by
  funext l
  ext j
  simp only [CoordinateFamily.map, WittVector.map_coeff, RingHom.comp_apply]

private theorem map_witt_variables_of_map_X {A B : Type} [CommRing A] [CommRing B] (f : CoordPolynomial A dep →+* CoordPolynomial B dep)
    (hf : ∀ v, f (X v) = X v) : CoordinateFamily.map f (wittVariables p dep A) = wittVariables p dep B := by
  funext l
  ext1 j
  rw [CoordinateFamily.map, WittVector.map_coeff]
  by_cases hj : j < dep l
  · rw [AdditionPullback.wittVariables_coeff hj, AdditionPullback.wittVariables_coeff hj, hf]
  · simp [wittVariables, hj]

private theorem coeff_ev_add_witt_variables_eq_ev_D2 (x : CoordinateFamily p ι S) (I : WittMultiIndex dep) (Q : CoordPolynomial K dep) :
    (ev K dep (CoordinateFamily.map (C : S →+* CoordPolynomial S dep) x + wittVariables p dep S) Q).coeff I = ev K dep x (D p K I Q) := by
  have h : mapAlgHom (ev K dep x) (wittAdditionPullback p dep K Q) =
      ev K dep (CoordinateFamily.map (C : S →+* CoordPolynomial S dep) x + wittVariables p dep S) Q := by
    rw [wittAdditionPullback, ev_map_eq, CoordinateFamily.map_add2, witt_family_map_map,
      map_witt_variables_of_map_X (A := CoordPolynomial K dep) (B := S) _ fun v => by rw [RingHom.coe_coe, mapAlgHom_apply, map_X]]
    refine DFunLike.congr_fun (ev_eq_of_truncate_eq fun l => ?_) Q
    rw [Pi.add_apply, Pi.add_apply, map_add, map_add]
    congr 1
    refine AdditionPullback.truncate_eq_iff_coeff.2 fun j hj => ?_
    rw [CoordinateFamily.map, CoordinateFamily.map, WittVector.map_coeff, WittVector.map_coeff, AdditionPullback.wittVariables_coeff hj]
    exact (map_C _ _).trans (congrArg C (ev_X x _))
  rw [← h, mapAlgHom_apply, coeff_map]
  rfl
end Taylor

section Shift
variable (p : ℕ) [Fact p.Prime] (K : Type) [Field K] (S : Type) [CommRing S] [Algebra K S] {N : ℕ} (m : ℕ)
  (j₁ j₂ : Fin N)

private def binaryWittVariables2 : CoordinateFamily p (Fin N) (CoordPolynomial S fun _ : Fin N => m + 1) :=
  fun l => if l = j₁ ∨ l = j₂ then wittVariables p (fun _ : Fin N => m + 1) S l else 0

private def translateByBinaryWittVariables (z : CoordinateFamily p (Fin N) (MvPolynomial (CoordIndex fun _ : Fin N => m + 1) S)) :
    CoordinateFamily p (Fin N) (MvPolynomial (CoordIndex fun _ : Fin N => m + 1) (CoordPolynomial S fun _ : Fin N => m + 1)) :=
  CoordinateFamily.map ((mapAlgHom (IsScalarTower.toAlgHom K S (CoordPolynomial S fun _ : Fin N => m + 1)) :
      MvPolynomial (CoordIndex fun _ : Fin N => m + 1) S →ₐ[K]
        MvPolynomial (CoordIndex fun _ : Fin N => m + 1) (CoordPolynomial S fun _ : Fin N => m + 1)) : _ →+* _) z +
    CoordinateFamily.map ((IsScalarTower.toAlgHom K (CoordPolynomial S fun _ : Fin N => m + 1)
      (MvPolynomial (CoordIndex fun _ : Fin N => m + 1) (CoordPolynomial S fun _ : Fin N => m + 1)) :
      (CoordPolynomial S fun _ : Fin N => m + 1) →ₐ[K] MvPolynomial (CoordIndex fun _ : Fin N =>
          m + 1) (CoordPolynomial S fun _ : Fin N => m + 1)) :
        _ →+* _) (binaryWittVariables2 p S m j₁ j₂)

private def binaryWittTranslation (u : Fin 2 → WittVector p S) : Fin 2 → WittVector p (CoordPolynomial S fun _ : Fin N => m + 1) :=
  fun i => WittVector.map (C : S →+* CoordPolynomial S fun _ : Fin N => m + 1) (u i) + binaryWittVariables2 p S m j₁ j₂ (![j₁, j₂] i)
end Shift

section Extract
variable {p : ℕ} [Fact p.Prime] {K : Type} [Field K] {N m : ℕ} {j₁ j₂ : Fin N}

private theorem coefficient_place_weight_filter (a : WittMultiIndex fun _ : Fin N => m + 1) :
    offPairWeight m j₁ j₂ p (a.filter fun v => v.1.1 ≠ j₁ ∧ v.1.1 ≠ j₂) = offPairWeight m j₁ j₂ p a := by
  have h0 : offPairWeight m j₁ j₂ p (a.filter fun v => ¬(v.1.1 ≠ j₁ ∧ v.1.1 ≠ j₂)) = 0 := by
    rw [offPairWeight, Finsupp.weight_apply, Finsupp.sum]
    refine Finset.sum_eq_zero fun v hWitness => ?_
    rw [Finsupp.support_filter, Finset.mem_filter] at hWitness
    rw [offPairCoordWeight, if_pos (by tauto), smul_zero]
  conv_rhs => rw [← Finsupp.filter_add_filter_not a fun v => v.1.1 ≠ j₁ ∧ v.1.1 ≠ j₂]
  unfold offPairWeight at h0 ⊢
  rw [map_add, h0, add_zero]

private theorem eq_zero_of_coefficient_place_weight_zero {f : WittMultiIndex fun _ : Fin N => m + 1}
    (hf : ∀ v ∈ f.support, v.1.1 ≠ j₁ ∧ v.1.1 ≠ j₂) (h0 : offPairWeight m j₁ j₂ p f = 0) : f = 0 := by
  rw [offPairWeight, Finsupp.weight_apply, Finsupp.sum, Finset.sum_eq_zero_iff] at h0
  by_contra hNonzero
  obtain ⟨v, hWitness⟩ := Finsupp.ne_iff.1 hNonzero
  have hmem : v ∈ f.support := Finsupp.mem_support_iff.2 hWitness
  have h := h0 v hmem
  rw [offPairCoordWeight, if_neg (not_or.2 (hf v hmem)), smul_eq_mul] at h
  exact hWitness ((mul_eq_zero.1 h).resolve_right (pow_ne_zero _ (Fact.out : p.Prime).ne_zero))

private theorem ev_monomial_of_scaled_coordinates {S : Type} [CommRing S] [Algebra K S] (t : S)
    (z : CoordinateFamily p (Fin N) (MvPolynomial (CoordIndex fun _ : Fin N => m + 1) S))
    (hz : ∀ v : CoordIndex (fun _ : Fin N => m + 1), v.1.1 ≠ j₁ → v.1.1 ≠ j₂ →
      (z v.1.1).coeff v.1.2 = C (t ^ ((m + 1) * p ^ v.1.2)) * X v)
    (a : WittMultiIndex fun _ : Fin N => m + 1) (ha : ∀ v ∈ a.support, v.1.1 ≠ j₁ ∧ v.1.1 ≠ j₂) :
    ev K (fun _ : Fin N => m + 1) z (monomial a 1) = monomial a (t ^ ((m + 1) * offPairWeight m j₁ j₂ p a)) := by
  rw [ev, aeval_monomial, map_one, one_mul]
  have e : ∀ v ∈ a.support, ((z v.1.1).coeff v.1.2) ^ a v =
      C ((t ^ ((m + 1) * p ^ v.1.2)) ^ a v) * X v ^ a v := by
    intro v hWitness
    rw [hz v (ha v hWitness).1 (ha v hWitness).2, mul_pow, ← map_pow]
  refine (Finset.prod_congr rfl e).trans ?_
  rw [Finset.prod_mul_distrib, prod_X_pow_eq_monomial, ← map_prod, C_mul_monomial, mul_one]
  congr 1
  simp only [← pow_mul]
  rw [Finset.prod_pow_eq_pow_sum, offPairWeight, Finsupp.weight_apply, Finsupp.sum, Finset.mul_sum]
  congr 1
  refine Finset.sum_congr rfl fun v hWitness => ?_
  rw [offPairCoordWeight, if_neg (not_or.2 (ha v hWitness)), smul_eq_mul]
  ring

private theorem split_off_binary_coordinates_monomial (a : WittMultiIndex fun _ : Fin N => m + 1)
    (ha : ∀ v ∈ a.support, v.1.1 ≠ j₁ ∧ v.1.1 ≠ j₂) :
    pairVariableSplit m j₁ j₂ K (monomial a 1) = monomial a 1 := by
  rw [pairVariableSplit, aeval_monomial, map_one, one_mul]
  refine (Finset.prod_congr rfl fun v hWitness => ?_).trans prod_X_pow_eq_monomial
  dsimp only
  rw [if_neg (ha v hWitness).1, if_neg (ha v hWitness).2]

private theorem exists_binary_monomial_constant_eval {S : Type} [CommRing S] [Algebra K S] (hNonzero : j₁ ≠ j₂)
    (u : Fin 2 → WittVector p S) (z : CoordinateFamily p (Fin N) (MvPolynomial (CoordIndex fun _ : Fin N => m + 1) S))
    (h1 : WittVector.map constantCoeff (z j₁) = u 0) (h2 : WittVector.map constantCoeff (z j₂) = u 1)
    (a : WittMultiIndex fun _ : Fin N => m + 1) (ha : ∀ v ∈ a.support, ¬(v.1.1 ≠ j₁ ∧ v.1.1 ≠ j₂)) :
    ∃ q : CoordPolynomial K fun _ : Fin 2 => m + 1, pairVariableSplit m j₁ j₂ K (monomial a 1) = C q ∧
      ev K (fun _ : Fin 2 => m + 1) u q = constantCoeff (ev K (fun _ : Fin N => m + 1) z (monomial a 1)) := by
  refine ⟨∏ v ∈ a.support, X (⟨(if v.1.1 = j₁ then 0 else 1, v.1.2), v.2⟩ : CoordIndex fun _ : Fin 2 => m + 1) ^ a v,
    ?_, ?_⟩
  · rw [pairVariableSplit, aeval_monomial, map_one, one_mul]
    refine (Finset.prod_congr rfl fun v hWitness => ?_).trans (map_prod C _ _).symm
    dsimp only
    refine (congrArg (· ^ a v) ?_).trans (map_pow C _ _).symm
    split_ifs with h h' <;> first | rfl | exact absurd ⟨h, h'⟩ (ha v hWitness)
  · have hR : ev K (fun _ : Fin N => m + 1) z (monomial a 1) = ∏ v ∈ a.support, ((z v.1.1).coeff v.1.2) ^ a v := by
      rw [ev, aeval_monomial, map_one, one_mul]
      rfl
    rw [hR]
    refine (map_prod _ _ _).trans ((Finset.prod_congr rfl fun v hWitness => ?_).trans (map_prod _ _ _).symm)
    refine (map_pow _ _ _).trans ((congrArg (· ^ a v) ?_).trans (map_pow _ _ _).symm)
    refine (ev_X u _).trans ?_
    show (u (if v.1.1 = j₁ then 0 else 1)).coeff v.1.2 = constantCoeff ((z v.1.1).coeff v.1.2)
    rw [← WittVector.map_coeff]
    have hv' : v.1.1 = j₁ ∨ v.1.1 = j₂ := by have := ha v hWitness; tauto
    rcases hv' with h | h
    · rw [if_pos h, h, h1]
    · have h' : v.1.1 ≠ j₁ := fun e => hNonzero (e.symm.trans h)
      rw [if_neg h', h, h2]

private theorem minimal_weight_coeff_ev_eq_binary_eval {S : Type} [CommRing S] [Algebra K S] (hNonzero : j₁ ≠ j₂)
    (P : CoordPolynomial K fun _ : Fin N => m + 1) (b : WittMultiIndex fun _ : Fin N => m + 1)
    (hb : ∀ v ∈ b.support, v.1.1 ≠ j₁ ∧ v.1.1 ≠ j₂)
    (hBelowFind : ∀ a ∈ P.support, offPairWeight m j₁ j₂ p b ≤ offPairWeight m j₁ j₂ p a)
    (u : Fin 2 → WittVector p S) (t : S) (z : CoordinateFamily p (Fin N) (MvPolynomial (CoordIndex fun _ : Fin N => m + 1) S))
    (h1 : WittVector.map constantCoeff (z j₁) = u 0) (h2 : WittVector.map constantCoeff (z j₂) = u 1)
    (hz : ∀ v : CoordIndex (fun _ : Fin N => m + 1), v.1.1 ≠ j₁ → v.1.1 ≠ j₂ →
      (z v.1.1).coeff v.1.2 = C (t ^ ((m + 1) * p ^ v.1.2)) * X v) :
    (ev K (fun _ : Fin N => m + 1) z P).coeff b =
      t ^ ((m + 1) * offPairWeight m j₁ j₂ p b) * ev K (fun _ : Fin 2 => m + 1) u (pairSplitCoeff m j₁ j₂ K b P) := by
  rw [pairSplitCoeff]
  conv_lhs => rw [P.as_sum]
  conv_rhs => rw [P.as_sum]
  rw [map_sum, coeff_sum, map_sum, coeff_sum, map_sum, Finset.mul_sum]
  refine Finset.sum_congr rfl fun α hα => ?_
  have hMonomialSmul : monomial α (P.coeff α) = P.coeff α • monomial α (1 : K) := by
    rw [smul_monomial, smul_eq_mul, mul_one]
  rw [hMonomialSmul, map_smul, map_smul, coeff_smul, coeff_smul, map_smul, mul_smul_comm]
  congr 1
  have hsplit : monomial α (1 : K) = monomial (α.filter fun v => v.1.1 ≠ j₁ ∧ v.1.1 ≠ j₂) 1 *
      monomial (α.filter fun v => ¬(v.1.1 ≠ j₁ ∧ v.1.1 ≠ j₂)) 1 := by
    rw [monomial_mul, mul_one, Finsupp.filter_add_filter_not]
  have hout : ∀ v ∈ (α.filter fun v => v.1.1 ≠ j₁ ∧ v.1.1 ≠ j₂).support, v.1.1 ≠ j₁ ∧ v.1.1 ≠ j₂ := by
    intro v hWitness
    rw [Finsupp.support_filter, Finset.mem_filter] at hWitness
    exact hWitness.2
  have hBounds2 : ∀ v ∈ (α.filter fun v => ¬(v.1.1 ≠ j₁ ∧ v.1.1 ≠ j₂)).support, ¬(v.1.1 ≠ j₁ ∧ v.1.1 ≠ j₂) := by
    intro v hWitness
    rw [Finsupp.support_filter, Finset.mem_filter] at hWitness
    exact hWitness.2
  obtain ⟨q, hQAux, hQSpec⟩ := exists_binary_monomial_constant_eval (K := K) hNonzero u z h1 h2 _ hBounds2
  have hw : offPairWeight m j₁ j₂ p b ≤ offPairWeight m j₁ j₂ p (α.filter fun v => v.1.1 ≠ j₁ ∧ v.1.1 ≠ j₂) := by
    rw [coefficient_place_weight_filter]
    exact hBelowFind α hα
  rw [hsplit, map_mul, map_mul, ev_monomial_of_scaled_coordinates t z hz _ hout, split_off_binary_coordinates_monomial _ hout, hQAux,
    coeff_monomial_mul', coeff_monomial_mul', coeff_C]
  by_cases hle : (α.filter fun v => v.1.1 ≠ j₁ ∧ v.1.1 ≠ j₂) ≤ b
  · have heq : (α.filter fun v => v.1.1 ≠ j₁ ∧ v.1.1 ≠ j₂) = b := by
      refine le_antisymm hle (tsub_eq_zero_iff_le.1 ?_)
      refine eq_zero_of_coefficient_place_weight_zero (p := p) (j₁ := j₁) (j₂ := j₂)
        (fun v hWitness => hb v (Finsupp.support_tsub hWitness)) ?_
      have h4 : offPairWeight m j₁ j₂ p b = offPairWeight m j₁ j₂ p (α.filter fun v => v.1.1 ≠ j₁ ∧ v.1.1 ≠ j₂) +
          offPairWeight m j₁ j₂ p (b - α.filter fun v => v.1.1 ≠ j₁ ∧ v.1.1 ≠ j₂) := by
        conv_lhs => rw [← add_tsub_cancel_of_le hle]
        exact map_add (Finsupp.weight (offPairCoordWeight m j₁ j₂ p)) _ _
      omega
    subst heq
    rw [if_pos le_rfl, if_pos le_rfl, tsub_self, if_pos rfl, one_mul, ← constantCoeff_eq, hQSpec]
  · rw [if_neg hle, if_neg hle, map_zero, mul_zero]

private theorem binary_witt_variables_coeff {S : Type} [CommRing S] (v : CoordIndex fun _ : Fin N => m + 1) :
    (binaryWittVariables2 p S m j₁ j₂ v.1.1).coeff v.1.2 = if v.1.1 = j₁ ∨ v.1.1 = j₂ then X v else 0 := by
  simp only [binaryWittVariables2]
  split_ifs
  · exact AdditionPullback.witt_variable_coeff_of_lt v
  · exact WittVector.zero_coeff _ _ _

private theorem coeff_ev_binary_witt_variables_monomial {S : Type} [CommRing S] [Algebra K S]
    (J : WittMultiIndex fun _ : Fin N => m + 1) (I : WittMultiIndex fun _ : Fin 2 => m + 1) :
    (ev K (fun _ : Fin N => m + 1) (binaryWittVariables2 p S m j₁ j₂) (monomial J 1)).coeff
        (Finsupp.mapDomain (pairVariableEmbedding m j₁ j₂) I) =
      if J = Finsupp.mapDomain (pairVariableEmbedding m j₁ j₂) I then 1 else 0 := by
  rw [ev, aeval_monomial, map_one, one_mul, Finsupp.prod]
  simp only [binary_witt_variables_coeff]
  by_cases hIndexJ : ∀ v ∈ J.support, v.1.1 = j₁ ∨ v.1.1 = j₂
  · have e : ∏ v ∈ J.support, (if v.1.1 = j₁ ∨ v.1.1 = j₂ then X v else 0 :
        MvPolynomial (CoordIndex fun _ : Fin N => m + 1) S) ^ J v = monomial J 1 := by
      rw [← prod_X_pow_eq_monomial]
      exact Finset.prod_congr rfl fun v hWitness => by rw [if_pos (hIndexJ v hWitness)]
    rw [e, coeff_monomial]
  · push_neg at hIndexJ
    obtain ⟨v, hWitness, hv'⟩ := hIndexJ
    have hrange : v ∉ Set.range (pairVariableEmbedding m j₁ j₂) := by
      rintro ⟨w, rfl⟩
      have hσ : ∀ i : Fin 2, ![j₁, j₂] i = j₁ ∨ ![j₁, j₂] i = j₂ := by
        intro i
        fin_cases i <;> simp
      exact (hσ w.1.1).elim hv'.1 hv'.2
    have e0 : ∏ v ∈ J.support, (if v.1.1 = j₁ ∨ v.1.1 = j₂ then X v else 0 :
        MvPolynomial (CoordIndex fun _ : Fin N => m + 1) S) ^ J v = 0 :=
      Finset.prod_eq_zero hWitness (by rw [if_neg (not_or.2 hv'), zero_pow (Finsupp.mem_support_iff.1 hWitness)])
    rw [e0, if_neg]
    · simp
    intro e
    exact Finsupp.mem_support_iff.1 hWitness (by rw [e]; exact Finsupp.mapDomain_of_notMem_range _ _ hrange)

private theorem binary_witt_index_map_injective (hNonzero : j₁ ≠ j₂) :
    Function.Injective (pairVariableEmbedding m j₁ j₂ : CoordIndex (fun _ : Fin 2 => m + 1) → CoordIndex fun _ : Fin N => m + 1) := by
  intro v w h
  have h' := congrArg Subtype.val h
  simp only [pairVariableEmbedding, Prod.mk.injEq] at h'
  refine Subtype.ext (Prod.ext ?_ h'.2)
  have key : ∀ i i' : Fin 2, ![j₁, j₂] i = ![j₁, j₂] i' → i = i' := by
    intro i i' e
    fin_cases i <;> fin_cases i' <;> simp at e ⊢ <;> first | exact hNonzero e | exact hNonzero e.symm
  exact key _ _ h'.1

private theorem coeff_coeff_ev_binary_translation_eq {S : Type} [CommRing S] [Algebra K S]
    (z : CoordinateFamily p (Fin N) (MvPolynomial (CoordIndex fun _ : Fin N => m + 1) S)) (P : CoordPolynomial K fun _ : Fin N => m + 1)
    (b : WittMultiIndex fun _ : Fin N => m + 1) (I : WittMultiIndex fun _ : Fin 2 => m + 1) :
    ((ev K (fun _ : Fin N => m + 1) (translateByBinaryWittVariables p K S m j₁ j₂ z) P).coeff b).coeff
        (Finsupp.mapDomain (pairVariableEmbedding m j₁ j₂) I) =
      (ev K (fun _ : Fin N => m + 1) z (D p K (Finsupp.mapDomain (pairVariableEmbedding m j₁ j₂) I) P)).coeff b := by
  have key : ∀ (F : MvPolynomial (CoordIndex fun _ : Fin N => m + 1) S) (c : CoordPolynomial S fun _ : Fin N => m + 1),
      ((mapAlgHom (IsScalarTower.toAlgHom K S (CoordPolynomial S fun _ : Fin N => m + 1)) F *
        IsScalarTower.toAlgHom K (CoordPolynomial S fun _ : Fin N => m + 1)
          (MvPolynomial (CoordIndex fun _ : Fin N => m + 1) (CoordPolynomial S fun _ : Fin N => m + 1)) c).coeff b).coeff
          (Finsupp.mapDomain (pairVariableEmbedding m j₁ j₂) I) =
        F.coeff b * c.coeff (Finsupp.mapDomain (pairVariableEmbedding m j₁ j₂) I) := by
    intro F c
    rw [IsScalarTower.toAlgHom_apply, algebraMap_eq, mul_comm, coeff_C_mul, mapAlgHom_apply, coeff_map]
    simp only [RingHom.coe_coe, IsScalarTower.toAlgHom_apply, algebraMap_eq]
    rw [mul_comm, coeff_C_mul]
  rw [translateByBinaryWittVariables, ev_add_taylor _ _ P (s :=
      insert (Finsupp.mapDomain (pairVariableEmbedding m j₁ j₂) I) (wittAdditionPullback p _ K P).support)
    (Finset.subset_insert _ _), coeff_sum, coeff_sum,
    Finset.sum_eq_single_of_mem _ (Finset.mem_insert_self _ _)]
  · rw [← ev_map_eq, ← ev_map_eq, key, coeff_ev_binary_witt_variables_monomial, if_pos rfl, mul_one]
  · intro J _ hIndexJ
    rw [← ev_map_eq, ← ev_map_eq, key, coeff_ev_binary_witt_variables_monomial, if_neg hIndexJ, mul_zero]

private theorem coeff_ev_binary_translation_eq_ev_D {S : Type} [CommRing S] [Algebra K S] (hNonzero : j₁ ≠ j₂)
    (u : Fin 2 → WittVector p S) (I : WittMultiIndex fun _ : Fin 2 => m + 1) (Q : CoordPolynomial K fun _ : Fin 2 => m + 1) :
    (ev K (fun _ : Fin 2 => m + 1) (binaryWittTranslation p S m j₁ j₂ u) Q).coeff
        (Finsupp.mapDomain (pairVariableEmbedding m j₁ j₂) I) =
      ev K (fun _ : Fin 2 => m + 1) u (D p K I Q) := by
  rw [← coeff_ev_add_witt_variables_eq_ev_D2 u I Q, ← coeff_rename_mapDomain _ (binary_witt_index_map_injective hNonzero)]
  refine congrArg (fun F : CoordPolynomial S (fun _ : Fin N => m + 1) => F.coeff (Finsupp.mapDomain (pairVariableEmbedding m j₁ j₂) I)) ?_
  have h := ev_map_eq ((rename (pairVariableEmbedding m j₁ j₂)).restrictScalars K :
    (CoordPolynomial S fun _ : Fin 2 => m + 1) →ₐ[K] CoordPolynomial S fun _ : Fin N => m + 1)
    (CoordinateFamily.map (C : S →+* CoordPolynomial S fun _ : Fin 2 => m + 1) u + wittVariables p (fun _ : Fin 2 => m + 1) S) Q
  rw [AlgHom.restrictScalars_apply] at h
  rw [h]
  refine DFunLike.congr_fun (ev_eq_of_truncate_eq (p := p) (ι := Fin 2) (K := K) (dep := fun _ : Fin 2 => m + 1)
    (S := CoordPolynomial S fun _ : Fin N => m + 1) fun i => ?_) Q
  simp only [binaryWittTranslation, CoordinateFamily.map, Pi.add_apply]
  rw [map_add, map_add, map_add]
  congr 1
  · refine AdditionPullback.truncate_eq_iff_coeff.2 fun k _ => ?_
    simp [WittVector.map_coeff]
  · refine AdditionPullback.truncate_eq_iff_coeff.2 fun k hk => ?_
    have hσ : binaryWittVariables2 p S m j₁ j₂ (![j₁, j₂] i) = wittVariables p (fun _ : Fin N => m + 1) S (![j₁, j₂] i) := by
      simp only [binaryWittVariables2]
      rw [if_pos]
      fin_cases i <;> simp
    rw [hσ, WittVector.map_coeff, AdditionPullback.wittVariables_coeff (dep := fun _ : Fin N => m + 1) (l := ![j₁, j₂] i) hk,
      AdditionPullback.wittVariables_coeff (dep := fun _ : Fin 2 => m + 1) (l := i) hk]
    simp only [RingHom.coe_coe, AlgHom.coe_restrictScalars', rename_X]
    rfl

private theorem constant_coeff_binary_translation {S : Type} [CommRing S] [Algebra K S]
    (z : CoordinateFamily p (Fin N) (MvPolynomial (CoordIndex fun _ : Fin N => m + 1) S)) (l : Fin N) :
    WittVector.map constantCoeff (translateByBinaryWittVariables p K S m j₁ j₂ z l) =
      WittVector.map (C : S →+* CoordPolynomial S fun _ : Fin N => m + 1) (WittVector.map constantCoeff (z l)) +
        binaryWittVariables2 p S m j₁ j₂ l := by
  simp only [translateByBinaryWittVariables, Pi.add_apply, CoordinateFamily.map]
  rw [map_add]
  congr 1
  ext k
  simp [WittVector.map_coeff, mapAlgHom_apply, constantCoeff_map]

private theorem binary_translation_coeff_outside_pair {S : Type} [CommRing S] [Algebra K S]
    (z : CoordinateFamily p (Fin N) (MvPolynomial (CoordIndex fun _ : Fin N => m + 1) S)) (t : S)
    (hz : ∀ v : CoordIndex (fun _ : Fin N => m + 1), v.1.1 ≠ j₁ → v.1.1 ≠ j₂ →
      (z v.1.1).coeff v.1.2 = C (t ^ ((m + 1) * p ^ v.1.2)) * X v)
    (v : CoordIndex fun _ : Fin N => m + 1) (h1 : v.1.1 ≠ j₁) (h2 : v.1.1 ≠ j₂) :
    (translateByBinaryWittVariables p K S m j₁ j₂ z v.1.1).coeff v.1.2 =
      C ((C t : CoordPolynomial S fun _ : Fin N => m + 1) ^ ((m + 1) * p ^ v.1.2)) * X v := by
  have h0 : binaryWittVariables2 p S m j₁ j₂ v.1.1 = 0 := by
    simp only [binaryWittVariables2]
    exact if_neg (not_or.2 ⟨h1, h2⟩)
  simp only [translateByBinaryWittVariables, Pi.add_apply, CoordinateFamily.map]
  rw [h0, map_zero, add_zero, WittVector.map_coeff, hz v h1 h2]
  simp [mapAlgHom_apply]
end Extract

theorem minimal_weight_derivative_coeff : MinimalWeightDerivativeCoeffSpec := by
  intro p _ K _ S _ _ N m j₁ j₂ hNonzero P b hb hBelowFind u t z hZFirst hz2 hz I
  have hZSecondConstant : WittVector.map constantCoeff (z j₂) = u 1 := by
    rw [hz2]
    ext k
    simp [WittVector.map_coeff]
  have hE := minimal_weight_coeff_ev_eq_binary_eval (S := CoordPolynomial S fun _ : Fin N => m + 1) hNonzero P b hb hBelowFind
    (binaryWittTranslation p S m j₁ j₂ u) (C t) (translateByBinaryWittVariables p K S m j₁ j₂ z)
    (by rw [constant_coeff_binary_translation, hZFirst]; simp [binaryWittTranslation])
    (by rw [constant_coeff_binary_translation, hZSecondConstant]; simp [binaryWittTranslation])
    (fun v h1 h2 => binary_translation_coeff_outside_pair z t hz v h1 h2)
  rw [← coeff_coeff_ev_binary_translation_eq z P b I, hE, ← map_pow, coeff_C_mul, coeff_ev_binary_translation_eq_ev_D hNonzero u I]

end ArithmeticCore.Roth2.Subspace2
