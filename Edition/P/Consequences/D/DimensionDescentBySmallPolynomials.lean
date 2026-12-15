/- Reading edition
Iterates dimension reduction by bounded integer polynomials to construct a product
annihilating the image of an equivariant map from a divisible torsion group.
-/

module
public import P.Consequences.B.BoundedDimensionReducingPolynomials
public import P.Consequences.M.MahlerBoundsFromPolynomialExpansions
public import P.Consequences.L.LiftedAnnihilatorSizeBounds
public import P.Consequences.U.UniformBoundsForArithmeticPointActions

@[expose] public section

noncomputable section
namespace ArithmeticResults.LogCotangent2.PowerActionAnnihilatorStatement
open Polynomial nonzeroAnnihilatorOfDegreeBound coprimeAnnihilatorUpgrade

theorem coprime_powers_sub_one_one : coprimeToCyclotomic 1 := fun _ _ => ⟨1, 0, 1, one_ne_zero, by simp⟩

theorem coprime_powers_sub_one_mul {P Q : ℤ[X]} (hP : coprimeToCyclotomic P) (hQ : coprimeToCyclotomic Q) :
    coprimeToCyclotomic (P * Q) := by
  intro j hj
  obtain ⟨a, b, R, hR, h⟩ := hP j hj
  obtain ⟨a', b', R', hR', h'⟩ := hQ j hj
  refine ⟨a * a', a * P * b' + b * (a' * Q) + b * b' * (X ^ j - 1), R * R', mul_ne_zero hR hR', ?_⟩
  rw [C_mul, ← h, ← h']
  ring

theorem coprime_powers_sub_one_of_dvd {P Q : ℤ[X]} (hP : coprimeToCyclotomic P) (hQ : Q ∣ P) : coprimeToCyclotomic Q := by
  obtain ⟨Q', rfl⟩ := hQ
  intro j hj
  obtain ⟨a, b, R, hR, h⟩ := hP j hj
  exact ⟨a * Q', b, R, hR, by rw [← h]; ring⟩

theorem ne_zero_of_coprime_powers_sub_one {P : ℤ[X]} (hP : coprimeToCyclotomic P) : P ≠ 0 := by
  rintro rfl
  obtain ⟨a, b, R, hR, h⟩ := hP 1 one_ne_zero
  have := congrArg (eval 1) h
  simp at this
  exact hR this.symm

theorem coprime_powers_sub_one_list_prod (l : List ℤ[X]) (h : ∀ P ∈ l, coprimeToCyclotomic P) : coprimeToCyclotomic l.prod := by
  induction l with
  | nil => exact coprime_powers_sub_one_one
  | cons P l ih =>
    rw [List.prod_cons]
    exact coprime_powers_sub_one_mul (h P List.mem_cons_self) (ih fun Q hQ => h Q (List.mem_cons_of_mem _ hQ))

theorem exists_zsmul_eq_of_divisible {W : Type} [AddCommGroup W] (hDivEq2 : isDivisibleSubgroup (⊤ : AddSubgroup W)) {R : ℤ} (hR : R ≠ 0)
    (w : W) : ∃ w', R • w' = w := by
  obtain ⟨w', -, hw'⟩ := hDivEq2 R.natAbs (Int.natAbs_ne_zero.2 hR) w (AddSubgroup.mem_top w)
  rcases Int.natAbs_eq R with e | e
  · exact ⟨w', by rw [e, natCast_zsmul]; exact hw'⟩
  · exact ⟨-w', by rw [e, smul_neg, neg_zsmul, neg_neg, natCast_zsmul]; exact hw'⟩

def Small2 (g : ℕ) (P : ℤ[X]) : Prop :=
  coprimeToCyclotomic P ∧ P.natDegree ≤ 16 * g ^ 3 ∧
    (P.map (Int.castRingHom ℂ)).mahlerMeasure ≤ 2 ^ (1 + 16 * g ^ 3 * (16 * g ^ 3))

variable {κ : Type} [Field κ] [IsAlgClosed κ] {r n : ℕ}
  {law : Fin n → Fin (r + 1) → MvPolynomial (Fin (r + 1) ⊕ Fin (r + 1)) κ} {V : Type} [AddCommGroup V]
  (c : ProjectiveGroupCoords law V)

omit [IsAlgClosed κ] in
theorem irreducible_dvd_expand_of_dim_drop (π : Module.End ℤ V) {W : Type} [AddCommGroup W] (s : Module.End ℤ W) (φ : W →+ V)
    (hφ : ∀ w, φ (s w) = π (φ w)) (hDivEq2 : isDivisibleSubgroup (⊤ : AddSubgroup W)) {F₀ : ℤ[X]}
    (hF₀ : Irreducible (F₀.map (Int.castRingHom ℚ))) (hVanish2 : ∀ w, aeval π F₀ (φ w) = 0) {J : ℕ} {ψ : ℤ[X]}
    (hψ : dim c (⇑(aeval (π ^ J) ψ) '' Set.range φ) < dim c (Set.range φ)) :
    F₀.map (Int.castRingHom ℚ) ∣ (expand ℤ J ψ).map (Int.castRingHom ℚ) := by
  by_contra hnd
  obtain ⟨a', b', hab⟩ := (Irreducible.coprime_iff_not_dvd hF₀).2 hnd
  obtain ⟨a, haAux7, hka, ha⟩ := exists_int_polynomial_clear_denoms a'
  obtain ⟨b, hFirstCoord2, hKindsBound, hb⟩ := exists_int_polynomial_clear_denoms b'
  rw [algebraMap_int_eq] at ha hb
  have hinj : Function.Injective (Polynomial.map (Int.castRingHom ℚ)) := map_injective _ (Int.castRingHom ℚ).injective_int
  have hrel : F₀ * (C hFirstCoord2 * a) + expand ℤ J ψ * (C haAux7 * b) = C (haAux7 * hFirstCoord2) := by
    apply hinj
    simp only [Polynomial.map_add, Polynomial.map_mul, Polynomial.map_C, ha, hb, map_mul]
    linear_combination (C (Int.castRingHom ℚ haAux7) * C (Int.castRingHom ℚ hFirstCoord2)) * hab
  have hsub : Set.range φ ⊆ ⇑(aeval (π ^ J) ψ) '' Set.range φ := by
    rintro _ ⟨w, rfl⟩
    obtain ⟨w', rfl⟩ := exists_zsmul_eq_of_divisible hDivEq2 (mul_ne_zero hka hKindsBound) w
    refine ⟨φ (aeval s (C haAux7 * b) w'), ⟨_, rfl⟩, ?_⟩
    have e1 := congrArg (fun P => aeval π P (φ w')) hrel
    simp only [map_add, LinearMap.add_apply] at e1
    rw [map_mul (aeval π) F₀, map_mul (aeval π) (expand ℤ J ψ), Module.End.mul_apply, Module.End.mul_apply,
      aeval_C, Module.algebraMap_end_apply] at e1
    rw [aeval_end_commutes_with_add_hom s π φ hφ (C hFirstCoord2 * a) w', hVanish2, zero_add,
        aeval_end_commutes_with_add_hom s π φ hφ (C haAux7 * b) w',
      expand_aeval] at e1
    rw [e1, map_zsmul]
  have hsup : ⇑(aeval (π ^ J) ψ) '' Set.range φ ⊆ Set.range φ := by
    rintro _ ⟨_, ⟨w, rfl⟩, rfl⟩
    exact ⟨aeval s (expand ℤ J ψ) w, by rw [← aeval_end_commutes_with_add_hom s π φ hφ, expand_aeval]⟩
  rw [Set.Subset.antisymm hsup hsub] at hψ
  exact lt_irrefl _ hψ

omit [IsAlgClosed κ] in
theorem dim_drop_of_annihilated_image (hIndexWeightEq : rationalSubfieldDegreeBound) {q : ℕ} (π : Module.End ℤ V)
    (hπ : ∀ v x, c.Has v x → c.Has (π v) fun l => x l ^ q) {W : Type} [AddCommGroup W] (s : Module.End ℤ W)
    (φ : W →+ V) (hφ : ∀ w, φ (s w) = π (φ w)) (hDivEq2 : isDivisibleSubgroup (⊤ : AddSubgroup W))
    (hTorsion2 : ∀ w : W, IsOfFinAddOrder w) (F₀ Q : ℤ[X]) (hVanish2 : ∀ w, aeval π F₀ (aeval π Q (φ w)) = 0)
    (hNonzero : ∃ w, aeval π Q (φ w) ≠ 0) : dim c (⇑(aeval π F₀) '' Set.range φ) < dim c (Set.range φ) := by
  obtain ⟨CA, -, hCA⟩ := dim_image_lt_of_large_kernel_order c hIndexWeightEq φ
  obtain ⟨M, hMBound, hM⟩ := polyRepresentable_aeval_endo c π hπ
  obtain ⟨CK, hCKPos, hCK⟩ := hM F₀.natDegree
  set e := ∑ i ∈ F₀.support, (F₀.coeff i).natAbs
  have he : ∀ i, |F₀.coeff i| < 2 ^ e := by
    intro i
    have h1 : (F₀.coeff i).natAbs ≤ e := by
      by_cases hi : i ∈ F₀.support
      · exact Finset.single_le_sum (f := fun i => (F₀.coeff i).natAbs) (fun _ _ => Nat.zero_le _) hi
      · rw [notMem_support_iff.1 hi]
        simp
    have h2 : (F₀.coeff i).natAbs < 2 ^ e := h1.trans_lt Nat.lt_two_pow_self
    rw [Int.abs_eq_natAbs]
    exact_mod_cast h2
  have hD : 0 < CK * M ^ e := Nat.mul_pos hCKPos (pow_pos hMBound _)
  obtain ⟨l, b, w₀, hl, -, -, hValEq⟩ := exists_primary_torsion_order_witness ((aeval π Q).toAddMonoidHom.comp φ) hTorsion2 hNonzero
  set k := CA * (CK * M ^ e) ^ dim c (Set.range φ)
  obtain ⟨w, -, hw⟩ := hDivEq2 (l ^ k) (pow_ne_zero _ hl.ne_zero) w₀ (AddSubgroup.mem_top _)
  refine hCA (CK * M ^ e) (aeval π F₀).toAddMonoidHom hD (hCK e F₀ le_rfl he) (aeval π Q (φ w))
    ⟨aeval s Q w, (aeval_end_commutes_with_add_hom s π φ hφ Q w).symm⟩ (hVanish2 w) ?_
  exact (Nat.lt_two_pow_self.trans_le (Nat.pow_le_pow_left hl.two_le k)).trans (hValEq k w hw)
theorem exists_triangular_factorization (hIndexWeightEq : rationalSubfieldDegreeBound) {g q : ℕ} (hq : 2 ≤ q)
    (hrq : r + q ≤ g) (hDistEq : lawDegree law ≤ g)
    (π : Module.End ℤ V) (hπ : ∀ v x, c.Has v x → c.Has (π v) fun l => x l ^ q) {W : Type} [AddCommGroup W]
    (s : Module.End ℤ W) (f : W →+ V) (hf : ∀ w, f (s w) = π (f w)) (hDivEq2 : isDivisibleSubgroup (⊤ : AddSubgroup W))
    (hTorsion2 : ∀ w : W, IsOfFinAddOrder w) (hfin : ∀ m : ℕ, m ≠ 0 → {w : W | m • w = 0}.Finite) {parameterProductMaximum : ℕ}
    (hCAux5 : ∀ m : ℕ, m ≠ 0 → {w : W | m • w = 0}.ncard ≤ parameterProductMaximum * m ^ g) (h : ℤ[X])
    (hNonzero : ∃ w, aeval π h (f w) ≠ 0) : ∃ P : ℤ[X], Small2 g P ∧
      dim c (Set.range fun w => aeval π (P * h) (f w)) < dim c (Set.range fun w => aeval π h (f w)) := by
  classical
  set g₁ : W →+ V := (aeval π h).toAddMonoidHom.comp f with hg₁
  have hFirstEquivariant : ∀ w, g₁ (s w) = π (g₁ w) := fun w => by
    change aeval π h (f (s w)) = π (aeval π h (f w))
    rw [hf]
    exact aeval_end_commutes_with_add_hom π π π.toAddMonoidHom (fun _ => rfl) h (f w)
  obtain ⟨w₁, hw₁⟩ := hNonzero
  have hex : ∃ k, ∃ F : ℤ[X], coprimeToCyclotomic F ∧ F.natDegree = k ∧ ∀ w, aeval π F (g₁ w) = 0 := by
    obtain ⟨F, hF, hComm⟩ :=
      annihilator_reduction (assemble_torsion_dimension_descent hIndexWeightEq) κ r n law V c q π hq hπ W s
          g₁ hFirstEquivariant hDivEq2 hTorsion2 hfin
    exact ⟨_, F, hF, rfl, hComm⟩
  obtain ⟨hFLe3, hFAux2, hPolynomialBound4, hPolynomialSpec3⟩ := Nat.find_spec hex
  have hMin2 : ∀ G : ℤ[X], coprimeToCyclotomic G → (∀ w, aeval π G (g₁ w) = 0) → hFLe3.natDegree ≤ G.natDegree :=
    fun G hG hEvalZero2 => by rw [hPolynomialBound4]; exact Nat.find_min' hex ⟨G, hG, rfl, hEvalZero2⟩
  have hPolyNeZero6 : hFLe3 ≠ 0 := ne_zero_of_coprime_powers_sub_one hFAux2
  have hDegreeAux3 : hFLe3.natDegree ≠ 0 := by
    intro h0
    obtain ⟨a, ha⟩ := natDegree_eq_zero.1 h0
    have ha0 : a ≠ 0 := by rintro rfl; exact hPolyNeZero6 (by rw [← ha, C_0])
    obtain ⟨w', rfl⟩ := exists_zsmul_eq_of_divisible hDivEq2 ha0 w₁
    apply hw₁
    have h1 := hPolynomialSpec3 w'
    rw [← ha, aeval_C, Module.algebraMap_end_apply] at h1
    rw [map_zsmul, map_zsmul]
    exact h1
  have hPrimPartNonunit : ¬ IsUnit hFLe3.primPart := fun hu =>
    hDegreeAux3 (by rw [← natDegree_primPart]; exact natDegree_eq_zero_of_isUnit hu)
  obtain ⟨F₀, hFactorIrreducible, Q', hQ'⟩ := WfDvdMonoid.exists_irreducible_factor hPrimPartNonunit (isPrimitive_primPart hFLe3).ne_zero
  have hFactorDegreeNeZero : F₀.natDegree ≠ 0 := by
    intro h0
    obtain ⟨p, rfl⟩ := natDegree_eq_zero.1 h0
    exact hFactorIrreducible.not_isUnit (isUnit_C.2 (isPrimitive_primPart hFLe3 p ⟨Q', hQ'⟩))
  have hFactorPrimitive : F₀.IsPrimitive := hFactorIrreducible.isPrimitive hFactorDegreeNeZero
  set Q := C hFLe3.content * Q'
  have hNondegFQ : hFLe3 = F₀ * Q := by
    conv_lhs => rw [eq_C_content_mul_primPart hFLe3, hQ']
    ring
  have hQNonneg : Q ≠ 0 := fun h0 => hPolyNeZero6 (by rw [hNondegFQ, h0, mul_zero])
  have hDegBound2 : Q.natDegree < hFLe3.natDegree := by
    rw [hNondegFQ, natDegree_mul hFactorPrimitive.ne_zero hQNonneg]
    omega
  have hQp : coprimeToCyclotomic Q := coprime_powers_sub_one_of_dvd hFAux2 ⟨F₀, by rw [hNondegFQ, mul_comm]⟩
  have hFactorSpec3 : coprimeToCyclotomic F₀ := coprime_powers_sub_one_of_dvd hFAux2 ⟨Q, hNondegFQ⟩
  have hNeZeroQ : ∃ w, aeval π Q (g₁ w) ≠ 0 := by
    by_contra! hz
    exact absurd (hMin2 Q hQp hz) (not_le.2 hDegBound2)
  have hVanish2 : ∀ w, aeval π F₀ (aeval π Q (g₁ w)) = 0 := fun w => by
    rw [← Module.End.mul_apply, ← map_mul, ← hNondegFQ]
    exact hPolynomialSpec3 w
  set g₂ : W →+ V := (aeval π Q).toAddMonoidHom.comp g₁
  have hSecondEquivariant : ∀ w, g₂ (s w) = π (g₂ w) := fun w => by
    change aeval π Q (g₁ (s w)) = π (aeval π Q (g₁ w))
    rw [hFirstEquivariant]
    exact aeval_end_commutes_with_add_hom π π π.toAddMonoidHom (fun _ => rfl) Q (g₁ w)
  obtain ⟨C₀, hC₀⟩ := exists_bounded_dim_drop_polynomial c hIndexWeightEq hq hrq hDistEq π hπ s g₂ hSecondEquivariant
      hDivEq2 hTorsion2 hfin hCAux5 hNeZeroQ
  have hirr : Irreducible (F₀.map (Int.castRingHom ℚ)) := by
    rw [← algebraMap_int_eq]
    exact hFactorPrimitive.irreducible_iff_irreducible_map_fraction_map.1 hFactorIrreducible
  obtain ⟨hd, hM⟩ := degree_mahler_bounds_of_expand_dvd hFactorPrimitive fun J hIndexJ => by
    obtain ⟨ψ, hPsiNonneg, hPsiSmooth4, hPsiDiff, hψ⟩ := hC₀ J hIndexJ
    exact ⟨ψ, hPsiNonneg, hPsiSmooth4, hPsiDiff, irreducible_dvd_expand_of_dim_drop c π s g₂ hSecondEquivariant hDivEq2 hirr hVanish2 hψ⟩
  refine ⟨F₀, ⟨hFactorSpec3, hd, hM⟩, ?_⟩
  have hrange : (Set.range fun w => aeval π (F₀ * h) (f w)) = ⇑(aeval π F₀) '' Set.range g₁ := by
    rw [← Set.range_comp]
    congr 1
    funext w
    change aeval π (F₀ * h) (f w) = aeval π F₀ (aeval π h (f w))
    rw [map_mul, Module.End.mul_apply]
  rw [hrange]
  exact dim_drop_of_annihilated_image c hIndexWeightEq π hπ s g₁ hFirstEquivariant hDivEq2 hTorsion2 F₀ Q hVanish2 hNeZeroQ

theorem exists_small_annihilating_product (hIndexWeightEq : rationalSubfieldDegreeBound) {g q : ℕ} (hq :
    2 ≤ q) (hrq : r + q ≤ g) (hDistEq : lawDegree law ≤ g)
    (π : Module.End ℤ V) (hπ : ∀ v x, c.Has v x → c.Has (π v) fun l => x l ^ q) {W : Type} [AddCommGroup W]
    (s : Module.End ℤ W) (f : W →+ V) (hf : ∀ w, f (s w) = π (f w)) (hDivEq2 : isDivisibleSubgroup (⊤ : AddSubgroup W))
    (hTorsion2 : ∀ w : W, IsOfFinAddOrder w) (hfin : ∀ m : ℕ, m ≠ 0 → {w : W | m • w = 0}.Finite) {parameterProductMaximum : ℕ}
    (hCAux5 : ∀ m : ℕ, m ≠ 0 → {w : W | m • w = 0}.ncard ≤ parameterProductMaximum * m ^ g) :
    ∀ (d : ℕ) (l : List ℤ[X]), (∀ P ∈ l, Small2 g P) → dim c (Set.range fun w => aeval π l.prod (f w)) ≤ d →
      ∃ l' : List ℤ[X], (∀ P ∈ l', Small2 g P) ∧ l'.length ≤ l.length + d + 1 ∧ ∀ w, aeval π l'.prod (f w) = 0 := by
  intro d
  induction d with
  | zero =>
    intro l hl hd
    by_cases hz : ∀ w, aeval π l.prod (f w) = 0
    · exact ⟨l, hl, by omega, hz⟩
    push Not at hz
    obtain ⟨P, -, hP⟩ := exists_triangular_factorization c hIndexWeightEq hq hrq hDistEq π hπ s f hf hDivEq2
        hTorsion2 hfin hCAux5 l.prod hz
    omega
  | succ d ih =>
    intro l hl hd
    by_cases hz : ∀ w, aeval π l.prod (f w) = 0
    · exact ⟨l, hl, by omega, hz⟩
    push Not at hz
    obtain ⟨P, hPs, hP⟩ := exists_triangular_factorization c hIndexWeightEq hq hrq hDistEq π hπ s f hf hDivEq2
        hTorsion2 hfin hCAux5 l.prod hz
    obtain ⟨l', hl', hlen, hk⟩ := ih (P :: l) (fun Q hQ => by
      rcases List.mem_cons.1 hQ with rfl | hQ
      · exact hPs
      · exact hl Q hQ) (by rw [List.prod_cons]; omega)
    exact ⟨l', hl', by simp only [List.length_cons] at hlen; omega, hk⟩

omit [IsAlgClosed κ] in
open Classical in
theorem dim_le_succ (A : Set V) : dim c A ≤ r + 1 := by
  unfold dim
  exact Nat.findGreatest_le _

end ArithmeticResults.LogCotangent2.PowerActionAnnihilatorStatement

namespace ArithmeticResults.LogCotangent2
open Polynomial PowerActionAnnihilatorStatement

theorem bounded_annihilator_of_degree_bound : PowerActionAnnihilatorStatement := by
  intro hIndexWeightEq G G' hIndexJ g κ _ _ r n law V _ c q π hq hrq hLawBound hπ W _ s f hf hDivEq2 hTorsion2 hfin
      ⟨parameterProductMaximum, hCAux5⟩
  have hDistEq : nonzeroAnnihilatorOfDegreeBound.lawDegree law ≤ g := Finset.sup_le fun p _ => hLawBound p.1 p.2
  obtain ⟨l, hl, hlen, hVanish2⟩ := exists_small_annihilating_product c hIndexWeightEq hq hrq hDistEq π hπ s
      f hf hDivEq2 hTorsion2 hfin hCAux5 (r + 1) []
    (by simp) (dim_le_succ c _)
  have hg : l.length ≤ g := by simp only [List.length_nil] at hlen; omega
  obtain ⟨hd, hCoeffBound⟩ := list_prod_degree_coeff_bounds l hg fun P hP => (hl P hP).2
  obtain ⟨hJAux2, hWitness2⟩ := degree_and_power_bounds_of_iterated_lift hIndexJ g
  exact ⟨l.prod, coprime_powers_sub_one_list_prod l fun P hP => (hl P hP).1, ⟨hd.trans hJAux2, fun i => (hCoeffBound i).trans hWitness2⟩,
    hVanish2⟩

end ArithmeticResults.LogCotangent2
