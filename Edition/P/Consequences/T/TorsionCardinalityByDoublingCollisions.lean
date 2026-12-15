/- Reading edition
Converts a uniform torsion order bound into a cardinality bound by counting roots of
nonzero doubling collision polynomials and distinguishing points by the sign of y.
-/

module

public import P.Consequences.E.EllipticHeightAndTorsionReductions

public section

noncomputable section

namespace ArithmeticResults

open Polynomial WeierstrassCurve

private theorem duplication_map_smul2 {R : Type} [CommRing R] (A B : ℤ) (c : R) (v : Fin 2 → R) :
    duplicationForms A B (c • v) = c ^ 4 • duplicationForms A B v := by
  ext k
  fin_cases k <;> simp [duplicationForms] <;> ring

private theorem duplication_map {R S : Type} [CommRing R] [CommRing S] (A B : ℤ) (f : R →+* S)
    (v : Fin 2 → R) : duplicationForms A B (f ∘ v) = f ∘ duplicationForms A B v := by
  ext k
  fin_cases k <;> simp [duplicationForms, map_ofNat]

private theorem duplication_iterate_map {R S : Type} [CommRing R] [CommRing S] (A B : ℤ)
    (f : R →+* S) (v : Fin 2 → R) (i : ℕ) :
    (duplicationForms A B)^[i] (f ∘ v) = f ∘ (duplicationForms A B)^[i] v := by
  induction i with
  | zero => rfl
  | succ i ih =>
    rw [Function.iterate_succ_apply', Function.iterate_succ_apply', ih, duplication_map]

private theorem two_pow_smul_xRep_eq_smul_iterate (hD : DuplicationXRepFormula) {A B : ℤ} (hAB : shortDiscriminantFactor A B ≠ 0)
    (P : ShortCurvePoint A B) (i : ℕ) :
    ∃ s : ℚ, s ≠ 0 ∧ ((2 ^ i) • P).xRep = s • (duplicationForms A B)^[i] P.xRep := by
  induction i with
  | zero => exact ⟨1, one_ne_zero, by simp⟩
  | succ i ih =>
    obtain ⟨s, hs, hi⟩ := ih
    obtain ⟨t, ht, h2⟩ := hD A B hAB ((2 ^ i) • P)
    refine ⟨t * s ^ 4, mul_ne_zero ht (pow_ne_zero 4 hs), ?_⟩
    rw [pow_succ', mul_nsmul', h2, hi, duplication_map_smul2, Function.iterate_succ_apply', smul_smul]

private def duplicationPolys (A B : ℤ) (i : ℕ) : Fin 2 → ℚ[X] :=
  (duplicationForms A B)^[i] ![X, 1]

private theorem duplicationPolys_succ (A B : ℤ) (i : ℕ) :
    duplicationPolys A B (i + 1) = duplicationForms A B (duplicationPolys A B i) :=
  Function.iterate_succ_apply' _ _ _

private theorem duplicationPolys_eval (A B : ℤ) (i : ℕ) (x : ℚ) (k : Fin 2) :
    (duplicationPolys A B i k).eval x = (duplicationForms A B)^[i] ![x, 1] k := by
  have h : (evalRingHom x) ∘ ![X, (1 : ℚ[X])] = ![x, 1] := by
    ext k
    fin_cases k <;> simp
  rw [← h, duplication_iterate_map]
  rfl

private theorem natDegree_sub_sub_add_le {p q r s : ℚ[X]} {n : ℕ} (hp : p.natDegree ≤ n)
    (hq : q.natDegree ≤ n) (hr : r.natDegree ≤ n) (hs : s.natDegree ≤ n) :
    (p - q - r + s).natDegree ≤ n :=
  (natDegree_add_le _ _).trans (max_le ((natDegree_sub_le _ _).trans
    (max_le ((natDegree_sub_le _ _).trans (max_le hp hq)) hr)) hs)

private theorem duplicationPolys_degree_and_coeff (A B : ℤ) (i : ℕ) :
    (duplicationPolys A B i 0).natDegree ≤ 4 ^ i ∧ (duplicationPolys A B i 0).coeff (4 ^ i) = 1 ∧
      (duplicationPolys A B i 1).natDegree ≤ 4 ^ i - 1 ∧
      (duplicationPolys A B i 1).coeff (4 ^ i - 1) = 4 ^ i := by
  induction i with
  | zero => simp [duplicationPolys]
  | succ i ih =>
    obtain ⟨hu, hu1, hWitness, hv1⟩ := ih
    have hD : 1 ≤ 4 ^ i := Nat.one_le_pow _ _ (by norm_num)
    have hD' : 4 ^ (i + 1) = 4 * 4 ^ i := pow_succ' 4 i
    have requiredDegree : ((A : ℚ[X])).natDegree ≤ 0 := (natDegree_intCast A).le
    have hB10 : ((B : ℚ[X])).natDegree ≤ 0 := (natDegree_intCast B).le
    have hTwoAAux : (2 * (A : ℚ[X])).natDegree ≤ 0 := by compute_degree
    have hEightBDegree : (8 * (B : ℚ[X])).natDegree ≤ 0 := by compute_degree
    have hASqDegree : ((A : ℚ[X]) ^ 2).natDegree ≤ 0 := by compute_degree
    have hFirstTerm : (4 : ℚ[X]).natDegree ≤ 0 := by compute_degree
    rw [duplicationPolys_succ]
    simp only [duplicationForms, Matrix.cons_val_zero, Matrix.cons_val_one]
    set u := duplicationPolys A B i 0
    set v := duplicationPolys A B i 1
    have t1 : (u ^ 4).natDegree ≤ 4 * 4 ^ i := natDegree_pow_le_of_le 4 hu
    have t2 : (2 * (A : ℚ[X]) * u ^ 2 * v ^ 2).natDegree ≤ 4 * 4 ^ i - 1 :=
      (natDegree_mul_le_of_le (natDegree_mul_le_of_le hTwoAAux (natDegree_pow_le_of_le 2 hu))
        (natDegree_pow_le_of_le 2 hWitness)).trans (by omega)
    have hEstimate13 : (8 * (B : ℚ[X]) * u * v ^ 3).natDegree ≤ 4 * 4 ^ i - 1 :=
      (natDegree_mul_le_of_le (natDegree_mul_le_of_le hEightBDegree hu)
        (natDegree_pow_le_of_le 3 hWitness)).trans (by omega)
    have zilber_pink_of_orthogonal_to_both : ((A : ℚ[X]) ^ 2 * v ^ 4).natDegree ≤ 4 * 4 ^ i - 1 :=
      (natDegree_mul_le_of_le hASqDegree (natDegree_pow_le_of_le 4 hWitness)).trans (by omega)
    have two_mul_dist_le_of_geodesics : ((A : ℚ[X]) * u * v ^ 2).natDegree ≤ 3 * 4 ^ i - 1 :=
      (natDegree_mul_le_of_le (natDegree_mul_le_of_le requiredDegree hu)
        (natDegree_pow_le_of_le 2 hWitness)).trans (by omega)
    have hMul7 : ((B : ℚ[X]) * v ^ 3).natDegree ≤ 3 * 4 ^ i - 1 :=
      (natDegree_mul_le_of_le hB10 (natDegree_pow_le_of_le 3 hWitness)).trans (by omega)
    have hw : (u ^ 3 + (A : ℚ[X]) * u * v ^ 2 + (B : ℚ[X]) * v ^ 3).natDegree ≤ 3 * 4 ^ i :=
      natDegree_add_le_of_degree_le (natDegree_add_le_of_degree_le
        (natDegree_pow_le_of_le 3 hu) (two_mul_dist_le_of_geodesics.trans (by omega))) (hMul7.trans (by omega))
    have hw1 : (u ^ 3 + (A : ℚ[X]) * u * v ^ 2 + (B : ℚ[X]) * v ^ 3).coeff (3 * 4 ^ i) = 1 := by
      rw [coeff_add, coeff_add, coeff_pow_of_natDegree_le hu, hu1,
        coeff_eq_zero_of_natDegree_lt (two_mul_dist_le_of_geodesics.trans_lt (by omega)),
        coeff_eq_zero_of_natDegree_lt (hMul7.trans_lt (by omega))]
      norm_num
    have h4v : (4 * v).natDegree ≤ 4 ^ i - 1 :=
      (natDegree_mul_le_of_le hFirstTerm hWitness).trans (by omega)
    have hFourVCoeff : (4 * v).coeff (4 ^ i - 1) = 4 * 4 ^ i := by
      rw [coeff_ofNat_mul, hv1]
    rw [hD']
    refine ⟨natDegree_sub_sub_add_le t1 (t2.trans (by omega)) (hEstimate13.trans (by omega))
      (zilber_pink_of_orthogonal_to_both.trans (by omega)), ?_, (natDegree_mul_le_of_le h4v hw).trans (by omega), ?_⟩
    · rw [coeff_add, coeff_sub, coeff_sub, coeff_pow_of_natDegree_le hu, hu1,
        coeff_eq_zero_of_natDegree_lt (t2.trans_lt (by omega)),
        coeff_eq_zero_of_natDegree_lt (hEstimate13.trans_lt (by omega)),
        coeff_eq_zero_of_natDegree_lt (zilber_pink_of_orthogonal_to_both.trans_lt (by omega))]
      norm_num
    · rw [show 4 * 4 ^ i - 1 = (4 ^ i - 1) + 3 * 4 ^ i by omega,
        coeff_mul_add_eq_of_natDegree_le h4v hw, hFourVCoeff, hw1]
      ring

private def collisionPoly (A B : ℤ) (a b : ℕ) : ℚ[X] :=
  duplicationPolys A B b 0 * duplicationPolys A B a 1 - duplicationPolys A B b 1 * duplicationPolys A B a 0

private theorem collisionPoly_natDegree_le (A B : ℤ) {a b : ℕ} (hab : a < b) :
    (collisionPoly A B a b).natDegree ≤ 2 * 4 ^ b := by
  obtain ⟨hua, -, hva, -⟩ := duplicationPolys_degree_and_coeff A B a
  obtain ⟨hUpperBound7, -, hvb, -⟩ := duplicationPolys_degree_and_coeff A B b
  have hle : 4 ^ a ≤ 4 ^ b := Nat.pow_le_pow_right (by norm_num) hab.le
  exact (natDegree_sub_le_of_le (natDegree_mul_le_of_le hUpperBound7 hva)
    (natDegree_mul_le_of_le hvb hua)).trans (max_le (by omega) (by omega))

private theorem collisionPoly_ne_zero (A B : ℤ) {a b : ℕ} (hab : a < b) :
    collisionPoly A B a b ≠ 0 := by
  obtain ⟨hua, hUaCoeff, hva, hVaCoeff⟩ := duplicationPolys_degree_and_coeff A B a
  obtain ⟨hUpperBound7, hUbWeight, hvb, hValB⟩ := duplicationPolys_degree_and_coeff A B b
  have ha : 1 ≤ 4 ^ a := Nat.one_le_pow _ _ (by norm_num)
  have hb : 1 ≤ 4 ^ b := Nat.one_le_pow _ _ (by norm_num)
  have e : 4 ^ b + (4 ^ a - 1) = (4 ^ b - 1) + 4 ^ a := by omega
  intro h
  have hc := congrArg (fun p : ℚ[X] => p.coeff (4 ^ b + (4 ^ a - 1))) h
  simp only [collisionPoly, coeff_sub, coeff_zero] at hc
  rw [coeff_mul_add_eq_of_natDegree_le hUpperBound7 hva, e, coeff_mul_add_eq_of_natDegree_le hvb hua,
    hUbWeight, hVaCoeff, hValB, hUaCoeff] at hc
  have hlt : (4 : ℚ) ^ a < 4 ^ b := pow_lt_pow_right₀ (by norm_num) hab
  linarith

private theorem collisionPoly_eval_eq_zero (hD : DuplicationXRepFormula) {A B : ℤ} (hAB : shortDiscriminantFactor A B ≠ 0)
    {x y : ℚ} (h : (shortWeierstrassCurve A B).toAffine.Nonsingular x y) {a b : ℕ}
    (hab : (2 ^ a) • (Affine.Point.some x y h : ShortCurvePoint A B) =
      (2 ^ b) • Affine.Point.some x y h) :
    (collisionPoly A B a b).eval x = 0 := by
  obtain ⟨s, -, hsa⟩ := two_pow_smul_xRep_eq_smul_iterate hD hAB (Affine.Point.some x y h) a
  obtain ⟨t, ht, htBound5⟩ := two_pow_smul_xRep_eq_smul_iterate hD hAB (Affine.Point.some x y h) b
  rw [hab, htBound5, Affine.Point.xRep_some] at hsa
  have h0 := congrFun hsa 0
  have h1 := congrFun hsa 1
  simp only [Pi.smul_apply, smul_eq_mul] at h0 h1
  simp only [collisionPoly, eval_sub, eval_mul, duplicationPolys_eval]
  have hm : t * ((duplicationForms A B)^[b] ![x, 1] 0 * (duplicationForms A B)^[a] ![x, 1] 1 -
      (duplicationForms A B)^[b] ![x, 1] 1 * (duplicationForms A B)^[a] ![x, 1] 0) = 0 := by
    linear_combination (duplicationForms A B)^[a] ![x, 1] 1 * h0 - (duplicationForms A B)^[a] ![x, 1] 0 * h1
  exact (mul_eq_zero.mp hm).resolve_left ht

private theorem exists_doubling_collision_of_order_le {G : Type*} [AddMonoid G] {P : G}
    (hP : IsOfFinAddOrder P) {N : ℕ} (hN : addOrderOf P ≤ N) :
    ∃ a b : ℕ, a < b ∧ b ≤ N ∧ (2 ^ a) • P = (2 ^ b) • P := by
  classical
  have hpos := hP.addOrderOf_pos
  have hc : ((Finset.range (addOrderOf P)).image (· • P)).card < (Finset.range (N + 1)).card :=
    calc ((Finset.range (addOrderOf P)).image (· • P)).card
        ≤ (Finset.range (addOrderOf P)).card := Finset.card_image_le
      _ < (Finset.range (N + 1)).card := by simp only [Finset.card_range]; omega
  have hf : Set.MapsTo (fun i : ℕ => (2 ^ i) • P) (Finset.range (N + 1) : Set ℕ)
      ((Finset.range (addOrderOf P)).image (· • P) : Set G) := by
    intro i _
    simp only [Finset.coe_image, Finset.coe_range, Set.mem_image, Set.mem_Iio]
    exact ⟨2 ^ i % addOrderOf P, Nat.mod_lt _ hpos, mod_addOrderOf_nsmul ..⟩
  obtain ⟨i, hi, j, hj, hij, he⟩ := Finset.exists_ne_map_eq_of_card_lt_of_maps_to hc hf
  rw [Finset.mem_range] at hi hj
  rcases lt_or_gt_of_ne hij with h | h
  · exact ⟨i, j, h, by omega, he⟩
  · exact ⟨j, i, h, by omega, he.symm⟩

private def pointSignCode {A B : ℤ} : ShortCurvePoint A B → Option (ℚ × Bool)
  | .zero => none
  | .some x y _ => some (x, decide (0 ≤ y))

private theorem pointSignCode_injective {A B : ℤ} :
    Function.Injective (pointSignCode (A := A) (B := B)) := by
  rintro (_ | ⟨x₁, y₁, h₁⟩) (_ | ⟨x₂, y₂, h₂⟩) h
  · rfl
  · simp [pointSignCode] at h
  · simp [pointSignCode] at h
  · simp only [pointSignCode, Option.some.injEq, Prod.mk.injEq, decide_eq_decide] at h
    obtain ⟨rfl, hy⟩ := h
    obtain rfl : y₁ = y₂ := by
      rcases Affine.Y_eq_of_X_eq h₁.1 h₂.1 rfl with e | e
      · exact e
      · have e' : y₁ = -y₂ := by simpa [Affine.negY, shortWeierstrassCurve] using e
        rcases le_or_gt 0 y₂ with hy2 | hy2
        · have := hy.mpr hy2
          linarith
        · have := hy.mp (by linarith)
          linarith
    rfl

theorem torsion_order_to_cardinality : TorsionOrderToCardinality := by
  rintro hD ⟨N, hN⟩
  refine ⟨2 * ((N + 1) * (N + 1) * (2 * 4 ^ N)) + 1, fun A B hAB s hs => ?_⟩
  classical
  set input_bound_double_exp := (Finset.range (N + 1) ×ˢ Finset.range (N + 1)).filter (fun exists_fourth_roots =>
      exists_fourth_roots.1 < exists_fourth_roots.2)
  set xs : Finset ℚ := input_bound_double_exp.biUnion fun exists_fourth_roots =>
      (collisionPoly A B exists_fourth_roots.1 exists_fourth_roots.2).roots.toFinset
  have hmaps : Set.MapsTo pointSignCode (s : Set (ShortCurvePoint A B))
      (insert none ((xs ×ˢ (Finset.univ : Finset Bool)).image some) :
        Finset (Option (ℚ × Bool))) := by
    intro P hP
    have hPAux := hs P hP
    obtain ⟨a, b, hab, hbAux, he⟩ := exists_doubling_collision_of_order_le hPAux (hN A B hAB P hPAux)
    rcases P with _ | ⟨x, y, h⟩
    · exact Finset.mem_insert_self _ _
    · refine Finset.mem_insert_of_mem (Finset.mem_image_of_mem _ (Finset.mem_product.mpr
        ⟨Finset.mem_biUnion.mpr ⟨(a, b), ?_, ?_⟩, Finset.mem_univ _⟩))
      · simp only [input_bound_double_exp, Finset.mem_filter, Finset.mem_product, Finset.mem_range]
        exact ⟨⟨by omega, by omega⟩, hab⟩
      · rw [Multiset.mem_toFinset, mem_roots (collisionPoly_ne_zero A B hab)]
        exact collisionPoly_eval_eq_zero hD hAB h he
  have hxs : xs.card ≤ (N + 1) * (N + 1) * (2 * 4 ^ N) := by
    refine Finset.card_biUnion_le.trans ?_
    calc ∑ exists_fourth_roots ∈ input_bound_double_exp,
        (collisionPoly A B exists_fourth_roots.1 exists_fourth_roots.2).roots.toFinset.card
        ≤ ∑ _ab ∈ input_bound_double_exp, 2 * 4 ^ N := by
          refine Finset.sum_le_sum fun exists_fourth_roots hab => ?_
          simp only [input_bound_double_exp, Finset.mem_filter, Finset.mem_product, Finset.mem_range] at hab
          exact (Multiset.toFinset_card_le _).trans ((card_roots' _).trans
            ((collisionPoly_natDegree_le A B hab.2).trans
              (Nat.mul_le_mul_left 2 (Nat.pow_le_pow_right (by norm_num) (by omega)))))
      _ = input_bound_double_exp.card * (2 * 4 ^ N) := by rw [Finset.sum_const, smul_eq_mul]
      _ ≤ (N + 1) * (N + 1) * (2 * 4 ^ N) := by
          refine Nat.mul_le_mul_right _ ((Finset.card_filter_le _ _).trans ?_)
          simp
  calc s.card ≤ (insert none ((xs ×ˢ (Finset.univ : Finset Bool)).image some) :
        Finset (Option (ℚ × Bool))).card :=
        Finset.card_le_card_of_injOn _ hmaps pointSignCode_injective.injOn
    _ ≤ ((xs ×ˢ (Finset.univ : Finset Bool)).image some).card + 1 := Finset.card_insert_le _ _
    _ ≤ xs.card * 2 + 1 := by
        gcongr
        exact Finset.card_image_le.trans (by simp)
    _ ≤ 2 * ((N + 1) * (N + 1) * (2 * 4 ^ N)) + 1 := by omega

end ArithmeticResults
