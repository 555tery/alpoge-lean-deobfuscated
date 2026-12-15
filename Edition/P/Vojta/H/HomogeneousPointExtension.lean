/- Reading edition
Uses homogenization and denominator clearing to extend normalized points preserving
homogeneous relations to finitely generated subalgebras wherever a suitable homogeneous
polynomial is nonzero.
-/

module
public import P.Vojta.L.LogFormChartsAndHeightApplications

@[expose] public section

noncomputable section
namespace ArithmeticCore.V.importedCharts
open StatementData MvPolynomial

section Homogenize
variable {σ R : Type*} [CommRing R] (i : σ)

def homogenizeAt4 (p : MvPolynomial σ R) : MvPolynomial σ R :=
  ∑ e ∈ Finset.range (p.totalDegree + 1), X i ^ (p.totalDegree - e) * homogeneousComponent e p

theorem is_homogeneous_homogenize (p : MvPolynomial σ R) :
    (homogenizeAt4 i p).IsHomogeneous p.totalDegree := by
  refine IsHomogeneous.sum _ _ _ fun e he => ?_
  have heBound2 : e ≤ p.totalDegree := Nat.lt_succ_iff.mp (Finset.mem_range.mp he)
  have h := (isHomogeneous_X_pow i (p.totalDegree - e)).mul (homogeneousComponent_isHomogeneous e p)
  rwa [Nat.sub_add_cancel heBound2] at h

theorem aeval_homogenize_of_eq_one2 {S : Type*} [CommRing S] [Algebra R S] (p : MvPolynomial σ R) (y : σ → S)
    (hy : y i = 1) : aeval y (homogenizeAt4 i p) = aeval y p := by
  conv_rhs => rw [← sum_homogeneousComponent p]
  simp [homogenizeAt4, map_sum, hy]

theorem exists_positive_clear_denominators (p : MvPolynomial σ ℚ) :
    ∃ (N : ℕ) (p' : MvPolynomial σ ℤ), 0 < N ∧ map (algebraMap ℤ ℚ) p' = C (N : ℚ) * p := by
  induction p using MvPolynomial.induction_on with
  | C c =>
    refine ⟨c.den, C c.num, c.den_pos, ?_⟩
    rw [map_C, ← C_mul, mul_comm, Rat.mul_den_eq_num]
    simp
  | add p q hp hq =>
    obtain ⟨N, p', hN, hp'⟩ := hp
    obtain ⟨M, q', hM, hq'⟩ := hq
    refine ⟨N * M, C (M : ℤ) * p' + C (N : ℤ) * q', Nat.mul_pos hN hM, ?_⟩
    rw [map_add, map_mul, map_mul, map_C, map_C, hp', hq']
    simp only [algebraMap_int_eq, eq_intCast, Int.cast_natCast, Nat.cast_mul, C_mul]
    ring
  | mul_X p j hp =>
    obtain ⟨N, p', hN, hp'⟩ := hp
    exact ⟨N, p' * X j, hN, by rw [map_mul, hp', map_X, mul_assoc]⟩

end Homogenize

theorem aeval_eq_zero_of_preserves_homogeneous (P : Pair) {F : Type} [Field F] [CharZero F] {y : Fin (P.M + 1) → F}
    (hy0 : y 0 = 1) (hy : PreservesHomogeneousRelations P y) {p : MvPolynomial (Fin (P.M + 1)) ℚ} (hp : aeval P.x p = 0) :
    aeval y p = 0 := by
  rw [← aeval_homogenize_of_eq_one2 0 p y hy0]
  refine hy _ _ (is_homogeneous_homogenize 0 p) ?_
  rw [aeval_homogenize_of_eq_one2 0 p P.x P.x_zero]
  exact hp

theorem exists_coordinate_fraction (P : Pair) (a : P.K) : ∃ p q : MvPolynomial (Fin (P.M + 1)) ℚ,
    aeval P.x q ≠ 0 ∧ a * aeval P.x q = aeval P.x p := by
  have ha : a ∈ IntermediateField.adjoin ℚ (Set.range P.x) := by
    rw [P.auxProof]
    exact IntermediateField.mem_top
  rw [IntermediateField.mem_adjoin_range_iff] at ha
  obtain ⟨r, s, rfl⟩ := ha
  by_cases hs : aeval P.x s = 0
  · exact ⟨0, 1, by simp, by simp [hs]⟩
  · exact ⟨r, s, hs, div_mul_cancel₀ _ hs⟩

def powerDenominatorAlgebra (P : Pair) (q : MvPolynomial (Fin (P.M + 1)) ℚ) : Subalgebra ℚ P.K where
  carrier := {a | ∃ (n : ℕ) (p : MvPolynomial (Fin (P.M + 1)) ℚ), a * aeval P.x q ^ n = aeval P.x p}
  mul_mem' := by
    rintro a b ⟨n, p, hp⟩ ⟨m, p', hp'⟩
    exact ⟨n + m, p * p', by rw [map_mul, ← hp, ← hp', pow_add]; ring⟩
  add_mem' := by
    rintro a b ⟨n, p, hp⟩ ⟨m, p', hp'⟩
    refine ⟨n + m, p * q ^ m + p' * q ^ n, ?_⟩
    rw [map_add, map_mul, map_mul, map_pow, map_pow, ← hp, ← hp', pow_add]
    ring
  algebraMap_mem' c := ⟨0, C c, by rw [pow_zero, mul_one, aeval_C]⟩

variable (P : Pair) (q : MvPolynomial (Fin (P.M + 1)) ℚ) {F : Type} [Field F] [CharZero F]
  (y : Fin (P.M + 1) → F)

theorem mem_powerDenominatorAlgebra {a : P.K} : a ∈ powerDenominatorAlgebra P q ↔
    ∃ (n : ℕ) (p : MvPolynomial (Fin (P.M + 1)) ℚ), a * aeval P.x q ^ n = aeval P.x p :=
  Iff.rfl

def fractionValue (a : powerDenominatorAlgebra P q) : F :=
  aeval y (Classical.choose (Classical.choose_spec ((mem_powerDenominatorAlgebra P q).mp a.2))) /
    aeval y q ^ Classical.choose ((mem_powerDenominatorAlgebra P q).mp a.2)

theorem fraction_value_independent_of_repr (hy0 : y 0 = 1) (hy : PreservesHomogeneousRelations P y) (hq : aeval y q ≠ 0) {a : P.K} {n m : ℕ}
    {p p' : MvPolynomial (Fin (P.M + 1)) ℚ} (h : a * aeval P.x q ^ n = aeval P.x p)
    (h' : a * aeval P.x q ^ m = aeval P.x p') :
    aeval y p / aeval y q ^ n = aeval y p' / aeval y q ^ m := by
  have hx : aeval P.x (p * q ^ m - p' * q ^ n) = 0 := by
    rw [map_sub, map_mul, map_mul, map_pow, map_pow, ← h, ← h']
    ring
  have hy' := aeval_eq_zero_of_preserves_homogeneous P hy0 hy hx
  rw [map_sub, map_mul, map_mul, map_pow, map_pow, sub_eq_zero] at hy'
  rw [div_eq_div_iff (pow_ne_zero _ hq) (pow_ne_zero _ hq)]
  exact hy'

theorem fractionValue_eq_of_repr (hy0 : y 0 = 1) (hy : PreservesHomogeneousRelations P y) (hq : aeval y q ≠ 0) (a : powerDenominatorAlgebra P q) {n : ℕ}
    {p : MvPolynomial (Fin (P.M + 1)) ℚ} (h : (a : P.K) * aeval P.x q ^ n = aeval P.x p) :
    fractionValue P q y a = aeval y p / aeval y q ^ n :=
  fraction_value_independent_of_repr P q y hy0 hy hq
    (Classical.choose_spec (Classical.choose_spec ((mem_powerDenominatorAlgebra P q).mp a.2))) h

def fractionEvalHom (hy0 : y 0 = 1) (hy : PreservesHomogeneousRelations P y) (hq : aeval y q ≠ 0) : powerDenominatorAlgebra P q →+* F where
  toFun := fractionValue P q y
  map_one' := by
    rw [fractionValue_eq_of_repr P q y hy0 hy hq 1 (n := 0) (p := 1) (by simp)]
    simp
  map_zero' := by
    rw [fractionValue_eq_of_repr P q y hy0 hy hq 0 (n := 0) (p := 0) (by simp)]
    simp
  map_mul' a b := by
    obtain ⟨n, p, hp⟩ := (mem_powerDenominatorAlgebra P q).mp a.2
    obtain ⟨m, p', hp'⟩ := (mem_powerDenominatorAlgebra P q).mp b.2
    rw [fractionValue_eq_of_repr P q y hy0 hy hq a hp, fractionValue_eq_of_repr P q y hy0 hy hq b hp',
      fractionValue_eq_of_repr P q y hy0 hy hq (a * b) (n := n + m) (p := p * p')
        (by rw [Subalgebra.coe_mul, map_mul, ← hp, ← hp', pow_add]; ring),
      map_mul, pow_add, mul_div_mul_comm]
  map_add' a b := by
    obtain ⟨n, p, hp⟩ := (mem_powerDenominatorAlgebra P q).mp a.2
    obtain ⟨m, p', hp'⟩ := (mem_powerDenominatorAlgebra P q).mp b.2
    rw [fractionValue_eq_of_repr P q y hy0 hy hq a hp, fractionValue_eq_of_repr P q y hy0 hy hq b hp',
      fractionValue_eq_of_repr P q y hy0 hy hq (a + b) (n := n + m) (p := p * q ^ m + p' * q ^ n)
        (by rw [Subalgebra.coe_add, map_add, map_mul, map_mul, map_pow, map_pow, ← hp, ← hp', pow_add]; ring),
      div_add_div _ _ (pow_ne_zero _ hq) (pow_ne_zero _ hq), map_add, map_mul, map_mul, map_pow, map_pow, pow_add]
    ring

theorem extension_of_homogeneous_points : ExtensionOfHomogeneousPoints := by
  classical
  intro P A hx hA
  obtain ⟨t, rfl⟩ := hA
  choose p' q' hq' hpq' using exists_coordinate_fraction P
  have hEvalQ2 : aeval P.x (∏ a ∈ t, q' a) ≠ 0 := by
    rw [map_prod]
    exact Finset.prod_ne_zero_iff.mpr fun a _ => hq' a
  have hle : Algebra.adjoin ℚ (t : Set P.K) ≤ powerDenominatorAlgebra P (∏ a ∈ t, q' a) := by
    rw [Algebra.adjoin_le_iff]
    intro a ha
    refine (mem_powerDenominatorAlgebra P _).mpr ⟨1, p' a * ∏ b ∈ t.erase a, q' b, ?_⟩
    rw [pow_one, map_mul, map_prod, map_prod,
      ← Finset.mul_prod_erase t (fun b => aeval P.x (q' b)) (Finset.mem_coe.mp ha), ← mul_assoc, hpq' a]
  obtain ⟨N, Q, hN, hQ⟩ := exists_positive_clear_denominators (∏ a ∈ t, q' a)
  have hG : ∀ {S : Type} [CommRing S] [Algebra ℚ S] (z : Fin (P.M + 1) → S), z 0 = 1 →
      aeval z (homogenizeAt4 0 Q) = (N : S) * aeval z (∏ a ∈ t, q' a) := by
    intro S _ _ z hz
    rw [aeval_homogenize_of_eq_one2 0 Q z hz, ← aeval_map_algebraMap ℚ, hQ, map_mul, aeval_C, map_natCast]
  refine ⟨Q.totalDegree, homogenizeAt4 0 Q, is_homogeneous_homogenize 0 Q, ?_, ?_⟩
  · rw [hG P.x P.x_zero]
    exact mul_ne_zero (Nat.cast_ne_zero.mpr hN.ne') hEvalQ2
  · intro F _ _ y hy0 hy hyEq3
    have hEvalY : aeval y (∏ a ∈ t, q' a) ≠ 0 := by
      rw [hG y hy0] at hyEq3
      exact right_ne_zero_of_mul hyEq3
    refine ⟨(fractionEvalHom P _ y hy0 hy hEvalY).toRatAlgHom.comp (Subalgebra.inclusion hle), fun b => ?_⟩
    show fractionValue P _ y (Subalgebra.inclusion hle ⟨P.x b, hx b⟩) = y b
    rw [fractionValue_eq_of_repr P _ y hy0 hy hEvalY _ (n := 0) (p := X b) (by simp)]
    simp

end ArithmeticCore.V.importedCharts
