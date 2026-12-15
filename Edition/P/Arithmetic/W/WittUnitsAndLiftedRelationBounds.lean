/- Reading edition
Establishes Witt vector unit criteria, verifies lifted polynomial relations and their size
bounds, and bounds the logarithmic house of a norm cofactor.
-/

module
public import P.Arithmetic.N.NormHeightBoundAssembly
public import P.Vojta.B.BoundedIntegerPolynomialClosure

public section
noncomputable section
namespace ArithmeticCore.FrobeniusProjectiveFiltration.Vojta.HeightArithmetic
open AuxiliaryTheory AuxiliaryTheory.CoordinateModels.WittPolynomials MvPolynomial NumberField Module ArithmeticCore.V.Vojta
open ArithmeticCore.HeightElimination (logHouse onePlusLogAbsDiscriminant)

theorem log_house_pow_le9 (hH : ArithmeticCore.V.QuotientClosure.HouseBoundsStatement) {F : Type} [Field F] [NumberField F]
    (x : 𝓞 F) : ∀ n : ℕ, logHouse (x ^ n) ≤ n * logHouse x
  | 0 => by
    have h := ((hH F).2 1 1).2.2.2.2.2.2.2.2.2 1
    simp only [Int.cast_one, integerLogHeight, abs_one, max_self, Real.log_one] at h
    simp [h]
  | n + 1 => by
    rw [pow_succ]
    have h := ((hH F).2 (x ^ n) x).1
    have ih := log_house_pow_le9 hH x n
    push_cast
    linarith

theorem isUnit_intCast_of_not_dvd2 {p : ℕ} [Fact p.Prime] {m : ℤ} (hp : ¬ (p : ℤ) ∣ m) :
    IsUnit ((m : ℤ) : WittVector p (PrimeCoordinates.PrimeFieldClosure p)) := by
  refine WittVector.isUnit_of_coeff_zero_ne_zero _ ?_
  change WittVector.constantCoeff _ ≠ 0
  rw [map_intCast]
  exact (CharP.intCast_eq_zero_iff (PrimeCoordinates.PrimeFieldClosure p) p _).not.mpr hp

theorem isUnit_of_not_dvd_norm {F : Type} [Field F] [NumberField F] {d p : ℕ}
    [Fact p.Prime] (s : Fin d → (𝓞 F →+* WittVector p (PrimeCoordinates.PrimeFieldClosure p)))
    (hs : ∀ y, ∏ i, s i y = ((Algebra.norm ℤ y : ℤ) : WittVector p (PrimeCoordinates.PrimeFieldClosure p))) (y : 𝓞 F)
    (hp : ¬ (p : ℤ) ∣ Algebra.norm ℤ y) (i : Fin d) : IsUnit (s i y) := by
  have hu := isUnit_intCast_of_not_dvd2 hp
  rw [← hs] at hu
  exact isUnit_of_dvd_unit (Finset.dvd_prod_of_mem (fun j => s j y) (Finset.mem_univ i)) hu

theorem coeff_zero_ne_zero_of_is_unit2 {p : ℕ} [Fact p.Prime] {K : Type} [Field K]
    {w : WittVector p K} (hw : IsUnit w) : w.coeff 0 ≠ 0 :=
  (hw.map (WittVector.constantCoeff (p := p) (R := K))).ne_zero

theorem aeval_map_eq_map_aeval2 {ι R S : Type} [CommRing R] [CommRing S] (f : R →+* S)
    (x : ι → R) (P : MvPolynomial ι ℤ) : aeval (fun l => f (x l)) P = f (aeval x P) := by
  rw [aeval_def, aeval_def, eval₂_comp_left]
  congr 1
  exact RingHom.ext_int _ _

theorem ev_frobenius_X {p : ℕ} [Fact p.Prime] {K : Type} [Field K] {ι : Type} (x : CoordinateFamily p ι K)
    (v : ι) : ev K (fun _ : ι => 2) x (wittFrobeniusSubstitution p _ K (X v)) = (x v).coeff 0 ^ p := by
  simp only [wittFrobeniusSubstitution, ev, wittVariables, aeval_X, map_pow, WittVector.coeff_mk]
  erw [eval_X]
  simp

theorem eval_lifted_relation_eq_zero {ι κ F : Type} [Field F] [NumberField F] (ρ : κ → MvPolynomial ι ℤ)
    (E : MvPolynomial ι ℤ) (u : ι) (a e : ℕ) (x : ι → 𝓞 F) (algRoot M : 𝓞 F)
    (hρ : ∀ i, aeval x (ρ i) = 0) (hM : M = aeval x E * algRoot) (q : κ ⊕ Fin 2) :
    eval (Sum.elim x ![algRoot, M, x u ^ a * M ^ e]) (map (Int.castRingHom (𝓞 F)) (augmentedRelations2 ρ E u a e q))
      = 0 := by
  rw [eval_map]
  rcases q with i | j
  · simpa [augmentedRelations2, eval₂_rename, aeval_def, algebraMap_int_eq] using hρ i
  · fin_cases j
    · simp [augmentedRelations2, eval₂_rename, aeval_def, algebraMap_int_eq, hM, mul_comm]
    · simp [augmentedRelations2]

theorem bounded_lifted_relation {ι κ : Type} {ρ : κ → MvPolynomial ι ℤ} {E : MvPolynomial ι ℤ}
    {c g : ℕ} (hρ : ∀ i, Bounded2 c (ρ i)) (hE : Bounded2 g E) (u : ι) (a e : ℕ) (q : κ ⊕ Fin 2) :
    Bounded2 (c + g + a + e + 2) (augmentedRelations2 ρ E u a e q) := by
  have L := polynomial_bound_properties2 (ι ⊕ Fin 3) (ι ⊕ Fin 3)
  have hX : ∀ v : ι ⊕ Fin 3, Bounded2 1 (X v : MvPolynomial (ι ⊕ Fin 3) ℤ) :=
    (L 0 0 0 0).2.2.1
  have mono : ∀ {b b' : ℕ} {P : MvPolynomial (ι ⊕ Fin 3) ℤ}, b ≤ b' → Bounded2 b P → Bounded2 b' P :=
    fun h hP => (L _ _ _ 0).1 h hP
  have sub : ∀ {b : ℕ} {P Q : MvPolynomial (ι ⊕ Fin 3) ℤ}, Bounded2 b P → Bounded2 b Q →
      Bounded2 (b + 1) (P - Q) := fun hP hQ => by
    rw [sub_eq_add_neg]
    exact (L _ 0 _ _).2.2.2.2.2.1 hP ((L _ 0 _ 0).2.2.2.2.1 hQ)
  have mul : ∀ {b b' : ℕ} {P Q : MvPolynomial (ι ⊕ Fin 3) ℤ}, Bounded2 b P → Bounded2 b' Q →
      Bounded2 (b + b') (P * Q) := fun hP hQ => (L _ _ _ _).2.2.2.2.2.2.1 hP hQ
  have hRename : ∀ {b : ℕ} {P : MvPolynomial ι ℤ}, Bounded2 b P →
      Bounded2 b (rename Sum.inl P : MvPolynomial (ι ⊕ Fin 3) ℤ) :=
    fun hP => (polynomial_bound_properties2 ι (ι ⊕ Fin 3) _ 0 _ 0).2.2.2.2.2.2.2.2.2.1 hP Sum.inl
  have hPowBound8 : ∀ (v : ι ⊕ Fin 3) (n : ℕ), Bounded2 n (X v ^ n : MvPolynomial (ι ⊕ Fin 3) ℤ) :=
    fun v n => by simpa using (L 1 0 (X v) 0).2.2.2.2.2.2.2.1 (hX v) n
  rcases q with i | j
  · exact mono (by omega) (hRename (hρ i))
  · fin_cases j
    · exact mono (by omega) (sub (mono (by omega) (hX (.inr 1))) (mul (hX (.inr 0)) (hRename hE)))
    · exact mono (by omega) (sub (b := a + e + 1) (mono (by omega) (hX (.inr 2)))
        (mono (by omega) (mul (hPowBound8 (.inl u) a) (hPowBound8 (.inr 1) e))))

theorem exists_norm_cofactor_logHouse_bound (hH : ArithmeticCore.V.QuotientClosure.HouseBoundsStatement) {F :
    Type} [Field F] [NumberField F]
    {y : 𝓞 F} (hy : y ≠ 0) {L : ℝ} (hL : logHouse y ≤ L) :
    ∃ algRoot : 𝓞 F, ((Algebra.norm ℤ y : ℤ) : 𝓞 F) = y * algRoot ∧ Algebra.norm ℤ y ≠ 0 ∧
      logHouse ((Algebra.norm ℤ y : ℤ) : 𝓞 F) = integerLogHeight (Algebra.norm ℤ y) ∧
      integerLogHeight (Algebra.norm ℤ y) ≤ finrank ℚ F * L ∧ logHouse algRoot ≤ 2 * finrank ℚ F * L := by
  obtain ⟨algRoot, hzE⟩ : y ∣ ((Algebra.norm ℤ y : ℤ) : 𝓞 F) := by
    have := Algebra.dvd_algebraMap_intNorm_self ℤ (𝓞 F) y
    rwa [Algebra.intNorm_eq_norm, algebraMap_int_eq, eq_intCast] at this
  have hlh : logHouse ((Algebra.norm ℤ y : ℤ) : 𝓞 F) = integerLogHeight (Algebra.norm ℤ y) :=
    ((hH F).2 0 0).2.2.2.2.2.2.2.2.2 _
  have hd : (0 : ℝ) ≤ finrank ℚ F := Nat.cast_nonneg _
  have hy0 : 0 ≤ logHouse y := ((hH F).2 y y).2.2.2.1
  have hN : integerLogHeight (Algebra.norm ℤ y) ≤ finrank ℚ F * L :=
    ((hH F).2 y 0).2.2.2.2.2.2.1.trans (mul_le_mul_of_nonneg_left hL hd)
  have hProductEstimate3 := ((hH F).2 algRoot y).2.2.2.2.1 hy
  rw [mul_comm, ← hzE, hlh] at hProductEstimate3
  refine ⟨algRoot, hzE, Algebra.norm_ne_zero_iff.mpr hy, hlh, hN, ?_⟩
  have h1 : ((finrank ℚ F : ℝ) - 1) * logHouse y ≤ finrank ℚ F * L := by
    nlinarith [mul_le_mul_of_nonneg_left hL hd]
  linarith

end ArithmeticCore.FrobeniusProjectiveFiltration.Vojta.HeightArithmetic
