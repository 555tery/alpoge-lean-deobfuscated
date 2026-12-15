/- Reading edition
Defines absolutely convergent Fourier expansions with constrained integer frequencies and
locally finite degree and trace bounds, then proves linear closure and coordinate
periodicity.
-/

module
public import P.AbelianHeights.T.ThetaJacobianAlgebraProperties

@[expose] public section

noncomputable section

namespace ArithmeticCore.AbelianHeights2

open Matrix Complex

variable {g : ℕ}

open ArithmeticCore.HeightUnderFieldExtension

def diagonalSymmetricIndex (j : Fin g) : SymmetricIndex g := ⟨(j, j), le_rfl⟩

def isAdmissibleFrequency (m : SymmetricIndex g → ℤ) : Prop :=
  ∀ p : SymmetricIndex g, 2 * |m p| ≤ m (diagonalSymmetricIndex p.1.1) + m (diagonalSymmetricIndex p.1.2)

def frequencyTrace (m : SymmetricIndex g → ℤ) : ℤ := ∑ j, m (diagonalSymmetricIndex j)

def homogeneousFourierTerm (M d : ℕ) (m : SymmetricIndex g → ℤ) (x : ExtendedSymmetricIndex g → ℂ) : ℂ :=
  x none ^ d * exp (2 * Real.pi * I * ∑ p, (m p : ℂ) * x (some p) / (M : ℂ) ^ 2)

def discriminantTwistField (M : ℕ) : Subfield ℂ := (IntermediateField.adjoin ℚ {thetaRootOfUnity M}).toSubfield

def hasAdmissibleFourierExpansion (L : Subfield ℂ) (M : ℕ) (F : SiegelChartAlgebra g) : Prop :=
  ∃ (I : Type) (d : I → ℕ) (m : I → SymmetricIndex g → ℤ) (a : I → ℂ),
    (∀ i, a i ∈ L) ∧ (∀ i, isAdmissibleFrequency (m i)) ∧
    (∀ D B : ℕ, {i | d i ≤ D ∧ frequencyTrace (m i) ≤ B}.Finite) ∧
    ∀ x : siegelChartOpen g, HasSum (fun i => a i * homogeneousFourierTerm M (d i) (m i) x.1) (F.1 x) ∧
      Summable fun i => ‖a i * homogeneousFourierTerm M (d i) (m i) x.1‖

theorem frequency_trace_nonneg {m : SymmetricIndex g → ℤ} (h : isAdmissibleFrequency m) : 0 ≤ frequencyTrace m := by
  refine Finset.sum_nonneg fun j _ => ?_
  have h1 : 2 * |m (diagonalSymmetricIndex j)| ≤ m (diagonalSymmetricIndex j) + m (diagonalSymmetricIndex j) := h (diagonalSymmetricIndex j)
  have h2 := abs_nonneg (m (diagonalSymmetricIndex j))
  linarith

theorem isAdmissibleFrequency.add {m m' : SymmetricIndex g → ℤ} (h : isAdmissibleFrequency m)
    (h' : isAdmissibleFrequency m') : isAdmissibleFrequency (m + m') := by
  intro p
  have h1 := h p
  have h2 := h' p
  have h3 := abs_add_le (m p) (m' p)
  simp only [Pi.add_apply]
  linarith

theorem hasAdmissibleFourierExpansion.mono {L L' : Subfield ℂ} {M : ℕ} {F : SiegelChartAlgebra g} (h : L ≤ L') (hF : hasAdmissibleFourierExpansion L M F) :
    hasAdmissibleFourierExpansion L' M F := by
  obtain ⟨I, d, m, a, ha, hm, hfin, hs⟩ := hF
  exact ⟨I, d, m, a, fun i => h (ha i), hm, hfin, hs⟩

private theorem zero_frequency_admissible : isAdmissibleFrequency (0 : SymmetricIndex g → ℤ) := by
  intro p
  simp

private theorem fourier_monomial_zero_frequency (M d : ℕ) (x : ExtendedSymmetricIndex g → ℂ) :
    homogeneousFourierTerm M d (0 : SymmetricIndex g → ℤ) x = x none ^ d := by
  simp [homogeneousFourierTerm]

theorem constant_has_fourier_expansion {L : Subfield ℂ} (M : ℕ) {a : ℂ} (ha : a ∈ L) :
    hasAdmissibleFourierExpansion L M (algebraMap ℂ (SiegelChartAlgebra g) a) := by
  refine ⟨Unit, fun _ => 0, fun _ => 0, fun _ => a, fun _ => ha, fun _ => zero_frequency_admissible,
    fun _ _ => Set.toFinite _, fun x => ⟨?_, (hasSum_fintype _).summable⟩⟩
  have hWitness : (algebraMap ℂ (SiegelChartAlgebra g) a).1 x = a := rfl
  rw [hWitness]
  convert hasSum_fintype (fun _ : Unit => a * homogeneousFourierTerm M 0 (0 : SymmetricIndex g → ℤ) x.1) using 1
  simp [fourier_monomial_zero_frequency]

theorem scale_coordinate_has_expansion (L : Subfield ℂ) (M : ℕ) : hasAdmissibleFourierExpansion L M (scaleCoordinate2 g) := by
  refine ⟨Unit, fun _ => 1, fun _ => 0, fun _ => 1, fun _ => L.one_mem, fun _ => zero_frequency_admissible,
    fun _ _ => Set.toFinite _, fun x => ⟨?_, (hasSum_fintype _).summable⟩⟩
  have hWitness : (scaleCoordinate2 g).1 x = x.1 none := rfl
  rw [hWitness]
  convert hasSum_fintype (fun _ : Unit => 1 * homogeneousFourierTerm M 1 (0 : SymmetricIndex g → ℤ) x.1) using 1
  simp [fourier_monomial_zero_frequency]

theorem hasAdmissibleFourierExpansion.add {L : Subfield ℂ} {M : ℕ} {F G : SiegelChartAlgebra g} (hF : hasAdmissibleFourierExpansion L M F)
    (hG : hasAdmissibleFourierExpansion L M G) : hasAdmissibleFourierExpansion L M (F + G) := by
  obtain ⟨I, d, m, a, ha, hm, hfin, hs⟩ := hF
  obtain ⟨J, d', m', a', ha', hm', hDegreeCond, hs'⟩ := hG
  refine ⟨I ⊕ J, Sum.elim d d', Sum.elim m m', Sum.elim a a', ?_, ?_, ?_, fun x => ?_⟩
  · rintro (i | j)
    exacts [ha i, ha' j]
  · rintro (i | j)
    exacts [hm i, hm' j]
  · intro D B
    refine (((hfin D B).image Sum.inl).union ((hDegreeCond D B).image Sum.inr)).subset ?_
    rintro (i | j) hi
    · exact Or.inl ⟨i, hi, rfl⟩
    · exact Or.inr ⟨j, hi, rfl⟩
  · have hWitness : (F + G).1 x = F.1 x + G.1 x := rfl
    rw [hWitness]
    exact ⟨HasSum.sum (hs x).1 (hs' x).1, Summable.sum _ (hs x).2 (hs' x).2⟩

theorem hasAdmissibleFourierExpansion.smul {L : Subfield ℂ} {M : ℕ} {F : SiegelChartAlgebra g} (hF : hasAdmissibleFourierExpansion L M F) {a : ℂ}
    (ha : a ∈ L) : hasAdmissibleFourierExpansion L M (a • F) := by
  obtain ⟨I, d, m, b, hb, hm, hfin, hs⟩ := hF
  refine ⟨I, d, m, fun i => a * b i, fun i => L.mul_mem ha (hb i), hm, hfin, fun x => ?_⟩
  have hWitness : (a • F).1 x = a * F.1 x := rfl
  rw [hWitness]
  refine ⟨?_, ?_⟩
  · simpa only [mul_assoc] using (hs x).1.mul_left a
  · simpa only [mul_assoc, norm_mul] using (hs x).2.mul_left ‖a‖

private theorem fourier_monomial_periodic {M : ℕ} (hM : M ≠ 0) (d : ℕ) (m : SymmetricIndex g → ℤ)
    (x : ExtendedSymmetricIndex g → ℂ) (p : SymmetricIndex g) :
    homogeneousFourierTerm M d m (x + ((M : ℂ) ^ 2) • Pi.single (some p) 1) = homogeneousFourierTerm M d m x := by
  set y : ExtendedSymmetricIndex g → ℂ := x + ((M : ℂ) ^ 2) • Pi.single (some p) 1 with hy
  have hM2 : (M : ℂ) ^ 2 ≠ 0 := pow_ne_zero _ (Nat.cast_ne_zero.mpr hM)
  have hScaledYEq : ∀ q, (m q : ℂ) * y (some q) / (M : ℂ) ^ 2 =
      (m q : ℂ) * x (some q) / (M : ℂ) ^ 2 + if p = q then (m p : ℂ) else 0 := by
    intro q
    by_cases hq : p = q
    · subst hq
      simp only [hy, Pi.add_apply, Pi.smul_apply, Pi.single_eq_same, smul_eq_mul, mul_one, ite_true]
      field_simp
    · have hq' : (some q : ExtendedSymmetricIndex g) ≠ some p := fun e => hq (Option.some.inj e).symm
      simp [hy, hq, hq']
  have hsum : ∑ q, (m q : ℂ) * y (some q) / (M : ℂ) ^ 2 =
      ∑ q, (m q : ℂ) * x (some q) / (M : ℂ) ^ 2 + (m p : ℂ) := by
    rw [Finset.sum_congr rfl fun q _ => hScaledYEq q, Finset.sum_add_distrib, Finset.sum_ite_eq]
    simp
  have hnone : y none = x none := by
    simp [hy]
  have hExpIntEqOne : exp (2 * Real.pi * I * (m p : ℂ)) = 1 := by
    rw [show 2 * (Real.pi : ℂ) * I * (m p : ℂ) = (m p : ℂ) * (2 * Real.pi * I) by ring]
    exact exp_int_mul_two_pi_mul_I (m p)
  unfold homogeneousFourierTerm
  rw [hnone, hsum, mul_add, exp_add, hExpIntEqOne, mul_one]

theorem hasAdmissibleFourierExpansion.periodic_coordinate {L : Subfield ℂ} {M : ℕ} {F : SiegelChartAlgebra g} (hF : hasAdmissibleFourierExpansion L M F)
    (x : siegelChartOpen g) (p : SymmetricIndex g) (hx : x.1 + ((M : ℂ) ^ 2) • Pi.single (some p) 1 ∈ siegelChartOpen g) :
    F.1 ⟨_, hx⟩ = F.1 x := by
  rcases eq_or_ne M 0 with rfl | hM
  · have hxx : (⟨_, hx⟩ : siegelChartOpen g) = x := Subtype.ext (by simp)
    rw [hxx]
  obtain ⟨I, d, m, a, -, -, -, hs⟩ := hF
  have h1 := (hs ⟨_, hx⟩).1
  have h2 := (hs x).1
  simp only [fourier_monomial_periodic hM] at h1
  exact h1.unique h2

end ArithmeticCore.AbelianHeights2
