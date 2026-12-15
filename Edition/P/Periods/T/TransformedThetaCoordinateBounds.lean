/- Reading edition
Combines torsion representatives, translation phases and reduction hypotheses to obtain
finitely many transformed theta coordinate systems with explicit upper and lower norm
bounds.
-/

import P.Periods.P.PartialInversionThetaTransformation

section

open ArithBounds.CoordinateBoundParameters
namespace Reduction24

open Matrix

variable {g N M R : ℕ} {Ω Ω' : Matrix (Fin g) (Fin g) ℂ} {F : Set (Matrix (Fin g) (Fin g) ℂ)}
    {a a' : RealCoordinatePair (Fin g)}
  {χ : BoundedCoordinatePair (Fin g) 2 → BoundedCoordinatePair (Fin g) M} {γ : ThetaTransformation3 (Fin g)}

private theorem torsion_add2 (n : ℕ) (l l' : (Fin g → ℤ) × (Fin g → ℤ)) :
    scaledLatticePoint n (l + l') = scaledLatticePoint n l + scaledLatticePoint n l' := by
  rw [scaledLatticePoint, lattice_cast_add, smul_add, scaledLatticePoint, scaledLatticePoint]

private theorem fractional_lattice_point_neg (n : ℕ) (l : (Fin g → ℤ) × (Fin g → ℤ)) :
    scaledLatticePoint n (-l) = -scaledLatticePoint n l := by
  ext <;> simp [scaledLatticePoint, integerToRealPair]

private theorem exists_residue_plus_multiple2 (hN : N ≠ 0) (l : (Fin g → ℤ) × (Fin g → ℤ)) :
    ∃ (b : BoundedCoordinatePair (Fin g) N) (l' : (Fin g → ℤ) × (Fin g → ℤ)),
      l = integerRepresentatives b + (N : ℤ) • l' := by
  have := NeZero.mk hN
  obtain ⟨r, hr⟩ := exists_residue_translation (m := N) l
  obtain ⟨l', hl⟩ := hr 0
  exact ⟨r, l', by
    rw [zero_add] at hl; rw [← hl, show integerRepresentatives (0 : BoundedCoordinatePair (Fin g) N) = 0 by
      ext <;> simp [integerRepresentatives], zero_add]⟩

theorem TorsionCongruent.symm (h : TorsionCongruent N a a') : TorsionCongruent N a' a := by
  obtain ⟨l, hl⟩ := h
  exact ⟨-l, by rw [fractional_lattice_point_neg, ← hl, neg_sub]⟩

theorem TorsionCongruent.of_dvd3 (hM : M ≠ 0) (hN : N ∣ M) (h : TorsionCongruent N a a') : TorsionCongruent M a a' := by
  obtain ⟨l, hl⟩ := h
  obtain ⟨k, rfl⟩ := hN
  have hk : (k : ℝ) ≠ 0 := Nat.cast_ne_zero.2 (right_ne_zero_of_mul hM)
  refine ⟨(k : ℤ) • l, ?_⟩
  rw [hl, scaledLatticePoint, scaledLatticePoint, lattice_cast_zsmul, smul_smul, Nat.cast_mul, mul_inv, Int.cast_natCast,
    inv_mul_cancel_right₀ hk]

theorem add_torsion_point_reduces_to2 (a : RealCoordinatePair (Fin g)) (b : BoundedCoordinatePair (Fin g) N) :
    TorsionCongruent N (a + boundedToRealPair b) a := by
  exact ⟨integerRepresentatives b, by
    rw [add_sub_cancel_left, torsion_point_eq_inv_smul_lattice, scaledLatticePoint]⟩

theorem reduces_to_zero_iff : TorsionCongruent N a 0 ↔ ∃ l, a = scaledLatticePoint N l := by
  simp only [TorsionCongruent, sub_zero]

theorem TorsionCongruent.exists_torsion_translate_mod_lattice (hN : N ≠ 0) (h : TorsionCongruent N a' a) :
    ∃ b : BoundedCoordinatePair (Fin g) N, TorsionCongruent 1 a' (a + boundedToRealPair b) := by
  obtain ⟨l, hl⟩ := h
  obtain ⟨b, l', rfl⟩ := exists_residue_plus_multiple2 hN l
  refine ⟨b, l', ?_⟩
  rw [← sub_sub, hl, torsion_point_eq_inv_smul_lattice, scaledLatticePoint, scaledLatticePoint, lattice_cast_add,
    lattice_cast_zsmul, smul_add, add_sub_cancel_left, Int.cast_natCast,
    inv_smul_smul₀ (Nat.cast_ne_zero.2 hN), Nat.cast_one, inv_one, one_smul]

theorem ThetaTransformation3.exists_torsion_translate_mod_lattice (γ : ThetaTransformation3 (Fin g)) (a : RealCoordinatePair (Fin g)) (hN : N ≠ 0)
    (b : BoundedCoordinatePair (Fin g) N) :
    ∃ b' : BoundedCoordinatePair (Fin g) N, TorsionCongruent 1 (γ.map (a + boundedToRealPair b'))
      (γ.map a + boundedToRealPair b) := by
  have h : TorsionCongruent N (γ.map (γ.map.symm (γ.map a + boundedToRealPair b))) (γ.map a) := by
    rw [Equiv.apply_symm_apply]
    exact add_torsion_point_reduces_to2 _ _
  obtain ⟨b', hb⟩ := ((γ.reducesIff _ _ _).1 h).exists_torsion_translate_mod_lattice hN
  exact ⟨b', by simpa only [Equiv.apply_symm_apply] using (γ.reducesIff _ _ _).2 hb.symm⟩

theorem ThetaTransformation3.exists_torsion_preimage_mod_lattice2 (γ : ThetaTransformation3 (Fin g)) (hM : M ≠ 0) (h₂ : Even M)
    (h : TorsionCongruent M a 0) :
    ∃ b : BoundedCoordinatePair (Fin g) M, TorsionCongruent 1 (γ.map (boundedToRealPair b)) a := by
  have h' : TorsionCongruent M (γ.map (γ.map.symm a)) (γ.map 0) := by
    rw [Equiv.apply_symm_apply]
    exact h.trans (γ.map_zero.of_dvd3 hM h₂.two_dvd).symm
  obtain ⟨b, hb⟩ := ((γ.reducesIff _ _ _).1 h').exists_torsion_translate_mod_lattice hM
  exact ⟨b, by simpa only [Equiv.apply_symm_apply, zero_add] using (γ.reducesIff _ _ _).2 hb.symm⟩

theorem TorsionCongruent.exists_unit_phase_mul_jets2 (hP : JetsQuasiperiodicity) (h : TorsionCongruent 1 a' a) : ∃ η : ℂ, ‖η‖ = 1 ∧
    (∀ M, TorsionCongruent M a 0 → η ^ (2 * M) = 1) ∧ ∀ Ω, IsPeriodMatrix Ω → ∀ j,
      jets2 Ω a' j = η * jets2 Ω a j := by
  obtain ⟨m, hm⟩ := h
  rw [scaledLatticePoint, Nat.cast_one, inv_one, one_smul, sub_eq_iff_eq_add'] at hm
  refine ⟨_, ?_, fun M hM => ?_, fun Ω hPeriod12 j => hm ▸ (hP g Ω hPeriod12 a).2 m j⟩
  · rw [← Complex.ofReal_intCast, ← Complex.ofReal_add, expPiI, mul_right_comm,
      ← Complex.ofReal_mul,
      Complex.norm_exp_ofReal_mul_I]
  · obtain ⟨l, rfl⟩ := reduces_to_zero_iff.1 hM
    rcases eq_or_ne M 0 with rfl | h0
    · simp
    have hAtZero : (M : ℂ) ≠ 0 := Nat.cast_ne_zero.2 h0
    rw [expPiI, ← Complex.exp_nat_mul, ← Complex.exp_int_mul_two_pi_mul_I
      (l.1 ⬝ᵥ m.2 - l.2 ⬝ᵥ m.1 + M * (m.1 ⬝ᵥ m.2)), scaledLatticePoint, symplectic_smul_left,
        symplectic_lattice_pair]
    congr 1
    push_cast
    field_simp

theorem norm_wronskian_eq_of_reduces (hP : JetsQuasiperiodicity) (hPeriod12 : IsPeriodMatrix Ω) {A A' : Option (Fin g) →
    RealCoordinatePair (Fin g)}
    (h : ∀ i, TorsionCongruent 1 (A i) (A' i)) : ‖jetDeterminant2 Ω A‖ = ‖jetDeterminant2 Ω A'‖ := by
  choose η h1 _ h2 using fun i => (h i).exists_unit_phase_mul_jets2 hP
  have h3 : jetDeterminant2 Ω A = (∏ i, η i) * jetDeterminant2 Ω A' := by
    simp only [jetDeterminant2, h2 _ Ω hPeriod12]
    exact det_mul_column η _
  simp [h3, h1]

theorem det_scaled_jets_eq_prod_mul_wronskian2 (Ω : Matrix (Fin g) (Fin g) ℂ) (η : Option (Fin g) →
    ℂ) (A : Option (Fin g) → RealCoordinatePair (Fin g)) :
    (of fun i j => η i * jets2 Ω (A i) j).det = (∏ i, η i) * jetDeterminant2 Ω A := by
  exact det_mul_column η _

theorem norm_ex_ofReal (t : ℝ) : ‖expPiI t‖ = 1 := by
  rw [expPiI, mul_right_comm, ← Complex.ofReal_mul, Complex.norm_exp_ofReal_mul_I]

theorem IsFundamentalDomain2.exists_nonvanishing_wronskian (hP : JetsQuasiperiodicity) (hA : ReductionStepRealization) (h : IsFundamentalDomain2 N R F)
    (hN : N ≠ 0)
    (hPeriod12 : IsPeriodMatrix Ω) (a : RealCoordinatePair (Fin g)) :
      ∃ I : Option (Fin g) → BoundedCoordinatePair (Fin g) N, (jetDeterminant2 Ω fun i =>
      a + boundedToRealPair (I i)) ≠ 0 := by
  obtain ⟨Ω', hF, hs⟩ := h.reduce Ω hPeriod12
  obtain ⟨γ, -, c, hc, -, hw⟩ := hA g Ω Ω' hPeriod12 hs
  obtain ⟨c', C, s, t, hc', -, hd⟩ := h.decay
  obtain ⟨I, hI⟩ := (hd Ω' hF).1 (γ.map a)
  choose I' hI' using fun i => γ.exists_torsion_translate_mod_lattice a hN (I i)
  rw [← norm_wronskian_eq_of_reduces hP (h.isPeriodMatrix Ω' hF) hI'] at hI
  refine ⟨I', fun h0 => ?_⟩
  have h1 := hw fun i => a + boundedToRealPair (I' i)
  rw [h0, zero_pow four_ne_zero] at h1
  exact pow_ne_zero 4 (mul_ne_zero (mul_ne_zero (pow_ne_zero _ hc)
    (Finset.prod_ne_zero_iff.2 fun i _ =>
    norm_ne_zero_iff.1 ((γ.phaseNorm _).trans_ne one_ne_zero)))
    (norm_pos_iff.1 ((mul_pos hc' (Real.exp_pos _)).trans_le hI))) h1.symm

theorem IsFundamentalDomain2.theta_nonvanishing_of_reduction (hP : JetsQuasiperiodicity) (hA : ReductionStepRealization) (h : IsFundamentalDomain2 N R F)
    (hN : N ≠ 0) :
    JetMinorsNonvanishing g N := by
  intro Ω hPeriod12 a h0
  obtain ⟨I, hI⟩ := h.exists_nonvanishing_wronskian hP hA hN hPeriod12 a
  exact mul_ne_zero (Finset.prod_ne_zero_iff.2 fun i _ => exp_pi_i_ne_zero _) hI
    ((det_scaled_jets_eq_prod_mul_wronskian2 Ω (fun i => expPiI (symplecticPairing3 (boundedToRealPair (I i)) a)) fun i =>
      a + boundedToRealPair (I i)).symm.trans (congrFun h0 I))

theorem exists_nonvanishing_characteristics (hP : JetsQuasiperiodicity) (hC : ThetaNonvanishingInClass) (hM : M ≠ 0) (h₄ : 4 ∣ M)
    (hPeriod12 : IsPeriodMatrix Ω) :
    ∃ χ : BoundedCoordinatePair (Fin g) 2 → BoundedCoordinatePair (Fin g) M, CoversQuarterClasses χ ∧ ∀ c,
      theta7 Ω (boundedToRealPair (χ c)) ≠ 0 := by
  have key (c : BoundedCoordinatePair (Fin g) 2) :
    ∃ b : BoundedCoordinatePair (Fin g) M, TorsionCongruent 2 (boundedToRealPair b) (scaledLatticePoint 4 (integerRepresentatives c)) ∧
    theta7 Ω (boundedToRealPair b) ≠ 0 := by
    obtain ⟨a, ha, h0⟩ := hC g Ω hPeriod12 (scaledLatticePoint 4 (integerRepresentatives c))
    obtain ⟨b, hb⟩ := ((ha.of_dvd3 hM (Dvd.dvd.trans (by norm_num) h₄)).trans
      ((reduces_to_zero_iff.2 ⟨_, rfl⟩).of_dvd3 hM h₄)).exists_torsion_translate_mod_lattice hM
    rw [zero_add] at hb
    obtain ⟨η, -, -, hη⟩ := hb.exists_unit_phase_mul_jets2 hP
    refine ⟨b, (hb.symm.of_dvd3 two_ne_zero (one_dvd 2)).trans ha, fun h => h0 ?_⟩
    rw [← (hP g Ω hPeriod12 a).1, hη Ω hPeriod12, (hP g Ω hPeriod12 _).1, h, mul_zero]
  choose χ h1 h2 using key
  refine ⟨χ, fun q hq => ?_, h2⟩
  obtain ⟨l, rfl⟩ := reduces_to_zero_iff.1 hq
  obtain ⟨c, l', rfl⟩ := exists_residue_plus_multiple2 two_ne_zero l
  refine ⟨c, (h1 c).trans (TorsionCongruent.symm ⟨l', ?_⟩)⟩
  rw [torsion_add2, add_sub_cancel_left, scaledLatticePoint, scaledLatticePoint, lattice_cast_zsmul, smul_smul]
  norm_num

end Reduction24

end

section

open ArithBounds.CoordinateBoundParameters
namespace Reduction24

open Matrix

variable {g N M R : ℕ} {Ω Ω' : Matrix (Fin g) (Fin g) ℂ} {F : Set (Matrix (Fin g) (Fin g) ℂ)}
    {a a' : RealCoordinatePair (Fin g)}
  {χ : BoundedCoordinatePair (Fin g) 2 → BoundedCoordinatePair (Fin g) M} {γ : ThetaTransformation3 (Fin g)}

private theorem card_bounded_coordinate_pair (g M : ℕ) : Fintype.card (BoundedCoordinatePair (Fin g) M) = M ^ (2 * g) := by
  simp [two_mul, pow_add]

private theorem card_half_characteristics (g : ℕ) : Fintype.card (BoundedCoordinatePair (Fin g) 2) = 4 ^ g := by
  rw [card_bounded_coordinate_pair, pow_mul]; norm_num

theorem torsion_reduces_to_zero_of_dvd (hM : M ≠ 0) (hN : N ∣ M) (b : BoundedCoordinatePair (Fin g) N) :
    TorsionCongruent M (boundedToRealPair b) 0 := by
  simpa using (add_torsion_point_reduces_to2 0 b).of_dvd3 hM hN

theorem stageSlot_congr {ρ ρ' : RealCoordinatePair (Fin g) → Option (Fin g) →
    ℂ} (h : ∀ b : BoundedCoordinatePair (Fin g) M, ρ (boundedToRealPair b) = ρ' (boundedToRealPair b))
    (h' : ∀ b : BoundedCoordinatePair (Fin g) N,
      ρ (a + boundedToRealPair b) = ρ' (a + boundedToRealPair b)) :
      thetaExpressionValue N M a χ ρ = thetaExpressionValue N M a χ ρ' := by
  funext i
  rcases i with b | b | ⟨I, b⟩ <;> simp only [thetaExpressionValue, h, h']

theorem ThetaTransformation3.AffineCompatible.exists_ne_zero_smul_stageSlot (hP : JetsQuasiperiodicity) (hPeriod12 : IsPeriodMatrix Ω) (hPeriod11 : IsPeriodMatrix Ω')
    (h : γ.AffineCompatible Ω Ω') :
    ∃ c : ℂ, c ≠ 0 ∧ thetaExpressionValue N M a χ (jets2 Ω) = c • thetaExpressionValue N M a χ (γ.transformedJets2 Ω') := by
  obtain ⟨c, hc, hT, hW⟩ := h
  have h₀ (a : RealCoordinatePair (Fin g)) : jets2 Ω a none = c * γ.transformedJets2 Ω' a none := by
    rw [(hP g Ω hPeriod12 a).1, hT, ThetaTransformation3.transformedJets2, (hP g Ω' hPeriod11 _).1, mul_assoc]
  refine ⟨c ^ coordinateHeightExponent g, pow_ne_zero _ hc, funext fun i => ?_⟩
  rcases i with b | b | ⟨I, b⟩
  · simp only [thetaExpressionValue, h₀, Pi.smul_apply, smul_eq_mul, mul_pow]
  · simp only [thetaExpressionValue, h₀, Pi.smul_apply, smul_eq_mul, mul_pow, Finset.prod_mul_distrib,
      Finset.prod_const,
      Finset.card_univ, card_half_characteristics, coordinateHeightExponent, fourPowerFactor]
    ring
  · have h₁ : (of fun i j => expPiI (symplecticPairing3 (boundedToRealPair (I i)) a) * γ.transformedJets2 Ω'
      (a + boundedToRealPair (I i)) j).det =
        (∏ i, expPiI (symplecticPairing3 (boundedToRealPair (I i)) a)) * ((∏ i,
          γ.phase (a + boundedToRealPair (I i))) *
          jetDeterminant2 Ω' fun i => γ.map (a + boundedToRealPair (I i))) := by
      rw [← mul_assoc, ← Finset.prod_mul_distrib, ← det_scaled_jets_eq_prod_mul_wronskian2]
      simp only [ThetaTransformation3.transformedJets2, mul_assoc]
    have h₂ := congrArg (· ^ 4 ^ g) (hW fun i => a + boundedToRealPair (I i))
    simp only [← pow_mul, Fintype.card_fin] at h₂
    simp only [thetaExpressionValue, Pi.smul_apply, smul_eq_mul]
    rw [h₁, det_scaled_jets_eq_prod_mul_wronskian2 Ω (fun i =>
      expPiI (symplecticPairing3 (boundedToRealPair (I i)) a)) fun i => a + boundedToRealPair (I i),
        h₀, coordinateHeightExponent, fourPowerFactor]
    simp only [mul_pow, h₂]
    ring

theorem ThetaTransformation3.exists_transformation_theta_formula (hP : JetsQuasiperiodicity) (γ : ThetaTransformation3 (Fin g)) (hM : M ≠ 0) (h₂ : Even M)
    (ha : TorsionCongruent M a 0) :
    ∃ (b : BoundedCoordinatePair (Fin g) M) (η : ℂ), η ^ (4 * M) = 1 ∧ ∀ Ω, IsPeriodMatrix Ω → ∀ j,
      γ.transformedJets2 Ω a j = η * jets2 Ω (boundedToRealPair b) j := by
  obtain ⟨l, rfl⟩ := reduces_to_zero_iff.1 ha
  obtain ⟨b, hb⟩ :=
    (((γ.reducesIff _ _ _).2 ha).trans (γ.map_zero.of_dvd3 hM h₂.two_dvd)).exists_torsion_translate_mod_lattice
    hM
  rw [zero_add] at hb
  obtain ⟨η, -, hη, h⟩ := hb.exists_unit_phase_mul_jets2 hP
  refine ⟨b, γ.phase (scaledLatticePoint M l) * η, ?_, fun Ω hPeriod12 j => by rw [ThetaTransformation3.transformedJets2, h Ω hPeriod12, mul_assoc]⟩
  rw [mul_pow, γ.phasePow M l h₂, one_mul, show 4 * M = 2 * M * 2 by ring, pow_mul,
    hη M (torsion_reduces_to_zero_of_dvd hM dvd_rfl b), one_pow]

theorem exists_bounded_finite_data (hP : JetsQuasiperiodicity) (hM : M ≠ 0) (h₂ : Even M) (hN : N ∣ M)
    (ha : TorsionCongruent M a 0)
    (χ : BoundedCoordinatePair (Fin g) 2 → BoundedCoordinatePair (Fin g) M) :
      ∃ (S : Type) (_ : Fintype S) (δ : S → ThetaTransformation3 (Fin g)),
      Fintype.card S ≤ symplecticClassCountBound g M ∧ (∀ s, (δ s).IsBijectiveOnPeriods) ∧ ∀ γ : ThetaTransformation3 (Fin g), γ.IsBijectiveOnPeriods →
        ∃ s, ∀ Ω, IsPeriodMatrix Ω →
        thetaExpressionValue N M a χ (γ.transformedJets2 Ω) = thetaExpressionValue N M a χ ((δ s).transformedJets2 Ω) := by
  classical
  have h₄ : 4 * M ≠ 0 := by omega
  have : NeZero (4 * M) := ⟨h₄⟩
  have hζ := Complex.isPrimitiveRoot_exp _ h₄
  set ζ := Complex.exp (2 * Real.pi * Complex.I / ((4 * M : ℕ) : ℂ))
  let p : BoundedCoordinatePair (Fin g) M ⊕ BoundedCoordinatePair (Fin g) N → RealCoordinatePair (Fin g) :=
    Sum.elim boundedToRealPair fun b => a + boundedToRealPair b
  have hp : ∀ x, TorsionCongruent M (p x) 0 := by
    rintro (b | b)
    · exact torsion_reduces_to_zero_of_dvd hM dvd_rfl b
    · exact ((add_torsion_point_reduces_to2 a b).of_dvd3 hM hN).trans ha
  let compatibleReduction (γ : ThetaTransformation3 (Fin g)) (κ : BoundedCoordinatePair (Fin g) M ⊕ BoundedCoordinatePair (Fin g) N →
    BoundedCoordinatePair (Fin g) M × Fin (4 * M)) : Prop :=
    ∀ x Ω, IsPeriodMatrix Ω → ∀ j, γ.transformedJets2 Ω (p x) j = ζ ^ ((κ x).2 : ℕ) * jets2 Ω
      (boundedToRealPair (κ x).1) j
  have hc (γ : ThetaTransformation3 (Fin g)) : ∃ κ, compatibleReduction γ κ := by
    choose b η hη h using fun x => γ.exists_transformation_theta_formula hP hM h₂ (hp x)
    choose k hk hk' using fun x => hζ.eq_pow_of_pow_eq_one (hη x)
    exact ⟨fun x => (b x, ⟨k x, hk x⟩), fun x Ω hPeriod12 j => by rw [h x Ω hPeriod12, ← hk' x]⟩
  refine ⟨{κ // ∃ γ : ThetaTransformation3 (Fin g), γ.IsBijectiveOnPeriods ∧ compatibleReduction γ κ}, inferInstance, fun s => s.2.choose, ?_,
    fun s => s.2.choose_spec.1, fun γ hγ => ?_⟩
  · refine (Fintype.card_subtype_le _).trans ?_
    rw [Fintype.card_fun, Fintype.card_prod, Fintype.card_sum, card_bounded_coordinate_pair, card_bounded_coordinate_pair,
      Fintype.card_fin, symplecticClassCountBound]
    refine Nat.pow_le_pow_right (by positivity) ?_
    have := Nat.pow_le_pow_left (Nat.le_of_dvd (Nat.pos_of_ne_zero hM) hN) (2 * g)
    omega
  · obtain ⟨κ, hκ⟩ := hc γ
    have he : ∃ γ : ThetaTransformation3 (Fin g), γ.IsBijectiveOnPeriods ∧ compatibleReduction γ κ := ⟨γ, hγ, hκ⟩
    have key (Ω) (hPeriod12 : IsPeriodMatrix Ω) (x) : γ.transformedJets2 Ω (p x) = he.choose.transformedJets2 Ω (p x) :=
      funext fun j => (hκ x Ω hPeriod12 j).trans (he.choose_spec.2 x Ω hPeriod12 j).symm
    exact ⟨⟨κ, he⟩, fun Ω hPeriod12 => stageSlot_congr (fun b => key Ω hPeriod12 (.inl b)) fun b =>
      key Ω hPeriod12 (.inr b)⟩

theorem norm_transformed_stageSlot_le (hB : JetBound) (hM : M ≠ 0) (hR : R ≠ 0) (h : ImaginaryPartLowerBound (1 / R) Ω) :
    ‖thetaExpressionValue N M a χ (γ.transformedJets2 Ω)‖ ≤ thetaValueBound g M R := by
  set B : ℝ := (10 * R) ^ (g + 1) with hBDef
  have hR₁ : (1 : ℝ) ≤ R := by exact_mod_cast Nat.pos_of_ne_zero hR
  have hM₁ : (1 : ℝ) ≤ M := by exact_mod_cast Nat.pos_of_ne_zero hM
  have hf : (1 : ℝ) ≤ (g + 1).factorial := by exact_mod_cast Nat.factorial_pos _
  have hB₁ : 1 ≤ B := one_le_pow₀ (by linarith)
  have hNormEntryLeB (a j) : ‖γ.transformedJets2 Ω a j‖ ≤ B := by
    rw [ThetaTransformation3.transformedJets2, norm_mul, γ.phaseNorm, one_mul]
    exact hB g R Ω hR h _ j
  set T : ℝ := (g + 1).factorial * (M * B) ^ (g + 1) with hT
  have hOneLeMB : 1 ≤ (M : ℝ) * B := one_le_mul_of_one_le_of_one_le hM₁ hB₁
  have hBLeT : B ≤ T :=
    ((le_mul_of_one_le_left (by linarith) hM₁).trans (le_self_pow₀ hOneLeMB (by omega))).trans
      (le_mul_of_one_le_left (by positivity) hf)
  have hCastEqTPow : (thetaValueBound g M R : ℝ) = T ^ coordinateHeightExponent g := by
    rw [thetaValueBound, hT, hBDef]
    push_cast
    rfl
  rw [hCastEqTPow]
  refine (pi_norm_le_iff_of_nonneg (by positivity)).2 fun i => ?_
  rcases i with b | b | ⟨I, b⟩
  · rw [thetaExpressionValue, norm_pow]
    exact pow_le_pow_left₀ (norm_nonneg _) ((hNormEntryLeB _ _).trans hBLeT) _
  · have hp : ‖∏ c, γ.transformedJets2 Ω (boundedToRealPair (χ c)) none‖ ≤ T ^ 4 ^ g := by
      rw [norm_prod, ← card_half_characteristics, ← Finset.card_univ, ← Finset.prod_const]
      exact Finset.prod_le_prod₀ (fun _ _ => norm_nonneg _) fun _ _ => (hNormEntryLeB _ _).trans hBLeT
    rw [thetaExpressionValue, norm_mul, norm_pow, norm_pow]
    calc _ ≤ (T ^ 4 ^ g) ^ 4 * T ^ ((g + 2) * fourPowerFactor g + 1) := by
          gcongr
          exact (hNormEntryLeB _ _).trans hBLeT
      _ = _ := by rw [coordinateHeightExponent, fourPowerFactor]; ring
  · have hd : ‖(of fun i j => expPiI (symplecticPairing3 (boundedToRealPair (I i)) a) * γ.transformedJets2 Ω
      (a + boundedToRealPair (I i)) j).det‖ ≤
        (g + 1).factorial * B ^ (g + 1) := by
      have := Matrix.det_le (abv := NormedField.toAbsoluteValue ℂ) (x := B)
        (A := of fun i j => expPiI (symplecticPairing3 (boundedToRealPair (I i)) a) * γ.transformedJets2 Ω
          (a + boundedToRealPair (I i)) j) fun i j => by
          change ‖expPiI (symplecticPairing3 (boundedToRealPair (I i)) a) * γ.transformedJets2 Ω
            (a + boundedToRealPair (I i)) j‖ ≤ B
          rw [norm_mul, norm_ex_ofReal, one_mul]
          exact hNormEntryLeB _ _
      rwa [Fintype.card_option, Fintype.card_fin, nsmul_eq_mul] at this
    have hT₁ : 1 ≤ T := hB₁.trans hBLeT
    have hd' : ‖(M : ℂ) ^ g * (of fun i j =>
      expPiI (symplecticPairing3 (boundedToRealPair (I i)) a) * γ.transformedJets2 Ω (a + boundedToRealPair
        (I i)) j).det‖ ≤ T := by
      rw [norm_mul, norm_pow, Complex.norm_natCast, hT, mul_pow]
      calc _ ≤ (M : ℝ) ^ (g + 1) * ((g + 1).factorial * B ^ (g + 1)) := by
            gcongr
            omega
        _ = _ := by ring
    rw [thetaExpressionValue, norm_mul, norm_pow]
    calc _ ≤ T ^ fourPowerFactor g * T := by
          gcongr
          exact (hNormEntryLeB _ _).trans hBLeT
      _ ≤ _ := by
          rw [← pow_succ, coordinateHeightExponent]
          exact pow_le_pow_right₀ hT₁ (by nlinarith [Nat.zero_le (fourPowerFactor g)])

theorem IsFundamentalDomain2.exists_half_le_norm_transformed_theta (hP : JetsQuasiperiodicity) (h : IsFundamentalDomain2 N R F) (hM : M ≠ 0) (h₂ : Even M)
    (hN : N ∣ M)
    (hPeriod12 : Ω ∈ F) (γ : ThetaTransformation3 (Fin g)) :
      ∃ b : BoundedCoordinatePair (Fin g) M, 1 / 2 ≤ ‖γ.transformedJets2 Ω (boundedToRealPair b) none‖ := by
  obtain ⟨b₀, hb₀⟩ := h.null Ω hPeriod12
  obtain ⟨b, hb⟩ :=
    γ.exists_torsion_preimage_mod_lattice2 hM h₂ (torsion_reduces_to_zero_of_dvd hM hN b₀)
  obtain ⟨η, hη, -, hj⟩ := hb.exists_unit_phase_mul_jets2 hP
  refine ⟨b, ?_⟩
  rwa [ThetaTransformation3.transformedJets2, norm_mul, γ.phaseNorm, one_mul, hj Ω (h.isPeriodMatrix Ω hPeriod12), norm_mul, hη, one_mul,
    (hP g Ω (h.isPeriodMatrix Ω hPeriod12) _).1]

theorem IsFundamentalDomain2.one_le_scaled_stageSlot_norm (hP : JetsQuasiperiodicity) (h : IsFundamentalDomain2 N R F) (hM : M ≠ 0) (h₂ : Even M)
    (hN : N ∣ M)
    (hPeriod12 : Ω ∈ F) : 1 ≤ 2 ^ coordinateHeightExponent g * ‖thetaExpressionValue N M a χ (γ.transformedJets2 Ω)‖ := by
  obtain ⟨b, hb⟩ := h.exists_half_le_norm_transformed_theta hP hM h₂ hN hPeriod12 γ
  have h₁ := norm_le_pi_norm (thetaExpressionValue N M a χ (γ.transformedJets2 Ω)) (.inl b)
  rw [thetaExpressionValue, norm_pow] at h₁
  calc (1 : ℝ) = 2 ^ coordinateHeightExponent g * (1 / 2) ^ coordinateHeightExponent g := by rw [← mul_pow]; norm_num
    _ ≤ _ := by
        gcongr
        exact (pow_le_pow_left₀ (by norm_num) hb _).trans h₁

end Reduction24

end
