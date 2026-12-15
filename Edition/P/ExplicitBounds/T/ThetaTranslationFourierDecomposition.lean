/- Reading edition
Uses finite character orthogonality to decompose holomorphic functions invariant under
even lattice multiples into linear combinations of twisted theta translates at torsion
points.
-/

import P.ExplicitBounds.T.ThetaFourierUniquenessAndRigidity

namespace ArithBounds.CoordinateBoundParameters

open Complex Matrix

variable {n : Type} [Fintype n] [DecidableEq n] {Ω Ω' : Matrix n n ℂ} {F : RealCoordinatePair n → ℂ} {m : ℕ}

section

theorem exp_pi_i_int (k : ℤ) : expPiI k = (-1) ^ k := by
  rw [expPiI, mul_comm, exp_int_mul, exp_pi_mul_I]

theorem exp_pi_i_eq_of_add_two_int {s t : ℂ} (k : ℤ) (h : s = t + 2 * k) : expPiI s = expPiI t := by
  rw [h, exp_pi_i_add, show (2 * k : ℂ) = (2 * k : ℤ) by
    push_cast; rfl, exp_pi_i_int, _root_.zpow_mul]
  simp

theorem isAlgebraic_exp_pi_i_rat (r : ℚ) : IsAlgebraic ℚ (expPiI r) := by
  refine IsAlgebraic.of_pow (n := 2 * r.den) (by have := r.den_pos; omega) ?_
  rw [expPiI, ← exp_nat_mul, show ((2 * r.den : ℕ) : ℂ) * (Real.pi * I * r) = r.num *
    (2 * Real.pi * I) by
    rw [← Rat.cast_intCast (α := ℂ),
      ← Rat.mul_den_eq_num]; push_cast; ring, exp_int_mul_two_pi_mul_I]
  exact isAlgebraic_one

section
omit [DecidableEq n]
variable (a b c : RealCoordinatePair n) (l l' : (n → ℤ) × (n → ℤ))

theorem symplectic_add_left :
    symplecticPairing3 (a + b) c = symplecticPairing3 a c + symplecticPairing3 b c := by
      simp [symplecticPairing3]; ring

theorem symplectic_add_right :
    symplecticPairing3 a (b + c) = symplecticPairing3 a b + symplecticPairing3 a c := by
      simp [symplecticPairing3]; ring

theorem symplectic_smul_left (t : ℝ) : symplecticPairing3 (t • a) b = t * symplecticPairing3 a b := by
  simp [symplecticPairing3]; ring

theorem symplectic_smul_right (t : ℝ) : symplecticPairing3 a (t • b) = t * symplecticPairing3 a b := by
  simp [symplecticPairing3]; ring

theorem symplectic_neg_left : symplecticPairing3 (-a) b = -symplecticPairing3 a b := by
  simp [symplecticPairing3]; ring

theorem symplectic_skew : symplecticPairing3 a b = -symplecticPairing3 b a := by
  simp [symplecticPairing3, dotProduct_comm]

theorem symplectic_self : symplecticPairing3 a a = 0 := by
  simp [symplecticPairing3, dotProduct_comm]

theorem symplectic_lattice_pair :
    symplecticPairing3 (integerToRealPair l) (integerToRealPair l') = (l.1 ⬝ᵥ l'.2 - l.2 ⬝ᵥ l'.1 : ℤ) := by
  simp [symplecticPairing3, integerToRealPair, dotProduct]

omit [Fintype n] in
theorem lattice_cast_add : integerToRealPair (l + l') = integerToRealPair l + integerToRealPair l' := by
  ext <;> simp [integerToRealPair]

omit [Fintype n] in
theorem lattice_cast_zsmul (k : ℤ) : integerToRealPair (k • l) = (k : ℝ) • integerToRealPair l := by
  ext <;> simp [integerToRealPair]

omit [Fintype n] in
theorem lattice_cast_zero : integerToRealPair (0 : (n → ℤ) × (n → ℤ)) = 0 := by
  ext <;> simp [integerToRealPair]

theorem twisted_translate_zero (F : RealCoordinatePair n → ℂ) : twisted_translate 1 0 F = F := by
  funext a; simp [twisted_translate, symplecticPairing3, expPiI]

theorem twisted_translate_smul (z : ℂ) (F : RealCoordinatePair n → ℂ) :
    twisted_translate 1 a (z • F) = z • twisted_translate 1 a F := by
  funext a; simp [twisted_translate]; ring

theorem twisted_translate_sum {ι : Type} (s : Finset ι) (F : ι → RealCoordinatePair n → ℂ) :
    twisted_translate 1 a (∑ i ∈ s, F i) = ∑ i ∈ s, twisted_translate 1 a (F i) := by
  funext a; simp [twisted_translate, Finset.mul_sum]

end

section
omit [Fintype n] [DecidableEq n]
variable {a b : RealCoordinatePair n}

theorem lattice_cast_is_torsion (l : (n → ℤ) × (n → ℤ)) :
    isTorsionPair (integerToRealPair l) := ⟨1, l, one_ne_zero, by simp⟩

theorem torsion_add (ha : isTorsionPair a) (hb : isTorsionPair b) :
    isTorsionPair (a + b) := by
  obtain ⟨j, l, h₁, h₂⟩ := ha
  obtain ⟨k, l', h₃, h₄⟩ := hb
  refine ⟨j * k, (k : ℤ) • l + (j : ℤ) • l', mul_ne_zero h₁ h₃, ?_⟩
  rw [lattice_cast_add, lattice_cast_zsmul, lattice_cast_zsmul, ← h₂, ← h₄]
  push_cast
  module

theorem torsion_int_smul (ha : isTorsionPair a) (k : ℤ) :
    isTorsionPair ((k : ℝ) • a) := by
  obtain ⟨j, l, h₁, h₂⟩ := ha
  exact ⟨j, k • l, h₁, by rw [lattice_cast_zsmul, ← h₂, smul_comm]⟩

theorem torsion_point_eq_inv_smul_lattice (b : BoundedCoordinatePair n m) :
    boundedToRealPair b = (m : ℝ)⁻¹ • integerToRealPair (integerRepresentatives b) := by
  ext <;> simp [boundedToRealPair, integerToRealPair, integerRepresentatives, div_eq_inv_mul]

theorem smul_torsion_point_is_lattice (b : BoundedCoordinatePair n m) :
    ∃ l, (m : ℝ) • boundedToRealPair b = integerToRealPair l := by
  by_cases h : m = 0
  · exact ⟨0, by simp [h, lattice_cast_zero]⟩
  · exact ⟨integerRepresentatives b, by
      rw [torsion_point_eq_inv_smul_lattice, smul_inv_smul₀ (Nat.cast_ne_zero.2 h)]⟩

theorem torsion_point_is_torsion (b : BoundedCoordinatePair n m) :
    isTorsionPair (boundedToRealPair b) := by
  by_cases h : m = 0
  · exact ⟨1, 0, one_ne_zero, by
      rw [torsion_point_eq_inv_smul_lattice]; simp [h, lattice_cast_zero]⟩
  · exact (smul_torsion_point_is_lattice b).elim fun l hl => ⟨m, l, h, hl⟩

theorem exists_residue_translation [NeZero m] (l : (n → ℤ) × (n → ℤ)) :
    ∃ r : BoundedCoordinatePair n m, ∀ c, ∃ l', integerRepresentatives c + l = integerRepresentatives (c + r) + (m : ℤ) • l' := by
  have k : ∀ z : ℤ, ∃ r : Fin m, ∀ c : Fin m, ∃ y : ℤ,
      (c : ℕ) + z = ((c + r : Fin m) : ℕ) + m * y := fun z => by
    have h : (0 : ℤ) < m := Int.natCast_pos.2 (NeZero.pos m)
    obtain ⟨r, hr⟩ := Int.eq_ofNat_of_zero_le (Int.emod_nonneg z h.ne')
    refine ⟨⟨r, by have := Int.emod_lt_of_pos z h; omega⟩, fun c => ⟨z / m + (c + r) / m, ?_⟩⟩
    rw [Fin.val_add]
    push_cast
    linear_combination -Int.emod_add_mul_ediv z m - Int.emod_add_mul_ediv (c + r) m + hr
  choose r y h using k
  exact ⟨(fun i => r (l.1 i), fun i => r (l.2 i)), fun c =>
    ⟨(fun i => y (l.1 i) (c.1 i), fun i => y (l.2 i) (c.2 i)),
      Prod.ext (funext fun i => h _ _) (funext fun i => h _ _)⟩⟩

end

theorem sum_periodic_residues_add [NeZero m] {X : Type} [AddCommMonoid X] (φ : (n → ℤ) × (n → ℤ) → X)
    (h : ∀ l l', φ (l + (m : ℤ) • l') = φ l) (l : (n → ℤ) × (n → ℤ)) :
    ∑ c : BoundedCoordinatePair n m, φ (integerRepresentatives c + l) = ∑ c : BoundedCoordinatePair n m,
        φ (integerRepresentatives c) := by
  obtain ⟨r, hr⟩ := exists_residue_translation (m := m) l
  rw [← Equiv.sum_comp (Equiv.addRight r) fun c : BoundedCoordinatePair n m => φ (integerRepresentatives c)]
  exact Finset.sum_congr rfl fun c _ => (hr c).elim fun l' e => by rw [e, h]; rfl

omit [DecidableEq n] in
theorem isAlgebraic_torsion_pairing_phase {a b : RealCoordinatePair n} (ha : isTorsionPair a)
    (hb : isTorsionPair b) (k : ℤ) :
    IsAlgebraic ℚ (expPiI (k * symplecticPairing3 a b)) := by
  obtain ⟨i, l, h₁, h₂⟩ := ha
  obtain ⟨j, l', h₃, h₄⟩ := hb
  have e := symplectic_lattice_pair l l'
  rw [← h₂, ← h₄, symplectic_smul_left, symplectic_smul_right] at e
  generalize l.1 ⬝ᵥ l'.2 - l.2 ⬝ᵥ l'.1 = z at e
  have e' : (i : ℂ) * (j * symplecticPairing3 a b) = z := by exact_mod_cast e
  have i0 : (i : ℂ) ≠ 0 := Nat.cast_ne_zero.2 h₁
  have hInvJNonneg : (j : ℂ) ≠ 0 := Nat.cast_ne_zero.2 h₃
  convert isAlgebraic_exp_pi_i_rat (k * z / (i * j)) using 2
  push_cast
  rw [← e']
  field_simp

theorem sum_torsion_character_eq_zero [NeZero m] {c : BoundedCoordinatePair n m} (hc : c ≠ 0) :
    ∑ b : BoundedCoordinatePair n m,
      expPiI (-2 * symplecticPairing3 (boundedToRealPair b) (integerToRealPair (integerRepresentatives c))) = 0 := by
  have m0 : (m : ℝ) ≠ 0 := NeZero.ne _
  obtain ⟨l, x, x₀, x₁⟩ : ∃ (l : (n → ℤ) × (n → ℤ)) (x : Fin m), x ≠ 0 ∧
      symplecticPairing3 (integerToRealPair l) (integerToRealPair (integerRepresentatives c)) = x := by
    by_cases h : c.2 = 0
    · obtain ⟨i, hi⟩ := Function.ne_iff.1 fun e : c.1 = 0 => hc (Prod.ext e h)
      exact ⟨(0, Pi.single i (-1)), c.1 i, hi, by
        rw [symplectic_lattice_pair]; simp [integerRepresentatives]⟩
    · obtain ⟨i, hi⟩ := Function.ne_iff.1 h
      exact ⟨(Pi.single i 1, 0), c.2 i, hi, by
        rw [symplectic_lattice_pair]; simp [integerRepresentatives]⟩
  have k := sum_periodic_residues_add (m := m) (fun l =>
    expPiI (-2 * symplecticPairing3 ((m : ℝ)⁻¹ • integerToRealPair l) (integerToRealPair (integerRepresentatives c))))
    (fun l l' => exp_pi_i_eq_of_add_two_int (-(l'.1 ⬝ᵥ (integerRepresentatives c).2 - l'.2 ⬝ᵥ (integerRepresentatives c).1)) (by
      rw [lattice_cast_add, lattice_cast_zsmul, smul_add, Int.cast_natCast, inv_smul_smul₀ m0,
        symplectic_add_left, symplectic_lattice_pair]
      push_cast
      ring)) l
  simp only [lattice_cast_add, smul_add, symplectic_add_left, ofReal_add, mul_add, exp_pi_i_add,
    ← Finset.sum_mul,
    ← torsion_point_eq_inv_smul_lattice] at k
  refine eq_zero_of_mul_eq_self_right (fun e => ?_) k
  rw [symplectic_smul_left, x₁, expPiI, exp_eq_one_iff] at e
  obtain ⟨j, hj⟩ := e
  have m1 : (m : ℂ) ≠ 0 := NeZero.ne _
  have p0 : (Real.pi : ℂ) ≠ 0 := ofReal_ne_zero.2 Real.pi_ne_zero
  have e : ((x : ℕ) : ℂ) = m * -j := by
    push_cast at hj
    field_simp at hj
    linear_combination -hj
  have e' : ((x : ℕ) : ℤ) = m * -j := by exact_mod_cast e
  exact x₀ (Fin.ext (Nat.eq_zero_of_dvd_of_lt (Int.natCast_dvd_natCast.1 ⟨_, e'⟩) x.2))

noncomputable def signedLatticeTranslate (l : (n → ℤ) × (n → ℤ)) (F : RealCoordinatePair n → ℂ) : RealCoordinatePair n → ℂ :=
  expPiI (l.1 ⬝ᵥ l.2 : ℤ) • twisted_translate 1 (integerToRealPair l) F

theorem translate_signed_lattice_translate (l l' : (n → ℤ) × (n → ℤ)) (F : RealCoordinatePair n → ℂ) :
    twisted_translate 1 (integerToRealPair l) (signedLatticeTranslate l' F) = expPiI
      (l.1 ⬝ᵥ l.2 : ℤ) • signedLatticeTranslate (l' + l) F := by
  rw [signedLatticeTranslate, signedLatticeTranslate, twisted_translate_smul, twisted_translate_comp,
    smul_smul, smul_smul, ← exp_pi_i_add, ← exp_pi_i_add, lattice_cast_add, add_comm (integerToRealPair l),
    symplectic_lattice_pair]
  congr 1
  refine exp_pi_i_eq_of_add_two_int (-(l.1 ⬝ᵥ l.2) - l'.2 ⬝ᵥ l.1) ?_
  simp only [Prod.fst_add, Prod.snd_add, add_dotProduct, dotProduct_add, dotProduct_comm l.1 l'.2]
  push_cast
  ring

theorem signed_lattice_translate_periodic (hm : Even m) (hl : ∀ l,
    twisted_translate 1 ((m : ℝ) • integerToRealPair l) F = F)
    (l l' : (n → ℤ) × (n → ℤ)) : signedLatticeTranslate (l + (m : ℤ) • l') F = signedLatticeTranslate l F := by
  obtain ⟨k, rfl⟩ := hm
  conv_rhs => rw [signedLatticeTranslate, ← hl l', twisted_translate_comp, smul_smul, ← exp_pi_i_add]
  rw [signedLatticeTranslate, lattice_cast_add, lattice_cast_zsmul, Int.cast_natCast,
    symplectic_smul_left, symplectic_lattice_pair]
  congr 1
  refine exp_pi_i_eq_of_add_two_int (2 * k * (l'.2 ⬝ᵥ l.1) + 2 * k ^ 2 * (l'.1 ⬝ᵥ l'.2)) ?_
  simp only [Prod.fst_add, Prod.snd_add, add_dotProduct, dotProduct_add, dotProduct_comm l.1 l'.2,
    Prod.smul_fst, Prod.smul_snd, smul_dotProduct, dotProduct_smul, smul_eq_mul]
  push_cast
  ring

noncomputable def torsionFourierSum (b : BoundedCoordinatePair n m) (F : RealCoordinatePair n → ℂ) : RealCoordinatePair n → ℂ :=
  ∑ c : BoundedCoordinatePair n m,
    expPiI (-2 * symplecticPairing3 (boundedToRealPair b)
    (integerToRealPair (integerRepresentatives c))) • signedLatticeTranslate (integerRepresentatives c) F

theorem sum_torsion_fourier_sum [NeZero m] :
    ∑ b : BoundedCoordinatePair n m, torsionFourierSum b F = (Fintype.card (BoundedCoordinatePair n m) : ℂ) • F := by
  simp only [torsionFourierSum]
  rw [Finset.sum_comm, Finset.sum_eq_single 0 (fun c _ hc => by
    rw [← Finset.sum_smul, sum_torsion_character_eq_zero hc, zero_smul]) (by simp)]
  have : integerRepresentatives (0 : BoundedCoordinatePair n m) = 0 := rfl
  rw [← Finset.sum_smul]
  simp [this, signedLatticeTranslate, lattice_cast_zero, twisted_translate_zero, symplecticPairing3,
    exp_pi_i_zero]

theorem torsion_fourier_sum_eq_smul_theta [NeZero m] (h : IsPeriodMatrix Ω) (hm : Even m)
    (hF : IsThetaForm Ω 1 F)
    (hl : ∀ l, twisted_translate 1 ((m : ℝ) • integerToRealPair l) F = F) (b : BoundedCoordinatePair n m) :
    ∃ c : ℂ, torsionFourierSum b F = c • twisted_translate 1 (boundedToRealPair b) (theta7 Ω) := by
  have h₁ : IsThetaForm Ω 1 (torsionFourierSum b F) :=
    Finset.sum_induction _ _ (fun _ _ => IsThetaForm.add)
    (by simpa using hF.smul 0) fun c _ => ((hF.twisted_translate h _).smul _).smul _
  obtain ⟨u, hu⟩ := smul_torsion_point_is_lattice b
  have h₂ : ∀ l, twisted_translate 1 (integerToRealPair l) (torsionFourierSum b F) = expPiI
    (l.1 ⬝ᵥ l.2 : ℤ) • expPiI (2 * symplecticPairing3 (boundedToRealPair b)
    (integerToRealPair l)) • torsionFourierSum b F := by
    intro l
    rw [torsionFourierSum, twisted_translate_sum, ← sum_periodic_residues_add (fun c =>
      expPiI (-2 * symplecticPairing3 (boundedToRealPair b) (integerToRealPair c)) • signedLatticeTranslate c F)
        (fun c c' => by
      rw [signed_lattice_translate_periodic hm hl]
      congr 1
      refine exp_pi_i_eq_of_add_two_int (-(u.1 ⬝ᵥ c'.2 - u.2 ⬝ᵥ c'.1)) ?_
      rw [lattice_cast_add, lattice_cast_zsmul, symplectic_add_right, symplectic_smul_right,
        ← symplectic_smul_left, Int.cast_natCast, hu,
        symplectic_lattice_pair]
      push_cast
      ring) l, Finset.smul_sum, Finset.smul_sum]
    refine Finset.sum_congr rfl fun c _ => ?_
    rw [twisted_translate_smul, translate_signed_lattice_translate, smul_comm,
      smul_smul (expPiI (2 * _)), ← exp_pi_i_add, lattice_cast_add, symplectic_add_right]
    congr 3
    push_cast
    ring
  obtain ⟨c, hc⟩ :=
    h.exists_smul_theta_of_level_one (h₁.twisted_translate h (-boundedToRealPair b)) fun l => by
    have e := congrArg (twisted_translate 1 (-boundedToRealPair b)) (h₂ l)
    rw [twisted_translate_comp, twisted_translate_smul, twisted_translate_smul,
      exp_pi_i_int, smul_comm, ← inv_smul_eq_iff₀ (exp_pi_i_ne_zero _)] at e
    rw [← e, twisted_translate_comp, add_comm, smul_smul,
      symplectic_skew (integerToRealPair l), symplectic_neg_left]
    congr 1
    rw [eq_inv_mul_iff_mul_eq₀ (exp_pi_i_ne_zero _), ← exp_pi_i_add]
    congr 1
    push_cast
    ring
  refine ⟨c, ?_⟩
  rw [← twisted_translate_smul, ← hc, twisted_translate_comp, symplectic_neg_left,
    symplectic_self, add_neg_cancel, twisted_translate_zero]
  simp [exp_pi_i_zero]

end

theorem IsPeriodMatrix.exists_theta_translate_expansion (h : IsPeriodMatrix Ω) (hm : Even m)
    (h0 : m ≠ 0) (hF : IsThetaForm Ω 1 F)
    (hl : ∀ l, twisted_translate 1 ((m : ℝ) • integerToRealPair l) F = F) :
    ∃ c : BoundedCoordinatePair n m → ℂ, F = ∑ b, c b • twisted_translate 1 (boundedToRealPair b)
      (theta7 Ω) := by
  have := NeZero.mk h0
  choose c hc using torsion_fourier_sum_eq_smul_theta h hm hF hl
  have k : (Fintype.card (BoundedCoordinatePair n m) : ℂ) ≠ 0 := Nat.cast_ne_zero.2 Fintype.card_ne_zero
  refine ⟨fun b => (Fintype.card (BoundedCoordinatePair n m) : ℂ)⁻¹ * c b, ?_⟩
  simp only [mul_smul, ← hc]
  rw [← Finset.smul_sum, sum_torsion_fourier_sum, inv_smul_smul₀ k]

theorem IsPeriodMatrix.theta_origin_smul_iff_lattice_values (h : IsPeriodMatrix Ω)
    (h' : IsPeriodMatrix Ω') (h0 : m ≠ 0) (c : ℂ) :
    thetaCoordinates m Ω 0 = c • thetaCoordinates m Ω' 0 ↔
    ∀ l, theta7 Ω ((m : ℝ)⁻¹ • integerToRealPair l) = c * theta7 Ω'
      ((m : ℝ)⁻¹ • integerToRealPair l) := by
  have := NeZero.mk h0
  have e : ∀ W b, thetaCoordinates m W 0 b = theta7 W (boundedToRealPair (n := n) b) :=
    fun W b => by simp [thetaCoordinates, twisted_translate, symplecticPairing3, exp_pi_i_zero]
  refine ⟨fun k l => ?_, fun k => funext fun b => by
    rw [Pi.smul_apply, e, e, torsion_point_eq_inv_smul_lattice, k, smul_eq_mul]⟩
  obtain ⟨r, hr⟩ := exists_residue_translation (m := m) l
  obtain ⟨l', hl⟩ := hr 0
  rw [show integerRepresentatives (0 : BoundedCoordinatePair n m) = 0 from rfl, zero_add, zero_add] at hl
  have k₁ := congrFun k r
  have k₂ := congrFun (h.theta_lattice_translation l') (boundedToRealPair r)
  have k₃ := congrFun (h'.theta_lattice_translation l') (boundedToRealPair r)
  rw [Pi.smul_apply, e, e] at k₁
  rw [hl, lattice_cast_add, lattice_cast_zsmul, smul_add, Int.cast_natCast,
    inv_smul_smul₀ (NeZero.ne _), ← torsion_point_eq_inv_smul_lattice]
  simp only [twisted_translate, Pi.smul_apply, smul_eq_mul] at k₁ k₂ k₃
  refine mul_left_cancel₀ (exp_pi_i_ne_zero _) (k₂.trans ?_)
  rw [mul_left_comm, k₃, k₁, mul_left_comm]

end ArithBounds.CoordinateBoundParameters

namespace ArithBounds.CoordinateBoundParameters

open Complex
section
open Matrix
section
variable {n : Type} [Fintype n] [DecidableEq n] {Ω : Matrix n n ℂ} {F : RealCoordinatePair n → ℂ} {m : ℕ}

noncomputable def twistedLatticeSum (m : ℕ) (β : RealCoordinatePair n) (F : RealCoordinatePair n → ℂ) :
    RealCoordinatePair n → ℂ :=
  ∑ c : BoundedCoordinatePair n m,
    expPiI (-2 * symplecticPairing3 β (integerToRealPair (integerRepresentatives c))) • signedLatticeTranslate
    (integerRepresentatives c) F

theorem twisted_lattice_summand_periodic (hm : Even m) (hl : ∀ l,
    twisted_translate 1 ((m : ℝ) • integerToRealPair l) F = F) {β : RealCoordinatePair n}
    {u : (n → ℤ) × (n → ℤ)} (hu : (m : ℝ) • β = integerToRealPair u) (c c' : (n → ℤ) × (n → ℤ)) :
    expPiI (-2 * symplecticPairing3 β (integerToRealPair (c + (m : ℤ) • c'))) • signedLatticeTranslate
      (c + (m : ℤ) • c') F =
      expPiI (-2 * symplecticPairing3 β (integerToRealPair c)) • signedLatticeTranslate c F := by
  rw [signed_lattice_translate_periodic hm hl]
  congr 1
  refine exp_pi_i_eq_of_add_two_int (-(u.1 ⬝ᵥ c'.2 - u.2 ⬝ᵥ c'.1)) ?_
  rw [lattice_cast_add, lattice_cast_zsmul, symplectic_add_right, symplectic_smul_right,
    ← symplectic_smul_left, Int.cast_natCast, hu,
    symplectic_lattice_pair]
  push_cast
  ring

theorem twisted_lattice_sum_eq_smul_theta [NeZero m] (h : IsPeriodMatrix Ω) (hm : Even m)
    (hF : IsThetaForm Ω 1 F)
    (hl : ∀ l, twisted_translate 1 ((m : ℝ) • integerToRealPair l) F = F) {β : RealCoordinatePair n} {u : (n →
      ℤ) × (n → ℤ)}
    (hu : (m : ℝ) • β = integerToRealPair u) :
      ∃ c : ℂ, twistedLatticeSum m β F = c • twisted_translate 1 β (theta7 Ω) := by
  have h₁ : IsThetaForm Ω 1 (twistedLatticeSum m β F) :=
    Finset.sum_induction _ _ (fun _ _ => IsThetaForm.add)
    (by simpa using hF.smul 0) fun c _ => ((hF.twisted_translate h _).smul _).smul _
  have h₂ : ∀ l, twisted_translate 1 (integerToRealPair l) (twistedLatticeSum m β F) =
      expPiI (l.1 ⬝ᵥ l.2 : ℤ) • expPiI (2 * symplecticPairing3 β (integerToRealPair l)) • twistedLatticeSum m β
        F := by
    intro l
    rw [twistedLatticeSum, twisted_translate_sum, ← sum_periodic_residues_add (fun c =>
      expPiI (-2 * symplecticPairing3 β (integerToRealPair c)) • signedLatticeTranslate c F)
        (twisted_lattice_summand_periodic hm hl hu) l,
      Finset.smul_sum, Finset.smul_sum]
    refine Finset.sum_congr rfl fun c _ => ?_
    rw [twisted_translate_smul, translate_signed_lattice_translate, smul_comm,
      smul_smul (expPiI (2 * _)), ← exp_pi_i_add, lattice_cast_add, symplectic_add_right]
    congr 3
    push_cast
    ring
  obtain ⟨c, hc⟩ := h.exists_smul_theta_of_level_one (h₁.twisted_translate h (-β)) fun l => by
    have e := congrArg (twisted_translate 1 (-β)) (h₂ l)
    rw [twisted_translate_comp, twisted_translate_smul, twisted_translate_smul,
      exp_pi_i_int, smul_comm, ← inv_smul_eq_iff₀ (exp_pi_i_ne_zero _)] at e
    rw [← e, twisted_translate_comp, add_comm, smul_smul,
      symplectic_skew (integerToRealPair l), symplectic_neg_left]
    congr 1
    rw [eq_inv_mul_iff_mul_eq₀ (exp_pi_i_ne_zero _), ← exp_pi_i_add]
    congr 1
    push_cast
    ring
  refine ⟨c, ?_⟩
  rw [← twisted_translate_smul, ← hc, twisted_translate_comp, symplectic_neg_left,
    symplectic_self, add_neg_cancel, twisted_translate_zero]
  simp [exp_pi_i_zero]

omit [Fintype n] [DecidableEq n] in
theorem lattice_cast_injective : Function.Injective (integerToRealPair (n := n)) := fun _ _ e =>
  Prod.ext (funext fun i => Int.cast_injective (congrFun (congrArg Prod.fst e) i))
    (funext fun i => Int.cast_injective (congrFun (congrArg Prod.snd e) i))

omit [Fintype n] [DecidableEq n] in
theorem residue_eq_of_lifts_congruent {c c' : BoundedCoordinatePair n m} {l : (n → ℤ) × (n →
    ℤ)} (e : integerRepresentatives c = integerRepresentatives c' + (m : ℤ) • l) :
    c = c' := by
  have k : ∀ (x y : Fin m) (z : ℤ), ((x : ℕ) : ℤ) = (y : ℕ) + m * z → x = y := fun x y z e => by
    have := congrArg (· % (m : ℤ)) e
    simp only [Int.add_mul_emod_self_left, ← Int.natCast_mod, Nat.mod_eq_of_lt x.2,
      Nat.mod_eq_of_lt y.2, Nat.cast_inj] at this
    exact Fin.ext this
  exact Prod.ext (funext fun i => k _ _ _ (congrFun (congrArg Prod.fst e) i))
    (funext fun i => k _ _ _ (congrFun (congrArg Prod.snd e) i))

end

end

end ArithBounds.CoordinateBoundParameters
