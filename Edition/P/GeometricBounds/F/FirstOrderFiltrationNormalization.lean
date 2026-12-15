/- Reading edition
Uses coefficientwise ideals and Laurent differentiation to compute the change in the
uniformizer and top gap coefficients modulo the square of an ideal.
-/

import P.GeometricBounds.F.FiltrationTheoremDependencies

noncomputable section

open scoped LaurentSeries
open HahnSeries (single)

namespace ArithmeticCore.MilnorWood2.Genus2.LaurentFiltrations
open ArithmeticCore.MilnorWood2.Genus2

variable {R : Type} [CommRing R]

private def laurentCoeffIdeal (J : Ideal R) : Ideal R⸨X⸩ where
  carrier := {y | SupportedIn (J : Set R) y}
  add_mem' {x y} hx hy n := by
    rw [HahnSeries.coeff_add]
    exact J.add_mem (hx n) (hy n)
  zero_mem' n := by simp
  smul_mem' c y hy n := by
    rw [smul_eq_mul, HahnSeries.coeff_mul]
    exact J.sum_mem fun _ _ => J.mul_mem_left _ (hy _)

private theorem mem_laurent_coeff_ideal {J : Ideal R} {y : R⸨X⸩} : y ∈ laurentCoeffIdeal J ↔ SupportedIn (J : Set R) y :=
  Iff.rfl

private theorem mul_mem_laurent_coeff_ideal {I J : Ideal R} {x y : R⸨X⸩} (hx : x ∈ laurentCoeffIdeal I)
    (hy : y ∈ laurentCoeffIdeal J) : x * y ∈ laurentCoeffIdeal (I * J) := by
  intro n
  rw [HahnSeries.coeff_mul]
  exact Ideal.sum_mem _ fun _ _ => Ideal.mul_mem_mul (hx _) (hy _)

private theorem finite_nonpositive_coeff_support (y : R⸨X⸩) : {l : ℕ | y.coeff (-(l : ℤ)) ≠ 0}.Finite := by
  refine (Set.finite_Iic (-y.order).toNat).subset fun l hl => ?_
  by_contra hlt
  simp only [Set.mem_Iic, not_le] at hlt
  exact hl (HahnSeries.coeff_eq_zero_of_lt_order (by omega))

private theorem finsum_mem_ideal {ι : Type*} {J : Ideal R} {f : ι → R} (hf : ∀ i, f i ∈ J) :
    ∑ᶠ i, f i ∈ J := by
  classical
  rw [finsum_def]
  split_ifs
  · exact J.sum_mem fun i _ => hf _
  · exact J.zero_mem

variable {g : ℕ}

private theorem finite_pairing_summand_support (C : SaturatedFiltration R g) (i : ℕ) (y : R⸨X⸩) :
    (Function.support fun l : ℕ => y.coeff (-(l : ℤ)) * (C.f l).coeff (-(i : ℤ))).Finite :=
  (finite_nonpositive_coeff_support y).subset fun _ hl => left_ne_zero_of_mul hl

private theorem partner_orientation_spec_add (C : SaturatedFiltration R g) (i : ℕ) (x y : R⸨X⸩) :
    C.partner_orientation_spec i (x + y) = C.partner_orientation_spec i x + C.partner_orientation_spec i y := by
  unfold SaturatedFiltration.partner_orientation_spec
  simp only [HahnSeries.coeff_add, add_mul]
  rw [finsum_add_distrib (finite_pairing_summand_support C i x) (finite_pairing_summand_support C i y)]
  ring

private theorem partner_orientation_spec_smul (C : SaturatedFiltration R g) (i : ℕ) (a : R) (y : R⸨X⸩) :
    C.partner_orientation_spec i (a • y) = a * C.partner_orientation_spec i y := by
  unfold SaturatedFiltration.partner_orientation_spec
  simp only [HahnSeries.coeff_smul, smul_eq_mul, mul_assoc]
  rw [← mul_finsum' _ _ (finite_pairing_summand_support C i y)]
  ring

private theorem minor_pairing_mem_ideal (C : SaturatedFiltration R g) (i : ℕ) {J : Ideal R} {y : R⸨X⸩} (hy : SupportedIn (J : Set R) y) :
    C.partner_orientation_spec i y ∈ J := by
  unfold SaturatedFiltration.partner_orientation_spec
  exact J.sub_mem (hy _) (finsum_mem_ideal fun _ => J.mul_mem_right _ (hy _))

private def minorPairingAddHom (C : SaturatedFiltration R g) (i : ℕ) : R⸨X⸩ →+ R :=
  AddMonoidHom.mk' (C.partner_orientation_spec i) (partner_orientation_spec_add C i)

private theorem is_unit_two_mul_genus_of_small (hg : 0 < g) (h : IsUnit (small g : R)) : IsUnit ((2 * g : ℕ) : R) := by
  have hd : 2 * g ∣ small g :=
    Nat.dvd_factorial (by omega) ((by omega : 2 * g ≤ 4 * g + 2).trans (Nat.le_self_pow (by norm_num) _))
  exact isUnit_of_dvd_unit (Nat.cast_dvd_cast hd) h

private theorem coeff_f_eq_zero_of_le_neg_two_mul_genus (C : SaturatedFiltration R g) (hC : C.IsStandard) {h : ℕ} (hh : h < 2 * g) {n : ℤ}
    (hn : n ≤ -(2 * g : ℕ)) : (C.f h).coeff n = 0 := by
  by_cases hGapLe : h ∈ C.order_nonpos_and_gap_encard_eq
  · rw [hC.zero h hGapLe]
    simp
  obtain ⟨i, rfl⟩ : ∃ i : ℕ, n = -(i : ℤ) := ⟨(-n).toNat, by omega⟩
  have hi : i ∉ C.order_nonpos_and_gap_encard_eq := fun hi => by
    have := (hC.range i hi).2
    omega
  rw [hC.coeffSingle h hGapLe i hi, ite_eq_right_iff.2 fun e => absurd e (by omega)]

private theorem is_monic_pole_subst_computed_inputs2 (C : SaturatedFiltration R g) (hC : C.IsStandard)
    (h2g : C.f (2 * g) = single (-(2 * g : ℕ) : ℤ) 1) (b : Fin (2 * g) → R) : IsMonicPole (2 * g) (C.subst_computed_inputs b) := by
  have hsum : ∀ n ≤ -((2 * g : ℕ) : ℤ), (∑ h, b h • C.f h).coeff n = 0 := fun n hn => by
    rw [HahnSeries.coeff_sum]
    exact Finset.sum_eq_zero fun h _ => by
      rw [HahnSeries.coeff_smul, coeff_f_eq_zero_of_le_neg_two_mul_genus C hC h.2 hn, smul_zero]
  refine ⟨?_, fun n hn => ?_⟩
  · rw [SaturatedFiltration.subst_computed_inputs, HahnSeries.coeff_add, hsum _ le_rfl, h2g, HahnSeries.coeff_single_same, add_zero]
  · rw [SaturatedFiltration.subst_computed_inputs, HahnSeries.coeff_add, hsum _ hn.le, h2g, HahnSeries.coeff_single_of_ne hn.ne, add_zero]

private theorem shift_sub_single_mem_coeff_ideal (C : SaturatedFiltration R g) (h2g : C.f (2 * g) = single (-(2 * g : ℕ) : ℤ) 1)
    {I : Ideal R} {b : Fin (2 * g) → R} (hb : ∀ h, b h ∈ I) :
    C.subst_computed_inputs b - single (-(2 * g : ℕ) : ℤ) 1 ∈ laurentCoeffIdeal I := by
  rw [mem_laurent_coeff_ideal]
  intro n
  rw [SaturatedFiltration.subst_computed_inputs, h2g, add_sub_cancel_left, HahnSeries.coeff_sum]
  exact I.sum_mem fun h _ => by
    rw [HahnSeries.coeff_smul, smul_eq_mul]
    exact I.mul_mem_right _ (hb h)

private theorem normalizing_auto_congruent_id (hS : FiltrationProperties) (C : SaturatedFiltration R g) (hg : 0 < g)
    (hUpper : IsUnit (small g : R)) (h2g : C.f (2 * g) = single (-(2 * g : ℕ) : ℤ) 1) {I : Ideal R}
    {b : Fin (2 * g) → R} (hb : ∀ h, b h ∈ I) {Φ : R⸨X⸩ ≃ₐ[R] R⸨X⸩} (hΦ : IsLeadingScaledAuto 1 Φ)
    (hImageSpec4 : Φ (C.subst_computed_inputs b) = single (-(2 * g : ℕ) : ℤ) 1) (y : R⸨X⸩) : Φ y - y ∈ laurentCoeffIdeal I := by
  classical
  set ρ := Ideal.Quotient.mk I
  obtain ⟨Φ', hPhiAux, hPhiCompat4⟩ := (((hS.base2 R).2 1).2 Φ hΦ).2.2.1 (R ⧸ I) ρ
  rw [map_one] at hPhiAux
  have hSingle : (single (-(2 * g : ℕ) : ℤ) (1 : R)).map ρ = single (-(2 * g : ℕ) : ℤ) 1 := by
    ext n
    simp only [HahnSeries.map_coeff, HahnSeries.coeff_single]
    split_ifs <;> simp
  have hy0 : (C.subst_computed_inputs b).map ρ = single (-(2 * g : ℕ) : ℤ) 1 := by
    rw [← hSingle]
    ext n
    simp only [HahnSeries.map_coeff]
    exact Ideal.Quotient.eq.2 (by simpa [HahnSeries.coeff_sub] using shift_sub_single_mem_coeff_ideal C h2g hb n)
  have hmonic : IsMonicPole (2 * g) ((C.subst_computed_inputs b).map ρ) := by
    rw [hy0]
    refine ⟨HahnSeries.coeff_single_same _ _, fun n hn => HahnSeries.coeff_single_of_ne hn.ne⟩
  have hunit : IsUnit ((2 * g : ℕ) : R ⧸ I) := by
    have := (is_unit_two_mul_genus_of_small hg hUpper).map ρ
    rwa [map_natCast] at this
  have hrefl : Φ' = AlgEquiv.refl :=
    (hS.root (R ⧸ I) (2 * g) ((C.subst_computed_inputs b).map ρ) (by omega) hunit hmonic).unique
      ⟨hPhiAux, by rw [hPhiCompat4, hImageSpec4, hSingle]⟩ ⟨(hS.base2 (R ⧸ I)).1, hy0⟩
  have hMapEq12 : (Φ y).map ρ = y.map ρ := by rw [← hPhiCompat4, hrefl]; rfl
  intro n
  have := congrArg (fun z : (R ⧸ I)⸨X⸩ => z.coeff n) hMapEq12
  simp only [HahnSeries.map_coeff] at this
  simpa [HahnSeries.coeff_sub] using Ideal.Quotient.eq.1 this

private theorem gap_minor_unit_of_congruent_id (C : SaturatedFiltration R g) (hC : C.IsStandard) {I : Ideal R} (hI : I ≤ Ideal.jacobson ⊥)
    {Φ : R⸨X⸩ ≃ₐ[R] R⸨X⸩} (hΦ : ∀ y, Φ y - y ∈ laurentCoeffIdeal I) : IsUnit (C.gapMinorDet Φ C.order_nonpos_and_gap_encard_eq) := by
  classical
  set ρ := Ideal.Quotient.mk I
  have hinf : {n : ℕ | n ∉ C.order_nonpos_and_gap_encard_eq}.Infinite := C.order_nonpos_and_gap_encard_eq.finite_toSet.infinite_compl
  have hDetAux4 : ρ (C.gapMinorDet Φ C.order_nonpos_and_gap_encard_eq) = ρ 1 := by
    unfold SaturatedFiltration.gapMinorDet
    rw [RingHom.map_det, map_one, ← Matrix.det_one (n := Fin g) (R := R ⧸ I)]
    congr 1
    ext a a'
    rw [RingHom.mapMatrix_apply, Matrix.map_apply, Matrix.of_apply, Matrix.one_apply]
    have hm0 := hΦ (C.f (Nat.nth (· ∉ C.order_nonpos_and_gap_encard_eq) a)) (-(Nat.nth (· ∉ C.order_nonpos_and_gap_encard_eq) a' : ℤ))
    rw [HahnSeries.coeff_sub] at hm0
    have hm := Ideal.Quotient.eq.2 hm0
    rw [hm, hC.coeffSingle _ (Nat.nth_mem_of_infinite hinf a) _ (Nat.nth_mem_of_infinite hinf a')]
    by_cases h : a = a'
    · subst h
      simp
    · have hNonzero : Nat.nth (· ∉ C.order_nonpos_and_gap_encard_eq) a' ≠ Nat.nth (· ∉ C.order_nonpos_and_gap_encard_eq) a :=
        fun e => h (Fin.ext (Nat.nth_injective hinf e).symm)
      simp [hNonzero, h]
  have hmem : C.gapMinorDet Φ C.order_nonpos_and_gap_encard_eq - 1 ∈ Ideal.jacobson ⊥ := hI (Ideal.Quotient.eq.1 hDetAux4)
  simpa using Ideal.mem_jacobson_bot.1 hmem 1

private theorem basis_change_coeff_sub_mem (hS : FiltrationProperties) (C C' : SaturatedFiltration R g) (hC : C.IsStandard) (hC' : C'.IsStandard)
    (hData3 : C'.order_nonpos_and_gap_encard_eq = C.order_nonpos_and_gap_encard_eq) {I : Ideal R} {Φ : R⸨X⸩ ≃ₐ[R] R⸨X⸩} (hiso : C.EquivariantBasisChanges C' 1 Φ)
    (hΦ : ∀ y, Φ y - y ∈ laurentCoeffIdeal I) (j : ℕ) (w : ℤ) : C'.c j w - C.c j w ∈ I := by
  classical
  set ρ := Ideal.Quotient.mk I
  have hMapEq12 : ∀ y : R⸨X⸩, (Φ y).map ρ = y.map ρ := fun y => by
    ext n
    simp only [HahnSeries.map_coeff]
    exact Ideal.Quotient.eq.2 (by simpa [HahnSeries.coeff_sub] using hΦ y n)
  obtain ⟨hvalid, -, -, -, hMapSpec6⟩ := (hS.hReduce R g C hC).2.2.2.2.2.1 (R ⧸ I) ρ
  have hvalid' := ((hS.hReduce R g C' hC').2.2.2.2.2.1 (R ⧸ I) ρ).1
  have hRefl2 : IsLeadingScaledAuto (Units.map (ρ : R →* R ⧸ I) 1) AlgEquiv.refl := by
    rw [map_one]
    exact (hS.base2 (R ⧸ I)).1
  have hMulEq := (hMapSpec6 C' 1 Φ AlgEquiv.refl hC' hiso hRefl2 fun y => (hMapEq12 y).symm).2
  have hRingEq2 : (C'.map ρ).ring = (C.map ρ).ring := by
    rw [← hMulEq]
    ext z
    simp
  have heq := (hS.hReduce (R ⧸ I) g (C.map ρ) hvalid).2.2.1 (C'.map ρ) hvalid'
    (by simp only [SaturatedFiltration.map, hData3]) hRingEq2
  have := congrArg (fun D : SaturatedFiltration (R ⧸ I) g => (D.f j).coeff (w - j)) heq
  simp only [SaturatedFiltration.map, HahnSeries.map_coeff] at this
  exact Ideal.Quotient.eq.1 this

private theorem uniformizer_first_order_formula (hS : FiltrationProperties) (C : SaturatedFiltration R g) (h2g : C.f (2 * g) = single (-(2 * g : ℕ) : ℤ) 1)
    {I : Ideal R} {b : Fin (2 * g) → R} (hb : ∀ h, b h ∈ I) {Φ : R⸨X⸩ ≃ₐ[R] R⸨X⸩} (hΦ : IsLeadingScaledAuto 1 Φ)
    (hCompat23 : ∀ y, Φ y - y ∈ laurentCoeffIdeal I) (hImageSpec4 : Φ (C.subst_computed_inputs b) = single (-(2 * g : ℕ) : ℤ) 1) :
    (2 * g : ℕ) • (Φ (single 1 1) - single 1 1) - single (2 * g + 1 : ℤ) 1 * ∑ h, b h • C.f h ∈
      laurentCoeffIdeal (I ^ 2) := by
  set ε := Φ (single 1 1) - single 1 1
  set B := ∑ h, b h • C.f h
  set hInvol := LaurentSeries.derivative R (single (-(2 * g : ℕ) : ℤ) (1 : R))
  have hy0 : C.subst_computed_inputs b = single (-(2 * g : ℕ) : ℤ) 1 + B := by rw [SaturatedFiltration.subst_computed_inputs, h2g]
  have hDataZ := ((((hS.base2 R).2 1).2 Φ hΦ).2.2.2 I (hCompat23 (single 1 1)) (C.subst_computed_inputs b)).2
  rw [hImageSpec4, hy0, map_add] at hDataZ
  have hB : B ∈ laurentCoeffIdeal I := (laurentCoeffIdeal I).sum_mem fun h _ n => by
    rw [HahnSeries.coeff_smul, smul_eq_mul]
    exact I.mul_mem_right _ (hb h)
  have hB' : LaurentSeries.derivative R B ∈ laurentCoeffIdeal I := fun n => by
    rw [LaurentSeries.derivative_apply, LaurentSeries.hasseDeriv_coeff]
    exact zsmul_mem (hB _) _
  have hEpsBound15 : ε * LaurentSeries.derivative R B ∈ laurentCoeffIdeal (I ^ 2) := by
    rw [sq]
    exact mul_mem_laurent_coeff_ideal (hCompat23 _) hB'
  have hs2 : single (2 * g + 1 : ℤ) 1 * hInvol = -((2 * g : ℕ) : R⸨X⸩) := by
    rw [← HahnSeries.single_zero_natCast, ← HahnSeries.single_neg]
    simp only [hInvol, LaurentSeries.derivative_apply, LaurentSeries.hasseDeriv_single,
      HahnSeries.single_mul_single, Ring.choose_one_right, one_mul]
    congr 1
    · congr 1
      push_cast
      ring
    · simp
  have key : (2 * g : ℕ) • ε - single (2 * g + 1 : ℤ) 1 * B =
      single (2 * g + 1 : ℤ) 1 * (single (-(2 * g : ℕ) : ℤ) 1 - (single (-(2 * g : ℕ) : ℤ) 1 + B) -
        ε * (hInvol + LaurentSeries.derivative R B)) + single (2 * g + 1 : ℤ) 1 * (ε * LaurentSeries.derivative R B) := by
    rw [nsmul_eq_mul]
    linear_combination ε * hs2
  rw [key]
  exact (laurentCoeffIdeal (I ^ 2)).add_mem ((laurentCoeffIdeal (I ^ 2)).mul_mem_left _ hDataZ)
    ((laurentCoeffIdeal (I ^ 2)).mul_mem_left _ hEpsBound15)

private theorem top_gap_coeff_first_order_formula (hS : FiltrationProperties) (C C' : SaturatedFiltration R g) (hC : C.IsStandard) (hC' : C'.IsStandard)
    (hData3 : C'.order_nonpos_and_gap_encard_eq = C.order_nonpos_and_gap_encard_eq) {I : Ideal R} {Φ : R⸨X⸩ ≃ₐ[R] R⸨X⸩} (hiso : C.EquivariantBasisChanges C' 1 Φ)
    (hΦ : ∀ y, Φ y - y ∈ laurentCoeffIdeal I) (k : ℕ) :
    (C'.f k).coeff (-(C.top : ℤ)) - (C.f k).coeff (-(C.top : ℤ)) - C.partner_orientation_spec C.top (Φ (C.f k) - C.f k) ∈
      I ^ 2 := by
  set t := C.top
  set y := Φ (C.f k)
  have hfin : ∀ (x : R⸨X⸩) (e : ℕ → R), (Function.support fun l : ℕ => x.coeff (-(l : ℤ)) * e l).Finite :=
    fun x e => (finite_nonpositive_coeff_support x).subset fun l hl => left_ne_zero_of_mul hl
  have hy : y ∈ C'.ring := by
    rw [← hiso.2]
    exact Subalgebra.mem_map.2 ⟨C.f k, Algebra.subset_adjoin ⟨k, rfl⟩, rfl⟩
  have hExp := ((hS.hReduce R g C' hC').1 y).1 hy
  have hCoeffBound : y.coeff (-(t : ℤ)) = ∑ᶠ l : ℕ, y.coeff (-(l : ℤ)) * (C'.f l).coeff (-(t : ℤ)) := by
    have hs : (Function.support fun l : ℕ => y.coeff (-(l : ℤ)) • C'.f l).Finite :=
      (finite_nonpositive_coeff_support y).subset fun l hl h0 => hl (by simp only [h0, zero_smul])
    have := (HahnSeries.coeff.addMonoidHom (R := R) (-(t : ℤ))).map_finsum hs
    simp only [HahnSeries.coeff.addMonoidHom_apply, HahnSeries.coeff_smul, smul_eq_mul] at this
    rw [← this, ← hExp]
  have hA : ∑ᶠ l : ℕ, (C.f k).coeff (-(l : ℤ)) * (C'.f l).coeff (-(t : ℤ)) = (C'.f k).coeff (-(t : ℤ)) := by
    rw [finsum_eq_single _ k]
    · by_cases hk : k ∈ C.order_nonpos_and_gap_encard_eq
      · simp [hC.zero k hk, hC'.zero k (hData3 ▸ hk)]
      · simp [hC.coeffSingle k hk k hk]
    · intro l hl
      by_cases hlg : l ∈ C.order_nonpos_and_gap_encard_eq
      · simp [hC'.zero l (hData3 ▸ hlg)]
      by_cases hk : k ∈ C.order_nonpos_and_gap_encard_eq
      · simp [hC.zero k hk]
      · simp [hC.coeffSingle k hk l hlg, hl]
  have hdiff : ∀ l : ℕ, (C'.f l).coeff (-(t : ℤ)) - (C.f l).coeff (-(t : ℤ)) ∈ I := fun l => by
    have := basis_change_coeff_sub_mem hS C C' hC hC' hData3 hiso hΦ l ((l : ℤ) - t)
    simpa only [SaturatedFiltration.c, sub_sub_cancel_left] using this
  have h1 : ∑ᶠ l : ℕ, y.coeff (-(l : ℤ)) * (C'.f l).coeff (-(t : ℤ)) =
      ∑ᶠ l : ℕ, (C.f k).coeff (-(l : ℤ)) * (C'.f l).coeff (-(t : ℤ)) +
        ∑ᶠ l : ℕ, (y - C.f k).coeff (-(l : ℤ)) * (C'.f l).coeff (-(t : ℤ)) := by
    rw [← finsum_add_distrib (hfin _ _) (hfin _ _)]
    exact finsum_congr fun l => by rw [HahnSeries.coeff_sub]; ring
  have h2 : ∑ᶠ l : ℕ, (y - C.f k).coeff (-(l : ℤ)) * ((C'.f l).coeff (-(t : ℤ)) - (C.f l).coeff (-(t : ℤ))) =
      ∑ᶠ l : ℕ, (y - C.f k).coeff (-(l : ℤ)) * (C'.f l).coeff (-(t : ℤ)) -
        ∑ᶠ l : ℕ, (y - C.f k).coeff (-(l : ℤ)) * (C.f l).coeff (-(t : ℤ)) := by
    rw [← finsum_sub_distrib (hfin _ _) (hfin _ _)]
    exact finsum_congr fun l => by ring
  have hmem : ∑ᶠ l : ℕ, (y - C.f k).coeff (-(l : ℤ)) *
      ((C'.f l).coeff (-(t : ℤ)) - (C.f l).coeff (-(t : ℤ))) ∈ I ^ 2 :=
    finsum_mem_ideal fun l => by
      rw [sq]
      exact Ideal.mul_mem_mul (hΦ (C.f k) _) (hdiff l)
  have hE : (C'.f k).coeff (-(t : ℤ)) - (C.f k).coeff (-(t : ℤ)) - C.partner_orientation_spec t (y - C.f k) =
      -∑ᶠ l : ℕ, (y - C.f k).coeff (-(l : ℤ)) * ((C'.f l).coeff (-(t : ℤ)) - (C.f l).coeff (-(t : ℤ))) := by
    unfold SaturatedFiltration.partner_orientation_spec
    rw [HahnSeries.coeff_sub]
    linear_combination (-1 : R) * hCoeffBound - h1 - hA + h2
  rw [hE]
  exact (I ^ 2).neg_mem hmem

theorem first_order_normalization_lift : FirstOrderLiftFromSeries := by
  intro hS R _ g C I b hg hUpper hC h2g hI hB7 hCValid
  obtain ⟨Φ, ⟨hΦ, hImageSpec4⟩, -⟩ :=
    hS.root R (2 * g) (C.subst_computed_inputs b) (by omega) (is_unit_two_mul_genus_of_small hg hUpper) (is_monic_pole_subst_computed_inputs2 C hC h2g b)
  have hCompat23 := normalizing_auto_congruent_id hS C hg hUpper h2g hB7 hΦ hImageSpec4
  obtain ⟨C', hC', hData3, hiso⟩ :=
    (hS.move R g C 1 Φ C.order_nonpos_and_gap_encard_eq hC hΦ ⟨hC.card, hC.range⟩).1 (gap_minor_unit_of_congruent_id C hC hI hCompat23)
  refine ⟨C', ⟨hCValid, hC', hData3, Φ, hiso, hImageSpec4⟩, basis_change_coeff_sub_mem hS C C' hC hC' hData3 hiso hCompat23, ?_⟩
  intro h _
  have htop : C'.top = C.top := by simp only [SaturatedFiltration.top, hData3]
  set k := C.top + 2 * g - h
  set P := minorPairingAddHom C C.top
  set ε := Φ (single 1 1) - single 1 1
  set d := LaurentSeries.derivative R (C.f k)
  have h1 := top_gap_coeff_first_order_formula hS C C' hC hC' hData3 hiso hCompat23 k
  have h2 := uniformizer_first_order_formula hS C h2g hB7 hΦ hCompat23 hImageSpec4
  have h3 : P (Φ (C.f k) - C.f k - ε * d) ∈ I ^ 2 :=
    minor_pairing_mem_ideal C C.top ((((hS.base2 R).2 1).2 Φ hΦ).2.2.2 I (hCompat23 (single 1 1)) (C.f k)).2
  have h4 : P (((2 * g : ℕ) • ε - single (2 * g + 1 : ℤ) 1 * ∑ h', b h' • C.f h') * d) ∈ I ^ 2 :=
    minor_pairing_mem_ideal C C.top ((laurentCoeffIdeal (I ^ 2)).mul_mem_right d h2)
  have h5 : P (single (2 * g + 1 : ℤ) 1 * (∑ h', b h' • C.f h') * d) =
      ∑ h', b h' * C.partner_orientation_spec C.top (single (2 * g + 1 : ℤ) 1 * C.f h'.1 * d) := by
    rw [Finset.mul_sum, Finset.sum_mul, map_sum]
    refine Finset.sum_congr rfl fun h' _ => ?_
    rw [show single (2 * g + 1 : ℤ) 1 * (b h' • C.f h'.1) * d =
        b h' • (single (2 * g + 1 : ℤ) 1 * C.f h'.1 * d) by
      rw [smul_eq_algebraMap_mul, smul_eq_algebraMap_mul]; ring]
    exact partner_orientation_spec_smul C C.top _ _
  rw [sub_mul, map_sub, smul_mul_assoc, map_nsmul, h5] at h4
  rw [map_sub] at h3
  have hP : ∀ y, P y = C.partner_orientation_spec C.top y := fun _ => rfl
  simp only [hP] at h1 h3 h4
  unfold SaturatedFiltration.residualTerm
  rw [htop]
  have key : ((2 * g : ℕ) : R) * ((C'.f k).coeff (-(C.top : ℤ)) - (C.f k).coeff (-(C.top : ℤ))) -
      ∑ h', b h' * C.partner_orientation_spec C.top (single (2 * g + 1 : ℤ) 1 * C.f h'.1 * d) =
      ((2 * g : ℕ) : R) * ((C'.f k).coeff (-(C.top : ℤ)) - (C.f k).coeff (-(C.top : ℤ)) -
        C.partner_orientation_spec C.top (Φ (C.f k) - C.f k)) +
      ((2 * g : ℕ) : R) * (C.partner_orientation_spec C.top (Φ (C.f k) - C.f k) - C.partner_orientation_spec C.top (ε * d)) +
      ((2 * g : ℕ) • C.partner_orientation_spec C.top (ε * d) -
        ∑ h', b h' * C.partner_orientation_spec C.top (single (2 * g + 1 : ℤ) 1 * C.f h'.1 * d)) := by
    rw [nsmul_eq_mul]
    ring
  rw [key]
  exact (I ^ 2).add_mem ((I ^ 2).add_mem ((I ^ 2).mul_mem_left _ h1) ((I ^ 2).mul_mem_left _ h3)) h4

end ArithmeticCore.MilnorWood2.Genus2.LaurentFiltrations
