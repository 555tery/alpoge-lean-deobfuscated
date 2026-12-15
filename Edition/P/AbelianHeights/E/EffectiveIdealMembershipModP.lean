/- Reading edition
Uses division by monic Gröbner-type bases and clearing rational denominators to show ideal
membership over large-characteristic fields admits cofactors whose degree exceeds the
target degree by a uniform constant.
-/

module
public import P.AbelianHeights.E.EffectiveSaturationAndIdealMembership
import Mathlib.RingTheory.MvPolynomial.Groebner
import Mathlib.RingTheory.MvPolynomial.MonomialOrder.DegLex
import Mathlib.Data.Finsupp.PWO
import Mathlib.RingTheory.Localization.Away.Basic

noncomputable section

namespace ArithmeticCore.AbelianHeights2

open MvPolynomial MonomialOrder

variable {σ : Type*}

private def IsReducedWrt {R J : Type*} [CommSemiring R] (d : J → σ →₀ ℕ)
    (r : MvPolynomial σ R) : Prop :=
  ∀ c j, d j ≤ c → r.coeff c = 0

private lemma IsReducedWrt.sub2 {R J : Type*} [CommRing R] {d : J → σ →₀ ℕ}
    {a b : MvPolynomial σ R} (ha : IsReducedWrt d a) (hb : IsReducedWrt d b) :
    IsReducedWrt d (a - b) := fun c j h => by simp [ha c j h, hb c j h]

private lemma IsReducedWrt.add {R J : Type*} [CommSemiring R] {d : J → σ →₀ ℕ}
    {a b : MvPolynomial σ R} (ha : IsReducedWrt d a) (hb : IsReducedWrt d b) :
    IsReducedWrt d (a + b) := fun c j h => by simp [ha c j h, hb c j h]

private lemma IsReducedWrt.smul {R J : Type*} [CommSemiring R] {d : J → σ →₀ ℕ}
    {a : MvPolynomial σ R} (ha : IsReducedWrt d a) (c : R) :
    IsReducedWrt d (c • a) := fun e j h => by simp [ha e j h]

private lemma IsReducedWrt.map {R S J : Type*} [CommSemiring R] [CommSemiring S]
    {d : J → σ →₀ ℕ} {a : MvPolynomial σ R} (ha : IsReducedWrt d a) (φ : R →+* S) :
    IsReducedWrt d (MvPolynomial.map φ a) := fun e j h => by simp [coeff_map, ha e j h]

private lemma isReducedWrt_monomial {R J : Type*} [CommSemiring R] {d : J → σ →₀ ℕ}
    {n : σ →₀ ℕ} (hn : ∀ j, ¬ d j ≤ n) (c : R) : IsReducedWrt d (monomial n c) := by
  classical
  intro e j h
  rw [coeff_monomial, ite_eq_right_iff]
  rintro rfl
  exact absurd h (hn j)

private lemma IsReducedWrt.not_le_of_mem_support {R J : Type*} [CommSemiring R] {d : J → σ →₀ ℕ}
    {a : MvPolynomial σ R} (ha : IsReducedWrt d a) {c : σ →₀ ℕ} (hc : c ∈ a.support) (j : J) :
    ¬ d j ≤ c := fun h => (mem_support_iff.1 hc) (ha c j h)

private lemma exists_division_remainder {R J : Type*} [CommRing R] [Fintype J]
    (m : MonomialOrder σ) {g : J → MvPolynomial σ R} (hg : ∀ j, IsUnit (m.leadingCoeff (g j)))
    (f : MvPolynomial σ R) :
    ∃ q : J → MvPolynomial σ R, ∃ r, f = ∑ j, q j * g j + r ∧
      (∀ j, m.degree (g j * q j) ≼[m] m.degree f) ∧
        IsReducedWrt (fun j => m.degree (g j)) r := by
  classical
  obtain ⟨q, r, hf, hq, hr⟩ := m.div hg f
  refine ⟨fun j => q j, r, ?_, hq, fun c j h => ?_⟩
  · rw [hf, Finsupp.linearCombination_apply, Finsupp.sum_fintype _ _ (by simp)]
    simp [smul_eq_mul]
  · by_contra hc
    exact hr c (mem_support_iff.2 hc) j h

private lemma reduced_mem_span_eq_zero {R K J κ : Type*} [CommRing R] [Field K] [Finite J]
    (φ : R →+* K) (m : MonomialOrder σ) (G : κ → MvPolynomial σ R)
    (g : J → MvPolynomial σ R) (hg : ∀ j, IsUnit (m.leadingCoeff (g j)))
    (hgMem12 : ∀ j, g j ∈ Ideal.span (Set.range G))
    (hR : ∀ v ∈ Ideal.span (Set.range G), IsReducedWrt (fun j => m.degree (g j)) v → v = 0)
    {r : MvPolynomial σ K} (hr : r ∈ Ideal.span (Set.range fun k => map φ (G k)))
    (hReduced22 : IsReducedWrt (fun j => m.degree (g j)) r) : r = 0 := by
  classical
  have := Fintype.ofFinite J
  set d : J → σ →₀ ℕ := fun j => m.degree (g j) with hd
  have hDivEq2 : ∀ n : σ →₀ ℕ, ∃ s : MvPolynomial σ R,
      monomial n 1 - s ∈ Ideal.span (Set.range G) ∧ IsReducedWrt d s := by
    intro n
    obtain ⟨q, s, hf, -, hs⟩ := exists_division_remainder m hg (monomial n (1 : R))
    refine ⟨s, ?_, hs⟩
    rw [hf, add_sub_cancel_right]
    exact Ideal.sum_mem _ fun j _ => Ideal.mul_mem_left _ _ (hgMem12 j)
  choose s hsMem15 hsSpec6 using hDivEq2
  have hMonomial : ∀ n, (∀ j, ¬ d j ≤ n) → s n = monomial n 1 := by
    intro n hn
    have h0 := hR _ (hsMem15 n) ((isReducedWrt_monomial hn 1).sub2 (hsSpec6 n))
    exact (sub_eq_zero.1 h0).symm
  let T : MvPolynomial σ R →ₗ[R] MvPolynomial σ R := (basisMonomials σ R).constr R s
  let π : MvPolynomial σ K →ₗ[K] MvPolynomial σ K :=
    (basisMonomials σ K).constr K fun n => map φ (s n)
  have hT : ∀ n c, T (monomial n c) = c • s n := by
    intro n c
    have : monomial n c = c • (basisMonomials σ R n) := by
      simp [coe_basisMonomials, smul_monomial]
    rw [this, map_smul, Module.Basis.constr_basis]
  have hπ : ∀ n c, π (monomial n c) = c • map φ (s n) := by
    intro n c
    have : monomial n c = c • (basisMonomials σ K n) := by
      simp [coe_basisMonomials, smul_monomial]
    rw [this, map_smul, Module.Basis.constr_basis]
  have hMapAux12 : ∀ v, π (map φ v) = map φ (T v) := by
    intro v
    induction v using MvPolynomial.induction_on' with
    | monomial n c => rw [map_monomial, hπ, hT, smul_eq_C_mul, smul_eq_C_mul, map_mul, map_C]
    | add a b ha hb => rw [map_add, map_add, ha, hb, map_add, map_add]
  have hTBound5 : ∀ v, IsReducedWrt d (T v) := by
    intro v
    induction v using MvPolynomial.induction_on' with
    | monomial n c => rw [hT]; exact (hsSpec6 n).smul c
    | add a b ha hb => rw [map_add]; exact ha.add hb
  have hNotMem22 : ∀ v, v - T v ∈ Ideal.span (Set.range G) := by
    intro v
    induction v using MvPolynomial.induction_on' with
    | monomial n c =>
      have : monomial n c - T (monomial n c) = C c * (monomial n 1 - s n) := by
        rw [hT, mul_sub, C_mul_monomial, mul_one, smul_eq_C_mul]
      rw [this]
      exact Ideal.mul_mem_left _ _ (hsMem15 n)
    | add a b ha hb =>
      have : a + b - T (a + b) = (a - T a) + (b - T b) := by rw [map_add]; ring
      rw [this]
      exact Ideal.add_mem _ ha hb
  have hT0 : ∀ v ∈ Ideal.span (Set.range G), T v = 0 := by
    intro v hWitness
    refine hR _ ?_ (hTBound5 v)
    have := Ideal.sub_mem _ hWitness (hNotMem22 v)
    rwa [sub_sub_cancel] at this
  have hMapMulZero : ∀ k a, π (a * map φ (G k)) = 0 := by
    intro k a
    induction a using MvPolynomial.induction_on' with
    | monomial n c =>
      have : monomial n c * map φ (G k) = c • map φ (monomial n 1 * G k) := by
        rw [map_mul, map_monomial, map_one, smul_eq_C_mul, ← mul_assoc, C_mul_monomial, mul_one]
      rw [this, map_smul, hMapAux12,
        hT0 _ (Ideal.mul_mem_left _ _ (Ideal.subset_span ⟨k, rfl⟩)), map_zero, smul_zero]
    | add a b ha hb => rw [add_mul, map_add, ha, hb, add_zero]
  have hPiEval : ∀ x ∈ Ideal.span (Set.range fun k => map φ (G k)), ∀ a, π (a * x) = 0 := by
    intro x hx
    induction hx using Submodule.span_induction with
    | mem x hx =>
      obtain ⟨k, rfl⟩ := hx
      exact hMapMulZero k
    | zero => intro a; simp
    | add x y _ _ hx hy => intro a; rw [mul_add, map_add, hx, hy, add_zero]
    | smul b x _ hx => intro a; rw [smul_eq_mul, ← mul_assoc]; exact hx _
  have hPiAux2 : π r = r := by
    conv_rhs => rw [r.as_sum]
    conv_lhs => rw [r.as_sum]
    rw [map_sum]
    refine Finset.sum_congr rfl fun n hn => ?_
    rw [hπ, hMonomial n (hReduced22.not_le_of_mem_support hn), map_monomial, map_one, smul_monomial, smul_eq_mul, mul_one]
  rw [← hPiAux2, ← one_mul r, hPiEval r hr]

private lemma degree_map_of_leadingCoeff_ne {R S : Type*} [CommSemiring R] [CommSemiring S] (m : MonomialOrder σ)
    (φ : R →+* S) {f : MvPolynomial σ R} (hf : φ (m.leadingCoeff f) ≠ 0) :
    m.degree (map φ f) = m.degree f := by
  apply m.toSyn.injective
  apply le_antisymm
  · exact m.degree_le_iff.2 fun c hc => m.le_degree (support_map_subset _ _ hc)
  · exact m.le_degree (by rwa [mem_support_iff, coeff_map])

private lemma leadingCoeff_map_of_ne {R S : Type*} [CommSemiring R] [CommSemiring S]
    (m : MonomialOrder σ) (φ : R →+* S) {f : MvPolynomial σ R} (hf : φ (m.leadingCoeff f) ≠ 0) :
    m.leadingCoeff (map φ f) = φ (m.leadingCoeff f) := by
  rw [MonomialOrder.leadingCoeff, degree_map_of_leadingCoeff_ne m φ hf, coeff_map, MonomialOrder.leadingCoeff]

private lemma exists_monic_groebner_basis {F : Type*} [Field F] [Finite σ] (m : MonomialOrder σ)
    (I : Ideal (MvPolynomial σ F)) :
    ∃ (s : Finset (σ →₀ ℕ)) (g : s → MvPolynomial σ F), (∀ j, g j ∈ I) ∧
      (∀ j, m.leadingCoeff (g j) = 1) ∧
      ∀ v ∈ I, v ≠ 0 → ∃ j, m.degree (g j) ≤ m.degree v := by
  classical
  set S : Set (σ →₀ ℕ) := {d | ∃ v ∈ I, v ≠ 0 ∧ m.degree v = d} with hS
  set M : Set (σ →₀ ℕ) := {d | d ∈ S ∧ ∀ e ∈ S, e ≤ d → e = d} with hM
  have hanti : IsAntichain (· ≤ ·) M := fun a ha b hb hab hle => hab (hb.2 a ha.1 hle)
  have hfin : M.Finite := WellQuasiOrderedLE.finite_of_isAntichain hanti
  have hBelowFind : ∀ d ∈ S, ∃ e ∈ M, e ≤ d := by
    intro d hd
    obtain ⟨e, ⟨hEraseSumLe, hed⟩, hBelowFind⟩ :=
      wellFounded_lt.has_min {e | e ∈ S ∧ e ≤ d} ⟨d, hd, le_rfl⟩
    refine ⟨e, ⟨hEraseSumLe, fun x hx hxe => ?_⟩, hed⟩
    by_contra hNonzero
    exact hBelowFind x ⟨hx, hxe.trans hed⟩ (lt_of_le_of_ne hxe hNonzero)
  have hWitness : ∀ d : hfin.toFinset, ∃ v ∈ I, v ≠ 0 ∧ m.degree v = d := fun d =>
    ((hfin.mem_toFinset.1 d.2).1)
  choose v hSupport3 hvNe8 hMulAux using hWitness
  have hlc : ∀ d, m.leadingCoeff (v d) ≠ 0 := fun d => m.leadingCoeff_ne_zero_iff.2 (hvNe8 d)
  have hdeg : ∀ d, m.degree (C (m.leadingCoeff (v d))⁻¹ * v d) = m.degree (v d) := by
    intro d
    rw [m.degree_mul (by simpa using hlc d) (hvNe8 d), m.degree_C, zero_add]
  refine ⟨hfin.toFinset, fun d => C (m.leadingCoeff (v d))⁻¹ * v d,
    fun d => I.mul_mem_left _ (hSupport3 d), fun d => ?_, fun w hw hw0 => ?_⟩
  · rw [m.leadingCoeff_mul, MonomialOrder.leadingCoeff, m.degree_C, coeff_zero_C,
      inv_mul_cancel₀ (hlc d)]
  · obtain ⟨e, hSmallBound3, hwEq⟩ := hBelowFind _ ⟨w, hw, hw0, rfl⟩
    refine ⟨⟨e, hfin.mem_toFinset.2 hSmallBound3⟩, ?_⟩
    rw [hdeg, hMulAux]
    exact hwEq

private lemma div_den_mul_num_eq {D : ℕ} {q : ℚ} (h : q.den ∣ D) :
    (((D / q.den : ℕ) : ℤ) : ℚ) * q.num = D * q := by
  have hq : (q.den : ℚ) ≠ 0 := by exact_mod_cast q.den_ne_zero
  rw [Int.cast_natCast, Nat.cast_div h hq]
  nth_rewrite 3 [← Rat.num_div_den q]
  field_simp

private lemma exists_common_denominator_mv_polynomials {J κ : Type*} [Finite J] [Finite κ]
    (b : J → κ → MvPolynomial σ ℚ) :
    ∃ D : ℕ, 0 < D ∧ ∃ B : J → κ → MvPolynomial σ ℤ,
      ∀ j k, map (Int.castRingHom ℚ) (B j k) = C (D : ℚ) * b j k := by
  classical
  have := Fintype.ofFinite J
  have := Fintype.ofFinite κ
  set s : Finset ℚ := Finset.univ.biUnion fun j => Finset.univ.biUnion fun k =>
    (b j k).support.image (b j k).coeff with hs
  refine ⟨∏ q ∈ s, q.den, Finset.prod_pos fun q _ => q.den_pos, fun j k =>
    ∑ n ∈ (b j k).support, monomial n
      ((((∏ q ∈ s, q.den) / ((b j k).coeff n).den : ℕ) : ℤ) * ((b j k).coeff n).num),
    fun j k => ?_⟩
  conv_rhs => rw [(b j k).as_sum, Finset.mul_sum]
  rw [map_sum]
  refine Finset.sum_congr rfl fun n hn => ?_
  rw [map_monomial, C_mul_monomial, eq_intCast, Int.cast_mul]
  congr 1
  apply div_den_mul_num_eq
  apply Finset.dvd_prod_of_mem
  simp only [hs, Finset.mem_biUnion, Finset.mem_univ, Finset.mem_image, true_and]
  exact ⟨j, k, n, hn, rfl⟩

private lemma total_degree_map_le12 {R S : Type*} [CommSemiring R] [CommSemiring S] (φ : R →+* S)
    (f : MvPolynomial σ R) : (map φ f).totalDegree ≤ f.totalDegree :=
  Finset.sup_mono (support_map_subset _ _)

private lemma effective_membership_aux [LinearOrder σ] [WellFoundedGT σ] [Finite σ] {κ : Type*}
    [Fintype κ] (G : κ → MvPolynomial σ ℤ) : ∃ C p₀ : ℕ,
    ∀ (p : ℕ) [Fact p.Prime], p₀ < p → ∀ (K : Type) [Field K] [CharP K p] (f : MvPolynomial σ K),
      f ∈ Ideal.span (Set.range fun i => map (Int.castRingHom K) (G i)) →
      ∃ c : κ → MvPolynomial σ K, (∀ i, (c i).totalDegree ≤ f.totalDegree + C) ∧
        f = ∑ i, c i * map (Int.castRingHom K) (G i) := by
  classical
  set m : MonomialOrder σ := MonomialOrder.degLex
  set padicGL : κ → MvPolynomial σ ℚ := fun k => map (Int.castRingHom ℚ) (G k) with hRatDef
  obtain ⟨s, g, hgMem12, hg1, hgLe⟩ := exists_monic_groebner_basis m (Ideal.span (Set.range padicGL))
  have hb : ∀ j, ∃ b : κ → MvPolynomial σ ℚ, ∑ k, b k * padicGL k = g j := fun j =>
    Ideal.mem_span_range_iff_exists_fun.1 (hgMem12 j)
  choose b hb using hb
  obtain ⟨D, hD, B, hB⟩ := exists_common_denominator_mv_polynomials b
  set R := Localization.Away (D : ℤ)
  have hDAux7 : IsUnit ((Int.castRingHom ℚ) (D : ℤ)) := by
    simpa using (Nat.cast_ne_zero.2 hD.ne' : (D : ℚ) ≠ 0)
  set ψ : R →+* ℚ := IsLocalization.Away.lift (D : ℤ) hDAux7 with hψ
  have hPsiDiff : ψ.comp (algebraMap ℤ R) = Int.castRingHom ℚ := RingHom.ext_int _ _
  have hPsiInjective : Function.Injective ψ := by
    rw [IsLocalization.injective_iff_map_algebraMap_eq (Submonoid.powers (D : ℤ))]
    intro x y
    have hinj : Function.Injective (algebraMap ℤ R) :=
      IsLocalization.injective R (powers_le_nonZeroDivisors_of_noZeroDivisors
        (show (D : ℤ) ≠ 0 by exact_mod_cast hD.ne'))
    rw [hinj.eq_iff, hψ, IsLocalization.Away.lift_eq, IsLocalization.Away.lift_eq]
    simp
  set u : R := IsLocalization.Away.invSelf (D : ℤ)
  have hImageUnit : ψ u * D = 1 := by
    have := congrArg ψ (IsLocalization.Away.mul_invSelf (S := R) (D : ℤ))
    rw [map_mul, map_one, hψ, IsLocalization.Away.lift_eq] at this
    simpa [mul_comm] using this
  set hRAuxiliary : s → κ → MvPolynomial σ R := fun j k => C u * map (algebraMap ℤ R) (B j k) with hbAux2
  set FiniteGrowthAlgebra : κ → MvPolynomial σ R := fun k => map (algebraMap ℤ R) (G k) with hLiftDef8
  set scaleMatReal : s → MvPolynomial σ R := fun j => ∑ k, hRAuxiliary j k * FiniteGrowthAlgebra k with hgAux
  have hSizeBound31 : ∀ j k, map ψ (hRAuxiliary j k) = b j k := by
    intro j k
    rw [hbAux2, map_mul, map_C, map_map, hPsiDiff, hB, ← mul_assoc, ← C_mul, hImageUnit, C_1, one_mul]
  have hPsiG : ∀ k, map ψ (FiniteGrowthAlgebra k) = padicGL k := fun k => by rw [hLiftDef8, hRatDef, map_map, hPsiDiff]
  have hProductSpec : ∀ j, map ψ (scaleMatReal j) = g j := by
    intro j
    rw [hgAux, ← hb j, map_sum]
    simp only [map_mul, hSizeBound31, hPsiG]
  have hLeadingCoeff3 : ∀ j, ψ (m.leadingCoeff (scaleMatReal j)) = 1 := by
    intro j
    have hNonzero : scaleMatReal j ≠ 0 := by
      intro hz
      have := hg1 j
      rw [← hProductSpec j, hz, map_zero, m.leadingCoeff_zero] at this
      exact zero_ne_one this
    have h0 : ψ (m.leadingCoeff (scaleMatReal j)) ≠ 0 := by
      rw [← map_zero ψ]
      exact fun h => (m.leadingCoeff_ne_zero_iff.2 hNonzero) (hPsiInjective h)
    have h := hg1 j
    rw [← hProductSpec j, leadingCoeff_map_of_ne m ψ h0] at h
    exact h
  have hFinrank4 : ∀ j, m.degree (g j) = m.degree (scaleMatReal j) := fun j => by
    rw [← hProductSpec j, degree_map_of_leadingCoeff_ne m ψ (by rw [hLeadingCoeff3 j]; exact one_ne_zero)]
  have hOneLeLeadingCoeff : ∀ j, m.leadingCoeff (scaleMatReal j) = 1 := fun j => hPsiInjective (by rw [hLeadingCoeff3 j, map_one])
  have hR : ∀ v ∈ Ideal.span (Set.range FiniteGrowthAlgebra), IsReducedWrt (fun j => m.degree (scaleMatReal j)) v → v = 0 := by
    intro v hWitness hReduced22
    have hQEval2 : map ψ v ∈ Ideal.span (Set.range padicGL) := by
      have hle : Ideal.span (Set.range FiniteGrowthAlgebra) ≤
          (Ideal.span (Set.range padicGL)).comap (MvPolynomial.map ψ) := by
        rw [Ideal.span_le]
        rintro _ ⟨k, rfl⟩
        simp only [SetLike.mem_coe, Ideal.mem_comap]
        rw [hPsiG]
        exact Ideal.subset_span ⟨k, rfl⟩
      exact hle hWitness
    by_contra hvNe8
    have hValNe3 : map ψ v ≠ 0 := fun h => hvNe8 (map_injective ψ hPsiInjective (by rw [h, map_zero]))
    obtain ⟨j, hj⟩ := hgLe _ hQEval2 hValNe3
    have hReduction26 := hReduced22.map ψ (m.degree (map ψ v)) j
      (show m.degree (scaleMatReal j) ≤ _ by rw [← hFinrank4]; exact hj)
    exact (m.degree_mem_support_iff _).2 hValNe3 |> mem_support_iff.1 <| hReduction26
  refine ⟨Finset.univ.sup fun pair7 : s × κ => (hRAuxiliary pair7.1 pair7.2).totalDegree, D,
    fun p _ hp K _ _ f hf => ?_⟩
  have hDAux4 : IsUnit ((Int.castRingHom K) (D : ℤ)) := by
    rw [eq_intCast, Int.cast_natCast, isUnit_iff_ne_zero]
    intro h0
    rw [CharP.cast_eq_zero_iff K p] at h0
    exact absurd (Nat.le_of_dvd hD h0) (not_le.2 hp)
  set φ : R →+* K := IsLocalization.Away.lift (D : ℤ) hDAux4 with hφ
  have hφc : φ.comp (algebraMap ℤ R) = Int.castRingHom K := RingHom.ext_int _ _
  have hMapEq26 : ∀ k, map φ (FiniteGrowthAlgebra k) = map (Int.castRingHom K) (G k) := fun k => by
    rw [hLiftDef8, map_map, hφc]
  have hLeadingCoeffMap : ∀ j, φ (m.leadingCoeff (scaleMatReal j)) = 1 := fun j => by rw [hOneLeLeadingCoeff, map_one]
  have hFractionDegree : ∀ j, m.degree (map φ (scaleMatReal j)) = m.degree (scaleMatReal j) := fun j =>
    degree_map_of_leadingCoeff_ne m φ (by rw [hLeadingCoeffMap]; exact one_ne_zero)
  have hLeadingCoeff6 : ∀ j, m.leadingCoeff (map φ (scaleMatReal j)) = 1 := fun j => by
    rw [leadingCoeff_map_of_ne m φ (by rw [hLeadingCoeffMap]; exact one_ne_zero), hLeadingCoeffMap]
  obtain ⟨q, r, hDivision, hqDeg, hrReduced⟩ :=
    exists_division_remainder m (g := fun j => map φ (scaleMatReal j))
      (fun j => by rw [hLeadingCoeff6]; exact isUnit_one) f
  have hIK : Ideal.span (Set.range fun i => map (Int.castRingHom K) (G i)) =
      Ideal.span (Set.range fun k => map φ (FiniteGrowthAlgebra k)) := by
    simp only [hMapEq26]
  have hKAux6 : ∀ j, map φ (scaleMatReal j) = ∑ k, map φ (hRAuxiliary j k) * map (Int.castRingHom K) (G k) := by
    intro j
    rw [hgAux, map_sum]
    simp only [map_mul, hMapEq26]
  have hMapMemSpan : ∀ j,
      map φ (scaleMatReal j) ∈ Ideal.span (Set.range fun i => map (Int.castRingHom K) (G i)) := by
    intro j
    rw [hKAux6]
    exact Ideal.sum_mem _ fun k _ => Ideal.mul_mem_left _ _ (Ideal.subset_span ⟨k, rfl⟩)
  have hr0 : r = 0 := by
    apply reduced_mem_span_eq_zero φ m FiniteGrowthAlgebra scaleMatReal (fun j => by rw [hOneLeLeadingCoeff]; exact isUnit_one)
      (fun j => Ideal.sum_mem _ fun k _ => Ideal.mul_mem_left _ _ (Ideal.subset_span ⟨k, rfl⟩))
      hR
    · rw [← hIK]
      have hr : r = f - ∑ j, q j * map φ (scaleMatReal j) := by rw [hDivision]; ring
      rw [hr]
      exact Ideal.sub_mem _ hf (Ideal.sum_mem _ fun j _ => Ideal.mul_mem_left _ _ (hMapMemSpan j))
    · intro c j h
      exact hrReduced c j (show m.degree (map φ (scaleMatReal j)) ≤ c by rw [hFractionDegree]; exact h)
  refine ⟨fun k => ∑ j, q j * map φ (hRAuxiliary j k), fun k => ?_, ?_⟩
  · refine (totalDegree_finsetSum _ _).trans (Finset.sup_le fun j _ => ?_)
    refine (totalDegree_mul _ _).trans (add_le_add ?_ ?_)
    · by_cases hqZero4 : q j = 0
      · simp [hqZero4]
      have hg0 : map φ (scaleMatReal j) ≠ 0 := by
        intro h0
        have := hLeadingCoeff6 j
        rw [h0, m.leadingCoeff_zero] at this
        exact zero_ne_one this
      have h1 := degLex_totalDegree_monotone (hqDeg j)
      rw [totalDegree_mul_of_isDomain hg0 hqZero4] at h1
      omega
    · exact (total_degree_map_le12 φ _).trans
        (Finset.le_sup (f := fun pair7 : s × κ => (hRAuxiliary pair7.1 pair7.2).totalDegree) (Finset.mem_univ (j, k)))
  · rw [hDivision, hr0, add_zero]
    simp only [Finset.sum_mul, hKAux6, Finset.mul_sum, mul_assoc]
    exact Finset.sum_comm

public theorem effective_ideal_membership : effectiveIdealMembership := by
  intro ι κ _ _ G
  obtain ⟨_, _⟩ := exists_wellFoundedGT ι
  exact effective_membership_aux G

end ArithmeticCore.AbelianHeights2
