/- Reading edition
Uses relations between monic poles of coprime orders to propagate subring membership from
finitely many Laurent coefficients to entire series and filtration bases.
-/

import P.GeometricBounds.F.FiltrationTheoremDependencies

noncomputable section

open scoped LaurentSeries

namespace ArithmeticCore.MilnorWood2.Genus2.LaurentFiltrations

open HahnSeries (single)

variable {R : Type} [CommRing R]

private theorem low_coeffs_in_of_le {S : Set R} {k M M' : ℕ} {y : R⸨X⸩} (h : LowCoeffsIn S k M y) (hM : M' ≤ M) :
    LowCoeffsIn S k M' y :=
  fun w hw => h w (hw.trans hM)

private theorem low_coeffs_in_of_supported_in {S : Set R} {k M : ℕ} {y : R⸨X⸩} (h : SupportedIn S y) : LowCoeffsIn S k M y :=
  fun _ _ => h _

private theorem supported_in_subring_single_one (S : Subring R) (n : ℤ) : SupportedIn (S : Set R) (single n (1 : R)) := by
  intro m
  rw [HahnSeries.coeff_single]
  split_ifs
  · exact S.one_mem
  · exact S.zero_mem

private theorem is_unit_of_le_small_bound {S : Subring R} {g n : ℕ} (hS : IsUnit (small g : S)) (hn : 0 < n)
    (hn' : n ≤ (4 * g + 2) ^ 4) : IsUnit (n : S) :=
  isUnit_of_dvd_unit (Nat.cast_dvd_cast (Nat.dvd_factorial hn hn')) hS

private theorem four_genus_add_one_le_small_bound (g : ℕ) : 4 * g + 1 ≤ (4 * g + 2) ^ 4 :=
  (Nat.le_succ _).trans (Nat.le_self_pow (by norm_num) _)

private theorem supported_in_of_coprime_pair (hrel : TwoElementRelation) (hNondeg : Pair) [IsDomain R] {S : Subring R} {g : ℕ}
    {C : SaturatedFiltration R g} (hC : C.IsStandard) {a b : ℕ} {y z : R⸨X⸩} (ha : 0 < a) (hb : 0 < b) (hab : a.Coprime b)
    (hu : IsUnit (a : S)) (hy : IsMonicPole a y) (hz : IsMonicPole b z) (hYMem : y ∈ C.ring) (hzC : z ∈ C.ring)
    (hyS : SupportedIn (S : Set R) y) (hzLeS : LowCoeffsIn (S : Set R) b (a * b) z) : SupportedIn (S : Set R) z := by
  obtain ⟨F, hF⟩ := (hrel R a b y z ha hb hab hy hz).2.2.2 g C inferInstance hC hYMem hzC
  have hCoeffBound := (hrel R a b y z ha hb hab hy hz).2.1 F S hF (low_coeffs_in_of_supported_in hyS) hzLeS
  exact hNondeg R S a b y z F ha hu hy hz hF hCoeffBound hyS

private theorem coprime_succ (n : ℕ) : n.Coprime (n + 1) :=
  Nat.coprime_self_add_right.mpr (Nat.coprime_one_right _)

private theorem IsNormalizedGenerators.supported_in_of_low_coeffs_in (hrel : TwoElementRelation) (hNondeg : Pair) [IsDomain R] {S : Subring R} {g : ℕ}
    {C : SaturatedFiltration R g} (hg : 0 < g) (hS : IsUnit (small g : S)) (hC : C.IsStandard) {y : ℕ → R⸨X⸩}
    (hy : IsNormalizedGenerators g C.ring y)
    (hyS : ∀ j ∈ Set.Icc (2 * g) (4 * g + 1), LowCoeffsIn (S : Set R) j ((4 * g + 2) ^ 2) (y j)) :
    ∀ j ∈ Set.Icc (2 * g) (4 * g + 1), SupportedIn (S : Set R) (y j) := by
  have key : ∀ k, k ≤ 2 * g + 1 → SupportedIn (S : Set R) (y (2 * g + k)) := by
    intro k
    induction k with
    | zero =>
      intro _
      rw [Nat.add_zero, hy.1]
      exact supported_in_subring_single_one S _
    | succ k ih =>
      intro hk
      have hA := hy.2 (2 * g + k) ⟨by omega, by omega⟩
      have hB := hy.2 (2 * g + (k + 1)) ⟨by omega, by omega⟩
      have hunit : IsUnit ((2 * g + k : ℕ) : S) :=
        is_unit_of_le_small_bound hS (by omega) ((show 2 * g + k ≤ 4 * g + 1 by omega).trans (four_genus_add_one_le_small_bound g))
      refine supported_in_of_coprime_pair hrel hNondeg hC (by omega) (by omega) ?_ hunit hA.2 hB.2 hA.1 hB.1 (ih (by omega)) ?_
      · rw [show 2 * g + (k + 1) = 2 * g + k + 1 by omega]
        exact coprime_succ _
      · refine low_coeffs_in_of_le (hyS (2 * g + (k + 1)) ⟨by omega, by omega⟩) ?_
        have h1 : 2 * g + k ≤ 4 * g + 2 := by omega
        have h2 : 2 * g + (k + 1) ≤ 4 * g + 2 := by omega
        calc (2 * g + k) * (2 * g + (k + 1)) ≤ (4 * g + 2) * (4 * g + 2) := Nat.mul_le_mul h1 h2
          _ = (4 * g + 2) ^ 2 := (sq _).symm
  intro j hj
  obtain ⟨hj1, hj2⟩ := hj
  obtain ⟨k, rfl⟩ : ∃ k, j = 2 * g + k := ⟨j - 2 * g, by omega⟩
  exact key k (by omega)

private theorem IsNormalizedGenerators.ring_element_supported_in_of_low_coeffs_in (hrel : TwoElementRelation) (hNondeg : Pair) [IsDomain R] {S : Subring R} {g : ℕ}
    {C : SaturatedFiltration R g} (hg : 0 < g) (hS : IsUnit (small g : S)) (hC : C.IsStandard) {y : ℕ → R⸨X⸩}
    (hy : IsNormalizedGenerators g C.ring y) (hyAux8 : ∀ j ∈ Set.Icc (2 * g) (4 * g + 1), SupportedIn (S : Set R) (y j))
    {h : R⸨X⸩} (hh : h ∈ C.ring) (h0 : ∀ n < -(2 * g : ℤ), h.coeff n = 0)
    (hW : LowCoeffsIn (S : Set R) (2 * g) (2 * g * (2 * g + 1)) h) : SupportedIn (S : Set R) h := by
  have hA := hy.2 (2 * g) ⟨le_rfl, by omega⟩
  have hB := hy.2 (2 * g + 1) ⟨by omega, by omega⟩
  have hyMem := hyAux8 (2 * g + 1) ⟨by omega, by omega⟩
  have hz : IsMonicPole (2 * g + 1) (y (2 * g + 1) + h) := by
    refine ⟨?_, fun n hn => ?_⟩
    · rw [HahnSeries.coeff_add, hB.2.1, h0 _ (by push_cast; omega), add_zero]
    · rw [HahnSeries.coeff_add, hB.2.2 n hn, h0 n (by push_cast at hn; omega), add_zero]
  have hzLeS : LowCoeffsIn (S : Set R) (2 * g + 1) (2 * g * (2 * g + 1)) (y (2 * g + 1) + h) := by
    intro w hw
    rw [HahnSeries.coeff_add]
    refine S.add_mem (hyMem _) ?_
    rcases w with _ | w
    · rw [h0 _ (by push_cast; omega)]
      exact S.zero_mem
    · have hw' := hW w (by omega)
      have e : ((w + 1 : ℕ) : ℤ) - ((2 * g + 1 : ℕ) : ℤ) = (w : ℤ) - ((2 * g : ℕ) : ℤ) := by
        push_cast
        ring
      rw [e]
      exact hw'
  have hunit : IsUnit ((2 * g : ℕ) : S) :=
    is_unit_of_le_small_bound hS (by omega) ((show 2 * g ≤ 4 * g + 1 by omega).trans (four_genus_add_one_le_small_bound g))
  have hzMem3 := supported_in_of_coprime_pair hrel hNondeg hC (by omega) (by omega) (coprime_succ _) hunit hA.2 hz hA.1
    (C.ring.add_mem hB.1 hh) (hyAux8 _ ⟨le_rfl, by omega⟩) hzLeS
  intro n
  have e : h.coeff n = (y (2 * g + 1) + h).coeff n - (y (2 * g + 1)).coeff n := by
    rw [HahnSeries.coeff_add]
    ring
  rw [e]
  exact S.sub_mem (hzMem3 n) (hyMem n)

private theorem low_basis_coeff_zero_below_neg_two_g {g : ℕ} {C : SaturatedFiltration R g} (hC : C.IsStandard) {l : ℕ} (hl : l < 2 * g) {n : ℤ}
    (hn : n < -(2 * g : ℤ)) : (C.f l).coeff n = 0 := by
  by_cases hlg : l ∈ C.order_nonpos_and_gap_encard_eq
  · rw [hC.zero l hlg, HahnSeries.coeff_zero]
  · obtain ⟨k, rfl⟩ : ∃ k : ℕ, n = -(k : ℤ) := ⟨(-n).toNat, by omega⟩
    have hk : k ∉ C.order_nonpos_and_gap_encard_eq := fun hk => by have := (hC.range k hk).2; omega
    rw [hC.coeffSingle l hlg k hk]
    split_ifs with h
    · omega
    · rfl

private theorem all_basis_supported_of_initial_basis (hbl : BasisReduction) {S : Subring R} {g : ℕ} {C : SaturatedFiltration R g} (hg : 0 < g)
    (hC : C.IsStandard)
    (hN : C.MatchedGenerated) (hLow4 : ∀ j ≤ 4 * g + 1, SupportedIn (S : Set R) (C.f j)) : ∀ j, SupportedIn (S : Set R) (C.f j) := by
  obtain ⟨hsum, hMon, -⟩ := hbl R g C hC
  intro j
  induction j using Nat.strong_induction_on with
  | _ j ih =>
  by_cases hj : j ≤ 4 * g + 1
  · exact hLow4 j hj
  obtain ⟨m, rfl⟩ : ∃ m, j = m + 2 * g := ⟨j - 2 * g, by omega⟩
  have hNotMem3 : m + 2 * g ∉ C.order_nonpos_and_gap_encard_eq := fun h => by have := (hC.range _ h).2; omega
  have hIndBound : SupportedIn (S : Set R) (C.f m) := ih m (by omega)
  have hProdBound : ∀ n, (single (-(2 * g : ℕ) : ℤ) (1 : R) * C.f m).coeff n = (C.f m).coeff (n + 2 * g) := by
    intro n
    rw [HahnSeries.coeff_single_mul, one_mul]
    congr 1
    push_cast
    ring
  have hMulMem10 : SupportedIn (S : Set R) (single (-(2 * g : ℕ) : ℤ) (1 : R) * C.f m) := fun n => by
    rw [hProdBound]
    exact hIndBound _
  set d := C.f (m + 2 * g) - single (-(2 * g : ℕ) : ℤ) 1 * C.f m with hd
  have hNeZero2 : d ∈ C.ring := by
    rw [hd, ← hN.1]
    exact C.ring.sub_mem (Algebra.subset_adjoin ⟨_, rfl⟩)
      (C.ring.mul_mem (Algebra.subset_adjoin ⟨_, rfl⟩) (Algebra.subset_adjoin ⟨_, rfl⟩))
  have hPointwise : ∀ l : ℕ, SupportedIn (S : Set R) (d.coeff (-(l : ℤ)) • C.f l) := by
    intro l n
    rw [HahnSeries.coeff_smul, smul_eq_mul]
    by_cases hlg : l ∈ C.order_nonpos_and_gap_encard_eq
    · rw [hC.zero l hlg, HahnSeries.coeff_zero, mul_zero]
      exact S.zero_mem
    rcases lt_or_ge l (m + 2 * g) with hl | hl
    · refine S.mul_mem ?_ (ih l hl n)
      rw [hd, HahnSeries.coeff_sub, hC.coeffSingle _ hNotMem3 l hlg]
      refine S.sub_mem ?_ (hMulMem10 _)
      split_ifs
      · exact S.one_mem
      · exact S.zero_mem
    · have hm : IsMonicPole m (C.f m) := hMon m (by omega)
      have hj' : IsMonicPole (m + 2 * g) (C.f (m + 2 * g)) := hMon _ (by omega)
      have hZeroTerm : d.coeff (-(l : ℤ)) = 0 := by
        rw [hd, HahnSeries.coeff_sub, hProdBound]
        rcases hl.lt_or_eq with hl | rfl
        · rw [hj'.2 _ (by push_cast; omega), hm.2 _ (by omega), sub_zero]
        · rw [hj'.1, show -(((m + 2 * g : ℕ)) : ℤ) + 2 * g = -(m : ℤ) by push_cast; ring, hm.1, sub_self]
      rw [hZeroTerm, zero_mul]
      exact S.zero_mem
  have hdSpec : SupportedIn (S : Set R) d := by
    rw [(hsum d).mp hNeZero2]
    refine finsum_induction (fun x => SupportedIn (S : Set R) x) (fun n => ?_) (fun x y hx hy n => ?_) hPointwise
    · rw [HahnSeries.coeff_zero]
      exact S.zero_mem
    · rw [HahnSeries.coeff_add]
      exact S.add_mem (hx n) (hy n)
  intro n
  rw [← sub_add_cancel (C.f (m + 2 * g)) (single (-(2 * g : ℕ) : ℤ) 1 * C.f m), ← hd, HahnSeries.coeff_add]
  exact S.add_mem (hdSpec n) (hMulMem10 n)

theorem support_of_low_coeffs_in_subring : GenerationFromPairRelations := by
  intro hbl hrel hNondeg R _ _ S g C hg hS hC
  refine ⟨fun y hy hyS => ⟨IsNormalizedGenerators.supported_in_of_low_coeffs_in hrel hNondeg hg hS hC hy hyS, fun h hh h0 hW =>
    IsNormalizedGenerators.ring_element_supported_in_of_low_coeffs_in hrel hNondeg hg hS hC hy (IsNormalizedGenerators.supported_in_of_low_coeffs_in hrel hNondeg hg hS hC hy hyS) hh h0 hW⟩,
    fun hN hProduct3 => ?_⟩
  have hMon := (hbl R g C hC).2.1
  have hy : IsNormalizedGenerators g C.ring C.f := ⟨hN.1, fun j hj => ⟨Algebra.subset_adjoin ⟨j, rfl⟩, hMon j hj.1⟩⟩
  have hyS : ∀ j ∈ Set.Icc (2 * g) (4 * g + 1), LowCoeffsIn (S : Set R) j ((4 * g + 2) ^ 2) (C.f j) := by
    intro j hj w hw
    obtain ⟨hj1, hj2⟩ := hj
    have hp : ((j, (w : ℤ)) : ℕ × ℤ) ∈ coordinateBox g := by
      simp only [coordinateBox, Finset.mem_product, Finset.mem_range, Finset.mem_Icc]
      exact ⟨by omega, by omega, by exact_mod_cast hw⟩
    exact hProduct3 _ hp
  have hmid := IsNormalizedGenerators.supported_in_of_low_coeffs_in hrel hNondeg hg hS hC hy hyS
  have hLow4 : ∀ j ≤ 4 * g + 1, SupportedIn (S : Set R) (C.f j) := by
    intro j hj
    by_cases h2 : 2 * g ≤ j
    · exact hmid j ⟨h2, hj⟩
    refine IsNormalizedGenerators.ring_element_supported_in_of_low_coeffs_in hrel hNondeg hg hS hC hy hmid (Algebra.subset_adjoin ⟨j, rfl⟩)
      (fun n hn => low_basis_coeff_zero_below_neg_two_g hC (by omega) hn) ?_
    intro w hw
    have hw' : (w : ℤ) ≤ 2 * g * (2 * g + 1) := by exact_mod_cast hw
    have hp : ((j, (w : ℤ) - 2 * g + j) : ℕ × ℤ) ∈ coordinateBox g := by
      simp only [coordinateBox, Finset.mem_product, Finset.mem_range, Finset.mem_Icc]
      refine ⟨by omega, by omega, ?_⟩
      have : (j : ℤ) < 2 * g := by exact_mod_cast (not_le.mp h2)
      nlinarith
    have hc := hProduct3 _ hp
    dsimp only [SaturatedFiltration.c] at hc
    rwa [show (w : ℤ) - 2 * g + j - j = (w : ℤ) - ((2 * g : ℕ) : ℤ) by push_cast; ring] at hc
  intro j w
  exact all_basis_supported_of_initial_basis hbl hg hC hN hLow4 j (w - j)

end ArithmeticCore.MilnorWood2.Genus2.LaurentFiltrations
