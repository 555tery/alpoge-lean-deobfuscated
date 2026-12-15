/- Reading edition
Develops a residue map for valuation subrings and Vélu-type partial fraction sums to show
that isogenous lattice invariants and ℘-values reduce well, yielding reduction data for
two isogenies under good reduction.
-/

module
public import P.Consequences.D.DivisionPointCoordinateValuations
public import P.Consequences.S.SuperlatticeWeierstrassPartialFractions
public import P.Consequences.P.PartialFractionPolynomialDegrees
public import P.Consequences.M.MonicCrossProductInterpolation
public import P.Consequences.V.ValuationAlternativeForInvariantRatios
import P.Consequences.W.WeierstrassPSurjectiveEvenFibers
import P.Consequences.W.WeierstrassHalfPeriodsAndDiscriminant
import P.Consequences.L.LatticeIndexAnnihilation

@[expose] public section

namespace ArithmeticResults.DegreeTheory

open StatementData IsDedekindDomain NumberField Real Module UpperHalfPlane Matrix Polynomial
open scoped MatrixGroups Classical NNReal

section AlgebraicIntegers3

variable {K : Type*} [Field K] (v : Valuation K ℝ≥0)

private noncomputable def residueOrZero (x : K) : IsLocalRing.ResidueField v.valuationSubring :=
  if h : x ∈ v.valuationSubring then IsLocalRing.residue _ ⟨x, h⟩ else 0

private lemma residueMap_of_mem {x : K} (h : x ∈ v.valuationSubring) :
    residueOrZero v x = IsLocalRing.residue _ ⟨x, h⟩ := by
  simp only [residueOrZero, h, ↓reduceDIte]

private lemma residueMap_add {x y : K} (hx : x ∈ v.valuationSubring) (hy : y ∈ v.valuationSubring) :
    residueOrZero v (x + y) = residueOrZero v x + residueOrZero v y := by
  rw [residueMap_of_mem v (add_mem hx hy), residueMap_of_mem v hx, residueMap_of_mem v hy, ← map_add]; rfl

private lemma residueMap_sub {x y : K} (hx : x ∈ v.valuationSubring) (hy : y ∈ v.valuationSubring) :
    residueOrZero v (x - y) = residueOrZero v x - residueOrZero v y := by
  rw [residueMap_of_mem v (sub_mem hx hy), residueMap_of_mem v hx, residueMap_of_mem v hy, ← map_sub]; rfl

private lemma residueMap_mul {x y : K} (hx : x ∈ v.valuationSubring) (hy : y ∈ v.valuationSubring) :
    residueOrZero v (x * y) = residueOrZero v x * residueOrZero v y := by
  rw [residueMap_of_mem v (mul_mem hx hy), residueMap_of_mem v hx, residueMap_of_mem v hy, ← map_mul]; rfl

private lemma residue_pow_of_mem {x : K} (hx : x ∈ v.valuationSubring) (n : ℕ) :
    residueOrZero v (x ^ n) = residueOrZero v x ^ n := by
  rw [residueMap_of_mem v (pow_mem hx n), residueMap_of_mem v hx, ← map_pow]; rfl

private lemma residue_one : residueOrZero v (1 : K) = 1 := by
  rw [residueMap_of_mem v (one_mem _), ← map_one (IsLocalRing.residue v.valuationSubring)]; rfl

private lemma residueMap_sum {ι : Type*} (s : Finset ι) (f : ι → K)
    (hf : ∀ t ∈ s, f t ∈ v.valuationSubring) : residueOrZero v (∑ t ∈ s, f t) = ∑ t ∈ s, residueOrZero v (f t) := by
  rw [residueMap_of_mem v (sum_mem hf)]
  have : (⟨∑ t ∈ s, f t, sum_mem hf⟩ : v.valuationSubring) =
      ∑ t ∈ s.attach, ⟨f t, hf t t.2⟩ := Subtype.ext (by simp [Finset.sum_attach s f])
  rw [this, map_sum, ← Finset.sum_attach s (fun t ↦ residueOrZero v (f t))]
  exact Finset.sum_congr rfl fun t _ ↦ (residueMap_of_mem v (hf t t.2)).symm

private lemma isUnit_of_valuation_eq_one2 {x : K} (h : v x = 1) :
    IsUnit (⟨x, (v.mem_valuationSubring_iff x).2 h.le⟩ : v.valuationSubring) := by
  have hx0 : x ≠ 0 := fun h0 ↦ by simp [h0] at h
  exact (Units.mkOfMulEqOne _ ⟨x⁻¹, (v.mem_valuationSubring_iff _).2 (by simp [h])⟩
    (Subtype.ext (mul_inv_cancel₀ hx0))).isUnit

private lemma residue_ne_zero_of_valuation_eq_one {x : K} (h : v x = 1) : residueOrZero v x ≠ 0 := by
  rw [residueMap_of_mem v ((v.mem_valuationSubring_iff x).2 h.le)]
  exact (IsLocalRing.residue_ne_zero_iff_isUnit _).2 (isUnit_of_valuation_eq_one2 v h)

private lemma residueMap_eq_zero_of_lt_one {x : K} (h : v x < 1) : residueOrZero v x = 0 := by
  rw [residueMap_of_mem v ((v.mem_valuationSubring_iff x).2 h.le)]
  by_contra hNonzero
  obtain ⟨u, hu⟩ := ((IsLocalRing.residue_ne_zero_iff_isUnit _).1 hNonzero).exists_right_inv
  have h1 : v x * v (u : K) = 1 := by
    simpa using congrArg (fun y : v.valuationSubring ↦ v (y : K)) hu
  have hu1 : v (u : K) ≤ 1 := u.2
  exact absurd h1 ((mul_le_of_le_one_right zero_le hu1).trans_lt h).ne

private lemma residueMap_div {x y : K} (hx : x ∈ v.valuationSubring) (hy : v y = 1) :
    residueOrZero v (x / y) = residueOrZero v x / residueOrZero v y := by
  have hy0 : y ≠ 0 := fun h0 ↦ by simp [h0] at hy
  have hxy : x / y ∈ v.valuationSubring := by
    rw [Valuation.mem_valuationSubring_iff, map_div₀, hy, div_one]; exact hx
  rw [eq_div_iff (residue_ne_zero_of_valuation_eq_one v hy), ← residueMap_mul v hxy ((v.mem_valuationSubring_iff y).2 hy.le),
    div_mul_cancel₀ x hy0]

private lemma div_mem_valuationSubring {x y : K} (hx : x ∈ v.valuationSubring) (hy : v y = 1) :
    x / y ∈ v.valuationSubring := by
  rw [Valuation.mem_valuationSubring_iff, map_div₀, hy, div_one]; exact hx

private lemma veluSum_mem_and_residue {ι : Type*} (a c d : ι → K) (s : Finset ι) (x : K)
    (ha : ∀ t ∈ s, a t ∈ v.valuationSubring) (hc : ∀ t ∈ s, c t ∈ v.valuationSubring)
    (hd : ∀ t ∈ s, d t ∈ v.valuationSubring) (hx : x ∈ v.valuationSubring)
    (hxa : ∀ t ∈ s, v (x - a t) = 1) :
    partialFractionMap a c d s x ∈ v.valuationSubring ∧
      residueOrZero v (partialFractionMap a c d s x) = partialFractionMap (fun t ↦ residueOrZero v (a t)) (fun t ↦ residueOrZero v (c t))
        (fun t ↦ residueOrZero v (d t)) s (residueOrZero v x) := by
  have hT : ∀ t ∈ s, c t / (x - a t) ^ 2 + d t / (x - a t) ∈ v.valuationSubring ∧
      residueOrZero v (c t / (x - a t) ^ 2 + d t / (x - a t)) =
        residueOrZero v (c t) / (residueOrZero v x - residueOrZero v (a t)) ^ 2 + residueOrZero v (d t) / (residueOrZero v x - residueOrZero v (a t)) := by
    intro t ht
    have h1 := hxa t ht
    have h2 : v ((x - a t) ^ 2) = 1 := by rw [map_pow, h1, one_pow]
    have m1 := div_mem_valuationSubring v (hc t ht) h2
    have rho_inv_mul_rho := div_mem_valuationSubring v (hd t ht) h1
    refine ⟨add_mem m1 rho_inv_mul_rho, ?_⟩
    rw [residueMap_add v m1 rho_inv_mul_rho, residueMap_div v (hc t ht) h2, residueMap_div v (hd t ht) h1,
      residue_pow_of_mem v (sub_mem hx (ha t ht)), residueMap_sub v hx (ha t ht)]
  have hS := sum_mem fun t ht ↦ (hT t ht).1
  simp only [partialFractionMap]
  refine ⟨add_mem hx hS, ?_⟩
  rw [residueMap_add v hx hS, residueMap_sum v s _ fun t ht ↦ (hT t ht).1]
  exact congrArg _ (Finset.sum_congr rfl fun t ht ↦ (hT t ht).2)

end AlgebraicIntegers3

private noncomputable def toK (K : Subfield ℂ) (w : ℂ) : K := if h : w ∈ K then ⟨w, h⟩ else 0

private lemma coe_ofNat_subfield {K : Subfield ℂ} (n : ℕ) [n.AtLeastTwo] :
    ((no_index (OfNat.ofNat n) : K) : ℂ) = OfNat.ofNat n := rfl

private lemma toK_of_mem {K : Subfield ℂ} {w : ℂ} (h : w ∈ K) : toK K w = ⟨w, h⟩ := by
  simp [toK, h]

private lemma coe_toK_of_mem {K : Subfield ℂ} {w : ℂ} (h : w ∈ K) : (toK K w : ℂ) = w := by
  simp [toK, h]

private lemma coe_veluSum {K : Subfield ℂ} (a c d : ℂ → K) (s : Finset ℂ) (x : K) :
    ((partialFractionMap a c d s x : K) : ℂ) = partialFractionMap (fun t ↦ (a t : ℂ)) (fun t ↦ (c t : ℂ))
      (fun t ↦ (d t : ℂ)) s x := by
  simp [partialFractionMap]

private lemma veluSum_congr {ι k : Type*} [Field k] {a c d a' c' d' : ι → k} {s : Finset ι} (x : k)
    (h : ∀ t ∈ s, a t = a' t ∧ c t = c' t ∧ d t = d' t) :
    partialFractionMap a c d s x = partialFractionMap a' c' d' s x := by
  simp only [partialFractionMap]
  refine congrArg _ (Finset.sum_congr rfl fun t ht ↦ ?_)
  obtain ⟨h1, h2, h3⟩ := h t ht
  rw [h1, h2, h3]

private lemma weierstrassP_eq_of_pm_mem_lattice (M : PeriodPair) {t u : ℂ}
    (h : t - u ∈ M.lattice ∨ t + u ∈ M.lattice) : M.weierstrassP t = M.weierstrassP u := by
  rcases h with h | h
  · have e : M.weierstrassP (u + (t - u)) = M.weierstrassP u := M.weierstrassP_add_coe u ⟨t - u, h⟩
    rwa [add_sub_cancel] at e
  · have e : M.weierstrassP (-u + (t + u)) = M.weierstrassP (-u) :=
      M.weierstrassP_add_coe (-u) ⟨t + u, h⟩
    rwa [show -u + (t + u) = t by ring, M.weierstrassP_neg] at e


private structure TorsionGoodReductionData (M : PeriodPair) (K : Subfield ℂ) (v : Valuation K ℝ≥0) (m : ℕ) :
    Prop where
  h2 : v 2 = 1
  h3 : v 3 = 1
  hg₂ : M.g₂ ∈ K
  hg₃ : M.g₃ ∈ K
  hv₂ : v ⟨M.g₂, hg₂⟩ ≤ 1
  hgThreeValLe : v ⟨M.g₃, hg₃⟩ ≤ 1
  hΔ : latticeDiscriminant2 M = 1
  hm0 : 0 < m
  hm : v (m : K) = 1
  hK : ∀ z, (m : ℂ) * z ∈ M.lattice → z ∉ M.lattice →
    M.weierstrassP z ∈ K ∧ M.derivWeierstrassP z ∈ K

private noncomputable def weierstrassPInSubfield (M : PeriodPair) (K : Subfield ℂ) (t : ℂ) : K :=
  toK K (M.weierstrassP t)

private noncomputable def hOrthBox (M : PeriodPair) (K : Subfield ℂ) (t : ℂ) : K :=
  (4 * weierstrassPInSubfield M K t ^ 3 - toK K M.g₂ * weierstrassPInSubfield M K t - toK K M.g₃) / 2

private noncomputable def quarterCubicDerivative (M : PeriodPair) (K : Subfield ℂ) (t : ℂ) : K :=
  (12 * weierstrassPInSubfield M K t ^ 2 - toK K M.g₂) / 4

section Torsion

variable {M : PeriodPair} {K : Subfield ℂ} {v : Valuation K ℝ≥0} {m : ℕ}

private lemma coe_reducedP (H : TorsionGoodReductionData M K v m) {t : ℂ} (htm : (m : ℂ) * t ∈ M.lattice)
    (ht : t ∉ M.lattice) : (weierstrassPInSubfield M K t : ℂ) = M.weierstrassP t :=
  coe_toK_of_mem (H.hK t htm ht).1

private lemma reducedP_mem_valuationSubring (H : TorsionGoodReductionData M K v m) {t : ℂ} (htm : (m : ℂ) * t ∈ M.lattice)
    (ht : t ∉ M.lattice) : weierstrassPInSubfield M K t ∈ v.valuationSubring :=
  division_point_x_valuation_le_one M K v H.h2 H.hg₂ H.hg₃ H.hv₂ H.hgThreeValLe H.hm H.hK
    (a := ⟨t, htm⟩) ht

private lemma valuation_reducedP_sub_eq_one (H : TorsionGoodReductionData M K v m) {t u : ℂ} (htm : (m : ℂ) * t ∈ M.lattice)
    (ht : t ∉ M.lattice) (hum : (m : ℂ) * u ∈ M.lattice) (hu : u ∉ M.lattice)
    (h₁ : t - u ∉ M.lattice) (h₂ : t + u ∉ M.lattice) : v (weierstrassPInSubfield M K t - weierstrassPInSubfield M K u) = 1 :=
  division_point_x_diff_is_unit M K v H.h2 H.hg₂ H.hg₃ H.hv₂ H.hgThreeValLe H.hΔ H.hm H.hK
    (a := ⟨t, htm⟩) (b := ⟨u, hum⟩) ht hu h₁ h₂

private lemma reducedP_eq_of_pm_mem (M : PeriodPair) (K : Subfield ℂ) {t u : ℂ}
    (h : t - u ∈ M.lattice ∨ t + u ∈ M.lattice) : weierstrassPInSubfield M K t = weierstrassPInSubfield M K u := by
  simp only [weierstrassPInSubfield, weierstrassP_eq_of_pm_mem_lattice M h]

private lemma residue_reducedP_eq_iff (H : TorsionGoodReductionData M K v m) {t u : ℂ} (htm : (m : ℂ) * t ∈ M.lattice)
    (ht : t ∉ M.lattice) (hum : (m : ℂ) * u ∈ M.lattice) (hu : u ∉ M.lattice) :
    residueOrZero v (weierstrassPInSubfield M K t) = residueOrZero v (weierstrassPInSubfield M K u) ↔ t - u ∈ M.lattice ∨ t + u ∈ M.lattice := by
  refine ⟨fun h ↦ ?_, fun h ↦ by rw [reducedP_eq_of_pm_mem M K h]⟩
  by_contra hn
  push Not at hn
  apply residue_ne_zero_of_valuation_eq_one v (valuation_reducedP_sub_eq_one H htm ht hum hu hn.1 hn.2)
  rw [residueMap_sub v (reducedP_mem_valuationSubring H htm ht) (reducedP_mem_valuationSubring H hum hu), h, sub_self]

private lemma g2_mem_valuationSubring (H : TorsionGoodReductionData M K v m) : toK K M.g₂ ∈ v.valuationSubring := by
  rw [toK_of_mem H.hg₂]; exact H.hv₂

private lemma g3_mem_valuationSubring (H : TorsionGoodReductionData M K v m) : toK K M.g₃ ∈ v.valuationSubring := by
  rw [toK_of_mem H.hg₃]; exact H.hgThreeValLe

private lemma valuation_four_eq_one (H : TorsionGoodReductionData M K v m) : v (4 : K) = 1 := by
  rw [show (4 : K) = 2 * 2 by norm_num, map_mul, H.h2, one_mul]

private lemma cubicHalfValue_mem (H : TorsionGoodReductionData M K v m) {t : ℂ} (htm : (m : ℂ) * t ∈ M.lattice)
    (ht : t ∉ M.lattice) : hOrthBox M K t ∈ v.valuationSubring := by
  have hx := reducedP_mem_valuationSubring H htm ht
  refine div_mem_valuationSubring v (sub_mem (sub_mem (mul_mem (ofNat_mem _ 4) (pow_mem hx 3))
    (mul_mem (g2_mem_valuationSubring H) hx)) (g3_mem_valuationSubring H)) H.h2

private lemma quadTerm_mem_valuationSubring (H : TorsionGoodReductionData M K v m) {t : ℂ} (htm : (m : ℂ) * t ∈ M.lattice)
    (ht : t ∉ M.lattice) : quarterCubicDerivative M K t ∈ v.valuationSubring := by
  have hx := reducedP_mem_valuationSubring H htm ht
  exact div_mem_valuationSubring v (sub_mem (mul_mem (ofNat_mem _ 12) (pow_mem hx 2)) (g2_mem_valuationSubring H))
    (valuation_four_eq_one H)

private lemma residue_cubic_or_quad_ne_zero (H : TorsionGoodReductionData M K v m) {t : ℂ} (htm : (m : ℂ) * t ∈ M.lattice)
    (ht : t ∉ M.lattice) : residueOrZero v (hOrthBox M K t) ≠ 0 ∨ residueOrZero v (quarterCubicDerivative M K t) ≠ 0 := by
  by_cases h2t : 2 * t ∈ M.lattice
  · right
    apply residue_ne_zero_of_valuation_eq_one v
    have h := two_torsion_cubic_deriv_is_unit M K v H.h2 H.hg₂ H.hg₃ H.hv₂ H.hgThreeValLe H.hΔ H.hK
      (a := ⟨t, htm⟩) ht h2t
    rw [quarterCubicDerivative, map_div₀, valuation_four_eq_one H, div_one, toK_of_mem H.hg₂]
    exact h
  · left
    apply residue_ne_zero_of_valuation_eq_one v
    have hY := division_point_y_is_unit M K v H.h2 H.hg₂ H.hg₃ H.hv₂ H.hgThreeValLe H.hΔ H.hm
      H.hK (a := ⟨t, htm⟩) ht h2t
    have hYProperty : (divisionPointY M K m ⟨t, htm⟩ : ℂ) = M.derivWeierstrassP t := by
      simp [divisionPointY, (H.hK t htm ht).2]
    have hnum : 4 * weierstrassPInSubfield M K t ^ 3 - toK K M.g₂ * weierstrassPInSubfield M K t - toK K M.g₃ =
        divisionPointY M K m ⟨t, htm⟩ ^ 2 := by
      apply Subtype.ext
      push_cast
      rw [hYProperty, coe_reducedP H htm ht, coe_toK_of_mem H.hg₂, coe_toK_of_mem H.hg₃, M.derivWeierstrassP_sq t ht]
      rfl
    rw [hOrthBox, map_div₀, H.h2, div_one, hnum, map_pow, hY, one_pow]

end Torsion

section ComplexUniformization4

variable {M : PeriodPair} {K : Subfield ℂ} {v : Valuation K ℝ≥0} {m : ℕ} {Λ : PeriodPair}
  {s : Finset ℂ}

private lemma torsion_of_coset_rep (hs : NonzeroLatticeCosetRepresentatives M Λ s) (hms : s.card + 1 ∣ m) {t : ℂ}
    (ht : t ∈ s) : (m : ℂ) * t ∈ M.lattice ∧ t ∉ M.lattice := by
  refine ⟨?_, (hs.2.1 t ht).2⟩
  obtain ⟨q, hq⟩ := hms
  have h := M.lattice.smul_mem (q : ℤ) (lattice_index_annihilation M Λ s hs t (hs.2.1 t ht).1)
  rw [zsmul_eq_mul] at h
  convert h using 1
  rw [hq]
  push_cast
  ring

private noncomputable def isogenousG2 (M : PeriodPair) (K : Subfield ℂ) (s : Finset ℂ) : K :=
  toK K M.g₂ + ∑ t ∈ s, (60 * weierstrassPInSubfield M K t ^ 2 - 5 * toK K M.g₂)

private noncomputable def isogenousG3 (M : PeriodPair) (K : Subfield ℂ) (s : Finset ℂ) : K :=
  toK K M.g₃ + ∑ t ∈ s, (140 * weierstrassPInSubfield M K t ^ 3 - 21 * toK K M.g₂ * weierstrassPInSubfield M K t - 14 * toK K M.g₃)

private lemma coe_isogenousG2 (H : TorsionGoodReductionData M K v m) (hs : NonzeroLatticeCosetRepresentatives M Λ s) (hms : s.card + 1 ∣ m) :
    (isogenousG2 M K s : ℂ) = Λ.g₂ := by
  rw [g2_eq_add_coset_sum hs, isogenousG2]
  push_cast
  rw [coe_toK_of_mem H.hg₂]
  refine congrArg _ (Finset.sum_congr rfl fun t ht ↦ ?_)
  obtain ⟨htm, ht'⟩ := torsion_of_coset_rep hs hms ht
  rw [coe_reducedP H htm ht']
  rfl

private lemma coe_isogenousG3 (H : TorsionGoodReductionData M K v m) (hs : NonzeroLatticeCosetRepresentatives M Λ s)
    (hms : s.card + 1 ∣ m) : (isogenousG3 M K s : ℂ) = Λ.g₃ := by
  rw [g3_eq_add_coset_sum hs, isogenousG3]
  push_cast
  rw [coe_toK_of_mem H.hg₃]
  refine congrArg _ (Finset.sum_congr rfl fun t ht ↦ ?_)
  obtain ⟨htm, ht'⟩ := torsion_of_coset_rep hs hms ht
  rw [coe_reducedP H htm ht', coe_toK_of_mem H.hg₂]
  rfl

private lemma isogenousG2_mem (H : TorsionGoodReductionData M K v m) (hs : NonzeroLatticeCosetRepresentatives M Λ s) (hms : s.card + 1 ∣ m) :
    isogenousG2 M K s ∈ v.valuationSubring := by
  refine add_mem (g2_mem_valuationSubring H) (sum_mem fun t ht ↦ ?_)
  obtain ⟨htm, ht'⟩ := torsion_of_coset_rep hs hms ht
  exact sub_mem (mul_mem (ofNat_mem _ 60) (pow_mem (reducedP_mem_valuationSubring H htm ht') 2))
    (mul_mem (ofNat_mem _ 5) (g2_mem_valuationSubring H))

private lemma isogenousG3_mem (H : TorsionGoodReductionData M K v m) (hs : NonzeroLatticeCosetRepresentatives M Λ s)
    (hms : s.card + 1 ∣ m) : isogenousG3 M K s ∈ v.valuationSubring := by
  refine add_mem (g3_mem_valuationSubring H) (sum_mem fun t ht ↦ ?_)
  obtain ⟨htm, ht'⟩ := torsion_of_coset_rep hs hms ht
  have hx := reducedP_mem_valuationSubring H htm ht'
  exact sub_mem (sub_mem (mul_mem (ofNat_mem _ 140) (pow_mem hx 3))
    (mul_mem (mul_mem (ofNat_mem _ 21) (g2_mem_valuationSubring H)) hx)) (mul_mem (ofNat_mem _ 14) (g3_mem_valuationSubring H))

private noncomputable def isogenousP (M : PeriodPair) (K : Subfield ℂ) (s : Finset ℂ) (z : ℂ) : K :=
  partialFractionMap (weierstrassPInSubfield M K) (hOrthBox M K) (quarterCubicDerivative M K) s (weierstrassPInSubfield M K z)

private lemma valuation_P_sub_rep_eq_one (H : TorsionGoodReductionData M K v m) (hs : NonzeroLatticeCosetRepresentatives M Λ s)
    (hms : s.card + 1 ∣ m) {z : ℂ} (hFirstMoment : (m : ℂ) * z ∈ M.lattice) (hz : z ∉ Λ.lattice) {t : ℂ}
    (ht : t ∈ s) : v (weierstrassPInSubfield M K z - weierstrassPInSubfield M K t) = 1 := by
  obtain ⟨htm, ht'⟩ := torsion_of_coset_rep hs hms ht
  have hAdmissible30 := (hs.2.1 t ht).1
  exact valuation_reducedP_sub_eq_one H hFirstMoment (fun h ↦ hz (hs.1 h)) htm ht'
    (fun h ↦ hz (by simpa using add_mem (hs.1 h) hAdmissible30))
    (fun h ↦ hz (by simpa using sub_mem (hs.1 h) hAdmissible30))

private lemma coe_isogenousP (H : TorsionGoodReductionData M K v m) (hs : NonzeroLatticeCosetRepresentatives M Λ s)
    (hms : s.card + 1 ∣ m) {z : ℂ} (hFirstMoment : (m : ℂ) * z ∈ M.lattice) (hz : z ∉ Λ.lattice) :
    (isogenousP M K s z : ℂ) = Λ.weierstrassP z := by
  have hzM : z ∉ M.lattice := fun h ↦ hz (hs.1 h)
  have hNonzero : ∀ t ∈ s, M.weierstrassP z ≠ M.weierstrassP t := fun t ht h ↦ by
    have hWitness := valuation_P_sub_rep_eq_one H hs hms hFirstMoment hz ht
    rw [show weierstrassPInSubfield M K z = weierstrassPInSubfield M K t by simp only [weierstrassPInSubfield, h], sub_self, map_zero] at hWitness
    exact zero_ne_one hWitness
  rw [superlattice_wp_eq_partial_fraction hs hzM hNonzero, isogenousP, coe_veluSum, coe_reducedP H hFirstMoment hzM]
  refine veluSum_congr _ fun t ht ↦ ?_
  obtain ⟨htm, ht'⟩ := torsion_of_coset_rep hs hms ht
  refine ⟨coe_reducedP H htm ht', ?_, ?_⟩
  · rw [hOrthBox]
    push_cast
    rw [coe_reducedP H htm ht', coe_toK_of_mem H.hg₂, coe_toK_of_mem H.hg₃]
    rfl
  · rw [quarterCubicDerivative]
    push_cast
    rw [coe_reducedP H htm ht', coe_toK_of_mem H.hg₂]
    rfl

private lemma isogenousP_mem_and_residue (H : TorsionGoodReductionData M K v m) (hs : NonzeroLatticeCosetRepresentatives M Λ s)
    (hms : s.card + 1 ∣ m) {z : ℂ} (hFirstMoment : (m : ℂ) * z ∈ M.lattice) (hz : z ∉ Λ.lattice) :
    isogenousP M K s z ∈ v.valuationSubring ∧ residueOrZero v (isogenousP M K s z) =
      partialFractionMap (fun t ↦ residueOrZero v (weierstrassPInSubfield M K t)) (fun t ↦ residueOrZero v (hOrthBox M K t)) (fun t ↦ residueOrZero v (quarterCubicDerivative M K t)) s
        (residueOrZero v (weierstrassPInSubfield M K z)) :=
  veluSum_mem_and_residue v _ _ _ s _
    (fun _ ht ↦ reducedP_mem_valuationSubring H (torsion_of_coset_rep hs hms ht).1 (torsion_of_coset_rep hs hms ht).2)
    (fun _ ht ↦ cubicHalfValue_mem H (torsion_of_coset_rep hs hms ht).1 (torsion_of_coset_rep hs hms ht).2)
    (fun _ ht ↦ quadTerm_mem_valuationSubring H (torsion_of_coset_rep hs hms ht).1 (torsion_of_coset_rep hs hms ht).2)
    (reducedP_mem_valuationSubring H hFirstMoment fun h ↦ hz (hs.1 h)) fun _ ht ↦ valuation_P_sub_rep_eq_one H hs hms hFirstMoment hz ht

end ComplexUniformization4

private lemma veluSum_eq_ratio {ι k : Type*} [Field k] (a c d : ι → k) (s : Finset ι) {x : k}
    (hx : ∀ t ∈ s, x ≠ a t) : (partialFractionDenominator a s).eval x ≠ 0 ∧
      partialFractionMap a c d s x = (partialFractionNumerator a c d s).eval x / (partialFractionDenominator a s).eval x := by
  have hD : (partialFractionDenominator a s).eval x ≠ 0 := by
    simp only [partialFractionDenominator, eval_prod, eval_pow, eval_sub, eval_X, eval_C]
    exact Finset.prod_ne_zero_iff.2 fun t ht ↦ pow_ne_zero _ (sub_ne_zero.2 (hx t ht))
  exact ⟨hD, by rw [partial_fraction_num_eval a c d s hx, mul_div_cancel_left₀ _ hD]⟩

private lemma exists_power_formula_good_reduction {K : Subfield ℂ} (v : Valuation K ℝ≥0) (h2 : v 2 = 1)
    (h3 : v 3 = 1) {G₂ G₃ : K} (hG₂ : v G₂ ≤ 1) (hOneLeG : v G₃ ≤ 1) (hD : G₂ ^ 3 - 27 * G₃ ^ 2 ≠ 0) :
    ∃ (k₀ : Fin 3) (e : ℕ) (C : K → K → K), 0 < e ∧ e ≤ 3 ∧ 1 ≤ v (C G₂ G₃) ∧
      ∀ (Λ : PeriodPair) (g₂ g₃ w : K) (z : ℂ), (g₂ : ℂ) = Λ.g₂ → (g₃ : ℂ) = Λ.g₃ →
        (w : ℂ) = Λ.weierstrassP z → latticeFrickeFunction k₀ Λ z = ((C g₂ g₃ * w ^ e : K) : ℂ) := by
  rcases one_le_invariant_ratio_valuation_or v h2 h3 hG₂ hOneLeG hD with h | h
  · refine ⟨1, 2, fun g₂ g₃ ↦ (12 * g₂) ^ 2 / (((12 * g₂) ^ 3 - (216 * g₃) ^ 2) / 1728), by norm_num,
      by norm_num, h, fun Λ g₂ g₃ w z hg₂ hg₃ hw ↦ ?_⟩
    simp only [latticeFrickeFunction]
    push_cast [coe_ofNat_subfield]
    rw [hg₂, hg₃, hw]
    ring
  · refine ⟨2, 3, fun g₂ g₃ ↦ 216 * g₃ / (((12 * g₂) ^ 3 - (216 * g₃) ^ 2) / 1728), by norm_num,
      le_rfl, h, fun Λ g₂ g₃ w z hg₂ hg₃ hw ↦ ?_⟩
    simp only [latticeFrickeFunction]
    push_cast [coe_ofNat_subfield]
    rw [hg₂, hg₃, hw]
    ring

private lemma card_le_two_mul_card_image {β : Type*} [DecidableEq β] {Z : Finset ℂ}
    {L : Submodule ℤ ℂ} (f : ℂ → β) (hZProp2 : ∀ z ∈ Z, ∀ z' ∈ Z, z - z' ∈ L → z = z')
    (hf : ∀ z ∈ Z, ∀ z' ∈ Z, f z = f z' → z - z' ∈ L ∨ z + z' ∈ L) :
    Z.card ≤ 2 * (Z.image f).card := by
  refine Finset.card_le_mul_card_image Z 2 fun b hb ↦ ?_
  obtain ⟨z₀, hz₀, rfl⟩ := Finset.mem_image.1 hb
  have hsub : Z.filter (fun x ↦ f x = f z₀) ⊆ {z₀} ∪ Z.filter (fun x ↦ x + z₀ ∈ L) := by
    intro x hx
    rw [Finset.mem_filter] at hx
    rcases hf x hx.1 z₀ hz₀ hx.2 with h | h
    · simp [hZProp2 x hx.1 z₀ hz₀ h]
    · simp [hx.1, h]
  have h1 : (Z.filter (fun x ↦ x + z₀ ∈ L)).card ≤ 1 := Finset.card_le_one.2 fun x hx y hy ↦ by
    rw [Finset.mem_filter] at hx hy
    exact hZProp2 x hx.1 y hy.1 (by simpa using sub_mem hx.2 hy.2)
  calc _ ≤ _ := Finset.card_le_card hsub
    _ ≤ ({z₀} : Finset ℂ).card + _ := Finset.card_union_le _ _
    _ ≤ 2 := by rw [Finset.card_singleton]; omega

theorem exists_reduced_isogeny_data (M : PeriodPair) (K : Subfield ℂ) (v : Valuation K ℝ≥0) (h2 : v 2 = 1) (h3 : v 3 = 1)
    (hg₂ : M.g₂ ∈ K) (hg₃ : M.g₃ ∈ K) (hv₂ : v ⟨M.g₂, hg₂⟩ ≤ 1) (hgThreeValLe : v ⟨M.g₃, hg₃⟩ ≤ 1)
    (hΔ : latticeDiscriminant2 M = 1) {m : ℕ} (hm0 : 0 < m) (hm : v (m : K) = 1)
    (hK : ∀ z, (m : ℂ) * z ∈ M.lattice → z ∉ M.lattice →
      M.weierstrassP z ∈ K ∧ M.derivWeierstrassP z ∈ K) {Λ₁ Λ₂ : PeriodPair} {s₁ s₂ : Finset ℂ}
    (hs₁ : NonzeroLatticeCosetRepresentatives M Λ₁ s₁) (hs₂ : NonzeroLatticeCosetRepresentatives M Λ₂ s₂) (hm₁ : s₁.card + 1 ∣ m)
    (hm₂ : s₂.card + 1 ∣ m) (Z : Finset ℂ) (hSetAux3 : ∀ z ∈ Z, (m : ℂ) * z ∈ M.lattice)
    (hFirst2 : ∀ z ∈ Z, z ∉ Λ₁.lattice) (hZNondeg3 : ∀ z ∈ Z, z ∉ Λ₂.lattice)
    (hZProp2 : ∀ z ∈ Z, ∀ z' ∈ Z, z - z' ∈ M.lattice → z = z')
    (hZc : 12 * (s₁.card + s₂.card + 1) < Z.card)
    (hcong : ∀ (k : Fin 3), ∀ z ∈ Z, ∀ (h₁ : latticeFrickeFunction k Λ₁ z ∈ K)
      (h₂ : latticeFrickeFunction k Λ₂ z ∈ K), v (⟨_, h₁⟩ - ⟨_, h₂⟩) < 1) :
    ∃ (k : Type) (_ : Field k) (a c d : ℂ → k) (e : ℕ) (l : k), 0 < e ∧ l ≠ 0 ∧ (2 : k) ≠ 0 ∧
      C l * partialFractionNumerator a c d s₁ ^ e * partialFractionDenominator a s₂ ^ e = C l * partialFractionNumerator a c d s₂ ^ e * partialFractionDenominator a s₁ ^ e ∧
      (∀ t ∈ s₁ ∪ s₂, ∀ u ∈ s₁ ∪ s₂, a t = a u ↔ (t - u ∈ M.lattice ∨ t + u ∈ M.lattice)) ∧
      (∀ t ∈ s₁ ∪ s₂, ∀ u ∈ s₁ ∪ s₂, a t = a u → c t = c u ∧ d t = d u) ∧
      (∀ t ∈ s₁ ∪ s₂, c t ≠ 0 ∨ d t ≠ 0) := by
  have H : TorsionGoodReductionData M K v m := ⟨h2, h3, hg₂, hg₃, hv₂, hgThreeValLe, hΔ, hm0, hm, hK⟩
  have hZAuxBound : ∀ z ∈ Z, z ∉ M.lattice := fun z hz h ↦ hFirst2 z hz (hs₁.1 h)
  have hu : ∀ t ∈ s₁ ∪ s₂, (m : ℂ) * t ∈ M.lattice ∧ t ∉ M.lattice := fun t ht ↦ by
    rcases Finset.mem_union.1 ht with ht | ht
    exacts [torsion_of_coset_rep hs₁ hm₁ ht, torsion_of_coset_rep hs₂ hm₂ ht]
  have hDBound : isogenousG2 M K s₁ ^ 3 - 27 * isogenousG3 M K s₁ ^ 2 ≠ 0 := fun h ↦ by
    apply (discriminant_and_zeros_of_wp_fibers weierstrassP_surjective_and_fibers Λ₁).1
    have h' := congrArg (fun x : K ↦ (x : ℂ)) h
    push_cast [coe_ofNat_subfield] at h'
    rw [coe_isogenousG2 H hs₁ hm₁, coe_isogenousG3 H hs₁ hm₁] at h'
    exact h'
  obtain ⟨k₀, e, C, he0, hSmallE, hC, hW⟩ :=
    exists_power_formula_good_reduction v h2 h3 (isogenousG2_mem H hs₁ hm₁) (isogenousG3_mem H hs₁ hm₁) hDBound
  obtain ⟨B, hB₁, hB₂, hBLe2⟩ : ∃ B : K, v (C (isogenousG2 M K s₁) (isogenousG3 M K s₁)) ≤ v B ∧
      v (C (isogenousG2 M K s₂) (isogenousG3 M K s₂)) ≤ v B ∧
      (B = C (isogenousG2 M K s₁) (isogenousG3 M K s₁) ∨ B = C (isogenousG2 M K s₂) (isogenousG3 M K s₂)) := by
    by_cases h : v (C (isogenousG2 M K s₂) (isogenousG3 M K s₂)) ≤ v (C (isogenousG2 M K s₁) (isogenousG3 M K s₁))
    exacts [⟨_, le_rfl, h, Or.inl rfl⟩, ⟨_, (not_le.1 h).le, le_rfl, Or.inr rfl⟩]
  have hB1 : 1 ≤ v B := hC.trans hB₁
  have hB0 : B ≠ 0 := fun h ↦ by simp [h] at hB1
  have hMatVec : v B⁻¹ ≤ 1 := by rw [map_inv₀]; exact inv_le_one_of_one_le₀ hB1
  have hL : ∀ C' : K, v C' ≤ v B → B⁻¹ * C' ∈ v.valuationSubring := fun C' h ↦ by
    rw [Valuation.mem_valuationSubring_iff, map_mul, map_inv₀]
    exact inv_mul_le_one_of_le₀ h zero_le
  have hAux : ∀ z ∈ Z, residueOrZero v (B⁻¹ * C (isogenousG2 M K s₁) (isogenousG3 M K s₁)) *
      (partialFractionNumerator (fun t ↦ residueOrZero v (weierstrassPInSubfield M K t)) (fun t ↦ residueOrZero v (hOrthBox M K t)) (fun t ↦ residueOrZero v (quarterCubicDerivative M K t))
        s₁).eval (residueOrZero v (weierstrassPInSubfield M K z)) ^ e *
      (partialFractionDenominator (fun t ↦ residueOrZero v (weierstrassPInSubfield M K t)) s₂).eval (residueOrZero v (weierstrassPInSubfield M K z)) ^ e =
      residueOrZero v (B⁻¹ * C (isogenousG2 M K s₂) (isogenousG3 M K s₂)) *
      (partialFractionNumerator (fun t ↦ residueOrZero v (weierstrassPInSubfield M K t)) (fun t ↦ residueOrZero v (hOrthBox M K t)) (fun t ↦ residueOrZero v (quarterCubicDerivative M K t))
        s₂).eval (residueOrZero v (weierstrassPInSubfield M K z)) ^ e *
      (partialFractionDenominator (fun t ↦ residueOrZero v (weierstrassPInSubfield M K t)) s₁).eval (residueOrZero v (weierstrassPInSubfield M K z)) ^ e := by
    intro z hz
    have hFirstMoment := hSetAux3 z hz
    obtain ⟨hR₁, hr₁⟩ := isogenousP_mem_and_residue H hs₁ hm₁ hFirstMoment (hFirst2 z hz)
    obtain ⟨hR₂, hr₂⟩ := isogenousP_mem_and_residue H hs₂ hm₂ hFirstMoment (hZNondeg3 z hz)
    have hw₁ := hW Λ₁ _ _ _ z (coe_isogenousG2 H hs₁ hm₁) (coe_isogenousG3 H hs₁ hm₁)
      (coe_isogenousP H hs₁ hm₁ hFirstMoment (hFirst2 z hz))
    have hw₂ := hW Λ₂ _ _ _ z (coe_isogenousG2 H hs₂ hm₂) (coe_isogenousG3 H hs₂ hm₂)
      (coe_isogenousP H hs₂ hm₂ hFirstMoment (hZNondeg3 z hz))
    have hlt := hcong k₀ z hz (hw₁ ▸ SetLike.coe_mem _) (hw₂ ▸ SetLike.coe_mem _)
    have e₁ : ∀ h, (⟨latticeFrickeFunction k₀ Λ₁ z, h⟩ : K) =
        C (isogenousG2 M K s₁) (isogenousG3 M K s₁) * isogenousP M K s₁ z ^ e := fun _ ↦ Subtype.ext hw₁
    have e₂ : ∀ h, (⟨latticeFrickeFunction k₀ Λ₂ z, h⟩ : K) =
        C (isogenousG2 M K s₂) (isogenousG3 M K s₂) * isogenousP M K s₂ z ^ e := fun _ ↦ Subtype.ext hw₂
    rw [e₁, e₂] at hlt
    have hlt' : v (B⁻¹ * C (isogenousG2 M K s₁) (isogenousG3 M K s₁) * isogenousP M K s₁ z ^ e -
        B⁻¹ * C (isogenousG2 M K s₂) (isogenousG3 M K s₂) * isogenousP M K s₂ z ^ e) < 1 := by
      rw [mul_assoc B⁻¹, mul_assoc B⁻¹, ← mul_sub, map_mul]
      exact (mul_le_of_le_one_left zero_le hMatVec).trans_lt hlt
    have m₁ := mul_mem (hL _ hB₁) (pow_mem hR₁ e)
    have m₂ := mul_mem (hL _ hB₂) (pow_mem hR₂ e)
    have heq := residueMap_eq_zero_of_lt_one v hlt'
    rw [residueMap_sub v m₁ m₂, sub_eq_zero, residueMap_mul v (hL _ hB₁) (pow_mem hR₁ e),
      residueMap_mul v (hL _ hB₂) (pow_mem hR₂ e), residue_pow_of_mem v hR₁, residue_pow_of_mem v hR₂, hr₁, hr₂] at heq
    have hx : ∀ {s' : Finset ℂ} {Λ' : PeriodPair}, NonzeroLatticeCosetRepresentatives M Λ' s' → s'.card + 1 ∣ m →
        z ∉ Λ'.lattice → ∀ t ∈ s', residueOrZero v (weierstrassPInSubfield M K z) ≠ residueOrZero v (weierstrassPInSubfield M K t) := by
      intro s' Λ' hs' hm' hzMem5 t ht h
      obtain ⟨htm, ht'⟩ := torsion_of_coset_rep hs' hm' ht
      apply residue_ne_zero_of_valuation_eq_one v (valuation_P_sub_rep_eq_one H hs' hm' hFirstMoment hzMem5 ht)
      rw [residueMap_sub v (reducedP_mem_valuationSubring H hFirstMoment (hZAuxBound z hz)) (reducedP_mem_valuationSubring H htm ht'), h, sub_self]
    obtain ⟨hWithin, hq₁⟩ := veluSum_eq_ratio (fun t ↦ residueOrZero v (weierstrassPInSubfield M K t)) (fun t ↦ residueOrZero v (hOrthBox M K t))
      (fun t ↦ residueOrZero v (quarterCubicDerivative M K t)) s₁ (hx hs₁ hm₁ (hFirst2 z hz))
    obtain ⟨hESecond, hq₂⟩ := veluSum_eq_ratio (fun t ↦ residueOrZero v (weierstrassPInSubfield M K t)) (fun t ↦ residueOrZero v (hOrthBox M K t))
      (fun t ↦ residueOrZero v (quarterCubicDerivative M K t)) s₂ (hx hs₂ hm₂ (hZNondeg3 z hz))
    rw [hq₁, hq₂, div_pow, div_pow, mul_div_assoc', mul_div_assoc',
      div_eq_div_iff (pow_ne_zero _ hWithin) (pow_ne_zero _ hESecond)] at heq
    exact heq
  have hcard : Z.card ≤ 2 * (Z.image fun z ↦ residueOrZero v (weierstrassPInSubfield M K z)).card :=
    card_le_two_mul_card_image _ hZProp2 fun z hz z' hz' h ↦
      (residue_reducedP_eq_iff H (hSetAux3 z hz) (hZAuxBound z hz) (hSetAux3 z' hz') (hZAuxBound z' hz')).1 h
  have hSc : e * (2 * s₁.card + 2 * s₂.card + 1) < (Z.image fun z ↦ residueOrZero v (weierstrassPInSubfield M K z)).card :=
    (Nat.mul_le_mul_right _ hSmallE).trans_lt (by omega)
  obtain ⟨hlm, auxiliaryBlockCompatibility⟩ := eq_of_monic_cross_products_on_finset (partial_fraction_num_monic _ _ _ s₁) (partial_fraction_num_nat_degree _ _ _ s₁)
    (partial_fraction_den_monic _ s₁) (partial_fraction_den_nat_degree _ s₁) (partial_fraction_num_monic _ _ _ s₂)
    (partial_fraction_num_nat_degree _ _ _ s₂) (partial_fraction_den_monic _ s₂) (partial_fraction_den_nat_degree _ s₂) _ hSc
    fun x hx ↦ by
      obtain ⟨z, hz, rfl⟩ := Finset.mem_image.1 hx
      exact hAux z hz
  have hl : residueOrZero v (B⁻¹ * C (isogenousG2 M K s₁) (isogenousG3 M K s₁)) ≠ 0 := by
    rcases hBLe2 with h | h
    · rw [← h, inv_mul_cancel₀ hB0, residue_one]; exact one_ne_zero
    · rw [hlm, ← h, inv_mul_cancel₀ hB0, residue_one]; exact one_ne_zero
  have htwo : (2 : IsLocalRing.ResidueField v.valuationSubring) ≠ 0 := by
    have h := residue_ne_zero_of_valuation_eq_one v h2
    rw [residueMap_of_mem v ((v.mem_valuationSubring_iff _).2 h2.le)] at h
    exact (map_ofNat (IsLocalRing.residue v.valuationSubring) 2) ▸ h
  refine ⟨IsLocalRing.ResidueField v.valuationSubring, inferInstance, fun t ↦ residueOrZero v (weierstrassPInSubfield M K t),
    fun t ↦ residueOrZero v (hOrthBox M K t), fun t ↦ residueOrZero v (quarterCubicDerivative M K t), e, _, he0, hl, htwo, ?_, ?_, ?_, ?_⟩
  · rw [← hlm] at auxiliaryBlockCompatibility
    exact auxiliaryBlockCompatibility
  · intro t ht u hu'
    exact residue_reducedP_eq_iff H (hu t ht).1 (hu t ht).2 (hu u hu').1 (hu u hu').2
  · intro t ht u hu' h
    have hp := reducedP_eq_of_pm_mem M K ((residue_reducedP_eq_iff H (hu t ht).1 (hu t ht).2 (hu u hu').1 (hu u hu').2).1 h)
    exact ⟨by simp only [hOrthBox, hp], by simp only [quarterCubicDerivative, hp]⟩
  · intro t ht
    exact residue_cubic_or_quad_ne_zero H (hu t ht).1 (hu t ht).2

end ArithmeticResults.DegreeTheory
