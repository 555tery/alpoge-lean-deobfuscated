import Mathlib
import RationalAbc.WeightedPoint.Vanishing

/-!
# One-slot grid vanishing for a level-zero polynomial

Original mathematics: Alpöge–Anonymous–Claude, project 11.
If the normalized degree is at most B θ and the polynomial uses only
the zeroth Witt coordinate, vanishing to weight strictly greater than θ
at every integer in [0,B] forces the polynomial to be zero, provided B < p.
The proof counts distinct roots with multiplicities of the ordinary
univariate polynomial obtained by identifying the single level-zero variable.
-/

open MvPolynomial Finsupp
open RationalAbcReading.WeightedCount.Support RationalAbcReading.Auxiliary
open RationalAbcReading.WeightedPoint

noncomputable section
namespace RationalAbcReading.Elimination

-- Project 11 · P.M36453 · lines 46–46
def weightAbove (p : ℕ) {ι : Type} (dep : ι → ℕ) (K : Type) [CommRing K]
    (ω : ι → ℝ) (θ : ℝ) : Submodule K (WittCoordinatePolynomial K dep) :=
  restrictSupport K {a | θ < indexWeight p ω a}

-- Project 11 · P.M36453 · lines 80–82
def translateWitt {p : ℕ} [Fact p.Prime] {ι : Type} (dep : ι → ℕ)
    (K : Type) [CommRing K] (y : WittFamily p ι K) :
    WittCoordinatePolynomial K dep →ₐ[K] WittCoordinatePolynomial K dep :=
  evalWitt K dep (mapFamily (C : K →+* WittCoordinatePolynomial K dep) y +
    wittVariables p dep K)

-- Project 11 · P.M36453 · lines 84–86
def vanishingAt {p : ℕ} [Fact p.Prime] {ι : Type} (dep : ι → ℕ)
    (K : Type) [CommRing K] (y : WittFamily p ι K) (ω : ι → ℝ) (θ : ℝ) :
    Submodule K (WittCoordinatePolynomial K dep) :=
  (weightAbove p dep K ω θ).comap (translateWitt dep K y).toLinearMap

-- Project 11 · P.M00775 · lines 70–73
def OneSlotGridVanishing : Prop :=
  ∀ (p : ℕ) [Fact p.Prime] (K : Type) [Field K] [CharP K p] (m B : ℕ) (θ : ℝ) (R : WittCoordinatePolynomial K (constantDepth 1 (m + 1))), B < p →
    0 ≤ θ → R ∈ supported K {v | v.1.2 = 0} → R ∈ weightAtMost p _ K 1 (B * θ) →
    (∀ ω : Fin 1 → ℤ, (∀ i, 0 ≤ ω i ∧ ω i ≤ B) → R ∈ vanishingAt _ K (integerWittPoint p K ω) 1 θ) → R = 0

-- Project 11 · P.M62557 · line 8
private def zeroCoord (m : ℕ) : WittCoordIdx (constantDepth 1 (m + 1)) := ⟨(0, 0), Nat.succ_pos m⟩

-- Project 11 · P.M62557 · lines 10–15
private theorem eq_zeroCoord {m : ℕ} {v : WittCoordIdx (constantDepth 1 (m + 1))} (h : v.1.2 = 0) : v = zeroCoord m := by
  obtain ⟨⟨l, j⟩, hj⟩ := v
  simp only at h
  subst h
  obtain rfl : l = 0 := Subsingleton.elim _ _
  rfl

-- Project 11 · P.M62557 · lines 17–25
private theorem coeff_aeval_zeroCoord {K : Type} [Field K] (m : ℕ) (g : Polynomial K) (k : ℕ) :
    (Polynomial.aeval (X (zeroCoord m) : WittCoordinatePolynomial K (constantDepth 1 (m + 1))) g).coeff (single (zeroCoord m) k) = g.coeff k := by
  induction g using Polynomial.induction_on' with
  | add f g hf hg =>
    simp only [map_add, AddMonoidAlgebra.coeff_add, Pi.add_apply, Finsupp.coe_add, hf, hg, Polynomial.coeff_add]
  | monomial n a =>
    rw [Polynomial.aeval_monomial, algebraMap_eq, X_pow_eq_monomial, C_mul_monomial, coeff_monomial,
      Polynomial.coeff_monomial, mul_one]
    exact if_congr (Finsupp.single_injective _).eq_iff rfl rfl

-- Project 11 · P.M62557 · lines 27–32
private theorem indexWeight_single_zeroCoord (p : ℕ) [Fact p.Prime] (m k : ℕ) :
    indexWeight p 1 (single (zeroCoord m) k) = k / (p : ℝ) ^ m := by
  have hp : (p : ℝ) ≠ 0 := Nat.cast_ne_zero.2 (Fact.out : p.Prime).ne_zero
  rw [indexWeight, weight_single, coordWeight, nsmul_eq_mul, Pi.one_apply, one_mul]
  simp only [zeroCoord, constantDepth, zero_add, pow_succ]
  field_simp

-- Project 11 · P.M62557 · lines 34–102
theorem one_slot_grid_vanishing : OneSlotGridVanishing := by
  intro p _ K _ _ m B θ R hB hθ hR hWeight hind
  set v0 := zeroCoord m
  set f : Polynomial K := MvPolynomial.aeval (fun _ => Polynomial.X) R with hf_def
  have hLift : Polynomial.aeval (X v0 : WittCoordinatePolynomial K (constantDepth 1 (m + 1))) f = R := by
    have := hom_congr_vars (f₁ := ((Polynomial.aeval (X v0 : WittCoordinatePolynomial K (constantDepth 1 (m + 1)))).comp
      (MvPolynomial.aeval fun _ => Polynomial.X) : WittCoordinatePolynomial K (constantDepth 1 (m + 1)) →ₐ[K] WittCoordinatePolynomial K (constantDepth 1 (m + 1))).toRingHom)
      (f₂ := RingHom.id _) (p₁ := R) (p₂ := R) (by ext; simp) (fun i hi _ => ?_) rfl
    · simpa [hf_def] using this
    · have hi' : i.1.2 = 0 := (mem_supported.1 hR) hi
      rw [eq_zeroCoord hi']
      simp [v0]
  by_contra hNonzero
  have hf : f ≠ 0 := fun h => hNonzero (by rw [← hLift, h, map_zero])
  have hp : (p : ℝ) ≠ 0 := Nat.cast_ne_zero.2 (Fact.out : p.Prime).ne_zero
  have hq : (0 : ℝ) < (p : ℝ) ^ m := by positivity
  have hDegree : (f.natDegree : ℝ) ≤ (p : ℝ) ^ m * (B * θ) := by
    have hmem : single v0 f.natDegree ∈ R.support := by
      rw [MvPolynomial.mem_support_iff, ← hLift, coeff_aeval_zeroCoord]
      exact Polynomial.leadingCoeff_ne_zero.2 hf
    have := ((mem_restrictSupport_iff _).1 hWeight) hmem
    rw [Set.mem_ofPred_eq, indexWeight_single_zeroCoord, div_le_iff₀ hq] at this
    linarith
  set k : ℕ := ⌊(p : ℝ) ^ m * θ⌋₊ + 1 with hk_def
  have hk : (p : ℝ) ^ m * θ < k := by rw [hk_def, Nat.cast_add_one]; exact Nat.lt_floor_add_one _
  have hdvd : ∀ i : Fin (B + 1), (Polynomial.X - Polynomial.C ((i : ℕ) : K)) ^ k ∣ f := by
    intro i
    have hi := hind (fun _ => ((i : ℕ) : ℤ)) fun _ => ⟨by positivity, by exact_mod_cast Nat.lt_succ_iff.1 i.2⟩
    rw [vanishingAt, Submodule.mem_comap] at hi
    have hTaylor : translateWitt _ K (integerWittPoint p K fun _ => ((i : ℕ) : ℤ)) R =
        Polynomial.aeval (X v0 : WittCoordinatePolynomial K (constantDepth 1 (m + 1))) (Polynomial.taylor ((i : ℕ) : K) f) := by
      rw [← hLift, ← Polynomial.aeval_algHom_apply, Polynomial.taylor_apply, Polynomial.aeval_comp]
      refine congrArg (Polynomial.aeval · f) ?_
      have hc : (integerWittPoint p K (fun _ : Fin 1 => ((i : ℕ) : ℤ)) 0).coeff 0 = ((i : ℕ) : K) := by
        rw [integerWittPoint]
        exact (map_intCast (WittVector.constantCoeff (p := p) (R := K)) _).trans (by push_cast; rfl)
      rw [translateWitt, evalWitt, aeval_X]
      change ((mapFamily (C : K →+* WittCoordinatePolynomial K (constantDepth 1 (m + 1))) (integerWittPoint p K fun _ => ((i : ℕ) : ℤ)) +
        wittVariables p (constantDepth 1 (m + 1)) K : WittFamily p (Fin 1) (WittCoordinatePolynomial K (constantDepth 1 (m + 1)))) 0).coeff 0 = _
      rw [Pi.add_apply, WittVector.add_coeff_zero, mapFamily, WittVector.map_coeff, hc, Polynomial.aeval_add,
        Polynomial.aeval_X, Polynomial.aeval_C, algebraMap_eq,
        add_comm (C ((i : ℕ) : K))]
      rfl
    rw [AlgHom.toLinearMap_apply, hTaylor] at hi
    have hT : Polynomial.taylor ((i : ℕ) : K) f ≠ 0 := mt (Polynomial.taylor_eq_zero _ _).1 hf
    have hMultiplicity : k ≤ f.rootMultiplicity ((i : ℕ) : K) := by
      rw [Polynomial.rootMultiplicity_eq_natTrailingDegree, ← Polynomial.taylor_apply]
      have hmem : single v0 (Polynomial.taylor ((i : ℕ) : K) f).natTrailingDegree ∈
          (Polynomial.aeval (X v0 : WittCoordinatePolynomial K (constantDepth 1 (m + 1))) (Polynomial.taylor ((i : ℕ) : K) f)).support := by
        rw [MvPolynomial.mem_support_iff, coeff_aeval_zeroCoord]
        exact mt Polynomial.trailingCoeff_eq_zero.1 hT
      have := ((mem_restrictSupport_iff _).1 hi) hmem
      rw [Set.mem_ofPred_eq, indexWeight_single_zeroCoord, lt_div_iff₀ hq] at this
      exact Nat.succ_le_of_lt ((Nat.floor_lt (by positivity)).2 (by linarith))
    exact (pow_dvd_pow _ hMultiplicity).trans (Polynomial.pow_rootMultiplicity_dvd f _)
  have hProduct : ∏ i : Fin (B + 1), (Polynomial.X - Polynomial.C ((i : ℕ) : K)) ^ k ∣ f := by
    refine Fintype.prod_dvd_of_coprime (fun a b hab => ?_) hdvd
    refine IsCoprime.pow (Polynomial.pairwise_coprime_X_sub_C (s := fun i : Fin (B + 1) => ((i : ℕ) : K))
      (fun a b h => ?_) hab)
    have := (CharP.natCast_eq_natCast K p).1 h
    exact Fin.ext (Nat.ModEq.eq_of_lt_of_lt this (by omega) (by omega))
  have hle := Polynomial.natDegree_le_of_dvd hProduct hf
  rw [Polynomial.natDegree_prod_of_monic _ _ fun i _ => (Polynomial.monic_X_sub_C _).pow k] at hle
  simp only [Polynomial.natDegree_pow, Polynomial.natDegree_X_sub_C, mul_one, Finset.sum_const,
    Finset.card_univ, Fintype.card_fin, smul_eq_mul] at hle
  have hle' : ((B + 1 : ℕ) : ℝ) * k ≤ f.natDegree := by exact_mod_cast hle
  have hNonneg : 0 ≤ (p : ℝ) ^ m * θ := by positivity
  push_cast at hle'
  nlinarith

end RationalAbcReading.Elimination
