/- Reading edition
Combines polynomial bounds, point and weight estimates, second-stage membership, and prime
selection to rule out an excessively small radical for coprime triples.
-/

import P.PolynomialCriteria.P.PrimeSelectionCertificateFramework
import P.CoordinateModels.W.WittTaylorOperatorsAndTranslation

open MvPolynomial

namespace ArithmeticCore.AbcCriteria
open AuxiliaryTheory.CoordinateModels.WittPolynomials

private theorem ev_frobenius_lift_integer_witt_point {ι : Type} (p : ℕ) [Fact p.Prime] (K : Type) [Field K] (m : ℕ) (z : ι → ℤ)
    (f : MvPolynomial ι K) :
    ev K (fun _ : ι => m + 1) (integerWittPoint p K z) (wittFrobeniusSubstitution p _ K f) = aeval (fun l => (z l : K) ^ p ^ m) f := by
  have h : (ev K (fun _ : ι => m + 1) (integerWittPoint p K z)).comp (wittFrobeniusSubstitution p _ K) = aeval (fun l => (z l : K) ^ p ^ m) := by
    refine algHom_ext fun l => ?_
    rw [AlgHom.comp_apply, wittFrobeniusSubstitution, aeval_X, aeval_X, map_pow, Nat.add_sub_cancel]
    congr 1
    simp only [wittVariables, WittVector.coeff_mk, Nat.zero_lt_succ, ↓reduceDIte]
    exact (ev_X (integerWittPoint p K z) _).trans (integerWittPoint_coeff_zero z l)
  exact DFunLike.congr_fun h f

private theorem false_of_log_radical_bound (hS : RelationAndFactorBounds) (hT : PointAndWeightBounds) (hKBound21 : SecondStageMembership)
    {j r m D N κ k B a b c : ℕ} (hj : 0 < j) (hr : 0 < r) (hm : 1 ≤ m) (hDN : 2 * D ≤ N) (hG : DegreeBalance j r m D N)
    (hk : minimumSize r N κ ≤ k) (hB : 2 ≤ B) (hC : HasCertificate r m D N κ)
    (hSmallPoint : PrimeSelectionBound (PointIndex r) (Fin 3) (IndexSet r) (m + 1) 2 k B B)
    (ha : 0 < a) (hab : a ≤ b) (hCoprime29 : a.Coprime b) (hc : a + b = c) (hBc : (B : ℝ) ≤ Real.log c)
    (hLogUpperBound : Real.log (StatementData.abcRadical (a * b * c)) ≤ (1 - 1 / j) * Real.log c) : False := by
  have hL : 2 ≤ Real.log c := le_trans (by exact_mod_cast hB) hBc
  have hc0 : (0 : ℝ) < c := by exact_mod_cast (show 0 < c by omega)
  have hFourLe : 4 ≤ c := by
    have h1 : Real.exp 2 ≤ c := by
      rw [← Real.exp_log hc0]
      exact Real.exp_le_exp.2 hL
    have h2 : (2 : ℝ) + 1 < Real.exp 2 := Real.add_one_lt_exp (by norm_num)
    have h3 : (3 : ℝ) < c := by linarith
    have h4 : 3 < c := by exact_mod_cast h3
    omega
  obtain ⟨z, τ, hza, hzb, hτ, hrel, hst⟩ := hT j r m D N κ k a b c hj hr hDN hG hk ha hab hCoprime29 hc hFourLe hLogUpperBound
  have hKLarge : r ^ 2 + 1 ≤ k := by
    have h1 : r ^ 2 + 1 ≤ (r + 2) ^ 3 := by nlinarith [Nat.zero_le r]
    have h2 : (r + 2) ^ 3 ≤ (r + 2) ^ 3 * (N + 1) := Nat.le_mul_of_pos_right _ (Nat.succ_pos N)
    unfold minimumSize at hk
    linarith
  have hOneLeK : (1 : ℝ) ≤ k := by exact_mod_cast le_trans (Nat.le_add_left 1 _) hKLarge
  have hAux := hS r k B (4 * Real.log c) hKLarge (by linarith)
  have hb1 : (1 : ℝ) ≤ b := by exact_mod_cast (show 1 ≤ b by omega)
  have hbc : (b : ℝ) ≤ c := by exact_mod_cast (show b ≤ c by omega)
  have hProdNe : ((b : ℤ) * c) ≠ 0 :=
    mul_ne_zero (by exact_mod_cast (show b ≠ 0 by omega)) (by exact_mod_cast (show c ≠ 0 by omega))
  have hLogHeight : integerLogHeight ((b : ℤ) * c) ≤ k * (4 * Real.log c) := by
    have e : max 1 |(((b : ℤ) * c : ℤ) : ℝ)| = (b : ℝ) * c := by
      push_cast
      rw [abs_of_nonneg (by positivity)]
      exact max_eq_right (by nlinarith)
    have hlb : Real.log b ≤ Real.log c := Real.log_le_log (by linarith) hbc
    unfold integerLogHeight
    rw [e, Real.log_mul (by positivity) (by positivity)]
    nlinarith
  obtain ⟨p, hp, hpM, hkp, hF⟩ := hSmallPoint (4 * Real.log c) z (relationPoly r) (stageFactor r) (weight13 r m D κ) τ
    (stageThreshold D N κ τ) ((b : ℤ) * c) (by linarith) (fun l => ⟨(hτ l).2.1, (hτ l).2.2⟩)
    (fun i => ⟨hAux.1 i, hrel i⟩)
    (fun s hs => by
      obtain ⟨h1, h2, h3, h4⟩ := hst s hs
      exact ⟨fun f => ⟨hAux.2 s f, (h1 f).1, (h1 f).2.1, by linarith [(h1 f).2.2]⟩, h2, h3, h4⟩)
    hProdNe hLogHeight
  have hK := hKBound21 p r m D N κ k τ hC hm hDN hk hkp (fun l => ⟨(hτ l).1, (hτ l).2.2⟩)
  have h0 := hF _ hK
  rw [ev_frobenius_lift_integer_witt_point] at h0
  simp only [map_pow, map_mul, map_add, aeval_X, hza, hzb] at h0
  have hpb : ¬ (p : ℤ) ∣ b := fun h => hpM (dvd_mul_of_dvd_left h _)
  have hpc : ¬ (p : ℤ) ∣ c := fun h => hpM (dvd_mul_of_dvd_right h _)
  have hKAux : ((b : ℤ) : AuxiliaryTheory.PrimeCoordinates.PrimeFieldClosure p) ≠ 0 := mt (CharP.intCast_eq_zero_iff (AuxiliaryTheory.PrimeCoordinates.PrimeFieldClosure p) p _).1 hpb
  have hCastC : ((a : ℤ) : AuxiliaryTheory.PrimeCoordinates.PrimeFieldClosure p) ^ p ^ m + ((b : ℤ) : AuxiliaryTheory.PrimeCoordinates.PrimeFieldClosure p) ^ p ^ m ≠ 0 := by
    have e : (a : ℤ) + b = c := by exact_mod_cast hc
    rw [← add_pow_char_pow, ← Int.cast_add, e]
    exact pow_ne_zero _ (mt (CharP.intCast_eq_zero_iff (AuxiliaryTheory.PrimeCoordinates.PrimeFieldClosure p) p _).1 hpc)
  exact pow_ne_zero _ (mul_ne_zero (pow_ne_zero _ hKAux) hCastC) h0

theorem contradiction_reduction : ContradictionReduction := by
  intro hS hT hKBound21 j r m D N κ k B hj hr hm hDN hG hk hB hC hSmallPoint a b c ha hb hCoprime29 hc hBc
  by_contra hRadLe
  have hLogUpperBound := not_lt.1 hRadLe
  rcases le_total a b with hab | hba
  · exact false_of_log_radical_bound hS hT hKBound21 hj hr hm hDN hG hk hB hC hSmallPoint ha hab hCoprime29 hc hBc hLogUpperBound
  · refine false_of_log_radical_bound hS hT hKBound21 hj hr hm hDN hG hk hB hC hSmallPoint hb hba hCoprime29.symm (by omega) hBc ?_
    rwa [mul_comm b a]

end ArithmeticCore.AbcCriteria
