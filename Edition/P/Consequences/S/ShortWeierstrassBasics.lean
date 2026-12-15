/- Reading edition
Defines the rational short Weierstrass curve y² = x³ + Ax + B, computes its discriminant
and j-invariant, identifies the tenth zeta value, and shows the squared gcd radical
divides the conductor proxy.
-/

module

public import P.Consequences.D.DiscriminantCountingParameters
public import Mathlib.AlgebraicGeometry.EllipticCurve.Weierstrass
public import Mathlib.NumberTheory.LSeries.RiemannZeta

@[expose] public section

namespace ArithmeticResults.DiscriminantCounting

def shortWeierstrass (A B : ℤ) : WeierstrassCurve ℚ := ⟨0, 0, 0, A, B⟩

theorem discriminant_shortWeierstrass (A B : ℤ) : (shortWeierstrass A B).Δ = -16 * discriminantForm A B := by
  simp [shortWeierstrass, discriminantForm, WeierstrassCurve.Δ, WeierstrassCurve.b₂, WeierstrassCurve.b₄,
    WeierstrassCurve.b₆, WeierstrassCurve.b₈]; ring

theorem j_shortWeierstrass (A B : ℤ) [(shortWeierstrass A B).IsElliptic] :
    (shortWeierstrass A B).j = jInvariant2 A B := by
  have h : (shortWeierstrass A B).Δ ≠ 0 := (shortWeierstrass A B).isUnit_Δ.ne_zero
  have h2 : (discriminantForm A B : ℚ) ≠ 0 := by rw [discriminant_shortWeierstrass] at h; simpa using h
  rw [WeierstrassCurve.j, Units.val_inv_eq_inv_val, WeierstrassCurve.coe_Δ', discriminant_shortWeierstrass,
    jInvariant2]
  simp [shortWeierstrass, WeierstrassCurve.c₄, WeierstrassCurve.b₂, WeierstrassCurve.b₄]
  field_simp
  ring

theorem zetaTen_eq_riemannZeta : (zetaTen : ℂ) = riemannZeta 10 := by
  rw [zeta_eq_tsum_one_div_nat_add_one_cpow (by norm_num), zetaTen]
  push_cast
  refine tsum_congr fun n => ?_
  rw [show (10 : ℂ) = ((10 : ℕ) : ℂ) by norm_num, Complex.cpow_natCast]

theorem gcd_radical_sq_dvd_conductor (A B : ℤ) (hD : discriminantForm A B ≠ 0) :
    omittedCommonPrimeProduct A B ^ 2 ∣ conductorAwayFromTwoThree A B := by
  unfold omittedCommonPrimeProduct conductorAwayFromTwoThree
  rw [← Finset.prod_pow]
  have hm : ∀ p ∈ (Nat.gcd A.natAbs B.natAbs).primeFactors, (p : ℤ) ∣ A ∧ (p : ℤ) ∣ B :=
    fun p hp =>
      ⟨Int.natCast_dvd.2 ((Nat.dvd_of_mem_primeFactors hp).trans (Nat.gcd_dvd_left _ _)),
        Int.natCast_dvd.2 ((Nat.dvd_of_mem_primeFactors hp).trans (Nat.gcd_dvd_right _ _))⟩
  rw [Finset.prod_congr rfl (g := fun p : ℕ => if (p : ℤ) ∣ A then p ^ 2 else p)
    fun p hp => by simp [(hm p (Finset.mem_filter.1 hp).1).1]]
  refine Finset.prod_dvd_prod_of_subset _ _ _ fun p hp => ?_
  obtain ⟨h1, h2, _⟩ := Finset.mem_filter.1 hp
  refine Finset.mem_filter.2 ⟨Nat.mem_primeFactors.2 ⟨Nat.prime_of_mem_primeFactors h1, ?_,
    Int.natAbs_ne_zero.2 hD⟩, h2⟩
  refine Int.natCast_dvd.1 (dvd_add ?_ ?_)
  · exact (dvd_pow (hm p h1).1 (by norm_num)).mul_left _
  · exact (dvd_pow (hm p h1).2 (by norm_num)).mul_left _

end ArithmeticResults.DiscriminantCounting
