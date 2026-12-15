/- Reading edition
Shows that embedded number field norms lie in a cyclic multiplicative group and relates
rational vector pairs to real lattice points and integral pairings.
-/

import P.AdditionalResults.R.RationalThetaAxiomsAndCoords
import P.AdditionalResults.A.AlgebraicNumberInertiaPredicates
import P.AdditionalResults.P.PadicEmbeddingPrimesAndValuations

namespace Torsion5.RationalLattice

open Complex Transcendence Transcendence.K AbelianVarietyArithmetic Polynomial Matrix

theorem additional_joint_input_proof {q : ℕ} [Fact q.Prime] (ε : AlgNumbers →+* PadicAlgCl q) (K : ComplexSubfield) [NumberField K] :
    ∃ ρ : ℝ, 1 < ρ ∧ ∀ w : K, w ≠ 0 → ∃ z : ℤ, ‖ε w‖ = ρ ^ z := by
  let j : K →+* PadicAlgCl q := ε.comp (algebraMap K AlgNumbers)
  obtain ⟨π, hπ⟩ := (ArithmeticAuxiliaries.embeddingPrime j).valuation_exists_uniformizer K
  refine ⟨‖j π⁻¹‖, not_le.1 fun k => ?_, fun w hw =>
    ⟨WithZero.log ((ArithmeticAuxiliaries.embeddingPrime j).valuation K w), ?_⟩⟩
  · rw [← ArithmeticAuxiliaries.valuation_le_one_iff_norm_le_one, map_inv₀, hπ, ← WithZero.exp_neg, ← WithZero.exp_zero,
      WithZero.exp_le_exp] at k
    omega
  · rw [map_inv₀, norm_inv, _root_.inv_zpow']
    exact ArithmeticAuxiliaries.norm_eq_uniformizer_norm_zpow j hπ hw

section
variable {n : Type}

theorem mem_int_lattice_iff {a : RatCharSpace n} : a ∈ intLattice n ↔ ∃ l : (n → ℤ) × (n → ℤ),
    a = (fun i => (l.1 i : ℚ), fun i => (l.2 i : ℚ)) := by
  constructor
  · rintro ⟨h₁, h₂⟩
    choose x hx using fun i => AddSubgroup.mem_zmultiples_iff.1 (h₁ i trivial)
    choose y hy using fun i => AddSubgroup.mem_zmultiples_iff.1 (h₂ i trivial)
    exact ⟨(x, y), Prod.ext (funext fun i => by simp [← hx]) (funext fun i => by simp [← hy])⟩
  · rintro ⟨l, rfl⟩
    exact ⟨fun i _ => ⟨l.1 i, by simp⟩, fun i _ => ⟨l.2 i, by simp⟩⟩

theorem rational_to_real_injective : Function.Injective (Torsion5.withTensor : RatCharSpace n → V n) := fun a b h =>
  Prod.ext (funext fun i => Rat.cast_injective (α := ℝ) (congrFun (congrArg Prod.fst h) i))
    (funext fun i => Rat.cast_injective (α := ℝ) (congrFun (congrArg Prod.snd h) i))

theorem mem_lattice_iff_eq_shift_point {a : RatCharSpace n} : a ∈ intLattice n ↔ ∃ l, Torsion5.withTensor a = localShiftPoint l :=
  mem_int_lattice_iff.trans (exists_congr fun l => by
    rw [← rational_to_real_injective.eq_iff]
    exact Eq.congr_right (by ext <;> simp [Torsion5.withTensor, localShiftPoint]))

theorem exists_rational_preimage {x : V n} (h : IsRat x) : ∃ a, Torsion5.withTensor a = x := by
  obtain ⟨m, l, m0, h⟩ := h
  have m0 : (m : ℝ) ≠ 0 := Nat.cast_ne_zero.2 m0
  refine ⟨(fun i => l.1 i / m, fun i => l.2 i / m), Prod.ext (funext fun i => ?_)
    (funext fun i => ?_)⟩
  · have : (m : ℝ) * x.1 i = l.1 i := congrFun (congrArg Prod.fst h) i
    simp [Torsion5.withTensor, ← this, m0]
  · have : (m : ℝ) * x.2 i = l.2 i := congrFun (congrArg Prod.snd h) i
    simp [Torsion5.withTensor, ← this, m0]

variable [Fintype n]

theorem exists_int_matrix_multiple (a : RatCharSpace n) : ∃ m : ℕ, m ≠ 0 ∧ m • a ∈ intLattice n := by
  classical
  have key : ∀ (x : ℚ) (m : ℕ), x.den ∣ m → m • x ∈ AddSubgroup.zmultiples (1 : ℚ) := by
    rintro x _ ⟨c, rfl⟩
    refine ⟨c * x.num, ?_⟩
    simp only [zsmul_eq_mul, nsmul_eq_mul, mul_one]
    push_cast
    rw [← Rat.mul_den_eq_num]
    ring
  refine ⟨(∏ i, (a.1 i).den) * ∏ i, (a.2 i).den, by positivity, fun i _ => key _ _ ?_,
    fun i _ => key _ _ ?_⟩
  · exact (Finset.dvd_prod_of_mem _ (Finset.mem_univ i)).mul_right _
  · exact (Finset.dvd_prod_of_mem _ (Finset.mem_univ i)).mul_left _

theorem lattice_pairing_and_dot_integral {a b : RatCharSpace n} (ha : a ∈ intLattice n) (hb : b ∈ intLattice n) :
    ∃ s t : ℤ, hyPolar a b = s ∧ b.1 ⬝ᵥ b.2 = t := by
  obtain ⟨x, rfl⟩ := mem_int_lattice_iff.1 ha
  obtain ⟨y, rfl⟩ := mem_int_lattice_iff.1 hb
  exact ⟨x.1 ⬝ᵥ y.2 - x.2 ⬝ᵥ y.1, y.1 ⬝ᵥ y.2, by simp [hyPolar, dotProduct], by simp [dotProduct]⟩

end

variable {σ : RingAut ℂ} {M : ℕ}
end Torsion5.RationalLattice
