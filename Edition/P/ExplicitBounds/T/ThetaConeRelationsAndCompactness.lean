/- Reading edition
Defines theta coordinate relations and cone symmetries, then uses Gaussian estimates and
lower bounds on selected theta values to confine normalized period matrices to a compact
set.
-/

import Mathlib.Algebra.Field.ZMod
import Mathlib.Analysis.Complex.ExponentialBounds
import Mathlib.Data.Int.Star
import Mathlib.Topology.Separation.CompletelyRegular
import P.ExplicitBounds.T.ThetaSeriesBoundsAndShiftedProductLaws

section

section
open ArithBounds.Embedding6
open Module Matrix
noncomputable section
namespace ArithBounds.CoordinateBoundParameters.oddChar

variable {n : Type} [Fintype n] [DecidableEq n] {k : Type} [Field k] {g r : ℕ}

structure QuarticThetaLaws (E : ℚ → k) (θ : RationalCoordinatePair n → k) : Prop where
  hThetaRel2 : RationalThetaLaws 2 E θ
  hSixProd : ∀ a : Fin 4 → RationalCoordinatePair n, 2 ^ Fintype.card n * ∏ i, θ (a i - (2 : ℚ)⁻¹ • ∑ j, a j) =
    ∑ b : BoundedCoordinatePair n 2, E (rationalSymplecticPairing (boundedToRationalPair b) (∑ j, a j)) * ∏ i,
      θ (a i + boundedToRationalPair b)

def IsDyadicTorsion (a : RationalCoordinatePair n) : Prop := ∃ j : ℕ, 2 ^ j • a ∈ integerLattice2 n

def HasDyadicNonvanishing (θ : RationalCoordinatePair n → k) : Prop :=
  ∀ a, IsDyadicTorsion a → ∃ b, 2 • b ∈ integerLattice2 n ∧ θ (a + b) ≠ 0

def MeetsEveryFourTorsionCoset (P : BoundedCoordinatePair n r → Prop) : Prop :=
  ∀ b : BoundedCoordinatePair n r, ∃ b', 4 • (boundedToRationalPair b' - boundedToRationalPair b) ∈ integerLattice2 n ∧
  P b'

def HasComplexThetaRealization {R : Type} [CommRing R] (e : R →+* ℂ) (y : BoundedCoordinatePair n r → R) : Prop :=
  ∃ (c : ℂ) (Ω : Matrix n n ℂ), c ≠ 0 ∧ IsPeriodMatrix Ω ∧ ∀ b,
    theta7 Ω (rationalToRealPair (boundedToRationalPair b)) = c * e (y b)

def HasPadicMaximalSupport {p : ℕ} [Fact p.Prime] (ε : RationalAlgebraicClosure →+* PadicAlgCl p) (y : BoundedCoordinatePair n r →
    RationalAlgebraicClosure) : Prop :=
  MeetsEveryFourTorsionCoset fun b => y b ≠ 0 ∧ ∀ b', ‖ε (y b')‖ ≤ ‖ε (y b)‖

section
variable {l : ℕ} (m : Fin l → BoundedCoordinatePair (Fin g) r) (f : Fin l → Fin g → ℤ)

def shiftedGramMatrix (i i' : Fin g) : ℤ := ∑ j, (r * f j i + (m j).1 i) * (r * f j i' + (m j).1 i')

def thetaFourierCoefficient (ζ : k) (M : Fin g → Fin g → ℤ) : k :=
  ∑ f ∈ Fintype.piFinset fun _ : Fin l => Fintype.piFinset fun _ : Fin g =>
    Finset.Icc (-∑ i, M i i) (∑ i, M i i) with shiftedGramMatrix m f = M,
      ζ ^ ∑ j, ∑ i, ((m j).1 i + 2 * r * f j i) * (m j).2 i

end

def SatisfiesThetaRelations2 (ζ : k) (D : ℕ) (N : ℕ∞) (y : BoundedCoordinatePair (Fin g) r → k) : Prop :=
  ∀ l ≤ D, ∀ x : (Fin l → BoundedCoordinatePair (Fin g) r) → k,
    (∀ M, ((∑ i, M i i).toNat : ℕ∞) ≤ N → ∑ m, x m * thetaFourierCoefficient m ζ M = 0) → ∑ m, x m * ∏ j,
      y (m j) = 0

def characteristicEquivFin (g r : ℕ) : BoundedCoordinatePair (Fin g) r ≃ Fin (r ^ g * r ^ g) :=
  (finFunctionFinEquiv.prodCongr finFunctionFinEquiv).trans finProdFinEquiv

end ArithBounds.CoordinateBoundParameters.oddChar

end

end

section
open Module Matrix
noncomputable section
namespace ArithBounds.CoordinateBoundParameters.oddChar

variable {n : Type} [Fintype n] [DecidableEq n] {k : Type} [Field k] {g r : ℕ} {E : ℚ → k}
  {θ θ' : RationalCoordinatePair n → k} {a a' b b' : RationalCoordinatePair n}

theorem four_torsion_shift_eq_bounded (E : ℚ →
    k) {β : RationalCoordinatePair n} (h : 4 • β ∈ integerLattice2 n) : ∃ (i : BoundedCoordinatePair n 4) (t : ℚ),
    ∀ θ, RationalThetaLaws 2 E θ → ∀ A, shiftedTheta E θ A β = E t * shiftedTheta E θ A
      (boundedToRationalPair i) := by
  obtain ⟨z, hz⟩ := mem_lattice_iff_integer_image.1 h
  obtain ⟨i, hl, -⟩ := exists_lattice_rep_with_remainders four_ne_zero hz
  obtain ⟨l, rfl⟩ : ∃ l, β = boundedToRationalPair i + l := ⟨β - boundedToRationalPair i, by abel⟩
  rw [add_sub_cancel_left] at hl
  refine ⟨i, l.1 ⬝ᵥ l.2 + rationalSymplecticPairing (boundedToRationalPair i) l, fun θ h A => ?_⟩
  rw [shiftedTheta, shiftedTheta, ← add_assoc, h.hPeriodic18 _ l hl, ← mul_assoc, ← mul_assoc, ← h.add,
    ← h.add]
  simp only [rational_pairing_eq_form, map_add, LinearMap.add_apply, rational_symplectic_form_swap l A]
  congr 2
  ring

theorem four_smul_mem_of_two_smul_mem2 {β : RationalCoordinatePair n} (h : 2 • β ∈ integerLattice2 n) :
    4 • β ∈ integerLattice2 n := sq_smul_mem_lattice h

end ArithBounds.CoordinateBoundParameters.oddChar

end

end

section
open Matrix Polynomial
noncomputable section
namespace ArithBounds.CoordinateBoundParameters.oddChar

variable {n : Type} [Fintype n] [DecidableEq n] {k : Type} [Field k] {E : ℚ → k} {θ : RationalCoordinatePair n →
    k}
  {u u' φ : AddMonoid.End (RationalCoordinatePair n ⧸ integerLattice2 n)} {m m' q : ℕ}
variable (h : QuarticThetaLaws E θ) (t : (2 : k) ≠ 0) (s : hasNonvanishingTorsionShift 2 θ)
include h
include s

theorem exists_theta_four_coord_ne_zero (a : RationalCoordinatePair n) : ∃ i, rationalThetaCoordinates 4 E θ a i ≠ 0 := by
  obtain ⟨b, m, o⟩ := s (4 • a)
  obtain ⟨i, w, e⟩ := four_torsion_shift_eq_bounded E (four_smul_mem_of_two_smul_mem2 m)
  exact ⟨i, right_ne_zero_of_mul ((e θ h.hThetaRel2 (4 • a)).symm.trans_ne
    (mul_ne_zero (character_ne_zero h.hThetaRel2 _) o))⟩

end ArithBounds.CoordinateBoundParameters.oddChar

end

end

section
open Module Matrix
noncomputable section
namespace ArithBounds.CoordinateBoundParameters.oddChar

variable {n : Type} [Fintype n] [DecidableEq n] {k : Type} [Field k] {g r : ℕ} {E : ℚ → k}
  {θ θ' : RationalCoordinatePair n → k} {a a' b b' : RationalCoordinatePair n}

theorem IsDyadicTorsion.neg2 (h : IsDyadicTorsion a) : IsDyadicTorsion (-a) :=
  h.imp fun _ u => by rw [smul_neg]; exact neg_mem u

end ArithBounds.CoordinateBoundParameters.oddChar

end

end

end

section

section
open Module Matrix
noncomputable section
namespace ArithBounds.CoordinateBoundParameters.oddChar.Cone

variable {g r : ℕ} {Ω : Matrix (Fin g) (Fin g) ℂ}

def thetaValueVector (r : ℕ) (Ω : Matrix (Fin g) (Fin g) ℂ) (b : BoundedCoordinatePair (Fin g) r) : ℂ :=
  theta7 Ω (rationalToRealPair (boundedToRationalPair b))

def thetaCone (g r : ℕ) : Set (BoundedCoordinatePair (Fin g) r → ℂ) :=
  {y | ∃ (Ω : _) (c : ℂ), IsPeriodMatrix Ω ∧ c ≠ 0 ∧ y = c • thetaValueVector r Ω}

structure IsThetaConeSymmetry (M : End ℂ (BoundedCoordinatePair (Fin g) r → ℂ)) : Prop where
  mon : ∃ (π : Equiv.Perm (BoundedCoordinatePair (Fin g) r)) (ε : BoundedCoordinatePair (Fin g) r → ℂ),
    (∀ b, ε b ^ (2 * r ^ 2) = 1) ∧
    (∀ b b', 4 • (boundedToRationalPair b' - boundedToRationalPair b) ∈ integerLattice2 _ →
      4 • (boundedToRationalPair (π b') - boundedToRationalPair (π b)) ∈ integerLattice2 _) ∧
    ∀ y b, M y b = ε b * y (π b)
  map : ∀ y ∈ thetaCone g r, M y ∈ thetaCone g r

def HasImaginaryLowerBound (K : ℕ) (Ω : Matrix (Fin g) (Fin g) ℂ) : Prop :=
  IsPeriodMatrix Ω ∧ ∀ x : Fin g → ℝ, x ⬝ᵥ x ≤ K * x ⬝ᵥ Ω.map Complex.im *ᵥ x

def IsNormalizedPeriodMatrix (Ω : Matrix (Fin g) (Fin g) ℂ) : Prop :=
  HasImaginaryLowerBound (2 * (g + 1) ^ g) Ω ∧ ∀ i j, |(Ω i j).re| ≤ 1

def HasDiagonalVanishingOrder (r N : ℕ) (h : Matrix (Fin g) (Fin g) ℂ → ℂ) : Prop :=
  ∀ Ω, IsPeriodMatrix Ω → ∃ φ : ℂ → ℂ, DiffContOnCl ℂ φ (Metric.ball 0 1) ∧ ∀ t : ℂ, 0 ≤ t.im →
    h (Ω + t • 1) = expPiI (t / r ^ 2) ^ N * φ (expPiI (t / r ^ 2))

abbrev ScalarSymmetricCoords (g : ℕ) : Type := ℂ × (Sym2 (Fin g) → ℂ)

def symmetricPeriodMatrix (u : ScalarSymmetricCoords g) : Matrix (Fin g) (Fin g) ℂ := .of fun i j => u.2 s(i, j)

def thetaConeParametrization (r : ℕ) (u : ScalarSymmetricCoords g) : BoundedCoordinatePair (Fin g) r → ℂ :=
  Complex.exp u.1 • thetaValueVector r (symmetricPeriodMatrix u)

end ArithBounds.CoordinateBoundParameters.oddChar.Cone

end

end

section
open Module Matrix
noncomputable section
namespace ArithBounds.CoordinateBoundParameters.oddChar.Cone

variable {g r : ℕ} {Ω : Matrix (Fin g) (Fin g) ℂ}

theorem has_sum_product_over_functions {α : Type} {l : ℕ} {a : Fin l → α → ℝ} {s : Fin l → ℝ} (h : ∀ j,
    HasSum (a j) (s j)) :
    HasSum (fun f : Fin l → α => ∏ j, a j (f j)) (∏ j, s j) := by
  induction l with
  | zero => simp
  | succ l ih =>
    have k := ih fun j => h j.succ
    rw [← (Fin.consEquiv fun _ => α).hasSum_iff, Fin.prod_univ_succ]
    have u := summable_mul_of_summable_norm (h 0).summable.norm k.summable.norm
    have := (h 0).mul k u
    have e : ((fun f : Fin (l + 1) → α => ∏ j, a j (f j)) ∘ Fin.consEquiv fun _ => α) =
        fun p => a 0 p.1 * ∏ j : Fin l, a j.succ (p.2 j) := funext fun p => by
      simp [Fin.prod_univ_succ, Fin.consEquiv]
    rw [e]
    exact this

theorem has_sum_shifted_geometric (K : ℕ) (c : ℤ) :
    HasSum (fun k : ℤ => 3 * ((K : ℝ) / (K + 1)) ^ (k + c).natAbs) (3 * (2 * K + 1)) := by
  have k₀ : (0 : ℝ) < K + 1 := by positivity
  have a := hasSum_geometric_of_lt_one (r := (K : ℝ) / (K + 1)) (by positivity) (by
    rw [div_lt_one k₀]; linarith)
  have b : HasSum (fun k : ℤ => ((K : ℝ) / (K + 1)) ^ k.natAbs)
      ((1 - (K : ℝ) / (K + 1))⁻¹ + (1 - (K : ℝ) / (K + 1))⁻¹ * (K / (K + 1))) :=
    HasSum.of_nat_of_neg_add_one (f := fun k : ℤ => ((K : ℝ) / (K + 1)) ^ k.natAbs)
      (by simpa only [Int.natAbs_natCast] using a) (by
      have e : ∀ n : ℕ, (-((n : ℤ) + 1)).natAbs = n + 1 := fun n => by omega
      simpa only [e, pow_succ] using a.mul_right ((K : ℝ) / (K + 1)))
  refine HasSum.mul_left _ ?_
  have e : (1 - (K : ℝ) / (K + 1))⁻¹ = K + 1 := by
    field_simp
    ring
  rw [e, mul_div_cancel₀ _ k₀.ne', show (K : ℝ) + 1 + K = 2 * K + 1 by ring] at b
  have := (Equiv.addRight c).hasSum_iff.2 b
  simpa only [Function.comp_def, Equiv.coe_addRight] using this

theorem gaussian_le_shifted_geometric {K : ℕ} (z : K ≠ 0) (k : ℤ) (a : ℝ) :
    Real.exp (-((k + a) * (k + a) / K)) ≤ 3 * ((K : ℝ) / (K + 1)) ^ (k + round a).natAbs := by
  have k₁ : (1 : ℝ) ≤ K := by exact_mod_cast Nat.one_le_iff_ne_zero.2 z
  have k₀ : (0 : ℝ) < K := by linarith
  have b : Real.exp (-(1 / K)) ≤ (K : ℝ) / (K + 1) := by
    rw [Real.exp_neg, inv_le_comm₀ (Real.exp_pos _) (by positivity)]
    refine le_trans (le_of_eq ?_) (Real.add_one_le_exp _)
    field_simp
    ring
  have c : (((k + round a).natAbs : ℕ) : ℝ) - 1 ≤ (k + a) * (k + a) := by
    rw [Nat.cast_natAbs, Int.cast_abs, Int.cast_add, ← abs_mul_abs_self (k + a)]
    have u := abs_sub_round a
    have v := abs_sub (k + a) (a - round a)
    rw [show k + a - (a - round a) = (k : ℝ) + round a by ring] at v
    nlinarith [sq_nonneg (|k + a| - 1 / 2)]
  generalize (k + round a).natAbs = N at c ⊢
  calc _ ≤ Real.exp (1 + N * -(1 / K)) := by
        rw [Real.exp_le_exp]
        have := div_le_div_of_nonneg_right c k₀.le
        have d : 1 / (K : ℝ) ≤ 1 := by rwa [div_le_one k₀]
        rw [sub_div] at this
        rw [mul_neg, mul_one_div]
        linarith
    _ ≤ _ := by
        rw [Real.exp_add, Real.exp_nat_mul]
        gcongr
        exact Real.exp_one_lt_three.le

theorem theta_norm_le_of_quadratic_lower_bound {K : ℕ} (h : HasImaginaryLowerBound K Ω) (a : RealCoordinatePair (Fin g))
    {μ : ℝ} (m : ∀ l : Fin g → ℤ,
    μ ≤ ((fun i => (l i : ℝ)) + a.1) ⬝ᵥ Ω.map Complex.im *ᵥ ((fun i => (l i : ℝ)) + a.1)) :
    ‖theta7 Ω a‖ ≤ Real.exp (-μ) * (8 * K + 8) ^ g := by
  have z : Fin g → K ≠ 0 := fun i e => by
    have := h.2 (Pi.single i 1)
    simp [e] at this
    linarith
  rw [theta7, thetaSeries3, ← tsum_mul_left]
  refine (tsum_of_norm_bounded ((has_sum_product_over_functions fun j =>
    has_sum_shifted_geometric K (round (a.1 j))).mul_left (Real.exp (-μ)))
    fun l => ?_).trans ?_
  · set x : Fin g → ℝ := fun i => l i with hx
    have e : (fun i => (l i : ℂ)) = complexifyVector x := by funext i; simp [complexifyVector, hx]
    have e₂ : (complexifyVector a.1 ⬝ᵥ periodMap Ω a + complexifyVector x ⬝ᵥ
      (Ω *ᵥ complexifyVector x + 2 • periodMap Ω a)).im =
        (x + a.1) ⬝ᵥ Ω.map Complex.im *ᵥ (x + a.1) := by
      rw [← im_mul_vec_complexify, ← im_complexify_dot_product, complexify_vector_add]
      simp only [periodMap, two_smul, mulVec_add, dotProduct_add, add_dotProduct,
        dot_product_mul_vec_comm_of_symm h.1.1 (complexifyVector a.1) (complexifyVector x),
        dot_product_complexify, Complex.add_im, Complex.ofReal_im]
      ring
    rw [e, ← exp_pi_i_add, norm_exp_pi_i, e₂]
    have m₁ := m l
    rw [← hx] at m₁
    have m₂ := h.2 (x + a.1)
    have m₃ : 0 ≤ (x + a.1) ⬝ᵥ Ω.map Complex.im *ᵥ (x + a.1) := by
      simpa using h.1.2.posSemidef.dotProduct_mulVec_nonneg (x + a.1)
    have m₄ : (x + a.1) ⬝ᵥ (x + a.1) / K ≤ (x + a.1) ⬝ᵥ Ω.map Complex.im *ᵥ (x + a.1) :=
      div_le_of_le_mul₀ (by positivity) m₃ (by rwa [mul_comm])
    calc _ ≤ Real.exp (-μ + -((x + a.1) ⬝ᵥ (x + a.1) / K)) := by
          rw [Real.exp_le_exp]
          nlinarith [Real.two_le_pi]
      _ ≤ _ := by
          rw [Real.exp_add, dotProduct, Finset.sum_div, ← Finset.sum_neg_distrib, Real.exp_sum]
          gcongr with i
          exact gaussian_le_shifted_geometric (z i) (l i) (a.1 i)
  · rw [Finset.prod_const, Finset.card_univ, Fintype.card_fin]
    gcongr
    linarith [K.cast_nonneg (α := ℝ)]

theorem theta_vector_norm_le {K : ℕ} (h : HasImaginaryLowerBound K Ω) :
    ‖thetaValueVector r Ω‖ ≤ (8 * K + 8) ^ g := by
  refine (pi_norm_le_iff_of_nonneg (by positivity)).2 fun b => ?_
  simpa [thetaValueVector] using theta_norm_le_of_quadratic_lower_bound h (rationalToRealPair (boundedToRationalPair b))
    (μ := 0) fun l => h.1.2.posSemidef.dotProduct_mulVec_nonneg _

end ArithBounds.CoordinateBoundParameters.oddChar.Cone

end

end

section
open Module Matrix
noncomputable section
namespace ArithBounds.CoordinateBoundParameters.oddChar.Cone

variable {g r : ℕ} {Ω : Matrix (Fin g) (Fin g) ℂ}

def identityPlusTwiceIntMatrix (l : Fin g → Fin g → ℤ) : Matrix (Fin g) (Fin g) ℝ :=
  .of fun i j => 2 * (l i j : ℝ) + if j = i then 1 else 0

theorem is_unit_det_identity_add_twice (l : Fin g → Fin g → ℤ) : IsUnit (identityPlusTwiceIntMatrix l).det := by
  let Z : Matrix (Fin g) (Fin g) ℤ := .of fun i j => 2 * l i j + if j = i then 1 else 0
  have h1 : identityPlusTwiceIntMatrix l = (Int.castRingHom ℝ).mapMatrix Z := by
    ext i j
    simp [identityPlusTwiceIntMatrix, Z]
  have h2 : (Int.castRingHom (ZMod 2)).mapMatrix Z = 1 := by
    ext i j
    have : (2 : ZMod 2) = 0 := rfl
    simp [Z, Matrix.one_apply, this, eq_comm]
  have h3 : Z.det ≠ 0 := by
    intro h
    have := (Int.castRingHom (ZMod 2)).map_det Z
    rw [h2, h] at this
    simp at this
  rw [h1, ← RingHom.map_det, isUnit_iff_ne_zero]
  simpa using h3

theorem abs_bilinear_le_of_quadratic_le {Y : Matrix (Fin g) (Fin g) ℝ} (s : Y.IsSymm) (p : ∀ x,
    0 ≤ x ⬝ᵥ Y *ᵥ x) {u v : Fin g → ℝ} {B : ℝ}
    (hu : u ⬝ᵥ Y *ᵥ u ≤ B) (hWitness : v ⬝ᵥ Y *ᵥ v ≤ B) : |u ⬝ᵥ Y *ᵥ v| ≤ B := by
  have c : v ⬝ᵥ Y *ᵥ u = u ⬝ᵥ Y *ᵥ v := by
    rw [dotProduct_mulVec, ← mulVec_transpose, s.eq, dotProduct_comm]
  have a := p (u + v)
  have b := p (u - v)
  simp only [mulVec_add, mulVec_sub, add_dotProduct, dotProduct_add, sub_dotProduct, dotProduct_sub,
    c] at a b
  rw [abs_le]
  constructor <;> linarith

theorem imaginary_part_symmetric (s : IsPeriodMatrix Ω) : (Ω.map Complex.im).IsSymm := s.1.map _

theorem imaginary_quadratic_nonneg (s : IsPeriodMatrix Ω) (x : Fin g → ℝ) :
    0 ≤ x ⬝ᵥ Ω.map Complex.im *ᵥ x := by
  simpa using s.2.posSemidef.dotProduct_mulVec_nonneg x

theorem imaginary_entries_bounded_of_short_rows (g K : ℕ) (B : ℝ) :
    ∃ C : ℝ, ∀ Ω : Matrix (Fin g) (Fin g) ℂ, HasImaginaryLowerBound K Ω →
    (∀ i, ∃ l : Fin g → ℤ, (fun j => 2 * (l j : ℝ) + if j = i then 1 else 0) ⬝ᵥ Ω.map Complex.im *ᵥ
      (fun j => 2 * (l j : ℝ) + if j = i then 1 else 0) ≤ B) → ∀ i j, |(Ω i j).im| ≤ C := by
  obtain ⟨N, hN⟩ := exists_nat_ge (K * B)
  let S : Finset (Fin g → Fin g → ℤ) :=
    Fintype.piFinset fun _ => Fintype.piFinset fun _ => Finset.Icc (-(N : ℤ)) N
  let f : (Fin g → Fin g → ℤ) × Fin g × Fin g → ℝ := fun p =>
    ∑ b, (∑ a, |(identityPlusTwiceIntMatrix p.1)⁻¹ p.2.1 a| * B) * |(identityPlusTwiceIntMatrix p.1)⁻¹ p.2.2 b|
  obtain ⟨C, hC⟩ := ((S ×ˢ Finset.univ).finite_toSet.image f).bddAbove
  refine ⟨C, fun Ω h H i j => ?_⟩
  choose l hl using H
  have hl' : ∀ i, identityPlusTwiceIntMatrix l i ⬝ᵥ Ω.map Complex.im *ᵥ identityPlusTwiceIntMatrix l i ≤ B := hl
  have hS : l ∈ S := by
    simp only [S, Fintype.mem_piFinset, Finset.mem_Icc]
    intro a b
    have h1 := (h.2 (identityPlusTwiceIntMatrix l a)).trans (mul_le_mul_of_nonneg_left (hl' a) (Nat.cast_nonneg K))
    have h2 : identityPlusTwiceIntMatrix l a b * identityPlusTwiceIntMatrix l a b ≤ identityPlusTwiceIntMatrix l a ⬝ᵥ identityPlusTwiceIntMatrix l a :=
      Finset.single_le_sum (f := fun b => identityPlusTwiceIntMatrix l a b * identityPlusTwiceIntMatrix l a b) (fun _ _ =>
        mul_self_nonneg _)
        (Finset.mem_univ b)
    have h3 : identityPlusTwiceIntMatrix l a b * identityPlusTwiceIntMatrix l a b ≤ N := h2.trans (h1.trans hN)
    simp only [identityPlusTwiceIntMatrix, of_apply] at h3
    split_ifs at h3
    · have : (2 * l a b + 1) * (2 * l a b + 1) ≤ N := by exact_mod_cast h3
      constructor <;> nlinarith
    · have : (2 * l a b + 0) * (2 * l a b + 0) ≤ N := by exact_mod_cast h3
      constructor <;> nlinarith
  refine le_trans ?_ (hC ⟨(l, i, j), by simp [hS], rfl⟩)
  set Y := Ω.map Complex.im with hY
  have e : Y = (identityPlusTwiceIntMatrix l)⁻¹ * (identityPlusTwiceIntMatrix l * Y * (identityPlusTwiceIntMatrix l)ᵀ) * ((identityPlusTwiceIntMatrix l)⁻¹)ᵀ := by
    rw [← Matrix.mul_assoc, ← Matrix.mul_assoc, nonsing_inv_mul _ (is_unit_det_identity_add_twice l),
      Matrix.one_mul, Matrix.mul_assoc,
      ← transpose_mul, nonsing_inv_mul _ (is_unit_det_identity_add_twice l), transpose_one, Matrix.mul_one]
  have q : ∀ a b, |(identityPlusTwiceIntMatrix l * Y * (identityPlusTwiceIntMatrix l)ᵀ) a b| ≤ B := fun a b => by
    have : (identityPlusTwiceIntMatrix l * Y * (identityPlusTwiceIntMatrix l)ᵀ) a b = identityPlusTwiceIntMatrix l a ⬝ᵥ Y *ᵥ identityPlusTwiceIntMatrix l b := by
      rw [Matrix.mul_assoc]; rfl
    rw [this]
    exact abs_bilinear_le_of_quadratic_le (imaginary_part_symmetric h.1) (imaginary_quadratic_nonneg h.1) (hl' a)
      (hl' b)
  have : (Ω i j).im = Y i j := rfl
  rw [this, e, Matrix.mul_apply]
  refine (Finset.abs_sum_le_sum_abs _ _).trans (Finset.sum_le_sum fun b _ => ?_)
  rw [abs_mul, transpose_apply]
  refine mul_le_mul_of_nonneg_right ?_ (abs_nonneg _)
  rw [Matrix.mul_apply]
  refine (Finset.abs_sum_le_sum_abs _ _).trans (Finset.sum_le_sum fun a _ => ?_)
  rw [abs_mul]
  exact mul_le_mul_of_nonneg_left (q a b) (abs_nonneg _)

theorem exists_short_parity_representative (d : 8 ∣ r) (z : r ≠ 0) {K : ℕ}
    (h : HasImaginaryLowerBound K Ω) {η μ : ℝ}
    (m : Real.exp (-μ) * (8 * K + 8) ^ g < η) (k : MeetsEveryFourTorsionCoset fun b =>
      η ≤ ‖thetaValueVector r Ω b‖) (i : Fin g) :
    ∃ l : Fin g → ℤ, (fun j => 2 * (l j : ℝ) + if j = i then 1 else 0) ⬝ᵥ Ω.map Complex.im *ᵥ
      (fun j => 2 * (l j : ℝ) + if j = i then 1 else 0) ≤ 64 * μ := by
  obtain ⟨t, rfl⟩ := d
  have t0 : 0 < t := by omega
  obtain ⟨b, hb, hη⟩ :=
    k (fun j => if j = i then ⟨t, by omega⟩ else ⟨0, by omega⟩, fun _ => ⟨0, by omega⟩)
  have h1 : ∀ j, ∃ n : ℤ, 8 * (rationalToRealPair (boundedToRationalPair b)).1 j = 2 *
    (n : ℝ) + if j = i then 1 else 0 := fun j => by
    obtain ⟨n, hn⟩ := hb.1 j (Set.mem_univ _)
    refine ⟨n, ?_⟩
    have hMulEqOne : (t : ℚ) ≠ 0 := by positivity
    have : 8 * (boundedToRationalPair b).1 j = 2 * (n : ℚ) + if j = i then 1 else 0 := by
      simp only [zsmul_eq_mul, mul_one, Prod.smul_fst, Prod.fst_sub, Pi.smul_apply,
        Pi.sub_apply] at hn
      rw [hn]
      generalize (boundedToRationalPair b).1 j = x
      simp only [boundedToRationalPair]
      split_ifs
      · simp; field_simp; ring
      · simp; ring
    have h2 := congrArg (Rat.cast : ℚ → ℝ) this
    simp only [rationalToRealPair]
    split_ifs at h2 ⊢ <;> exact_mod_cast h2
  choose n hn using h1
  by_contra H
  push Not at H
  refine absurd (hη.trans (theta_norm_le_of_quadratic_lower_bound h (rationalToRealPair (boundedToRationalPair b))
    (μ := μ) fun l => ?_)) (not_le.2 m)
  have := (H fun j => 4 * l j + n j).le
  have e : (fun j => 2 * ((4 * l j + n j : ℤ) : ℝ) + if j = i then 1 else 0) =
      (8 : ℝ) • ((fun i => (l i : ℝ)) + (rationalToRealPair (boundedToRationalPair b)).1) := by
    ext j
    simp only [Pi.smul_apply, Pi.add_apply, smul_eq_mul, mul_add, hn]
    push_cast
    ring
  rw [e, mulVec_smul, dotProduct_smul, smul_dotProduct, smul_eq_mul, smul_eq_mul] at this
  linarith

theorem exists_compact_of_theta_lower_bound (g : ℕ) (d : 8 ∣ r) (z : r ≠ 0) {η : ℝ} (e : 0 < η) :
    ∃ C : Set (Matrix (Fin g) (Fin g) ℂ),
    IsCompact C ∧ (∀ Ω ∈ C, IsPeriodMatrix Ω) ∧ ∀ Ω, IsNormalizedPeriodMatrix Ω → (MeetsEveryFourTorsionCoset fun b =>
      η ≤ ‖thetaValueVector r Ω b‖) → Ω ∈ C := by
  set K := 2 * (g + 1) ^ g
  obtain ⟨μ, m⟩ : ∃ μ : ℝ, Real.exp (-μ) * (8 * K + 8) ^ g < η := by
    have := (Real.tendsto_exp_neg_atTop_nhds_zero.mul_const ((8 * K + 8 : ℝ) ^ g)).eventually
      (gt_mem_nhds (by simpa using e))
    exact this.exists
  obtain ⟨C, hC⟩ := imaginary_entries_bounded_of_short_rows g K (64 * μ)
  refine ⟨{Ω | (∀ i j, Ω i j ∈ Metric.closedBall (0 : ℂ) (1 + C)) ∧ Ωᵀ = Ω ∧
    ∀ x : Fin g → ℝ, x ⬝ᵥ x ≤ K * x ⬝ᵥ Ω.map Complex.im *ᵥ x}, ?_, ?_, ?_⟩
  · have c : IsCompact {Ω : Matrix (Fin g) (Fin g) ℂ | ∀ i j,
      Ω i j ∈ Metric.closedBall (0 : ℂ) (1 + C)} :=
      isCompact_pi_infinite fun i => isCompact_pi_infinite fun j =>
        isCompact_closedBall (0 : ℂ) (1 + C)
    refine c.inter_right (IsClosed.inter (isClosed_eq (by fun_prop) continuous_id) ?_)
    have : IsClosed (⋂ x : Fin g → ℝ,
        {Ω : Matrix (Fin g) (Fin g) ℂ | x ⬝ᵥ x ≤ K * x ⬝ᵥ Ω.map Complex.im *ᵥ x}) :=
      isClosed_iInter fun x => isClosed_le continuous_const (by
        simp only [dotProduct, mulVec, map_apply]
        fun_prop)
    rw [← Set.ofPred_forall] at this
    exact this
  · rintro Ω ⟨-, s, p⟩
    have s' : Ω.IsSymm := s
    refine ⟨s', Matrix.posDef_iff_dotProduct_mulVec.2 ⟨?_, fun x hx => ?_⟩⟩
    · rw [Matrix.IsHermitian, conjTranspose_eq_transpose_of_trivial]
      exact s'.map _
    · have h1 : 0 < x ⬝ᵥ x := by simpa using Matrix.dotProduct_star_self_pos_iff.2 hx
      simp only [star_trivial]
      exact pos_of_mul_pos_left (h1.trans_le ((p x).trans_eq (mul_comm _ _))) (Nat.cast_nonneg K)
  · intro Ω h k
    refine ⟨fun i j => ?_, h.1.1.1, h.1.2⟩
    rw [mem_closedBall_zero_iff]
    exact (Complex.norm_le_abs_re_add_abs_im _).trans
      (add_le_add (h.2 i j) (hC Ω h.1 (exists_short_parity_representative d z h.1 m k) i j))

end ArithBounds.CoordinateBoundParameters.oddChar.Cone

end

end

end
