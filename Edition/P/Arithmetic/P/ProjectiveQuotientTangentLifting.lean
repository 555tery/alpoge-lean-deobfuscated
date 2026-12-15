/- Reading edition
Defines projective quotient coordinates and their polynomial relations, derives the
tangent quotient rule, and lifts tangent vectors to annihilate bounded homogeneous
relations.
-/

import P.Arithmetic.P.PolynomialDirectionalDerivativeRules
import P.Arithmetic.P.PolynomialCoefficientSumBounds

noncomputable section

namespace ArithmeticCore.TangentBounds.ProjectiveTangentHeight

open MvPolynomial ArithmeticCore.V.Vojta

abbrev QuotientIndex (ι κ μ ν : Type) : Type := (ι × ι) ⊕ ((κ × μ) × ι) ⊕ ν

structure Data2 (ι κ μ ν F : Type) [Field F] where
  p : κ → μ → MvPolynomial ι ℤ
  e : κ → ℕ
  f : ν → MvPolynomial ι ℤ × MvPolynomial ι ℤ
  n : ν → ℕ
  y : ι → F
  b₀ : ι
  hb₀ : y b₀ ≠ 0

namespace Data2

variable {ι κ μ ν F : Type} [Field F] (D : Data2 ι κ μ ν F)

def numerator5 : QuotientIndex ι κ μ ν → MvPolynomial ι ℤ :=
  Sum.elim (fun c => X c.1) (Sum.elim (fun c => D.p c.1.1 c.1.2) fun i => (D.f i).1)

def den : QuotientIndex ι κ μ ν → MvPolynomial ι ℤ :=
  Sum.elim (fun c => X c.2) (Sum.elim (fun c => X c.2 ^ D.e c.1.1) fun i => (D.f i).2)

def indexWeight : QuotientIndex ι κ μ ν → ℕ := Sum.elim (fun _ => 1) (Sum.elim (fun c => D.e c.1.1) D.n)

def T : Type := {c : QuotientIndex ι κ μ ν // aeval D.y (D.numerator5 c) ≠ 0 ∧ aeval D.y (D.den c) ≠ 0}

open Classical in
instance [Fintype ι] [Fintype κ] [Fintype μ] [Fintype ν] : Fintype D.T := Subtype.fintype _

def x (l : D.T) : F := aeval D.y (D.numerator5 l.1) / aeval D.y (D.den l.1)

theorem x_ne_zero (l : D.T) : D.x l ≠ 0 := div_ne_zero l.2.1 l.2.2

theorem x_mul_den_eq_num (l : D.T) : D.x l * aeval D.y (D.den l.1) = aeval D.y (D.numerator5 l.1) :=
  div_mul_cancel₀ _ l.2.2

def t : ι → F := (D.y D.b₀)⁻¹ • D.y

theorem base_smul_t_eq_y : D.y D.b₀ • D.t = D.y := smul_inv_smul₀ D.hb₀ D.y

theorem t_apply (a : ι) : D.t a = D.y a / D.y D.b₀ := by
  simp [t, div_eq_inv_mul]

def ratio_const_of_sq_eq (a : ι) (h : D.y a ≠ 0) : D.T := ⟨.inl (a, D.b₀), by simp [numerator5, den, h, D.hb₀]⟩

theorem x_base_ratio_eq_t (a : ι) (h : D.y a ≠ 0) : D.x (D.ratio_const_of_sq_eq a h) = D.t a := by
  simp [x, ratio_const_of_sq_eq, numerator5, den, t_apply]

open Classical in
def φ (a : ι) : MvPolynomial D.T ℤ := if h : D.y a ≠ 0 then X (D.ratio_const_of_sq_eq a h) else 0

theorem phi_eq_zero_or_X (a : ι) : D.φ a = 0 ∨ ∃ l, D.φ a = X l := by
  unfold φ
  split_ifs with h
  · exact Or.inr ⟨_, rfl⟩
  · exact Or.inl rfl

theorem aeval_phi_eq_t (a : ι) : aeval D.x (D.φ a) = D.t a := by
  unfold φ
  split_ifs with h
  · rw [aeval_X, x_base_ratio_eq_t]
  · rw [map_zero, t_apply, not_not.mp h, zero_div]

def filtration [Fintype ι] [Fintype κ] [Fintype μ] [Fintype ν] (V : D.T → F) (a : ι) : F := weightTarget D.x V (D.φ a)

def v [Fintype ι] [Fintype κ] [Fintype μ] [Fintype ν] (V : D.T → F) : ι → F := D.y D.b₀ • D.filtration V

def rel (l : D.T) : MvPolynomial D.T ℤ := X l * bind₁ D.φ (D.den l.1) - bind₁ D.φ (D.numerator5 l.1)

section Fin

variable [Fintype ι] [Fintype κ] [Fintype μ] [Fintype ν]

theorem filtration_of_ne_zero (V : D.T → F) (a : ι) (h : D.y a ≠ 0) : D.filtration V a = V (D.ratio_const_of_sq_eq a h) := by
  unfold filtration φ
  rw [dif_pos h, weight_target_X]

theorem filtration_of_eq_zero (V : D.T → F) (a : ι) (h : D.y a = 0) : D.filtration V a = 0 := by
  unfold filtration φ
  rw [dif_neg (not_not.mpr h), ← C_0, weight_target_C]

theorem aeval_bind_phi (P : MvPolynomial ι ℤ) : aeval D.x (bind₁ D.φ P) = aeval D.t P := by
  rw [aeval_bind₁, show (fun a => aeval D.x (D.φ a)) = D.t from funext D.aeval_phi_eq_t]

theorem weightTarget_bind_phi (V : D.T → F) (P : MvPolynomial ι ℤ) : weightTarget D.x V (bind₁ D.φ P) =
    weightTarget D.t (D.filtration V) P := by
  rw [weightTarget_bind, show (fun a => aeval D.x (D.φ a)) = D.t from funext D.aeval_phi_eq_t]
  rfl

theorem aeval_eq_base_pow_mul {m : ℕ} {P : MvPolynomial ι ℤ} (hP : P.IsHomogeneous m) :
    aeval D.y P = D.y D.b₀ ^ m * aeval D.t P := by
  have h := aeval_smul_of_is_homogeneous6 hP (D.y D.b₀) D.t
  rw [D.base_smul_t_eq_y] at h
  exact h

theorem weightTarget_eq_base_pow_mul (V : D.T → F) {m : ℕ} {P : MvPolynomial ι ℤ} (hP : P.IsHomogeneous m) :
    weightTarget D.y (D.v V) P = D.y D.b₀ ^ m * weightTarget D.t (D.filtration V) P := by
  have h := weightTarget_smul_homogeneous hP (D.y D.b₀) D.t (D.filtration V)
  rw [D.base_smul_t_eq_y] at h
  exact h

theorem numerator_denominator_homogeneous (hp : ∀ j k, (D.p j k).IsHomogeneous (D.e j))
    (hf : ∀ i, (D.f i).1.IsHomogeneous (D.n i) ∧ (D.f i).2.IsHomogeneous (D.n i)) (c : QuotientIndex ι κ μ ν) :
    (D.numerator5 c).IsHomogeneous (D.indexWeight c) ∧ (D.den c).IsHomogeneous (D.indexWeight c) := by
  rcases c with ⟨a, b⟩ | ⟨⟨j, k⟩, b⟩ | i
  · exact ⟨isHomogeneous_X ℤ a, isHomogeneous_X ℤ b⟩
  · have h := (isHomogeneous_X ℤ b).pow (D.e j)
    rw [one_mul] at h
    exact ⟨hp j k, h⟩
  · exact hf i

theorem num_den_bounded {g : ℕ} (hg : 1 ≤ g) (hp : ∀ j k, (D.p j k).IsHomogeneous (D.e j) ∧ Bounded2 g (D.p j k))
    (hf : ∀ i, Bounded2 g (D.f i).1 ∧ Bounded2 g (D.f i).2) (c : QuotientIndex ι κ μ ν) (hc : D.numerator5 c ≠ 0) :
    Bounded2 g (D.numerator5 c) ∧ Bounded2 g (D.den c) := by
  rcases c with ⟨a, b⟩ | ⟨⟨j, k⟩, b⟩ | i
  · exact ⟨bounded_X a hg, bounded_X b hg⟩
  · refine ⟨(hp j k).2, bounded_X_pow b ?_⟩
    have h := (hp j k).1.totalDegree hc
    rw [← h]
    exact (hp j k).2.1
  · exact hf i

theorem num_ne_zero2 (l : D.T) : D.numerator5 l.1 ≠ 0 := fun h => l.2.1 (by rw [h, map_zero])

theorem bounded_relation {g : ℕ} (hg : 1 ≤ g) (hp : ∀ j k, (D.p j k).IsHomogeneous (D.e j) ∧ Bounded2 g (D.p j k))
    (hf : ∀ i, Bounded2 g (D.f i).1 ∧ Bounded2 g (D.f i).2) (l : D.T) : Bounded2 (g + 1) (D.rel l) :=
  have h := D.num_den_bounded hg hp hf l.1 (D.num_ne_zero2 l)
  bounded_X_mul_sub (bounded_bind_zero_or_X h.1 D.φ D.phi_eq_zero_or_X) (bounded_bind_zero_or_X h.2 D.φ D.phi_eq_zero_or_X) l

theorem aeval_relation_eq_zero2 (hom : ∀ c, (D.numerator5 c).IsHomogeneous (D.indexWeight c) ∧
    (D.den c).IsHomogeneous (D.indexWeight c)) (l : D.T) :
    aeval D.x (D.rel l) = 0 := by
  obtain ⟨hN, hD⟩ := hom l.1
  unfold rel
  rw [map_sub, map_mul, aeval_X, D.aeval_bind_phi, D.aeval_bind_phi]
  have h : D.y D.b₀ ^ D.indexWeight l.1 * (D.x l * aeval D.t (D.den l.1) - aeval D.t (D.numerator5 l.1)) = 0 := by
    have hx := D.x_mul_den_eq_num l
    rw [D.aeval_eq_base_pow_mul hD, D.aeval_eq_base_pow_mul hN] at hx
    linear_combination hx
  exact (mul_eq_zero.mp h).resolve_left (pow_ne_zero _ D.hb₀)

theorem tangent_coordinate_eq_quotient_derivative (hom : ∀ c, (D.numerator5 c).IsHomogeneous (D.indexWeight c) ∧
    (D.den c).IsHomogeneous (D.indexWeight c)) {g : ℕ}
    (V : D.T → F) (hV : TangentToBoundedRelations g D.x V) (hrel : ∀ l, Bounded2 g (D.rel l)) (l : D.T) :
    V l = (weightTarget D.y (D.v V) (D.numerator5 l.1) * aeval D.y (D.den l.1) -
      aeval D.y (D.numerator5 l.1) * weightTarget D.y (D.v V) (D.den l.1)) / aeval D.y (D.den l.1) ^ 2 := by
  obtain ⟨hN, hD⟩ := hom l.1
  have h0 := hV _ (hrel l) (D.aeval_relation_eq_zero2 hom l)
  unfold rel at h0
  rw [weightTarget_sub, weight_target_mul, weight_target_X, aeval_X, D.aeval_bind_phi, D.weightTarget_bind_phi,
      D.weightTarget_bind_phi] at h0
  have h1 : V l * aeval D.y (D.den l.1) + D.x l * weightTarget D.y (D.v V) (D.den l.1) -
      weightTarget D.y (D.v V) (D.numerator5 l.1) = 0 := by
    rw [D.aeval_eq_base_pow_mul hD, D.weightTarget_eq_base_pow_mul V hD, D.weightTarget_eq_base_pow_mul V hN]
    linear_combination D.y D.b₀ ^ D.indexWeight l.1 * h0
  rw [eq_div_iff (pow_ne_zero 2 l.2.2)]
  linear_combination aeval D.y (D.den l.1) * h1 - weightTarget D.y (D.v V) (D.den l.1) * D.x_mul_den_eq_num l

theorem lift_annihilates_homogeneous_relation {g : ℕ} (V : D.T → F) (hV : TangentToBoundedRelations g D.x V)
    {r : MvPolynomial ι ℤ} {m : ℕ}
    (hr : r.IsHomogeneous m) (hb : Bounded2 g r) (h0 : aeval D.y r = 0) : weightTarget D.y (D.v V) r = 0 := by
  have h1 : aeval D.x (bind₁ D.φ r) = 0 := by
    rw [D.aeval_bind_phi]
    have h := D.aeval_eq_base_pow_mul hr
    rw [h0] at h
    exact (mul_eq_zero.mp h.symm).resolve_left (pow_ne_zero _ D.hb₀)
  have h2 := hV _ (bounded_bind_zero_or_X hb D.φ D.phi_eq_zero_or_X) h1
  rw [D.weightTarget_bind_phi] at h2
  rw [D.weightTarget_eq_base_pow_mul V hr, h2, mul_zero]

end Fin

end Data2

end ArithmeticCore.TangentBounds.ProjectiveTangentHeight
