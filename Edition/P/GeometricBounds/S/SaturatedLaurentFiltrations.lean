/- Reading edition
Defines standard saturated filtrations of Laurent series with g gaps, their coefficient
rings, scalings, admissibility, a determinant invariant, and order preserving
automorphisms that scale the n-th coefficient by μⁿ.
-/

import Mathlib

noncomputable section

open scoped LaurentSeries

namespace ArithmeticCore.MilnorWood2.Genus2

structure SaturatedFiltration (R : Type) [CommRing R] (g : ℕ) where
  order_nonpos_and_gap_encard_eq : Finset ℕ
  f : ℕ → R⸨X⸩

namespace SaturatedFiltration
variable {R R' : Type} [CommRing R] [CommRing R'] {g : ℕ} (C : SaturatedFiltration R g)

def c (j : ℕ) (w : ℤ) : R := (C.f j).coeff (w - j)

def ring : Subalgebra R R⸨X⸩ := Algebra.adjoin R (Set.range C.f)

structure IsStandard : Prop where
  card : C.order_nonpos_and_gap_encard_eq.card = g
  range : ∀ i ∈ C.order_nonpos_and_gap_encard_eq, 1 ≤ i ∧ i < 2 * g
  one : C.f 0 = 1
  zero : ∀ j ∈ C.order_nonpos_and_gap_encard_eq, C.f j = 0
  coeffSingle : ∀ j ∉ C.order_nonpos_and_gap_encard_eq, ∀ i ∉ C.order_nonpos_and_gap_encard_eq, (C.f j).coeff (-(i : ℤ)) = if i = j then 1 else 0
  mul : ∀ i j, C.f i * C.f j ∈ Submodule.span R (Set.range C.f)

def map (ρ : R →+* R') : SaturatedFiltration R' g := ⟨C.order_nonpos_and_gap_encard_eq, fun j => (C.f j).map ρ⟩

def IsWeightedScaling (μ : Rˣ) (C' : SaturatedFiltration R g) : Prop := C'.order_nonpos_and_gap_encard_eq = C.order_nonpos_and_gap_encard_eq ∧ ∀ j w, C'.c j w = (μ ^ w : Rˣ) * C.c j w

def IsAdmissibleZeta : Prop := ∀ j, ∀ w < 0, C.c j w = 0

def top : ℕ := C.order_nonpos_and_gap_encard_eq.sup id

def MatchedGenerated : Prop := C.f (2 * g) = HahnSeries.single (-(2 * g : ℕ) : ℤ) 1 ∧
  ∀ h < 2 * g, h ∉ C.order_nonpos_and_gap_encard_eq → (C.f (C.top + 2 * g - h)).coeff (-(C.top : ℤ)) = 0

def partner_orientation_spec (i : ℕ) (y : R⸨X⸩) : R := y.coeff (-(i : ℤ)) - ∑ᶠ l : ℕ, y.coeff (-(l : ℤ)) * (C.f l).coeff (-(i : ℤ))

def base_scale_input : R := (Matrix.of fun h h' : {h : Fin (2 * g) // h.1 ∉ C.order_nonpos_and_gap_encard_eq} => C.partner_orientation_spec C.top (HahnSeries.single
  (2 * g + 1 : ℤ) 1 * C.f h'.1 * LaurentSeries.derivative R (C.f (C.top + 2 * g - h.1)))).det

end SaturatedFiltration

variable {R : Type} [CommRing R] {g : ℕ}

def IsMonicPole (k : ℕ) (y : R⸨X⸩) : Prop := y.coeff (-(k : ℤ)) = 1 ∧ ∀ n < -(k : ℤ), y.coeff n = 0

def IsLeadingScaledAuto (μ : Rˣ) (Φ : R⸨X⸩ ≃ₐ[R] R⸨X⸩) : Prop := ∀ (n : ℤ) (y : R⸨X⸩), (∀ m < n, y.coeff m = 0) →
  (∀ m < n, (Φ y).coeff m = 0) ∧ (Φ y).coeff n = (μ ^ n : Rˣ) * y.coeff n

def SaturatedFiltration.EquivariantBasisChanges (C C' : SaturatedFiltration R g) (μ : Rˣ) (Φ : R⸨X⸩ ≃ₐ[R] R⸨X⸩) : Prop :=
  IsLeadingScaledAuto μ Φ ∧ C.ring.map (Φ : R⸨X⸩ →ₐ[R] R⸨X⸩) = C'.ring

def SaturatedFiltration.errorSubspace (C : SaturatedFiltration R g) : Prop := ∃ T : R⸨X⸩, IsMonicPole 1 T ∧ ∀ j ≥ 2 * g, T ^ j ∈ C.ring

def coordinateBox (g : ℕ) : Finset (ℕ × ℤ) := Finset.range (4 * g + 2) ×ˢ Finset.Icc (-(2 * g : ℤ)) ((4 * g + 2) ^ 2)

def scalingBox (g : ℕ) : Finset (ℕ × ℤ) := Finset.Icc (2 * g) (4 * g + 1) ×ˢ Finset.Icc (1 : ℤ) ((4 * g + 2) ^ 2)

end ArithmeticCore.MilnorWood2.Genus2
