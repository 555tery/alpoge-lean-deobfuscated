/- Reading edition
Defines polarization forms, intertwining conditions and uniformization data for abelian
varieties over number fields, then states Galois representation, isogeny, polarization
compatibility and bounded finiteness hypotheses with computable bounds.
-/

import P.Periods.C.ComputableGoodReductionFiniteness

namespace PeriodLatticeRealization

open Matrix AbelianVarietyGalois NumberField CategoryTheory AlgebraicGeometry

abbrev ProfiniteIntegers2 : Type := ∀ N : ℕ+, ZMod N

abbrev symplecticIndex (g : ℕ) : Type := Fin g ⊕ Fin g

section
variable {κ : Type} [Fintype κ] [DecidableEq κ] {G : Type} [Group G]

structure IsPolarizationForm (j : Matrix κ κ ℝ) (E : Matrix κ κ ℤ) (k : ℕ) : Prop where
  alternating : Eᵀ = -E
  positive : (jᵀ * E.map ((↑) : ℤ → ℝ)).PosDef
  exponent : ∃ E' : Matrix κ κ ℤ, E' * E = k • 1

def HasTraceDuality (j : Matrix κ κ ℝ) (d : ℕ) : Prop :=
  ∀ φ : endomorphismRing j →+ ℤ, ∃ b : endomorphismRing j, ∀ a : endomorphismRing j, (a * b : Matrix κ κ ℤ).trace = d * φ a

def IntertwinesComplex (j j' : Matrix κ κ ℝ) (a : Matrix κ κ ℤ) : Prop := a.map (↑) * j = j' * a.map (↑)

def IntertwinesGalois (r r' : Matrix κ κ ProfiniteIntegers2) (a a' : Matrix κ κ ℤ) : Prop := r' * a.map (↑) = a'.map (↑) * r

def ScalesPolarization (r : Matrix κ κ ProfiniteIntegers2) (c : ProfiniteIntegers2) (E E' : Matrix κ κ ℤ) : Prop :=
  rᵀ * E'.map (↑) * r = c • E.map (↑)

def GaloisPreservesPolarizations (j : Matrix κ κ ℝ) (ρ : G →* Matrix κ κ ProfiniteIntegers2) (χ : G →* ProfiniteIntegers2) (E : Matrix κ κ ℤ) : Prop :=
  (∀ s, ∃ E' : Matrix κ κ ℤ, E'ᵀ = -E' ∧ (jᵀ * E'.map ((↑) : ℤ → ℝ)).PosDef ∧ ScalesPolarization (ρ s) (χ s) E E') ∧
    ∀ s, (ρ s).map (· 16) = 1 → χ s 16 = 1 → ScalesPolarization (ρ s) (χ s) E E

end

def IsCyclotomicCharacter {K : ComplexSubfield} (χ : absoluteGaloisGroup K →* ProfiniteIntegers2) : Prop :=
  ∀ (s : absoluteGaloisGroup K) (N : ℕ+) (ζ : AlgNumbers), ζ ^ (N : ℕ) = 1 → s.1 ζ = ζ ^ (χ s N).val

structure UniformizationData {K : ComplexSubfield} (A : AbelianVariety3 K) (e : AlgNumbers →+* ℂ) (g : ℕ) where
  chart2 : A.X.left.Opens
  parameter : Fin g → Γ(A.X.left, chart2)
  exp : (Fin g → ℂ) →+ CoordinateFamily A (e.comp (algebraMap K AlgNumbers))
  period : Matrix (Fin g) (symplecticIndex g) ℂ
  complex : Matrix (symplecticIndex g) (symplecticIndex g) ℝ
  torsion : (symplecticIndex g → ℚ) →+ GeometricPoint2 A
  law : absoluteGaloisGroup K →* Matrix (symplecticIndex g) (symplecticIndex g) ProfiniteIntegers2
  dim_eq : dim A = g
  uniformization2 : IsNormalizedExponential parameter exp
  periodLattice4 : IsComplexStructure period complex
  kernel : ∀ z, exp z = 0 ↔ ∃ m : symplecticIndex g → ℤ, z = period *ᵥ fun i => (m i : ℂ)
  map_torsion : ∀ q, CoordinateFamily.map A e rfl (torsion q) = exp (period *ᵥ fun i => (q i : ℂ))
  torsionSmulIff : ∀ (s : absoluteGaloisGroup K) (N : ℕ+) (m m' : symplecticIndex g → ℤ),
    s • torsion (fun i => m i / N) = torsion (fun i => m' i / N) ↔
      (law s).map (· N) *ᵥ (fun i => (m i : ZMod N)) = fun i => (m' i : ZMod N)

def AdelicRepresentationExists : Prop := ∀ (K : ComplexSubfield) [NumberField K], (∃ χ : absoluteGaloisGroup K →* ProfiniteIntegers2, IsCyclotomicCharacter χ) ∧
  ∀ (A : AbelianVariety3 K) (e : AlgNumbers →+* ℂ), Nonempty (UniformizationData A e (dim A)) ∧ ∀ g (F : UniformizationData A e g) (N : ℕ+),
    ∃ Z : Finset AlgNumbers, ∀ s : absoluteGaloisGroup K, (∀ z ∈ Z, s.1 z = z) → (F.law s).map (· N) = 1

def TateIsogenyStatement : Prop := ∀ (K : ComplexSubfield) [NumberField K] (A B : AbelianVariety3 K) (e : AlgNumbers →+* ℂ) (g : ℕ) (F : UniformizationData A e g)
  (F' : UniformizationData B e g) (a : Matrix (symplecticIndex g) (symplecticIndex g) ℤ), IntertwinesComplex F.complex F'.complex a →
    (∀ s, ∃ a', IntertwinesComplex F.complex F'.complex a' ∧ IntertwinesGalois (F.law s) (F'.law s) a a') ∧
      (IsUnit a → (∀ s, IntertwinesGalois (F.law s) (F'.law s) a a) → ∃ (f : A.X ≅ B.X) (φ : GeometricPoint2 A →+ GeometricPoint2 B),
        (∀ P, (φ P).hom = P.hom ≫ f.hom) ∧ ∀ q, φ (F.torsion q) = F'.torsion (a.map (↑) *ᵥ q))

def PolarizationGaloisCompatible : Prop := ∀ (K : ComplexSubfield) [NumberField K] (A : AbelianVariety3 K) (e : AlgNumbers →+* ℂ) (g : ℕ) (F : UniformizationData A e g) χ,
  IsCyclotomicCharacter χ → ∀ E k, IsPolarizationForm F.complex E k → GaloisPreservesPolarizations F.complex F.law χ E

def AveragedPolarizationBound : Prop := ∃ H : ℕ → ℕ, Computable H ∧ ∀ (κ G : Type) [Fintype κ] [DecidableEq κ] [Group G]
  [Fintype G] (j : Matrix κ κ ℝ) (α : G →* RingAut (endomorphismRing j)) (E : G → Matrix κ κ ℤ) (t : ℕ), Fintype.card κ ≤ t →
  Fintype.card G ≤ t → HasTraceDuality j t.factorial → (∀ s, IsPolarizationForm j (E s) t.factorial) →
  (∀ s a, (α s a : Matrix κ κ ℤ).trace = (a : Matrix κ κ ℤ).trace) →
  (∀ γ s u (a b : endomorphismRing j), E u * b = (a : Matrix κ κ ℤ)ᵀ * E s →
    E (γ * u) * α γ b = (α γ a : Matrix κ κ ℤ)ᵀ * E (γ * s)) →
  ∃ (r : ℕ) (y : Fin r → endomorphismRing j),
    IsPolarizationForm j (∑ k, ∑ s, (α s (y k) : Matrix κ κ ℤ)ᵀ * E s * α s (y k)) (H t).factorial

def InvariantPolarizationBound : Prop := ∃ H : ℕ → ℕ, Computable H ∧ ∀ (κ G : Type) [Fintype κ] [DecidableEq κ] [Group G]
  (j : Matrix κ κ ℝ) (ρ : G →* Matrix κ κ ProfiniteIntegers2) (χ : G →* ProfiniteIntegers2) (E : Matrix κ κ ℤ) (t : ℕ),
  Fintype.card κ ≤ t → HasTraceDuality j t.factorial → IsPolarizationForm j E t.factorial → GaloisPreservesPolarizations j ρ χ E →
  (∀ s a, IntertwinesComplex j j a → ∃ a', IntertwinesComplex j j a' ∧ IntertwinesGalois (ρ s) (ρ s) a a') →
  ∃ E', IsPolarizationForm j E' (H t).factorial ∧ ∀ s, ScalesPolarization (ρ s) (χ s) E' E'

def BoundedRamifiedRepresentations : Prop := ∃ B : ℕ → ℕ, Computable B ∧ ∀ (n : ℕ) (K : ComplexSubfield) [NumberField K] (G : Type) [Monoid G]
  [Fintype G], Module.finrank ℚ K ≤ n ∧ (discr K).natAbs ≤ n → Fintype.card G ≤ n →
  ∃ S : Finset (absoluteGaloisGroup K →* G), S.card ≤ B n ∧ ∀ ρ : absoluteGaloisGroup K →* G,
    (∃ Z : Finset AlgNumbers, ∀ s : absoluteGaloisGroup K, (∀ z ∈ Z, s.1 z = z) → ρ s = 1) →
    (∀ (w : FinitePlace6 K) (E : CoordinateRankEmbedding w) (s : absoluteGaloisGroup K), n < E.p → ActsByResiduePower E.e 1 s.1 → ρ s = 1) → ρ ∈ S

end PeriodLatticeRealization
