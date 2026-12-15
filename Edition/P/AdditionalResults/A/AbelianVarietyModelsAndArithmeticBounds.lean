/- Reading edition
Defines projective coordinates, good reduction and period lattices for abelian varieties,
together with specifications for arithmetic bounds and computable enumeration.
-/

import Mathlib

namespace AbelianSetting2

open CategoryTheory AlgebraicGeometry MonObj NumberField IsDedekindDomain IntermediateField Height
    Module Matrix

abbrev Algebraic2 := AlgebraicClosure ℚ

abbrev Ground2 := IntermediateField ℚ Algebraic2

structure AbelianVariety2 (K : Type) [Field K] extends Grp (Over (Spec (.of K))) where
  proper : IsProper X.hom
  integral : GeometricallyIntegral X.hom

variable {K : Ground2} {R S : Type} [CommRing R] [CommRing S] {g h m n : ℕ}

noncomputable abbrev specMap2 (i : R →+* S) : Spec (.of S) ⟶ Spec (.of R) :=
  Spec.map (CommRingCat.ofHom i)

open Classical in
noncomputable def value2 {Y : Scheme} (P : Spec (.of R) ⟶ Y) (U : Y.Opens) (s : Γ(Y, U)) : R :=
  if h : ⊤ ≤ P ⁻¹ᵁ U then (Scheme.ΓSpecIso (.of R)).hom (P.appLE U ⊤ h s) else 0

namespace AbelianVariety2

abbrev RationalPoint2 {F : Type} [Field F] (A : AbelianVariety2 F) (i : F →+* R) : Type :=
  Over.mk (specMap2 i) ⟶ A.X

variable (A : AbelianVariety2 K)

noncomputable def dimension7 : ℕ := ((topologicalKrullDim A.X.left).unbotD 0).toNat

def HasGoodReductionAt7 [NumberField K] (w : HeightOneSpectrum (𝓞 K)) : Prop :=
  ∃ G : Grp (Over _), IsProper G.X.hom ∧ Smooth G.X.hom ∧ GeometricallyConnected G.X.hom ∧
    Nonempty (A.toGrp ≅
      (Over.pullback (specMap2 (w.valuation K).valuationSubring.subtype)).mapGrp.obj G)

def InertiaFixesPrimeToResidueTorsion (w : HeightOneSpectrum (𝓞 K)) : Prop :=
  ∀ (p : ℕ) [Fact p.Prime] (e : Algebraic2 →+* PadicAlgCl p)
  (s : Algebraic2 ≃ₐ[K] Algebraic2) (n : ℕ) (P : A.RationalPoint2 (algebraMap K Algebraic2)),
  (∀ z : 𝓞 K, z ∈ w.asIdeal ↔ ‖e (z : K)‖ < 1) → (∀ z, ‖e z‖ ≤ 1 → ‖e (s z - z)‖ < 1) →
    (n : 𝓞 K) ∉ w.asIdeal →
    P ^ n = 1 → specMap2 (s : Algebraic2 →+* Algebraic2) ≫ P.left = P.left

def HasGoodReductionAwayFrom [NumberField K] (b : ℕ) (δ : 𝓞 K) : Prop :=
  A.dimension7 ≤ b ∧ ∀ w, δ ∉ w.asIdeal → A.HasGoodReductionAt7 w

structure importedCharts (m : ℕ) where
  domain : Fin m → A.X.left.Opens
  ratio : ∀ j, Fin m → Γ(A.X.left, domain j)
  affine : ∀ j, IsAffineOpen (domain j)
  cover : ⨆ j, domain j = ⊤
  ratio_self2 : ∀ j, ratio j j = 1
  inf_eq : ∀ i j, domain j ⊓ domain i = A.X.left.basicOpen (ratio j i)
  ratio_mul : ∀ (R : Type) [CommRing R] (P : Spec (.of R) ⟶ A.X.left) i j k, ⊤ ≤ P ⁻¹ᵁ domain i →
    ⊤ ≤ P ⁻¹ᵁ domain j →
    value2 P _ (ratio j k) = value2 P _ (ratio j i) * value2 P _ (ratio i k)
  generate : ∀ j s, ∃ p : MvPolynomial (Fin m) K,
    ∀ (R : Type) [CommRing R] (e : K →+* R) (P : A.RationalPoint2 e),
    ⊤ ≤ P.left ⁻¹ᵁ domain j → value2 P.left (domain j) s = p.eval₂ e fun i =>
      value2 P.left _ (ratio j i)

def importedCharts.RepresentsPoint {A : AbelianVariety2 K} (c : A.importedCharts m)
    (P : A.RationalPoint2 (algebraMap K Algebraic2))
    (y : Fin m → Algebraic2) : Prop :=
  ∃ j, ⊤ ≤ P.left ⁻¹ᵁ c.domain j ∧ IsUnit (y j) ∧ ∀ i, y i = y j * value2 P.left _ (c.ratio j i)

def IsChartedLocus (o : Fin m → Algebraic2) (Z : Set (Fin m → Algebraic2)) : Prop :=
  ∃ c : A.importedCharts m, c.RepresentsPoint 1 o ∧ ∀ y, (∃ P, c.RepresentsPoint P y) ↔ y ≠ 0 ∧ y ∈ Z

def PeriodLatticeRealization2 (σ : K →+* ℂ) (Λ : AddSubgroup (Fin A.dimension7 → ℂ)) : Prop :=
  ∃ (u : _ →+ Additive (A.RationalPoint2 σ)) (U : _) (t : Fin A.dimension7 → Γ(A.X.left, U)), u.ker = Λ ∧
    Function.Surjective u ∧
    (∀ V s, IsOpen {z | ⊤ ≤ (u z).toMul.left ⁻¹ᵁ V} ∧
      DifferentiableOn ℂ (fun z => value2 (u z).toMul.left V s) {z | ⊤ ≤ (u z).toMul.left ⁻¹ᵁ V}) ∧
    ⊤ ≤ (u 0).toMul.left ⁻¹ᵁ U ∧ HasFDerivAt (fun z i => value2 (u z).toMul.left U (t i))
      (ContinuousLinearMap.id ℂ _) 0

end AbelianVariety2

def sourceSiegel (g : ℕ) : Type := {Ω : Matrix (Fin g) (Fin g) ℂ // Ω.IsSymm ∧ (Ω.map Complex.im).PosDef}

def periodLattice3 (Ω : sourceSiegel g) : Set (Fin g → ℂ) :=
  .range fun n : Fin g ⊕ Fin g → ℤ => fromCols Ω.1 1 *ᵥ fun j => (n j : ℂ)

def IsPeriodRetract2 (Λ : AddSubgroup (Fin g → ℂ)) (Ω : sourceSiegel h) : Prop := ∃ (N : Matrix (Fin h) (Fin g) ℂ)
  (Q : Matrix (Fin g) (Fin h) ℂ), Q * N = 1 ∧ (∀ z ∈ Λ, N *ᵥ z ∈ periodLattice3 Ω) ∧ ∀ z ∈ periodLattice3 Ω,
    Q *ᵥ z ∈ Λ

def IsPeriodLatticeUpTo2 (Λ : AddSubgroup (Fin g → ℂ)) (Ω : sourceSiegel g) (k : ℕ) : Prop :=
  ∃ N : Matrix (Fin g) (Fin g) ℂ, N.det ≠ 0 ∧
  (∀ z, N *ᵥ z ∈ Λ → z ∈ periodLattice3 Ω) ∧ ∀ z ∈ periodLattice3 Ω, k • N *ᵥ z ∈ Λ

noncomputable def thetaConstantsLevelEight (Ω : sourceSiegel g) (c : (Fin g → Fin 8) × (Fin g → Fin 8)) : ℂ :=
  ∑' n : Fin g → ℤ, Complex.exp (Real.pi * Complex.I * ((fun i => n i + ((c.1 i : ℕ) : ℂ) / 8) ⬝ᵥ
    (Ω.1 *ᵥ (fun i => n i + ((c.1 i : ℕ) : ℂ) / 8) + fun i => ((c.2 i : ℕ) : ℂ) / 4)))

def HasAlgebraicThetaConstants (Ω : sourceSiegel g) (D : ℕ) (H : ℝ) : Prop :=
  ∃ (L : Ground2) (_ : NumberField L) (i : L →+* ℂ) (y : _ → L)
  (κ : ℂ), thetaConstantsLevelEight Ω = κ • (i ∘ y) ∧ finrank ℚ L ≤ D ∧ logHeight y ≤ H

def ThetaHeightBound3 (c : ℕ × ℕ × ℕ → ℕ) : Prop :=
  ∀ (K : Ground2) [NumberField K] (A : AbelianVariety2 K) (S : Finset _) σ Λ k,
  (∀ w ∉ S, A.HasGoodReductionAt7 w) → A.PeriodLatticeRealization2 σ Λ → k ≠ 0 → let D := c (A.dimension7, finrank ℚ K, k)
    let H := D * (∑ w ∈ S, Real.log (Ideal.absNorm w.asIdeal) + Real.log |(discr K : ℝ)| + 1)
    (∃ Ω : sourceSiegel (8 * A.dimension7), IsPeriodRetract2 Λ Ω ∧ HasAlgebraicThetaConstants Ω D H) ∧ ∀ Ω, IsPeriodLatticeUpTo2 Λ Ω k →
      HasAlgebraicThetaConstants Ω D H

def TorsionCountBound2 (t : ℕ → ℕ → ℕ) : Prop :=
  ∀ (g d : ℕ) (F : Type) [Field F] [NumberField F] (A : AbelianVariety2 F),
  topologicalKrullDim A.X.left ≤ g → finrank ℚ F ≤ d →
    {P : A.RationalPoint2 (RingHom.id F) | IsOfFinOrder P}.encard ≤ t g d

def Count2 (H : ℕ → ℕ → ℕ) : Prop :=
  ∀ b n (K : Ground2) [NumberField K], finrank ℚ K ≤ min b n → (discr K).natAbs ≤ n →
  ∃ l : List (AbelianVariety2 K), l.length ≤ H b n ∧
    ∀ A : AbelianVariety2 K, A.HasGoodReductionAwayFrom b n.factorial → ∃ B ∈ l, Nonempty (A.toGrp ≅ B.toGrp)

abbrev EquationEncoding2 (X : Type) := List X × List (List (X × List ℕ))

def EncodesVariety {X : Type} (v : X → Algebraic2) (x : EquationEncoding2 X) (A : AbelianVariety2 K) : Prop :=
  A.IsChartedLocus (x.1.map v).get
  {y | ∀ Q ∈ x.2, (Q.map fun t => v t.1 * (t.2.map ((List.ofFn y).getD · 0)).prod).sum = 0}

def IsMultiplicationTable (β : Basis (Fin n) ℚ K) (T : Fin n → Matrix (Fin n) (Fin n) ℤ) : Prop :=
  ∀ i j, β i * β j = ∑ k, T i k j • β k

abbrev EnumerationProcedure :=
  ∀ {n}, (Fin n → Matrix (Fin n) (Fin n) ℤ) → (Fin n → ℚ) → ℕ → Finset (EquationEncoding2 (Fin n → ℚ))

def IsComputableEnumeration (Φ : EnumerationProcedure) : Prop :=
  ∃ F : (ℕ × List (List (List ℤ))) × List ℚ × ℕ → List (EquationEncoding2 (List ℚ)),
  Computable F ∧ ∀ n T δ b x, x ∈ F ((n, .ofFn fun i => .ofFn fun j => .ofFn (T i j)), .ofFn δ, b) ↔
    ∃ y ∈ Φ (n := n) T δ b, (y.1.map .ofFn, y.2.map (·.map (Prod.map .ofFn id))) = x

def EnumerationSpecification (Φ : EnumerationProcedure) (Q : ∀ {X : Type}, (X → Prop) → Prop) : Prop :=
  ∀ (K : Ground2) [NumberField K] n (β : Basis (Fin n) ℚ K) T (δ : 𝓞 K) b, IsMultiplicationTable β T → δ ≠ 0 →
    (∀ x ∈ Φ T (β.equivFun δ) b, ∃ A : AbelianVariety2 K, A.HasGoodReductionAwayFrom b δ ∧
      EncodesVariety (β.equivFun.symm ·) x A) ∧
      ∀ A : AbelianVariety2 K, A.HasGoodReductionAwayFrom b δ → Q fun x => x ∈ Φ T (β.equivFun δ) b ∧
        EncodesVariety (β.equivFun.symm ·) x A

def GroundFieldProperties (K : Ground2) : Prop := (∃ n β T, IsMultiplicationTable (K := K) (n := n) β T) ∧
  ∀ S : Finset (HeightOneSpectrum (𝓞 K)), ∃ δ ≠ 0, ∀ w, w ∈ S ↔ δ ∈ w.asIdeal

def AbelianVarietyProperties [NumberField K] (A : AbelianVariety2 K) : Prop :=
  topologicalKrullDim A.X.left = A.dimension7 ∧
  (∀ w, A.HasGoodReductionAt7 w ↔ A.InertiaFixesPrimeToResidueTorsion w) ∧ {w | ¬ A.HasGoodReductionAt7 w}.Finite ∧ (∀ σ, ∃ Λ, A.PeriodLatticeRealization2 σ Λ) ∧
    ∀ B : AbelianVariety2 K, (∀ m o (Z : Set (Fin m → _)), A.IsChartedLocus o Z →
      (B.IsChartedLocus o Z ↔ Nonempty (A.toGrp ≅ B.toGrp))) ∧
      ∀ b δ, (A.toGrp ≅ B.toGrp) → A.HasGoodReductionAwayFrom b δ → B.HasGoodReductionAwayFrom b δ

def AdmissibleIndexWords (g : ℕ) (P : ∀ {K : Ground2} [NumberField K], AbelianVariety2 K → Prop) : Prop :=
  ∃ (K : Ground2) (_ : NumberField K) (A : AbelianVariety2 K), A.dimension7 = g ∧ P A

def StructuralFacts : Prop :=
  (∀ (K : Ground2) [NumberField K], GroundFieldProperties K ∧ ∀ A : AbelianVariety2 K, AbelianVarietyProperties A) ∧
  (∀ (F : Type) [Field F] (A : AbelianVariety2 F), ∃ g : ℕ, topologicalKrullDim A.X.left = g) ∧
  ∀ g, (∀ Ω : sourceSiegel g, thetaConstantsLevelEight Ω ≠ 0) ∧ (AdmissibleIndexWords g fun A => ∃ σ Λ Ω, A.PeriodLatticeRealization2 σ Λ ∧
    IsPeriodLatticeUpTo2 Λ Ω 1) ∧
    (AdmissibleIndexWords (g + 1) fun A => ∃ w, ¬ A.HasGoodReductionAt7 w) ∧
      ∀ n : ℕ, n ≠ 0 → AdmissibleIndexWords g fun A => {P : A.RationalPoint2 (RingHom.id _) | P ^ n = 1}.encard =
        (n ^ (2 * g) : ℕ)

end AbelianSetting2
