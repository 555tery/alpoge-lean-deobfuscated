/- Reading edition
Relates period matrices of uniformized abelian varieties to integral alternating
polarization forms, shows doubling-compatible holomorphic maps are linear near zero, and
gives a computable criterion recognizing tables of theta values.
-/

import P.Periods.A.AnalyticThetaConjugationAndDescent
import P.Periods.T.ThetaReductionAndInertiaTorsion
import P.Periods.B.BoundedPeriodEncodingEnumeration

section

open ArithBounds.IsArithmeticSubgroup ArithBounds.CoordinateBoundParameters
namespace Reduction24

open Matrix NumberField MvPolynomial

def RealizesTorsionThetaValues (ζ : AlgebraicClosureRat) {g N M s : ℕ} (w : BoundedCoordinatePair (Fin g) s → BoundedCoordinatePair (Fin g) N → AlgebraicClosureRat) :
    Prop := ∃ (e : AlgebraicClosureRat →+* ℂ) (Ω : _) (κ : ℂ),
  e ζ = expPiI (1 / M ^ 2) ∧ IsPeriodMatrix Ω ∧ κ ≠ 0 ∧ ∀ l b,
    thetaCoordinate2 N Ω (scaledLatticePoint M (integerRepresentatives l)) b = κ * e (w l b)

namespace ThetaCertificate2

variable {g k m m' : ℕ} (c : ThetaCertificate2 g k m) (c' : ThetaCertificate2 g k m')

structure TableCompatibility3 (ζ : AlgebraicClosureRat) (q R : ℕ) : Prop where
  dvd : q * q * R.factorial ∣ k
  exponent : ∀ a, (∃ t, integerRepresentatives a = q • t) → a ∈ c.classes
  table : RealizesTorsionThetaValues ζ (M := certificateDenominator g k) c.table

def RelationWitness2 (q d : ℕ) (S : Set (TableIndex g k × TableIndex g k)) : Prop :=
  (∀ l, (∃ t, integerRepresentatives l = q • t) → ∃ l', (l, l') ∈ S) ∧ ∃ G : Fin m' → (Fin d → Fin m) → AlgebraicClosureRat,
    (∃ i, ∑ μ, G i μ * ∏ t, c.origin (μ t) ≠ 0) ∧ ∀ p ∈ S, ∀ i j,
      (∑ μ, G i μ * ∏ t, c.value (μ t) p.1) * c'.value j p.2 = (∑ μ, G j μ * ∏ t,
        c.value (μ t) p.1) * c'.value i p.2

def AffineCompatible (s : RingAut AlgebraicClosureRat) (l l' : TableIndex g k) : Prop :=
  ∀ i j, s (c.value i l) * c.value j l' = s (c.value j l) * c.value i l'

structure IsCorrespondence (K : AlgebraicIntermediateField2) (q d : ℕ) (S : Set (TableIndex g k × TableIndex g k)) :
    Prop where
  zero : ∃ p ∈ S, integerRepresentatives p.1 = 0 ∧ integerRepresentatives p.2 = 0
  double : ∀ p ∈ S, ∃ p' ∈ S,
    (∃ t, integerRepresentatives p'.1 = 2 • (integerRepresentatives p.1 + (8 * k * certificateDenominator g k) • t)) ∧
    ∃ t, integerRepresentatives p'.2 = 2 • (integerRepresentatives p.2 + (8 * k * certificateDenominator g k) • t)
  hFixed67 : ∀ s : absoluteFixingGroup2 K, ∀ p ∈ S, ∃ p' ∈ S, c.AffineCompatible s.1 p.1 p'.1 ∧
    c'.AffineCompatible s.1 p.2 p'.2
  forward : c.RelationWitness2 c' q d S
  backward : c'.RelationWitness2 c q d (Prod.swap ⁻¹' S)

def HasCorrespondence2 (K : AlgebraicIntermediateField2) (q d : ℕ) : Prop := ∃ S, c.IsCorrespondence c' K q d S

end ThetaCertificate2

def ChartInputsImplyIsomorphism : Prop :=
  ∀ (K : AlgebraicIntermediateField2) [NumberField K] n n' g k m m' q d ζ (c : ThetaCertificate2 g k m)
  (c' : ThetaCertificate2 g k m') (A B : AbelianVariety5 K), c.IsValidCertificate3 K n → c'.IsValidCertificate3 K n' →
    c.TableCompatibility3 ζ q (densityDegreeBound g q d) →
    c'.TableCompatibility3 ζ q (densityDegreeBound g q d) → c.PresentsVariety2 A → c'.PresentsVariety2 B → c.HasCorrespondence2 c' K q d →
      AreIsomorphic A B

variable (β : ℕ → ℕ)

def PolarizationComparisonBound (H : ℕ → ℕ → ℕ) : Prop := ∀ n k, HoldsForBoundedPeriodData (β n) n fun {K A e g} F =>
  ∀ (B : AbelianVariety5 K) (F' : AnalyticUniformization2 B e g) χ E E', IsCyclotomicCharacter χ →
    IsPolarizationForm F.complex E k.factorial →
    IsPolarizationForm F'.complex E' k.factorial → (∀ s, ScalesPolarization (F.law s) (χ s) E E) →
    (∀ s, ScalesPolarization (F'.law s) (χ s) E' E') → AreIsomorphic A B →
      ∃ a : Matrix (symplecticIndex g) (symplecticIndex g) ℤ, IsUnit a ∧
      IntertwinesComplex F.complex F'.complex a ∧ (∀ s, Intertwines2 (F.law s) (F'.law s) a a) ∧
        (F.complexᵀ * (H n k • E - aᵀ * E' * a).map ((↑) : ℤ → ℝ)).PosSemidef ∧
          (F.complexᵀ * (H n k • (aᵀ * E' * a) - E).map ((↑) : ℤ → ℝ)).PosSemidef

def IsogenyChartInputBound (D : ℕ → ℕ → ℕ) : Prop :=
  ∀ (K : AlgebraicIntermediateField2) [NumberField K] n r r' g k m m' q R ζ (c : ThetaCertificate2 g k m)
  (c' : ThetaCertificate2 g k m') (A B : AbelianVariety5 K), Module.finrank ℚ K ≤ min (β n) n →
    (discr K).natAbs ≤ n → g ≤ β n →
    HasBoundedReduction (β n) n A → c.IsValidCertificate3 K r → c'.IsValidCertificate3 K r' → c.TableCompatibility3 ζ q R → c'.TableCompatibility3 ζ q R →
      c.PresentsVariety2 A → c'.PresentsVariety2 B →
      AreIsomorphic A B → c.HasCorrespondence2 c' K q (D n q)

def MarkedPresentationExists (q : ℕ → ℕ) (H : ℕ → ℕ → ℕ) : Prop :=
  ∀ (K : AlgebraicIntermediateField2) [NumberField K] n (A : AbelianVariety5 K) k R ζ, 2 ≤ n →
  Module.finrank ℚ K ≤ min (β n) n → (discr K).natAbs ≤ n → HasBoundedReduction (β n) n A → k ≠ 0 →
    q n * q n * R.factorial ∣ k → IsPrimitiveRoot ζ (2 * certificateDenominator (dimension6 A) k ^ 2) →
      ∃ m, ∃ c : ThetaCertificate2 (dimension6 A) k m, c.IsValidCertificate3 K n ∧ c.Small2 (H n k) ∧ c.PresentsVariety2 A ∧
        c.TableCompatibility3 ζ (q n) R

structure GaloisThetaCover (g q m : ℕ) (C : Type) [AddCommGroup C] (Γ : Subgroup (RingAut ℂ)) where
  cover : GaloisThetaSystem2 g q C ⊥
  ψ : Fin m → RealCoordinatePair (Fin g) → ℂ
  action : Γ →* Module.End ℤ C
  isCover : cover.IsAdapted6 ψ
  conjugate : ∀ σ a a', action σ (cover.map a) = cover.map a' →
    ∃ c : ℂ, ∀ i, σ.1 (ψ i (16 • a)) = c * ψ i (16 • a')

namespace GaloisThetaCover

variable {g q k m m' : ℕ} {C C' : Type} [AddCommGroup C] [AddCommGroup C']
    {Γ : Subgroup (RingAut ℂ)}
  (Y : GaloisThetaCover g q m C Γ) (Y' : GaloisThetaCover g q m' C' Γ)

def coord11 (a : RealCoordinatePair (Fin g)) (i : Fin m) : ℂ := Y.ψ i (16 • a)

def MatchesCertificate (e : AlgebraicClosureRat →+* ℂ) (c : ThetaCertificate2 g k m) : Prop :=
  ∀ i l, Y.ψ i (scaledLatticePoint (certificateDenominator g k) (integerRepresentatives l)) = e (c.value i l)

structure IsCompatibleMap (U : RealCoordinatePair (Fin g) →ₗ[ℝ] RealCoordinatePair (Fin g)) : Prop where
  linear : ∃ T : Matrix (Fin g) (Fin g) ℂ, ∀ a,
    periodMap Y'.cover.Ω (U a) = T *ᵥ periodMap Y.cover.Ω a
  kernel : ∀ a, Y.cover.map a = 0 → Y'.cover.map (U a) = 0
  action : ∀ σ (n : ℕ) a a', n ≠ 0 → Y.cover.map (n • a) = 0 →
    Y.action σ (Y.cover.map a) = Y.cover.map a' →
    Y'.action σ (Y'.cover.map (U a)) = Y'.cover.map (U a')

def IsHomogeneousRelationMap (d : ℕ) (S : Set (C × C')) (G : Fin m' → MvPolynomial (Fin m) ℂ) : Prop :=
  (∀ i, (G i).IsHomogeneous d) ∧ (∃ i, eval (Y.coord11 0) (G i) ≠ 0) ∧
    ∀ a a', (Y.cover.map a, Y'.cover.map a') ∈ S → ∃ c : ℂ, ∀ i,
      eval (Y.coord11 a) (G i) = c * Y'.coord11 a' i

def IsDense (R : ℕ) (S : Set C) : Prop := ∀ r ≤ R, ∀ Q : MvPolynomial (Fin m) ℂ, Q.IsHomogeneous r →
  (∀ a, Y.cover.map a ∈ S → eval (Y.coord11 a) Q = 0) → ∀ a, eval (Y.coord11 a) Q = 0

structure IsGoodCorrespondence (d : ℕ) (S : Set (C × C')) : Prop where
  zero : 0 ∈ S
  double : ∀ p ∈ S, 2 • p ∈ S
  hFixed67 : ∀ σ, ∀ p ∈ S, (Y.action σ p.1, Y'.action σ p.2) ∈ S
  dense : Y.IsDense (densityDegreeBound g q d) (Prod.fst '' S)
  existsImage : ∃ G, Y.IsHomogeneousRelationMap Y' d S G

def correspondenceGraph2 (U : RealCoordinatePair (Fin g) →ₗ[ℝ] RealCoordinatePair (Fin g)) : Set (C × C') :=
  Set.range fun a => (Y.cover.map a, Y'.cover.map (U a))

end GaloisThetaCover

variable {K : AlgebraicIntermediateField2} {A : AbelianVariety5 K} {e : AlgebraicClosureRat →+* ℂ} {g q m : ℕ}
    (F : AnalyticUniformization2 A e g)

def AnalyticUniformization2.IsAdapted6 (Y : GaloisThetaCover g q m (Points4 A (e.comp (algebraMap K AlgebraicClosureRat)))
    (pointwiseFixingSubgroup2 (e '' K))) : Prop :=
  (∃ N : Matrix (Fin g) (Fin g) ℂ, N.det ≠ 0 ∧ ∀ a,
    Y.cover.map a = F.exp (N *ᵥ periodMap Y.cover.Ω a)) ∧
    ∀ σ P, (Y.action σ P).toSchemeHom = CategoryTheory.CategoryStruct.comp
      (specMap4 (σ.1 : ℂ →+* ℂ)) P.toSchemeHom

structure AnalyticUniformization2.IsSymplecticFrame (Ω N : Matrix (Fin g) (Fin g) ℂ) (T : (symplecticIndex g →
    ℝ) ≃ₗ[ℝ] RealCoordinatePair (Fin g))
    (E : Matrix (symplecticIndex g) (symplecticIndex g) ℤ) : Prop where
  linear : ∀ x, N *ᵥ periodMap Ω (T x) = F.period *ᵥ fun i => (x i : ℂ)
  integral : ∀ x : symplecticIndex g → ℤ, ∃ l, T (fun i => x i) = integerToRealPair l
  form : ∀ x y, symplecticPairing3 (T x) (T y) = x ⬝ᵥ E.map (↑) *ᵥ y

end Reduction24

end

section

open ArithBounds.IsArithmeticSubgroup ArithBounds.CoordinateBoundParameters
namespace Reduction24

open Matrix

variable {K : AlgebraicIntermediateField2} {A : AbelianVariety5 K} {e : AlgebraicClosureRat →+* ℂ} {g q : ℕ} (F : AnalyticUniformization2 A e g)

private theorem IsComplexStructure.eq_of_complex_structure_mul_eq {P : Matrix (Fin g) (symplecticIndex g) ℂ} {j B C : Matrix (symplecticIndex g)
    (symplecticIndex g) ℝ} (h : IsComplexStructure P j)
    (e : P * B.map ((↑) : ℝ → ℂ) = P * C.map ((↑) : ℝ → ℂ)) : B = C := by
  ext u v
  exact congrFun (h.2.1 (a₁ := fun u => B u v) (a₂ := fun u => C u v) (funext fun i =>
    congrFun₂ e i v)) u

private theorem map_ofReal_mul2 (B C : Matrix (symplecticIndex g) (symplecticIndex g) ℝ) :
    (B * C).map ((↑) : ℝ → ℂ) = B.map ((↑) : ℝ → ℂ) * C.map ((↑) : ℝ → ℂ) :=
      Matrix.map_mul (f := Complex.ofRealHom)

private theorem map_intCast_mul2 (B C : Matrix (symplecticIndex g) (symplecticIndex g) ℤ) :
    (B * C).map ((↑) : ℤ → ℝ) = B.map ((↑) : ℤ → ℝ) * C.map ((↑) : ℤ → ℝ) :=
      Matrix.map_mul (f := Int.castRingHom ℝ)

private theorem map_ofReal_map_intCast (C : Matrix (symplecticIndex g) (symplecticIndex g) ℤ) :
    (C.map ((↑) : ℤ → ℝ)).map ((↑) : ℝ → ℂ) = C.map ((↑) : ℤ → ℂ) := by
  ext
  simp

private theorem intCast_map_symplectic_conj (C : Matrix (symplecticIndex g) (symplecticIndex g) ℤ) :
    (Cᵀ * -J (Fin g) ℤ * C).map ((↑) : ℤ → ℝ) =
    (C.map ((↑) : ℤ → ℝ))ᵀ * (-J (Fin g) ℤ).map ((↑) : ℤ → ℝ) * C.map ((↑) : ℤ → ℝ) := by
  rw [map_intCast_mul2, map_intCast_mul2, transpose_map]

private theorem int_matrix_mulVec_injective_of_period {Ω N : Matrix (Fin g) (Fin g) ℂ} {C : Matrix (symplecticIndex g)
    (symplecticIndex g) ℤ}
    (hP : N * (periodMatrix Ω * C.map ((↑) : ℤ → ℂ)) = F.period) :
    Function.Injective (C.map ((↑) : ℤ → ℝ)).mulVec := fun x y h => F.riemann_form.2.1 (by
  have cast (x : symplecticIndex g → ℝ) : (C.map ((↑) : ℤ → ℂ) *ᵥ fun i => (x i : ℂ)) =
      fun i => ((C.map ((↑) : ℤ → ℝ) *ᵥ x) i : ℂ) := funext fun i => by simp [mulVec, dotProduct]
  simp only [← hP, ← mulVec_mulVec, cast, h])

private theorem exists_polarization_of_period_eq {Ω N : Matrix (Fin g) (Fin g) ℂ} {C : Matrix (symplecticIndex g)
    (symplecticIndex g) ℤ}
    (hP : N * (periodMatrix Ω * C.map ((↑) : ℤ → ℂ)) = F.period) :
    ∃ T, F.IsSymplecticFrame Ω N T (Cᵀ * -J (Fin g) ℤ * C) := by
  let T : (symplecticIndex g → ℝ) ≃ₗ[ℝ] RealCoordinatePair (Fin g) :=
    (LinearEquiv.ofInjectiveEndo (C.map ((↑) : ℤ → ℝ)).mulVecLin
    (int_matrix_mulVec_injective_of_period F hP)).trans (LinearEquiv.sumArrowLequivProdArrow _ _ ℝ ℝ)
  have hT (x) :
    T x = ((C.map ((↑) : ℤ → ℝ) *ᵥ x) ∘ Sum.inl, (C.map ((↑) : ℤ → ℝ) *ᵥ x) ∘ Sum.inr) := rfl
  refine ⟨T, fun x => ?_, fun m => ⟨((C *ᵥ m) ∘ Sum.inl, (C *ᵥ m) ∘ Sum.inr), ?_⟩, fun x y => ?_⟩
  · rw [← hP, ← mulVec_mulVec, ← mulVec_mulVec, fromCols_mulVec, one_mulVec, periodMap]
    congr 3 <;> exact funext fun i => by simp [hT, complexifyVector, mulVec, dotProduct]
  · ext <;> simp [hT, integerToRealPair, mulVec, dotProduct]
  · rw [intCast_map_symplectic_conj, Matrix.map_neg _ Int.cast_neg, show (J (Fin g) ℤ).map ((↑) : ℤ →
      ℝ) = J (Fin g) ℝ from
      map_J _ (Int.castRingHom ℝ), ← mulVec_mulVec, ← mulVec_mulVec, dotProduct_mulVec,
        vecMul_transpose, neg_mulVec, J,
      fromBlocks_mulVec]
    simp [hT, symplecticPairing3, dotProduct, neg_mulVec, sub_eq_add_neg, add_comm]

private theorem period_map_lattice_point_eq_mulVec (Ω : Matrix (Fin g) (Fin g) ℂ) (l : (Fin g → ℤ) × (Fin g →
    ℤ)) :
    periodMap Ω (integerToRealPair l) = periodMatrix Ω *ᵥ fun i =>
      ((Sum.elim l.1 l.2 i : ℤ) : ℂ) := by
  rw [fromCols_mulVec, one_mulVec, periodMap]
  congr 2

theorem AnalyticUniformization2.exists_polarization_of_uniformization {Γ} (X : GaloisThetaSystem2 g q (Points4 A (e.comp (algebraMap K AlgebraicClosureRat)))
    Γ) {N : Matrix (Fin g) (Fin g) ℂ}
    (hN : N.det ≠ 0) (map : ∀ a, X.map a = F.exp (N *ᵥ periodMap X.Ω a)) :
    ∃ T E, F.IsSymplecticFrame X.Ω N T E ∧ IsPolarizationForm F.complex E (q * q).factorial := by
  obtain ⟨P, hper⟩ := X.isPeriodMatrix.exists_period_map_equiv
  obtain ⟨j, hj, exists_uniformizer3⟩ := exists_principal_complexStructure X.isPeriodMatrix
  have first (u : symplecticIndex g) :
    ∃ c : symplecticIndex g → ℤ, N *ᵥ (periodMatrix X.Ω *ᵥ fun i => (c i : ℂ)) = F.period.col u := by
    obtain ⟨a, ha⟩ := P.surjective (N⁻¹ *ᵥ F.period.col u)
    have e : N *ᵥ periodMap X.Ω a = F.period.col u := by
      rw [← hper, ha, mulVec_mulVec, mul_nonsing_inv _ hN.isUnit, one_mulVec]
    obtain ⟨l, rfl⟩ := X.integral a (by
      rw [map, e]
      exact (F.kernel _).2 ⟨Pi.single u 1, by ext i; simp [mulVec, dotProduct, Pi.single_apply]⟩)
    exact ⟨_, period_map_lattice_point_eq_mulVec X.Ω l ▸ e⟩
  have second (u : symplecticIndex g) : ∃ d : symplecticIndex g → ℤ,
      (F.period *ᵥ fun i => (d i : ℂ)) = (q • (N * periodMatrix X.Ω)).col u := by
    have := X.exponent ((Pi.single u 1 : symplecticIndex g → ℤ) ∘ Sum.inl, (Pi.single u 1 : symplecticIndex g →
      ℤ) ∘ Sum.inr)
    rw [map_nsmul, map, ← map_nsmul, period_map_lattice_point_eq_mulVec, Sum.elim_comp_inl_inr] at this
    refine ((F.kernel _).1 this).imp fun d hd => hd.symm.trans ?_
    rw [mulVec_mulVec]
    generalize N * periodMatrix X.Ω = B
    ext i
    simp [mulVec, dotProduct, Pi.single_apply]
  choose c hc using first
  choose d hd using second
  obtain ⟨C, hC⟩ :
    ∃ C : Matrix (symplecticIndex g) (symplecticIndex g) ℤ, N * (periodMatrix X.Ω * C.map ((↑) : ℤ → ℂ)) = F.period :=
    ⟨(of c)ᵀ, Matrix.ext fun i u => congrFun (hc u) i⟩
  obtain ⟨D, hD⟩ :
    ∃ D : Matrix (symplecticIndex g) (symplecticIndex g) ℤ, F.period * D.map ((↑) : ℤ → ℂ) = q • (N * periodMatrix X.Ω) :=
    ⟨(of d)ᵀ, Matrix.ext fun i u => congrFun (hd u) i⟩
  have cancel {B B' : Matrix (symplecticIndex g) (symplecticIndex g) ℝ} (h : N * (periodMatrix X.Ω * B.map ((↑) : ℝ →
    ℂ)) =
      N * (periodMatrix X.Ω * B'.map ((↑) : ℝ → ℂ))) : B = B' := hj.eq_of_complex_structure_mul_eq (by
    simpa only [nonsing_inv_mul_cancel_left _ _ hN.isUnit] using congrArg (N⁻¹ * ·) h)
  have scalar : ((q • 1 : Matrix (symplecticIndex g) (symplecticIndex g) ℤ).map ((↑) : ℤ → ℝ)).map ((↑) : ℝ →
    ℂ) = q • 1 := by
    ext u v
    simp only [map_apply, Matrix.smul_apply, one_apply]
    split_ifs <;> simp
  have IsCurveDerivation : C * D = q • 1 := Matrix.map_injective (Int.cast_injective (α := ℝ)) (cancel (by
    dsimp only
    rw [scalar, map_intCast_mul2, map_ofReal_mul2, map_ofReal_map_intCast, map_ofReal_map_intCast,
      ← Matrix.mul_assoc (periodMatrix _),
      ← Matrix.mul_assoc, hC, hD, Matrix.mul_smul, Matrix.mul_smul, Matrix.mul_one]))
  have coeffBound2 : D * C = q • 1 :=
    Matrix.map_injective (Int.cast_injective (α := ℝ)) (F.riemann_form.eq_of_complex_structure_mul_eq (by
    dsimp only
    rw [scalar, map_intCast_mul2, map_ofReal_mul2, map_ofReal_map_intCast, map_ofReal_map_intCast, ← Matrix.mul_assoc, hD,
      Matrix.smul_mul,
      Matrix.mul_assoc, hC, Matrix.mul_smul, Matrix.mul_one]))
  have comm : C.map ((↑) : ℤ → ℝ) * F.complex = j * C.map ((↑) : ℤ → ℝ) := cancel (by
    rw [map_ofReal_mul2, map_ofReal_mul2, map_ofReal_map_intCast, ← Matrix.mul_assoc (periodMatrix _),
      ← Matrix.mul_assoc, hC,
      F.riemann_form.1, ← Matrix.mul_assoc (periodMatrix _), hj.1, Matrix.smul_mul, Matrix.mul_smul,
        hC])
  obtain ⟨T, hT⟩ := exists_polarization_of_period_eq F hC
  obtain ⟨m, hm⟩ :=
    Nat.dvd_factorial (Nat.mul_pos (Nat.pos_of_ne_zero X.ne_zero) (Nat.pos_of_ne_zero X.ne_zero))
    le_rfl
  refine ⟨T, _, hT, ?_, ?_, m • (D * J (Fin g) ℤ * Dᵀ), ?_⟩
  · rw [transpose_mul, transpose_mul, exists_uniformizer3.alternating, transpose_transpose, Matrix.neg_mul,
      Matrix.mul_neg, mul_assoc]
  · have := exists_uniformizer3.positive.conjTranspose_mul_mul_same (int_matrix_mulVec_injective_of_period F hC)
    rwa [conjTranspose_eq_transpose_of_trivial, ← mul_assoc, ← transpose_mul, ← comm, transpose_mul,
      mul_assoc,
      mul_assoc, ← mul_assoc (C.map _)ᵀ, ← intCast_map_symplectic_conj] at this
  · rw [smul_mul_assoc, ← mul_assoc, ← mul_assoc, mul_assoc _ Dᵀ, ← transpose_mul, IsCurveDerivation,
      transpose_smul, transpose_one,
      mul_smul_comm, mul_one, smul_mul_assoc, smul_mul_assoc, mul_assoc D, mul_neg, J_squared,
        neg_neg, mul_one, coeffBound2,
      smul_smul, smul_smul, hm, mul_assoc, mul_comm]

theorem AnalyticUniformization2.exists_period_matrix_of_pos_form {E : Matrix (symplecticIndex g) (symplecticIndex g) ℤ} (alt : Eᵀ = -E)
    (pos : (F.complexᵀ * E.map ((↑) : ℤ → ℝ)).PosDef) :
      ∃ Ω N T, IsPeriodMatrix Ω ∧ N.det ≠ 0 ∧ F.IsSymplecticFrame Ω N T E := by
  obtain ⟨Ω, N, C, hOmegaPos, hN, hP, rfl⟩ := exists_normalized_period_matrix2 F.riemann_form alt pos
  obtain ⟨T, hT⟩ := exists_polarization_of_period_eq F hP
  exact ⟨Ω, N, T, hOmegaPos, hN, hT⟩

end Reduction24

end

section

open ArithBounds.HolomorphicDivision
namespace Reduction24

open Filter Topology

variable {g : ℕ} {ι : Type} [Fintype ι] {f Φ : (Fin g → ℂ) → ι → ℂ} {Λ : AddSubgroup (Fin g → ℂ)}

private theorem eq_linear_near_zero_of_doubling {P : (Fin g → ℂ) → Fin g → ℂ} {T : (Fin g → ℂ) →L[ℂ] Fin g →
    ℂ}
    (d : HasFDerivAt P T 0) (P₀ : P 0 = 0) (k : ∀ᶠ z in 𝓝 0, P (2 • z) = 2 • P z) :
      ∀ᶠ z in 𝓝 0, P z = T z := by
  obtain ⟨r, r₀, hr⟩ := Metric.eventually_nhds_iff_ball.1 k
  filter_upwards [Metric.ball_mem_nhds 0 r₀] with z hz
  have e (n : ℕ) : (2 : ℂ) ^ n • (P (0 + ((2 : ℂ) ^ n)⁻¹ • z) - P 0) = P z := by
    rw [P₀, sub_zero, zero_add]
    induction n with
    | zero => simp
    | succ n ih =>
      have m : ((2 : ℂ) ^ (n + 1))⁻¹ • z ∈ Metric.ball (0 : Fin g → ℂ) r := by
        rw [mem_ball_zero_iff] at hz ⊢
        rw [norm_smul]
        refine (mul_le_of_le_one_left (norm_nonneg _) ?_).trans_lt hz
        rw [norm_inv, norm_pow, Complex.norm_two]
        exact inv_le_one_of_one_le₀ (one_le_pow₀ one_le_two)
      have s : 2 • ((2 : ℂ) ^ (n + 1))⁻¹ • z = ((2 : ℂ) ^ n)⁻¹ • z := by
        rw [← Nat.cast_smul_eq_nsmul ℂ, smul_smul]
        congr 1
        push_cast
        field_simp
        ring
      rw [← ih, ← s, hr _ m, ← Nat.cast_smul_eq_nsmul ℂ, smul_smul, pow_succ, Nat.cast_ofNat]
  have t := d.lim z (c := fun n : ℕ => (2 : ℂ) ^ n) (l := atTop) (by
    simpa using tendsto_pow_atTop_atTop_of_one_lt (one_lt_two (α := ℝ)))
  simp only [e] at t
  exact tendsto_nhds_unique tendsto_const_nhds t

theorem IsProjectiveLatticeEmbedding.exists_linear_lift_of_doubling_map (h : IsProjectiveLatticeEmbedding f Λ) (hΦ : Differentiable ℂ Φ)
    (cone : ∀ z, ∃ w, ∃ c : ℂ, Φ z = c • f w) (ne : Φ 0 ≠ 0) (zero : ∃ c : ℂ, Φ 0 = c • f 0)
    (double : ∀ z w (c : ℂ), c ≠ 0 → Φ z = c • f w → ∃ c' : ℂ, Φ (2 • z) = c' • f (2 • w)) :
    ∃ T : (Fin g → ℂ) →ₗ[ℂ] Fin g → ℂ, ∀ z, ∃ c : ℂ, Φ z = c • f (T z) := by
  obtain ⟨c, e⟩ := zero
  obtain ⟨p, q, ap, -, p₀, hx⟩ := h.exists_local_analytic_inverse2 0 (c := c) fun o => ne (by rw [e, o, zero_smul])
  rw [← e] at ap p₀ hx
  have analyticAt_chart : AnalyticOnNhd ℂ Φ Set.univ :=
    analytic_on_nhd_of_differentiable_on isOpen_univ hΦ.differentiableOn
  have extendProfiles : AnalyticOnNhd ℂ f Set.univ :=
    analytic_on_nhd_of_differentiable_on isOpen_univ h.differentiable.differentiableOn
  have hCompAnalytic : AnalyticAt ℂ (fun z => p (Φ z)) 0 := ap.comp (analyticAt_chart 0 trivial)
  have hNearZero : ∀ᶠ z in 𝓝 0, Φ z ≠ 0 ∧ Φ z = q (Φ z) • f (p (Φ z)) :=
    (hΦ.continuous.continuousAt.eventually_ne ne).and
      ((hΦ.continuous.continuousAt.eventually hx).mono fun z hz => hz (cone z))
  have two : Tendsto (fun z : Fin g → ℂ => 2 • z) (𝓝 0) (𝓝 0) :=
    Continuous.tendsto' (by fun_prop) _ _ (smul_zero _)
  have eval_monomial_sum_zero_iff : Tendsto (fun z => p (Φ z)) (𝓝 0) (𝓝 0) := by
    simpa only [ContinuousAt, p₀] using hCompAnalytic.continuousAt
  have small : Tendsto (fun z => p (Φ (2 • z)) - 2 • p (Φ z)) (𝓝 0) (𝓝 0) := by
    simpa using (eval_monomial_sum_zero_iff.comp two).sub (two.comp eval_monomial_sum_zero_iff)
  have lin := eq_linear_near_zero_of_doubling hCompAnalytic.differentiableAt.hasFDerivAt p₀ (by
    filter_upwards [hNearZero, two.eventually hNearZero,
      small.eventually (IsProjectiveLatticeEmbedding.eventually_eq_zero_of_mem h)] with z z₁ z₂ z₃
    obtain ⟨c', e'⟩ := double z _ _ (fun o => z₁.1 (by rw [z₁.2, o, zero_smul])) z₁.2
    have q₀ : q (Φ (2 • z)) ≠ 0 := fun o => z₂.1 (by rw [z₂.2, o, zero_smul])
    exact sub_eq_zero.1 (z₃ ((h.fibre _ _).1 ⟨(q (Φ (2 • z)))⁻¹ * c', by
      rw [mul_smul, ← e', eq_inv_smul_iff₀ q₀, ← z₂.2]⟩)))
  generalize fderiv ℂ (fun z => p (Φ z)) 0 = T at lin
  refine ⟨T.toLinearMap, fun z => ?_⟩
  obtain ⟨j, hj⟩ := Function.ne_iff.1 (h.ne_zero (T z))
  have hSumMem14 : AnalyticOnNhd ℂ (fun z => f (T z)) Set.univ :=
    fun z _ => (extendProfiles _ trivial).comp (T.analyticAt z)
  have minor := AnalyticOnNhd.eq_of_eventuallyEq (𝕜 := ℂ) (f := fun z => f (T z) j • Φ z)
    (g := fun z => Φ z j • f (T z)) (z₀ := 0)
    (fun z _ => (analyticAt_pi_iff.1 (hSumMem14 z trivial) j).smul (analyticAt_chart z trivial))
    (fun z _ => (analyticAt_pi_iff.1 (analyticAt_chart z trivial) j).smul (hSumMem14 z trivial)) (by
      filter_upwards [hNearZero, lin] with z z₁ z₂
      have := z₁.2
      rw [z₂] at this
      generalize q (Φ z) = a at this
      rw [this, smul_smul, Pi.smul_apply, smul_eq_mul, mul_comm])
  exact ⟨(f (T z) j)⁻¹ * Φ z j, by
    rw [mul_smul, eq_inv_smul_iff₀ hj]
    exact congrFun minor z⟩

theorem add_hom_eq_of_eventually_eq_near_zero {E C : Type} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [AddCommGroup C]
    {u v : E →+ C} (k : ∀ᶠ a in 𝓝 0, u a = v a) : u = v := by
  ext a
  have t : Tendsto (fun n : ℕ => (n : ℝ)⁻¹ • a) atTop (𝓝 0) := by
    simpa using (tendsto_inv_atTop_nhds_zero_nat (𝕜 := ℝ)).smul_const a
  obtain ⟨n, e, n₀⟩ := ((t.eventually k).and (eventually_ne_atTop 0)).exists
  have : a = n • (n : ℝ)⁻¹ • a := by
    rw [← Nat.cast_smul_eq_nsmul ℝ, smul_inv_smul₀ (Nat.cast_ne_zero.2 n₀)]
  rw [this, map_nsmul, map_nsmul, e]

end Reduction24

end

section

open ArithBounds.IsArithmeticSubgroup ArithBounds.CoordinateBoundParameters
namespace Reduction24

open Matrix

theorem computable_theta_table_criterion :
    ∃ D T : ℕ → ℕ, Computable D ∧ Computable T ∧ ∀ (g N M : ℕ) (W : ℕ → ℕ → AlgebraicClosureRat) (y : ℕ → AlgebraicClosureRat)
    (ζ : AlgebraicClosureRat) (e : AlgebraicClosureRat →+* ℂ), M ≠ 0 → 8 ∣ N → N ∣ M → e ζ = expPiI (1 / M ^ 2) →
    (∀ j < M ^ g * M ^ g, y j = W (encodeTorsionDigits (N * M) g (firstTorsionDigit M g j) (secondTorsionDigit M g j)) 0) →
    ((∃ (Ω : _) (κ : ℂ), IsPeriodMatrix Ω ∧ κ ≠ 0 ∧
      ∀ (l : BoundedCoordinatePair (Fin g) (N * M)) (b : BoundedCoordinatePair (Fin g) N),
        thetaCoordinate2 N Ω (scaledLatticePoint M (integerRepresentatives l)) b = κ * e (W (encodeCoordinatePair l)
          (encodeCoordinatePair b))) ↔
      ((oddChar.MeetsEveryFourTorsionCoset fun b => y (oddChar.characteristicEquivFin g M b) ≠ 0) ∧
        oddChar.SatisfiesThetaRelations2 ζ (D (g + M)) (T (g + M)) fun b => y (oddChar.characteristicEquivFin g M b)) ∧
        ∀ L < (N * M) ^ g * (N * M) ^ g, ∀ B < N ^ g * N ^ g, ThetaTableEntryRelation g N M ζ W L B) := by
  obtain ⟨D, hD, null⟩ := oddChar.exists_computable_recognition_bound
  obtain ⟨A, hA, -, random_walk_barycenter_fixed_point⟩ := oddChar.Cone.exists_computable_coeff_vanishing_bound
  refine ⟨D, fun n => A n * (D n + 1), hD,
    Primrec.nat_mul.to_comp.comp hA (Computable.succ.comp hD),
    fun g N M W y ζ e M₀ hBound104 hM z hy => ?_⟩
  have := NeZero.mk M₀
  have : NeZero N := ⟨ne_zero_of_dvd_ne_zero M₀ hM⟩
  have val (Ω) (c : BoundedCoordinatePair (Fin g) M) :
    theta7 Ω (rationalToRealPair (boundedToRationalPair c)) = thetaNullValue M Ω c :=
    congrArg _ (by ext <;> simp [boundedToRealPair, rationalToRealPair, boundedToRationalPair])
  have rule {κ} (hNonzero55 : κ ≠ 0) (L B) :
      ThetaTableEntryRelation g N M (e ζ) (fun L B => κ * e (W L B)) L B ↔ ThetaTableEntryRelation g N M ζ W L B := by
    simp only [ThetaTableEntryRelation]
    rw [mul_assoc, mul_left_comm _ κ, mul_right_inj' hNonzero55, ← map_pow, ← map_pow, ← map_mul, ← map_mul,
      e.injective.eq_iff]
  refine ⟨fun ⟨Ω, κ, h, hNonzero55, w⟩ => ?_, fun ⟨⟨hOmegaMem, hKappaSpec⟩, w⟩ => ?_⟩
  · have col (r : BoundedCoordinatePair (Fin g) M) :
      thetaNullValue M Ω r = κ * e (W (encodeTorsionDigits (N * M) g (firstTorsionDigit M g (encodeCoordinatePair r))
        (secondTorsionDigit M g (encodeCoordinatePair r))) 0) := by
      have le := Nat.le_mul_of_pos_left M (NeZero.pos N)
      have := w (fun i => (r.1 i).castLE le, fun i => (r.2 i).castLE le) 0
      beta_reduce at this
      rw [theta_coord_eq_translate h, twisted_translate,
        show boundedToRealPair (0 : BoundedCoordinatePair (Fin g) N) = 0 by
          ext <;> simp [boundedToRealPair], ← encodeTorsionDigits_eq_torsionPairIndex (s := N * M)
        (fun i => (r.1 i).castLE le, fun i => (r.2 i).castLE le) (torsionDigits_torsionPairIndex r),
        ← encodeTorsionDigits_eq_torsionPairIndex (f := 0) (f' := 0) 0 (by simp)] at this
      refine (congrArg (theta7 Ω) (torsion_point_eq_inv_smul_lattice r)).trans
        (.trans (b := theta7 Ω (scaledLatticePoint M (integerRepresentatives (m := N * M)
        (fun i => (r.1 i).castLE le, fun i => (r.2 i).castLE le)))) rfl ?_)
      simpa [symplecticPairing3, encodeTorsionDigits, expPiI] using this
    have v (r : BoundedCoordinatePair (Fin g) M) :
      theta7 Ω (rationalToRealPair (boundedToRationalPair r)) = κ * e (y (oddChar.characteristicEquivFin g M r)) := by
      rw [val, hy _ (oddChar.characteristicEquivFin g M r).2]
      exact col r
    refine ⟨⟨fun b => (oddChar.Cone.theta_support_meets_four_cosets (hBound104.trans hM) M₀ h b).imp fun c o =>
      ⟨o.1, fun q => o.2 (by rw [v, q, map_zero, mul_zero])⟩, fun l le x hx => ?_⟩, fun L hL B hB =>
        ?_⟩
    · have := random_walk_barycenter_fixed_point g M l (.trans (by decide) (hBound104.trans hM)) M₀ (fun m => e (x m)) (fun P lt => by
        simpa only [← z, oddChar.thetaFourierCoefficient, map_zpow₀, map_sum, map_mul, map_zero] using congrArg e
          (hx P (Nat.cast_le.2
          (lt.le.trans (Nat.mul_le_mul_left _ (Nat.succ_le_succ le)))))) Ω h
      simp only [oddChar.Cone.thetaValueVector, v, Finset.prod_mul_distrib, mul_left_comm _ (∏ _ : Fin l, κ),
        ← Finset.mul_sum, ← map_prod,
        ← map_mul, ← map_sum] at this
      exact (map_eq_zero e).1 ((mul_eq_zero.1 this).resolve_left
        (Finset.prod_ne_zero_iff.2 fun _ _ => hNonzero55))
    · obtain ⟨l, hl⟩ := (oddChar.characteristicEquivFin g (N * M)).surjective ⟨L, hL⟩
      obtain ⟨b, hb⟩ := (oddChar.characteristicEquivFin g N).surjective ⟨B, hB⟩
      obtain rfl : encodeCoordinatePair l = L := congrArg Fin.val hl
      obtain rfl : encodeCoordinatePair b = B := congrArg Fin.val hb
      exact (rule hNonzero55 _ _).1 (z ▸ (table_iff_theta_eq hM h col l b).2 (w l b))
  obtain ⟨κ, Ω, hNonzero55, h, v⟩ :=
    null g M AlgebraicClosureRat e ζ z (hBound104.trans hM) M₀ _ hOmegaMem fun l le x hx => hKappaSpec l le x fun P _ => hx P le_top
  exact ⟨Ω, κ, h, hNonzero55, fun l b => (table_iff_theta_eq (W := fun L B => κ * e (W L B)) hM h (fun r =>
    (val Ω r).symm.trans
    ((v r).trans (congrArg (κ * e ·) (hy _ (oddChar.characteristicEquivFin g M r).2)))) l b).1 (z ▸ (rule hNonzero55 _ _).2
      (w _ (oddChar.characteristicEquivFin g _ l).2 _ (oddChar.characteristicEquivFin g _ b).2))⟩

theorem RealizesTorsionThetaValues.exists_period_presentation {ζ : AlgebraicClosureRat} {g N M : ℕ} {w : BoundedCoordinatePair (Fin g) (N * M) →
    BoundedCoordinatePair (Fin g) N → AlgebraicClosureRat}
    (h : RealizesTorsionThetaValues ζ (M := M) w) (M₀ : M ≠ 0) (hBound104 : 8 ∣ N) (hM : N ∣ M) {e : AlgebraicClosureRat →+* ℂ}
      (he : e ζ = expPiI (1 / M ^ 2)) :
    ∃ (Ω : _) (κ : ℂ), IsPeriodMatrix Ω ∧ κ ≠ 0 ∧ ∀ l b,
      thetaCoordinate2 N Ω (scaledLatticePoint M (integerRepresentatives l)) b = κ * e (w l b) := by
  obtain ⟨D, T, -, -, key⟩ := computable_theta_table_criterion
  obtain ⟨e', Ω, κ, heBound2, k⟩ := h
  have inj (s : ℕ) : Function.Injective (encodeCoordinatePair : BoundedCoordinatePair (Fin g) s → ℕ) :=
    Fin.val_injective.comp (oddChar.characteristicEquivFin g s).injective
  obtain ⟨W, hW⟩ :
    ∃ W : ℕ → ℕ → AlgebraicClosureRat, ∀ l b, w l b = W (encodeCoordinatePair l) (encodeCoordinatePair b) :=
    ⟨Function.extend encodeCoordinatePair (fun l => Function.extend encodeCoordinatePair (w l) 0) 0,
      fun l b => by
      rw [(inj _).extend_apply, (inj _).extend_apply]⟩
  simp only [hW] at k ⊢
  exact (key g N M W _ ζ e M₀ hBound104 hM he fun _ _ =>
    rfl).2 ((key g N M W _ ζ e' M₀ hBound104 hM heBound2 fun _ _ => rfl).1 ⟨Ω, κ, k⟩)

end Reduction24

end
