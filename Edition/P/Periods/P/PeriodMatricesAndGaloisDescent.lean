/- Reading edition
Relates integral intertwiners of complex structures to geometric homomorphisms through
period matrices and derives Galois descent for invertible intertwiners compatible with
torsion actions.
-/

import P.Periods.P.PolarizationBoundsAndLevelExtension

section

open ArithBounds.IsArithmeticSubgroup
namespace Reduction24

open Matrix NumberField CategoryTheory AlgebraicGeometry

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

def Intertwines2 (r r' : Matrix κ κ ProfiniteIntegers2) (a a' : Matrix κ κ ℤ) : Prop :=
  r' * a.map (↑) = a'.map (↑) * r

def ScalesPolarization (r : Matrix κ κ ProfiniteIntegers2) (c : ProfiniteIntegers2) (E E' : Matrix κ κ ℤ) : Prop :=
  rᵀ * E'.map (↑) * r = c • E.map (↑)

def GaloisPreservesPolarizations (j : Matrix κ κ ℝ) (ρ : G →* Matrix κ κ ProfiniteIntegers2) (χ : G →* ProfiniteIntegers2)
    (E : Matrix κ κ ℤ) : Prop :=
  (∀ s, ∃ E' : Matrix κ κ ℤ, E'ᵀ = -E' ∧ (jᵀ * E'.map ((↑) : ℤ → ℝ)).PosDef ∧
    ScalesPolarization (ρ s) (χ s) E E') ∧
    ∀ s, (ρ s).map (· 16) = 1 → χ s 16 = 1 → ScalesPolarization (ρ s) (χ s) E E

end

def IsCyclotomicCharacter {K : AlgebraicIntermediateField2} (χ : absoluteFixingGroup2 K →* ProfiniteIntegers2) : Prop :=
  ∀ (s : absoluteFixingGroup2 K) (N : ℕ+) (ζ : AlgebraicClosureRat), ζ ^ (N : ℕ) = 1 → s.1 ζ = ζ ^ (χ s N).val

structure AnalyticUniformization2 {K : AlgebraicIntermediateField2} (A : AbelianVariety5 K) (e : AlgebraicClosureRat →+* ℂ) (g : ℕ) where
  chart_iff_is_unit_and_coords_eq : A.X.left.Opens
  parameter : Fin g → Γ(A.X.left, chart_iff_is_unit_and_coords_eq)
  exp : (Fin g → ℂ) →+ Points4 A (e.comp (algebraMap K AlgebraicClosureRat))
  period : Matrix (Fin g) (symplecticIndex g) ℂ
  complex : Matrix (symplecticIndex g) (symplecticIndex g) ℝ
  torsion : (symplecticIndex g → ℚ) →+ GeometricPoints2 A
  law : absoluteFixingGroup2 K →* Matrix (symplecticIndex g) (symplecticIndex g) ProfiniteIntegers2
  dim_eq : dimension6 A = g
  exponential : IsNormalizedUniformization2 parameter exp
  riemann_form : IsComplexStructure period complex
  kernel : ∀ z, exp z = 0 ↔ ∃ m : symplecticIndex g → ℤ, z = period *ᵥ fun i => (m i : ℂ)
  map_torsion : ∀ q, Points4.mapPoints A e rfl (torsion q) = exp (period *ᵥ fun i => (q i : ℂ))
  hGaloisAction : ∀ (s : absoluteFixingGroup2 K) (N : ℕ+) (m m' : symplecticIndex g → ℤ),
    s • torsion (fun i => m i / N) = torsion (fun i => m' i / N) ↔
      (law s).map (· N) *ᵥ (fun i => (m i : ZMod N)) = fun i => (m' i : ZMod N)

def HasGaloisTorsionLaws : Prop :=
  ∀ (K : AlgebraicIntermediateField2) [NumberField K], (∃ χ : absoluteFixingGroup2 K →* ProfiniteIntegers2, IsCyclotomicCharacter χ) ∧
  ∀ (A : AbelianVariety5 K) (e : AlgebraicClosureRat →+* ℂ), Nonempty (AnalyticUniformization2 A e (dimension6 A)) ∧
    ∀ g (F : AnalyticUniformization2 A e g) (N : ℕ+),
    ∃ Z : Finset AlgebraicClosureRat, ∀ s : absoluteFixingGroup2 K, (∀ z ∈ Z, s.1 z = z) → (F.law s).map (· N) = 1

def GaloisIntertwinerLifts : Prop :=
  ∀ (K : AlgebraicIntermediateField2) [NumberField K] (A B : AbelianVariety5 K) (e : AlgebraicClosureRat →+* ℂ) (g : ℕ)
  (F : AnalyticUniformization2 A e g)
  (F' : AnalyticUniformization2 B e g) (a : Matrix (symplecticIndex g) (symplecticIndex g) ℤ), IntertwinesComplex F.complex F'.complex a →
    (∀ s, ∃ a', IntertwinesComplex F.complex F'.complex a' ∧ Intertwines2 (F.law s) (F'.law s) a a') ∧
      (IsUnit a → (∀ s, Intertwines2 (F.law s) (F'.law s) a a) →
        ∃ (f : A.X ≅ B.X) (φ : GeometricPoints2 A →+ GeometricPoints2 B),
        (∀ P, (φ P).toOverHom = P.toOverHom ≫ f.hom) ∧ ∀ q,
          φ (F.torsion q) = F'.torsion (a.map (↑) *ᵥ q))

def PolarizationsGaloisInvariant : Prop :=
  ∀ (K : AlgebraicIntermediateField2) [NumberField K] (A : AbelianVariety5 K) (e : AlgebraicClosureRat →+* ℂ) (g : ℕ)
  (F : AnalyticUniformization2 A e g) χ,
  IsCyclotomicCharacter χ → ∀ E k, IsPolarizationForm F.complex E k → GaloisPreservesPolarizations F.complex F.law χ E

def AveragedPolarizationBound : Prop :=
  ∃ H : ℕ → ℕ, Computable H ∧ ∀ (κ G : Type) [Fintype κ] [DecidableEq κ] [Group G]
  [Fintype G] (j : Matrix κ κ ℝ) (α : G →* RingAut (endomorphismRing j)) (E : G → Matrix κ κ ℤ) (t : ℕ),
    Fintype.card κ ≤ t →
  Fintype.card G ≤ t → HasTraceDuality j t.factorial → (∀ s, IsPolarizationForm j (E s) t.factorial) →
  (∀ s a, (α s a : Matrix κ κ ℤ).trace = (a : Matrix κ κ ℤ).trace) →
  (∀ γ s u (a b : endomorphismRing j), E u * b = (a : Matrix κ κ ℤ)ᵀ * E s →
    E (γ * u) * α γ b = (α γ a : Matrix κ κ ℤ)ᵀ * E (γ * s)) →
  ∃ (r : ℕ) (y : Fin r → endomorphismRing j),
    IsPolarizationForm j (∑ k, ∑ s, (α s (y k) : Matrix κ κ ℤ)ᵀ * E s * α s (y k)) (H t).factorial

def InvariantPolarizationBound : Prop :=
  ∃ H : ℕ → ℕ, Computable H ∧ ∀ (κ G : Type) [Fintype κ] [DecidableEq κ] [Group G]
  (j : Matrix κ κ ℝ) (ρ : G →* Matrix κ κ ProfiniteIntegers2) (χ : G →* ProfiniteIntegers2) (E : Matrix κ κ ℤ) (t : ℕ),
  Fintype.card κ ≤ t → HasTraceDuality j t.factorial → IsPolarizationForm j E t.factorial →
    GaloisPreservesPolarizations j ρ χ E →
  (∀ s a, IntertwinesComplex j j a → ∃ a', IntertwinesComplex j j a' ∧ Intertwines2 (ρ s) (ρ s) a a') →
  ∃ E', IsPolarizationForm j E' (H t).factorial ∧ ∀ s, ScalesPolarization (ρ s) (χ s) E' E'

end Reduction24

end

section

open ArithBounds.IsArithmeticSubgroup ArithBounds.CoordinateBoundParameters
namespace Reduction24

open Matrix NumberField

def HoldsForBoundedPeriodData (b n : ℕ) (P : ∀ {K : AlgebraicIntermediateField2} {A : AbelianVariety5 K} {e g},
    AnalyticUniformization2 A e g → Prop) : Prop :=
  ∀ (K : AlgebraicIntermediateField2) [NumberField K] (A : AbelianVariety5 K) (e : AlgebraicClosureRat →+* ℂ) (g : ℕ)
    (F : AnalyticUniformization2 A e g),
    Module.finrank ℚ K ≤ b → g ≤ b → Module.finrank ℚ K ≤ n ∧ (discr K).natAbs ≤ n →
    (∀ (w : Place4 K) (E : PadicEmbeddingAtPlace w), n < E.p → InertiaFixesTorsion2 A w) → P F

def IsCommensuratePeriodLattice {g : ℕ} (Λ : AddSubgroup (Fin g → ℂ)) (Ω : Matrix (Fin g) (Fin g) ℂ) (k : ℕ) : Prop :=
  IsPeriodMatrix Ω ∧
  ∃ N : Matrix (Fin g) (Fin g) ℂ, N.det ≠ 0 ∧ (∀ z, N *ᵥ z ∈ Λ → z ∈ periodLattice3 Ω) ∧ ∀ z ∈ periodLattice3 Ω,
    k • N *ᵥ z ∈ Λ

end Reduction24

end

section

open ArithBounds.AbelianVariety2 ArithBounds.Embedding6 ArithBounds.CoordinateBoundParameters
namespace Reduction24

open Matrix CategoryTheory

section
open AlgebraicGeometry

variable {K : AlgebraicIntermediateField} {A B : AbelianVariety4 K} {e : RationalAlgebraicClosure →+* ℂ} {U : A.X.left.Opens}
    {U' : B.X.left.Opens}
  {t : Fin (dimension2 A) → Γ(A.X.left, U)} {t' : Fin (dimension2 B) → Γ(B.X.left, U')}
  {u : (Fin (dimension2 A) → ℂ) →+ Abelian2.ComplexPoints2 A e} {u' : (Fin (dimension2 B) →
    ℂ) →+ Abelian2.ComplexPoints2 B e}

theorem exists_linear_of_algebraicHom {φ : AlgebraicPoints2 A →+ AlgebraicPoints2 B} (h : IsAlgebraicHom φ)
    (x : IsNormalizedComplexUniformization (U := U) t u)
    (x' : IsNormalizedComplexUniformization (U := U') t' u') :
      ∃ T : Matrix _ _ ℂ, ∀ z, valuation_controlled_extension h e rfl rfl (u z) = u' (T *ᵥ z) :=
  let ⟨_, k⟩ := Abelian2.exists_algebraic_matrix_lift h ⟨U, t, fun σ =>
    uniformization_embedding_transfer _ _ _ _ _ σ _ x⟩
    ⟨U', t', fun σ => uniformization_embedding_transfer _ _ _ _ _ σ _ x'⟩
  ⟨_, k e _ _ rfl rfl u u' x x'⟩

theorem normalizedUniformization_lattice {V} {s : Fin (dimension2 A) →
    _} {v : _ →+ Abelian2.ComplexPoints2 A e} (x : IsNormalizedComplexUniformization (U := U) t u)
    (y : IsNormalizedComplexUniformization (U := V) s v) : ∃ T : Matrix _ _ ℂ, ∀ z, u z = v (T *ᵥ z) := by
  refine (exists_linear_of_algebraicHom (is_algebraic_hom_id A) x y).imp fun T h z =>
    Eq.trans (Points2.ext ?_) (h z)
  have : representingMorphism (is_algebraic_hom_id A) = Limits.pullback.fst _ _ := base_change_hom_ext
    ((representing_morphism_over_base _).trans Limits.pullback.condition.symm) fun P =>
      (representing_morphism_on_points _ P).trans (quotient_local_point_fst _ _ _).symm
  change _ = baseChangePoint e rfl (u z) ≫ representingMorphism (is_algebraic_hom_id A)
  rw [this, quotient_local_point_fst]

theorem algebraicHom_of_linear [NumberField K] (x : IsNormalizedComplexUniformization (U := U) t u)
    (x' : IsNormalizedComplexUniformization (U := U') t' u')
    {T : Matrix (Fin (dimension2 B)) (Fin (dimension2 A)) ℂ} (k : ∀ z, u z = 0 →
      u' (T *ᵥ z) = 0) : ∃ φ : AlgebraicPoints2 A →+ AlgebraicPoints2 B,
      IsAlgebraicHom φ ∧ ∀ P z, Points2.mapPoints A e rfl P = u z →
        Points2.mapPoints B e rfl (φ P) = u' (T *ᵥ z) := by
  obtain ⟨ε, hε⟩ := oddChar.exists_algebraic_exp_pi_i_lift e
  obtain ⟨_, _, X, _, b⟩ := Abelian2.exists_compatible_torsion_model A hε rfl
  obtain ⟨_, _, Y, _, b'⟩ := Abelian2.exists_compatible_torsion_model B hε rfl
  obtain ⟨j, r, -⟩ := b.hAnalytic2
  obtain ⟨j', r', -⟩ := b'.hAnalytic2
  obtain ⟨_, _, v, N, y, -, hj⟩ := r.exp
  obtain ⟨_, _, v', N', y', N₀, hj'⟩ := r'.exp
  obtain ⟨J, hIndexJ⟩ := normalizedUniformization_lattice y x
  obtain ⟨J', hJ'⟩ := normalizedUniformization_lattice x' y'
  obtain ⟨f, hf⟩ : ∃ f : Abelian2.ComplexPoints2 A e →+ Abelian2.ComplexPoints2 B e, ∀ z,
    f (u z) = u' (T *ᵥ z) :=
    ⟨_, u.liftOfRightInverse_comp_apply _ (Function.rightInverse_surjInv x.surj)
      ⟨u'.comp T.mulVecLin.toAddMonoidHom, k⟩⟩
  obtain ⟨φ, a, c⟩ :=
    Abelian2.exists_algebraic_hom_of_equivariance f fun σ s =>
    r.linear_hom_commutes_with_galois r' Y.thetaRelation (N := N'⁻¹ * (J' * (T * (J * N)))) (fun a a' q => by
    rw [hj, hIndexJ, hf, hJ', hj', q, mulVec_mulVec, mulVec_mulVec, mulVec_mulVec, mulVec_mulVec,
      mul_nonsing_inv_cancel_left _ _ (Ne.isUnit N₀), Matrix.mul_assoc, Matrix.mul_assoc]) s
  exact ⟨φ, a, fun P z h => by rw [c, h, hf]⟩

theorem ext_of_torsion {φ ψ : AlgebraicPoints2 A →+ AlgebraicPoints2 B} (h : IsAlgebraicHom φ)
    (k : IsAlgebraicHom ψ)
    (z : ∀ P, IsOfFinAddOrder P → φ P = ψ P) : φ = ψ :=
  add_neg_eq_zero.1 (Abelian2.algebraic_hom_eq_zero_of_torsion (h.add k.neg2) fun P p =>
    add_neg_eq_zero.2 (z P p))

end

variable {g : ℕ} {κ : Type} [Fintype κ] [DecidableEq κ] {P P' : Matrix (Fin g) κ ℂ}
    {j j' : Matrix κ κ ℝ}

omit [DecidableEq κ] in
private theorem ofReal_matrix_mulVec (M : Matrix κ κ ℝ) (x : κ → ℝ) :
    (M.map ((↑) : ℝ → ℂ) *ᵥ fun i => (x i : ℂ)) = fun i => ((M *ᵥ x) i : ℂ) := by
  funext i
  simp [mulVec, dotProduct]

theorem intertwiner_iff_period_matrix_map (p : IsComplexStructure P j) (p' : IsComplexStructure P' j') {a : Matrix κ κ ℤ} :
    IntertwinesComplex j j' a ↔ ∃ T : Matrix (Fin g) (Fin g) ℂ, T * P = P' * a.map ((↑) : ℤ → ℂ) := by
  have cast : a.map ((↑) : ℤ → ℂ) = (a.map ((↑) : ℤ → ℝ)).map Complex.ofReal := by
    ext
    simp
  have mul : ∀ M N : Matrix κ κ ℝ, (M * N).map ((↑) : ℝ →
    ℂ) = M.map Complex.ofReal * N.map Complex.ofReal := fun M N =>
    Matrix.map_mul (f := Complex.ofRealHom)
  rw [IntertwinesComplex, cast]
  generalize a.map ((↑) : ℤ → ℝ) = c
  refine ⟨fun h => ?_, fun ⟨T, h⟩ => Matrix.ext_iff_mulVec.2 fun x => p'.2.1 ?_⟩
  · have key : ∀ x : κ → ℂ, P *ᵥ x = 0 → (P' * c.map Complex.ofReal) *ᵥ x = 0 := fun x hx => by
      have split : ∀ Q : Matrix (Fin g) κ ℂ, Q * j.map Complex.ofReal = Complex.I • Q →
          Q *ᵥ x = Q *ᵥ fun i => (((fun i => (x i).re) + j *ᵥ fun i => (x i).im) i : ℝ) :=
            fun Q q => by
        have : (fun i => (((fun i => (x i).re) + j *ᵥ fun i => (x i).im) i : ℝ) : κ → ℂ) =
            (fun i => ((x i).re : ℂ)) + j.map Complex.ofReal *ᵥ fun i => ((x i).im : ℂ) := by
          rw [ofReal_matrix_mulVec]
          funext i
          simp
        rw [this, mulVec_add, mulVec_mulVec, q, smul_mulVec, ← mulVec_smul, ← mulVec_add]
        congr 1
        funext i
        simp [mul_comm Complex.I]
      rw [split _ (by
        rw [Matrix.mul_assoc, ← mul, h, mul, ← Matrix.mul_assoc, p'.1, Matrix.smul_mul]),
        p.2.1 (a₂ := 0) (((split P p.1).symm.trans hx).trans (mulVec_zero P).symm)]
      exact mulVec_zero _
    choose R hR using fun k : Fin g => p.2.2 (Pi.single k 1)
    have right : P * (of fun i k => (R k i : ℂ)) = 1 := by
      ext i k
      exact (congrFun (hR k) i).trans (by simp [Pi.single_apply, one_apply])
    refine ⟨P' * c.map Complex.ofReal * of fun i k => (R k i : ℂ), Matrix.ext_iff_mulVec.2 fun x =>
      sub_eq_zero.1 ?_⟩
    rw [← mulVec_mulVec, ← mulVec_mulVec _ (P' * _), ← mulVec_sub]
    exact key _ (by rw [mulVec_sub, mulVec_mulVec, right, one_mulVec, sub_self])
  · simp only [← ofReal_matrix_mulVec, mulVec_mulVec]
    rw [← mulVec_mulVec, ← mulVec_mulVec, mulVec_mulVec, mulVec_mulVec, mul, mul,
      ← Matrix.mul_assoc,
      ← Matrix.mul_assoc, ← h, p'.1, Matrix.smul_mul, ← h, Matrix.mul_assoc, p.1, Matrix.mul_smul]

end Reduction24

end

section

open ArithBounds.AbelianVariety2 ArithBounds.IsArithmeticSubgroup
namespace Reduction24

open Matrix CategoryTheory

variable {K : AlgebraicIntermediateField2} {A B : AbelianVariety5 K} {e : AlgebraicClosureRat →+* ℂ} {g g' : ℕ}

abbrev IsAlgebraicPointsHom (φ : GeometricPoints2 A →+ GeometricPoints2 B) : Prop :=
  IsAlgebraicHom (A := Abelian2.toVariety4 A) (B := Abelian2.toVariety4 B) φ

private theorem points_injective :
    Function.Injective (Points4.mapPoints A e rfl : GeometricPoints2 A →+ _) :=
    map_points_injective_of_fields (Abelian2.toVariety4 A) e rfl

namespace AnalyticUniformization2

private theorem exists_analytic_lift2 (F : AnalyticUniformization2 A e g) (F' : AnalyticUniformization2 B e g')
    {φ : GeometricPoints2 A →+ GeometricPoints2 B}
    (h : IsAlgebraicPointsHom φ) : ∃ T : Matrix _ _ ℂ, ∀ P z, Points4.mapPoints A e rfl P = F.exp z →
      Points4.mapPoints B e rfl (φ P) = F'.exp (T *ᵥ z) := by
  have d := F.dim_eq
  have d' := F'.dim_eq
  subst d d'
  obtain ⟨T, k⟩ :=
    exists_linear_of_algebraicHom (A := Abelian2.toVariety4 A) (B := Abelian2.toVariety4 B) (e := e)
    (t := F.parameter) (t' := F'.parameter)
    (u := F.exp) (u' := F'.exp) h ⟨F.exponential.1, F.exponential.2, F.exponential.3, F.exponential.4⟩
    ⟨F'.exponential.1, F'.exponential.2, F'.exponential.3, F'.exponential.4⟩
  exact ⟨T, fun P z p => (extended_hom_on_geometric_points h rfl rfl P).symm.trans ((congrArg _ p).trans (k z))⟩

private theorem exists_hom_of_exp_kernel2 [NumberField K] (F : AnalyticUniformization2 A e g) (F' : AnalyticUniformization2 B e g')
    {T : Matrix _ _ ℂ}
    (k : ∀ z, F.exp z = 0 → F'.exp (T *ᵥ z) = 0) :
      ∃ φ : GeometricPoints2 A →+ GeometricPoints2 B, IsAlgebraicPointsHom φ ∧
      ∀ P z, Points4.mapPoints A e rfl P = F.exp z →
        Points4.mapPoints B e rfl (φ P) = F'.exp (T *ᵥ z) := by
  have d := F.dim_eq
  have d' := F'.dim_eq
  subst d d'
  exact algebraicHom_of_linear (A := Abelian2.toVariety4 A) (B := Abelian2.toVariety4 B) (u := F.exp) (u' :=
    F'.exp)
    ⟨F.exponential.1, F.exponential.2, F.exponential.3, F.exponential.4⟩ ⟨F'.exponential.1, F'.exponential.2, F'.exponential.3, F'.exponential.4⟩ k

variable (F : AnalyticUniformization2 A e g) (F' : AnalyticUniformization2 B e g) {a a' : Matrix (symplecticIndex g) (symplecticIndex g) ℤ}
    {φ φ' : GeometricPoints2 A →+ GeometricPoints2 B}

def TorsionCompatible (φ : GeometricPoints2 A →+ GeometricPoints2 B) (a : Matrix (symplecticIndex g) (symplecticIndex g) ℤ) : Prop :=
  ∀ q, φ (F.torsion q) = F'.torsion (a.map (↑) *ᵥ q)

private theorem torsionCompatible_of_analytic {T : Matrix _ _ ℂ} (h : T * F.period = F'.period * a.map ((↑) : ℤ → ℂ))
    (k : ∀ P z, Points4.mapPoints A e rfl P = F.exp z →
      Points4.mapPoints B e rfl (φ P) = F'.exp (T *ᵥ z)) : TorsionCompatible F F' φ a :=
  fun q => points_injective (e := e) (by
    rw [k _ _ (F.map_torsion q), F'.map_torsion, mulVec_mulVec, h, ← mulVec_mulVec]
    congr 2
    funext i
    simp [mulVec, dotProduct])

theorem exists_hom_of_complex_intertwiner [NumberField K] (h : IntertwinesComplex F.complex F'.complex a) :
    ∃ φ, IsAlgebraicPointsHom φ ∧ TorsionCompatible F F' φ a := by
  obtain ⟨T, hT⟩ := (intertwiner_iff_period_matrix_map F.riemann_form F'.riemann_form).1 h
  obtain ⟨φ, p, k⟩ := exists_hom_of_exp_kernel2 F F' (T := T) fun z hz => by
    obtain ⟨m, rfl⟩ := (F.kernel z).1 hz
    refine (F'.kernel _).2 ⟨a *ᵥ m, ?_⟩
    rw [mulVec_mulVec, hT, ← mulVec_mulVec]
    congr 1
    funext i
    simp [mulVec, dotProduct]
  exact ⟨φ, p, torsionCompatible_of_analytic F F' hT k⟩

theorem exists_intertwiner_of_hom (h : IsAlgebraicPointsHom φ) :
    ∃ a, IntertwinesComplex F.complex F'.complex a ∧ TorsionCompatible F F' φ a := by
  obtain ⟨T, k⟩ := exists_analytic_lift2 F F' h
  choose c hc using fun l : symplecticIndex g => (F'.kernel _).1 ((k 0 _ ((map_zero _).trans
    ((F.kernel _).2 ⟨Pi.single l 1, rfl⟩).symm)).symm.trans (by rw [map_zero, map_zero]))
  have hT : T * F.period = F'.period * (of fun i l => c l i).map ((↑) : ℤ → ℂ) := by
    ext i l
    simpa [mulVec, dotProduct, Pi.single_apply, mul_apply] using congrFun (hc l) i
  exact ⟨_, (intertwiner_iff_period_matrix_map F.riemann_form F'.riemann_form).2 ⟨T, hT⟩, torsionCompatible_of_analytic F F' hT k⟩

theorem exists_torsion_coords {P : GeometricPoints2 A} (h : IsOfFinAddOrder P) :
    ∃ (N : ℕ+) (m : symplecticIndex g → ℤ), F.torsion (fun i => m i / N) = P := by
  obtain ⟨n, n₀, hn⟩ := h.exists_nsmul_eq_zero
  obtain ⟨z, hz⟩ := F.exponential.surj (Points4.mapPoints A e rfl P)
  obtain ⟨m, hm⟩ := (F.kernel (n • z)).1 (by rw [map_nsmul, hz, ← map_nsmul, hn, map_zero])
  refine ⟨⟨n, n₀⟩, m,
    points_injective (e := e) ((F.map_torsion _).trans ((congrArg F.exp ?_).trans hz))⟩
  refine nsmul_right_injective n₀.ne' (Eq.trans ?_ hm.symm)
  beta_reduce
  rw [← mulVec_smul]
  congr 1
  funext i
  simp [mul_div_cancel₀ _ (Nat.cast_ne_zero.2 n₀.ne' : (n : ℂ) ≠ 0)]

variable {F F'}

theorem intertwinesGalois_iff (h : TorsionCompatible F F' φ a) (h' : TorsionCompatible F F' φ' a') (s : absoluteFixingGroup2 K) :
    Intertwines2 (F.law s) (F'.law s) a a' ↔ ∀ (N : ℕ+) (m : symplecticIndex g → ℤ),
      s • φ (F.torsion fun i => m i / N) = φ' (s • F.torsion fun i => m i / N) := by
  have div : ∀ (c : Matrix (symplecticIndex g) (symplecticIndex g) ℤ) (N : ℚ) (m : symplecticIndex g → ℤ),
      (c.map ((↑) : ℤ → ℚ) *ᵥ fun i => (m i : ℚ) / N) = fun i => ((c *ᵥ m) i : ℚ) / N :=
        fun c N m => by
    funext i
    simp [mulVec, dotProduct, add_div, Finset.sum_div, mul_div_assoc]
  have cast : ∀ (c : Matrix (symplecticIndex g) (symplecticIndex g) ℤ) (N : ℕ+) (m : symplecticIndex g → ℤ),
    (fun i => ((c *ᵥ m) i : ZMod N)) =
      (c.map ((↑) : ℤ → ProfiniteIntegers2)).map (· N) *ᵥ fun i => (m i : ZMod N) := fun c N m => by
    funext i
    simp [mulVec, dotProduct]
  have mul : ∀ (N : ℕ+) (x y : Matrix (symplecticIndex g) (symplecticIndex g) ProfiniteIntegers2),
    (x * y).map (· N) = x.map (· N) * y.map (· N) :=
    fun N x y => Matrix.map_mul (f := Pi.evalRingHom (fun N : ℕ+ => ZMod N) N)
  have key : ∀ (N : ℕ+) (m : symplecticIndex g → ℤ), s • φ (F.torsion fun i =>
    m i / N) = φ' (s • F.torsion fun i => m i / N) ↔
      (F'.law s * a.map ((↑) : ℤ → ProfiniteIntegers2)).map (· N) *ᵥ (fun i => (m i : ZMod N)) =
        (a'.map ((↑) : ℤ → ProfiniteIntegers2) * F.law s).map (· N) *ᵥ fun i => (m i : ZMod N) :=
          fun N m => by
    choose n hn using fun i => ZMod.intCast_surjective (((F.law s).map (· N) *ᵥ fun i =>
      (m i : ZMod N)) i)
    rw [(F.hGaloisAction s N m n).2 (funext hn).symm, h, h', div, div, F'.hGaloisAction, cast, cast,
      funext hn, mul,
      mul, mulVec_mulVec, ← mulVec_mulVec _ _ ((F.law s).map _)]
  simp only [key]
  refine ⟨fun k N m => by rw [show _ = _ from k], fun k => Matrix.ext fun i l => funext fun N => ?_⟩
  simpa [mulVec, dotProduct, Pi.single_apply] using congrFun (k N (Pi.single l 1)) i

private theorem left_inverse_of_matrix_inverse {b : Matrix (symplecticIndex g) (symplecticIndex g) ℤ} {ψ : GeometricPoints2 B →+ GeometricPoints2 A}
    (p : IsAlgebraicPointsHom φ)
    (q : IsAlgebraicPointsHom ψ) (h : TorsionCompatible F F' φ a) (k : TorsionCompatible F' F ψ b) (one : b * a = 1)
      (P : GeometricPoints2 A) :
    ψ (φ P) = P :=
  DFunLike.congr_fun (ext_of_torsion (q.comp p) (is_algebraic_hom_id _) fun P t => by
    obtain ⟨N, m, rfl⟩ := F.exists_torsion_coords t
    change ψ (φ _) = _
    rw [h, k, mulVec_mulVec, show b.map ((↑) : ℤ → ℚ) * a.map (↑) = (b * a).map (↑) from
      (Matrix.map_mul (f := Int.castRingHom ℚ)).symm, one,
        Matrix.map_one _ Int.cast_zero Int.cast_one, one_mulVec]
    rfl) P

end AnalyticUniformization2

open AnalyticUniformization2 in
theorem galois_descent_of_period_matrices : GaloisIntertwinerLifts := by
  intro K _ A B e g F F' a linear
  obtain ⟨φ, p, h⟩ := F.exists_hom_of_complex_intertwiner F' linear
  refine ⟨fun s => ?_, fun unit fixed => ?_⟩
  · obtain ⟨a', l', h'⟩ := F.exists_intertwiner_of_hom F' (is_algebraic_hom_galois_conjugate p s)
    exact ⟨a', l', (intertwinesGalois_iff h h' s).2 fun N m =>
      congrArg (s • φ ·) (inv_smul_smul s _).symm⟩
  obtain ⟨b, right, left⟩ := isUnit_iff_exists.1 unit
  have mul : ∀ x y : Matrix (symplecticIndex g) (symplecticIndex g) ℤ, x * y = 1 → x.map ((↑) : ℤ → ℝ) * y.map (↑) = 1 :=
    fun x y k =>
    (Matrix.map_mul (f := Int.castRingHom ℝ)).symm.trans
      (k ▸ Matrix.map_one _ Int.cast_zero Int.cast_one)
  obtain ⟨ψ, q, k⟩ := F'.exists_hom_of_complex_intertwiner F (a := b) (by
    rw [IntertwinesComplex, ← Matrix.mul_one (_ * F'.complex), ← mul a b right, ← Matrix.mul_assoc,
      Matrix.mul_assoc _ F'.complex, ← show _ = _ from linear, ← Matrix.mul_assoc, mul b a left,
        Matrix.one_mul])
  have smul : ∀ (s : absoluteFixingGroup2 K) P, φ (s • P) = s • φ P := fun s P => by
    have := ext_of_torsion (is_algebraic_hom_galois_conjugate p s⁻¹) p fun P t => by
      obtain ⟨N, m, rfl⟩ := F.exists_torsion_coords t
      change s⁻¹ • φ (s⁻¹⁻¹ • _) = φ _
      rw [inv_inv, ← (intertwinesGalois_iff h h s).1 (fixed s), inv_smul_smul]
    have : s⁻¹ • φ (s⁻¹⁻¹ • P) = φ P := DFunLike.congr_fun this P
    rw [← this, inv_inv, smul_inv_smul]
  have one := left_inverse_of_matrix_inverse p q h k left
  have two := left_inverse_of_matrix_inverse q p k h right
  have smul4 : ∀ (s : absoluteFixingGroup2 K) P, ψ (s • P) = s • ψ P :=
    fun s P => by rw [← two P, ← smul, one, one]
  obtain ⟨f, hf⟩ :=
    exists_descended_morphism (A := Abelian2.toVariety4 A) (B := Abelian2.toVariety4 B) (φ := φ) ⟨p, smul⟩
  obtain ⟨f', hf'⟩ :=
    exists_descended_morphism (A := Abelian2.toVariety4 B) (B := Abelian2.toVariety4 A) (φ := ψ) ⟨q, smul4⟩
  refine ⟨⟨f, f', over_hom_ext_geometric_points (A := Abelian2.toVariety4 A) (B := Abelian2.toVariety4 A) fun P =>
    ?_,
    over_hom_ext_geometric_points (A := Abelian2.toVariety4 B) (B := Abelian2.toVariety4 B) fun P => ?_⟩, φ, hf,
      h⟩
  · rw [← Category.assoc, ← hf, ← hf', Category.comp_id]
    exact congrArg _ (one P)
  · rw [← Category.assoc, ← hf', ← hf, Category.comp_id]
    exact congrArg _ (two P)

end Reduction24

end
