/- Reading edition
Packages families of admissible data with height bounds and reduced bases, then proves
that reindexing preserves the required coefficient and section bounds.
-/

module
public import P.Arithmetic.W.WeightedChartLineFrames
public import P.Arithmetic.B.BoundedFamiliesOfPluricanonicalBases
public import P.Arithmetic.B.BranchLabelAndParameterRealization
public import P.Arithmetic.H.HeightConductorEliminationFramework
import P.Arithmetic.C.ConductorBoundsForSmallPrimeEnlargement

@[expose] public section

noncomputable section

open NumberField IsDedekindDomain Module StatementData Polynomial IntermediateField coordinateData.V FunctionFields
open scoped Polynomial.Bivariate

namespace ArithmeticCore.FrobeniusProjectiveFiltration

variable {s : WeightedBasisSetup} {d : ℕ}

structure BoundedDatumFamily (s : WeightedBasisSetup) (d : ℕ) (Ω : Type) : Type 1 where
  exists_bounded_coeffs_det_ne_zero : s.σ.Γ → ExtendedGridPoint s.σ.g d
  X : Ω → Datum3 s.σ.g d
  J : Ω → ℝ
  e : ∀ o, Fin (gridDimension s.σ.g d) → (X o).K
  C : ∀ o, ChartFrameData exists_bounded_coeffs_det_ne_zero (X o) (e o)
  size_le : ∀ o, (X o).size ≤ J o
  admissible : ∀ o, (X o).IsIntegralSpanningBasis (J o) (e o)
  coeffInt : ∀ i, (fun o => (C o).π.coeff i) ∈ heightControlledRing (fun o => (X o).F) J
  value_mem_filtration : ∀ i, (fun o => (C o).a i) ∈ heightControlledRing (fun o => (X o).F) J

abbrev BoundedDatumFamily.coefficientRing {Ω : Type} (V : BoundedDatumFamily s d Ω) : Type := heightControlledRing (fun o => (V.X o).F) V.J

abbrev BoundedDatumFamily.value2 {Ω : Type} (V : BoundedDatumFamily s d Ω) (o : Ω) : V.coefficientRing →+* (V.X o).F :=
  heightControlledRing.value2 o

structure ReducedBasisFamily (hT : ChartTreeHypotheses) (s : WeightedBasisSetup) (d : ℕ) (Ω : Type) : Type 1 extends BoundedDatumFamily s d Ω where
  f : ∀ o, WeightedBasisIndex s.σ.g → (X o).K
  lam : Ω → WeightedBasisIndex s.σ.g → ℝ
  transferCost : ℕ
  patchState : ℝ
  reduced : ∀ o (k : PluricanonicalIndex s.σ.g), IsReducedBasis ((X o).indexedComponent k.1) (((C o).selectedLineFrames hT).levelLattice ((X o).indexedComponent k.1) k.1)
    (((C o).selectedLineFrames hT).norm s.nodeErrorBound k.1) (transferCost * ((discr (X o).F).natAbs : ℝ) ^ transferCost) (fun a => f o ⟨k, a⟩)
    fun a => lam o ⟨k, a⟩
  bounded : ∀ i, BoundedSectionFamily X J e (exists_bounded_coeffs_det_ne_zero s.σ.baseChart) i.1.1 fun o => f o i
  coeffMem2 : ∀ o i, 0 < lam o i
  valuePos : ∀ o i, |Real.log (lam o i)| ≤ patchState * J o

theorem Datum3.one_le_size {g : ℕ} (X : Datum3 g d) : 1 ≤ X.size :=
  one_le_conductor_size _

theorem Datum3.log_discriminant_le_size {g : ℕ} (X : Datum3 g d) : ArithmeticCore.HeightElimination.onePlusLogAbsDiscriminant X.F ≤ X.size :=
  one_add_log_discr_le_conductor_size _

theorem BoundedDatumFamily.one_le_bound3 {Ω : Type} (V : BoundedDatumFamily s d Ω) (o : Ω) : 1 ≤ V.J o :=
  (V.X o).one_le_size.trans (V.size_le o)

theorem le_one_mul_max_one (a : ℝ) : a ≤ 1 * max 1 a := by
  rw [one_mul]
  exact le_max_right _ _

private def heightControlledRing.reindexRingHom {Ω Ω' : Type*} {F : Ω → Type} [∀ o, Field (F o)] [∀ o, NumberField (F o)]
    {H : Ω → ℝ} (φ : Ω' → Ω) {H' : Ω' → ℝ} (C : ℝ) (hH : ∀ o, H (φ o) ≤ C * max 1 (H' o)) :
    heightControlledRing F H →+* heightControlledRing (fun o => F (φ o)) H' where
  toFun x := ⟨fun o => x.1 (φ o), heightControlledRing.mem_of_reindex φ C hH x.2⟩
  map_one' := rfl
  map_mul' _ _ := rfl
  map_zero' := rfl
  map_add' _ _ := rfl

theorem rationalFamilyRing.mem_of_reindex {Ω Ω' : Type*} {F : Ω → Type} [∀ o, Field (F o)] [∀ o, NumberField (F o)]
    {H : Ω → ℝ} {K : Ω → Type} [∀ o, Field (K o)] [∀ o, Algebra (F o) (K o)] {x y : ∀ o, K o}
    (φ : Ω' → Ω) {H' : Ω' → ℝ} (C : ℝ) (hH : ∀ o, H (φ o) ≤ C * max 1 (H' o)) {w : ∀ o, K o}
    (hw : w ∈ rationalFamilyRing F H x y) :
    (fun o => w (φ o)) ∈ rationalFamilyRing (fun o => F (φ o)) H' (fun o => x (φ o)) (fun o => y (φ o)) := by
  obtain ⟨P, Q, h⟩ := hw
  set ψ := heightControlledRing.reindexRingHom (F := F) φ C hH
  have hRealization : ∀ (R : (heightControlledRing F H)[X][Y]) o, evalBivariateAt (fun o => x (φ o)) (fun o => y (φ o)) o
      (R.map (mapRingHom ψ)) = evalBivariateAt x y (φ o) R := fun R o => by
    simp only [evalBivariateAt_eq, Polynomial.map_map, Polynomial.mapRingHom_comp]
    rfl
  exact ⟨P.map (mapRingHom ψ), Q.map (mapRingHom ψ), fun o => by rw [hRealization, hRealization]; exact h (φ o)⟩
theorem BoundedSectionFamily.comap2 {g : ℕ} {Ω Ω' : Type} {X : Ω → Datum3 g d} {J : Ω → ℝ}
    {e : ∀ o, Fin (gridDimension g d) → (X o).K} {c : ℕ} {la : Fin 3 → Fin (gridDimension g d) → Fin (c + 1)} {k : ℕ}
    {t : ∀ o, (X o).K} (h : BoundedSectionFamily X J e la k t) (φ : Ω' → Ω) :
    BoundedSectionFamily (fun o => X (φ o)) (fun o => J (φ o)) (fun o => e (φ o)) la k fun o => t (φ o) :=
  ⟨fun o => h.mem (φ o), rationalFamilyRing.mem_of_reindex φ 1 (fun _ => le_one_mul_max_one _) h.bounded⟩

def BoundedDatumFamily.comap2 {Ω Ω' : Type} (V : BoundedDatumFamily s d Ω) (φ : Ω' → Ω) : BoundedDatumFamily s d Ω' where
  exists_bounded_coeffs_det_ne_zero := V.exists_bounded_coeffs_det_ne_zero
  X o := V.X (φ o)
  J o := V.J (φ o)
  e o := V.e (φ o)
  C o := V.C (φ o)
  size_le o := V.size_le (φ o)
  admissible o := V.admissible (φ o)
  coeffInt i := heightControlledRing.mem_of_reindex (F := fun o => (V.X o).F) (H' := fun o => V.J (φ o))
    (x := fun o => (V.C o).π.coeff i) φ 1 (fun _ => le_one_mul_max_one _) (V.coeffInt i)
  value_mem_filtration i := heightControlledRing.mem_of_reindex (F := fun o => (V.X o).F) (H' := fun o => V.J (φ o))
    (x := fun o => (V.C o).a i) φ 1 (fun _ => le_one_mul_max_one _) (V.value_mem_filtration i)

def ReducedBasisFamily.comap2 {hT : ChartTreeHypotheses} {Ω Ω' : Type} (V : ReducedBasisFamily hT s d Ω) (φ : Ω' → Ω) :
    ReducedBasisFamily hT s d Ω' where
  toBoundedDatumFamily := V.toBoundedDatumFamily.comap2 φ
  f o := V.f (φ o)
  lam o := V.lam (φ o)
  transferCost := V.transferCost
  patchState := V.patchState
  reduced o := V.reduced (φ o)
  bounded i := (V.bounded i).comap2 φ
  coeffMem2 o := V.coeffMem2 (φ o)
  valuePos o := V.valuePos (φ o)

structure WeightedBasisSetup.Admissible5 (s : WeightedBasisSetup) : Prop where
  injective10 : s.β.BranchWeightBounds
  remove_basic_tensor : s.β.HasEntropyCost
  injective : Function.Injective (Sum.elim (fun powAct : s.σ.Γ × Fin 3 => s.σ.s powAct.1 powAct.2) s.basis)
  ne : ∀ l i, s.β.branchLabel l ≠ s.basis i

end ArithmeticCore.FrobeniusProjectiveFiltration
