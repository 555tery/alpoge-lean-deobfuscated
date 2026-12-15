/- Reading edition
Defines the absolute frame structure, intermediate tangent-vector and rational-row
statements, and step-by-step reduction propositions, then packages them into a master
hypothesis structure to assemble explicit height and tangent inequalities.
-/

import P.Arithmetic.T.TangentBoundsCoreDefinitions

noncomputable section

namespace ArithmeticCore.TangentBounds

open StatementData NumberField Height MvPolynomial Module Matrix ArithmeticCore.V ArithmeticCore.V.Vojta ArithmeticCore.V.Vojta.Field ArithmeticCore.V.AbcCriteria
open ArithmeticCore.V.AbcCriteria.Compatibility ArithmeticCore.V.Main7
open Fintype (card)

def coord2 (X : GaussianRayAgreement) : Fin (X.m + X.s) → X.K := X.y ∘ finSumFinEquiv.symm

structure AbsoluteFrame (X : GaussianRayAgreement) where
  shiftDerivation : Basis (Fin (X.m + X.s)) X.K (Derivation ℚ X.K X.K)
  basis : IsTranscendenceBasis (⊥ : IntermediateField ℚ X.K) (coord2 X)
  fg : (⊤ : IntermediateField (⊥ : IntermediateField ℚ X.K) X.K).FG
  fgTop : (⊤ : IntermediateField ℚ X.K).FG
  dual : ∀ i j, shiftDerivation i (coord2 X j) = if i = j then 1 else 0
  vertical : ∀ a, shiftDerivation (Fin.natAdd X.m a) = X.D a

abbrev AbsoluteFrame.chart2 {X : GaussianRayAgreement} (A : AbsoluteFrame X) : GaussianRayAgreement where
  K := X.K
  κ := ⊥
  finiteSet := IntermediateField.fg_bot
  fg := A.fg
  s := X.m + X.s
  T := coord2 X
  basis := A.basis
  D := A.shiftDerivation
  vertical i x hx := by
    obtain ⟨q, rfl⟩ := IntermediateField.mem_bot.1 hx
    exact (A.shiftDerivation i).map_algebraMap q
  dual := A.dual
  γ := Empty
  ι := X.γ ⊕ X.ι
  c := Empty.elim
  w := Sum.elim X.c X.w
  m := 0
  j := Fin.elim0
  z := X.z
  isLocal := X.isLocal
  mem := ⟨fun k => k.elim, Sum.rec X.mem.1 X.mem.2.1, fun i => by
    unfold coord2
    rcases h : finSumFinEquiv.symm i with k | a
    · simpa [h, GaussianRayAgreement.y] using X.mem.1 (X.j k)
    · simpa [h, GaussianRayAgreement.y] using X.mem.2.2 a⟩

def ExistsAbsoluteFrame : Prop := ∀ (X : GaussianRayAgreement) (g : ℕ), X.Size2 g → ∃ A : AbsoluteFrame X, A.chart2.Size2 (2 * g) ∧
  IsTranscendenceBasis ℚ X.y ∧ ∀ (R : Type) [CommRing R] (φ : X.K → R) (e : ℕ),
    (Exceptional2 e (φ ∘ A.chart2.y) ↔ Exceptional2 e (φ ∘ X.y)) ∧
      ∀ f, AlgOfSize2 e (φ ∘ A.chart2.y) f ↔ AlgOfSize2 e (φ ∘ X.y) f

def BlockRowDetFormula : Prop := ∀ (F : Type) [Field F] (m s : ℕ) (k : Fin m) (d : Fin m → F)
  (M : Matrix (Fin (m + s)) (Fin (m + s)) F) (c : Fin s → F),
  (∀ i ≠ k, ∀ r, M r (Fin.castAdd s i) = if r = Fin.castAdd s i then d i else 0) →
  (∀ b, M (Fin.castAdd s k) (Fin.natAdd m b) + ∑ a, c a * M (Fin.natAdd m a) (Fin.natAdd m b) = 0) →
    M.det = (∏ i ∈ Finset.univ.erase k, d i) * (M.submatrix (Fin.natAdd m) (Fin.natAdd m)).det *
      (M (Fin.castAdd s k) (Fin.castAdd s k) + ∑ a, c a * M (Fin.natAdd m a) (Fin.castAdd s k))

def RationalRowExtension : Prop := ∀ (Φ κ τ : Type) [Fintype Φ] [Fintype κ] [Fintype τ] (E : Finset Nat.Primes) (Λ : ℝ)
  (f : Φ → ℚ) (m : Φ → τ → ℚ) (h : Φ → κ → ℚ), RationalRowValuationBounds E Λ f m →
  (∀ k w, ∃ c : τ → ℚ, ∀ φ, placeNorm w (h φ k + ∑ a, c a * m φ a) ≤ bound Λ w) →
    ∃ c : κ → τ → ℚ, RationalRowValuationBounds E (Λ + card τ) f fun φ => Sum.elim (fun k => h φ k + ∑ a, c k a * m φ a) (m φ)

def SmallOfKernelExpansion : Prop := ∀ (F ι Φ τ : Type) [Field F] [NumberField F] [Fintype ι] [Fintype Φ] [Fintype τ] (N : ℕ)
  (E : Finset Nat.Primes) (Λ : ℝ) (x : ι → F) (ℓ : ι → τ → F) (f : Φ → ℚ) (m : Φ → τ → ℚ) (e : Matrix τ τ ℚ), 0 < N →
  (∀ l, x l ≠ 0) → (∀ φ, f φ ≠ 0) → (∀ q : Nat.Primes, (q : ℕ) ∣ N → q ∈ E) → (RationalRowValuationBounds E Λ f fun φ => e *ᵥ m φ) →
  (∀ l, LocalCoefficientRepresentationBounds N (x l) (ℓ l) (fun φ => (f φ : F)) fun φ a => (m φ a : F)) →
    Small2 (Λ + 2 * N + card Φ) x fun a l => N * ∑ b, (e a b : F) * (x l * ℓ l b)

def ramifiedPlaceUniformizerBound : Prop := ∀ (F : Type) [Field F] [NumberField F] (w : FinitePlace F),
  ∃ π : F, w π = (Ideal.absNorm w.maximalIdeal.asIdeal : ℝ)⁻¹

variable (G : ℕ → ℕ)

def LocalRowLiftBound : Prop := ∀ (X : GaussianRayAgreement) (A : AbsoluteFrame X) (Φ : Finset X.K) (g : ℕ) (J : ℝ), X.Admissible4 g (G g) J →
  X.RepresentsWithOpposite g Φ → ∀ k : Fin X.m, ∃ t : ℚ, t ≠ 0 ∧ ∀ w, ∃ c : Fin X.s → ℚ, ∀ f ∈ Φ,
    placeNorm w (t * X.row A.shiftDerivation f (Fin.castAdd X.s k) + ∑ a, c a * X.row X.D f a) ≤ bound (J / (g + 1)) w

def InvertibleRationalRowBound : Prop := ∀ (X : GaussianRayAgreement) (A : AbsoluteFrame X) (E : Finset Nat.Primes) (Φ : Finset X.K) (g : ℕ) (J : ℝ),
  X.StronglyAdmissible G g J → IsAdmissible8 g X.y Φ → (∀ f ∈ Φ, f ≠ 0) → ∃ e : Matrix (Fin (X.m + X.s)) (Fin (X.m + X.s)) ℚ, e.det ≠ 0 ∧
    RationalRowValuationBounds E (mass2 E + J / (g + 1)) (fun f : Φ => X.z.val f) fun f : Φ => e *ᵥ X.row A.shiftDerivation f

def SpecializedDerivationEstimates : Prop := ∀ (E : IndependentParameterField) [DecidableEq E.τ] (g : ℕ) (ι F : Type) [Fintype ι] [Field F] (x : ι → E.K)
  (D : E.τ → Derivation ℚ E.K E.K) (z : RationalPoint2 E.K F), IsTranscendenceBasis ℚ E.y →
  (∀ i j, D i (E.y j) = if i = j then 1 else 0) → E.StructuralData g x → ContainsAlgebraicElementsOfSize (G g) E.y z →
    (∀ a l, z.val (D a (x l) / x l) = z.val (D a (x l)) / z.val (x l)) ∧
    (∀ a, TangentToBoundedRelations g (z.val ∘ x) fun l => z.val (D a (x l))) ∧
      ExceptionalOrIndependentColumns g (G g) (z.val ∘ x) fun a l => z.val (D a (x l))

def SpecializedTangentFrame : Prop := ∀ (X : GaussianRayAgreement) (g : ℕ) (J : ℝ) (ι F : Type) [Fintype ι] [Field F] [NumberField F] (x : ι → F)
  (α : ι → Fin (finrank ℚ F + 1) → X.ι), X.StronglyAdmissible G g J → card ι ≤ g → finrank ℚ F ≤ g → (∀ l, x l ≠ 0) →
  (∀ l k, X.z.val (X.w (α l k)) = (minpoly ℚ (x l)).coeff k) → HasSmallTangentFrame g (G g) (J / (g + 1)) x

def LowHeightExceptionalEquiv : Prop := ∀ (g : ℕ) (F : Type) [Field F] [NumberField F] (x : F),
  (finrank ℚ F ≤ g → ht x ≤ g → Exceptional2 (G g) fun _ : Fin 1 => x) ∧
    ((Exceptional2 g fun _ : Fin 1 => x) → ht x ≤ G g)

def LogHeightRadicalDiscriminantBound : Prop := ∀ (g : ℕ) (F : Type) [Field F] [NumberField F] (a : F), finrank ℚ F ≤ g → a ≠ 0 → a ≠ 1 →
  logHeight₁ a ≤ (∑ᶠ (w : FinitePlace F) (_ : w a ≠ 1 ∨ w (1 - a) ≠ 1), importedCharts.logNorm2 w) + Real.log |(discr F : ℝ)| +
    logHeight₁ a / (g + 1) + G g

def AbsoluteFrameReduction : Prop := DualDerivationsExist → LogJacobianBounds.DerivationBasisExtensionality → Assumptions2.DerivationBasisExpansion → ExistsAbsoluteFrame
def KernelSmallReduction : Prop := FinitePlaceRamificationDiscriminantBounds → SmallOfKernelExpansion
def LocalRowLiftReduction : Prop := BlockRowDetFormula → AbcCriteria.stages2.ProductFormulaProperties → ∀ G G', Lift G G' → Size2.BoxEstimates G → PlaceResidueProperties G →
  ChartLiftStatement G → LocalRowLiftBound G'
def RationalRowBoundReduction : Prop := AdmissibleSpecializationTransfer → Main7.stages2.ExistsRepresentingFamily → RationalRowExtension → ∀ G G', Lift G G' →
  PlaceResidueProperties G → LocalRowLiftBound G → Main7.Compatibility.RationalRowTransformBound G → InvertibleRationalRowBound G'
def SpanningSpecializationReduction : Prop := LogJacobianBounds.DualDerivationsExist2 → LogJacobianBounds.DerivationBasisExtensionality → ∀ G G', Lift G G' → Size2.BoxEstimates G →
  Size2.BoundedLinearSystemSolution G → SpecializedDerivationEstimates G'
def SpecializedTangentFrameReduction : Prop := AdmissibleSpecializationTransfer → ExistsAbsoluteFrame → SmallOfKernelExpansion → ∀ G G', Lift G G' → Size2.BoxEstimates G → PlaceResidueProperties G →
  Main7.Compatibility.SimpleRootTowerLift G → HeightTransfer2.UniformKernelSeriesExpansion G → InvertibleRationalRowBound G → SpecializedDerivationEstimates G → SpecializedTangentFrame G'
def LowHeightEquivReduction : Prop := Main7.Compatibility.MinpolyCoefficientHeightBound → ∀ G G', Lift G G' → Lang2.ImplicitDerivativeHeightBound G → LowHeightExceptionalEquiv G'
def ArithmeticTransferStatement : Prop := SubstMap.ExistsUniversallyAdmissibleSpecialization → Main7.Compatibility.MinpolyCoefficientHeightBound → ∀ G H G', Good G → (∀ b, G b ≤ H b) →
  Lift H G' → RationalExtensionExistence G H → SpecializedTangentFrame G → LowHeightExceptionalEquiv H → SmallTangentFrameBound G'
def SingleTangentBoundReduction : Prop := FinitePlaceRamificationDiscriminantBounds → ∀ G G', Lift G G' → LowHeightExceptionalEquiv G → SmallTangentFrameBound G → SingleTangentLogSumBound G'
def HeightTransferFromQuotientBound : Prop := FinitePlaceRamificationDiscriminantBounds → ∀ G G', Lift G G' → QuotientHeightBound G → SingleTangentLogSumBound G → ProjectiveTangentHeightBound G'
def LocalBoundFromDiscriminantAndUniformizer : Prop := FinitePlaceRamificationDiscriminantBounds → ramifiedPlaceUniformizerBound → ∀ G, SmallTangentFrameBound G → MultilinearTangentBound G
def HeightConductorReduction : Prop := ∀ G G', Lift G G' → SingleTangentLogSumBound G → LogHeightRadicalDiscriminantBound G'

structure AuxiliaryParameterEstimates : Prop where
  absolute : AbsoluteFrameReduction
  relation_fiber_bound_holds : BlockRowDetFormula
  baseInput8 : RationalRowExtension
  splitGadgetPolynomial : KernelSmallReduction
  exists_bounded_uniformizer_quotient : ramifiedPlaceUniformizerBound
  lifts : LocalRowLiftReduction
  pole : RationalRowBoundReduction
  derivJacobian : SpanningSpecializationReduction
  deep : SpecializedTangentFrameReduction
  low : LowHeightEquivReduction
  bridge : ArithmeticTransferStatement
  tautological : SingleTangentBoundReduction
  tensorInput2 : HeightTransferFromQuotientBound
  tensor : LocalBoundFromDiscriminantAndUniformizer

theorem arithmetic_estimates_after_four_jumps {G : ℕ → ℕ} (s : AuxiliaryParameterEstimates) (k : CountingPrerequisites) (l : LocalEstimatePrerequisites) (g : GlobalReductionPrerequisites) (h₀ : Good G)
    (jump_iterate_property : HoldsAbove G StrongArithmeticEstimates) : HoldsAbove (jump2^[4] G) fun H =>
      SmallTangentFrameBound H ∧ SingleTangentLogSumBound H ∧ ProjectiveTangentHeightBound H ∧ MultilinearTangentBound H := by
  have t : HoldsAbove G^[99 ^ 0] StrongArithmeticEstimates := jump_iterate_property
  have h₁ := h₀.jump2
  have h₃ := h₁.jump2.jump2
  have li := h₀.holds_above_succ_of_lift 0 fun _ h => s.lifts s.relation_fiber_bound_holds k.slot_optional_label_card_le _ _ h (t.at h₀ 0).toChartAtlas.1.1 (t.at h₀ 0).toChartAtlas.2.1
    (t.at h₀ 0).toChartAtlas.1.2.2.2.2.2.1
  have ta := h₀.holds_above_succ_of_lift 0 fun _ h => s.derivJacobian k.hDualDerivations k.ext _ _ h (t.at h₀ 0).toChartAtlas.1.1 (t.at h₀ 0).toChartAtlas.1.2.1
  have lo := h₀.holds_above_succ_of_lift 0 fun _ h => s.low g.minpoly _ _ h (t.at h₀ 0).weak.hSections5
  have polyOfCoeffs := h₀.holds_above_succ_of_lift 1 fun _ h => s.pole l.mono l.level s.baseInput8 _ _ h (t.at h₀ 1).toChartAtlas.2.1 (li.at h₀ 1)
    (t.at h₀ 1).pole
  have de := h₀.holds_above_succ_of_lift 2 fun _ h => s.deep l.mono (s.absolute k.dual k.ext k.expansion) (s.splitGadgetPolynomial k.above) _ _ h
    (t.at h₀ 2).toChartAtlas.1.1 (t.at h₀ 2).toChartAtlas.2.1 (t.at h₀ 2).toChartAtlas.2.2.2.2.2.2.2.2.2.2.2.2.1
    (t.at h₀ 2).toChartAtlas.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1 (polyOfCoeffs.at h₀ 2) (ta.at h₀ 2)
  replace lo := ((lo.next h₀).next h₁).next h₁.jump2
  have t₃ := ((t.next h₀).next h₁).next h₁.jump2
  have d := h₃.holds_above_succ_of_lift 0 fun _ h => s.bridge g.base g.minpoly _ _ _ h₁
    (fun b => (h₁.le_jump b).trans (h₁.jump2.le_jump b)) h (((t.next h₀).at h₁ 0).adjoin h₁ _ fun _ => le_rfl)
    ((de.next h₀).at h₁ 0) (lo.at h₃ 0)
  have u := h₃.holds_above_succ_of_lift 1 fun _ h => s.tautological k.above _ _ h (lo.at h₃ 1) (d.at h₃ 1)
  have c := h₃.holds_above_succ_of_lift 2 fun _ h => s.tensorInput2 k.above _ _ h (t₃.at h₃ 2).toChartAtlas.1.2.2.1 (u.at h₃ 2)
  exact fun H le => ⟨(d.next h₃) H le, (u.next h₃) H le, (c.next h₃) H le,
    s.tensor k.above s.exists_bounded_uniformizer_quotient _ ((d.next h₃) H le)⟩

theorem explicit_inequalities_of_prerequisites (s : AuxiliaryParameterEstimates) (k : CountingPrerequisites) (l : LocalEstimatePrerequisites) (g : GlobalReductionPrerequisites) (j : GrowthAmplificationComputable) (e : StrongExplicitBoundStatement) :
    ExplicitInequalities2 :=
  have c : ∀ G : ℕ → ℕ, Computable G → Computable (jump2^[4] G) := fun _ h => j _ (j _ (j _ (j _ h)))
  ⟨c _ e.2.1, arithmetic_estimates_after_four_jumps s k l g e.1 e.2.2 const fun _ => Nat.le_refl _⟩

end ArithmeticCore.TangentBounds
