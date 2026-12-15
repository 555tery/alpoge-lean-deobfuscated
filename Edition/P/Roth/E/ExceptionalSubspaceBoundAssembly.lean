/- Reading edition
Combines exceptional subspace and rigid height statements with small normal estimates and
computability hypotheses to derive bounds with explicit dimension-dependent constants.
-/

module
public import P.Roth.C.ComputableSubspaceBoundAssembly
public import P.Roth.S.SubspaceHeightAndMinimaConditions

@[expose] public section

noncomputable section
namespace ArithmeticCore.Roth2.Subspace2
open NumberField

def RigidSubspaceHeightBound3 : Prop :=
  ∀ (n R : ℕ) (K : Type) [Field K] [NumberField K] (L : Fin R → Fin n → K)
    (U : Submodule K (Fin n → K)), ImportedIsRigid L U → subspaceHeight U ≤ (4 : ℝ) ^ n * n * (listHeight2 L + n)

def SubspaceExceptionalAlternative (A : ℕ → ℕ → ℕ → ℕ → ℕ) : Prop :=
  ∀ n R d t : ℕ, 2 ≤ n → ∀ (K : Type) [Field K] [NumberField K], Module.finrank ℚ K = d →
    ∀ (L : Fin R → Fin n → K) (T : Finset (FinitePlace K))
      (archIndex : InfinitePlace K → Fin n → Fin R) (finiteIndex3 : FinitePlace K → Fin n → Fin R), PlacewiseLinearIndependent L T archIndex finiteIndex3 →
    ∀ x : Fin n → K, x ≠ 0 →
      lhs L T archIndex finiteIndex3 x ≤ relativeMultiplicativeHeight x ^ (-((n : ℝ) + 1 / ((t : ℝ) + 1))) → (A n R d t : ℝ) * subspaceHeightParameter L T < absoluteLogProjectiveHeight x →
      (∃ r, L r ≠ 0 ∧ L r ⬝ᵥ x = 0) ∨ ∃ U : Submodule K (Fin n → K), ImportedIsRigid L U ∧ x ∈ U

def ExceptionalSubspaceFromMinima : Prop :=
  ∀ (G : ℕ → ℕ → ℕ → ℕ → ℕ → ℕ) (C₃ C₇ Cₛ : ℕ → ℕ → ℕ → ℕ) (exponentFn : ℕ → ℕ), SuccessiveMinimaExist →
    SuccessiveMinimaProductBound C₃ → MinimaGapImpliesWedgeRigidity C₇ → IntegralFormScalingBound Cₛ → IntegralVectorScalingBound exponentFn → WedgeHeightBound2 G →
    SubspaceExceptionalAlternative (exceptionalSubspaceThreshold G C₃ C₇ Cₛ exponentFn)

def subspaceCountBound (n : ℕ) : ℕ := 4 ^ n * (n + 1) ^ 2

theorem subspace_gap_split {A : ℕ → ℕ → ℕ → ℕ → ℕ} (hE : SubspaceExceptionalAlternative A)
    (hBalance : RigidSubspaceHeightBound3) (hN : SmallNormalToProperSubspace) (hDivAux : HeightAndSuccessiveMinimaProperties) :
    UniformSubspaceTwoConstantBound A subspaceCountBound := by
  intro n R d t hn K _ _ hd L T archIndex finiteIndex3 hF x hx hl hA
  have h7 : 0 ≤ listHeight2 L := (hDivAux.2.2.2.2.2.2.1 K n R L T).2.2.1
  have hB : (subspaceCountBound n : ℝ) = 4 ^ n * ((n : ℝ) + 1) ^ 2 := by
    unfold subspaceCountBound
    push_cast
    ring
  have hOneLeFourPow : (1 : ℝ) ≤ 4 ^ n := one_le_pow₀ (by norm_num)
  have hnNonneg : (0 : ℝ) ≤ n := Nat.cast_nonneg n
  rcases hE n R d t hn K hd L T archIndex finiteIndex3 hF x hx hl hA with ⟨r, hr0, hr⟩ | ⟨U, hU, hxU⟩
  · refine ⟨L r, hr0, hr, ?_⟩
    obtain ⟨h1, h2⟩ := hDivAux.2.2.2.2.2.1 K n R L r hr0
    rw [hB]
    have h4 : (1 : ℝ) ≤ 4 ^ n * ((n : ℝ) + 1) ^ 2 := by nlinarith
    nlinarith
  · obtain ⟨y, hy0, hyU, hyh⟩ := hN n K U hU.2.1
    refine ⟨y, hy0, hyU x hxU, ?_⟩
    have h2 := hBalance n R K L U hU
    rw [hB]
    have key : (n : ℝ) * (listHeight2 L + n) ≤ ((n : ℝ) + 1) ^ 2 * (1 + listHeight2 L) := by
      nlinarith [mul_nonneg (mul_nonneg hnNonneg hnNonneg) h7, mul_nonneg hnNonneg h7]
    calc absoluteLogProjectiveHeight y ≤ subspaceHeight U := hyh
      _ ≤ 4 ^ n * n * (listHeight2 L + n) := h2
      _ = 4 ^ n * ((n : ℝ) * (listHeight2 L + n)) := by ring
      _ ≤ 4 ^ n * (((n : ℝ) + 1) ^ 2 * (1 + listHeight2 L)) :=
          mul_le_mul_of_nonneg_left key (by positivity)
      _ = 4 ^ n * ((n : ℝ) + 1) ^ 2 * (1 + listHeight2 L) := by ring

theorem subspace_gap_split_of_components {boundFun : ℕ → ℕ → ℕ → ℕ → ℕ → ℕ} {C₃ degreeBound9 C₇ Cₛ : ℕ → ℕ → ℕ → ℕ}
    {exponentFn : ℕ → ℕ} (hH : OrthogonalHeightBoundWith boundFun) (hLAux3 : WedgeHeightBoundReduction) (hGlobal : ExceptionalSubspaceFromMinima) (h₁ : SuccessiveMinimaExist)
    (h₃ : SuccessiveMinimaProductBound C₃) (h₄ : TriangularMinimaBasisBound degreeBound9) (hCB : CompoundMatrixIdentities) (hDAux6 : DeterminantMinProductBound)
    (hUProp : UltrametricDeterminantBound) (hWLe2 : ComplementaryWedgeNormal) (h₇ : MinimaGapImpliesWedgeRigidity C₇) (hBalance : RigidSubspaceHeightBound3)
    (hN : SmallNormalToProperSubspace) (hS : IntegralFormScalingBound Cₛ) (hP : IntegralVectorScalingBound exponentFn) (hDivAux : HeightAndSuccessiveMinimaProperties) :
    UniformSubspaceTwoConstantBound (assembledSubspaceThreshold boundFun C₃ degreeBound9 C₇ Cₛ exponentFn) subspaceCountBound :=
  subspace_gap_split (hGlobal _ C₃ C₇ Cₛ exponentFn h₁ h₃ h₇ hS hP (hLAux3 boundFun C₃ degreeBound9 hH h₃ h₄ hCB hDAux6 hUProp hWLe2))
    hBalance hN hDivAux

theorem subspace_theorem_computable {boundFun : ℕ → ℕ → ℕ → ℕ → ℕ → ℕ} {C₃ degreeBound9 C₇ Cₛ : ℕ → ℕ → ℕ → ℕ}
    {exponentFn : ℕ → ℕ}
    (hGrowthComp : Computable fun p : ℕ × ℕ × ℕ × ℕ × ℕ => boundFun p.1 p.2.1 p.2.2.1 p.2.2.2.1 p.2.2.2.2)
    (c₃ : Computable fun p : ℕ × ℕ × ℕ => C₃ p.1 p.2.1 p.2.2)
    (hC3Comp : Computable fun p : ℕ × ℕ × ℕ => degreeBound9 p.1 p.2.1 p.2.2)
    (hC7Comp : Computable fun p : ℕ × ℕ × ℕ => C₇ p.1 p.2.1 p.2.2)
    (hCsComp : Computable fun p : ℕ × ℕ × ℕ => Cₛ p.1 p.2.1 p.2.2) (hExpComp : Computable exponentFn)
    (hH : OrthogonalHeightBoundWith boundFun) (hLAux3 : WedgeHeightBoundReduction) (hGlobal : ExceptionalSubspaceFromMinima) (h₁ : SuccessiveMinimaExist)
    (h₃ : SuccessiveMinimaProductBound C₃) (h₄ : TriangularMinimaBasisBound degreeBound9) (hCB : CompoundMatrixIdentities) (hDAux6 : DeterminantMinProductBound)
    (hUProp : UltrametricDeterminantBound) (hWLe2 : ComplementaryWedgeNormal) (h₇ : MinimaGapImpliesWedgeRigidity C₇) (hBalance : RigidSubspaceHeightBound3)
    (hN : SmallNormalToProperSubspace) (hS : IntegralFormScalingBound Cₛ) (hP : IntegralVectorScalingBound exponentFn) (hDivAux : HeightAndSuccessiveMinimaProperties) :
    SubspaceGapSplitEffective :=
  ⟨fun p => assembledSubspaceThreshold boundFun C₃ degreeBound9 C₇ Cₛ exponentFn p.1 p.2.1 p.2.2.1 p.2.2.2, subspaceCountBound,
    computable_subspace_constant hGrowthComp c₃ hC3Comp hC7Comp hCsComp hExpComp Computable.fst (Computable.fst.comp Computable.snd)
      (Computable.fst.comp (Computable.snd.comp Computable.snd))
      (Computable.snd.comp (Computable.snd.comp Computable.snd)),
    (computable_nat_mul (computable_nat_pow (computable_nat_const 4) Computable.id) (computable_nat_pow (computable_nat_add Computable.id (computable_nat_const 1)) (computable_nat_const 2))).of_eq
      fun _ => rfl,
    subspace_gap_split_of_components hH hLAux3 hGlobal h₁ h₃ h₄ hCB hDAux6 hUProp hWLe2 h₇ hBalance hN hS hP hDivAux⟩

end ArithmeticCore.Roth2.Subspace2
