/- Reading edition
Derives transcendence basis bounds for bounded pairs and shows how changing the derivation
basis and rescaling divisorial forms accommodates specialized points.
-/

module
public import P.Arithmetic.S.ShiftChainIterationAndJacobianBounds
public import P.Arithmetic.A.AdmissibleDerivationBasisChange

@[expose] public section

noncomputable section
namespace ArithmeticCore.EffectiveTranscendence.Dual
open StatementData NumberField Height MvPolynomial Module ArithmeticCore.V ArithmeticCore.V.Vojta ArithmeticCore.V.Main7 ArithmeticCore.V.SchemeSetting2 ArithmeticCore.Complete2
  ArithmeticCore.EffectiveHeights ArithmeticCore.ProofSteps
open ArithmeticCore.EffectiveHeights.LiftedPairHeightBounds (withDerivationBasis exists_admissible_basis_change form_family_bounded_of_basis_change alg_of_size_mono2)

theorem basis_bounds_of_pair_bounded (hS : ProofSteps.TranscendenceBasisAlgSize) {g : ℕ} {P : Pair} {T : Fin P.n → Fin (P.M + 1)}
    (hP : PairBounded2 g P T) : IsBoundedCoordinateBasis (g + 1) P T := by
  have hinj : Function.Injective T := fun i j h => hP.2.1.injective (congrArg P.x h)
  have hn : P.n ≤ P.M + 1 := by simpa using Fintype.card_le_of_injective T hinj
  have hM : P.M + 1 ≤ g + 1 := by have := hP.1; omega
  refine ⟨(hS P.K P.n (P.x ∘ T)).1 (g + 1) ⟨hP.2.1, by omega, P.M + 1, hM, P.x,
    fun b => alg_of_size_mono2 (Nat.le_succ g) (hP.2.2.1 b), P.auxProof⟩, by omega, hM⟩

theorem is_divisorial_form_change_basis {m k : ℕ} {P : Pair} {b : Basis (Fin P.n) P.K (Derivation ℚ P.K P.K)}
    {δ f : P.K} (hJac : ∀ u : Fin P.n → P.K, P.logJacobian2 u = (withDerivationBasis P b).logJacobian2 u * δ)
    (h : IsDivisorialForm2 P m k f) : IsDivisorialForm2 (withDerivationBasis P b) m k (f / δ ^ m) := by
  intro O c hO hc
  obtain ⟨u, hu, hmem, hunit⟩ := h O c hO hc
  have hIndexJ := hJac u
  refine ⟨u, fun h0 => hu (by rw [hIndexJ]; exact mul_eq_zero_of_left h0 δ), ?_, hunit⟩
  change f / δ ^ m / (P.x c ^ k * (withDerivationBasis P b).logJacobian2 u ^ m) ∈ O
  have e : f / δ ^ m / (P.x c ^ k * (withDerivationBasis P b).logJacobian2 u ^ m) = f / (P.x c ^ k * P.logJacobian2 u ^ m) := by
    rw [hIndexJ]
    ring
  rw [e]
  exact hmem

theorem exists_dual_basis_point_height_transfer (hS : ProofSteps.TranscendenceBasisAlgSize) {s : ℕ → ℕ} {N : ℕ → ℕ+} {e : ℕ → ℕ → ℕ} {err : ℕ → ℕ → ℝ → ℝ}
    (hG3 : SpecializationOrPointHeightTransfer s N e err) {g m k r : ℕ} {P : Pair} {T : Fin P.n → Fin (P.M + 1)} {f : Fin r → P.K}
    (hB : FormsBounded2 g P T m k f) (hF : ∀ i, IsDivisorialForm2 P m k (f i)) (F : Type) [Field F] [NumberField F]
    (y : Fin (P.M + 1) → F) (hy : Specialises2 P.x y) :
    Exceptional2 (e g (finrank ℚ F)) (y ∘ T) ∨
      ∃ (b : Basis (Fin P.n) P.K (Derivation ℚ P.K P.K)) (δ : P.K) (z : RationalPoint2 P.K F), δ ≠ 0 ∧
        IsBoundedCoordinateBasis (g + 1) (withDerivationBasis P b) T ∧ ExplicitBoundsAndTwoVarietyInputs.IsAdmissiblePair2 (withDerivationBasis P b) T ∧
        FormsBounded2 g (withDerivationBasis P b) T m k (fun i => f i / δ ^ m) ∧
        (∀ i, IsDivisorialForm2 (withDerivationBasis P b) m k (f i / δ ^ m)) ∧ z.val ∘ P.x = y ∧
        PointHeightTransfer2 (s g) (N g) (err g (finrank ℚ F) (Real.log |(discr F : ℝ)|)) (withDerivationBasis P b) T z := by
  obtain ⟨b, δ, hδ, hD, hJac⟩ := exists_admissible_basis_change P T hB.1
  have hT : IsBoundedCoordinateBasis (g + 1) (withDerivationBasis P b) T := basis_bounds_of_pair_bounded hS hB.1
  rcases hG3 g (withDerivationBasis P b) T hT hB.1 hD F y hy with hE | ⟨z, hzy, hz⟩
  · exact Or.inl hE
  exact Or.inr ⟨b, δ, z, hδ, hT, hD, form_family_bounded_of_basis_change hJac hB, fun i => is_divisorial_form_change_basis hJac (hF i),
    hzy, hz⟩

end ArithmeticCore.EffectiveTranscendence.Dual
