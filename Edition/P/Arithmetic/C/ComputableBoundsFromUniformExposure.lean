/- Reading edition
Defines explicit bounds converting uniform grade exposure into integer vanishing and
height conductor estimates, and proves computability from the constituent functions.
-/

module
public import P.Arithmetic.H.HeightConductorBoundAssembly
public import P.Arithmetic.C.ComputabilityOfUniformAbcBounds

@[expose] public section

namespace ArithmeticCore
open HeightElimination

def encodedLevelBound (s : ℕ) (estimates_of_tangent_lift kf : ℕ → ℕ) (d t : ℕ) : ℕ := requiredDegree d (exponentR d t) s (certificateScaleIndex s d t) (estimates_of_tangent_lift (certificateScaleIndex s d t)) (kf (certificateScaleIndex s d t))
def totalBound (B importedBlockSize : ℕ → ℕ) (cF : ℕ → ℕ → ℕ) (s : ℕ) (estimates_of_tangent_lift kf : ℕ → ℕ) (d t : ℕ) : ℕ :=
  auxiliaryBound4 cF d t (B (importedBlockSize (encodedLevelBound s estimates_of_tangent_lift kf d t))) ((B (importedBlockSize (encodedLevelBound s estimates_of_tangent_lift kf d t)) + 1) * importedBlockSize (encodedLevelBound s estimates_of_tangent_lift kf d t))
def integerVanishingBound (B importedConstantSizeC : ℕ → ℕ) (k : ℕ) : ℕ := (B (importedConstantSizeC k) + B (importedConstantSizeC k) + 1) * importedConstantSizeC k
def rationalAbcConstant (A : ℕ → ℕ → ℕ) (n : ℕ) : ℕ := 3 ^ A 1 n

def UniformGradeExposure (B : ℕ → ℕ) : Prop := ∀ T : RuleSystem, T.WellFormed → T.IsGradeExposed (B T.k) (B T.k)
def uniformIntegerVanishing (B : ℕ → ℕ) : Prop :=
  ∀ (ι κ φ : Type) [Fintype ι] [Fintype κ] [Fintype φ] (n s k : ℕ), Fintype.card ι ≤ k → Fintype.card κ ≤ k →
    Fintype.card φ ≤ k → 0 < n → n ≤ k → s ≤ k → PrimeSelectionBound ι κ φ n s k (B k) (B k)
def CertificateFamily (s : ℕ) (estimates_of_tangent_lift kf : ℕ → ℕ) : Prop := ∀ l, LocalCertificate s l (estimates_of_tangent_lift l) (kf l)

theorem PrimeSelectionBound.mono {ι κ φ : Type} [Fintype ι] [Fintype κ] [Fintype φ] {n s k J₀ Q J₁ Q₁ : ℕ}
    (h : PrimeSelectionBound ι κ φ n s k J₀ Q) (hIndexJ : J₀ ≤ J₁) (hQ : Q ≤ Q₁) : PrimeSelectionBound ι κ φ n s k J₁ Q₁ := by
  intro J z ρ u g τ γ M h1 h2 h3 h4 h5 h6
  have hPolynomialBoundMono : ∀ {f : MvPolynomial ι ℤ}, SmallHeight k Q₁ J f → SmallHeight k Q J f := fun hf =>
    ⟨hf.1, fun a => (mul_le_mul_of_nonneg_right (Nat.cast_le.2 hQ) (integerLogHeight_nonneg _)).trans (hf.2 a)⟩
  exact h J z ρ u g τ γ M ((Nat.cast_le.2 hIndexJ).trans h1) h2 (fun i => ⟨hPolynomialBoundMono (h3 i).1, (h3 i).2⟩)
    (fun j hj => ⟨fun f => ⟨hPolynomialBoundMono ((h4 j hj).1 f).1, ((h4 j hj).1 f).2⟩, (h4 j hj).2⟩) h5 h6

theorem integer_vanishing_of_uniform_exposure {B importedConstantSizeC : ℕ → ℕ} (powerFourBound : Monotone B) (hM : UniformGradeExposure B) (hC : IntegerVanishingReduction importedConstantSizeC) :
    uniformIntegerVanishing (integerVanishingBound B importedConstantSizeC) := by
  intro ι κ φ _ _ _ n s k h1 h2 h3 h4 h5 h6
  obtain ⟨𝒯, hT, h⟩ := hC ι κ φ n s k h1 h2 h3 h4 h5 h6
  exact (h _ _ fun T hT' => (hM T (hT T hT').1).mono (powerFourBound (hT T hT').2) (powerFourBound (hT T hT').2)).mono le_rfl
    (Nat.mul_le_mul_right _ (by omega))

theorem height_bound_of_integer_vanishing {B importedBlockSize estimates_of_tangent_lift kf : ℕ → ℕ} {cF : ℕ → ℕ → ℕ} {s : ℕ} (hB : uniformIntegerVanishing B) (hO : numberFieldVanishingReduction importedBlockSize)
    (hF : IntegralTupleConstruction cF) (hA : nullMembershipStatement) (hc : CertificateFamily s estimates_of_tangent_lift kf) (d t : ℕ) :
    StatementData.FieldInequalityAt d (1 / (t + 1)) (totalBound B importedBlockSize cF s estimates_of_tangent_lift kf d t) := by
  rcases Nat.eq_zero_or_pos d with rfl | hd
  · exact bound_of_zero _ _
  refine exists_pow_eval_lower_bound cF hF hA s _ _ d t _ _ hd (hc (certificateScaleIndex s d t)) ?_
  obtain ⟨h1, h2, h3, h4⟩ := encode_lower_bounds2 s (certificateScaleIndex s d t) (estimates_of_tangent_lift (certificateScaleIndex s d t)) (kf (certificateScaleIndex s d t)) hd (two_le_deg_param d t)
  rw [encodedLevelBound]
  generalize requiredDegree d (exponentR d t) s (certificateScaleIndex s d t) (estimates_of_tangent_lift (certificateScaleIndex s d t)) (kf (certificateScaleIndex s d t)) = k at h1 h2 h3 h4 ⊢
  have hs := hO.1 k
  have hKLe : k ≤ importedBlockSize k := le_trans (by nlinarith) hs
  exact hO.2 d _ _ _ _ k _ _ h1 (by rw [Fintype.card_fin]; exact h2) (by omega) (Nat.succ_pos _) h4 h3
    (hB _ _ _ _ _ _
      (by rw [Fintype.card_prod, Fintype.card_fin]; nlinarith [Nat.mul_le_mul h1 (show d ≤ k by omega)])
      (by rw [Fintype.card_prod, Fintype.card_fin, Fintype.card_fin]
          nlinarith [Nat.mul_le_mul h2 (show d ≤ k by omega)])
      (by rw [Fintype.card_unit]; omega) (Nat.succ_pos _) (h4.trans hKLe) (h3.trans hKLe))

theorem computable_integer_vanishing_bound {B importedConstantSizeC : ℕ → ℕ} (modelInst : Computable B) (growthScale : Computable importedConstantSizeC) : Computable (integerVanishingBound B importedConstantSizeC) :=
  computable_nat_mul (computable_nat_add (computable_nat_add (modelInst.comp growthScale) (modelInst.comp growthScale)) (computable_nat_const 1)) growthScale

theorem computable_uniform_height_threshold {B importedBlockSize estimates_of_tangent_lift kf : ℕ → ℕ} {cF : ℕ → ℕ → ℕ} (s : ℕ) (modelInst : Computable B) (hBlockComputable : Computable importedBlockSize)
    (cc : Computable₂ cF) (cm : Computable estimates_of_tangent_lift) (coeffs11 : Computable kf) : Computable₂ (totalBound B importedBlockSize cF s estimates_of_tangent_lift kf) := by
  have cl := computable_lambda s (Computable.fst (α := ℕ) (β := ℕ)) Computable.snd
  have hk : Computable fun a : ℕ × ℕ => encodedLevelBound s estimates_of_tangent_lift kf a.1 a.2 :=
    computable_required_degree s Computable.fst (computable_exponent_r Computable.fst Computable.snd) cl (cm.comp cl) (coeffs11.comp cl)
  have h1 : Computable fun a : ℕ × ℕ => importedBlockSize (encodedLevelBound s estimates_of_tangent_lift kf a.1 a.2) := hBlockComputable.comp hk
  have h2 : Computable fun a : ℕ × ℕ => B (importedBlockSize (encodedLevelBound s estimates_of_tangent_lift kf a.1 a.2)) := modelInst.comp h1
  exact computable_height_threshold cc Computable.fst Computable.snd h2 (computable_nat_mul (computable_nat_add h2 (computable_nat_const 1)) h1)

theorem computable_rational_abc_constant {A : ℕ → ℕ → ℕ} (growthBound5 : Computable₂ A) : Computable (rationalAbcConstant A) :=
  computable_nat_pow (computable_nat_const 3) (growthBound5.comp (computable_nat_const 1) Computable.id)

end ArithmeticCore
