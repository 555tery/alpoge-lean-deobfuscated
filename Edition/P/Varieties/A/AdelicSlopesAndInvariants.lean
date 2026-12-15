/- Reading edition
Defines product-formula structures with nonarchimedean places, admissible matrix families,
index weights, slope bounds, tensor actions and Fischer pairing, and states propositions
on semistability, destabilizing subspaces and height bounds from invariants.
-/

import Mathlib

noncomputable section

open Matrix MvPolynomial

namespace ProjectiveVarieties2.K

structure ProductFormulaStructure (E L : Type) [Field E] [Field L] where
  P : Type
  e : P → E →+* L
  v : P → AbsoluteValue L ℝ
  hNonarch3 : ∀ p, IsNonarchimedean (v p)
  nat : ∀ p (n : ℕ), n ≠ 0 → v p n = 1
  fin : ∀ x, {p | 1 < v p (e p x)}.Finite
  prod : ∀ x ≠ 0, ∑ᶠ p, Real.log (v p (e p x)) = 0

section Defs
variable {E L R ι σ Λ : Type} [Field E] [Field L] [CommRing R] [Fintype ι] [DecidableEq ι] [Fintype σ] [DecidableEq σ]
  {m : ℕ}

def IsIntegralUnimodular (v : AbsoluteValue L ℝ) (k : Matrix ι ι L) : Prop := (∀ i j, v (k i j) ≤ 1) ∧ v k.det = 1

def norm2 (v : AbsoluteValue L ℝ) (S : Matrix ι σ L) : ℝ := ⨆ I : σ → ι, v (S.submatrix I id).det

def IsAdmissibleFamily (A : ProductFormulaStructure E L) (g : A.P → Matrix ι ι L) : Prop := (∀ p, (g p).det ≠ 0) ∧ {p | ¬ IsIntegralUnimodular (A.v p) (g p)}.Finite

def indexWeight (A : ProductFormulaStructure E L) (g : A.P → Matrix ι ι L) (S : Matrix ι σ E) : ℝ :=
  -∑ᶠ p, Real.log (norm2 (A.v p) (g p * S.map (A.e p)))

def SlopeBoundOn (A : ProductFormulaStructure E L) (g : A.P → Matrix ι ι L) (T : Set ι) (a : ℝ) : Prop := ∀ (s : ℕ) (S : Matrix ι (Fin s) E),
  LinearIndependent E Sᵀ → (∀ i ∉ T, S i = 0) → indexWeight A g S ≤ a * s

def act2 (g : Matrix ι ι R) (x : (Fin m → ι) → R) (I : Fin m → ι) : R := ∑ J, (∏ s, g (I s) (J s)) * x J

def logHeight5 (A : ProductFormulaStructure E L) (g : A.P → Matrix ι ι L) (x : (Fin m → ι) → E) : ℝ :=
  -∑ᶠ p, Real.log (⨆ I, A.v p (act2 (g p) (A.e p ∘ x) I))

def IsBlockDiagonal (κ : ι → Λ) (g : Matrix ι ι R) : Prop := ∀ i j, κ i ≠ κ j → g i j = 0

def wt (I : Fin m → ι) (i : ι) : ℕ := (Finset.univ.filter fun s => I s = i).card

def HasBalancedWeights (d : ℕ) (n : ι → ℕ) (x : (Fin m → ι) → R) : Prop := ∃ c : (Fin m → ι) → ℕ, c ≠ 0 ∧ (∀ I, x I = 0 → c I = 0) ∧
  ∀ i, d * ∑ I, c I * wt I i = (∑ I, c I) * n i

def nestedMinorProduct (n : ι → ℕ) (g : Matrix ι ι R) : R :=
  ∏ t ∈ Finset.range (∑ i, n i), (g.submatrix (Subtype.val : {i // t < n i} → ι) Subtype.val).det

def lead (d : ℕ) (n : ι → ℕ) (x : (Fin m → ι) → R) (I : Fin m → ι) : R := if d * ∑ s, n (I s) = ∑ i, n i ^ 2 then x I else 0

end Defs

def ForAllAdmissible (Q : ∀ (E L ι : Type) [Field E] [Field L] [Fintype ι] [DecidableEq ι] (A : ProductFormulaStructure E L)
    (_ : A.P → Matrix ι ι L), Prop) : Prop := ∀ (E L ι : Type) [Field E] [CharZero E] [Field L] [IsAlgClosed L] [Fintype ι]
  [DecidableEq ι] (A : ProductFormulaStructure E L) g, IsAdmissibleFamily A g → Q E L ι A g

def Local2 : Prop := ∀ (L ι σ Λ : Type) [Field L] [Fintype ι] [DecidableEq ι] [Fintype σ] [DecidableEq σ]
  (v : AbsoluteValue L ℝ), IsNonarchimedean v → (∀ (k : Matrix ι ι L) (S : Matrix ι σ L) (h : Matrix σ σ L),
    (IsIntegralUnimodular v k → norm2 v (k * S) = norm2 v S ∧ IsIntegralUnimodular v k⁻¹ ∧ ∀ (m : ℕ) (x : (Fin m → ι) → L),
      ⨆ I, v (act2 k x I) = ⨆ I, v (x I)) ∧ norm2 v (S * h) = norm2 v S * v h.det ∧ (LinearIndependent L Sᵀ → 0 < norm2 v S) ∧
      ∀ f : σ → ι, (∀ i ∉ Set.range f, S i = 0) → norm2 v S = v (S.submatrix f id).det) ∧
  ∀ (F : Subfield L) (κ : ι → Λ) (n : ι → ℕ) (g : Matrix ι ι L), IsBlockDiagonal κ g → (∀ i j, g i j ∈ F) → ∃ k b, g = k * b ∧ IsIntegralUnimodular v k ∧
    IsBlockDiagonal κ k ∧ IsBlockDiagonal κ b ∧ ∀ i j, k i j ∈ F ∧ b i j ∈ F ∧ (n i < n j → b i j = 0)

def TensorActionLaws : Prop := ∀ (R ι : Type) [CommRing R] [Fintype ι] [DecidableEq ι] (m d : ℕ) (n : ι → ℕ) (g h : Matrix ι ι R)
  (x : (Fin m → ι) → R), act2 (g * h) x = act2 g (act2 h x) ∧ act2 1 x = x ∧
    (∀ c : ι → R, nestedMinorProduct n (diagonal c) = ∏ i, c i ^ n i ∧ ∀ I, act2 (diagonal c) x I = (∏ i, c i ^ wt I i) * x I) ∧
    (IsBlockDiagonal n h → nestedMinorProduct n (g * h) = nestedMinorProduct n g * nestedMinorProduct n h ∧ nestedMinorProduct n hᵀ = nestedMinorProduct n h ∧ (IsUnit h.det → IsUnit (nestedMinorProduct n h))) ∧
    (∀ (R' : Type) [CommRing R'] (φ : R →+* R'), φ ∘ act2 g x = act2 (g.map φ) (φ ∘ x) ∧ φ (nestedMinorProduct n g) = nestedMinorProduct n (g.map φ)) ∧
    ((∀ i j, n i < n j → g i j = 0) → (∀ i j, h i j = if n i = n j then g i j else 0) → nestedMinorProduct n g = nestedMinorProduct n h ∧
      ((∀ I, x I ≠ 0 → ∑ i, n i ^ 2 ≤ d * ∑ s, n (I s)) → 0 < d → lead d n (act2 g x) = act2 h (lead d n x) ∧
        ∀ I, act2 g x I ≠ 0 → ∑ i, n i ^ 2 ≤ d * ∑ s, n (I s)))

def SubmodularDegreeExists : Prop := ForAllAdmissible fun E _ ι _ _ _ _ A g => ∃ δ : Submodule E (ι → E) → ℝ, BddAbove (Set.range δ) ∧
  (∀ U W, δ U + δ W ≤ δ (U ⊓ W) + δ (U ⊔ W)) ∧ ∀ (σ : Type) [Fintype σ] [DecidableEq σ] (S : Matrix ι σ E),
    LinearIndependent E Sᵀ → indexWeight A g S = δ (Submodule.span E (Set.range Sᵀ)) ∧
      (Function.support fun p => Real.log (norm2 (A.v p) (g p * S.map (A.e p)))).Finite

def ExistsMaximalDestabilizing : Prop := ∀ (E V : Type) [Field E] [AddCommGroup V] [Module E V] [FiniteDimensional E V]
  (δ : Submodule E V → ℝ), BddAbove (Set.range δ) → (∀ U W, δ U + δ W ≤ δ (U ⊓ W) + δ (U ⊔ W)) →
    ∃ N, ∃ ε > 0, ∀ U, δ U ≤ δ N ∧ (¬ U ≤ N → δ U + ε ≤ δ N)

def GaloisExtensionCompatibility : Prop := ∀ (E L E' : Type) [Field E] [Field L] [IsAlgClosed L] [Field E'] [CharZero E] [Algebra E E']
  [FiniteDimensional E E'] [IsGalois E E'] (A : ProductFormulaStructure E L), ∃ (A' : ProductFormulaStructure E' L) (π : A'.P → A.P) (c : ℕ), 0 < c ∧
    ∀ (ι : Type) [Fintype ι] [DecidableEq ι] (g : A.P → Matrix ι ι L), IsAdmissibleFamily A g → IsAdmissibleFamily A' (g ∘ π) ∧
      (∀ T a, SlopeBoundOn A g T a → SlopeBoundOn A' (g ∘ π) T (c * a)) ∧
        ∀ (m : ℕ) (x : (Fin m → ι) → E), x ≠ 0 → logHeight5 A' (g ∘ π) (algebraMap E E' ∘ x) = c * logHeight5 A g x

def ConvexMinNormPoint : Prop := ∀ (ι σ : Type) [Fintype ι] [Fintype σ] [Nonempty σ] (w : σ → ι → ℚ), ∃ c : σ → ℚ, (∀ s, 0 ≤ c s) ∧
  ∑ s, c s = 1 ∧ ∀ t, (∑ s, c s • w s) ⬝ᵥ (∑ s, c s • w s) ≤ (∑ s, c s • w s) ⬝ᵥ w t

def LeadingTermSemistable : Prop := ∀ (Ω ι Λ : Type) [Field Ω] [IsAlgClosed Ω] [Fintype ι] [DecidableEq ι] (m : ℕ) (κ : ι → Λ)
  (x : (Fin m → ι) → Ω), x ≠ 0 → ∃ (h : Matrix ι ι Ω) (d : ℕ) (n : ι → ℕ), IsBlockDiagonal κ h ∧ h.det ≠ 0 ∧ 0 < d ∧
    (∀ I, act2 h x I ≠ 0 → ∑ i, n i ^ 2 ≤ d * ∑ s, n (I s)) ∧ ∀ (k : Type) [Field k] (φ : Ω →+* k) (l : Matrix ι ι k),
      IsBlockDiagonal κ l → IsBlockDiagonal n l → l.det ≠ 0 → HasBalancedWeights d n (act2 l (φ ∘ lead d n (act2 h x)))

def ForAllSemistableData (Q : ∀ (Ω ι Λ : Type) [Field Ω] [CharZero Ω] [Fintype ι] [DecidableEq ι] (m _d : ℕ) (_ : ι → ℕ) (_ : ι → Λ)
    (_ : (Fin m → ι) → Ω), Prop) : Prop := ∀ (Ω ι Λ : Type) [Field Ω] [CharZero Ω] [Fintype ι] [DecidableEq ι] (m d : ℕ)
  (n : ι → ℕ) (κ : ι → Λ) (x : (Fin m → ι) → Ω), (∀ i j, κ i = κ j → n i = n j) →
    (∀ (k : Type) [Field k] (φ : Ω →+* k) (l : Matrix ι ι k), IsBlockDiagonal κ l → l.det ≠ 0 → HasBalancedWeights d n (act2 l (φ ∘ x))) →
      Q Ω ι Λ m d n κ x

def BlockSmithDecomposition : Prop := ∀ (K ι Λ : Type) [Field K] [Fintype ι] [DecidableEq ι] (O : ValuationSubring K) (κ : ι → Λ)
  (g : Matrix ι ι K), IsBlockDiagonal κ g → ∃ (k k' : Matrix ι ι O) (c : ι → K), IsBlockDiagonal κ k ∧ IsBlockDiagonal κ k' ∧ IsUnit k.det ∧ IsUnit k'.det ∧
    g = k.map O.subtype * diagonal c * k'.map O.subtype

def ValuativeSemistabilityBound : Prop := ForAllSemistableData fun Ω ι _ _ _ _ _ _ d n κ x => ∀ (K : Type) [Field K] (φ : Ω →+* K)
  (O : ValuationSubring K) (l : Matrix ι ι K), (∀ c, φ c ∈ O) → IsBlockDiagonal κ l → l.det ≠ 0 →
    ∃ I, O.valuation (nestedMinorProduct n l) ≤ O.valuation (act2 l (φ ∘ x) I) ^ d

def pair2 {R σ : Type} [CommRing R] (P Q : MvPolynomial σ R) : R :=
  ∑ α ∈ P.support, (α.prod fun _ k => (k.factorial : R)) * P.coeff α * Q.coeff α

def FischerPairingLaws : Prop := (∀ (R σ : Type) [CommRing R] [Fintype σ] (M : Matrix σ σ R) (P Q : MvPolynomial σ R),
  pair2 P (aeval (fun i => ∑ j, C (M i j) * X j) Q) = pair2 (aeval (fun i => ∑ j, C (M j i) * X j) P) Q) ∧
    ∀ (σ : Type) (P : MvPolynomial σ ℚ), P ≠ 0 → pair2 P P ≠ 0

def InvariantPolynomialExistence : Prop := ForAllSemistableData fun _ ι _ _ _ _ _ m d n κ x => ∃ (i : ℕ) (f : MvPolynomial (Fin m → ι) ℚ), 0 < i ∧
  f.IsHomogeneous (i * d) ∧ aeval x f ≠ 0 ∧ ∀ (k : Type) [Field k] [CharZero k] (l : Matrix ι ι k) (y : (Fin m → ι) → k),
    IsBlockDiagonal κ l → l.det ≠ 0 → aeval (act2 l y) f = nestedMinorProduct n l ^ i * aeval y f

def HeightBoundFromInvariant : Prop := ForAllAdmissible fun E _ ι _ _ _ _ A g => ∀ (Λ : Type) (κ : ι → Λ) (a : Λ → ℝ) (m d i : ℕ) (n : ι → ℕ)
  (x : (Fin m → ι) → E) (f : MvPolynomial (Fin m → ι) ℚ) [CharZero E], (∀ p, IsBlockDiagonal κ (g p)) →
  (∀ l, SlopeBoundOn A g {j | κ j = l} (a l)) → 0 < d → 0 < i → (∀ I, x I ≠ 0 → ∑ j, n j ^ 2 ≤ d * ∑ s, n (I s)) →
  f.IsHomogeneous (i * d) → aeval (lead d n x) f ≠ 0 → (∀ (k : Type) [Field k] [CharZero k] (l : Matrix ι ι k) y, IsBlockDiagonal κ l →
    IsBlockDiagonal n l → l.det ≠ 0 → aeval (act2 l y) f = nestedMinorProduct n l ^ i * aeval y f) → d * logHeight5 A g x ≤ ∑ j, n j * a (κ j)

def TensorSlopeBound : Prop := ForAllAdmissible fun E _ ι _ _ _ _ A g => ∀ (Λ : Type) (κ : ι → Λ) (a : Λ → ℝ) (m : ℕ) (l : Fin m → Λ)
  (x : (Fin m → ι) → E), (∀ p, IsBlockDiagonal κ (g p)) → (∀ l, SlopeBoundOn A g {j | κ j = l} (a l)) → x ≠ 0 →
    (∀ I, x I ≠ 0 → κ ∘ I = l) → logHeight5 A g x ≤ ∑ s, a (l s)

def SlopeSplittingStatement : Prop := ForAllAdmissible fun E L ι _ _ _ _ A g => ∀ F : A.P → Subfield L, (∀ p, (∀ x, A.e p x ∈ F p) ∧
    ∀ i j, g p i j ∈ F p) → ∃ (s r : ℕ) (h : Matrix ι (Fin s ⊕ Fin r) E) (h' : Matrix (Fin s ⊕ Fin r) ι E)
  (k : A.P → Matrix ι (Fin s ⊕ Fin r) L) (k' : A.P → Matrix (Fin s ⊕ Fin r) ι L) (a : A.P → Matrix (Fin s) (Fin s) L)
  (b : A.P → Matrix (Fin s) (Fin r) L) (c : A.P → Matrix (Fin r) (Fin r) L) (ε : ℝ), h * h' = 1 ∧ h' * h = 1 ∧ 0 < ε ∧
    (∀ p, g p * h.map (A.e p) = k p * fromBlocks (a p) (b p) 0 (c p) ∧ k p * k' p = 1 ∧ k' p * k p = 1 ∧
      ∀ i j, A.v p (k p i j) ≤ 1 ∧ A.v p (k' p j i) ≤ 1 ∧ k p i j ∈ F p ∧ k' p j i ∈ F p) ∧
    IsAdmissibleFamily A c ∧ SlopeBoundOn A c Set.univ (-ε) ∧ (IsAdmissibleFamily A fun p => fromBlocks (a p)⁻¹ᵀ 0 0 (c p)) ∧
    SlopeBoundOn A (fun p => fromBlocks (a p)⁻¹ᵀ 0 0 (c p)) (Set.range .inl) 0 ∧
    SlopeBoundOn A (fun p => fromBlocks (a p)⁻¹ᵀ 0 0 (c p)) (Set.range .inr) (-ε) ∧
    (indexWeight A g (1 : Matrix ι ι E) ≤ 0 → ¬ SlopeBoundOn A g Set.univ 0 → 0 < s ∧ 0 < r)

end ProjectiveVarieties2.K
