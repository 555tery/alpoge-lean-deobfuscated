/- Reading edition
Develops lex-ordered ℝ×ℤ value group arithmetic, chooses square decompositions on an
atlas, and shows the resulting lifted maps satisfy quadratic correction, integrality, and
agreement bounds, assembling the atlas construction theorem.
-/

import P.Arithmetic.Q.QuadrilateralProofDependencies

noncomputable section

namespace ArithmeticCore.QuadrilateralBound

open Classical ArithmeticCore.ValuationComplexes ArithmeticCore.PadicCubicGrowth ArithmeticCore.DiophantineExamples
open Equiv

namespace atlas_construction_implies_common

def IsSquareDecomposition {p : ℕ} [Fact p.Prime] {F : Type} [Field F] [Algebra (PadicAlgCl p) F]
    {D : Derivation (PadicAlgCl p) F F} {z : F} {c : PadicAlgCl p} (H : Hypotheses2 D z c)
    (a : PadicAlgCl p) (A B C : F → F) : Prop :=
  (∀ g, g = A g ^ 2 + (z - algebraMap _ F a) * B g ^ 2 + 2 * C g) ∧
  (∀ ρ, AdmissibleRadius c a ρ → SquareDecompositionBounds (z - algebraMap _ F a) A B C (H.v a ρ)) ∧
  (InOpenDiscOrAnnulus c a → SquareDecompositionBounds (z - algebraMap _ F a) A B C (H.u a)) ∧
  ∀ b g, InOpenDiscOrAnnulus c b → H.u b g ≤ 1 → H.u b (A g) ≤ 1 ∧ H.u b (B g) ≤ 1 ∧ H.u b (C g) ≤ 1

def chooseDecompositionTriple {p : ℕ} [Fact p.Prime] {F : Type} [Field F] [Algebra (PadicAlgCl p) F]
    {l : PadicAlgCl p → PadicAlgCl p} {D : Derivation (PadicAlgCl p) F F} (A : SquareStepRayCover l D)
    (s : A.I × PadicAlgCl p) : (F → F) × (F → F) × (F → F) :=
  if h : ∃ T : (F → F) × (F → F) × (F → F), IsSquareDecomposition (A.H s.1).toHypotheses2 s.2 T.1 T.2.1 T.2.2 then h.choose
  else (id, id, id)

def chosenLiftMap {p : ℕ} [Fact p.Prime] {F : Type} [Field F] [Algebra (PadicAlgCl p) F]
    {l : PadicAlgCl p → PadicAlgCl p} {D : Derivation (PadicAlgCl p) F F} (A : SquareStepRayCover l D)
    (s : A.I × PadicAlgCl p) : F → F :=
  lift (A.z s.1 - algebraMap _ F s.2) (chooseDecompositionTriple A s).1 (chooseDecompositionTriple A s).2.1 (chooseDecompositionTriple A s).2.2 ((A.H s.1).δ s.2)

theorem chosenDecomposition_spec (hS : ExistsControlledSquareDecomposition) {p : ℕ} [Fact p.Prime] (hp : p = 2) {F : Type} [Field F]
    [Algebra (PadicAlgCl p) F] {l : PadicAlgCl p → PadicAlgCl p} {D : Derivation (PadicAlgCl p) F F}
    (A : SquareStepRayCover l D) (hA : A.HasAdmissibleFactorizations) (s : A.I × PadicAlgCl p) (hs : InOpenDiscOrAnnulus (A.c s.1) s.2 ∨ s.2 = 0) :
    IsSquareDecomposition (A.H s.1).toHypotheses2 s.2 (chooseDecompositionTriple A s).1 (chooseDecompositionTriple A s).2.1 (chooseDecompositionTriple A s).2.2 := by
  have hex : ∃ T : (F → F) × (F → F) × (F → F), IsSquareDecomposition (A.H s.1).toHypotheses2 s.2 T.1 T.2.1 T.2.2 := by
    obtain ⟨η, Φ, he, hMemAll, hpr⟩ := hA s.1
    obtain ⟨A', B', C', h⟩ := hS p F D hp (A.z s.1) (A.c s.1) η Φ (A.H s.1).toHypotheses2 he hMemAll hpr s.2 hs
    exact ⟨(A', B', C'), h⟩
  unfold chooseDecompositionTriple
  rw [dif_pos hex]
  exact hex.choose_spec

theorem dim_ofAdd_toLex (r : ℝ) (s : ℤ) :
    size2 (((Multiplicative.ofAdd (toLex (r, s)) : Multiplicative (ℝ ×ₗ ℤ))) : Γ) = r := by
  unfold size2
  rw [dite_eq_right WithZero.coe_ne_zero]
  simp

theorem order_ofAdd_toLex (r : ℝ) (s : ℤ) :
    secondaryOrder (((Multiplicative.ofAdd (toLex (r, s)) : Multiplicative (ℝ ×ₗ ℤ))) : Γ) = -s := by
  unfold secondaryOrder
  rw [dite_eq_right WithZero.coe_ne_zero]
  simp

theorem exists_ofAdd_toLex_of_ne_zero (γ : Γ) (hγ : γ ≠ 0) :
    ∃ (r : ℝ) (s : ℤ), γ = (((Multiplicative.ofAdd (toLex (r, s)) :
      Multiplicative (ℝ ×ₗ ℤ))) : Γ) := by
  obtain ⟨x, rfl⟩ := WithZero.ne_zero_iff_exists.mp hγ
  exact ⟨(ofLex (Multiplicative.toAdd x)).1, (ofLex (Multiplicative.toAdd x)).2, by simp⟩

theorem one_eq_ofAdd_zero_zero :
    (1 : Γ) = (((Multiplicative.ofAdd (toLex ((0 : ℝ), (0 : ℤ))) :
      Multiplicative (ℝ ×ₗ ℤ))) : Γ) := by
  rfl

theorem dim_order_basic_properties (γ δ : Γ) (hγ : γ ≠ 0) (hδ : δ ≠ 0) :
    size2 (γ * δ) = size2 γ + size2 δ ∧ secondaryOrder (γ * δ) = secondaryOrder γ + secondaryOrder δ ∧ size2 γ⁻¹ = -size2 γ ∧ secondaryOrder γ⁻¹ = -secondaryOrder γ ∧
    (γ ≤ δ ↔ size2 γ < size2 δ ∨ (size2 γ = size2 δ ∧ secondaryOrder δ ≤ secondaryOrder γ)) ∧
    (size2 γ = size2 δ → secondaryOrder γ = secondaryOrder δ → γ = δ) ∧ size2 1 = 0 ∧ secondaryOrder 1 = 0 := by
  obtain ⟨a, m, rfl⟩ := exists_ofAdd_toLex_of_ne_zero γ hγ
  obtain ⟨b, n, rfl⟩ := exists_ofAdd_toLex_of_ne_zero δ hδ
  have hmul : ((((Multiplicative.ofAdd (toLex (a, m)) : Multiplicative (ℝ ×ₗ ℤ))) : Γ) *
      (((Multiplicative.ofAdd (toLex (b, n)) : Multiplicative (ℝ ×ₗ ℤ))) : Γ)) =
      (((Multiplicative.ofAdd (toLex (a + b, m + n)) : Multiplicative (ℝ ×ₗ ℤ))) : Γ) := by
    rw [← WithZero.coe_mul, ← ofAdd_add]
    rfl
  have hinv : ((((Multiplicative.ofAdd (toLex (a, m)) : Multiplicative (ℝ ×ₗ ℤ))) : Γ))⁻¹ =
      (((Multiplicative.ofAdd (toLex (-a, -m)) : Multiplicative (ℝ ×ₗ ℤ))) : Γ) := by
    rw [← WithZero.coe_inv, ← ofAdd_neg]
    rfl
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · rw [hmul, dim_ofAdd_toLex, dim_ofAdd_toLex, dim_ofAdd_toLex]
  · rw [hmul, order_ofAdd_toLex, order_ofAdd_toLex, order_ofAdd_toLex]
    ring
  · rw [hinv, dim_ofAdd_toLex, dim_ofAdd_toLex]
  · rw [hinv, order_ofAdd_toLex, order_ofAdd_toLex]
  · rw [WithZero.coe_le_coe, Multiplicative.ofAdd_le, Prod.Lex.le_iff, dim_ofAdd_toLex,
      dim_ofAdd_toLex, order_ofAdd_toLex, order_ofAdd_toLex]
    simp only [ofLex_toLex, neg_le_neg_iff]
  · rw [dim_ofAdd_toLex, dim_ofAdd_toLex, order_ofAdd_toLex, order_ofAdd_toLex]
    intro h1 h2
    rw [h1, neg_inj.mp h2]
  · rw [one_eq_ofAdd_zero_zero, dim_ofAdd_toLex]
  · rw [one_eq_ofAdd_zero_zero, order_ofAdd_toLex]
    simp

theorem directional_le_base_and_p_lt_one {p : ℕ} {K F : Type} [Field K] [Field F] [Algebra K F] {D : Derivation K F F}
    (S : DirectionalValuationSystem p K F D) (d : S.Dir) :
    (∀ x y, S.w d x ≤ S.w d y → S.projectedUnitValuation x ≤ S.projectedUnitValuation y) ∧ S.w d (p : F) < 1 := by
  refine ⟨fun x y hxy => ?_, ?_⟩
  · by_cases hx : x = 0
    · rw [hx, map_zero]
      exact zero_le
    by_cases hy : y = 0
    · rw [hy, map_zero] at hxy
      exact absurd ((S.w d).zero_iff.1 (le_antisymm hxy zero_le)) hx
    have hx0 : S.projectedUnitValuation x ≠ 0 := (S.projectedUnitValuation).ne_zero_iff.2 hx
    have hy0 : S.projectedUnitValuation y ≠ 0 := (S.projectedUnitValuation).ne_zero_iff.2 hy
    have hxd : S.w d x ≠ 0 := (S.w d).ne_zero_iff.2 hx
    have hyStep : S.w d y ≠ 0 := (S.w d).ne_zero_iff.2 hy
    obtain ⟨-, -, -, -, hle, -, -, -⟩ := dim_order_basic_properties _ _ hxd hyStep
    obtain ⟨-, -, -, -, hRankBound, hEqAux4, -, -⟩ := dim_order_basic_properties _ _ hx0 hy0
    rw [hle, S.size, S.size] at hxy
    rcases hxy with h | ⟨h, -⟩
    · exact hRankBound.2 (Or.inl h)
    · exact (hEqAux4 h ((S.real2 x).trans (S.real2 y).symm)).le
  · by_cases hp : (p : F) = 0
    · rw [hp, map_zero]
      exact zero_lt_one
    have h0 : S.projectedUnitValuation (p : F) ≠ 0 := (S.projectedUnitValuation).ne_zero_iff.2 hp
    have hd : S.w d (p : F) ≠ 0 := (S.w d).ne_zero_iff.2 hp
    obtain ⟨-, -, -, -, hle, -, h1, one_le_I_one⟩ := dim_order_basic_properties 1 (S.projectedUnitValuation (p : F)) one_ne_zero h0
    have hlg : size2 (S.projectedUnitValuation (p : F)) < 0 := by
      by_contra hc
      rw [not_lt] at hc
      refine absurd S.small (not_lt.2 ?_)
      rw [hle, h1, one_le_I_one, S.real2]
      rcases hc.lt_or_eq with h | h
      · exact Or.inl h
      · exact Or.inr ⟨h, le_rfl⟩
    obtain ⟨-, -, -, -, hle', -, hFirst, -⟩ := dim_order_basic_properties 1 (S.w d (p : F)) one_ne_zero hd
    refine lt_of_not_ge ?_
    rw [hle', hFirst, S.size]
    rintro (h | ⟨h, -⟩) <;> linarith

theorem labeledTensor_dir_nonempty_of_exists {p : ℕ} [Fact p.Prime] {F : Type} [Field F] [Algebra (PadicAlgCl p) F]
    {l : PadicAlgCl p → PadicAlgCl p} {D : Derivation (PadicAlgCl p) F F} (A : SquareStepRayCover l D)
    {base : Set F} {T : A.I × PadicAlgCl p → Set F} (N : RootedSquareComplex A base T)
    (h : ∃ x, Nonempty (N.S x).Dir) (x : N.V) : Nonempty (N.S x).Dir := by
  exact ⟨N.up x⟩

theorem quadraticCorrectionBounds_of_lift {p : ℕ} [Fact p.Prime] (hp : p = 2) (hF : QuadraticCorrectionBoundsOfLift) {F : Type} [Field F]
    [Algebra (PadicAlgCl p) F] {D : Derivation (PadicAlgCl p) F F} (S : DirectionalValuationSystem 2 (PadicAlgCl p) F D)
    (d : S.Dir) {z : F} {c a : PadicAlgCl p} (H : Hypotheses2 D z c) (A B C : F → F) (hd : IsSquareDecomposition H a A B C)
    (hodd : Odd (secondaryOrder (S.w d (z - algebraMap _ F a))))
    (hRay : ∀ g h, (∀ ρ, AdmissibleRadius c a ρ → H.v a ρ g ≤ H.v a ρ h) → S.w d g ≤ S.w d h) :
    QuadraticCorrectionBounds (S.w d) (S.δ d) (lift (z - algebraMap _ F a) A B C (S.δ d)) := by
  have h2 : S.w d (2 : F) < 1 := by
    have hB := (directional_le_base_and_p_lt_one S d).2
    simpa using hB
  refine hF (PadicAlgCl p) F (S.w d) (S.δ d) (z - algebraMap _ F a) A B C h2 (S.ap d) hodd hd.1 ?_
  intro g
  exact ⟨hRay _ _ fun ρ hρ => (hd.2.1 ρ hρ g).1, hRay _ _ fun ρ hρ => (hd.2.1 ρ hρ g).2.1,
    hRay _ _ fun ρ hρ => (hd.2.1 ρ hρ g).2.2⟩

theorem le_iff_dim_lt_or_order_ge2 {a b : Γ} (ha : a ≠ 0) (hb : b ≠ 0) :
    a ≤ b ↔ size2 a < size2 b ∨ (size2 a = size2 b ∧ secondaryOrder b ≤ secondaryOrder a) := by
  obtain ⟨x, rfl⟩ := WithZero.ne_zero_iff_exists.1 ha
  obtain ⟨y, rfl⟩ := WithZero.ne_zero_iff_exists.1 hb
  simp only [size2, secondaryOrder, WithZero.coe_ne_zero, dif_neg, not_false_eq_true, WithZero.unzero_coe,
    WithZero.coe_le_coe, neg_le_neg_iff]
  exact Prod.Lex.le_iff

theorem dim_one_and_order_one_eq_zero : size2 (1 : Γ) = 0 ∧ secondaryOrder (1 : Γ) = 0 := by
  constructor <;> simp [size2, secondaryOrder] <;> rfl

theorem le_one_of_dim_zero_order_nonneg {a : Γ} (h0 : size2 a = 0) (h1 : 0 ≤ secondaryOrder a) : a ≤ 1 := by
  by_cases ha : a = 0
  · simp [ha]
  · exact (le_iff_dim_lt_or_order_ge2 ha one_ne_zero).2
      (.inr ⟨by rw [h0, dim_one_and_order_one_eq_zero.1], by rw [dim_one_and_order_one_eq_zero.2]; exact h1⟩)

theorem eq_one_of_dim_zero_order_zero {a : Γ} (ha : a ≠ 0) (h0 : size2 a = 0) (h1 : secondaryOrder a = 0) : a = 1 :=
  le_antisymm (le_one_of_dim_zero_order_nonneg h0 h1.ge)
    ((le_iff_dim_lt_or_order_ge2 one_ne_zero ha).2 (.inr ⟨by rw [h0, dim_one_and_order_one_eq_zero.1],
      by rw [dim_one_and_order_one_eq_zero.2, h1]⟩))

theorem place_algebraMap_eq_one5 {K F : Type} [Field K] [Field F] [Algebra K F] {u : Valuation F Γ}
    (hu : IsGeometricValuation K u) {c : K} (hc : c ≠ 0) : u (algebraMap K F c) = 1 :=
  eq_one_of_dim_zero_order_zero ((Valuation.ne_zero_iff u).2 ((map_ne_zero (algebraMap K F)).2 hc))
    (hu.1 _) (hu.2 c)

theorem place_algebraMap_le_one4 {K F : Type} [Field K] [Field F] [Algebra K F] {u : Valuation F Γ}
    (hu : IsGeometricValuation K u) (c : K) : u (algebraMap K F c) ≤ 1 := by
  by_cases hc : c = 0
  · simp [hc]
  · exact (place_algebraMap_eq_one5 hu hc).le


theorem lift_hasIntegralSubalgebra {p : ℕ} [Fact p.Prime] {F : Type} [Field F] [Algebra (PadicAlgCl p) F]
    {l : PadicAlgCl p → PadicAlgCl p} {D : Derivation (PadicAlgCl p) F F} (A : SquareStepRayCover l D)
    (hfl : RegularDerivationWithConstantKernel D) (S : DirectionalValuationSystem 2 (PadicAlgCl p) F D) (d : S.Dir) (s : A.I × PadicAlgCl p)
    (A' B' C' : F → F) (hd : IsSquareDecomposition (A.H s.1).toHypotheses2 s.2 A' B' C') (hδ : S.δ d = (A.H s.1).δ s.2)
    (base : Set F) (hVanish : A.HasOrderControlAwayFromBase base s (S.w d)) :
    HasStableBoundarySubalgebra S (lift (A.z s.1 - algebraMap _ F s.2) A' B' C' (S.δ d)) base d := by
  obtain ⟨P, hP, hw⟩ := hVanish
  have hLabelBound : ∀ b ∈ P, IsGeometricValuation (PadicAlgCl p) ((A.H s.1).u b) :=
    fun b hb => ((A.H s.1).place b (hP b hb).1).1
  let R : Subalgebra (PadicAlgCl p) F :=
    { carrier := {g | ∀ b ∈ P, (A.H s.1).u b g ≤ 1}
      mul_mem' := fun {x y} hx hy b hb => by
        rw [map_mul]; exact mul_le_one' (hx b hb) (hy b hb)
      one_mem' := fun b _ => by simp
      add_mem' := fun {x y} hx hy b hb =>
        le_trans (Valuation.map_add _ _ _) (max_le (hx b hb) (hy b hb))
      zero_mem' := fun b _ => by simp
      algebraMap_mem' := fun c b hb => place_algebraMap_le_one4 (hLabelBound b hb) c }
  have hR : ∀ g, g ∈ R ↔ ∀ b ∈ P, (A.H s.1).u b g ≤ 1 := fun g => Iff.rfl
  have hDelta16 : ∀ x ∈ R, S.δ d x ∈ R := fun x hx b hb => by
    rw [hδ]; exact (A.H s.1).proveFueterPolyaFromIntegerStatement s.2 b x (hP b hb).1 (hx b hb)
  have h2 : (2 : F) = algebraMap (PadicAlgCl p) F 2 := (map_ofNat _ 2).symm
  have hDoubleBound2 : (2 : F) ∈ R := by rw [h2]; exact R.algebraMap_mem 2
  have hInvTwoMem : (2 : F)⁻¹ ∈ R := fun b hb => by
    rw [map_inv₀, h2, place_algebraMap_eq_one5 (hLabelBound b hb) two_ne_zero, inv_one]
  have htReal : A.z s.1 - algebraMap _ F s.2 ∈ R := fun b hb => by
    have he : A.z s.1 - algebraMap _ F s.2 =
        (A.z s.1 - algebraMap _ F b) + algebraMap _ F (b - s.2) := by rw [map_sub]; ring
    rw [he]
    refine le_trans (Valuation.map_add _ _ _) (max_le ?_ (place_algebraMap_le_one4 (hLabelBound b hb) _))
    have hpb := (A.H s.1).place b (hP b hb).1
    exact le_one_of_dim_zero_order_nonneg (hpb.1.1 _) (by rw [hpb.2]; exact zero_le_one)
  refine ⟨R, fun g hg => ⟨fun b hb => ?_, fun b hb => ?_⟩, fun g hg => ?_⟩
  · by_cases h0 : g = 0
    · simp [h0]
    · rw [eq_one_of_dim_zero_order_zero ((Valuation.ne_zero_iff _).2 h0) ((hLabelBound b hb).1 g) ((hP b hb).2 g hg)]
  · by_cases h0 : g = 0
    · simp [h0]
    · rw [map_inv₀,
        eq_one_of_dim_zero_order_zero ((Valuation.ne_zero_iff _).2 h0) ((hLabelBound b hb).1 g) ((hP b hb).2 g hg),
        inv_one]
  have hA : A' g ∈ R := fun b hb => (hd.2.2.2 b g (hP b hb).1 (hg b hb)).1
  have hB : B' g ∈ R := fun b hb => (hd.2.2.2 b g (hP b hb).1 (hg b hb)).2.1
  have hC : C' g ∈ R := fun b hb => (hd.2.2.2 b g (hP b hb).1 (hg b hb)).2.2
  refine ⟨fun b hb => hfl.reg _ (hLabelBound b hb) g (hg b hb), hDelta16 g hg, ?_, hw g hg⟩
  unfold lift
  rw [div_eq_mul_inv]
  refine add_mem (mul_mem (mul_mem (pow_mem hA 2) htReal) (pow_mem hB 2))
    (pow_mem (sub_mem (sub_mem (mul_mem ?_ hInvTwoMem) hC) (hDelta16 _ hC)) 2)
  refine sub_mem (sub_mem (sub_mem (hDelta16 _ hg) ?_) ?_) ?_
  · exact mul_mem (mul_mem hDoubleBound2 hA) (hDelta16 _ hA)
  · exact mul_mem (mul_mem (mul_mem hDoubleBound2 htReal) hB) (hDelta16 _ hB)
  · exact mul_mem (pow_mem hB 2) (hDelta16 _ htReal)

theorem le_iff_order_ge_of_dim_zero4 {F : Type} [Field F] (u : Valuation F Γ) (hu : ∀ g, size2 (u g) = 0)
    {g h : F} (hg : g ≠ 0) (hh : h ≠ 0) : u g ≤ u h ↔ secondaryOrder (u h) ≤ secondaryOrder (u g) := by
  have hg' : u g ≠ 0 := (Valuation.ne_zero_iff u).2 hg
  have hh' : u h ≠ 0 := (Valuation.ne_zero_iff u).2 hh
  rw [(dim_order_basic_properties (u g) (u h) hg' hh').2.2.2.2.1, hu, hu]
  simp

theorem le_one_iff_order_nonneg_of_dim_zero2 {F : Type} [Field F] (u : Valuation F Γ) (hu : ∀ g, size2 (u g) = 0)
    {g : F} (hg : g ≠ 0) : u g ≤ 1 ↔ 0 ≤ secondaryOrder (u g) := by
  have h1 := le_iff_order_ge_of_dim_zero4 u hu hg one_ne_zero
  rwa [map_one, (dim_order_basic_properties 1 1 one_ne_zero one_ne_zero).2.2.2.2.2.2.2] at h1

theorem order_pow_nat {γ : Γ} (hγ : γ ≠ 0) (k : ℕ) : secondaryOrder (γ ^ k) = k * secondaryOrder γ := by
  induction k with
  | zero => simpa using (dim_order_basic_properties 1 1 one_ne_zero one_ne_zero).2.2.2.2.2.2.2
  | succ k ih =>
    rw [pow_succ, (dim_order_basic_properties _ _ (pow_ne_zero _ hγ) hγ).2.1, ih]
    push_cast
    ring

theorem order_zpow3 {γ : Γ} (hγ : γ ≠ 0) (n : ℤ) : secondaryOrder (γ ^ n) = n * secondaryOrder γ := by
  cases n with
  | ofNat k => simpa using order_pow_nat hγ k
  | negSucc k =>
    rw [zpow_negSucc, (dim_order_basic_properties _ _ (pow_ne_zero _ hγ) hγ).2.2.2.1, order_pow_nat hγ]
    rw [Int.negSucc_eq]
    push_cast
    ring

theorem lift_agreesWithPlaceOn {p : ℕ} [Fact p.Prime] {F : Type} [Field F] [Algebra (PadicAlgCl p) F]
    {l : PadicAlgCl p → PadicAlgCl p} {D : Derivation (PadicAlgCl p) F F} (A : SquareStepRayCover l D)
    (hfl : RegularDerivationWithConstantKernel D) (S : DirectionalValuationSystem 2 (PadicAlgCl p) F D) (d : S.Dir) (s : A.I × PadicAlgCl p)
    (A' B' C' : F → F) (hd : IsSquareDecomposition (A.H s.1).toHypotheses2 s.2 A' B' C') (hδ : S.δ d = (A.H s.1).δ s.2)
    (coversZerosOfPolynomial : Set F) (productConfig : A.agreesWithPlaceOn coversZerosOfPolynomial s (S.w d)) :
    agreesWithPlaceOn S (lift (A.z s.1 - algebraMap _ F s.2) A' B' C' (S.δ d)) coversZerosOfPolynomial d
      ((A.H s.1).u s.2) := by
  have hBounds2 : InOpenDiscOrAnnulus (A.c s.1) s.2 := productConfig.1
  obtain ⟨hLabelBound, hπ⟩ := (A.H s.1).place s.2 hBounds2
  have hlg : ∀ g, size2 ((A.H s.1).u s.2 g) = 0 := hLabelBound.1
  have hPiNeZero : A.z s.1 - algebraMap (PadicAlgCl p) F s.2 ≠ 0 := by
    intro h
    rw [h, map_zero] at hπ
    simp [secondaryOrder] at hπ
  have hNonzero : ∀ x : F, x ≠ 0 → (A.H s.1).u s.2 x ≠ 0 :=
    fun x hx => ((Valuation.ne_zero_iff _).2 hx)
  have hPiValue : (A.H s.1).u s.2 (A.z s.1 - algebraMap (PadicAlgCl p) F s.2) ≤ 1 :=
    (le_one_iff_order_nonneg_of_dim_zero2 _ hlg hPiNeZero).2 (by rw [hπ]; norm_num)
  have h2 : (A.H s.1).u s.2 2 = 1 := by
    have h2K : (2 : PadicAlgCl p) ≠ 0 := two_ne_zero
    have hTwoNe2 : (2 : F) = algebraMap (PadicAlgCl p) F 2 := (map_ofNat _ 2).symm
    have hPow20 : (2 : F) ≠ 0 := by
      rw [hTwoNe2]
      exact (map_ne_zero_iff _ (algebraMap (PadicAlgCl p) F).injective).2 h2K
    have hA1 := dim_order_basic_properties 1 1 one_ne_zero one_ne_zero
    refine (dim_order_basic_properties _ _ (hNonzero _ hPow20) one_ne_zero).2.2.2.2.2.1 ?_ ?_
    · rw [hlg, hA1.2.2.2.2.2.2.1]
    · rw [hA1.2.2.2.2.2.2.2, hTwoNe2]
      exact hLabelBound.2 2
  unfold agreesWithPlaceOn
  refine ⟨hLabelBound, ⟨_, hπ⟩, ?_, ?_, ?_⟩
  · intro g hKey
    have hg : g ≠ 0 := by
      rintro rfl
      exact hKey (map_zero D)
    have hreg : ∀ x, (A.H s.1).u s.2 x ≤ 1 → (A.H s.1).u s.2 (D x) ≤ 1 :=
      fun x hx => hfl.reg _ hLabelBound x hx
    refine ⟨fun h0 => ?_, ?_⟩
    · exact (le_one_iff_order_nonneg_of_dim_zero2 _ hlg hKey).1 (hreg g ((le_one_iff_order_nonneg_of_dim_zero2 _ hlg hg).2 h0))
    · set u := (A.H s.1).u s.2 with hu
      set π := A.z s.1 - algebraMap (PadicAlgCl p) F s.2 with hPermDef
      set n := secondaryOrder (u g) with hn
      set e := g * π ^ (-n) with he
      have he0 : e ≠ 0 := mul_ne_zero hg (zpow_ne_zero _ hPiNeZero)
      have hValPi : u π ≠ 0 := hNonzero _ hPiNeZero
      have hOrdAux : secondaryOrder (u e) = 0 := by
        rw [he, map_mul, (dim_order_basic_properties _ _ (hNonzero _ hg) (hNonzero _ (zpow_ne_zero _ hPiNeZero))).2.1, map_zpow₀,
          order_zpow3 hValPi, hπ, ← hn]
        ring
      have he1 : u e ≤ 1 := (le_one_iff_order_nonneg_of_dim_zero2 _ hlg he0).2 hOrdAux.ge
      have hControl4 : g = e * π ^ n := by
        rw [he, mul_assoc, ← zpow_add₀ hPiNeZero, neg_add_cancel, zpow_zero, mul_one]
      have hDg : D g = D e * π ^ n + e * ((n : F) * (π ^ (n - 1) * D π)) := by
        conv_lhs => rw [hControl4]
        rw [Derivation.leibniz, Derivation.leibniz_zpow]
        simp only [smul_eq_mul, zsmul_eq_mul]
        ring
      have hn1 : u (n : F) ≤ 1 := by
        by_cases hnNonneg : (n : F) = 0
        · rw [hnNonneg, map_zero]
          exact zero_le
        · refine (le_one_iff_order_nonneg_of_dim_zero2 _ hlg hnNonneg).2 ?_
          rw [← map_intCast (algebraMap (PadicAlgCl p) F) n]
          exact (hLabelBound.2 _).ge
      have hDPiNe : u (D π) ≤ 1 := hreg π hPiValue
      have hpn : π ^ n = π ^ (n - 1) * π := by
        rw [← zpow_add_one₀ hPiNeZero, sub_add_cancel]
      have hb : u (D g) ≤ u (π ^ (n - 1)) := by
        rw [hDg]
        apply Valuation.map_add_le
        · rw [Valuation.map_mul u (D e), hpn, Valuation.map_mul u (π ^ (n - 1))]
          calc u (D e) * (u (π ^ (n - 1)) * u π) ≤ u (π ^ (n - 1)) * u π :=
                mul_le_of_le_one_left' (hreg e he1)
            _ ≤ u (π ^ (n - 1)) := mul_le_of_le_one_right' hPiValue
        · rw [Valuation.map_mul u e, Valuation.map_mul u (n : F), Valuation.map_mul u (π ^ (n - 1))]
          calc u e * (u (n : F) * (u (π ^ (n - 1)) * u (D π)))
              ≤ u (n : F) * (u (π ^ (n - 1)) * u (D π)) := mul_le_of_le_one_left' he1
            _ ≤ u (π ^ (n - 1)) * u (D π) := mul_le_of_le_one_left' hn1
            _ ≤ u (π ^ (n - 1)) := mul_le_of_le_one_right' hDPiNe
      have reduction_main2 := (le_iff_order_ge_of_dim_zero4 _ hlg hKey (zpow_ne_zero _ hPiNeZero)).1 hb
      rw [map_zpow₀, order_zpow3 hValPi, hπ] at reduction_main2
      linarith
  · intro g
    rw [hδ]
    have hc : ∀ x, (A.H s.1).u s.2 ((A.H s.1).δ s.2 x) ≤ (A.H s.1).u s.2 x :=
      fun x => ((A.H s.1).centre s.2 x hBounds2).1
    refine ⟨hc g, ?_⟩
    have hP := hd.2.2.1 hBounds2
    set u := (A.H s.1).u s.2 with hu
    set π := A.z s.1 - algebraMap (PadicAlgCl p) F s.2 with hPermDef
    set δ := (A.H s.1).δ s.2 with hDeltaDef
    have ha : u (A' g) ^ 2 ≤ u g := by simpa [map_pow] using (hP g).1
    have hb : u π * u (B' g) ^ 2 ≤ u g := by simpa [map_mul, map_pow] using (hP g).2.1
    have hcc : u (C' g) ≤ u g := (hP g).2.2
    have t1 : u (2 * A' g * δ (A' g)) ≤ u g := by
      rw [map_mul, map_mul, h2, one_mul]
      calc u (A' g) * u (δ (A' g)) ≤ u (A' g) * u (A' g) := mul_le_mul_right (hc _) _
        _ = u (A' g) ^ 2 := (sq _).symm
        _ ≤ u g := ha
    have t2 : u (2 * π * B' g * δ (B' g)) ≤ u g := by
      rw [map_mul, map_mul, map_mul, h2, one_mul]
      calc u π * u (B' g) * u (δ (B' g)) ≤ u π * u (B' g) * u (B' g) :=
            mul_le_mul_right (hc _) _
        _ = u π * u (B' g) ^ 2 := by rw [sq, mul_assoc]
        _ ≤ u g := hb
    have hEstimate13 : u (B' g ^ 2 * δ π) ≤ u g := by
      rw [map_mul, map_pow]
      calc u (B' g) ^ 2 * u (δ π) ≤ u (B' g) ^ 2 * u π := mul_le_mul_right (hc _) _
        _ = u π * u (B' g) ^ 2 := mul_comm _ _
        _ ≤ u g := hb
    have hX : u ((δ g - 2 * A' g * δ (A' g) - 2 * π * B' g * δ (B' g) - B' g ^ 2 * δ π) / 2
        - C' g - δ (C' g)) ≤ u g := by
      refine Valuation.map_sub_le _ (Valuation.map_sub_le _ ?_ hcc) ((hc _).trans hcc)
      rw [map_div₀, h2, div_one]
      exact Valuation.map_sub_le _ (Valuation.map_sub_le _ (Valuation.map_sub_le _ (hc g) t1) t2) hEstimate13
    unfold lift
    apply Valuation.map_add_le
    · rw [mul_assoc, map_mul, map_pow, sq (u g)]
      exact mul_le_mul' (by simpa [map_pow] using ha) (by simpa [map_mul, map_pow] using hb)
    · rw [map_pow]
      exact pow_le_pow_left' hX 2
  · intro g hg
    exact ⟨(productConfig.2 g hg).1, (productConfig.2 g hg).2.1⟩

theorem lift_exists_agreeing_place {p : ℕ} [Fact p.Prime] {F : Type} [Field F] [Algebra (PadicAlgCl p) F]
    {l : PadicAlgCl p → PadicAlgCl p} {D : Derivation (PadicAlgCl p) F F} (A : SquareStepRayCover l D)
    (hfl : RegularDerivationWithConstantKernel D) (S : DirectionalValuationSystem 2 (PadicAlgCl p) F D) (d : S.Dir) (s : A.I × PadicAlgCl p)
    (A' B' C' : F → F) (hd : IsSquareDecomposition (A.H s.1).toHypotheses2 s.2 A' B' C') (hδ : S.δ d = (A.H s.1).δ s.2)
    (coversZerosOfPolynomial : Set F) (productConfig : A.agreesWithPlaceOn coversZerosOfPolynomial s (S.w d)) :
    HasCompatibleBoundaryPlace S (lift (A.z s.1 - algebraMap _ F s.2) A' B' C' (S.δ d)) coversZerosOfPolynomial d :=
  ⟨_, lift_agreesWithPlaceOn A hfl S d s A' B' C' hd hδ coversZerosOfPolynomial productConfig⟩

theorem base_eq_of_directional_eq {p : ℕ} {K F : Type} [Field K] [Field F] [Algebra K F]
    {D : Derivation K F F} (S : DirectionalValuationSystem p K F D) (d : S.Dir) (x y : F)
    (h : S.w d x = S.w d y) : S.projectedUnitValuation x = S.projectedUnitValuation y :=
  le_antisymm ((directional_le_base_and_p_lt_one S d).1 x y h.le) ((directional_le_base_and_p_lt_one S d).1 y x h.ge)

theorem isApproximateSquareBasis_of_odd_order {p : ℕ} [Fact p.Prime] {F : Type} [Field F] [Algebra (PadicAlgCl p) F]
    {D : Derivation (PadicAlgCl p) F F} (S : DirectionalValuationSystem 2 (PadicAlgCl p) F D) (d : S.Dir) {z : F}
    {c a : PadicAlgCl p} (H : Hypotheses2 D z c) (A B C : F → F) (hd : IsSquareDecomposition H a A B C)
    (hodd : Odd (secondaryOrder (S.w d (z - algebraMap _ F a))))
    (hRay : ∀ g h, (∀ ρ, AdmissibleRadius c a ρ → H.v a ρ g ≤ H.v a ρ h) → S.w d g ≤ S.w d h) :
    IsApproximateSquareBasis S.projectedUnitValuation (z - algebraMap _ F a) := by
  set t := z - algebraMap _ F a with ht
  have hB := (directional_le_base_and_p_lt_one S d).1
  have exists_period_representation2 : secondaryOrder (0 : Γ) = 0 := by simp [secondaryOrder]
  have hTNeZero : t ≠ 0 := by
    intro h0
    rw [h0, Valuation.map_zero, exists_period_representation2] at hodd
    obtain ⟨k, hk⟩ := hodd
    omega
  have hwt : S.w d t ≠ 0 := (Valuation.ne_zero_iff _).2 hTNeZero
  refine ⟨hTNeZero, ?_, ?_⟩
  · intro x y
    by_cases hx : x = 0
    · subst hx; simp
    by_cases hy : y = 0
    · subst hy; simp
    have hwx : S.w d x ≠ 0 := (Valuation.ne_zero_iff _).2 hx
    have hwy : S.w d y ≠ 0 := (Valuation.ne_zero_iff _).2 hy
    have hNonzero : S.w d (x ^ 2) ≠ S.w d (t * y ^ 2) := by
      intro heq
      have h1 := congrArg secondaryOrder heq
      rw [Valuation.map_pow, Valuation.map_mul, Valuation.map_pow, pow_two, pow_two,
        (dim_order_basic_properties _ _ hwx hwx).2.1, (dim_order_basic_properties _ _ hwt (mul_ne_zero hwy hwy)).2.1,
        (dim_order_basic_properties _ _ hwy hwy).2.1] at h1
      obtain ⟨k, hk⟩ := hodd
      omega
    have hsum := Valuation.map_add_of_distinct_val (S.w d) hNonzero
    rw [← Valuation.map_pow, ← Valuation.map_pow, ← Valuation.map_mul]
    rcases le_total (S.w d (x ^ 2)) (S.w d (t * y ^ 2)) with h | h
    · rw [max_eq_right h] at hsum
      rw [max_eq_right (hB _ _ h)]
      exact base_eq_of_directional_eq S d _ _ hsum
    · rw [max_eq_left h] at hsum
      rw [max_eq_left (hB _ _ h)]
      exact base_eq_of_directional_eq S d _ _ hsum
  · intro g
    refine ⟨A g, B g, ?_⟩
    have h1 : g - A g ^ 2 - t * B g ^ 2 = 2 * C g := by
      have := hd.1 g
      linear_combination this
    rw [h1, ← Valuation.map_mul]
    apply hB
    rw [Valuation.map_mul, Valuation.map_mul]
    gcongr
    exact hRay _ _ fun ρ hρ => ((hd.2.1 ρ hρ) g).2.2

theorem derivation_mul_shift_le {p : ℕ} [Fact p.Prime] {F : Type} [Field F] [Algebra (PadicAlgCl p) F]
    {D : Derivation (PadicAlgCl p) F F} {z : F} {c a : PadicAlgCl p} (H : Hypotheses2 D z c)
    (w : Valuation F Γ) (hRay : ∀ g h, (∀ ρ, AdmissibleRadius c a ρ → H.v a ρ g ≤ H.v a ρ h) → w g ≤ w h)
    (g : F) : w (D g * (z - algebraMap _ F a)) ≤ w (g * D (z - algebraMap _ F a)) := by
  have hD : D (z - algebraMap _ F a) = D z := by simp
  rw [hD]
  apply hRay
  intro ρ hρ
  have hRhoPos : algebraMap (PadicAlgCl p) F ρ ≠ 0 := by
    rw [ne_eq, map_eq_zero_iff _ (algebraMap (PadicAlgCl p) F).injective]
    exact hρ.2.1
  have hg := H.coneMetricMatrix a ρ hρ Polynomial.X
  rw [Polynomial.aeval_X, Polynomial.support_X, Finset.sup_singleton, Polynomial.coeff_X_one,
    map_one, map_one, map_div₀] at hg
  have hWitness : H.v a ρ (z - algebraMap _ F a) = H.v a ρ (algebraMap _ F ρ) := by
    have hNonzero : H.v a ρ (algebraMap _ F ρ) ≠ 0 := by
      rw [ne_eq, Valuation.zero_iff]; exact hRhoPos
    rw [div_eq_one_iff_eq hNonzero] at hg
    exact hg
  have hl := H.profile_le_add_abs a ρ hρ g
  rw [map_mul, map_mul, hWitness]
  rw [map_mul] at hl
  exact hl

theorem base_derivation_ratio_eq {K F : Type} [Field K] [Field F] [Algebra K F] {D : Derivation K F F}
    (S : DirectionalValuationSystem 2 K F D) (t : F) (hB : IsDerivativeControlParameter2 S t) (τ : S.Dir → F)
    (hlip : ∀ d g, S.w d (D g * τ d) ≤ S.w d (g * D (τ d))) (d : S.Dir) :
    S.projectedUnitValuation (D (τ d)) * S.projectedUnitValuation t = S.projectedUnitValuation (τ d) * S.projectedUnitValuation (D t) := by
  have h1 := hB.2 (τ d)
  have h2 := (directional_le_base_and_p_lt_one S d).1 _ _ (hlip d t)
  rw [map_mul] at h1
  rw [map_mul, map_mul] at h2
  apply le_antisymm h1
  rw [mul_comm (S.projectedUnitValuation (τ d)), mul_comm (S.projectedUnitValuation (D (τ d)))]
  exact h2

theorem order_derivation_gap_le {K F : Type} [Field K] [Field F] [Algebra K F] {D : Derivation K F F}
    (S : DirectionalValuationSystem 2 K F D) (t : F) (hB : IsDerivativeControlParameter2 S t) (hDNe : D t ≠ 0) (τ : S.Dir → F)
    (hτ : ∀ d, τ d ≠ 0 ∧ D (τ d) ≠ 0) (hlip : ∀ d g, S.w d (D g * τ d) ≤ S.w d (g * D (τ d)))
    (g : F) (hg : g ≠ 0) (heq : S.projectedUnitValuation (D g * t) = S.projectedUnitValuation g * S.projectedUnitValuation (D t)) (d : S.Dir) :
    D g ≠ 0 ∧
      secondaryOrder (S.w d g) + secondaryOrder (S.w d (D (τ d))) ≤ secondaryOrder (S.w d (D g)) + secondaryOrder (S.w d (τ d)) := by
  have ht : t ≠ 0 := by
    rintro rfl
    exact hDNe (map_zero D)
  have hKey : D g ≠ 0 := by
    intro h
    rw [h, zero_mul, map_zero] at heq
    exact (mul_ne_zero ((Valuation.ne_zero_iff _).2 hg) ((Valuation.ne_zero_iff _).2 hDNe))
      heq.symm
  refine ⟨hKey, ?_⟩
  obtain ⟨hTauNonneg, hTauUpper4⟩ := hτ d
  have hrel := base_derivation_ratio_eq S t hB τ hlip d
  have hw0 : S.projectedUnitValuation (D g * τ d) = S.projectedUnitValuation (g * D (τ d)) := by
    rw [map_mul, map_mul]
    have hc : S.projectedUnitValuation t ≠ 0 := (Valuation.ne_zero_iff _).2 ht
    apply mul_right_cancel₀ hc
    rw [map_mul] at heq
    calc S.projectedUnitValuation (D g) * S.projectedUnitValuation (τ d) * S.projectedUnitValuation t = (S.projectedUnitValuation (D g) * S.projectedUnitValuation t) * S.projectedUnitValuation (τ d) := by ac_rfl
      _ = S.projectedUnitValuation g * (S.projectedUnitValuation (τ d) * S.projectedUnitValuation (D t)) := by rw [heq]; ac_rfl
      _ = S.projectedUnitValuation g * S.projectedUnitValuation (D (τ d)) * S.projectedUnitValuation t := by rw [← hrel]; ac_rfl
  have hlg : size2 (S.w d (D g * τ d)) = size2 (S.w d (g * D (τ d))) := by
    rw [S.size, S.size, hw0]
  have n1 : S.w d (D g * τ d) ≠ 0 := (Valuation.ne_zero_iff _).2 (mul_ne_zero hKey hTauNonneg)
  have hFirstBound4 : S.w d (g * D (τ d)) ≠ 0 := (Valuation.ne_zero_iff _).2 (mul_ne_zero hg hTauUpper4)
  rcases ((dim_order_basic_properties _ _ n1 hFirstBound4).2.2.2.2.1).1 (hlip d g) with h | ⟨-, h⟩
  · exact absurd hlg (ne_of_lt h)
  · rw [map_mul, map_mul,
      (dim_order_basic_properties _ _ ((Valuation.ne_zero_iff _).2 hg) ((Valuation.ne_zero_iff _).2 hTauUpper4)).2.1,
      (dim_order_basic_properties _ _ ((Valuation.ne_zero_iff _).2 hKey) ((Valuation.ne_zero_iff _).2 hTauNonneg)).2.1]
      at h
    linarith

theorem order_derivation_nonneg_of_order_zero {K F : Type} [Field K] [Field F] [Algebra K F] {D : Derivation K F F}
    (S : DirectionalValuationSystem 2 K F D) (t : F) (hB : IsDerivativeControlParameter2 S t) (hDNe : D t ≠ 0) (τ : S.Dir → F)
    (hτ : ∀ d, τ d ≠ 0 ∧ D (τ d) ≠ 0) (hlip : ∀ d g, S.w d (D g * τ d) ≤ S.w d (g * D (τ d)))
    (h1 : ∀ d, secondaryOrder (S.w d (τ d)) - secondaryOrder (S.w d (D (τ d))) ≤ 1)
    (g : F) (hg : g ≠ 0) (heq : S.projectedUnitValuation (D g * t) = S.projectedUnitValuation g * S.projectedUnitValuation (D t)) (d : S.Dir)
    (hz : secondaryOrder (S.w d g) = 0) : 0 ≤ secondaryOrder (S.w d (D g)) := by
  have hKey := (order_derivation_gap_le S t hB hDNe τ hτ hlip g hg heq d).1
  have hValGNeZero : S.projectedUnitValuation g ≠ 0 := (Valuation.ne_zero_iff _).2 hg
  obtain ⟨c, hc⟩ := S.scale g
  have hc0 : c ≠ 0 := by
    rintro rfl
    rw [map_zero, map_zero] at hc
    exact hValGNeZero hc
  have hci : algebraMap K F c⁻¹ ≠ 0 := (map_ne_zero _).2 (inv_ne_zero hc0)
  have hA1 := dim_order_basic_properties (1 : Γ) 1 one_ne_zero one_ne_zero
  have hDimZero : size2 (1 : Γ) = 0 := hA1.2.2.2.2.2.2.1
  have hOrderOne2 : secondaryOrder (1 : Γ) = 0 := hA1.2.2.2.2.2.2.2
  have hDg : D (algebraMap K F c⁻¹ * g) = algebraMap K F c⁻¹ * D g := by
    rw [Derivation.leibniz, Derivation.map_algebraMap, smul_zero, add_zero, smul_eq_mul]
  have hBaseOne : S.projectedUnitValuation (algebraMap K F c⁻¹ * g) = 1 := by
    rw [map_mul, hc, ← map_mul, ← RingHom.map_mul, inv_mul_cancel₀ hc0, map_one, map_one]
  have hValConst : secondaryOrder (S.w d (algebraMap K F c⁻¹)) = 0 := S.const d _
  have hWConstNe : S.w d (algebraMap K F c⁻¹) ≠ 0 := (Valuation.ne_zero_iff _).2 hci
  have hOneLeWidth : S.w d (algebraMap K F c⁻¹ * g) = 1 := by
    have hNonzero : S.w d (algebraMap K F c⁻¹ * g) ≠ 0 :=
      (Valuation.ne_zero_iff _).2 (mul_ne_zero hci hg)
    refine (dim_order_basic_properties _ _ hNonzero one_ne_zero).2.2.2.2.2.1 ?_ ?_
    · rw [S.size, hBaseOne, hDimZero]
    · rw [map_mul, (dim_order_basic_properties _ _ hWConstNe ((Valuation.ne_zero_iff _).2 hg)).2.1, hValConst, hz,
        hOrderOne2, add_zero]
  obtain ⟨c', hc'⟩ := S.value d _ (le_of_eq hOneLeWidth)
  set h := algebraMap K F c⁻¹ * g - algebraMap K F c' with hh
  have hDEstimate : D h = algebraMap K F c⁻¹ * D g := by
    rw [hh, map_sub, Derivation.map_algebraMap, sub_zero, hDg]
  have hhNonneg2 : h ≠ 0 := by
    intro h0
    have := hDEstimate
    rw [h0, map_zero] at this
    exact mul_ne_zero hci hKey this.symm
  have hWNe2 : S.w d h ≠ 0 := (Valuation.ne_zero_iff _).2 hhNonneg2
  have hDimH : size2 (S.w d h) ≤ 0 := by
    rcases ((dim_order_basic_properties _ _ hWNe2 one_ne_zero).2.2.2.2.1).1 (le_of_lt hc') with h' | ⟨h', -⟩
    · linarith
    · linarith
  have hValH2 : S.projectedUnitValuation h ≤ 1 := by
    refine ((dim_order_basic_properties _ _ ((Valuation.ne_zero_iff _).2 hhNonneg2) one_ne_zero).2.2.2.2.1).2 ?_
    rw [hDimZero, hOrderOne2, S.real2, ← S.size d]
    rcases lt_or_eq_of_le hDimH with h' | h'
    · exact Or.inl h'
    · exact Or.inr ⟨h', le_refl _⟩
  have hBaseDtNe : S.projectedUnitValuation (D t) ≠ 0 := (Valuation.ne_zero_iff _).2 hDNe
  have hBaseMulEq : S.projectedUnitValuation (D h * t) = S.projectedUnitValuation (D t) := by
    rw [hDEstimate, mul_assoc, map_mul, heq, ← mul_assoc, ← map_mul, hBaseOne, one_mul]
  have hBounded3 : S.projectedUnitValuation (D h * t) ≤ S.projectedUnitValuation h * S.projectedUnitValuation (D t) := hB.2 h
  have hMulLe40 : S.projectedUnitValuation h * S.projectedUnitValuation (D t) ≤ S.projectedUnitValuation (D t) := mul_le_of_le_one_left' hValH2
  have hBaseMul : S.projectedUnitValuation (D h * t) = S.projectedUnitValuation h * S.projectedUnitValuation (D t) :=
    le_antisymm hBounded3 (by rw [hBaseMulEq]; exact hMulLe40)
  have hBaseHOne : S.projectedUnitValuation h = 1 := by
    apply mul_right_cancel₀ hBaseDtNe
    rw [one_mul, ← hBaseMul, hBaseMulEq]
  have hOneLeVal2 : 1 ≤ secondaryOrder (S.w d h) := by
    by_contra hcon
    refine absurd hc'
      (not_lt.2 (((dim_order_basic_properties _ _ one_ne_zero hWNe2).2.2.2.2.1).2 (Or.inr ⟨?_, ?_⟩)))
    · rw [hDimZero, S.size, hBaseHOne, hDimZero]
    · rw [hOrderOne2]; omega
  obtain ⟨-, hk⟩ := order_derivation_gap_le S t hB hDNe τ hτ hlip h hhNonneg2 hBaseMul d
  have hValDEq : secondaryOrder (S.w d (D h)) = secondaryOrder (S.w d (D g)) := by
    rw [hDEstimate, map_mul, (dim_order_basic_properties _ _ hWConstNe ((Valuation.ne_zero_iff _).2 hKey)).2.1, hValConst,
      zero_add]
  have := h1 d
  linarith

theorem derivation_bounds_of_order_gap {K F : Type} [Field K] [Field F] [Algebra K F] {D : Derivation K F F}
    (S : DirectionalValuationSystem 2 K F D) (t : F) (hB : IsDerivativeControlParameter2 S t) (hDNe : D t ≠ 0) (τ : S.Dir → F)
    (hτ : ∀ d, τ d ≠ 0 ∧ D (τ d) ≠ 0) (hlip : ∀ d g, S.w d (D g * τ d) ≤ S.w d (g * D (τ d)))
    (X : Set S.Dir) (h1 : ∀ d, secondaryOrder (S.w d (τ d)) - secondaryOrder (S.w d (D (τ d))) ≤ 1)
    (h0 : ∀ d ∈ X, secondaryOrder (S.w d (τ d)) - secondaryOrder (S.w d (D (τ d))) ≤ 0) : HasAdaptedDerivativeParameter S X := by
  refine ⟨t, hB, hDNe, fun g hg heq d => ?_⟩
  obtain ⟨-, hk⟩ := order_derivation_gap_le S t hB hDNe τ hτ hlip g hg heq d
  have ha : secondaryOrder (S.w d g) - 1 ≤ secondaryOrder (S.w d (D g)) := by
    have := h1 d
    linarith
  refine ⟨ha, fun hgValAux => ?_, fun hX => ?_⟩
  · rcases lt_or_eq_of_le hgValAux with hpos | hZeroTerm
    · linarith
    · exact order_derivation_nonneg_of_order_zero S t hB hDNe τ hτ hlip h1 g hg heq d hZeroTerm.symm
  · have := h0 d hX
    linarith

theorem order_eq_zero_iff_eq_one_of_dim_zero (γ : Γ) (hγ : γ ≠ 0) (hl : size2 γ = 0) : secondaryOrder γ = 0 ↔ γ = 1 := by
  obtain ⟨x, rfl⟩ := WithZero.ne_zero_iff_exists.mp hγ
  have hl' : (ofLex (Multiplicative.toAdd x)).1 = 0 := by simpa [size2] using hl
  have ho : secondaryOrder (x : Γ) = -(ofLex (Multiplicative.toAdd x)).2 := by simp [secondaryOrder]
  rw [ho, neg_eq_zero, ← WithZero.coe_one, WithZero.coe_inj]
  constructor
  · intro h2
    have hy : ofLex (Multiplicative.toAdd x) = 0 := Prod.ext hl' h2
    have : Multiplicative.toAdd x = 0 := by simpa using congrArg toLex hy
    simpa using congrArg Multiplicative.ofAdd this
  · rintro rfl
    rfl

theorem order_eq_zero_iff_le_one_and_inv {K F : Type} [Field K] [Field F] [Algebra K F] (v : Valuation F Γ)
    (hWitness : IsGeometricValuation K v) (g : F) (hg : g ≠ 0) : secondaryOrder (v g) = 0 ↔ (v g ≤ 1 ∧ v g⁻¹ ≤ 1) := by
  have hNonzero : v g ≠ 0 := (Valuation.ne_zero_iff v).mpr hg
  rw [order_eq_zero_iff_eq_one_of_dim_zero (v g) hNonzero (hWitness.1 g), map_inv₀, inv_le_one₀ (zero_lt_iff.mpr hNonzero)]
  exact ⟨fun h => ⟨h.le, h.ge⟩, fun h => le_antisymm h.1 h.2⟩

theorem lt_one_iff_not_inv_le_one {F : Type} [Field F] (v : Valuation F Γ) (g : F) (hg : g ≠ 0) :
    v g < 1 ↔ ¬ v g⁻¹ ≤ 1 := by
  have hNonzero : v g ≠ 0 := (Valuation.ne_zero_iff v).mpr hg
  rw [map_inv₀, inv_le_one₀ (zero_lt_iff.mpr hNonzero), not_le]

theorem order_ne_zero_and_lt_one_iff_of_same_ring {K F : Type} [Field K] [Field F] [Algebra K F] (v v' : Valuation F Γ)
    (hWitness : IsGeometricValuation K v) (hv' : IsGeometricValuation K v') (h : ∀ g, v g ≤ 1 ↔ v' g ≤ 1) (g : F) :
    (secondaryOrder (v g) ≠ 0 ↔ secondaryOrder (v' g) ≠ 0) ∧ (v g < 1 ↔ v' g < 1) := by
  by_cases hg : g = 0
  · subst hg
    simp
  refine ⟨?_, ?_⟩
  · rw [not_iff_not, order_eq_zero_iff_le_one_and_inv v hWitness g hg, order_eq_zero_iff_le_one_and_inv v' hv' g hg, h g, h g⁻¹]
  · rw [lt_one_iff_not_inv_le_one v g hg, lt_one_iff_not_inv_le_one v' g hg, h g⁻¹]

theorem norm_prime_le_norm_two (p : ℕ) [hp : Fact p.Prime] :
    ‖((p : ℕ) : PadicAlgCl p)‖ ≤ ‖((2 : ℕ) : PadicAlgCl p)‖ := by
  have h : ∀ n : ℕ, ‖((n : ℕ) : PadicAlgCl p)‖ = ‖((n : ℕ) : ℚ_[p])‖ := fun n => by
    rw [← PadicAlgCl.norm_extends p (n : ℚ_[p]), map_natCast]
  rw [h, h]
  by_cases h2 : p = 2
  · subst h2
    exact le_rfl
  · rw [(Padic.norm_natCast_eq_one_iff).2 ((Nat.coprime_primes hp.out Nat.prime_two).2 h2)]
    exact Padic.norm_p_lt_one.le

theorem valuation_le_two_mul_of_norm_le {p : ℕ} [Fact p.Prime] {F : Type} [Field F]
    [Algebra (PadicAlgCl p) F] {l : PadicAlgCl p → PadicAlgCl p}
    {D : Derivation (PadicAlgCl p) F F} (A : SquareStepRayCover l D) (s : A.I × PadicAlgCl p)
    {w : Valuation F Γ} (hRay : A.IsOddRayValuation s w) (x c : PadicAlgCl p) (hc : c ≠ 0)
    (hx : ‖x‖ ≤ ‖((2 : ℕ) : PadicAlgCl p)‖ * ‖c‖) :
    w (algebraMap _ F x) ≤ w ((2 : ℕ) : F) * w (algebraMap _ F c) := by
  have h2 : ((2 : ℕ) : F) = algebraMap _ F ((2 : ℕ) : PadicAlgCl p) := (map_natCast _ _).symm
  rw [h2, ← map_mul, ← map_mul]
  apply hRay.2.2
  intro ρ _
  set V := (A.H s.1).v s.2 ρ
  by_cases hx0 : x = 0
  · rw [hx0, map_zero, map_zero]
    exact zero_le'
  have hNonzero : ((2 : ℕ) : PadicAlgCl p) * c ≠ 0 :=
    mul_ne_zero (Nat.cast_ne_zero.2 (by norm_num)) hc
  have h1 : V (algebraMap _ F x) ≠ 0 := by
    rw [Valuation.ne_zero_iff]
    exact (map_ne_zero _).2 hx0
  have h3 : V (algebraMap _ F (((2 : ℕ) : PadicAlgCl p) * c)) ≠ 0 := by
    rw [Valuation.ne_zero_iff]
    exact (map_ne_zero _).2 hNonzero
  have hlg : size2 (V (algebraMap _ F x)) ≤
      size2 (V (algebraMap _ F (((2 : ℕ) : PadicAlgCl p) * c))) := by
    rw [(A.H s.1).norm, (A.H s.1).norm, norm_mul]
    exact Real.log_le_log (norm_pos_iff.2 hx0) hx
  have reduction_main2 : secondaryOrder (V (algebraMap _ F (((2 : ℕ) : PadicAlgCl p) * c))) ≤
      secondaryOrder (V (algebraMap _ F x)) := by
    rw [(A.H s.1).real, (A.H s.1).real]
  rw [(dim_order_basic_properties _ _ h1 h3).2.2.2.2.1]
  rcases hlg.lt_or_eq with h | h
  · exact Or.inl h
  · exact Or.inr ⟨h, reduction_main2⟩

theorem stepBounds_of_agreeing_place {p : ℕ} [Fact p.Prime] {F : Type} [Field F] [Algebra (PadicAlgCl p) F]
    {l : PadicAlgCl p → PadicAlgCl p} {D : Derivation (PadicAlgCl p) F F} (A : SquareStepRayCover l D)
    (S : DirectionalValuationSystem 2 (PadicAlgCl p) F D) (d : S.Dir) (s : A.I × PadicAlgCl p)
    (hδ : S.δ d = (A.H s.1).δ s.2) (hRay : A.IsOddRayValuation s (S.w d)) (coversZerosOfPolynomial : Set F)
    (productConfig : A.agreesWithPlaceOn coversZerosOfPolynomial s (S.w d)) (v : Valuation F Γ) (hWitness : IsGeometricValuation (PadicAlgCl p) v)
    (hAgreement : ∀ g, v g ≤ 1 ↔ (A.H s.1).u s.2 g ≤ 1) :
    ValuationResidueCompatibility 2 (PadicAlgCl p) coversZerosOfPolynomial (S.w d) (S.δ d) v := by
  set u := (A.H s.1).u s.2 with huDef
  have hu : IsGeometricValuation (PadicAlgCl p) u := ((A.H s.1).place s.2 productConfig.1).1
  have hIndexJ := order_ne_zero_and_lt_one_iff_of_same_ring v u hWitness hu hAgreement
  refine ⟨fun g hg => ⟨fun h => (hAgreement g).2 ((productConfig.2 g hg).2.1 h), fun c hc h =>
    (productConfig.2 g hg).2.2 c hc ((hIndexJ (g - algebraMap _ F c)).2.1 h)⟩, ?_⟩
  intro g c hc h
  obtain ⟨t', htLower, hSq⟩ := ((A.H s.1).centre s.2 g productConfig.1).2 c hc ((hIndexJ _).2.1 h)
  refine ⟨t', ?_, ?_⟩
  · rw [hδ]
    exact (hIndexJ _).2.2 htLower
  · rw [hδ, (A.H s.1).constants5, ← map_sub]
    exact valuation_le_two_mul_of_norm_le A s hRay (t' - c * l c) c hc
      (hSq.trans (mul_le_mul_of_nonneg_right (norm_prime_le_norm_two p) (norm_nonneg _)))

theorem derivation_atlas_point_ne_zero {p : ℕ} [Fact p.Prime] {F : Type} [Field F] [Algebra (PadicAlgCl p) F]
    {l : PadicAlgCl p → PadicAlgCl p} {D : Derivation (PadicAlgCl p) F F} (A : SquareStepRayCover l D)
    (hA : A.HasAdmissibleFactorizations) (hfl : RegularDerivationWithConstantKernel D) (i : A.I) : D (A.z i) ≠ 0 := by
  obtain ⟨η, Φ, he, -, -⟩ := hA i
  intro h
  obtain ⟨c, hc⟩ := hfl.ker _ h
  exact he.free (hc ▸ isAlgebraic_algebraMap c)

end atlas_construction_implies_common

theorem atlas_construction_implies_common : AtlasConstructionImpliesCommon := by
  intro hN hS hF p _ F _ _ D hp l A hAgreeUpper hfl base T hbase hT
  subst hp
  obtain ⟨t0, -⟩ := A.two A.root
  have hZero : D (A.z (A.mkLabeled ⟨A.root, t0 true⟩).1) ≠ 0 := atlas_construction_implies_common.derivation_atlas_point_ne_zero A hAgreeUpper hfl _
  let base' : Set F := insert (A.z (A.mkLabeled ⟨A.root, t0 true⟩).1) (insert 1 base)
  have hsub : ∀ g ∈ base, g ∈ base' := fun g hg =>
    Set.mem_insert_of_mem _ (Set.mem_insert_of_mem _ hg)
  let T' : A.I × PadicAlgCl 2 → Set F := fun s => T ((A.H s.1).δ s.2) (atlas_construction_implies_common.chosenLiftMap A s)
  obtain ⟨N⟩ := hN 2 F D l A hfl base' T' (Set.Finite.insert _ (Set.Finite.insert _ hbase))
    (fun s => hT _ _)
  have hdir : ∀ x, Nonempty (N.S x).Dir := by
    apply atlas_construction_implies_common.labeledTensor_dir_nonempty_of_exists A N
    obtain ⟨x, d, -⟩ := N.full _ (Set.mem_insert _ _) 1
      (Set.mem_insert_of_mem _ (Set.mem_insert _ _)) (by simpa using hZero)
    exact ⟨x, ⟨d⟩⟩
  have hRay : ∀ x (d : (N.S x).Dir), A.IsOddRayValuation (N.src ⟨x, d⟩) ((N.S x).w d) :=
    fun x d => (N.upperRay ⟨x, d⟩).1
  have hδ : ∀ x (d : (N.S x).Dir), (N.S x).δ d = (A.H (N.src ⟨x, d⟩).1).δ (N.src ⟨x, d⟩).2 :=
    fun x d => (N.upperRay ⟨x, d⟩).2.1
  have hDecomp : ∀ x (d : (N.S x).Dir),
      atlas_construction_implies_common.IsSquareDecomposition (A.H (N.src ⟨x, d⟩).1).toHypotheses2 (N.src ⟨x, d⟩).2
      (atlas_construction_implies_common.chooseDecompositionTriple A (N.src ⟨x, d⟩)).1 (atlas_construction_implies_common.chooseDecompositionTriple A (N.src ⟨x, d⟩)).2.1
      (atlas_construction_implies_common.chooseDecompositionTriple A (N.src ⟨x, d⟩)).2.2 :=
    fun x d => atlas_construction_implies_common.chosenDecomposition_spec hS rfl A hAgreeUpper _ (hRay x d).1
  have hq : ∀ x (d : (N.S x).Dir), atlas_construction_implies_common.chosenLiftMap A (N.src ⟨x, d⟩) =
      lift (A.z (N.src ⟨x, d⟩).1 - algebraMap _ F (N.src ⟨x, d⟩).2)
        (atlas_construction_implies_common.chooseDecompositionTriple A (N.src ⟨x, d⟩)).1 (atlas_construction_implies_common.chooseDecompositionTriple A (N.src ⟨x, d⟩)).2.1
        (atlas_construction_implies_common.chooseDecompositionTriple A (N.src ⟨x, d⟩)).2.2 ((N.S x).δ d) := by
    intro x d
    rw [hδ x d]
    rfl
  have key : ∀ x (d : (N.S x).Dir),
      T ((N.S x).δ d) (atlas_construction_implies_common.chosenLiftMap A (N.src ⟨x, d⟩)) = T' (N.src ⟨x, d⟩) := by
    intro x d
    rw [hδ x d]
  have hDz : ∀ x (d : (N.S x).Dir),
      D (A.z (N.src ⟨x, d⟩).1 - algebraMap _ F (N.src ⟨x, d⟩).2) = D (A.z (N.src ⟨x, d⟩).1) := by
    intro x d
    simp
  have hNonzero : ∀ x (d : (N.S x).Dir), A.z (N.src ⟨x, d⟩).1 - algebraMap _ F (N.src ⟨x, d⟩).2 ≠ 0 := by
    intro x d h
    have := (hRay x d).2.1
    rw [h, map_zero] at this
    simp [secondaryOrder] at this
  refine ⟨{
    V := N.V
    finite := N.finite
    root := N.root
    S := N.S
    q := fun x d => atlas_construction_implies_common.chosenLiftMap A (N.src ⟨x, d⟩)
    frob := ?_
    Edge := N.Edge
    symm := N.symm
    kinds := ?_
    edge := ?_
    conn := N.conn
    reductionDefect := fun x => if N.core x then {d | A.drop (N.src ⟨x, d⟩) ((N.S x).w d) ≤ 0} else {N.up x}
    height := N.height
    localSpec := ?_
    side := ?_
    full := ?_
    marks := ?_ }, ?_, ?_⟩
  · intro x d
    try dsimp only
    rw [hq x d]
    exact atlas_construction_implies_common.quadraticCorrectionBounds_of_lift rfl hF (N.S x) d (A.H _).toHypotheses2 _ _ _ (hDecomp x d)
      (hRay x d).2.1 (hRay x d).2.2
  · intro x d
    try dsimp only
    rw [key x d, hq x d]
    rcases N.kinds ⟨x, d⟩ with h | h | h
    · exact Or.inl h
    · obtain ⟨R, h1, h2⟩ := atlas_construction_implies_common.lift_hasIntegralSubalgebra A hfl (N.S x) d (N.src ⟨x, d⟩) _ _ _
        (hDecomp x d) (hδ x d) base' h
      exact Or.inr (Or.inl ⟨R, fun g hg => h1 g (hsub g hg), h2⟩)
    · exact Or.inr (Or.inr (atlas_construction_implies_common.lift_exists_agreeing_place A hfl (N.S x) d (N.src ⟨x, d⟩) _ _ _
        (hDecomp x d) (hδ x d) _ h))
  · rintro ⟨x, d⟩ ⟨x', d'⟩ h
    obtain ⟨hs, len, hlen, hl⟩ := N.edge _ _ h
    refine ⟨?_, ?_, len, hlen, ?_⟩
    · try dsimp only
      rw [hδ x d, hδ x' d', hs]
    · try dsimp only
      rw [hs]
    · intro g hg
      try dsimp only at hg
      rw [key x d] at hg
      exact hl g hg
  · intro x
    obtain ⟨d0⟩ := hdir x
    refine atlas_construction_implies_common.derivation_bounds_of_order_gap (N.S x)
      (A.z (N.src ⟨x, d0⟩).1 - algebraMap _ F (N.src ⟨x, d0⟩).2) ⟨?_, ?_⟩ ?_
      (fun d => A.z (N.src ⟨x, d⟩).1 - algebraMap _ F (N.src ⟨x, d⟩).2) ?_ ?_ _ ?_ ?_
    · exact atlas_construction_implies_common.isApproximateSquareBasis_of_odd_order (N.S x) d0 (A.H _).toHypotheses2 _ _ _ (hDecomp x d0) (hRay x d0).2.1
        (hRay x d0).2.2
    · intro g
      rw [← map_mul]
      exact (atlas_construction_implies_common.directional_le_base_and_p_lt_one (N.S x) d0).1 _ _
        (atlas_construction_implies_common.derivation_mul_shift_le (A.H _).toHypotheses2 _ (hRay x d0).2.2 g)
    · rw [hDz]
      exact atlas_construction_implies_common.derivation_atlas_point_ne_zero A hAgreeUpper hfl _
    · intro d
      refine ⟨hNonzero x d, ?_⟩
      rw [hDz]
      exact atlas_construction_implies_common.derivation_atlas_point_ne_zero A hAgreeUpper hfl _
    · intro d g
      exact atlas_construction_implies_common.derivation_mul_shift_le (A.H _).toHypotheses2 _ (hRay x d).2.2 g
    · intro d
      rw [hDz]
      exact (N.upperRay ⟨x, d⟩).2.2
    · intro d hd
      rw [hDz]
      by_cases hc : N.core x
      · simp only [hc, if_true, Set.mem_setOf_eq] at hd
        exact hd
      · simp only [hc, if_false, Set.mem_singleton_iff] at hd
        subst hd
        exact N.intersectionValSum x hc
  · rintro ⟨x, d⟩ ⟨x', d'⟩ h
    rcases N.side _ _ h with ⟨hc, hu, hh⟩ | ⟨hc, hu⟩ | ⟨hc, -, -, hdr, -⟩
    · right
      refine ⟨?_, hh⟩
      try dsimp only at hc hu ⊢
      rw [if_neg hc, hu]
    · left
      try dsimp only at hc hu ⊢
      rw [if_neg hc, hu]
      rfl
    · left
      try dsimp only at hc hdr ⊢
      rw [if_pos hc]
      exact hdr
  · intro g hg h hh hD
    exact N.full g (hsub g hg) h (hsub h hh) hD
  · rintro v hWitness ⟨g, hg, reduction_main2⟩
    obtain ⟨i, a, hBounds2, hAgreement⟩ := A.all v hWitness ⟨g, reduction_main2⟩
    have hOrderCoord : secondaryOrder ((A.H i).u a g) ≠ 0 :=
      (atlas_construction_implies_common.order_ne_zero_and_lt_one_iff_of_same_ring v _ hWitness ((A.H i).place a hBounds2).1 hAgreement g).1.1 reduction_main2
    obtain ⟨⟨x, d⟩, hse, productConfig⟩ := N.marks i a hBounds2 ⟨g, hsub g hg, hOrderCoord⟩
    refine ⟨x, d, ?_⟩
    try dsimp only
    rw [key x d]
    rw [← hse] at productConfig
    have hPointwise20 : ∀ g, v g ≤ 1 ↔ (A.H (N.src ⟨x, d⟩).1).u (N.src ⟨x, d⟩).2 g ≤ 1 := by
      rw [hse]
      exact hAgreement
    exact atlas_construction_implies_common.stepBounds_of_agreeing_place A (N.S x) d (N.src ⟨x, d⟩) (hδ x d) (hRay x d) _ productConfig v hWitness
      hPointwise20
  · refine ⟨fun c => c * l c, fun x d c => ?_⟩
    try dsimp only
    rw [hδ x d, (A.H _).constants5]
  · rintro v hWitness ⟨g, hg, reduction_main2⟩
    obtain ⟨i, a, hBounds2, hAgreement⟩ := A.all v hWitness ⟨g, reduction_main2⟩
    have hOrderCoord : secondaryOrder ((A.H i).u a g) ≠ 0 :=
      (atlas_construction_implies_common.order_ne_zero_and_lt_one_iff_of_same_ring v _ hWitness ((A.H i).place a hBounds2).1 hAgreement g).1.1 reduction_main2
    obtain ⟨⟨x, d⟩, hse, productConfig⟩ := N.marks i a hBounds2 ⟨g, hsub g hg, hOrderCoord⟩
    refine ⟨x, d, (A.H i).u a, hAgreement, ?_⟩
    try dsimp only
    rw [key x d, hq x d]
    rw [← hse] at productConfig
    have hu : (A.H i).u a = (A.H (N.src ⟨x, d⟩).1).u (N.src ⟨x, d⟩).2 := by
      rw [hse]
    rw [hu]
    exact atlas_construction_implies_common.lift_agreesWithPlaceOn A hfl (N.S x) d (N.src ⟨x, d⟩) _ _ _ (hDecomp x d)
      (hδ x d) _ productConfig

end ArithmeticCore.QuadrilateralBound
