/- Reading edition
Develops valuation estimates, residue classes and cubic approximations for a p-adic
construction, then combines four auxiliary hypotheses to establish the stated implication.
-/

import P.Arithmetic.A.AtlasAndRadiusGraphReductions

noncomputable section

namespace ArithmeticCore.PadicCubicGrowth

open ArithmeticCore.ValuationComplexes
open Classical


namespace ValuationLifts2

def projectToRealComponent : Multiplicative (ℝ ×ₗ ℤ) →* Multiplicative (ℝ ×ₗ ℤ) where
  toFun a := Multiplicative.ofAdd (toLex ((ofLex (Multiplicative.toAdd a)).1, (0 : ℤ)))
  map_one' := by
    apply Multiplicative.toAdd.injective
    apply ofLex.injective
    ext <;> simp
  map_mul' a b := by
    apply Multiplicative.toAdd.injective
    simp only [toAdd_mul, toAdd_ofAdd]
    apply ofLex.injective
    ext <;> simp

def proj : Γ →*₀ Γ := WithZero.map' projectToRealComponent

theorem proj_monotone : Monotone proj := by
  intro a b h
  induction a using WithZero.recZeroCoe with
  | zero => simp
  | coe a =>
    induction b using WithZero.recZeroCoe with
    | zero => exact absurd h (by simp)
    | coe b =>
      simp only [proj, WithZero.map'_coe, WithZero.coe_le_coe] at h ⊢
      rw [← Multiplicative.toAdd_le] at h ⊢
      simp only [projectToRealComponent, MonoidHom.coe_mk, OneHom.coe_mk, toAdd_ofAdd]
      rw [Prod.Lex.le_iff] at h ⊢
      simp only [ofLex_toLex, le_refl, and_true]
      rcases h with h | h
      · exact Or.inl h
      · exact Or.inr h.1

def unitResidueSetoid (p : ℕ) [Fact p.Prime] : Setoid {a : PadicAlgCl p // ‖a‖ = 1} where
  r a b := ‖(a : PadicAlgCl p) - b‖ < 1
  iseqv := ⟨fun a => by simp, fun h => by rwa [norm_sub_rev], fun {a b c} h1 h2 => by
    calc ‖(a : PadicAlgCl p) - c‖ = ‖((a : PadicAlgCl p) - b) + ((b : PadicAlgCl p) - c)‖ := by ring_nf
      _ ≤ max ‖(a : PadicAlgCl p) - b‖ ‖(b : PadicAlgCl p) - c‖ := IsUltrametricDist.norm_add_le_max _ _
      _ < 1 := max_lt h1 h2⟩

def UnitResidueClass (p : ℕ) [Fact p.Prime] : Type := Quotient (unitResidueSetoid p)

def rep {p : ℕ} [Fact p.Prime] (q : UnitResidueClass p) : PadicAlgCl p := (Quotient.out q).1

theorem norm_rep {p : ℕ} [Fact p.Prime] (q : UnitResidueClass p) : ‖rep q‖ = 1 := (Quotient.out q).2

def unitResidueOne (p : ℕ) [Fact p.Prime] : UnitResidueClass p := Quotient.mk _ ⟨1, norm_one⟩

structure CyclicCubicDifferentialModel {p : ℕ} [Fact p.Prime] {F : Type} [Field F] [Algebra (PadicAlgCl p) F]
    (D : Derivation (PadicAlgCl p) F F) (α : PadicAlgCl p) (X Y Z : F) : Prop where
  sum : X + Y + Z = algebraMap (PadicAlgCl p) F α
  prod : X * Y * Z = 1
  dX : D X = X * (Z - Y)
  hDependsY : D Y = Y * (X - Z)
  gen : IntermediateField.adjoin (PadicAlgCl p) {X / Y, Z} = ⊤
  free : Transcendental (PadicAlgCl p) (X / Y)
  deg : Module.finrank (IntermediateField.adjoin (PadicAlgCl p) {X / Y}) F = 3

def cyclicCoordinates {F : Type} [Field F] (x y : F) : Fin 3 → F := ![-y / x, -1 / x, x ^ 2 / y]

def cubicGadgetPolynomial (p : ℕ) [Fact p.Prime] : MvPolynomial (Fin 3) (PadicAlgCl p) :=
  MvPolynomial.X 1 * (1 + MvPolynomial.X 0) ^ 2 + 2 * MvPolynomial.X 2 ^ 2 - MvPolynomial.X 2 ^ 3

def scaledGadgetPolynomial {p : ℕ} [Fact p.Prime] (c a : PadicAlgCl p) : MvPolynomial (Fin 3) (PadicAlgCl p) :=
  MvPolynomial.C (c / a) * (MvPolynomial.C (1 + a) + MvPolynomial.X 0) ^ 2
    - MvPolynomial.C a⁻¹ * MvPolynomial.X 0 *
      (MvPolynomial.X 2 - 2 * MvPolynomial.X 2 ^ 2 + MvPolynomial.X 2 ^ 3)
    + 2 * MvPolynomial.X 2 ^ 2 - MvPolynomial.X 2 ^ 3

def IsGrowthLift {p : ℕ} [Fact p.Prime] {F : Type} [Field F] [Algebra (PadicAlgCl p) F]
    {l : PadicAlgCl p → PadicAlgCl p} {D : Derivation (PadicAlgCl p) F F} {z : F} {c : PadicAlgCl p}
    (H : AdmissibleTransformation l D z c) (b : Bool) (w : Valuation F Γ) : Prop :=
  H.Germ b w ∧ IsApproximateDerivation2 p w (H.δ 0) ∧
    (∀ g, ∃ t : PadicAlgCl p, size2 (w g) = Real.log ‖t‖ ∧ (t = 0 ↔ g = 0)) ∧
    ∀ g, w g ≤ 1 → ∃ t : PadicAlgCl p, w (g - algebraMap _ F t) < 1

structure CompatibleRayValuationFamily {p : ℕ} [Fact p.Prime] {F : Type} [Field F] [Algebra (PadicAlgCl p) F]
    {l : PadicAlgCl p → PadicAlgCl p} {D : Derivation (PadicAlgCl p) F F} (α : PadicAlgCl p)
    (X Y Z zp : F) (grading3 : AdmissibleTransformation l D (X / Y) (α⁻¹ ^ 3)) (gradedLift : AdmissibleTransformation l D zp (α⁻¹ ^ 3))
    (OperatorModel : ∀ q : UnitResidueClass p, AdmissibleTransformation l D (X / Y - algebraMap (PadicAlgCl p) F (rep (p := p) q)) 0)
    (w : Option (Option (UnitResidueClass p)) → Valuation F Γ) : Prop where
  shiftOverlap : isApproxLog p l
  flow : RegularDerivationWithConstantKernel D
  hundred_le_lam : 1 < ‖α‖
  degree_blockSum_ge : CyclicCubicDifferentialModel D α X Y Z
  hXYZ : CyclicCubicDifferentialModel D α Z X Y
  map_algebraic_zpow : zp = Z / X
  hAF2 : grading3.toHypotheses2.IsAdapted3 (Z / algebraMap (PadicAlgCl p) F α)
  hRatioBound12 : HasCoprimeRationalUnitFactorization (X / Y) (α⁻¹ ^ 3) (Z / algebraMap (PadicAlgCl p) F α)
  hAFPrev : gradedLift.toHypotheses2.IsAdapted3 (Y / algebraMap (PadicAlgCl p) F α)
  hAPrev : HasCoprimeRationalUnitFactorization zp (α⁻¹ ^ 3) (Y / algebraMap (PadicAlgCl p) F α)
  hDF2 : ∀ q, (OperatorModel q).toHypotheses2.IsAdapted3 (Z / algebraMap (PadicAlgCl p) F α)
  hRatioSubRepBound : ∀ q, HasCoprimeRationalUnitFactorization (X / Y - algebraMap (PadicAlgCl p) F (rep (p :=
      p) q)) (0 : PadicAlgCl p) (Z / algebraMap (PadicAlgCl p) F α)
  optimal_subvariety_chart : IsGrowthLift grading3 true (w none)
  hWPrev : IsGrowthLift gradedLift false (w (some none))
  hWq : ∀ q, IsGrowthLift (OperatorModel q) true (w (some (some q)))

def projectedUnitValuation {p : ℕ} [Fact p.Prime] {F : Type} [Field F] [Algebra (PadicAlgCl p) F]
    (w : Option (Option (UnitResidueClass p)) → Valuation F Γ) : Valuation F Γ :=
  (w (some (some (unitResidueOne p)))).map proj proj_monotone

def growthLiftIndicator {p : ℕ} [Fact p.Prime] {F : Type} [Field F] [Algebra (PadicAlgCl p) F]
    {l : PadicAlgCl p → PadicAlgCl p} {D : Derivation (PadicAlgCl p) F F} {α : PadicAlgCl p}
    {X Y zp : F} (grading3 : AdmissibleTransformation l D (X / Y) (α⁻¹ ^ 3)) (gradedLift : AdmissibleTransformation l D zp (α⁻¹ ^ 3))
    (OperatorModel : ∀ q : UnitResidueClass p, AdmissibleTransformation l D (X / Y - algebraMap (PadicAlgCl p) F (rep (p := p) q)) 0) :
    Option (Option (UnitResidueClass p)) → F → F
  | none => grading3.δ 0
  | some none => gradedLift.δ 0
  | some (some q) => (OperatorModel q).δ 0

def shiftedCyclicRatio {p : ℕ} [Fact p.Prime] {F : Type} [Field F] [Algebra (PadicAlgCl p) F] (v : Fin 3 → F) :
    Fin 3 × Option (UnitResidueClass p) → F
  | (j, none) => v j / v (j + 1)
  | (j, some q) => v j / v (j + 1) - algebraMap (PadicAlgCl p) F (rep (p := p) q)

def ratioScale {p : ℕ} [Fact p.Prime] (α : PadicAlgCl p) : Fin 3 × Option (UnitResidueClass p) → PadicAlgCl p
  | (_, none) => α⁻¹ ^ 3
  | (_, some _) => 0

def IsGradedLift {p : ℕ} [Fact p.Prime] {F : Type} [Field F] [Algebra (PadicAlgCl p) F]
    {l : PadicAlgCl p → PadicAlgCl p} {D : Derivation (PadicAlgCl p) F F} {α : PadicAlgCl p}
    {v : Fin 3 → F} (grading3 : ∀ j : Fin 3, AdmissibleTransformation l D (v j / v (j + 1)) (α⁻¹ ^ 3))
    (OperatorModel : ∀ (j : Fin 3) (q : UnitResidueClass p), AdmissibleTransformation l D (v j / v (j + 1) -
        algebraMap (PadicAlgCl p) F (rep (p := p) q)) 0) :
    ∀ i, AdmissibleTransformation l D (shiftedCyclicRatio v i) (ratioScale α i)
  | (j, none) => grading3 j
  | (j, some q) => OperatorModel j q

structure StructuralData {p : ℕ} [Fact p.Prime] {F : Type} [Field F] [Algebra (PadicAlgCl p) F]
    {l : PadicAlgCl p → PadicAlgCl p} {D : Derivation (PadicAlgCl p) F F} (α : PadicAlgCl p)
    (v : Fin 3 → F) (grading3 : ∀ j : Fin 3, AdmissibleTransformation l D (v j / v (j + 1)) (α⁻¹ ^ 3))
    (OperatorModel : ∀ (j : Fin 3) (q : UnitResidueClass p), AdmissibleTransformation l D (v j / v (j + 1) -
        algebraMap (PadicAlgCl p) F (rep (p := p) q)) 0) :
    Prop where
  shiftOverlap : isApproxLog p l
  flow : RegularDerivationWithConstantKernel D
  hundred_le_lam : 1 < ‖α‖
  degree_blockSum_ge : ∀ j, CyclicCubicDifferentialModel D α (v j) (v (j + 1)) (v (j + 2))
  hAF2 : ∀ j, (grading3 j).toHypotheses2.IsAdapted3 (v (j + 2) / algebraMap (PadicAlgCl p) F α)
  hRatioBound12 : ∀ j, HasCoprimeRationalUnitFactorization (v j / v (j + 1)) (α⁻¹ ^ 3) (v (j + 2) / algebraMap (PadicAlgCl p) F α)
  hDF2 : ∀ j q, (OperatorModel j q).toHypotheses2.IsAdapted3 (v (j + 2) / algebraMap (PadicAlgCl p) F α)
  hRatioSubRepBound : ∀ j q, HasCoprimeRationalUnitFactorization (v j / v (j + 1) - algebraMap (PadicAlgCl p) F (rep (p :=
      p) q)) (0 : PadicAlgCl p)
    (v (j + 2) / algebraMap (PadicAlgCl p) F α)

def directionIndex {p : ℕ} [Fact p.Prime] (j : Fin 3) : Option (Option (UnitResidueClass p)) →
    (Fin 3 × Option (UnitResidueClass p)) × Bool
  | none => ((j, none), true)
  | some none => ((j + 2, none), false)
  | some (some q) => ((j, some q), true)

open Polynomial in
theorem cubic_polynomial_ne_zero {K : Type} [Field K] (α : K) (P Q : K[X]) (hQ : Q ≠ 0) :
    P ^ 3 - C α * X * P * Q ^ 2 + (X ^ 2 + X) * Q ^ 3 ≠ 0 := by
  have hX2 : (X ^ 2 + X : K[X]).natDegree = 2 := by
    rw [natDegree_add_eq_left_of_natDegree_lt] <;> simp
  have hXsqAddXNe : (X ^ 2 + X : K[X]) ≠ 0 := by
    intro h; rw [h] at hX2; simp at hX2
  have hPCubeBound : Q ^ 3 ≠ 0 := pow_ne_zero _ hQ
  have h3 : ((X ^ 2 + X) * Q ^ 3 : K[X]).natDegree = 2 + 3 * Q.natDegree := by
    rw [natDegree_mul hXsqAddXNe hPCubeBound, hX2, natDegree_pow]
  have hCX : (C α * X : K[X]).natDegree ≤ 1 :=
    (natDegree_C_mul_le _ _).trans natDegree_X_le
  have h2 : (C α * X * P * Q ^ 2).natDegree ≤ 1 + P.natDegree + 2 * Q.natDegree := by
    calc (C α * X * P * Q ^ 2).natDegree
        ≤ (C α * X * P).natDegree + (Q ^ 2).natDegree := natDegree_mul_le
      _ ≤ ((C α * X).natDegree + P.natDegree) + 2 * Q.natDegree := by
          rw [natDegree_pow]; exact Nat.add_le_add_right natDegree_mul_le _
      _ ≤ 1 + P.natDegree + 2 * Q.natDegree := by omega
  have h1 : (P ^ 3).natDegree = 3 * P.natDegree := natDegree_pow _ _
  intro h
  rcases lt_or_ge Q.natDegree P.natDegree with hab | hab
  · have hlt : (-(C α * X * P * Q ^ 2) + (X ^ 2 + X) * Q ^ 3).natDegree < (P ^ 3).natDegree := by
      refine (natDegree_add_le _ _).trans_lt ?_
      rw [natDegree_neg, h1, h3, max_lt_iff]
      constructor <;> omega
    have e := natDegree_add_eq_left_of_natDegree_lt hlt
    rw [show P ^ 3 + (-(C α * X * P * Q ^ 2) + (X ^ 2 + X) * Q ^ 3)
      = P ^ 3 - C α * X * P * Q ^ 2 + (X ^ 2 + X) * Q ^ 3 by ring, h, h1] at e
    simp at e
    omega
  · have hlt : (P ^ 3 - C α * X * P * Q ^ 2).natDegree < ((X ^ 2 + X) * Q ^ 3).natDegree := by
      refine (natDegree_sub_le _ _).trans_lt ?_
      rw [h1, h3, max_lt_iff]
      constructor <;> omega
    have e := natDegree_add_eq_right_of_natDegree_lt hlt
    rw [h, h3, natDegree_zero] at e
    omega

open Polynomial in
theorem cubic_ne_zero_in_simple_extension {K F : Type} [Field K] [Field F] [Algebra K F] (α : K) {s : F}
    (hs : Transcendental K s) (r : F) (hr : r ∈ IntermediateField.adjoin K {s}) :
    r ^ 3 - algebraMap K F α * s * r + (s ^ 2 + s) ≠ 0 := by
  have key : ∀ P Q : K[X], Q ≠ 0 → (aeval s P / aeval s Q) ^ 3
      - algebraMap K F α * s * (aeval s P / aeval s Q) + (s ^ 2 + s) ≠ 0 := by
    intro P Q hQ h
    have hQs : aeval s Q ≠ 0 := fun h0 => hs ⟨Q, hQ, h0⟩
    apply hs
    refine ⟨_, cubic_polynomial_ne_zero α P Q hQ, ?_⟩
    have e : aeval s (P ^ 3 - C α * X * P * Q ^ 2 + (X ^ 2 + X) * Q ^ 3) = aeval s Q ^ 3 *
        ((aeval s P / aeval s Q) ^ 3 - algebraMap K F α * s * (aeval s P / aeval s Q)
          + (s ^ 2 + s)) := by
      simp only [map_add, map_sub, map_mul, map_pow, aeval_X, aeval_C]
      field_simp
    rw [e, h, mul_zero]
  obtain ⟨P, Q, rfl⟩ := (IntermediateField.mem_adjoin_simple_iff K _).1 hr
  by_cases hQ : Q = 0
  · have := key 0 1 one_ne_zero
    simpa [hQ] using this
  · exact key P Q hQ

theorem inv_cubic_eq_zero_of_sum_prod {F : Type} [Field F] (α a b c : F) (hsum : a + b + c = α)
    (hProdBound : a * b * c = 1) : b⁻¹ ^ 3 - α * (a / b) * b⁻¹ + ((a / b) ^ 2 + a / b) = 0 := by
  have hb : b ≠ 0 := by rintro rfl; simp at hProdBound
  have e : b⁻¹ ^ 3 - α * (a / b) * b⁻¹ + ((a / b) ^ 2 + a / b) = (1 - a * b * c) / b ^ 3 := by
    rw [← hsum]; field_simp; ring
  rw [e, hProdBound, sub_self, zero_div]

open Polynomial in
theorem inv_algebraic_over_ratio {K F : Type} [Field K] [Field F] [Algebra K F] (α : K) (a b c : F)
    (hsum : a + b + c = algebraMap K F α) (hProdBound : a * b * c = 1) :
    ∃ q : (IntermediateField.adjoin K {a / b})[X], q.Monic ∧ q.natDegree = 3 ∧ aeval b⁻¹ q = 0 ∧
      (Transcendental K (a / b) → ∀ r, ¬ q.IsRoot r) := by
  set L := IntermediateField.adjoin K {a / b}
  set g : L := IntermediateField.AdjoinSimple.gen K (a / b)
  have hg : (g : F) = a / b := rfl
  refine ⟨X ^ 3 - C (algebraMap K L α * g) * X + C (g ^ 2 + g), ?_, ?_, ?_, ?_⟩
  · monicity!
  · compute_degree!
  · have := inv_cubic_eq_zero_of_sum_prod _ a b c hsum hProdBound
    simpa [hg] using this
  · intro hs r hr
    apply cubic_ne_zero_in_simple_extension α hs r r.2
    have := congrArg (algebraMap L F) hr
    simpa [hg] using this

theorem ratio_extension_degree_bound {K F : Type} [Field K] [Field F] [Algebra K F] (α : K) (a b c : F)
    (hsum : a + b + c = algebraMap K F α) (hProdBound : a * b * c = 1) (hs : Transcendental K (a / b))
    (hgen : IntermediateField.adjoin K {a / b, c} = ⊤) :
    Module.finrank (IntermediateField.adjoin K {a / b}) F = 3 := by
  set L := IntermediateField.adjoin K {a / b} with hL
  obtain ⟨q, hm, hd, hq, hRoot5⟩ := inv_algebraic_over_ratio α a b c hsum hProdBound
  have ha : a ≠ 0 := by rintro rfl; simp at hProdBound
  have hb : b ≠ 0 := by rintro rfl; simp at hProdBound
  have hirr : Irreducible q :=
    Polynomial.irreducible_of_degree_le_three_of_not_isRoot (by rw [hd]; decide) (hRoot5 hs)
  have hMin2 := minpoly.eq_of_irreducible_of_monic hirr hq hm
  have hint : IsIntegral L b⁻¹ := ⟨q, hm, by rwa [← Polynomial.aeval_def]⟩
  have hsL : a / b ∈ IntermediateField.adjoin L {b⁻¹} :=
    (IntermediateField.adjoin L {b⁻¹}).algebraMap_mem
      ⟨a / b, IntermediateField.mem_adjoin_simple_self K (a / b)⟩
  have hc : c = b⁻¹ ^ 2 * (a / b)⁻¹ := by
    have hc' : c = (a * b)⁻¹ := by
      exact eq_inv_of_mul_eq_one_left (by linear_combination hProdBound)
    rw [hc']; field_simp
  have hcLarge : c ∈ IntermediateField.adjoin L {b⁻¹} := by
    rw [hc]
    exact mul_mem (pow_mem (IntermediateField.mem_adjoin_simple_self L _) _) (inv_mem hsL)
  have htop : IntermediateField.adjoin L {b⁻¹} = ⊤ := by
    rw [eq_top_iff]
    intro z _
    have hz : z ∈ IntermediateField.adjoin K {a / b, c} := hgen ▸ trivial
    have hle : IntermediateField.adjoin K {a / b, c} ≤
        (IntermediateField.adjoin L {b⁻¹}).restrictScalars K := by
      rw [IntermediateField.adjoin_le_iff]
      rintro w (rfl | rfl)
      · exact hsL
      · exact hcLarge
    exact hle hz
  rw [← IntermediateField.finrank_top', ← htop, IntermediateField.adjoin.finrank hint, ← hMin2, hd]

theorem ratio_extension_degree_eq_three {K F : Type} [Field K] [Field F] [Algebra K F] (α : K) (a b c : F)
    (hsum : a + b + c = algebraMap K F α) (hProdBound : a * b * c = 1) (hs : IsAlgebraic K (a / b)) :
    IsAlgebraic K a ∧ IsAlgebraic K b ∧ IsAlgebraic K c := by
  obtain ⟨q, hm, -, hq, -⟩ := inv_algebraic_over_ratio α a b c hsum hProdBound
  have ha0 : a ≠ 0 := by rintro rfl; simp at hProdBound
  have hNonneg6 : b ≠ 0 := by rintro rfl; simp at hProdBound
  have hint : IsIntegral (IntermediateField.adjoin K {a / b}) b⁻¹ :=
    ⟨q, hm, by rwa [← Polynomial.aeval_def]⟩
  have : Algebra.IsAlgebraic K (IntermediateField.adjoin K {a / b}) :=
    IntermediateField.isAlgebraic_adjoin_simple hs.isIntegral
  have hu : IsAlgebraic K b⁻¹ := hint.isAlgebraic.restrictScalars_of_isIntegral K
  have hs' : a / b ∈ algebraicClosure K F := mem_algebraicClosure_iff.2 hs
  have hu' : b⁻¹ ∈ algebraicClosure K F := mem_algebraicClosure_iff.2 hu
  have hb : b ∈ algebraicClosure K F := by simpa using inv_mem hu'
  have ha : a ∈ algebraicClosure K F := by
    have := mul_mem hs' hb
    rwa [div_mul_cancel₀ _ hNonneg6] at this
  have hc' : c = (a * b)⁻¹ := by
    exact eq_inv_of_mul_eq_one_left (by linear_combination hProdBound)
  have hc : c ∈ algebraicClosure K F := by rw [hc']; exact inv_mem (mul_mem ha hb)
  exact ⟨mem_algebraicClosure_iff.1 ha, mem_algebraicClosure_iff.1 hb,
    mem_algebraicClosure_iff.1 hc⟩

theorem derivation_identity_of_prod_eq_one {K F : Type} [Field K] [Field F] [Algebra K F] (D : Derivation K F F)
    (a b c : F) (hProdBound : a * b * c = 1) (hDA2 : D a = a * (c - b)) (hDistBound5 : D b = b * (a - c)) :
    D c = c * (b - a) := by
  have ha : a ≠ 0 := by rintro rfl; simp at hProdBound
  have hb : b ≠ 0 := by rintro rfl; simp at hProdBound
  have h := congrArg D hProdBound
  simp only [Derivation.leibniz, Derivation.map_one_eq_zero, smul_eq_mul, hDA2, hDistBound5] at h
  have e : a * b * (D c - c * (b - a)) = 0 := by linear_combination h
  rcases mul_eq_zero.1 e with h0 | h0
  · exact absurd h0 (mul_ne_zero ha hb)
  · exact sub_eq_zero.1 h0

theorem cubic_gadget_derivation_relation {p : ℕ} [Fact p.Prime] {F : Type} [Field F] [Algebra (PadicAlgCl p) F]
    (D : Derivation (PadicAlgCl p) F F) (α : PadicAlgCl p) (a b c : F)
    (hsum : a + b + c = algebraMap (PadicAlgCl p) F α) (hProdBound : a * b * c = 1)
    (hDA2 : D a = a * (c - b)) (hDistBound5 : D b = b * (a - c))
    (hgen : IntermediateField.adjoin (PadicAlgCl p) {a / b, c} = ⊤)
    (halg : IsAlgebraic (PadicAlgCl p) a → IsAlgebraic (PadicAlgCl p) b →
      IsAlgebraic (PadicAlgCl p) c → False) : CyclicCubicDifferentialModel D α a b c :=
  have hVanish : Transcendental (PadicAlgCl p) (a / b) := fun hs => by
    obtain ⟨h1, h2, h3⟩ := ratio_extension_degree_eq_three α a b c hsum hProdBound hs
    exact halg h1 h2 h3
  { sum := hsum, prod := hProdBound, dX := hDA2, hDependsY := hDistBound5, gen := hgen, free := hVanish,
    deg := ratio_extension_degree_bound α a b c hsum hProdBound hVanish hgen }

open Polynomial in
theorem split_gadget_coordinate_relation {p : ℕ} [Fact p.Prime] {F : Type} [Field F]
    [Algebra (PadicAlgCl p) F] {D : Derivation (PadicAlgCl p) F F} {α : PadicAlgCl p} {x y : F}
    (hd : NormalizedWeierstrassModel D α x y) :
    x ≠ 0 ∧ y ≠ 0 ∧ D y = 3 * x ^ 2 - algebraMap (PadicAlgCl p) F α * y := by
  have hx : x ≠ 0 := by rintro rfl; exact hd.free isAlgebraic_zero
  have hy : y ≠ 0 := by
    intro h0
    have h := hd.eq
    rw [h0] at h
    have h3 : x ^ 3 = 0 := by linear_combination -h
    exact hx ((pow_eq_zero_iff (by norm_num)).1 h3)
  have hf : 2 * y + algebraMap (PadicAlgCl p) F α * x + 1 ≠ 0 := by
    intro hf
    apply hd.free
    have hdeg : (4 * X ^ 3 + (C α * X + 1) ^ 2 : (PadicAlgCl p)[X]).natDegree = 3 := by
      compute_degree!
    refine ⟨4 * X ^ 3 + (C α * X + 1) ^ 2, ?_, ?_⟩
    · intro h0
      rw [h0, natDegree_zero] at hdeg
      omega
    · simp only [map_add, map_mul, map_pow, aeval_X, aeval_C, map_one, map_ofNat]
      linear_combination (-4) * hd.eq + (2 * y + algebraMap (PadicAlgCl p) F α * x + 1) * hf
  refine ⟨hx, hy, ?_⟩
  have h := congrArg D hd.eq
  simp only [map_add, Derivation.leibniz, Derivation.leibniz_pow, Derivation.map_algebraMap,
    smul_eq_mul, nsmul_eq_mul, hd.field, mul_zero, add_zero, Nat.cast_ofNat, Nat.reduceSub,
    pow_one] at h
  have e : (2 * y + algebraMap (PadicAlgCl p) F α * x + 1) *
      (D y - (3 * x ^ 2 - algebraMap (PadicAlgCl p) F α * y)) = 0 := by
    linear_combination h
  rcases mul_eq_zero.1 e with h0 | h0
  · exact absurd h0 hf
  · exact sub_eq_zero.1 h0

theorem split_gadget_cubic_relation {p : ℕ} [Fact p.Prime] {F : Type} [Field F] [Algebra (PadicAlgCl p) F]
    {D : Derivation (PadicAlgCl p) F F} {α : PadicAlgCl p} {x y : F} (hd : NormalizedWeierstrassModel D α x y) (hα : 1 < ‖α‖) :
    ∀ j : Fin 3, CyclicCubicDifferentialModel D α (cyclicCoordinates x y j) (cyclicCoordinates x y (j + 1))
        (cyclicCoordinates x y (j + 2)) := by
  obtain ⟨hx, hy, hD2⟩ := split_gadget_coordinate_relation hd
  have hE : y ^ 2 + algebraMap (PadicAlgCl p) F α * x * y + y - x ^ 3 = 0 := sub_eq_zero.2 hd.eq
  have hsum : -y / x + -1 / x + x ^ 2 / y = algebraMap (PadicAlgCl p) F α := by
    have e : -y / x + -1 / x + x ^ 2 / y - algebraMap (PadicAlgCl p) F α =
        -(y ^ 2 + algebraMap (PadicAlgCl p) F α * x * y + y - x ^ 3) / (x * y) := by
      field_simp; ring
    rw [← sub_eq_zero, e, hE, neg_zero, zero_div]
  have hProdBound : -y / x * (-1 / x) * (x ^ 2 / y) = 1 := by field_simp
  have dX : D (-y / x) = -y / x * (x ^ 2 / y - -1 / x) := by
    have e : D (-y / x) - -y / x * (x ^ 2 / y - -1 / x) =
        2 * (y ^ 2 + algebraMap (PadicAlgCl p) F α * x * y + y - x ^ 3) / x ^ 2 := by
      rw [Derivation.leibniz_div, map_neg, hD2, hd.field]
      simp only [smul_eq_mul]
      field_simp; ring
    rw [← sub_eq_zero, e, hE, mul_zero, zero_div]
  have hDependsY : D (-1 / x) = -1 / x * (-y / x - x ^ 2 / y) := by
    have e : D (-1 / x) - -1 / x * (-y / x - x ^ 2 / y) =
        (y ^ 2 + algebraMap (PadicAlgCl p) F α * x * y + y - x ^ 3) / (x ^ 2 * y) := by
      rw [Derivation.leibniz_div, map_neg, Derivation.map_one_eq_zero, hd.field]
      simp only [smul_eq_mul]
      field_simp; ring
    rw [← sub_eq_zero, e, hE, zero_div]
  have hZDepends := derivation_identity_of_prod_eq_one D _ _ _ hProdBound dX hDependsY
  have hY : IsAlgebraic (PadicAlgCl p) (-1 / x) → False := fun h => by
    apply hd.free
    apply mem_algebraicClosure_iff.1
    rw [show x = -(-1 / x)⁻¹ by field_simp]
    exact neg_mem (inv_mem (mem_algebraicClosure_iff.2 h))
  have exists_specialization2 : IntermediateField.adjoin (PadicAlgCl p) {-y / x / (-1 / x), x ^ 2 / y} = ⊤ := by
    set hCastNonneg2 := IntermediateField.adjoin (PadicAlgCl p) {-y / x / (-1 / x), x ^ 2 / y}
    have hP3 : y ∈ hCastNonneg2 := by
      have e : -y / x / (-1 / x) = y := by field_simp
      rw [← e]; exact IntermediateField.subset_adjoin _ _ (Set.mem_insert _ _)
    have hDataZ : x ^ 2 / y ∈ hCastNonneg2 := IntermediateField.subset_adjoin _ _ (Set.mem_insert_of_mem _ rfl)
    have hx2 : x ^ 2 ∈ hCastNonneg2 := by
      have e : x ^ 2 = y * (x ^ 2 / y) := by field_simp
      rw [e]; exact mul_mem hP3 hDataZ
    have hNonzero : x ^ 2 - algebraMap (PadicAlgCl p) F α * y ≠ 0 := by
      intro h
      apply hd.free
      refine ⟨Polynomial.X ^ 4 + Polynomial.C α * Polynomial.X ^ 2,
        (show (Polynomial.X ^ 4 + Polynomial.C α * Polynomial.X ^ 2 :
          Polynomial (PadicAlgCl p)).Monic by monicity!).ne_zero, ?_⟩
      simp only [map_add, map_mul, map_pow, Polynomial.aeval_X, Polynomial.aeval_C]
      linear_combination algebraMap (PadicAlgCl p) F α ^ 2 * hd.eq +
        (x ^ 2 + algebraMap (PadicAlgCl p) F α * y + algebraMap (PadicAlgCl p) F α +
          algebraMap (PadicAlgCl p) F α ^ 2 * x) * h
    have hxE : x ∈ hCastNonneg2 := by
      have e : x = (y ^ 2 + y) / (x ^ 2 - algebraMap (PadicAlgCl p) F α * y) := by
        rw [eq_div_iff hNonzero]; linear_combination (-1 : F) * hd.eq
      rw [e]
      exact div_mem (add_mem (pow_mem hP3 2) hP3)
        (sub_mem hx2 (mul_mem (hCastNonneg2.algebraMap_mem α) hP3))
    rw [eq_top_iff, ← hd.gen, IntermediateField.adjoin_le_iff]
    rintro w (rfl | rfl)
    · exact hxE
    · exact hP3
  have homogeneous_vanishing_of_bounded_tests : IntermediateField.adjoin (PadicAlgCl p) {-1 / x / (x ^ 2 / y), -y / x} = ⊤ := by
    set hKPow := IntermediateField.adjoin (PadicAlgCl p) {-1 / x / (x ^ 2 / y), -y / x}
    have hm1 : -1 / x / (x ^ 2 / y) ∈ hKPow := IntermediateField.subset_adjoin _ _ (Set.mem_insert _ _)
    have hHalfBound : -y / x ∈ hKPow := IntermediateField.subset_adjoin _ _ (Set.mem_insert_of_mem _ rfl)
    have hx2 : x ^ 2 ∈ hKPow := by
      have e : x ^ 2 = (-y / x) / (-1 / x / (x ^ 2 / y)) := by field_simp
      rw [e]; exact div_mem hHalfBound hm1
    have hNonzero : (-y / x) ^ 2 - algebraMap (PadicAlgCl p) F α * (-y / x) ≠ 0 := by
      intro h
      have e : (-y / x) ^ 2 - algebraMap (PadicAlgCl p) F α * (-y / x) =
          y * (y + algebraMap (PadicAlgCl p) F α * x) / x ^ 2 := by field_simp; ring
      rw [e, div_eq_zero_iff, mul_eq_zero] at h
      rcases h with (h | h) | h
      · exact hy h
      · apply hd.free
        refine ⟨Polynomial.X ^ 3 + Polynomial.C α * Polynomial.X,
          (show (Polynomial.X ^ 3 + Polynomial.C α * Polynomial.X :
            Polynomial (PadicAlgCl p)).Monic by monicity!).ne_zero, ?_⟩
        simp only [map_add, map_mul, map_pow, Polynomial.aeval_X, Polynomial.aeval_C]
        linear_combination (-1 : F) * hd.eq + (y + 1) * h
      · exact hx (pow_eq_zero_iff (by norm_num) |>.1 h)
    have hxE : x ∈ hKPow := by
      have e : x = (x ^ 2 + -y / x) /
          ((-y / x) ^ 2 - algebraMap (PadicAlgCl p) F α * (-y / x)) := by
        rw [eq_div_iff hNonzero, ← sub_eq_zero]
        have e2 : x * ((-y / x) ^ 2 - algebraMap (PadicAlgCl p) F α * (-y / x)) - (x ^ 2 + -y / x)
            = (y ^ 2 + algebraMap (PadicAlgCl p) F α * x * y + y - x ^ 3) / x := by
          field_simp; ring
        rw [e2, hE, zero_div]
      rw [e]
      exact div_mem (add_mem hx2 hHalfBound)
        (sub_mem (pow_mem hHalfBound 2) (mul_mem (hKPow.algebraMap_mem α) hHalfBound))
    have hP3 : y ∈ hKPow := by
      have e : y = -(-y / x) * x := by field_simp
      rw [e]; exact mul_mem (neg_mem hHalfBound) hxE
    rw [eq_top_iff, ← hd.gen, IntermediateField.adjoin_le_iff]
    rintro w (rfl | rfl)
    · exact hxE
    · exact hP3
  have pairSet : IntermediateField.adjoin (PadicAlgCl p) {x ^ 2 / y / (-y / x), -1 / x} = ⊤ := by
    set E2 := IntermediateField.adjoin (PadicAlgCl p) {x ^ 2 / y / (-y / x), -1 / x}
    have hm1 : x ^ 2 / y / (-y / x) ∈ E2 := IntermediateField.subset_adjoin _ _ (Set.mem_insert _ _)
    have hHalfBound : -1 / x ∈ E2 := IntermediateField.subset_adjoin _ _ (Set.mem_insert_of_mem _ rfl)
    have hxE : x ∈ E2 := by
      have e : x = -(-1 / x)⁻¹ := by field_simp
      rw [e]; exact neg_mem (inv_mem hHalfBound)
    have hy2 : y ^ 2 ∈ E2 := by
      have e : y ^ 2 = -x ^ 3 / (x ^ 2 / y / (-y / x)) := by field_simp
      rw [e]; exact div_mem (neg_mem (pow_mem hxE 3)) hm1
    have hNonzero : algebraMap (PadicAlgCl p) F α * x + 1 ≠ 0 := by
      intro h
      apply hd.free
      refine ⟨Polynomial.C α * Polynomial.X + 1, ?_, ?_⟩
      · intro h0
        have := congrArg (Polynomial.eval 0) h0
        simp at this
      · simpa using h
    have hP3 : y ∈ E2 := by
      have e : y = (x ^ 3 - y ^ 2) / (algebraMap (PadicAlgCl p) F α * x + 1) := by
        rw [eq_div_iff hNonzero]; linear_combination hd.eq
      rw [e]
      exact div_mem (sub_mem (pow_mem hxE 3) hy2)
        (add_mem (mul_mem (E2.algebraMap_mem α) hxE) (one_mem _))
    rw [eq_top_iff, ← hd.gen, IntermediateField.adjoin_le_iff]
    rintro w (rfl | rfl)
    · exact hxE
    · exact hP3
  have t0 : CyclicCubicDifferentialModel D α (-y / x) (-1 / x) (x ^ 2 / y) :=
    cubic_gadget_derivation_relation D α _ _ _ hsum hProdBound dX hDependsY exists_specialization2 fun _ h _ => hY h
  have t1 : CyclicCubicDifferentialModel D α (-1 / x) (x ^ 2 / y) (-y / x) :=
    cubic_gadget_derivation_relation D α _ _ _ (by linear_combination hsum) (by linear_combination hProdBound)
      hDependsY hZDepends homogeneous_vanishing_of_bounded_tests fun h _ _ => hY h
  have t2 : CyclicCubicDifferentialModel D α (x ^ 2 / y) (-y / x) (-1 / x) :=
    cubic_gadget_derivation_relation D α _ _ _ (by linear_combination hsum) (by linear_combination hProdBound)
      hZDepends dX pairSet fun _ _ h => hY h
  intro j
  fin_cases j
  · exact t0
  · exact t1
  · exact t2

def padicUnitBall (p : ℕ) [Fact p.Prime] : Subring (PadicAlgCl p) where
  carrier := {x | ‖x‖ ≤ 1}
  mul_mem' {a b} ha hb := by
    change ‖a‖ ≤ 1 at ha
    change ‖b‖ ≤ 1 at hb
    change ‖a * b‖ ≤ 1
    rw [norm_mul]
    simpa using mul_le_mul ha hb (norm_nonneg _) zero_le_one
  one_mem' := by simp
  add_mem' {a b} ha hb := (IsUltrametricDist.norm_add_le_max a b).trans (max_le ha hb)
  zero_mem' := by simp
  neg_mem' {a} ha := by simpa using ha

theorem norm_mapped_coeff_le_one {p : ℕ} [Fact p.Prime]
    (Q : MvPolynomial (Fin 3) (padicUnitBall p)) (m : Fin 3 →₀ ℕ) :
    ‖(MvPolynomial.map (padicUnitBall p).subtype Q).coeff m‖ ≤ 1 := by
  rw [MvPolynomial.coeff_map]
  exact (Q.coeff m).2

theorem coeff_single_two_eq_constant_pderiv {R : Type} [CommRing R] (P : MvPolynomial (Fin 3) R) :
    P.coeff (Finsupp.single 2 1) = MvPolynomial.constantCoeff (MvPolynomial.pderiv 2 P) := by
  have h := MvPolynomial.coeff_pderiv (i := (2 : Fin 3)) P 0
  simp only [zero_add, Finsupp.coe_zero, Pi.zero_apply, Nat.cast_zero, mul_one] at h
  exact h.symm

theorem split_gadget_integral_polynomial {p : ℕ} [Fact p.Prime] {F : Type} [Field F] [Algebra (PadicAlgCl p) F]
    {D : Derivation (PadicAlgCl p) F F} {α : PadicAlgCl p} {X Y Z : F} (ht : CyclicCubicDifferentialModel D α X Y Z) (hα : 1 < ‖α‖) :
    IsIntegralAnnulusPresentation (X / Y) (α⁻¹ ^ 3) (Z / algebraMap (PadicAlgCl p) F α) (cubicGadgetPolynomial p) ∧
    (∀ a : PadicAlgCl p, ‖a‖ = 1 → IsIntegralAnnulusPresentation (X / Y - algebraMap (PadicAlgCl p) F a) 0
      (Z / algebraMap (PadicAlgCl p) F α) (scaledGadgetPolynomial (α⁻¹ ^ 3) a)) ∧ D (X / Y) ≠ 0 := by
  obtain ⟨s, rfl⟩ : ∃ s, X = s * Y := by
    have hY : Y ≠ 0 := by
      rintro rfl
      have h := ht.prod
      simp at h
    exact ⟨X / Y, (div_mul_cancel₀ X hY).symm⟩
  have hY : Y ≠ 0 := by
    rintro rfl
    have h := ht.prod
    simp at h
  have hs : s ≠ 0 := by
    rintro rfl
    have h := ht.prod
    simp at h
  have hsY : s * Y / Y = s := mul_div_cancel_right₀ s hY
  have hgen := ht.gen
  have hVanish := ht.free
  have hdeg := ht.deg
  rw [hsY] at hgen hVanish hdeg
  rw [hsY]
  have hα0 : α ≠ 0 := by
    rintro rfl
    norm_num at hα
  have hA : algebraMap (PadicAlgCl p) F α ≠ 0 := (map_ne_zero _).mpr hα0
  have hc : ‖α⁻¹ ^ 3‖ < 1 := by
    rw [norm_pow, norm_inv]
    exact pow_lt_one₀ (by positivity) (inv_lt_one_of_one_lt₀ hα) (by norm_num)
  have key : s * Z * (algebraMap (PadicAlgCl p) F α - Z) ^ 2 = (1 + s) ^ 2 := by
    rw [← ht.sum]
    linear_combination (1 + s) ^ 2 * ht.prod
  have hRatioLe5 : (algebraMap (PadicAlgCl p) F α)⁻¹ ^ 3 * (1 + s) ^ 2 =
      s * (Z / algebraMap (PadicAlgCl p) F α - 2 * (Z / algebraMap (PadicAlgCl p) F α) ^ 2 +
        (Z / algebraMap (PadicAlgCl p) F α) ^ 3) := by
    rw [← key]
    field_simp
    ring
  refine ⟨⟨hc, hVanish, ?_, ?_, ?_, ?_, ?_, ?_⟩, fun a ha => ?_, ?_⟩
  · rw [eq_top_iff, ← hgen, IntermediateField.adjoin_le_iff]
    refine Set.insert_subset_iff.mpr ⟨IntermediateField.subset_adjoin _ _ (by simp), ?_⟩
    rw [Set.singleton_subset_iff]
    have h1 : Z / algebraMap (PadicAlgCl p) F α ∈
        IntermediateField.adjoin (PadicAlgCl p) {s, Z / algebraMap (PadicAlgCl p) F α} :=
      IntermediateField.subset_adjoin _ _ (by simp)
    have h2 := mul_mem h1 (IntermediateField.algebraMap_mem
      (IntermediateField.adjoin (PadicAlgCl p) {s, Z / algebraMap (PadicAlgCl p) F α}) α)
    rwa [div_mul_cancel₀ _ hA] at h2
  · intro m
    have h : MvPolynomial.map (padicUnitBall p).subtype (MvPolynomial.X 1 *
        (1 + MvPolynomial.X 0) ^ 2 + 2 * MvPolynomial.X 2 ^ 2 - MvPolynomial.X 2 ^ 3) =
        cubicGadgetPolynomial p := by
      simp [cubicGadgetPolynomial]
    rw [← h]
    exact norm_mapped_coeff_le_one _ m
  · show ‖MvPolynomial.constantCoeff (cubicGadgetPolynomial p)‖ < 1
    simp [cubicGadgetPolynomial]
  · rw [coeff_single_two_eq_constant_pderiv]
    simp [cubicGadgetPolynomial]
  · have e : (algebraMap (PadicAlgCl p) F α)⁻¹ ^ 3 / s * (1 + s) ^ 2 =
        s * (Z / algebraMap (PadicAlgCl p) F α - 2 * (Z / algebraMap (PadicAlgCl p) F α) ^ 2 +
          (Z / algebraMap (PadicAlgCl p) F α) ^ 3) / s := by
      rw [div_mul_eq_mul_div, hRatioLe5]
    rw [mul_div_cancel_left₀ _ hs] at e
    simp only [cubicGadgetPolynomial, map_add, map_sub, map_mul, map_pow, map_one, map_ofNat, map_inv₀,
      MvPolynomial.aeval_X, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_two,
      Matrix.head_cons, Matrix.tail_cons]
    linear_combination -e
  · rw [hdeg]
    convert Polynomial.natDegree_cubic (R := F) one_ne_zero (b := -2) (c := 1)
      (d := -(algebraMap (PadicAlgCl p) F (α⁻¹ ^ 3) / s * (1 + s) ^ 2)) using 2
    simp only [cubicGadgetPolynomial, map_add, map_sub, map_mul, map_pow, map_one, map_ofNat, map_neg,
      MvPolynomial.aeval_X, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_two,
      Matrix.head_cons, Matrix.tail_cons]
    ring
  · have ha0 : a ≠ 0 := by
      rintro rfl
      norm_num at ha
    have hIotaA : algebraMap (PadicAlgCl p) F a ≠ 0 := (map_ne_zero _).mpr ha0
    have hca : ‖α⁻¹ ^ 3 / a‖ < 1 := by
      rw [norm_div, ha, div_one]
      exact hc
    have hLeAux2 : ‖1 + a‖ ≤ 1 := (IsUltrametricDist.norm_add_le_max _ _).trans (by simp [ha])
    have hia : ‖a⁻¹‖ ≤ 1 := by rw [norm_inv, ha, inv_one]
    have hadj : IntermediateField.adjoin (PadicAlgCl p) {s - algebraMap (PadicAlgCl p) F a} =
        IntermediateField.adjoin (PadicAlgCl p) {s} := by
      apply le_antisymm
      · rw [IntermediateField.adjoin_simple_le_iff]
        exact sub_mem (IntermediateField.mem_adjoin_simple_self _ _)
          (IntermediateField.algebraMap_mem _ _)
      · rw [IntermediateField.adjoin_simple_le_iff]
        have h := add_mem (IntermediateField.mem_adjoin_simple_self (PadicAlgCl p)
          (s - algebraMap (PadicAlgCl p) F a)) (IntermediateField.algebraMap_mem _ a)
        simpa using h
    refine ⟨by simp, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
    · have h := hVanish.aeval (Polynomial.X - Polynomial.C a)
        (by rw [Polynomial.natDegree_X_sub_C]; norm_num)
        (by rw [Polynomial.leadingCoeff_X_sub_C]; exact Submonoid.one_mem _)
      simpa using h
    · rw [eq_top_iff, ← hgen, IntermediateField.adjoin_le_iff]
      have h0 : s - algebraMap (PadicAlgCl p) F a ∈ IntermediateField.adjoin (PadicAlgCl p)
          {s - algebraMap (PadicAlgCl p) F a, Z / algebraMap (PadicAlgCl p) F α} :=
        IntermediateField.subset_adjoin _ _ (by simp)
      have h1 : Z / algebraMap (PadicAlgCl p) F α ∈ IntermediateField.adjoin (PadicAlgCl p)
          {s - algebraMap (PadicAlgCl p) F a, Z / algebraMap (PadicAlgCl p) F α} :=
        IntermediateField.subset_adjoin _ _ (by simp)
      refine Set.insert_subset_iff.mpr ⟨?_, Set.singleton_subset_iff.mpr ?_⟩
      · have h2 := add_mem h0 (IntermediateField.algebraMap_mem _ a)
        simpa using h2
      · have h2 := mul_mem h1 (IntermediateField.algebraMap_mem _ α)
        rwa [div_mul_cancel₀ _ hA] at h2
    · intro m
      have h : MvPolynomial.map (padicUnitBall p).subtype
          (MvPolynomial.C ⟨α⁻¹ ^ 3 / a, hca.le⟩ *
            (MvPolynomial.C ⟨1 + a, hLeAux2⟩ + MvPolynomial.X 0) ^ 2
          - MvPolynomial.C ⟨a⁻¹, hia⟩ * MvPolynomial.X 0 *
            (MvPolynomial.X 2 - 2 * MvPolynomial.X 2 ^ 2 + MvPolynomial.X 2 ^ 3)
          + 2 * MvPolynomial.X 2 ^ 2 - MvPolynomial.X 2 ^ 3) = scaledGadgetPolynomial (α⁻¹ ^ 3) a := by
        simp [scaledGadgetPolynomial]
      rw [← h]
      exact norm_mapped_coeff_le_one _ m
    · have h : MvPolynomial.constantCoeff (scaledGadgetPolynomial (α⁻¹ ^ 3) a) = α⁻¹ ^ 3 / a * (1 + a) ^ 2 := by
        simp [scaledGadgetPolynomial]
      show ‖MvPolynomial.constantCoeff (scaledGadgetPolynomial (α⁻¹ ^ 3) a)‖ < 1
      rw [h, norm_mul, norm_pow]
      exact (mul_le_of_le_one_right (norm_nonneg _) (pow_le_one₀ (norm_nonneg _) hLeAux2)).trans_lt hca
    · rw [coeff_single_two_eq_constant_pderiv]
      simp [scaledGadgetPolynomial]
    · have hinv : algebraMap (PadicAlgCl p) F a * (algebraMap (PadicAlgCl p) F a)⁻¹ = 1 :=
        mul_inv_cancel₀ hIotaA
      simp only [scaledGadgetPolynomial, map_add, map_sub, map_mul, map_pow, map_one, map_ofNat, map_inv₀,
        map_div₀, MvPolynomial.aeval_X, MvPolynomial.aeval_C, Matrix.cons_val_zero,
        Matrix.cons_val_two, Matrix.head_cons, Matrix.tail_cons]
      linear_combination (-(algebraMap (PadicAlgCl p) F a)⁻¹) * hRatioLe5 -
        (Z / algebraMap (PadicAlgCl p) F α - 2 * (Z / algebraMap (PadicAlgCl p) F α) ^ 2 +
          (Z / algebraMap (PadicAlgCl p) F α) ^ 3) * hinv
    · rw [hadj, hdeg]
      have hb : 1 + algebraMap (PadicAlgCl p) F a⁻¹ * (s - algebraMap (PadicAlgCl p) F a) ≠ 0 := by
        rw [map_inv₀, mul_sub, inv_mul_cancel₀ hIotaA, add_sub_cancel]
        exact mul_ne_zero (inv_ne_zero hIotaA) hs
      convert Polynomial.natDegree_cubic (R := F) hb
        (b := -2 * (1 + algebraMap (PadicAlgCl p) F a⁻¹ * (s - algebraMap (PadicAlgCl p) F a)))
        (c := 1 + algebraMap (PadicAlgCl p) F a⁻¹ * (s - algebraMap (PadicAlgCl p) F a))
        (d := -(algebraMap (PadicAlgCl p) F (α⁻¹ ^ 3 / a) *
          (algebraMap (PadicAlgCl p) F (1 + a) + (s - algebraMap (PadicAlgCl p) F a)) ^ 2))
        using 2
      simp only [scaledGadgetPolynomial, map_add, map_sub, map_mul, map_pow, map_one, map_ofNat, map_neg,
        MvPolynomial.aeval_X, MvPolynomial.aeval_C, Polynomial.algebraMap_apply,
        Matrix.cons_val_zero, Matrix.cons_val_two, Matrix.head_cons, Matrix.tail_cons]
      ring
  · intro h0
    have e := ht.dX
    rw [Derivation.leibniz, ht.hDependsY, h0, smul_eq_mul, smul_eq_mul] at e
    have e2 : s * Y * (s * Y + Y - 2 * Z) = 0 := by linear_combination e
    have e3 : s * Y + Y - 2 * Z = 0 := (mul_eq_zero.mp e2).resolve_left (mul_ne_zero hs hY)
    have hEstimate12 : (3 : F) * Z = algebraMap (PadicAlgCl p) F α := by linear_combination -e3 + ht.sum
    have h3 : (3 : F) ≠ 0 := by
      intro h
      rw [h, zero_mul] at hEstimate12
      exact hA hEstimate12.symm
    have hDataZ : Z = algebraMap (PadicAlgCl p) F (α / 3) := by
      rw [map_div₀, map_ofNat, eq_div_iff h3]
      linear_combination hEstimate12
    have htop : IntermediateField.adjoin (PadicAlgCl p) {s} = ⊤ := by
      rw [eq_top_iff, ← hgen, IntermediateField.adjoin_le_iff]
      refine Set.insert_subset_iff.mpr
        ⟨IntermediateField.mem_adjoin_simple_self _ _, Set.singleton_subset_iff.mpr ?_⟩
      rw [hDataZ]
      exact IntermediateField.algebraMap_mem _ _
    rw [htop, IntermediateField.finrank_top] at hdeg
    norm_num at hdeg

theorem eq_lex_dim_neg_order2 (γ : Γ) (h : γ ≠ 0) :
    γ = ((Multiplicative.ofAdd (toLex (size2 γ, -secondaryOrder γ)) : Multiplicative (ℝ ×ₗ ℤ)) : Γ) := by
  induction γ using WithZero.recZeroCoe with
  | zero => exact absurd rfl h
  | coe m =>
    simp only [size2, secondaryOrder, WithZero.coe_ne_zero, dite_false, WithZero.unzero_coe, neg_neg]
    rfl

theorem lt_one_of_dim_neg3 {γ : Γ} (hl : size2 γ < 0) : γ < 1 := by
  rcases eq_or_ne γ 0 with h | h
  · simp [h]
  rw [eq_lex_dim_neg_order2 γ h, WithZero.coe_lt_one, ← ofAdd_zero, Multiplicative.ofAdd_lt]
  show toLex (size2 γ, -secondaryOrder γ) < toLex ((0 : ℝ), (0 : ℤ))
  rw [Prod.Lex.toLex_lt_toLex]
  exact Or.inl hl

theorem le_one_of_order_zero_dim_nonpos2 {γ : Γ} (ho : secondaryOrder γ = 0) (hl : size2 γ ≤ 0) : γ ≤ 1 := by
  rcases eq_or_ne γ 0 with h | h
  · simp [h]
  rw [eq_lex_dim_neg_order2 γ h, WithZero.coe_le_one, ← ofAdd_zero, Multiplicative.ofAdd_le]
  show toLex (size2 γ, -secondaryOrder γ) ≤ toLex ((0 : ℝ), (0 : ℤ))
  rw [Prod.Lex.toLex_le_toLex]
  rcases hl.lt_or_eq with h1 | h1
  · exact Or.inl h1
  · exact Or.inr ⟨h1, by simp [ho]⟩

theorem derivation_valuation_bound {p : ℕ} [Fact p.Prime] {F : Type} [Field F]
    [Algebra (PadicAlgCl p) F] {D : Derivation (PadicAlgCl p) F F} {z : F} {c : PadicAlgCl p}
    (H : Hypotheses2 D z c) (a ρ t : PadicAlgCl p) :
    (‖t‖ < 1 → H.v a ρ (algebraMap (PadicAlgCl p) F t) < 1) ∧
      (‖t‖ ≤ 1 → H.v a ρ (algebraMap (PadicAlgCl p) F t) ≤ 1) := by
  rcases eq_or_ne t 0 with h | h
  · subst h
    simp
  have hn : 0 < ‖t‖ := norm_pos_iff.mpr h
  refine ⟨fun ht => lt_one_of_dim_neg3 ?_,
    fun ht => le_one_of_order_zero_dim_nonpos2 (H.real _ _ _) ?_⟩
  · rw [H.norm]
    exact Real.log_neg hn ht
  · rw [H.norm]
    exact Real.log_nonpos hn.le ht

theorem split_gadget_valuation_bound {p : ℕ} [Fact p.Prime] {F : Type} [Field F] [Algebra (PadicAlgCl p) F]
    {D : Derivation (PadicAlgCl p) F F} {α : PadicAlgCl p} {X Y Z : F} (ht : CyclicCubicDifferentialModel D α X Y Z) :
    D (X / Y) = X / Y * (3 * Z - algebraMap (PadicAlgCl p) F α) := by
  have hY : Y ≠ 0 := by
    intro h
    have := ht.prod
    rw [h] at this
    simp at this
  have h2 := D.leibniz (X / Y) Y
  rw [div_mul_cancel₀ X hY, smul_eq_mul, smul_eq_mul, ht.dX, ht.hDependsY] at h2
  rw [← ht.sum]
  apply mul_left_cancel₀ hY
  have e : Y * D (X / Y) = X * (Z - Y) - X / Y * (Y * (X - Z)) := by rw [h2]; ring
  rw [e]
  field_simp
  ring

theorem growth_lift_valuation_bound {p : ℕ} [Fact p.Prime] {F : Type} [Field F] [Algebra (PadicAlgCl p) F]
    {l : PadicAlgCl p → PadicAlgCl p} {D : Derivation (PadicAlgCl p) F F} {α : PadicAlgCl p} {X Y Z : F} (ht :
        CyclicCubicDifferentialModel D α X Y Z) (hα : 1 < ‖α‖) :
    (∀ H : AdmissibleTransformation l D (X / Y) (α⁻¹ ^ 3), H.toHypotheses2.IsAdapted3 (Z / algebraMap (PadicAlgCl p) F α) →
        H.normalizedField) ∧
    ∀ a : PadicAlgCl p, ‖a‖ = 1 → ∀ H : AdmissibleTransformation l D (X / Y - algebraMap (PadicAlgCl p) F a) 0,
      H.toHypotheses2.IsAdapted3 (Z / algebraMap (PadicAlgCl p) F α) → H.normalizedField := by
  have hX : X ≠ 0 := by
    intro h
    have := ht.prod
    rw [h] at this
    simp at this
  have hY : Y ≠ 0 := by
    intro h
    have := ht.prod
    rw [h] at this
    simp at this
  have hα0 : α ≠ 0 := by
    intro h
    rw [h, norm_zero] at hα
    linarith
  have hAlphaMapNe : algebraMap (PadicAlgCl p) F α ≠ 0 := by
    rwa [ne_eq, map_eq_zero_iff _ (algebraMap (PadicAlgCl p) F).injective]
  have hds := split_gadget_valuation_bound ht
  have h3 : ‖(-3 : PadicAlgCl p)‖ ≤ 1 := by
    rw [norm_neg]
    exact_mod_cast IsUltrametricDist.norm_natCast_le_one (PadicAlgCl p) 3
  refine ⟨fun H hf => ⟨-α, neg_ne_zero.mpr hα0, fun a ρ hadm => ?_⟩,
    fun a ha H hf => ⟨-α * a, ?_, fun b ρ hadm => ?_⟩⟩
  · have hc : (α⁻¹ ^ 3 : PadicAlgCl p) ≠ 0 := pow_ne_zero _ (inv_ne_zero hα0)
    have hs : X / Y ≠ 0 := div_ne_zero hX hY
    simp only [hc, ↓reduceIte]
    rw [hds]
    have e : X / Y * (3 * Z - algebraMap (PadicAlgCl p) F α) /
        (algebraMap (PadicAlgCl p) F (-α) * (X / Y)) - 1 =
        algebraMap (PadicAlgCl p) F (-3) * (Z / algebraMap (PadicAlgCl p) F α) := by
      simp only [map_neg, map_ofNat]
      field_simp
      ring
    rw [e, map_mul]
    calc _ ≤ H.v a ρ (Z / algebraMap (PadicAlgCl p) F α) :=
          mul_le_of_le_one_left' ((derivation_valuation_bound H.toHypotheses2 a ρ (-3)).2 h3)
      _ < 1 := hf.small a ρ hadm
  · have ha0 : a ≠ 0 := by
      intro h
      rw [h, norm_zero] at ha
      exact zero_ne_one ha
    exact mul_ne_zero (neg_ne_zero.mpr hα0) ha0
  · have ha0 : a ≠ 0 := by
      intro h
      rw [h, norm_zero] at ha
      exact zero_ne_one ha
    have hIotaA : algebraMap (PadicAlgCl p) F a ≠ 0 := by
      rwa [ne_eq, map_eq_zero_iff _ (algebraMap (PadicAlgCl p) F).injective]
    have hκ : algebraMap (PadicAlgCl p) F (-α * a) ≠ 0 := by
      rw [ne_eq, map_eq_zero_iff _ (algebraMap (PadicAlgCl p) F).injective]
      exact mul_ne_zero (neg_ne_zero.mpr hα0) ha0
    have hC := derivation_valuation_bound H.toHypotheses2 b ρ
    have hzDist : D (X / Y - algebraMap (PadicAlgCl p) F a) = D (X / Y) := by
      rw [D.map_sub, D.map_algebraMap, sub_zero]
    simp only [↓reduceIte, mul_one]
    rw [hzDist, hds]
    have e : X / Y * (3 * Z - algebraMap (PadicAlgCl p) F α) /
        algebraMap (PadicAlgCl p) F (-α * a) - 1 =
        algebraMap (PadicAlgCl p) F a⁻¹ * (X / Y - algebraMap (PadicAlgCl p) F a) +
          algebraMap (PadicAlgCl p) F (-3 * a⁻¹) *
            (X / Y * (Z / algebraMap (PadicAlgCl p) F α)) := by
      simp only [map_neg, map_mul, map_inv₀, map_ofNat]
      field_simp
      ring
    have hzb : H.v b ρ (X / Y - algebraMap (PadicAlgCl p) F a - algebraMap (PadicAlgCl p) F b) =
        H.v b ρ (algebraMap (PadicAlgCl p) F ρ) := by
      have hg := H.coneMetricMatrix b ρ hadm Polynomial.X
      rw [Polynomial.aeval_X, Polynomial.support_X, Finset.sup_singleton, Polynomial.coeff_X_one,
        map_one, map_one, map_div₀] at hg
      have hρ : H.v b ρ (algebraMap (PadicAlgCl p) F ρ) ≠ 0 := by
        rw [ne_eq, Valuation.zero_iff, map_eq_zero_iff _ (algebraMap (PadicAlgCl p) F).injective]
        exact hadm.2.1
      rwa [div_eq_one_iff_eq hρ] at hg
    have hb : ‖b‖ < 1 := by
      rcases hadm.1 with h | h
      · exact h.1
      · rw [h, norm_zero]
        exact zero_lt_one
    have hz : H.v b ρ (X / Y - algebraMap (PadicAlgCl p) F a) < 1 := by
      have h := Valuation.map_add_lt (H.v b ρ)
        (x := X / Y - algebraMap (PadicAlgCl p) F a - algebraMap (PadicAlgCl p) F b)
        (y := algebraMap (PadicAlgCl p) F b) (by rw [hzb]; exact (hC ρ).1 hadm.2.2.1) ((hC b).1 hb)
      rwa [sub_add_cancel] at h
    have hs : H.v b ρ (X / Y) ≤ 1 := by
      have h := (Valuation.map_add (H.v b ρ) (X / Y - algebraMap (PadicAlgCl p) F a)
        (algebraMap (PadicAlgCl p) F a)).trans (max_le hz.le ((hC a).2 ha.le))
      rwa [sub_add_cancel] at h
    have hη := hf.small b ρ hadm
    have h3a : ‖(-3 * a⁻¹ : PadicAlgCl p)‖ ≤ 1 := by
      rw [norm_mul, norm_inv, ha, inv_one, mul_one]
      exact h3
    rw [e]
    apply Valuation.map_add_lt
    · rw [map_mul]
      calc _ ≤ H.v b ρ (X / Y - algebraMap (PadicAlgCl p) F a) :=
            mul_le_of_le_one_left' ((hC a⁻¹).2 (by rw [norm_inv, ha, inv_one]))
        _ < 1 := hz
    · rw [Valuation.map_mul, Valuation.map_mul]
      calc _ ≤ H.v b ρ (X / Y) * H.v b ρ (Z / algebraMap (PadicAlgCl p) F α) :=
            mul_le_of_le_one_left' ((hC _).2 h3a)
        _ ≤ H.v b ρ (Z / algebraMap (PadicAlgCl p) F α) := mul_le_of_le_one_left' hs
        _ < 1 := hη

theorem exists_norm_between_and_one {p : ℕ} [Fact p.Prime] (A : ℝ) (hA : A < 1) :
    ∃ σ : PadicAlgCl p, A < ‖σ‖ ∧ ‖σ‖ < 1 := by
  have hp2 : (2 : ℝ) ≤ p := by exact_mod_cast (Fact.out : p.Prime).two_le
  have hpn : ‖(p : PadicAlgCl p)‖ = 1 / (p : ℝ) := by
    have h := PadicAlgCl.valuation_coe p (p : PadicAlgCl p)
    rw [PadicAlgCl.valuation_p] at h
    rw [← h]
    simp
  have hLowerBound : 0 < ‖(p : PadicAlgCl p)‖ := by rw [hpn]; positivity
  have hLamBound2 : ‖(p : PadicAlgCl p)‖ < 1 := by
    rw [hpn, div_lt_one (by linarith)]
    linarith
  obtain ⟨n, hn⟩ := exists_pow_lt_of_lt_one hLowerBound (max_lt hA one_pos)
  have hnNonneg : n ≠ 0 := by
    rintro rfl
    rw [pow_zero] at hn
    linarith
  obtain ⟨x, hx⟩ := IsAlgClosed.exists_pow_nat_eq (p : PadicAlgCl p) (Nat.pos_of_ne_zero hnNonneg)
  have hxn : ‖x‖ ^ n = ‖(p : PadicAlgCl p)‖ := by rw [← norm_pow, hx]
  refine ⟨x, ?_, ?_⟩
  · by_contra hc
    rw [not_lt] at hc
    have h1 : ‖x‖ ^ n ≤ (max A 0) ^ n :=
      pow_le_pow_left₀ (norm_nonneg x) (hc.trans (le_max_left _ _)) n
    linarith
  · by_contra hc
    rw [not_lt] at hc
    have h1 : (1 : ℝ) ≤ ‖x‖ ^ n := one_le_pow₀ hc
    linarith

theorem growth_lift_dim_estimate {p : ℕ} [Fact p.Prime] {F : Type} [Field F]
    [Algebra (PadicAlgCl p) F] {l : PadicAlgCl p → PadicAlgCl p}
    {D : Derivation (PadicAlgCl p) F F} {z : F} {c : PadicAlgCl p} (H : AdmissibleTransformation l D z c) (b : Bool)
    (w : Valuation F Γ) (hg : H.Germ b w) (t : PadicAlgCl p) (ht : t ≠ 0) :
    secondaryOrder (w (algebraMap (PadicAlgCl p) F t)) = 0 ∧
      size2 (w (algebraMap (PadicAlgCl p) F t)) = Real.log ‖t‖ := by
  obtain ⟨hb, hG⟩ := hg
  have hIota6 : algebraMap (PadicAlgCl p) F t ≠ 0 := (map_ne_zero _).mpr ht
  obtain ⟨r, hr1, hr⟩ := hG _ hIota6
  have key : ∀ σ : PadicAlgCl p, max r ‖c‖ < ‖σ‖ → ‖σ‖ < 1 →
      Real.log ‖t‖ = size2 (w (algebraMap (PadicAlgCl p) F t)) +
        secondaryOrder (w (algebraMap (PadicAlgCl p) F t)) * Real.log ‖σ‖ := by
    intro σ hAnalytic hSigmaNe3
    have hCardCast2 : ‖c‖ < ‖σ‖ := lt_of_le_of_lt (le_max_right _ _) hAnalytic
    have hrSigma : r < ‖σ‖ := lt_of_le_of_lt (le_max_left _ _) hAnalytic
    have hSigma : σ ≠ 0 := by
      intro h0
      rw [h0, norm_zero] at hCardCast2
      linarith [norm_nonneg c]
    cases b with
    | true =>
      have hadm : AdmissibleRadius c 0 σ := ⟨Or.inr rfl, hSigma, hSigmaNe3, by
        rw [norm_zero, max_eq_right (norm_nonneg σ)]; exact hCardCast2⟩
      have h1 := hr σ hadm (by simpa using hrSigma)
      rw [H.norm] at h1
      simpa using h1
    | false =>
      have hc : c ≠ 0 := hb rfl
      have hcpos : 0 < ‖c‖ := norm_pos_iff.mpr hc
      have hStrictPos : 0 < ‖σ‖ := norm_pos_iff.mpr hSigma
      have hDivEq2 : c / (c / σ) = σ := by field_simp
      have hadm : AdmissibleRadius c 0 (c / σ) := by
        refine ⟨Or.inr rfl, div_ne_zero hc hSigma, ?_, ?_⟩
        · rw [norm_div, div_lt_one hStrictPos]; exact hCardCast2
        · rw [norm_zero, max_eq_right (norm_nonneg _), norm_div, lt_div_iff₀ hStrictPos]
          nlinarith
      have h1 := hr (c / σ) hadm (by simpa [hDivEq2] using hrSigma)
      rw [H.norm] at h1
      simpa [hDivEq2] using h1
  obtain ⟨σ1, hLeAux2, h1b⟩ := exists_norm_between_and_one (p := p) (max r ‖c‖) (max_lt hr1 H.thin)
  obtain ⟨σ2, hArith2, h2b⟩ := exists_norm_between_and_one (p := p) ‖σ1‖ h1b
  have k1_2 := key σ1 hLeAux2 h1b
  have k2 := key σ2 (lt_trans hLeAux2 hArith2) h2b
  have hTermNonneg : 0 < ‖σ1‖ := lt_of_le_of_lt (le_trans (norm_nonneg c) (le_max_right r _)) hLeAux2
  have hlog : Real.log ‖σ1‖ < Real.log ‖σ2‖ := Real.log_lt_log hTermNonneg hArith2
  have ho : (secondaryOrder (w (algebraMap (PadicAlgCl p) F t)) : ℝ) = 0 := by
    have h3 : (secondaryOrder (w (algebraMap (PadicAlgCl p) F t)) : ℝ) *
        (Real.log ‖σ2‖ - Real.log ‖σ1‖) = 0 := by linarith
    rcases mul_eq_zero.mp h3 with h | h
    · exact h
    · linarith
  have ho' : secondaryOrder (w (algebraMap (PadicAlgCl p) F t)) = 0 := by exact_mod_cast ho
  refine ⟨ho', ?_⟩
  rw [ho] at k1_2
  linarith

theorem proj_eq_lex_dim_zero (γ : Γ) (h : γ ≠ 0) :
    proj γ = ((Multiplicative.ofAdd (toLex (size2 γ, (0 : ℤ))) : Multiplicative (ℝ ×ₗ ℤ)) : Γ) := by
  obtain ⟨a, rfl⟩ := WithZero.ne_zero_iff_exists.mp h
  simp [proj, projectToRealComponent, size2, WithZero.unzero_coe]

theorem valuation_order_proj_eq_zero (γ : Γ) : secondaryOrder (proj γ) = 0 := by
  by_cases h : γ = 0
  · subst h
    simp [secondaryOrder]
  · rw [proj_eq_lex_dim_zero γ h]
    simp [secondaryOrder, WithZero.unzero_coe]

theorem growth_lift_projection {p : ℕ} [Fact p.Prime] {F : Type} [Field F] [Algebra (PadicAlgCl p) F]
    {l : PadicAlgCl p → PadicAlgCl p} {D : Derivation (PadicAlgCl p) F F}
    {α : PadicAlgCl p} {X Y Z zp : F} {grading3 : AdmissibleTransformation l D (X / Y) (α⁻¹ ^ 3)} {gradedLift :
        AdmissibleTransformation l D zp (α⁻¹ ^ 3)}
    {OperatorModel : ∀ q : UnitResidueClass p, AdmissibleTransformation l D (X / Y - algebraMap (PadicAlgCl p) F (rep (p := p) q)) 0}
    {w : Option (Option (UnitResidueClass p)) → Valuation F Γ} (h : CompatibleRayValuationFamily α X Y Z zp
        grading3 gradedLift OperatorModel w) :
    projectedUnitValuation w (p : F) < 1 ∧ (∀ g, secondaryOrder (projectedUnitValuation w g) = 0) ∧
    (∀ g, ∃ c : PadicAlgCl p, projectedUnitValuation w g = projectedUnitValuation w (algebraMap (PadicAlgCl p) F c)) ∧
    IsApproximateDerivation2 p (projectedUnitValuation w) ((OperatorModel (unitResidueOne p)).δ 0) ∧
        ∀ d (c : PadicAlgCl p), secondaryOrder (w d (algebraMap (PadicAlgCl p) F c)) = 0 := by
  have hGOne := h.hWq (unitResidueOne p)
  have hw0 : ∀ g, projectedUnitValuation w g = proj (w (some (some (unitResidueOne p))) g) := fun g => rfl
  have hconst : ∀ d (t : PadicAlgCl p), t ≠ 0 → secondaryOrder (w d (algebraMap (PadicAlgCl p) F t)) = 0 ∧
      size2 (w d (algebraMap (PadicAlgCl p) F t)) = Real.log ‖t‖ := by
    intro d t ht
    rcases d with _ | _ | q
    · exact growth_lift_dim_estimate _ _ _ h.optimal_subvariety_chart.1 t ht
    · exact growth_lift_dim_estimate _ _ _ h.hWPrev.1 t ht
    · exact growth_lift_dim_estimate _ _ _ (h.hWq q).1 t ht
  have hAgreement : ∀ g g', g ≠ 0 → g' ≠ 0 → size2 (w (some (some (unitResidueOne p))) g) =
      size2 (w (some (some (unitResidueOne p))) g') →
      projectedUnitValuation w g = projectedUnitValuation w g' := by
    intro g g' hg hg' he
    rw [hw0, hw0, proj_eq_lex_dim_zero _ ((Valuation.ne_zero_iff _).mpr hg),
      proj_eq_lex_dim_zero _ ((Valuation.ne_zero_iff _).mpr hg'), he]
  refine ⟨?_, fun g => valuation_order_proj_eq_zero _, ?_, ?_, ?_⟩
  · have hp0 : (p : PadicAlgCl p) ≠ 0 := by exact_mod_cast (Fact.out : p.Prime).ne_zero
    have hpAux5 : (p : F) = algebraMap (PadicAlgCl p) F (p : PadicAlgCl p) := (map_natCast _ p).symm
    have hc := (hconst (some (some (unitResidueOne p))) _ hp0).2
    have hNonzero : w (some (some (unitResidueOne p))) (algebraMap (PadicAlgCl p) F (p : PadicAlgCl p)) ≠ 0 :=
      (Valuation.ne_zero_iff _).mpr ((map_ne_zero _).mpr hp0)
    rw [hpAux5, hw0, proj_eq_lex_dim_zero _ hNonzero,     hc]
    have hp2 : (2 : ℝ) ≤ p := by exact_mod_cast (Fact.out : p.Prime).two_le
    have hpn : ‖(p : PadicAlgCl p)‖ = 1 / (p : ℝ) := by
      have h' := PadicAlgCl.valuation_coe p (p : PadicAlgCl p)
      rw [PadicAlgCl.valuation_p] at h'
      rw [← h']
      simp
    have hlt : Real.log ‖(p : PadicAlgCl p)‖ < 0 := by
      apply Real.log_neg
      · rw [hpn]; positivity
      · rw [hpn, div_lt_one (by linarith)]; linarith
    rw [← WithZero.coe_one, WithZero.coe_lt_coe, ← ofAdd_zero, Multiplicative.ofAdd_lt,
      Prod.Lex.lt_iff]
    left
    simpa using hlt
  · intro g
    obtain ⟨t, htLower, hSq⟩ := hGOne.2.2.1 g
    refine ⟨t, ?_⟩
    by_cases hg : g = 0
    · have hPos12 : t = 0 := hSq.mpr hg
      simp [hg, hPos12]
    · have hPos12 : t ≠ 0 := fun h0 => hg (hSq.mp h0)
      apply hAgreement _ _ hg ((map_ne_zero _).mpr hPos12)
      rw [htLower, (hconst (some (some (unitResidueOne p))) t hPos12).2]
  · have hA := hGOne.2.1
    refine ⟨fun g g' => ?_, fun g g' => ?_, ?_⟩
    · simp only [hw0]
      calc proj (w (some (some (unitResidueOne p))) _)
          ≤ proj (w (some (some (unitResidueOne p))) (p : F) *
            max (w (some (some (unitResidueOne p))) g) (w (some (some (unitResidueOne p))) g')) :=
            proj_monotone (hA.add g g')
        _ = _ := by rw [map_mul, proj_monotone.map_max]
    · simp only [hw0]
      calc proj (w (some (some (unitResidueOne p))) _)
          ≤ proj (w (some (some (unitResidueOne p))) (p : F) *
            (w (some (some (unitResidueOne p))) g * w (some (some (unitResidueOne p))) g')) :=
            proj_monotone (hA.mul g g')
        _ = _ := by rw [map_mul, map_mul]
    · simp only [hw0]
      calc proj (w (some (some (unitResidueOne p))) _)
          ≤ proj (w (some (some (unitResidueOne p))) (p : F) * w (some (some (unitResidueOne p))) (p : F)) :=
            proj_monotone hA.prime
        _ = _ := by rw [map_mul]
  · intro d t
    by_cases ht : t = 0
    · simp [ht, secondaryOrder]
    · exact (hconst d t ht).1


theorem exists_lex_coordinates (γ : Γ) (h : γ ≠ 0) :
    ∃ r : ℝ, ∃ k : ℤ, γ = ((Multiplicative.ofAdd (toLex (r, k)) : Multiplicative (ℝ ×ₗ ℤ)) : Γ) :=
        by
  obtain ⟨a, rfl⟩ := WithZero.ne_zero_iff_exists.mp h
  exact ⟨(ofLex (Multiplicative.toAdd a)).1, (ofLex (Multiplicative.toAdd a)).2, by simp⟩

theorem dim_of_lex (r : ℝ) (k : ℤ) :
    size2 ((Multiplicative.ofAdd (toLex (r, k)) : Multiplicative (ℝ ×ₗ ℤ)) : Γ) = r := by
  simp [size2]

theorem valuation_order_of_lex (r : ℝ) (k : ℤ) :
    secondaryOrder ((Multiplicative.ofAdd (toLex (r, k)) : Multiplicative (ℝ ×ₗ ℤ)) : Γ) = -k := by
  simp [secondaryOrder]

theorem dim_mul (γ δ : Γ) (hγ : γ ≠ 0) (hδ : δ ≠ 0) : size2 (γ * δ) = size2 γ + size2 δ := by
  obtain ⟨r, k, rfl⟩ := exists_lex_coordinates γ hγ
  obtain ⟨r', k', rfl⟩ := exists_lex_coordinates δ hδ
  rw [← WithZero.coe_mul, ← ofAdd_add, ← toLex_add]
  simp only [Prod.mk_add_mk, dim_of_lex]

theorem valuation_order_mul7 (γ δ : Γ) (hγ : γ ≠ 0) (hδ : δ ≠ 0) : secondaryOrder (γ * δ) = secondaryOrder γ + secondaryOrder δ := by
  obtain ⟨r, k, rfl⟩ := exists_lex_coordinates γ hγ
  obtain ⟨r', k', rfl⟩ := exists_lex_coordinates δ hδ
  rw [← WithZero.coe_mul, ← ofAdd_add, ← toLex_add]
  simp only [Prod.mk_add_mk, valuation_order_of_lex]
  ring

theorem dim_inv2 (γ : Γ) : size2 γ⁻¹ = -size2 γ := by
  by_cases hγ : γ = 0
  · subst hγ; simp [size2]
  obtain ⟨r, k, rfl⟩ := exists_lex_coordinates γ hγ
  rw [← WithZero.coe_inv, ← ofAdd_neg, ← toLex_neg]
  simp only [Prod.neg_mk, dim_of_lex]

theorem dim_pow2 (γ : Γ) (hγ : γ ≠ 0) (n : ℕ) : size2 (γ ^ n) = n * size2 γ := by
  induction n with
  | zero => rw [pow_zero, Nat.cast_zero, zero_mul]; exact dim_of_lex 0 0
  | succ n ih =>
    rw [pow_succ, dim_mul _ _ (pow_ne_zero _ hγ) hγ, ih]
    push_cast; ring

theorem lt_iff_dim_lt_of_order_zero (γ δ : Γ) (hγ : γ ≠ 0) (hδ : δ ≠ 0) (h1 : secondaryOrder γ = 0) (h2 : secondaryOrder δ = 0) :
    γ < δ ↔ size2 γ < size2 δ := by
  obtain ⟨r, k, rfl⟩ := exists_lex_coordinates γ hγ
  obtain ⟨r', k', rfl⟩ := exists_lex_coordinates δ hδ
  rw [valuation_order_of_lex] at h1 h2
  have hk : k = 0 := by omega
  have hk' : k' = 0 := by omega
  subst hk hk'
  rw [dim_of_lex, dim_of_lex, WithZero.coe_lt_coe, ← Multiplicative.toAdd_lt,
    toAdd_ofAdd, toAdd_ofAdd, Prod.Lex.toLex_lt_toLex]
  simp

theorem eq_of_dim_eq_of_order_zero (γ δ : Γ) (hγ : γ ≠ 0) (hδ : δ ≠ 0) (h1 : secondaryOrder γ = 0) (h2 : secondaryOrder δ = 0)
    (h : size2 γ = size2 δ) : γ = δ := by
  obtain ⟨r, k, rfl⟩ := exists_lex_coordinates γ hγ
  obtain ⟨r', k', rfl⟩ := exists_lex_coordinates δ hδ
  rw [valuation_order_of_lex] at h1 h2
  rw [dim_of_lex, dim_of_lex] at h
  have hk : k = 0 := by omega
  have hk' : k' = 0 := by omega
  subst hk hk' h
  rfl

theorem dim_proj (γ : Γ) : size2 (proj γ) = size2 γ := by
  by_cases hγ : γ = 0
  · subst hγ; simp [size2]
  obtain ⟨r, k, rfl⟩ := exists_lex_coordinates γ hγ
  simp [proj, projectToRealComponent, size2]

theorem order_proj (γ : Γ) : secondaryOrder (proj γ) = 0 := by
  by_cases hγ : γ = 0
  · subst hγ; simp [secondaryOrder]
  obtain ⟨r, k, rfl⟩ := exists_lex_coordinates γ hγ
  simp [proj, projectToRealComponent, secondaryOrder]

theorem dim_one : size2 (1 : Γ) = 0 := dim_of_lex 0 0

theorem valuation_order_one4 : secondaryOrder (1 : Γ) = 0 := by
  exact valuation_order_of_lex 0 0

theorem lt_one_of_dim_order (γ : Γ) (hγ : γ ≠ 0) (h : size2 γ < 0 ∨ (size2 γ = 0 ∧ 0 < secondaryOrder γ)) :
    γ < 1 := by
  obtain ⟨r, k, rfl⟩ := exists_lex_coordinates γ hγ
  rw [dim_of_lex, valuation_order_of_lex] at h
  have h1 : (1 : Γ) = ((Multiplicative.ofAdd (toLex ((0 : ℝ), (0 : ℤ))) : Multiplicative (ℝ ×ₗ ℤ))
      : Γ) :=
    rfl
  rw [h1, WithZero.coe_lt_coe, ← Multiplicative.toAdd_lt, toAdd_ofAdd, toAdd_ofAdd,
    Prod.Lex.toLex_lt_toLex]
  rcases h with h | ⟨h, h'⟩
  · exact Or.inl h
  · exact Or.inr ⟨h, by omega⟩

theorem intercepts_eq_of_eventually_eq (a o A B L : ℝ) (hL : L < 0) (N : ℕ)
    (h : ∀ n ≥ N, a + o * (L / (n + 1)) = A + B * (L / (n + 1))) : a = A := by
  have h1 := h N le_rfl
  have h2 := h (N + 1) (Nat.le_succ N)
  push_cast at h2
  have hN : (0 : ℝ) < N + 1 := by positivity
  have hd : L / ((N : ℝ) + 1) - L / ((N : ℝ) + 1 + 1) ≠ 0 := by
    rw [div_sub_div _ _ (ne_of_gt hN) (by positivity)]
    apply div_ne_zero
    · have : L * ((N : ℝ) + 1 + 1) - ((N : ℝ) + 1) * L = L := by ring
      rw [this]; exact ne_of_lt hL
    · positivity
  have : (o - B) * (L / ((N : ℝ) + 1) - L / ((N : ℝ) + 1 + 1)) = 0 := by
    linear_combination h1 - h2
  rcases mul_eq_zero.mp this with h0 | h0
  · have : o = B := by linarith
    subst this; linarith
  · exact absurd h0 hd

theorem growth_lift_affine_dim {p : ℕ} [Fact p.Prime] {F : Type} [Field F] [Algebra (PadicAlgCl p) F]
    {l : PadicAlgCl p → PadicAlgCl p} {D : Derivation (PadicAlgCl p) F F} {z : F} {c : PadicAlgCl p}
    (H : AdmissibleTransformation l D z c) (b : Bool) (w : Valuation F Γ) (hG : H.Germ b w) (ρ : ℕ → PadicAlgCl p)
    (L : ℝ) (hL : L < 0) (hadm : ∀ n, AdmissibleRadius c 0 (ρ n))
    (productConfig : ∀ n : ℕ, Real.log ‖if b then ρ n else c / ρ n‖ = L / (n + 1)) :
    ∀ g, g ≠ 0 → ∃ N : ℕ, ∀ n ≥ N, size2 (H.v 0 (ρ n) g) = size2 (w g) + secondaryOrder (w g) * (L / (n + 1)) := by
  intro g hg
  obtain ⟨r, hr1, hr⟩ := hG.2 g hg
  have hpos : ∀ n : ℕ, ‖(if b then ρ n else c / ρ n)‖ = Real.exp (L / (n + 1)) := by
    intro n
    have h1 := productConfig n
    have hNonzero : ‖(if b then ρ n else c / ρ n)‖ ≠ 0 := by
      intro h0
      rw [h0, Real.log_zero] at h1
      have : L / ((n : ℝ) + 1) < 0 := div_neg_of_neg_of_pos hL (by positivity)
      linarith
    rw [← h1, Real.exp_log (lt_of_le_of_ne (norm_nonneg _) (Ne.symm hNonzero))]
  by_cases hr0 : r ≤ 0
  · refine ⟨0, fun n _ => ?_⟩
    rw [hr (ρ n) (hadm n) (by rw [hpos n]; exact lt_of_le_of_lt hr0 (Real.exp_pos _)), productConfig n]
  · have hr0 : 0 < r := not_le.mp hr0
    have hlr : Real.log r < 0 := (Real.log_neg_iff hr0).mpr hr1
    obtain ⟨N, hN⟩ := exists_nat_gt (L / Real.log r)
    refine ⟨N, fun n hn => ?_⟩
    have hn' : (N : ℝ) ≤ n := by exact_mod_cast hn
    have key : Real.log r < L / (n + 1) := by
      have h1 : L / Real.log r < n + 1 := by linarith
      rw [div_lt_iff_of_neg hlr] at h1
      rw [lt_div_iff₀ (by positivity)]
      linarith
    have hlt : r < ‖(if b then ρ n else c / ρ n)‖ := by
      rw [hpos n, ← Real.exp_log hr0]
      exact Real.exp_lt_exp.mpr key
    rw [hr (ρ n) (hadm n) hlt, productConfig n]

theorem valuation_compare_of_dim {F : Type} [Field F] (v : Valuation F Γ) (hr : ∀ g, secondaryOrder (v g) = 0)
    (y u : F) (hy : y ≠ 0) (hu : u ≠ 0) (h : size2 (v y) ≠ size2 (v u)) :
    size2 (v (y - u)) = max (size2 (v y)) (size2 (v u)) := by
  have hy' : v y ≠ 0 := (Valuation.ne_zero_iff v).mpr hy
  have hu' : v u ≠ 0 := (Valuation.ne_zero_iff v).mpr hu
  rcases lt_or_gt_of_ne h with h1 | h1
  · have : v y < v u := (lt_iff_dim_lt_of_order_zero _ _ hy' hu' (hr _) (hr _)).mpr h1
    rw [Valuation.map_sub_eq_of_lt_right v this, max_eq_right h1.le]
  · have : v u < v y := (lt_iff_dim_lt_of_order_zero _ _ hu' hy' (hr _) (hr _)).mpr h1
    rw [Valuation.map_sub_eq_of_lt_left v this, max_eq_left h1.le]

theorem valuation_limit_on_constants {p : ℕ} [Fact p.Prime] {F : Type} [Field F] [Algebra (PadicAlgCl p) F]
    (v : ℕ → Valuation F Γ) (w : Valuation F Γ) (L : ℝ) (hL : L < 0)
    (hr : ∀ n g, secondaryOrder (v n g) = 0)
    (hk : ∀ n t, size2 (v n (algebraMap (PadicAlgCl p) F t)) = Real.log ‖t‖)
    (y : F) (k : ℝ) (hkBound5 : k = 1 ∨ k = -1) (hy : ∀ n : ℕ, size2 (v n y) = k * (L / (n + 1)))
    (hNonzero : ∀ t, y - algebraMap (PadicAlgCl p) F t ≠ 0)
    (hW : ∀ g, g ≠ 0 → ∃ N : ℕ, ∀ n ≥ N, size2 (v n g) = size2 (w g) + secondaryOrder (w g) * (L / (n + 1))) :
    ∀ t, size2 (w (y - algebraMap (PadicAlgCl p) F t)) = Real.log (max 1 ‖t‖) := by
  intro t
  obtain ⟨N, hN⟩ := hW _ (hNonzero t)
  have hx : ∀ n : ℕ, L / ((n : ℝ) + 1) < 0 := fun n => div_neg_of_neg_of_pos hL (by positivity)
  have hy0 : y ≠ 0 := by simpa using hNonzero 0
  by_cases ht : t = 0
  · subst ht
    simp only [map_zero, sub_zero, norm_zero] at hN ⊢
    rw [max_eq_left zero_le_one, Real.log_one]
    exact intercepts_eq_of_eventually_eq _ _ 0 k L hL N (fun n hn => by rw [← hN n hn, hy n]; ring)
  have hsub : ∀ n : ℕ, k * (L / (n + 1)) ≠ Real.log ‖t‖ →
      size2 (v n (y - algebraMap (PadicAlgCl p) F t)) = max (k * (L / (n + 1))) (Real.log ‖t‖) := by
    intro n hn
    rw [valuation_compare_of_dim (v n) (hr n) y _ hy0 (by simpa using ht) (by rw [hy n, hk n]; exact hn),
      hy n, hk n]
  have htPos : 0 < ‖t‖ := norm_pos_iff.mpr ht
  rcases lt_trichotomy (Real.log ‖t‖) 0 with hb | hb | hb
  · have h1 : ‖t‖ < 1 := (Real.log_neg_iff htPos).mp hb
    rw [max_eq_left h1.le, Real.log_one]
    obtain ⟨M, hM⟩ := exists_nat_gt (L / Real.log ‖t‖)
    refine intercepts_eq_of_eventually_eq (size2 (w (y - algebraMap (PadicAlgCl p) F t))) (secondaryOrder (w (y -
        algebraMap (PadicAlgCl p) F t))) 0 k L hL (max N M) (fun n hn => ?_)
    have hnN : n ≥ N := le_trans (le_max_left _ _) hn
    have hMBound7 : (M : ℝ) ≤ n := by exact_mod_cast le_trans (le_max_right _ _) hn
    have hlt : Real.log ‖t‖ < L / (n + 1) := by
      rw [lt_div_iff₀ (by positivity)]
      have h2 : L / Real.log ‖t‖ < n + 1 := by linarith
      rw [div_lt_iff_of_neg hb] at h2
      linarith
    have hkx : Real.log ‖t‖ < k * (L / (n + 1)) := by
      rcases hkBound5 with rfl | rfl
      · linarith
      · have := hx n; linarith
    rw [← hN n hnN, hsub n (ne_of_gt hkx), max_eq_left hkx.le]; ring
  · have h1 : ‖t‖ = 1 := by
      rcases Real.log_eq_zero.mp hb with h | h | h
      · exact absurd h (ne_of_gt htPos)
      · exact h
      · linarith [norm_nonneg t]
    rw [h1, max_self, Real.log_one]
    rcases hkBound5 with rfl | rfl
    · refine intercepts_eq_of_eventually_eq (size2 (w (y - algebraMap (PadicAlgCl p) F t))) (secondaryOrder (w (y -
        algebraMap (PadicAlgCl p) F t))) 0 0 L hL N (fun n hn => ?_)
      have hkx : 1 * (L / (n + 1)) < Real.log ‖t‖ := by rw [hb]; linarith [hx n]
      rw [← hN n hn, hsub n (ne_of_lt hkx), max_eq_right hkx.le, hb]; ring
    · refine intercepts_eq_of_eventually_eq (size2 (w (y - algebraMap (PadicAlgCl p) F t))) (secondaryOrder (w (y -
        algebraMap (PadicAlgCl p) F t))) 0 (-1) L hL N (fun n hn => ?_)
      have hkx : Real.log ‖t‖ < -1 * (L / (n + 1)) := by rw [hb]; linarith [hx n]
      rw [← hN n hn, hsub n (ne_of_gt hkx), max_eq_left hkx.le]; ring
  · have h1 : 1 < ‖t‖ := (Real.log_pos_iff htPos.le).mp hb
    rw [max_eq_right h1.le]
    obtain ⟨M, hM⟩ := exists_nat_gt (-L / Real.log ‖t‖)
    refine intercepts_eq_of_eventually_eq (size2 (w (y - algebraMap (PadicAlgCl p) F t))) (secondaryOrder (w (y -
        algebraMap (PadicAlgCl p) F t))) _ 0 L hL (max N M) (fun n hn => ?_)
    have hnN : n ≥ N := le_trans (le_max_left _ _) hn
    have hMBound7 : (M : ℝ) ≤ n := by exact_mod_cast le_trans (le_max_right _ _) hn
    have hlt : -L / (n + 1) < Real.log ‖t‖ := by
      rw [div_lt_iff₀ (by positivity)]
      have h2 : -L / Real.log ‖t‖ < n + 1 := by linarith
      rw [div_lt_iff₀ hb] at h2
      linarith
    have hkx : k * (L / (n + 1)) < Real.log ‖t‖ := by
      have e1 : -L / ((n : ℝ) + 1) = -1 * (L / (n + 1)) := by ring
      rcases hkBound5 with rfl | rfl
      · linarith [hx n]
      · linarith
    rw [← hN n hnN, hsub n (ne_of_lt hkx), max_eq_right hkx.le]; ring

theorem valuation_limit_of_affine_dim {F : Type} [Field F] (v : ℕ → Valuation F Γ) (w : Valuation F Γ)
    (L : ℝ) (hL : L < 0) (hr : ∀ n g, secondaryOrder (v n g) = 0) (g : F) (hg : g ≠ 0) (N : ℕ)
    (hN : ∀ n ≥ N, size2 (v n g) = size2 (w g) + secondaryOrder (w g) * (L / (n + 1))) (hlt : ∀ n, v n g < 1) :
    w g < 1 := by
  have hneg : ∀ n ≥ N, size2 (w g) + secondaryOrder (w g) * (L / (n + 1)) < 0 := by
    intro n hn
    rw [← hN n hn]
    have h0 : v n g ≠ 0 := (Valuation.ne_zero_iff _).mpr hg
    have := (lt_iff_dim_lt_of_order_zero _ _ h0 one_ne_zero (hr n g) valuation_order_one4).mp (hlt n)
    rwa [dim_one] at this
  have hw : w g ≠ 0 := (Valuation.ne_zero_iff _).mpr hg
  apply lt_one_of_dim_order _ hw
  rcases lt_trichotomy (size2 (w g)) 0 with h | h | h
  · exact Or.inl h
  · refine Or.inr ⟨h, ?_⟩
    have h1 := hneg N le_rfl
    rw [h, zero_add] at h1
    have hx : L / ((N : ℝ) + 1) < 0 := div_neg_of_neg_of_pos hL (by positivity)
    have : (0 : ℝ) < secondaryOrder (w g) := by
      by_contra hc
      push Not at hc
      nlinarith
    exact_mod_cast this
  · exfalso
    obtain ⟨M, hM⟩ := exists_nat_gt (|(secondaryOrder (w g) : ℝ) * L| / size2 (w g))
    have h1 := hneg (max N M) (le_max_left _ _)
    have hMAux6 : (M : ℝ) ≤ (max N M : ℕ) := by exact_mod_cast le_max_right N M
    set n : ℕ := max N M
    have hpos : (0 : ℝ) < n + 1 := by positivity
    have h2 : |(secondaryOrder (w g) : ℝ) * L| < size2 (w g) * (n + 1) := by
      rw [div_lt_iff₀ h] at hM; nlinarith
    have h3 : -|(secondaryOrder (w g) : ℝ) * L| ≤ (secondaryOrder (w g) : ℝ) * L := neg_abs_le _
    have h4 : (secondaryOrder (w g) : ℝ) * (L / (n + 1)) = (secondaryOrder (w g) : ℝ) * L / (n + 1) := by ring
    rw [h4] at h1
    have h5 : (secondaryOrder (w g) : ℝ) * L / (n + 1) * (n + 1) = (secondaryOrder (w g) : ℝ) * L := by field_simp
    nlinarith

theorem valuation_eq_of_small_cubic_root {F : Type} [Field F] (v : Valuation F Γ) (η φ : F) (hη : v η < 1)
    (hEta : η ≠ 0) (heq : η = φ + 2 * η ^ 2 - η ^ 3) : v η = v φ := by
  have hφ : φ = η - η ^ 2 * (2 - η) := by linear_combination (-1 : F) * heq
  have h2 : v (2 : F) ≤ 1 := by
    have : (2 : F) = 1 + 1 := by norm_num
    rw [this]
    exact le_trans (v.map_add 1 1) (by simp)
  have hEtaBound19 : v (2 - η) ≤ 1 := v.map_sub_le h2 hη.le
  have hNz2 : v η ≠ 0 := (Valuation.ne_zero_iff v).mpr hEta
  have hOff2 : v (η ^ 2 * (2 - η)) < v η := by
    rw [v.map_mul, v.map_pow]
    calc v η ^ 2 * v (2 - η) ≤ v η ^ 2 * 1 := mul_le_mul' le_rfl hEtaBound19
      _ = v η * v η := by rw [mul_one, sq]
      _ < 1 * v η := mul_lt_mul_of_pos_right hη (zero_lt_iff.mpr hNz2)
      _ = v η := one_mul _
  rw [hφ, Valuation.map_sub_eq_of_lt_left v hOff2]

theorem derivation_of_cubic_root {p : ℕ} [Fact p.Prime] {F : Type} [Field F] [Algebra (PadicAlgCl p) F]
    {D : Derivation (PadicAlgCl p) F F} {z : F} {c : PadicAlgCl p} (H : Hypotheses2 D z c)
    (ρ : PadicAlgCl p) (h : AdmissibleRadius c 0 ρ) : size2 (H.v 0 ρ z) = Real.log ‖ρ‖ := by
  have hg := H.coneMetricMatrix 0 ρ h Polynomial.X
  simp only [Polynomial.aeval_X, Polynomial.support_X, Finset.sup_singleton, Polynomial.coeff_X_one,
    map_zero, sub_zero, map_one] at hg
  have hρ : algebraMap (PadicAlgCl p) F ρ ≠ 0 := by simpa using h.2.1
  have h0 : H.v 0 ρ (algebraMap (PadicAlgCl p) F ρ) ≠ 0 := (Valuation.ne_zero_iff _).mpr hρ
  rw [Valuation.map_div, div_eq_one_iff_eq h0] at hg
  rw [hg, H.norm]

theorem cubic_root_dim_estimate {p : ℕ} [Fact p.Prime] {F : Type} [Field F] [Algebra (PadicAlgCl p) F]
    (v : Valuation F Γ) (hr : ∀ g, secondaryOrder (v g) = 0)
    (hk : ∀ t, size2 (v (algebraMap (PadicAlgCl p) F t)) = Real.log ‖t‖)
    (zp η' s ζ : F) (c ρ : PadicAlgCl p) (hFAux6 : size2 (v zp) = Real.log ‖ρ‖) (hRhoIneq : ‖ρ‖ < 1)
    (hRhoPos : ρ ≠ 0) (hc : c ≠ 0) (hη : v η' < 1) (hEta : η' ≠ 0)
    (heq : η' = algebraMap (PadicAlgCl p) F c / zp * (1 + zp) ^ 2 + 2 * η' ^ 2 - η' ^ 3)
    (hs : s * η' * (1 + zp) = 1 - η') (hζ : ζ * (1 + zp) = zp * (1 - η')) :
    size2 (v s) = Real.log ‖ρ‖ - Real.log ‖c‖ ∧ v ζ < 1 := by
  have hRhoPos2 : 0 < ‖ρ‖ := norm_pos_iff.mpr hRhoPos
  have hLogAux15 : Real.log ‖ρ‖ < 0 := Real.log_neg hRhoPos2 hRhoIneq
  have hzp : zp ≠ 0 := by
    rintro rfl
    rw [Valuation.map_zero] at hFAux6
    have : size2 (0 : Γ) = 0 := by simp [size2]
    linarith
  have hzAux2 : v zp ≠ 0 := (Valuation.ne_zero_iff v).mpr hzp
  have hzpSmall : v zp < 1 := (lt_iff_dim_lt_of_order_zero _ _ hzAux2 one_ne_zero (hr _)
      valuation_order_one4).mpr
    (by rw [hFAux6, dim_one]; exact hLogAux15)
  have hOneAddZp : v (1 + zp) = 1 := v.map_one_add_of_lt hzpSmall
  have hOneAux5 : v (1 - η') = 1 := by
    rw [sub_eq_add_neg]; exact v.map_one_add_of_lt (by rwa [Valuation.map_neg])
  have hRoot5 := valuation_eq_of_small_cubic_root v η' _ hη hEta heq
  have hvc : v (algebraMap (PadicAlgCl p) F c) ≠ 0 := (Valuation.ne_zero_iff v).mpr (by simpa using
      hc)
  have hSmallAux3 : size2 (v η') = Real.log ‖c‖ - Real.log ‖ρ‖ := by
    rw [hRoot5, Valuation.map_mul, Valuation.map_div, Valuation.map_pow, hOneAddZp, one_pow, mul_one,
      div_eq_mul_inv, dim_mul _ _ hvc (inv_ne_zero hzAux2), dim_inv2, hk,
          hFAux6]
    ring
  have hs' : v s * v η' = 1 := by
    have := congrArg v hs
    rwa [Valuation.map_mul, Valuation.map_mul, hOneAddZp, hOneAux5, mul_one] at this
  have hvs : v s ≠ 0 := by intro h0; rw [h0, zero_mul] at hs'; exact zero_ne_one hs'
  have hEtaValNe : v η' ≠ 0 := (Valuation.ne_zero_iff v).mpr hEta
  have hsum := congrArg size2 hs'
  rw [dim_mul _ _ hvs hEtaValNe, dim_one, hSmallAux3] at hsum
  refine ⟨by linarith, ?_⟩
  have := congrArg v hζ
  rw [Valuation.map_mul, Valuation.map_mul, hOneAddZp, hOneAux5, mul_one, mul_one] at this
  rw [this]; exact hzpSmall

theorem cubic_root_valuation_limit {p : ℕ} [Fact p.Prime] {F : Type} [Field F] [Algebra (PadicAlgCl p) F]
    (v : ℕ → Valuation F Γ) (w : Valuation F Γ) (L : ℝ) (hL : L < 0)
    (hk : ∀ n t, size2 (v n (algebraMap (PadicAlgCl p) F t)) = Real.log ‖t‖)
    (hW : ∀ g, g ≠ 0 → ∃ N : ℕ, ∀ n ≥ N, size2 (v n g) = size2 (w g) + secondaryOrder (w g) * (L / (n + 1))) :
    ∀ t, size2 (w (algebraMap (PadicAlgCl p) F t)) = Real.log ‖t‖ := by
  intro t
  by_cases ht : t = 0
  · subst ht; simp [size2]
  obtain ⟨N, hN⟩ := hW (algebraMap (PadicAlgCl p) F t) (by simpa using ht)
  exact intercepts_eq_of_eventually_eq (size2 (w (algebraMap (PadicAlgCl p) F t)))
    (secondaryOrder (w (algebraMap (PadicAlgCl p) F t))) _ 0 L hL N (fun n hn => by rw [← hN n hn, hk]; ring)

theorem cubic_root_valuation_relation {p : ℕ} [Fact p.Prime] {F : Type} [Field F] [Algebra (PadicAlgCl p) F]
    (w : Valuation F Γ) (s η : F) (c : PadicAlgCl p) (hc : c ≠ 0)
    (hC : ∀ t, size2 (w (algebraMap (PadicAlgCl p) F t)) = Real.log ‖t‖)
    (hS : ∀ t, size2 (w (s - algebraMap (PadicAlgCl p) F t)) = Real.log (max 1 ‖t‖))
    (hNonzero : ∀ t, s - algebraMap (PadicAlgCl p) F t ≠ 0) (hη : w η < 1) (hEta : η ≠ 0)
    (heq : η = algebraMap (PadicAlgCl p) F c / s * (1 + s) ^ 2 + 2 * η ^ 2 - η ^ 3) :
    size2 (w η) = Real.log ‖c‖ := by
  have hRoot5 := valuation_eq_of_small_cubic_root w η _ hη hEta heq
  have hs0 : s ≠ 0 := by simpa using hNonzero 0
  have h1s : 1 + s = s - algebraMap (PadicAlgCl p) F (-1) := by simp; ring
  have hOneAddSNe : 1 + s ≠ 0 := by rw [h1s]; exact hNonzero _
  have hls : size2 (w s) = 0 := by simpa using hS 0
  have hOneAddSDim : size2 (w (1 + s)) = 0 := by rw [h1s, hS]; simp
  have hvc : w (algebraMap (PadicAlgCl p) F c) ≠ 0 := (Valuation.ne_zero_iff w).mpr (by simpa using
      hc)
  have hws : w s ≠ 0 := (Valuation.ne_zero_iff w).mpr hs0
  have hOneAddVal : w (1 + s) ≠ 0 := (Valuation.ne_zero_iff w).mpr hOneAddSNe
  rw [hRoot5, Valuation.map_mul, Valuation.map_div, Valuation.map_pow, div_eq_mul_inv,
    dim_mul _ _ (mul_ne_zero hvc (inv_ne_zero hws)) (pow_ne_zero _ hOneAddVal),
    dim_mul _ _ hvc (inv_ne_zero hws), dim_inv2,
    dim_pow2 _ hOneAddVal, hC, hls, hOneAddSDim]
  ring

theorem max_one_norm_sub_unit {p : ℕ} [Fact p.Prime] (t a : PadicAlgCl p) (ha : ‖a‖ = 1) :
    max 1 ‖t - a‖ = max 1 ‖t‖ := by
  apply le_antisymm
  · apply max_le (le_max_left _ _)
    calc ‖t - a‖ = ‖t + (-a)‖ := by rw [sub_eq_add_neg]
      _ ≤ max ‖t‖ ‖-a‖ := IsUltrametricDist.norm_add_le_max _ _
      _ = max 1 ‖t‖ := by rw [norm_neg, ha, max_comm]
  · apply max_le (le_max_left _ _)
    calc ‖t‖ = ‖(t - a) + a‖ := by ring_nf
      _ ≤ max ‖t - a‖ ‖a‖ := IsUltrametricDist.norm_add_le_max _ _
      _ = max 1 ‖t - a‖ := by rw [ha, max_comm]

theorem ratio_cubic_identity {p : ℕ} [Fact p.Prime] {F : Type} [Field F] [Algebra (PadicAlgCl p) F]
    (X Y Z : F) (α : PadicAlgCl p) (hX : X ≠ 0) (hY : Y ≠ 0) (ha : algebraMap (PadicAlgCl p) F α ≠
        0)
    (hsum : X + Y + Z = algebraMap (PadicAlgCl p) F α) :
    X / Y * (Y / algebraMap (PadicAlgCl p) F α) * (1 + Z / X) = 1 - Y / algebraMap (PadicAlgCl p) F
        α := by
  field_simp
  linear_combination hsum

theorem scaled_ratio_cubic_identity {p : ℕ} [Fact p.Prime] {F : Type} [Field F] [Algebra (PadicAlgCl p) F]
    (X Y Z : F) (α : PadicAlgCl p) (hX : X ≠ 0) (ha : algebraMap (PadicAlgCl p) F α ≠ 0)
    (hsum : X + Y + Z = algebraMap (PadicAlgCl p) F α) :
    Z / algebraMap (PadicAlgCl p) F α * (1 + Z / X) = Z / X * (1 - Y / algebraMap (PadicAlgCl p) F
        α) := by
  field_simp
  linear_combination Z * hsum


theorem dim_one_eq_zero : size2 (1 : Γ) = 0 :=
  show size2 ((Multiplicative.ofAdd (toLex ((0 : ℝ), (0 : ℤ))) : Multiplicative (ℝ ×ₗ ℤ)) : Γ) = 0 from
    dim_of_lex 0 0

theorem order_one_eq_zero2 : secondaryOrder (1 : Γ) = 0 := by
  have h := valuation_order_of_lex 0 0
  rw [neg_zero] at h
  exact h

theorem valuation_le_one_of_dim_nonpos {F : Type} [Field F] (ω : Valuation F Γ)
    (hr : ∀ g, secondaryOrder (ω g) = 0) (x : F) (h : size2 (ω x) ≤ 0) : ω x ≤ 1 := by
  by_cases hx : x = 0
  · simp [hx]
  by_contra hc
  rw [not_le] at hc
  have h' := (lt_iff_dim_lt_of_order_zero 1 (ω x) one_ne_zero ((Valuation.ne_zero_iff ω).mpr hx)
    order_one_eq_zero2 (hr x)).mp hc
  rw [dim_one_eq_zero] at h'
  linarith

theorem valuation_lt_one_of_dim_neg {F : Type} [Field F] (ω : Valuation F Γ)
    (hr : ∀ g, secondaryOrder (ω g) = 0) (x : F) (h : size2 (ω x) < 0) : ω x < 1 := by
  by_cases hx : x = 0
  · simp [hx]
  exact (lt_iff_dim_lt_of_order_zero (ω x) 1 ((Valuation.ne_zero_iff ω).mpr hx) one_ne_zero (hr x)
    order_one_eq_zero2).mpr (by rw [dim_one_eq_zero]; exact h)

theorem valuations_eq_of_dim_eq {F : Type} [Field F] (omega_inl omega_inr_inl : Valuation F Γ)
    (hr1 : ∀ g, secondaryOrder (omega_inl g) = 0) (hR5 : ∀ g, secondaryOrder (omega_inr_inl g) = 0) (x : F)
    (h : size2 (omega_inl x) = size2 (omega_inr_inl x)) : omega_inl x = omega_inr_inl x := by
  by_cases hx : x = 0
  · simp [hx]
  exact eq_of_dim_eq_of_order_zero _ _ ((Valuation.ne_zero_iff _).mpr hx)
    ((Valuation.ne_zero_iff _).mpr hx) (hr1 x) (hR5 x) h

theorem valuation_agreement_on_base {p : ℕ} [Fact p.Prime] {F : Type} [Field F]
    [Algebra (PadicAlgCl p) F] (s : F) (omega_inl omega_inr_inl : Valuation F Γ)
    (hk : ∀ t, omega_inl (algebraMap (PadicAlgCl p) F t) = omega_inr_inl (algebraMap (PadicAlgCl p) F t))
    (hs : ∀ t, omega_inl (s - algebraMap (PadicAlgCl p) F t) = omega_inr_inl (s - algebraMap (PadicAlgCl p) F t))
    (P : Polynomial (PadicAlgCl p)) : omega_inl (Polynomial.aeval s P) = omega_inr_inl (Polynomial.aeval s P) := by
  rw [(IsAlgClosed.splits P).eq_prod_roots]
  simp only [map_mul, map_multiset_prod, Multiset.map_map, Function.comp_def, map_sub,
    Polynomial.aeval_X, Polynomial.aeval_C, hk, hs]

theorem valuation_agreement_on_adjoin {p : ℕ} [Fact p.Prime] {F : Type} [Field F]
    [Algebra (PadicAlgCl p) F] (s : F) (omega_inl omega_inr_inl : Valuation F Γ)
    (hk : ∀ t, omega_inl (algebraMap (PadicAlgCl p) F t) = omega_inr_inl (algebraMap (PadicAlgCl p) F t))
    (hs : ∀ t, omega_inl (s - algebraMap (PadicAlgCl p) F t) = omega_inr_inl (s - algebraMap (PadicAlgCl p) F t))
    (g : F) (hg : g ∈ IntermediateField.adjoin (PadicAlgCl p) {s}) : omega_inl g = omega_inr_inl g := by
  obtain ⟨r, q, rfl⟩ := (IntermediateField.mem_adjoin_simple_iff (PadicAlgCl p) g).mp hg
  rw [Valuation.map_div, Valuation.map_div, valuation_agreement_on_base s omega_inl omega_inr_inl hk hs r,
    valuation_agreement_on_base s omega_inl omega_inr_inl hk hs q]

def cubicIterate {F : Type} [Field F] (a : F) : ℕ → F
  | 0 => 0
  | n + 1 => a + 2 * cubicIterate a n ^ 2 - cubicIterate a n ^ 3

theorem cubic_iterate_mem {K F : Type} [Field K] [Field F] [Algebra K F]
    (S : IntermediateField K F) (a : F) (ha : a ∈ S) (n : ℕ) : cubicIterate a n ∈ S := by
  induction n with
  | zero => exact zero_mem S
  | succ n ih =>
    have h2 : (2 : F) ∈ S := by
      have h := add_mem (one_mem S) (one_mem S)
      rwa [one_add_one_eq_two] at h
    exact sub_mem (add_mem ha (mul_mem h2 (pow_mem ih 2))) (pow_mem ih 3)

theorem pow_succ_le_self_of_le_one (θ : Γ) (h : θ ≤ 1) (k : ℕ) : θ ^ (k + 1) ≤ θ := by
  rw [pow_succ]
  calc θ ^ k * θ ≤ 1 * θ := mul_le_mul' (pow_le_one' h k) le_rfl
    _ = θ := one_mul θ

theorem valuation_pow_sub_pow_le {F : Type} [Field F] (ω : Valuation F Γ) (a b : F) (δ : Γ)
    (ha : ω a ≤ 1) (hb : ω b ≤ 1) (hab : ω (a - b) ≤ δ) (k : ℕ) : ω (a ^ k - b ^ k) ≤ δ := by
  induction k with
  | zero => simp
  | succ k ih =>
    have e : a ^ (k + 1) - b ^ (k + 1) = a * (a ^ k - b ^ k) + b ^ k * (a - b) := by ring
    rw [e]
    apply ω.map_add_le
    · rw [ω.map_mul]
      calc ω a * ω (a ^ k - b ^ k) ≤ 1 * δ := mul_le_mul' ha ih
        _ = δ := one_mul δ
    · rw [ω.map_mul, ω.map_pow]
      calc ω b ^ k * ω (a - b) ≤ 1 * δ := mul_le_mul' (pow_le_one' hb k) hab
        _ = δ := one_mul δ

theorem valuation_prod_pow_sub_le {F ι' : Type} [Field F] (ω : Valuation F Γ) (x y : ι' → F)
    (d : ι' → ℕ) (δ : Γ) (hx : ∀ i, ω (x i) ≤ 1) (hy : ∀ i, ω (y i) ≤ 1)
    (hxy : ∀ i, ω (x i - y i) ≤ δ) (S : Finset ι') :
    ω (∏ i ∈ S, x i ^ d i - ∏ i ∈ S, y i ^ d i) ≤ δ := by
  induction S using Finset.induction_on with
  | empty => simp
  | @insert j S hj ih =>
    rw [Finset.prod_insert hj, Finset.prod_insert hj]
    have e : x j ^ d j * ∏ i ∈ S, x i ^ d i - y j ^ d j * ∏ i ∈ S, y i ^ d i =
        x j ^ d j * (∏ i ∈ S, x i ^ d i - ∏ i ∈ S, y i ^ d i) +
          (x j ^ d j - y j ^ d j) * ∏ i ∈ S, y i ^ d i := by ring
    rw [e]
    apply ω.map_add_le
    · rw [ω.map_mul, ω.map_pow]
      calc ω (x j) ^ d j * ω (∏ i ∈ S, x i ^ d i - ∏ i ∈ S, y i ^ d i) ≤ 1 * δ :=
          mul_le_mul' (pow_le_one' (hx j) _) ih
        _ = δ := one_mul δ
    · rw [ω.map_mul, map_prod]
      calc ω (x j ^ d j - y j ^ d j) * ∏ i ∈ S, ω (y i ^ d i) ≤ δ * 1 :=
          mul_le_mul' (valuation_pow_sub_pow_le ω _ _ δ (hx j) (hy j) (hxy j) _)
            (Finset.prod_le_one' fun i _ => by rw [ω.map_pow]; exact pow_le_one' (hy i) _)
        _ = δ := mul_one δ

theorem valuation_aeval_sub_le2 {p : ℕ} [Fact p.Prime] {F : Type} [Field F]
    [Algebra (PadicAlgCl p) F] (ω : Valuation F Γ)
    (hk : ∀ t : PadicAlgCl p, ‖t‖ ≤ 1 → ω (algebraMap (PadicAlgCl p) F t) ≤ 1)
    (A : MvPolynomial (Fin 3) (PadicAlgCl p)) (hA : ∀ m, ‖A.coeff m‖ ≤ 1) (x y : Fin 3 → F)
    (δ : Γ) (hx : ∀ i, ω (x i) ≤ 1) (hy : ∀ i, ω (y i) ≤ 1) (hxy : ∀ i, ω (x i - y i) ≤ δ) :
    ω (MvPolynomial.aeval x A - MvPolynomial.aeval y A) ≤ δ := by
  rw [MvPolynomial.aeval_def, MvPolynomial.aeval_def, MvPolynomial.eval₂_eq',
    MvPolynomial.eval₂_eq', ← Finset.sum_sub_distrib]
  apply ω.map_sum_le
  intro m _
  rw [← mul_sub, ω.map_mul]
  calc _ ≤ 1 * δ := mul_le_mul' (hk _ (hA m))
        (valuation_prod_pow_sub_le ω x y (fun i => m i) δ hx hy hxy _)
    _ = δ := one_mul δ

theorem aeval_mem_intermediate_field3 {K F : Type} [Field K] [Field F] [Algebra K F]
    (S : IntermediateField K F) (A : MvPolynomial (Fin 3) K) (y : Fin 3 → F)
    (hy : ∀ i, y i ∈ S) : MvPolynomial.aeval y A ∈ S := by
  induction A using MvPolynomial.induction_on
  next a =>
    rw [MvPolynomial.aeval_C]
    exact S.algebraMap_mem a
  next f g hf hg =>
    rw [map_add]
    exact add_mem hf hg
  next f i hf =>
    rw [map_mul, MvPolynomial.aeval_X]
    exact mul_mem hf (hy i)

theorem valuation_cubic_iterate_error {F : Type} [Field F] (ω : Valuation F Γ) (a η : F)
    (hRoot5 : η = a + 2 * η ^ 2 - η ^ 3) (hη : ω η ≤ 1) (n : ℕ) :
    ω (cubicIterate a n) ≤ ω η ∧ ω (η - cubicIterate a n) ≤ ω η ^ (n + 1) := by
  have h2 : ω 2 ≤ 1 := by
    have h := ω.map_add 1 1
    rwa [one_add_one_eq_two, ω.map_one, max_self] at h
  have hsq : ∀ e : F, ω e ≤ ω η → ω (2 * e ^ 2) ≤ ω η := by
    intro e he
    rw [ω.map_mul, ω.map_pow]
    calc ω 2 * ω e ^ 2 ≤ 1 * ω η ^ (1 + 1) := mul_le_mul' h2 (pow_le_pow_left' he 2)
      _ ≤ ω η := by rw [one_mul]; exact pow_succ_le_self_of_le_one _ hη 1
  have hcu : ∀ e : F, ω e ≤ ω η → ω (e ^ 3) ≤ ω η := by
    intro e he
    rw [ω.map_pow]
    exact (pow_le_pow_left' he 3).trans (pow_succ_le_self_of_le_one _ hη 2)
  have ha : ω a ≤ ω η := by
    have e : a = η - 2 * η ^ 2 + η ^ 3 := by linear_combination -hRoot5
    rw [e]
    exact ω.map_add_le (ω.map_sub_le le_rfl (hsq η le_rfl)) (hcu η le_rfl)
  induction n with
  | zero =>
    simp only [cubicIterate, map_zero, sub_zero, zero_add, pow_one]
    exact ⟨zero_le', le_rfl⟩
  | succ n ih =>
    obtain ⟨ih1, ih2⟩ := ih
    set e := cubicIterate a n with he
    have CanMatch : cubicIterate a (n + 1) = a + 2 * e ^ 2 - e ^ 3 := rfl
    rw [CanMatch]
    refine ⟨ω.map_sub_le (ω.map_add_le ha (hsq e ih1)) (hcu e ih1), ?_⟩
    have eq : η - (a + 2 * e ^ 2 - e ^ 3) =
        (η - e) * (2 * (η + e) - (η ^ 2 + η * e + e ^ 2)) := by linear_combination hRoot5
    suffices hb : ω (2 * (η + e) - (η ^ 2 + η * e + e ^ 2)) ≤ ω η by
      rw [eq, ω.map_mul, pow_succ (ω η) (n + 1)]
      exact mul_le_mul' ih2 hb
    have hEtaClosure : ω (η * e) ≤ ω η := by
      rw [ω.map_mul]
      calc ω η * ω e ≤ 1 * ω η := mul_le_mul' hη ih1
        _ = ω η := one_mul _
    have hSqrtNonneg : ∀ f : F, ω f ≤ ω η → ω (f ^ 2) ≤ ω η := by
      intro f hf
      rw [ω.map_pow]
      exact (pow_le_pow_left' hf 2).trans (pow_succ_le_self_of_le_one _ hη 1)
    apply ω.map_sub_le
    · rw [ω.map_mul]
      calc ω 2 * ω (η + e) ≤ 1 * ω η := mul_le_mul' h2 (ω.map_add_le le_rfl ih1)
        _ = ω η := one_mul _
    · exact ω.map_add_le (ω.map_add_le (hSqrtNonneg η le_rfl) hEtaClosure) (hSqrtNonneg e ih1)

theorem exists_pow_valuation_lt {F : Type} [Field F] (ω : Valuation F Γ)
    (hr : ∀ g, secondaryOrder (ω g) = 0) (x z : F) (hx : size2 (ω x) < 0) (hz : z ≠ 0) :
    ∃ N : ℕ, ∀ n, N ≤ n → ω x ^ (n + 1) < ω z := by
  have hzAux : ω z ≠ 0 := (Valuation.ne_zero_iff ω).mpr hz
  by_cases hx0 : x = 0
  · refine ⟨0, fun n _ => ?_⟩
    rw [hx0, ω.map_zero, zero_pow (Nat.succ_ne_zero n)]
    exact zero_lt_iff.mpr hzAux
  have hxz : ω x ≠ 0 := (Valuation.ne_zero_iff ω).mpr hx0
  obtain ⟨N, hN⟩ := exists_nat_gt (size2 (ω z) / size2 (ω x))
  refine ⟨N, fun n hn => ?_⟩
  rw [← ω.map_pow, lt_iff_dim_lt_of_order_zero _ _ ((Valuation.ne_zero_iff ω).mpr (pow_ne_zero _ hx0))
    hzAux (hr _) (hr _), ω.map_pow, dim_pow2 _ hxz]
  have hNatCast : (N : ℝ) ≤ n := by exact_mod_cast hn
  have h1 : size2 (ω z) / size2 (ω x) < ((n + 1 : ℕ) : ℝ) := by push_cast; linarith
  rw [div_lt_iff_of_neg hx] at h1
  linarith

theorem small_cubic_root_approximation {p : ℕ} [Fact p.Prime] {F : Type} [Field F]
    [Algebra (PadicAlgCl p) F] {s η : F} {c : PadicAlgCl p} (hc : ‖c‖ < 1)
    (hVanish : Transcendental (PadicAlgCl p) s) (ω : Valuation F Γ)
    (hr : ∀ g, secondaryOrder (ω g) = 0) (hk : ∀ t, size2 (ω (algebraMap (PadicAlgCl p) F t)) = Real.log ‖t‖)
    (hs : ∀ t, size2 (ω (s - algebraMap (PadicAlgCl p) F t)) = Real.log (max 1 ‖t‖))
    (he : size2 (ω η) < 0) :
    ω s = 1 ∧ (∀ t : PadicAlgCl p, ‖t‖ ≤ 1 → ω (algebraMap (PadicAlgCl p) F t) ≤ 1) ∧
      ω (algebraMap (PadicAlgCl p) F c / s) ≤ 1 ∧ ω η ≤ 1 := by
  have hs0 : s ≠ 0 := by
    rintro rfl
    exact hVanish (isAlgebraic_zero)
  have hAtomCount2 : size2 (ω s) = 0 := by
    have h := hs 0
    simpa using h
  have h1 : ω s = 1 := eq_of_dim_eq_of_order_zero _ _ ((Valuation.ne_zero_iff ω).mpr hs0) one_ne_zero
    (hr s) order_one_eq_zero2 (by rw [hAtomCount2, dim_one_eq_zero])
  have hkBound5 : ∀ t : PadicAlgCl p, ‖t‖ ≤ 1 → ω (algebraMap (PadicAlgCl p) F t) ≤ 1 := fun t ht =>
    valuation_le_one_of_dim_nonpos ω hr _ (by rw [hk]; exact Real.log_nonpos (norm_nonneg _) ht)
  refine ⟨h1, hkBound5, ?_, (valuation_lt_one_of_dim_neg ω hr η he).le⟩
  rw [Valuation.map_div, h1, div_one]
  exact hkBound5 c hc.le

theorem small_cubic_root_valuation_agree {p : ℕ} [Fact p.Prime] {F : Type} [Field F]
    [Algebra (PadicAlgCl p) F] {s η : F} {c : PadicAlgCl p} (hc : ‖c‖ < 1)
    (hVanish : Transcendental (PadicAlgCl p) s)
    (hRoot5 : η = algebraMap (PadicAlgCl p) F c / s * (1 + s) ^ 2 + 2 * η ^ 2 - η ^ 3)
    (ω : Valuation F Γ)
    (hr : ∀ g, secondaryOrder (ω g) = 0) (hk : ∀ t, size2 (ω (algebraMap (PadicAlgCl p) F t)) = Real.log ‖t‖)
    (hs : ∀ t, size2 (ω (s - algebraMap (PadicAlgCl p) F t)) = Real.log (max 1 ‖t‖))
    (he : size2 (ω η) < 0) (M : MvPolynomial (Fin 3) (PadicAlgCl p)) (hM : ∀ m, ‖M.coeff m‖ ≤ 1)
    (N : ℕ) :
    ω (MvPolynomial.aeval ![s, algebraMap (PadicAlgCl p) F c / s, η] M -
      MvPolynomial.aeval ![s, algebraMap (PadicAlgCl p) F c / s,
        cubicIterate (algebraMap (PadicAlgCl p) F c / s * (1 + s) ^ 2) N] M) ≤
      ω η ^ (N + 1) := by
  obtain ⟨h1, hkBound5, hcs, hη⟩ := small_cubic_root_approximation hc hVanish ω hr hk hs he
  obtain ⟨hIterLe, hOmegaSpec4⟩ := valuation_cubic_iterate_error ω _ η hRoot5 hη N
  apply valuation_aeval_sub_le2 ω hkBound5 M hM
  · intro i
    fin_cases i
    · simp [h1]
    · simpa using hcs
    · simpa using hη
  · intro i
    fin_cases i
    · simp [h1]
    · simpa using hcs
    · simpa using hIterLe.trans hη
  · intro i
    fin_cases i
    · simp
    · simp
    · simpa using hOmegaSpec4

theorem small_cubic_root_extension_unique {p : ℕ} [Fact p.Prime] {F : Type} [Field F] [Algebra (PadicAlgCl p) F]
    {s η : F} {c : PadicAlgCl p} (hc : ‖c‖ < 1) (hVanish : Transcendental (PadicAlgCl p) s)
    (hRoot5 : η = algebraMap (PadicAlgCl p) F c / s * (1 + s) ^ 2 + 2 * η ^ 2 - η ^ 3)
    (hRepBound2 : HasCoprimeRationalUnitFactorization s c η) (omega_inl omega_inr_inl : Valuation F Γ)
    (hr1 : ∀ g, secondaryOrder (omega_inl g) = 0) (hkBound5 : ∀ t, size2 (omega_inl (algebraMap (PadicAlgCl p) F t)) = Real.log ‖t‖)
    (hs1 : ∀ t, size2 (omega_inl (s - algebraMap (PadicAlgCl p) F t)) = Real.log (max 1 ‖t‖))
    (he1 : size2 (omega_inl η) < 0)
    (hR5 : ∀ g, secondaryOrder (omega_inr_inl g) = 0) (hkBound6 : ∀ t, size2 (omega_inr_inl (algebraMap
        (PadicAlgCl p) F t)) = Real.log ‖t‖)
    (hSqrtLe4 : ∀ t, size2 (omega_inr_inl (s - algebraMap (PadicAlgCl p) F t)) = Real.log (max 1 ‖t‖))
    (hESq : size2 (omega_inr_inl η) < 0) :
    ∀ g, omega_inl g = omega_inr_inl g := by
  intro g
  by_cases hg : g = 0
  · simp [hg]
  have hk : ∀ t, omega_inl (algebraMap (PadicAlgCl p) F t) = omega_inr_inl (algebraMap (PadicAlgCl p) F t) :=
    fun t => valuations_eq_of_dim_eq omega_inl omega_inr_inl hr1 hR5 _ (by rw [hkBound5, hkBound6])
  have hs : ∀ t, omega_inl (s - algebraMap (PadicAlgCl p) F t) = omega_inr_inl (s - algebraMap (PadicAlgCl p) F t) :=
    fun t => valuations_eq_of_dim_eq omega_inl omega_inr_inl hr1 hR5 _ (by rw [hs1, hSqrtLe4])
  obtain ⟨P, Q, -, hP, hQ, ⟨A, B, hA, hB, -, hAB⟩, -⟩ := hRepBound2 g hg
  have hPs : Polynomial.aeval s P ≠ 0 := fun h => hVanish ⟨P, hP, h⟩
  have hQs : Polynomial.aeval s Q ≠ 0 := fun h => hVanish ⟨Q, hQ, h⟩
  have hNonzero : g * Polynomial.aeval s Q / Polynomial.aeval s P ≠ 0 :=
    div_ne_zero (mul_ne_zero hg hQs) hPs
  set x : Fin 3 → F := ![s, algebraMap (PadicAlgCl p) F c / s, η] with hx
  have hAx : MvPolynomial.aeval x A ≠ 0 := by
    intro h
    rw [h, zero_div] at hAB
    exact hNonzero hAB
  have hBEstimate : MvPolynomial.aeval x B ≠ 0 := by
    intro h
    rw [h, div_zero] at hAB
    exact hNonzero hAB
  have hgEq5 : g = MvPolynomial.aeval x A / MvPolynomial.aeval x B *
      (Polynomial.aeval s P / Polynomial.aeval s Q) := by
    rw [← hAB]
    field_simp
  have hSumAux4 : s ∈ IntermediateField.adjoin (PadicAlgCl p) {s} :=
    IntermediateField.mem_adjoin_simple_self _ s
  have hDivMemAdjoin : algebraMap (PadicAlgCl p) F c / s ∈ IntermediateField.adjoin (PadicAlgCl p) {s} :=
    div_mem (IntermediateField.algebraMap_mem _ c) hSumAux4
  have hSBound3 : algebraMap (PadicAlgCl p) F c / s * (1 + s) ^ 2 ∈
      IntermediateField.adjoin (PadicAlgCl p) {s} :=
    mul_mem hDivMemAdjoin (pow_mem (add_mem (one_mem _) hSumAux4) 2)
  have key : ∀ M : MvPolynomial (Fin 3) (PadicAlgCl p), (∀ m, ‖M.coeff m‖ ≤ 1) →
      MvPolynomial.aeval x M ≠ 0 → omega_inl (MvPolynomial.aeval x M) = omega_inr_inl (MvPolynomial.aeval x M) := by
    intro M hM hMatrixAux
    obtain ⟨hNPos4, hN1⟩ := exists_pow_valuation_lt omega_inl hr1 η _ he1 hMatrixAux
    obtain ⟨N2, hN2⟩ := exists_pow_valuation_lt omega_inr_inl hR5 η _ hESq hMatrixAux
    set y : Fin 3 → F := ![s, algebraMap (PadicAlgCl p) F c / s,
      cubicIterate (algebraMap (PadicAlgCl p) F c / s * (1 + s) ^ 2) (max hNPos4 N2)] with hy
    have hyS : MvPolynomial.aeval y M ∈ IntermediateField.adjoin (PadicAlgCl p) {s} := by
      apply aeval_mem_intermediate_field3
      intro i
      fin_cases i
      · simpa [hy] using hSumAux4
      · simpa [hy] using hDivMemAdjoin
      · simpa [hy] using cubic_iterate_mem _ _ hSBound3 (max hNPos4 N2)
    have c1 := small_cubic_root_valuation_agree hc hVanish hRoot5 omega_inl hr1 hkBound5 hs1 he1 M hM (max hNPos4 N2)
    have c2 := small_cubic_root_valuation_agree hc hVanish hRoot5 omega_inr_inl hR5 hkBound6 hSqrtLe4 hESq M hM (max hNPos4 N2)
    have e1 : omega_inl (MvPolynomial.aeval y M) = omega_inl (MvPolynomial.aeval x M) := by
      rw [← sub_sub_cancel (MvPolynomial.aeval x M) (MvPolynomial.aeval y M)]
      exact omega_inl.map_sub_eq_of_lt_left (lt_of_le_of_lt c1 (hN1 _ (le_max_left _ _)))
    have e2 : omega_inr_inl (MvPolynomial.aeval y M) = omega_inr_inl (MvPolynomial.aeval x M) := by
      rw [← sub_sub_cancel (MvPolynomial.aeval x M) (MvPolynomial.aeval y M)]
      exact omega_inr_inl.map_sub_eq_of_lt_left (lt_of_le_of_lt c2 (hN2 _ (le_max_right _ _)))
    rw [← e1, ← e2]
    exact valuation_agreement_on_adjoin s omega_inl omega_inr_inl hk hs _ hyS
  rw [hgEq5, map_mul, map_mul, Valuation.map_div, Valuation.map_div, Valuation.map_div,
    Valuation.map_div, key A hA hAx, key B hB hBEstimate, valuation_agreement_on_base s omega_inl omega_inr_inl hk hs P,
    valuation_agreement_on_base s omega_inl omega_inr_inl hk hs Q]

theorem growth_lift_valuation_unique {p : ℕ} [Fact p.Prime] {F : Type} [Field F] [Algebra (PadicAlgCl p) F]
    {l : PadicAlgCl p → PadicAlgCl p} {D : Derivation (PadicAlgCl p) F F}
    {α : PadicAlgCl p} {X Y Z zp : F} {grading3 : AdmissibleTransformation l D (X / Y) (α⁻¹ ^ 3)} {gradedLift :
        AdmissibleTransformation l D zp (α⁻¹ ^ 3)}
    {OperatorModel : ∀ q : UnitResidueClass p, AdmissibleTransformation l D (X / Y - algebraMap (PadicAlgCl p) F (rep (p := p) q)) 0}
    {w : Option (Option (UnitResidueClass p)) → Valuation F Γ} (h : CompatibleRayValuationFamily α X Y Z zp
        grading3 gradedLift OperatorModel w) :
    ∀ d g, size2 (w d g) = size2 (projectedUnitValuation w g) := by
  intro d g
  have hB := split_gadget_integral_polynomial h.degree_blockSum_ge h.hundred_le_lam
  have hBMax := split_gadget_integral_polynomial h.hXYZ h.hundred_le_lam
  have hα0 : α ≠ 0 := by rintro rfl; have := h.hundred_le_lam; rw [norm_zero] at this; linarith
  have hXZero : X ≠ 0 := by intro h0; have := h.degree_blockSum_ge.prod; rw [h0] at this; simp at this
  have hYNonneg : Y ≠ 0 := by intro h0; have := h.degree_blockSum_ge.prod; rw [h0] at this; simp at this
  have hZPos : Z ≠ 0 := by intro h0; have := h.degree_blockSum_ge.prod; rw [h0] at this; simp at this
  have hAlphaMapNe : algebraMap (PadicAlgCl p) F α ≠ 0 := by simpa using hα0
  have he0 : α⁻¹ ≠ 0 := inv_ne_zero hα0
  have he1 : ‖α⁻¹‖ < 1 := by rw [norm_inv]; exact inv_lt_one_of_one_lt₀ h.hundred_le_lam
  have hePos : 0 < ‖α⁻¹‖ := norm_pos_iff.mpr he0
  have hL : Real.log ‖α⁻¹‖ < 0 := Real.log_neg hePos he1
  choose π hπ using fun n : ℕ => IsAlgClosed.exists_pow_nat_eq (α⁻¹) (Nat.succ_pos n)
  have hPiAux6 : ∀ n : ℕ, ‖π n‖ ^ (n + 1) = ‖α⁻¹‖ := fun n => by rw [← norm_pow, hπ n]
  have hPiNeZero : ∀ n, π n ≠ 0 := fun n h0 => he0 (by rw [← hπ n, h0, zero_pow (Nat.succ_ne_zero n)])
  have hPiValue : ∀ n, ‖π n‖ < 1 := fun n =>
    (pow_lt_one_iff_of_nonneg (norm_nonneg _) (Nat.succ_ne_zero n)).mp (by rw [hPiAux6 n]; exact he1)
  have hProjEq6 : ∀ n, ‖α⁻¹‖ ≤ ‖π n‖ := fun n => by
    rw [← hPiAux6 n]; exact pow_le_of_le_one (norm_nonneg _) (hPiValue n).le (Nat.succ_ne_zero n)
  have hLogPi : ∀ n : ℕ, Real.log ‖π n‖ = Real.log ‖α⁻¹‖ / (n + 1) := fun n => by
    have := congrArg Real.log (hPiAux6 n)
    rw [Real.log_pow] at this
    rw [← this]; push_cast; field_simp
  have hc3 : ‖α⁻¹ ^ 3‖ < ‖α⁻¹‖ := by
    rw [norm_pow]
    have : ‖α⁻¹‖ ^ 3 < ‖α⁻¹‖ ^ 1 := pow_lt_pow_right_of_lt_one₀ hePos he1 (by norm_num)
    simpa using this
  have hc0 : α⁻¹ ^ 3 ≠ 0 := pow_ne_zero _ he0
  have hPiAdmissible : ∀ n, AdmissibleRadius (α⁻¹ ^ 3) 0 (π n) := fun n =>
    ⟨Or.inr rfl, hPiNeZero n, hPiValue n, by
      rw [norm_zero, max_eq_right (norm_nonneg _)]; exact lt_of_lt_of_le hc3 (hProjEq6 n)⟩
  have hPiAdmissibleZero : ∀ n, AdmissibleRadius (0 : PadicAlgCl p) 0 (π n) := fun n =>
    ⟨Or.inr rfl, hPiNeZero n, hPiValue n, by
      rw [norm_zero, max_eq_right (norm_nonneg _)]; exact norm_pos_iff.mpr (hPiNeZero n)⟩
  have hDivPiAdmissible : ∀ n, AdmissibleRadius (α⁻¹ ^ 3) 0 (α⁻¹ ^ 3 / π n) := fun n => by
    refine ⟨Or.inr rfl, div_ne_zero hc0 (hPiNeZero n), ?_, ?_⟩
    · rw [norm_div, div_lt_one (norm_pos_iff.mpr (hPiNeZero n))]; exact lt_of_lt_of_le hc3 (hProjEq6 n)
    · rw [norm_zero, max_eq_right (norm_nonneg _), norm_div, lt_div_iff₀ (norm_pos_iff.mpr (hPiNeZero n))]
      have := norm_pos_iff.mpr hc0
      nlinarith [hPiValue n]
  have hAInvariant := growth_lift_affine_dim grading3 true (w none) h.optimal_subvariety_chart.1 π _ hL hPiAdmissible
    (fun n => by simpa using hLogPi n)
  have hRenameD := fun q => growth_lift_affine_dim (OperatorModel q) true (w (some (some q))) (h.hWq q).1 π _ hL
    hPiAdmissibleZero (fun n => by simpa using hLogPi n)
  have matrixBlock_conj := growth_lift_affine_dim gradedLift false (w (some none)) h.hWPrev.1 (fun n => α⁻¹ ^ 3 / π n) _
    hL hDivPiAdmissible (fun n => by
      show Real.log ‖α⁻¹ ^ 3 / (α⁻¹ ^ 3 / π n)‖ = _
      rw [div_div_cancel₀ hc0]; exact hLogPi n)
  have hVanish := hB.1.free
  have hNonzero : ∀ t, X / Y - algebraMap (PadicAlgCl p) F t ≠ 0 := by
    intro t h0; apply hVanish; rw [sub_eq_zero.mp h0]; exact isAlgebraic_algebraMap t
  have hEta : Z / algebraMap (PadicAlgCl p) F α ≠ 0 := div_ne_zero hZPos hAlphaMapNe
  have hRoot5 : Z / algebraMap (PadicAlgCl p) F α = algebraMap (PadicAlgCl p) F (α⁻¹ ^ 3) / (X / Y) *
      (1 + X / Y) ^ 2 + 2 * (Z / algebraMap (PadicAlgCl p) F α) ^ 2 -
      (Z / algebraMap (PadicAlgCl p) F α) ^ 3 := by
    have := hB.1.root
    simp only [cubicGadgetPolynomial, map_add, map_sub, map_mul, map_pow, MvPolynomial.aeval_X, map_one, map_ofNat,
      Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_two, Matrix.head_cons,
      Matrix.tail_cons] at this
    rw [map_pow]; exact this
  have key : ∀ d, (∀ t, size2 (w d (algebraMap (PadicAlgCl p) F t)) = Real.log ‖t‖) ∧
      (∀ t, size2 (w d (X / Y - algebraMap (PadicAlgCl p) F t)) = Real.log (max 1 ‖t‖)) ∧
      w d (Z / algebraMap (PadicAlgCl p) F α) < 1 := by
    rintro (_ | _ | q)
    · refine ⟨cubic_root_valuation_limit (fun n => grading3.v 0 (π n)) _ _ hL (fun n t => grading3.norm 0 (π n)
        t) hAInvariant,
        valuation_limit_on_constants (fun n => grading3.v 0 (π n)) _ _ hL (fun n g => grading3.real 0 (π n) g)
          (fun n t => grading3.norm 0 (π n) t) (X / Y) 1 (Or.inl rfl)
          (fun n => by rw [one_mul]; exact (derivation_of_cubic_root grading3.toHypotheses2 (π n) (hPiAdmissible n)).trans
                         (hLogPi n))
          hNonzero hAInvariant, ?_⟩
      obtain ⟨N, hN⟩ := hAInvariant _ hEta
      exact valuation_limit_of_affine_dim (fun n => grading3.v 0 (π n)) _ _ hL (fun n g => grading3.real 0 (π n) g) _
        hEta N hN (fun n => h.hAF2.small 0 (π n) (hPiAdmissible n))
    · have hBAux4 := hBMax.1.root
      simp only [cubicGadgetPolynomial, map_add, map_sub, map_mul, map_pow, MvPolynomial.aeval_X, map_one,
          map_ofNat,
        Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_two, Matrix.head_cons,
        Matrix.tail_cons] at hBAux4
      rw [← h.map_algebraic_zpow, ← map_pow] at hBAux4
      have hY' : Y / algebraMap (PadicAlgCl p) F α ≠ 0 := div_ne_zero hYNonneg hAlphaMapNe
      have hsum := h.degree_blockSum_ge.sum
      have hs : X / Y * (Y / algebraMap (PadicAlgCl p) F α) * (1 + zp) =
          1 - Y / algebraMap (PadicAlgCl p) F α := by
        rw [h.map_algebraic_zpow]; exact ratio_cubic_identity X Y Z α hXZero hYNonneg hAlphaMapNe hsum
      have hζ : Z / algebraMap (PadicAlgCl p) F α * (1 + zp) =
          zp * (1 - Y / algebraMap (PadicAlgCl p) F α) := by
        rw [h.map_algebraic_zpow]; exact scaled_ratio_cubic_identity X Y Z α hXZero hAlphaMapNe hsum
      have hBounds2 := fun n : ℕ => cubic_root_dim_estimate (gradedLift.v 0 (α⁻¹ ^ 3 / π n)) (gradedLift.real 0 _)
        (gradedLift.norm 0 _) zp _ (X / Y) (Z / algebraMap (PadicAlgCl p) F α) (α⁻¹ ^ 3) (α⁻¹ ^ 3 / π n)
        (derivation_of_cubic_root gradedLift.toHypotheses2 _ (hDivPiAdmissible n)) (hDivPiAdmissible n).2.2.1 (hDivPiAdmissible n).2.1 hc0
        (h.hAFPrev.small 0 _ (hDivPiAdmissible n)) hY' hBAux4 hs hζ
      have hy : ∀ n : ℕ, size2 (gradedLift.v 0 (α⁻¹ ^ 3 / π n) (X / Y)) = -1 * (Real.log ‖α⁻¹‖ / (n + 1))
          := by
        intro n
        rw [(hBounds2 n).1, norm_div, Real.log_div (norm_ne_zero_iff.mpr hc0) (norm_ne_zero_iff.mpr (hPiNeZero
            n)),
          hLogPi]
        ring
      refine ⟨cubic_root_valuation_limit (fun n => gradedLift.v 0 (α⁻¹ ^ 3 / π n)) _ _ hL
        (fun n t => gradedLift.norm 0 _ t) matrixBlock_conj,
        valuation_limit_on_constants (fun n => gradedLift.v 0 (α⁻¹ ^ 3 / π n)) _ _ hL (fun n g => gradedLift.real 0 _
            g)
          (fun n t => gradedLift.norm 0 _ t) (X / Y) (-1) (Or.inr rfl) hy hNonzero matrixBlock_conj, ?_⟩
      obtain ⟨N, hN⟩ := matrixBlock_conj _ hEta
      exact valuation_limit_of_affine_dim (fun n => gradedLift.v 0 (α⁻¹ ^ 3 / π n)) _ _ hL (fun n g => gradedLift.real
          0 _ g) _
        hEta N hN (fun n => (hBounds2 n).2)
    · have hy : ∀ n : ℕ, size2 ((OperatorModel q).v 0 (π n) (X / Y - algebraMap (PadicAlgCl p) F (rep q))) =
          1 * (Real.log ‖α⁻¹‖ / (n + 1)) := fun n => by
        rw [one_mul]; exact (derivation_of_cubic_root (OperatorModel q).toHypotheses2 (π n) (hPiAdmissibleZero n)).trans (hLogPi n)
      have hne' : ∀ t, X / Y - algebraMap (PadicAlgCl p) F (rep q) - algebraMap (PadicAlgCl p) F t
          ≠ 0 := by
        intro t; rw [sub_sub, ← map_add]; exact hNonzero _
      have hS := valuation_limit_on_constants (fun n => (OperatorModel q).v 0 (π n)) _ _ hL
        (fun n g => (OperatorModel q).real 0 (π n) g) (fun n t => (OperatorModel q).norm 0 (π n) t) _ 1 (Or.inl rfl) hy
            hne' (hRenameD q)
      refine ⟨cubic_root_valuation_limit (fun n => (OperatorModel q).v 0 (π n)) _ _ hL (fun n t => (OperatorModel q).norm 0 (π
          n) t)
        (hRenameD q), fun t => ?_, ?_⟩
      · have e1 : X / Y - algebraMap (PadicAlgCl p) F t = X / Y - algebraMap (PadicAlgCl p) F (rep
          q) -
            algebraMap (PadicAlgCl p) F (t - rep q) := by rw [map_sub]; ring
        rw [e1, hS, max_one_norm_sub_unit _ _ (norm_rep q)]
      · obtain ⟨N, hN⟩ := hRenameD q _ hEta
        exact valuation_limit_of_affine_dim (fun n => (OperatorModel q).v 0 (π n)) _ _ hL (fun n g => (OperatorModel q).real 0 (π
            n) g) _
          hEta N hN (fun n => (h.hDF2 q).small 0 (π n) (hPiAdmissibleZero n))
  have hc : ‖α⁻¹ ^ 3‖ < 1 := lt_trans hc3 he1
  have nice : ∀ d, (∀ g, secondaryOrder ((w d).map proj proj_monotone g) = 0) ∧
      (∀ t, size2 ((w d).map proj proj_monotone (algebraMap (PadicAlgCl p) F t)) = Real.log ‖t‖) ∧
      (∀ t, size2 ((w d).map proj proj_monotone (X / Y - algebraMap (PadicAlgCl p) F t)) =
        Real.log (max 1 ‖t‖)) ∧
      size2 ((w d).map proj proj_monotone (Z / algebraMap (PadicAlgCl p) F α)) < 0 := by
    intro d
    obtain ⟨hC, hS, hE⟩ := key d
    refine ⟨fun g => by rw [Valuation.map_apply]; exact order_proj _,
      fun t => by rw [Valuation.map_apply, dim_proj]; exact hC t,
      fun t => by rw [Valuation.map_apply, dim_proj]; exact hS t, ?_⟩
    rw [Valuation.map_apply, dim_proj,
      cubic_root_valuation_relation (w d) _ _ _ hc0 hC hS hNonzero hE hEta hRoot5]
    exact Real.log_neg (norm_pos_iff.mpr hc0) hc
  obtain ⟨a1, a2, a3, hMulLeftLe⟩ := nice d
  obtain ⟨b1, b2, first_index_card_le_two_pow_T, first_construction_cost_le_size⟩ := nice (some (some (unitResidueOne p)))
  have e := congrArg size2 (small_cubic_root_extension_unique hc hVanish hRoot5 h.hRatioBound12 _ _ a1 a2 a3
      hMulLeftLe b1 b2 first_index_card_le_two_pow_T first_construction_cost_le_size g)
  rw [Valuation.map_apply, Valuation.map_apply, dim_proj, dim_proj] at e
  rw [show projectedUnitValuation w g = proj (w (some (some (unitResidueOne p))) g) from rfl, dim_proj]
  exact e

def realValue (r : ℝ) : Γ :=
  ((Multiplicative.ofAdd (toLex (r, (0 : ℤ))) : Multiplicative (ℝ ×ₗ ℤ)) : Γ)

theorem dim_realValue (r : ℝ) : size2 (realValue r) = r := by
  simp [size2, realValue]

theorem realValue_ne_zero (r : ℝ) : realValue r ≠ 0 := WithZero.coe_ne_zero

theorem eq_realValue_of_order_zero {a : Γ} (ha : a ≠ 0) (h : secondaryOrder a = 0) :
    a = realValue (size2 a) := by
  obtain ⟨u, rfl⟩ : ∃ u : Multiplicative (ℝ ×ₗ ℤ), a = u := ⟨_, (WithZero.coe_unzero ha).symm⟩
  simp only [secondaryOrder, size2, WithZero.coe_ne_zero, dite_false, WithZero.unzero_coe, neg_eq_zero] at h ⊢
  unfold realValue
  congr 1
  apply Multiplicative.toAdd.injective
  apply ofLex.injective
  ext
  · simp
  · simp [h]

theorem realValue_le_iff {r s : ℝ} : realValue r ≤ realValue s ↔ r ≤ s := by
  unfold realValue
  rw [WithZero.coe_le_coe, ← Multiplicative.toAdd_le]
  simp only [toAdd_ofAdd, Prod.Lex.le_iff, ofLex_toLex, le_refl, and_true]
  constructor
  · rintro (h | h)
    · exact h.le
    · exact h.le
  · intro h
    rcases h.lt_or_eq with h | h
    · exact Or.inl h
    · exact Or.inr h

theorem realValue_lt_iff {r s : ℝ} : realValue r < realValue s ↔ r < s := by
  rw [lt_iff_not_ge, lt_iff_not_ge, realValue_le_iff]

theorem realValue_zero : realValue 0 = 1 := rfl

theorem proj_eq_realValue_dim {a : Γ} (ha : a ≠ 0) : proj a = realValue (size2 a) := by
  obtain ⟨u, rfl⟩ : ∃ u : Multiplicative (ℝ ×ₗ ℤ), a = u := ⟨_, (WithZero.coe_unzero ha).symm⟩
  simp [proj, projectToRealComponent, size2, realValue]

theorem dim_proj_eq_dim (a : Γ) : size2 (proj a) = size2 a := by
  by_cases ha : a = 0
  · subst ha; simp
  · rw [proj_eq_realValue_dim ha, dim_realValue]

theorem order_proj_eq_zero (a : Γ) : secondaryOrder (proj a) = 0 := by
  by_cases ha : a = 0
  · subst ha; simp [secondaryOrder]
  · rw [proj_eq_realValue_dim ha]; simp [secondaryOrder, realValue]

theorem exists_nonzero_norm_between_one (p : ℕ) [Fact p.Prime] (r : ℝ) (hr : r < 1) :
    ∃ ρ : PadicAlgCl p, ρ ≠ 0 ∧ ‖ρ‖ < 1 ∧ r < ‖ρ‖ := by
  have hpn : (p : PadicAlgCl p) ≠ 0 := Nat.cast_ne_zero.2 (Fact.out : p.Prime).ne_zero
  have hp0 : 0 < ‖(p : PadicAlgCl p)‖ := norm_pos_iff.2 hpn
  have hp1 : ‖(p : PadicAlgCl p)‖ < 1 := by
    have : (p : PadicAlgCl p) = algebraMap ℚ_[p] (PadicAlgCl p) (p : ℚ_[p]) := by simp
    rw [this, PadicAlgCl.norm_extends]
    exact Padic.norm_p_lt_one
  obtain ⟨n, hn⟩ : ∃ n : ℕ, max r 0 ^ n < ‖(p : PadicAlgCl p)‖ :=
    exists_pow_lt_of_lt_one hp0 (max_lt hr one_pos)
  have hnNonneg : n ≠ 0 := by
    rintro rfl
    simp only [pow_zero] at hn
    linarith
  obtain ⟨ρ, hρ⟩ := IsAlgClosed.exists_root (Polynomial.X ^ n - Polynomial.C (p : PadicAlgCl p))
    (by rw [Polynomial.degree_X_pow_sub_C (Nat.pos_of_ne_zero hnNonneg)]; exact_mod_cast hnNonneg)
  have hRhoBound3 : ρ ^ n = p := by simpa [sub_eq_zero] using hρ
  have hnorm : ‖ρ‖ ^ n = ‖(p : PadicAlgCl p)‖ := by rw [← norm_pow, hRhoBound3]
  refine ⟨ρ, ?_, ?_, ?_⟩
  · rintro rfl
    rw [zero_pow hnNonneg] at hRhoBound3
    exact hpn hRhoBound3.symm
  · by_contra h
    push Not at h
    have := one_le_pow₀ (n := n) h
    linarith
  · by_contra h
    push Not at h
    have : ‖ρ‖ ^ n ≤ max r 0 ^ n := pow_le_pow_left₀ (norm_nonneg _) (h.trans (le_max_left _ _)) n
    linarith

theorem admissible_extension_zero_zero {p : ℕ} [Fact p.Prime] {ρ : PadicAlgCl p} (h0 : ρ ≠ 0) (h1 : ‖ρ‖ < 1) :
    AdmissibleRadius (0 : PadicAlgCl p) 0 ρ := by
  refine ⟨Or.inr rfl, h0, h1, ?_⟩
  rw [norm_zero, max_eq_right (norm_nonneg _)]
  exact norm_pos_iff.2 h0

theorem order_zero_valuation_on_constants {p : ℕ} [Fact p.Prime] {F : Type} [Field F] [Algebra (PadicAlgCl p) F]
    {u : Valuation F Γ} (reduction_main2 : ∀ g, secondaryOrder (u g) = 0)
    (hlg : ∀ t : PadicAlgCl p, size2 (u (algebraMap (PadicAlgCl p) F t)) = Real.log ‖t‖)
    {t : PadicAlgCl p} (ht : t ≠ 0) :
    u (algebraMap (PadicAlgCl p) F t) = realValue (Real.log ‖t‖) := by
  rw [← hlg t]
  exact eq_realValue_of_order_zero ((Valuation.ne_zero_iff u).2 ((map_ne_zero _).2 ht)) (reduction_main2 _)

theorem order_zero_valuation_dim_bound {p : ℕ} [Fact p.Prime] {F : Type} [Field F] [Algebra (PadicAlgCl p) F]
    {u : Valuation F Γ} (reduction_main2 : ∀ g, secondaryOrder (u g) = 0)
    (hlg : ∀ t : PadicAlgCl p, size2 (u (algebraMap (PadicAlgCl p) F t)) = Real.log ‖t‖)
    {s t : PadicAlgCl p} (h : ‖s‖ ≤ ‖t‖) :
    u (algebraMap (PadicAlgCl p) F s) ≤ u (algebraMap (PadicAlgCl p) F t) := by
  by_cases hs : s = 0
  · simp [hs]
  have ht : t ≠ 0 := by
    rintro rfl
    rw [norm_zero] at h
    exact hs (norm_le_zero_iff.1 h)
  rw [order_zero_valuation_on_constants reduction_main2 hlg hs, order_zero_valuation_on_constants reduction_main2 hlg ht,
      realValue_le_iff]
  exact Real.log_le_log (norm_pos_iff.2 hs) h

theorem growth_lift_admissible_extension {p : ℕ} [Fact p.Prime] {F : Type} [Field F] [Algebra (PadicAlgCl p) F]
    {l : PadicAlgCl p → PadicAlgCl p} {D : Derivation (PadicAlgCl p) F F} {z : F}
    {H : AdmissibleTransformation l D z 0} {W : Valuation F Γ} (hG : H.Germ true W) {g : F} (hg : g ≠ 0) {B : ℝ}
    (hB : ∀ ρ, AdmissibleRadius (0 : PadicAlgCl p) 0 ρ → size2 (H.v 0 ρ g) ≤ B) : size2 (W g) ≤ B := by
  obtain ⟨r, hr1, hr⟩ := hG.2 g hg
  by_contra hcon
  push Not at hcon
  set k : ℝ := (secondaryOrder (W g) : ℝ)
  set ε : ℝ := (size2 (W g) - B) / (|k| + 1) with hsEq2
  have hkBound5 : 0 < |k| + 1 := by positivity
  have hε : 0 < ε := div_pos (by linarith) hkBound5
  obtain ⟨ρ, hRhoPos, hRhoIneq, hρr⟩ := exists_nonzero_norm_between_one p (max r (Real.exp (-ε)))
    (max_lt hr1 (by rw [Real.exp_lt_one_iff]; linarith))
  have hadm : AdmissibleRadius (0 : PadicAlgCl p) 0 ρ := admissible_extension_zero_zero hRhoPos hRhoIneq
  have he := hr ρ hadm (by simpa using (le_max_left _ _).trans_lt hρr)
  simp only [ite_true] at he
  have hx0 : Real.log ‖ρ‖ < 0 := Real.log_neg (norm_pos_iff.2 hRhoPos) hRhoIneq
  have hx1 : -ε < Real.log ‖ρ‖ :=
    (Real.lt_log_iff_exp_lt (norm_pos_iff.2 hRhoPos)).2 ((le_max_right _ _).trans_lt hρr)
  have hB' := hB ρ hadm
  have hk : -(|k| * ε) ≤ k * Real.log ‖ρ‖ := by
    rcases abs_cases k with ⟨h1, h2⟩ | ⟨h1, h2⟩ <;> nlinarith
  have h3 : |k| * ε < size2 (W g) - B := by
    rw [hsEq2, mul_div_assoc', div_lt_iff₀ hkBound5]
    nlinarith [abs_nonneg k]
  linarith

theorem growth_lift_constant_estimate {p : ℕ} [Fact p.Prime] {F : Type} [Field F] [Algebra (PadicAlgCl p) F]
    {l : PadicAlgCl p → PadicAlgCl p} {D : Derivation (PadicAlgCl p) F F} {z : F}
    {H : AdmissibleTransformation l D z 0} {W : Valuation F Γ} (hG : H.Germ true W) {g : F} (hg : g ≠ 0) {B : ℝ}
    (N : ℕ) (hB : ∀ ρ, AdmissibleRadius (0 : PadicAlgCl p) 0 ρ → B + N * Real.log ‖ρ‖ ≤ size2 (H.v 0 ρ g)) :
    B ≤ size2 (W g) := by
  obtain ⟨r, hr1, hr⟩ := hG.2 g hg
  by_contra hcon
  push Not at hcon
  set k : ℝ := (secondaryOrder (W g) : ℝ)
  set ε : ℝ := (B - size2 (W g)) / (|k - N| + 1) with hsEq2
  have hkBound5 : 0 < |k - N| + 1 := by positivity
  have hε : 0 < ε := div_pos (by linarith) hkBound5
  obtain ⟨ρ, hRhoPos, hRhoIneq, hρr⟩ := exists_nonzero_norm_between_one p (max r (Real.exp (-ε)))
    (max_lt hr1 (by rw [Real.exp_lt_one_iff]; linarith))
  have hadm : AdmissibleRadius (0 : PadicAlgCl p) 0 ρ := admissible_extension_zero_zero hRhoPos hRhoIneq
  have he := hr ρ hadm (by simpa using (le_max_left _ _).trans_lt hρr)
  simp only [ite_true] at he
  have hx0 : Real.log ‖ρ‖ < 0 := Real.log_neg (norm_pos_iff.2 hRhoPos) hRhoIneq
  have hx1 : -ε < Real.log ‖ρ‖ :=
    (Real.lt_log_iff_exp_lt (norm_pos_iff.2 hRhoPos)).2 ((le_max_right _ _).trans_lt hρr)
  have hB' := hB ρ hadm
  have hk : k * Real.log ‖ρ‖ - N * Real.log ‖ρ‖ ≤ |k - N| * ε := by
    rcases abs_cases (k - N) with ⟨h1, h2⟩ | ⟨h1, h2⟩ <;> nlinarith
  have h3 : |k - N| * ε < B - size2 (W g) := by
    rw [hsEq2, mul_div_assoc', div_lt_iff₀ hkBound5]
    nlinarith [abs_nonneg (k - N)]
  linarith

theorem growth_lift_path_estimate {p : ℕ} [Fact p.Prime] {F : Type} [Field F] [Algebra (PadicAlgCl p) F]
    {l : PadicAlgCl p → PadicAlgCl p} {D : Derivation (PadicAlgCl p) F F} {z : F}
    {H : AdmissibleTransformation l D z 0} {W : Valuation F Γ} (hG : H.Germ true W)
    (hc : ∀ t : PadicAlgCl p, secondaryOrder (W (algebraMap (PadicAlgCl p) F t)) = 0) (t : PadicAlgCl p) :
    size2 (W (algebraMap (PadicAlgCl p) F t)) = Real.log ‖t‖ := by
  by_cases ht : t = 0
  · subst ht; simp [size2]
  have hg : algebraMap (PadicAlgCl p) F t ≠ 0 := (map_ne_zero _).2 ht
  obtain ⟨r, hr1, hr⟩ := hG.2 _ hg
  obtain ⟨ρ, hRhoPos, hRhoIneq, hρr⟩ := exists_nonzero_norm_between_one p r hr1
  have he := hr ρ (admissible_extension_zero_zero hRhoPos hRhoIneq) (by simpa using hρr)
  rw [hc t, H.norm 0 ρ t] at he
  simpa using he.symm

theorem growth_lift_path_approximation {p : ℕ} [Fact p.Prime] {F : Type} [Field F] [Algebra (PadicAlgCl p) F]
    {l : PadicAlgCl p → PadicAlgCl p} {D : Derivation (PadicAlgCl p) F F} {z : F}
    {H : AdmissibleTransformation l D z 0} {W : Valuation F Γ} (hG : H.Germ true W)
    (hz : Transcendental (PadicAlgCl p) z) (P : Polynomial (PadicAlgCl p)) (n1 : ℕ)
    (hn1 : n1 ∈ P.support) (hmax : ∀ n ∈ P.support, ‖P.coeff n‖ ≤ ‖P.coeff n1‖) :
    size2 (W (Polynomial.aeval z P)) = Real.log ‖P.coeff n1‖ := by
  have hP : P ≠ 0 := by
    rintro rfl
    simp at hn1
  have hNonzero : Polynomial.aeval z P ≠ 0 := fun h0 => hz ⟨P, hP, h0⟩
  have hc1 : P.coeff n1 ≠ 0 := Polynomial.mem_support_iff.1 hn1
  have hValNe : ∀ ρ, AdmissibleRadius (0 : PadicAlgCl p) 0 ρ →
      H.v 0 ρ z = H.v 0 ρ (algebraMap (PadicAlgCl p) F ρ) := by
    intro ρ hρ
    have h1 := H.coneMetricMatrix 0 ρ hρ Polynomial.X
    simp only [map_zero, sub_zero, Polynomial.aeval_X, Polynomial.support_X, Finset.sup_singleton,
      Polynomial.coeff_X_one, map_one] at h1
    have hRhoBound2 : H.v 0 ρ (algebraMap (PadicAlgCl p) F ρ) ≠ 0 :=
      (Valuation.ne_zero_iff _).2 ((map_ne_zero _).2 hρ.2.1)
    rw [map_div₀, div_eq_one_iff_eq hRhoBound2] at h1
    exact h1
  apply le_antisymm
  · apply growth_lift_admissible_extension hG hNonzero
    intro ρ hρ
    have reduction_main2 := H.real 0 ρ
    have hlg := H.norm 0 ρ
    have hValLeOne4 : H.v 0 ρ z ≤ 1 := by
      rw [hValNe ρ hρ, ← map_one (H.v 0 ρ), ← map_one (algebraMap (PadicAlgCl p) F)]
      exact order_zero_valuation_dim_bound reduction_main2 hlg (by rw [norm_one]; exact hρ.2.2.1.le)
    have hle : H.v 0 ρ (Polynomial.aeval z P) ≤ H.v 0 ρ (algebraMap _ F (P.coeff n1)) := by
      rw [Polynomial.aeval_eq_sum_range]
      apply Valuation.map_sum_le
      intro n _
      rw [Algebra.smul_def, map_mul, map_pow]
      refine (mul_le_of_le_one_right' (pow_le_one' hValLeOne4 n)).trans ?_
      by_cases hn : n ∈ P.support
      · exact order_zero_valuation_dim_bound reduction_main2 hlg (hmax n hn)
      · rw [Polynomial.notMem_support_iff.1 hn, map_zero, map_zero]
        exact zero_le
    rw [eq_realValue_of_order_zero ((Valuation.ne_zero_iff _).2 hNonzero) (reduction_main2 _),
      order_zero_valuation_on_constants reduction_main2 hlg hc1, realValue_le_iff] at hle
    exact hle
  · apply growth_lift_constant_estimate hG hNonzero n1
    intro ρ hρ
    have reduction_main2 := H.real 0 ρ
    have hlg := H.norm 0 ρ
    have hRhoPos : ρ ≠ 0 := hρ.2.1
    have hι : algebraMap (PadicAlgCl p) F ρ ≠ 0 := (map_ne_zero _).2 hRhoPos
    have hcomp : Polynomial.aeval z P = Polynomial.aeval
        ((z - algebraMap (PadicAlgCl p) F 0) / algebraMap (PadicAlgCl p) F ρ)
        (P.comp (Polynomial.C ρ * Polynomial.X)) := by
      rw [Polynomial.aeval_comp]
      simp only [map_mul, Polynomial.aeval_C, Polynomial.aeval_X, map_zero, sub_zero]
      rw [mul_div_cancel₀ _ hι]
    have hg := H.coneMetricMatrix 0 ρ hρ (P.comp (Polynomial.C ρ * Polynomial.X))
    rw [← hcomp] at hg
    have hCoeffBound : (P.comp (Polynomial.C ρ * Polynomial.X)).coeff n1 = P.coeff n1 * ρ ^ n1 :=
      Polynomial.comp_C_mul_X_coeff
    have hmem : n1 ∈ (P.comp (Polynomial.C ρ * Polynomial.X)).support := by
      rw [Polynomial.mem_support_iff, hCoeffBound]
      exact mul_ne_zero hc1 (pow_ne_zero _ hRhoPos)
    have hle := Finset.le_sup (f := fun n =>
      H.v 0 ρ (algebraMap (PadicAlgCl p) F ((P.comp (Polynomial.C ρ * Polynomial.X)).coeff n))) hmem
    rw [← hg] at hle
    simp only [hCoeffBound] at hle
    rw [eq_realValue_of_order_zero ((Valuation.ne_zero_iff _).2 hNonzero) (reduction_main2 (Polynomial.aeval z P)),
      order_zero_valuation_on_constants reduction_main2 hlg (mul_ne_zero hc1 (pow_ne_zero _ hRhoPos)),
      realValue_le_iff] at hle
    rw [norm_mul, norm_pow, Real.log_mul (norm_ne_zero_iff.2 hc1)
      (pow_ne_zero _ (norm_ne_zero_iff.2 hRhoPos)), Real.log_pow] at hle
    exact hle

theorem growth_lift_projected_path {p : ℕ} [Fact p.Prime] {F : Type} [Field F] [Algebra (PadicAlgCl p) F]
    {l : PadicAlgCl p → PadicAlgCl p} {D : Derivation (PadicAlgCl p) F F} {z : F}
    {H : AdmissibleTransformation l D z 0} {W : Valuation F Γ} (hG : H.Germ true W) {η : F} (hη : η ≠ 0)
    {c : PadicAlgCl p} (hc : c ≠ 0)
    (h : ∀ ρ, AdmissibleRadius (0 : PadicAlgCl p) 0 ρ → H.v 0 ρ η ≤ H.v 0 ρ (algebraMap (PadicAlgCl p) F c)) :
    size2 (W η) ≤ Real.log ‖c‖ := by
  apply growth_lift_admissible_extension hG hη
  intro ρ hρ
  have h1 := h ρ hρ
  rw [order_zero_valuation_on_constants (H.real 0 ρ) (H.norm 0 ρ) hc,
    eq_realValue_of_order_zero ((Valuation.ne_zero_iff _).2 hη) (H.real 0 ρ η),
    realValue_le_iff] at h1
  exact h1

theorem path_approximation_of_proj {p : ℕ} {F : Type} [Field F] {u w' : Valuation F Γ} {δ : F → F}
    (hu : IsApproximateDerivation2 p u δ) (h : ∀ g, proj (u g) = w' g) : IsApproximateDerivation2 p w' δ := by
  refine ⟨fun g k => ?_, fun g k => ?_, ?_⟩
  · simp only [← h]
    rw [← proj_monotone.map_max, ← map_mul]
    exact proj_monotone (hu.add g k)
  · simp only [← h]
    rw [← map_mul, ← map_mul]
    exact proj_monotone (hu.mul g k)
  · simp only [← h]
    rw [← map_mul]
    exact proj_monotone hu.prime

theorem order_zero_path_approximation {p : ℕ} [Fact p.Prime] {F : Type} [Field F] [Algebra (PadicAlgCl p) F]
    {u : Valuation F Γ} (reduction_main2 : ∀ g, secondaryOrder (u g) = 0)
    (hlg : ∀ t : PadicAlgCl p, size2 (u (algebraMap (PadicAlgCl p) F t)) = Real.log ‖t‖)
    {z η : F} (hzSpec3 : ∀ (P : Polynomial (PadicAlgCl p)) (n1 : ℕ), n1 ∈ P.support →
      (∀ n ∈ P.support, ‖P.coeff n‖ ≤ ‖P.coeff n1‖) →
      u (Polynomial.aeval z P) = realValue (Real.log ‖P.coeff n1‖))
    (hz : u z ≤ 1) (hη : u η < 1) : ∀ g ∈ compare_of_coordinate_dependence z (0 : PadicAlgCl p) η, u g ≤ 1 := by
  rintro g ⟨A, B, hA, hB, hB0, rfl⟩
  have hc1 : ∀ t : PadicAlgCl p, ‖t‖ ≤ 1 → u (algebraMap (PadicAlgCl p) F t) ≤ 1 := by
    intro t ht
    rw [← map_one u, ← map_one (algebraMap (PadicAlgCl p) F)]
    exact order_zero_valuation_dim_bound reduction_main2 hlg (by rwa [norm_one])
  have he : ∀ m : Fin 3 →₀ ℕ,
      ∏ i, (![z, algebraMap (PadicAlgCl p) F 0 / z, η] : Fin 3 → F) i ^ m i =
        z ^ m 0 * (0 : F) ^ m 1 * η ^ m 2 := by
    intro m
    rw [Fin.prod_univ_three]
    simp only [Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_two, Matrix.head_cons,
      Matrix.tail_cons, map_zero, zero_div]
  have heBound2 : ∀ m : Fin 3 →₀ ℕ, ∏ i, (![z, 0, 0] : Fin 3 → F) i ^ m i =
      z ^ m 0 * (0 : F) ^ m 1 * (0 : F) ^ m 2 := by
    intro m
    rw [Fin.prod_univ_three]
    simp only [Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_two, Matrix.head_cons,
      Matrix.tail_cons]
  have h0 : u ((0 : F) ^ 0) ≤ 1 ∧ ∀ k : ℕ, u ((0 : F) ^ k) ≤ 1 := by
    refine ⟨by simp, fun k => ?_⟩
    rw [map_pow]
    exact pow_le_one' (by rw [map_zero]; exact zero_le) k
  have hA1 : u (MvPolynomial.aeval ![z, algebraMap (PadicAlgCl p) F 0 / z, η] A) ≤ 1 := by
    rw [MvPolynomial.aeval_def, MvPolynomial.eval₂_eq']
    apply Valuation.map_sum_le
    intro m _
    rw [he, map_mul, map_mul, map_mul]
    exact mul_le_one' (hc1 _ (hA m))
      (mul_le_one' (mul_le_one' (by rw [map_pow]; exact pow_le_one' hz _) (h0.2 _))
        (by rw [map_pow]; exact pow_le_one' hη.le _))
  set B' : Polynomial (PadicAlgCl p) :=
    MvPolynomial.aeval (![Polynomial.X, 0, 0] : Fin 3 → Polynomial (PadicAlgCl p)) B with hB'
  have hBAux5 : Polynomial.aeval z B' = MvPolynomial.aeval (![z, 0, 0] : Fin 3 → F) B := by
    rw [hB', MvPolynomial.comp_aeval_apply]
    have hf : (fun i => Polynomial.aeval z
        ((![Polynomial.X, 0, 0] : Fin 3 → Polynomial (PadicAlgCl p)) i)) = ![z, 0, 0] := by
      funext i
      fin_cases i <;> simp
    rw [hf]
  have hBPrimeNonneg : B'.coeff 0 = B.coeff 0 := by
    rw [Polynomial.coeff_zero_eq_eval_zero, ← Polynomial.coe_aeval_eq_eval, hB',
      MvPolynomial.comp_aeval_apply]
    have hZeroAux : (fun i => Polynomial.aeval (0 : PadicAlgCl p)
        ((![Polynomial.X, 0, 0] : Fin 3 → Polynomial (PadicAlgCl p)) i)) = 0 := by
      funext i
      fin_cases i <;> simp
    rw [hZeroAux, MvPolynomial.aeval_zero]
    rfl
  have hMemS0 : 0 ∈ B'.support := by
    rw [Polynomial.mem_support_iff, hBPrimeNonneg]
    exact norm_ne_zero_iff.1 (by rw [hB0]; exact one_ne_zero)
  have hBEval2 : 1 ≤ u (MvPolynomial.aeval (![z, 0, 0] : Fin 3 → F) B) := by
    rw [← hBAux5]
    obtain ⟨n1, hn1, hmax⟩ := Finset.exists_max_image B'.support (fun n => ‖B'.coeff n‖) ⟨0, hMemS0⟩
    rw [hzSpec3 B' n1 hn1 hmax, ← realValue_zero, realValue_le_iff]
    apply Real.log_nonneg
    have := hmax 0 hMemS0
    rw [hBPrimeNonneg, hB0] at this
    exact this
  have hdiff : u (MvPolynomial.aeval ![z, algebraMap (PadicAlgCl p) F 0 / z, η] B -
      MvPolynomial.aeval (![z, 0, 0] : Fin 3 → F) B) < 1 := by
    rw [MvPolynomial.aeval_def, MvPolynomial.aeval_def, MvPolynomial.eval₂_eq',
      MvPolynomial.eval₂_eq', ← Finset.sum_sub_distrib]
    apply Valuation.map_sum_lt _ one_ne_zero
    intro m _
    rw [← mul_sub, he, heBound2]
    have hfac : z ^ m 0 * (0 : F) ^ m 1 * η ^ m 2 - z ^ m 0 * (0 : F) ^ m 1 * (0 : F) ^ m 2 =
        z ^ m 0 * (0 : F) ^ m 1 * (η ^ m 2 - (0 : F) ^ m 2) := by ring
    rw [hfac, map_mul, map_mul, map_mul]
    have hlast : u (η ^ m 2 - (0 : F) ^ m 2) < 1 := by
      by_cases hm : m 2 = 0
      · rw [hm, pow_zero, pow_zero, sub_self, map_zero]
        exact zero_lt_one
      · rw [zero_pow hm, sub_zero, map_pow]
        exact pow_lt_one' hη hm
    have hBoundaryAux2 : u (z ^ m 0) * u ((0 : F) ^ m 1) ≤ 1 :=
      mul_le_one' (by rw [map_pow]; exact pow_le_one' hz _) (h0.2 _)
    have hBounds2 : u (z ^ m 0) * u ((0 : F) ^ m 1) * u (η ^ m 2 - (0 : F) ^ m 2) < 1 :=
      (mul_le_mul' hBoundaryAux2 le_rfl).trans_lt (by rw [one_mul]; exact hlast)
    exact (mul_le_mul' (hc1 _ (hB m)) le_rfl).trans_lt (by rw [one_mul]; exact hBounds2)
  have hBe : 1 ≤ u (MvPolynomial.aeval ![z, algebraMap (PadicAlgCl p) F 0 / z, η] B) := by
    have hsplit : MvPolynomial.aeval ![z, algebraMap (PadicAlgCl p) F 0 / z, η] B =
        MvPolynomial.aeval (![z, 0, 0] : Fin 3 → F) B +
          (MvPolynomial.aeval ![z, algebraMap (PadicAlgCl p) F 0 / z, η] B -
            MvPolynomial.aeval (![z, 0, 0] : Fin 3 → F) B) := by ring
    rw [hsplit, Valuation.map_add_eq_of_lt_left _ (hdiff.trans_le hBEval2)]
    exact hBEval2
  have hBNe2 : MvPolynomial.aeval ![z, algebraMap (PadicAlgCl p) F 0 / z, η] B ≠ 0 := by
    intro hAtZero
    rw [hAtZero, map_zero] at hBe
    exact absurd hBe (not_le.2 zero_lt_one)
  calc u (MvPolynomial.aeval ![z, algebraMap (PadicAlgCl p) F 0 / z, η] A /
        MvPolynomial.aeval ![z, algebraMap (PadicAlgCl p) F 0 / z, η] B)
      ≤ u (MvPolynomial.aeval ![z, algebraMap (PadicAlgCl p) F 0 / z, η] A /
        MvPolynomial.aeval ![z, algebraMap (PadicAlgCl p) F 0 / z, η] B) *
          u (MvPolynomial.aeval ![z, algebraMap (PadicAlgCl p) F 0 / z, η] B) :=
        le_mul_of_one_le_right' hBe
    _ = u (MvPolynomial.aeval ![z, algebraMap (PadicAlgCl p) F 0 / z, η] A) := by
        rw [← map_mul, div_mul_cancel₀ _ hBNe2]
    _ ≤ 1 := hA1


theorem base_indicator_path_approximation {p : ℕ} [Fact p.Prime] {F : Type} [Field F] [Algebra (PadicAlgCl p) F]
    {l : PadicAlgCl p → PadicAlgCl p} {D : Derivation (PadicAlgCl p) F F}
    {α : PadicAlgCl p} {X Y Z zp : F} {grading3 : AdmissibleTransformation l D (X / Y) (α⁻¹ ^ 3)} {gradedLift :
        AdmissibleTransformation l D zp (α⁻¹ ^ 3)}
    {OperatorModel : ∀ q : UnitResidueClass p, AdmissibleTransformation l D (X / Y - algebraMap (PadicAlgCl p) F (rep (p := p) q)) 0}
    {w : Option (Option (UnitResidueClass p)) → Valuation F Γ} (h : CompatibleRayValuationFamily α X Y Z zp
        grading3 gradedLift OperatorModel w) (hU : GaussApproximationComparison) :
    ∀ d, ∃ φ : F, ∀ g, projectedUnitValuation w (growthLiftIndicator grading3 gradedLift OperatorModel d g -
        (OperatorModel (unitResidueOne p)).δ 0 g - φ * D g) ≤
      projectedUnitValuation w (p : F) * projectedUnitValuation w g := by
  intro d
  have hBt := split_gadget_integral_polynomial h.degree_blockSum_ge h.hundred_le_lam
  have hLimit := hBt.2.1 (rep (unitResidueOne p)) (norm_rep _)
  have hDz : D (X / Y - algebraMap (PadicAlgCl p) F (rep (unitResidueOne p))) ≠ 0 := by
    rw [map_sub, Derivation.map_algebraMap, sub_zero]
    exact hBt.2.2
  have hGEstimate2 := growth_lift_projection h
  have hE := growth_lift_valuation_unique h
  have hG := (h.hWq (unitResidueOne p)).1
  have hWNeZero : ∀ g, projectedUnitValuation w g = proj (w (some (some (unitResidueOne p))) g) := fun g => rfl
  have reduction_main2 : ∀ g, secondaryOrder (projectedUnitValuation w g) = 0 := hGEstimate2.2.1
  have hGAux18 := growth_lift_path_estimate hG (hGEstimate2.2.2.2.2 _)
  have hlg : ∀ t : PadicAlgCl p, size2 (projectedUnitValuation w (algebraMap (PadicAlgCl p) F t)) = Real.log ‖t‖ := by
    intro t
    rw [hWNeZero, dim_proj_eq_dim, hGAux18]
  have hz := hLimit.free
  have hMain : ∀ (P : Polynomial (PadicAlgCl p)) (n1 : ℕ), n1 ∈ P.support →
      (∀ n ∈ P.support, ‖P.coeff n‖ ≤ ‖P.coeff n1‖) →
      projectedUnitValuation w (Polynomial.aeval (X / Y - algebraMap (PadicAlgCl p) F (rep (unitResidueOne p))) P) =
        realValue (Real.log ‖P.coeff n1‖) := by
    intro P n1 hn1 hmax
    have hP : P ≠ 0 := by
      rintro rfl
      simp at hn1
    have hNonzero : Polynomial.aeval (X / Y - algebraMap (PadicAlgCl p) F (rep (unitResidueOne p))) P ≠ 0 :=
      fun h0 => hz ⟨P, hP, h0⟩
    rw [eq_realValue_of_order_zero ((Valuation.ne_zero_iff _).2 hNonzero) (reduction_main2 _), hWNeZero, dim_proj_eq_dim,
      growth_lift_path_approximation hG hz P n1 hn1 hmax]
  have hTransport : ∀ P : Polynomial (PadicAlgCl p),
      projectedUnitValuation w (Polynomial.aeval (X / Y - algebraMap (PadicAlgCl p) F (rep (unitResidueOne p))) P) =
        P.support.sup fun n => projectedUnitValuation w (algebraMap (PadicAlgCl p) F (P.coeff n)) := by
    intro P
    by_cases hP : P = 0
    · subst hP
      simp only [map_zero, Polynomial.support_zero, Finset.sup_empty]
      exact le_antisymm zero_le bot_le
    obtain ⟨n1, hn1, hmax⟩ := Finset.exists_max_image P.support (fun n => ‖P.coeff n‖)
      (Polynomial.support_nonempty.2 hP)
    rw [hMain P n1 hn1 hmax]
    have hc1 : P.coeff n1 ≠ 0 := Polynomial.mem_support_iff.1 hn1
    apply le_antisymm
    · rw [← order_zero_valuation_on_constants reduction_main2 hlg hc1]
      exact Finset.le_sup (f := fun n => projectedUnitValuation w (algebraMap (PadicAlgCl p) F (P.coeff n))) hn1
    · apply Finset.sup_le
      intro n hn
      rw [← order_zero_valuation_on_constants reduction_main2 hlg hc1]
      exact order_zero_valuation_dim_bound reduction_main2 hlg (hmax n hn)
  have hLt : projectedUnitValuation w (X / Y - algebraMap (PadicAlgCl p) F (rep (unitResidueOne p))) ≤ 1 := by
    have h1 := hMain Polynomial.X 1 (by rw [Polynomial.support_X]; exact Finset.mem_singleton_self 1)
      (by
        intro n hn
        rw [Polynomial.support_X, Finset.mem_singleton] at hn
        rw [hn])
    rw [Polynomial.aeval_X, Polynomial.coeff_X_one, norm_one, Real.log_one,
      realValue_zero] at h1
    exact h1.le
  have hα0 : α ≠ 0 := by
    rintro rfl
    have := h.hundred_le_lam
    rw [norm_zero] at this
    linarith
  have hProductAux14 := h.degree_blockSum_ge.prod
  have hY : Y ≠ 0 := by
    rintro rfl
    simp at hProductAux14
  have hDataZ : Z ≠ 0 := by
    rintro rfl
    simp at hProductAux14
  have hAlphaMapNe : algebraMap (PadicAlgCl p) F α ≠ 0 := (map_ne_zero _).2 hα0
  have hEta : Z / algebraMap (PadicAlgCl p) F α ≠ 0 := div_ne_zero hDataZ hAlphaMapNe
  have hc0 : α⁻¹ ^ 3 ≠ 0 := pow_ne_zero _ (inv_ne_zero hα0)
  have hAux : X / Y * (Z / algebraMap (PadicAlgCl p) F α) *
      (1 - Z / algebraMap (PadicAlgCl p) F α) ^ 2 =
      algebraMap (PadicAlgCl p) F (α⁻¹ ^ 3) * (1 + X / Y) ^ 2 := by
    have hs := h.degree_blockSum_ge.sum
    have hX : X ≠ 0 := by
      rintro rfl
      simp at hProductAux14
    have hZ' : Z = (X * Y)⁻¹ := eq_inv_of_mul_eq_one_right hProductAux14
    have h1 : 1 - Z / algebraMap (PadicAlgCl p) F α = (X + Y) / algebraMap (PadicAlgCl p) F α := by
      rw [eq_div_iff hAlphaMapNe, sub_mul, div_mul_cancel₀ _ hAlphaMapNe, one_mul]
      linear_combination -hs
    have h2 : 1 + X / Y = (X + Y) / Y := by
      rw [one_add_div hY, add_comm]
    rw [h1, h2, hZ', map_pow, map_inv₀]
    field_simp
  have hWitness : ∀ ρ, AdmissibleRadius (0 : PadicAlgCl p) 0 ρ →
      (OperatorModel (unitResidueOne p)).v 0 ρ (Z / algebraMap (PadicAlgCl p) F α) ≤
        (OperatorModel (unitResidueOne p)).v 0 ρ (algebraMap (PadicAlgCl p) F (α⁻¹ ^ 3)) := by
    intro ρ hρ
    have hOrderCoord := (OperatorModel (unitResidueOne p)).real 0 ρ
    have hNormAux3 := (OperatorModel (unitResidueOne p)).norm 0 ρ
    have hRhoPos : ρ ≠ 0 := hρ.2.1
    have h1 := (OperatorModel (unitResidueOne p)).coneMetricMatrix 0 ρ hρ Polynomial.X
    simp only [map_zero, sub_zero, Polynomial.aeval_X, Polynomial.support_X, Finset.sup_singleton,
      Polynomial.coeff_X_one, map_one] at h1
    have hRhoBound2 : (OperatorModel (unitResidueOne p)).v 0 ρ (algebraMap (PadicAlgCl p) F ρ) ≠ 0 :=
      (Valuation.ne_zero_iff _).2 ((map_ne_zero _).2 hRhoPos)
    rw [map_div₀, div_eq_one_iff_eq hRhoBound2] at h1
    have hz4 : (OperatorModel (unitResidueOne p)).v 0 ρ (X / Y - algebraMap (PadicAlgCl p) F (rep (unitResidueOne p))) < 1 := by
      rw [h1, order_zero_valuation_on_constants hOrderCoord hNormAux3 hRhoPos, ← realValue_zero, realValue_lt_iff]
      exact Real.log_neg (norm_pos_iff.2 hRhoPos) hρ.2.2.1
    have ha0 : rep (unitResidueOne p) ≠ 0 := norm_ne_zero_iff.1 (by rw [norm_rep]; exact one_ne_zero)
    have hA7 : (OperatorModel (unitResidueOne p)).v 0 ρ (algebraMap (PadicAlgCl p) F (rep (unitResidueOne p))) = 1 := by
      rw [order_zero_valuation_on_constants hOrderCoord hNormAux3 ha0, norm_rep, Real.log_one, realValue_zero]
    have hs : (OperatorModel (unitResidueOne p)).v 0 ρ (X / Y) = 1 := by
      have h3 := Valuation.map_add_eq_of_lt_right ((OperatorModel (unitResidueOne p)).v 0 ρ)
        (x := X / Y - algebraMap (PadicAlgCl p) F (rep (unitResidueOne p)))
        (y := algebraMap (PadicAlgCl p) F (rep (unitResidueOne p))) (by rw [hA7]; exact hz4)
      rw [sub_add_cancel, hA7] at h3
      exact h3
    have hValLeOne : (OperatorModel (unitResidueOne p)).v 0 ρ (Z / algebraMap (PadicAlgCl p) F α) < 1 :=
      (h.hDF2 (unitResidueOne p)).small 0 ρ hρ
    have hOneAux5 : (OperatorModel (unitResidueOne p)).v 0 ρ (1 - Z / algebraMap (PadicAlgCl p) F α) = 1 :=
      Valuation.map_one_sub_of_lt _ hValLeOne
    have h1s : (OperatorModel (unitResidueOne p)).v 0 ρ (1 + X / Y) ≤ 1 :=
      (Valuation.map_add _ _ _).trans (max_le (by rw [map_one]) hs.le)
    have hk := congrArg (⇑((OperatorModel (unitResidueOne p)).v 0 ρ)) hAux
    rw [map_mul, map_mul, map_pow, hs, hOneAux5, one_pow, one_mul, mul_one, map_mul, map_pow] at hk
    rw [hk]
    refine (mul_le_of_le_one_right' ?_).trans (le_of_eq ?_)
    · rw [map_pow]
      exact pow_le_one' h1s 2
    · rw [map_pow (algebraMap (PadicAlgCl p) F)]
  have hBaseValLt : projectedUnitValuation w (Z / algebraMap (PadicAlgCl p) F α) < 1 := by
    have hOff2 := growth_lift_projected_path hG hEta hc0 hWitness
    rw [eq_realValue_of_order_zero ((Valuation.ne_zero_iff _).2 hEta) (reduction_main2 _), hWNeZero, dim_proj_eq_dim,
      ← realValue_zero, realValue_lt_iff]
    refine hOff2.trans_lt ?_
    apply Real.log_neg (norm_pos_iff.2 hc0)
    rw [norm_pow, norm_inv]
    exact pow_lt_one₀ (by positivity) (inv_lt_one_of_one_lt₀ h.hundred_le_lam) (by norm_num)
  have hProj : ∀ d' g, proj (w d' g) = projectedUnitValuation w g := by
    intro d' g
    by_cases hg : g = 0
    · subst hg
      simp
    rw [proj_eq_realValue_dim ((Valuation.ne_zero_iff _).2 hg), hE d' g,
      ← eq_realValue_of_order_zero ((Valuation.ne_zero_iff _).2 hg) (reduction_main2 g)]
  have hPathApprox5 : IsApproximateDerivation2 p (projectedUnitValuation w)
      (growthLiftIndicator grading3 gradedLift OperatorModel d) := by
    rcases d with _ | _ | q
    · exact path_approximation_of_proj h.optimal_subvariety_chart.2.1 (hProj none)
    · exact path_approximation_of_proj h.hWPrev.2.1 (hProj (some none))
    · exact path_approximation_of_proj (h.hWq q).2.1 (hProj (some (some q)))
  have hAgree : ∀ t : PadicAlgCl p, (OperatorModel (unitResidueOne p)).δ 0 (algebraMap (PadicAlgCl p) F t) =
      growthLiftIndicator grading3 gradedLift OperatorModel d (algebraMap (PadicAlgCl p) F t) := by
    intro t
    rcases d with _ | _ | q
    · exact ((OperatorModel (unitResidueOne p)).constants5 0 t).trans (grading3.constants5 0 t).symm
    · exact ((OperatorModel (unitResidueOne p)).constants5 0 t).trans (gradedLift.constants5 0 t).symm
    · exact ((OperatorModel (unitResidueOne p)).constants5 0 t).trans ((OperatorModel q).constants5 0 t).symm
  exact hU p F D _ _ _ (projectedUnitValuation w) ((OperatorModel (unitResidueOne p)).δ 0)
      (growthLiftIndicator grading3 gradedLift OperatorModel d) hLimit (h.hRatioSubRepBound (unitResidueOne p)) hDz
    reduction_main2 hlg hTransport (order_zero_path_approximation reduction_main2 hlg hMain hLt hBaseValLt)
        hGEstimate2.2.2.2.1 hPathApprox5 hAgree

theorem le_iff_dim_le_of_order_zero2 (a b : Γ) (ha : a ≠ 0) (hb : b ≠ 0) (optionExtend : secondaryOrder a = 0)
    (hbMem : secondaryOrder b = 0) : a ≤ b ↔ size2 a ≤ size2 b := by
  obtain ⟨x, rfl⟩ := WithZero.ne_zero_iff_exists.mp ha
  obtain ⟨y, rfl⟩ := WithZero.ne_zero_iff_exists.mp hb
  simp only [secondaryOrder, size2, WithZero.coe_ne_zero, dite_false, WithZero.unzero_coe, neg_eq_zero] at optionExtend hbMem ⊢
  rw [WithZero.coe_le_coe, ← Multiplicative.toAdd_le, Prod.Lex.le_iff]
  constructor
  · rintro (h | ⟨h, _⟩)
    · exact h.le
    · exact h.le
  · intro h
    rcases h.lt_or_eq with h | h
    · exact Or.inl h
    · exact Or.inr ⟨h, by rw [optionExtend, hbMem]⟩

theorem lt_iff_dim_lt_of_zero_orders (a b : Γ) (ha : a ≠ 0) (hb : b ≠ 0) (optionExtend : secondaryOrder a = 0)
    (hbMem : secondaryOrder b = 0) : a < b ↔ size2 a < size2 b := by
  rw [← not_le, ← not_le, le_iff_dim_le_of_order_zero2 b a hb ha hbMem optionExtend]

theorem dim_order_one4 : size2 (1 : Γ) = 0 ∧ secondaryOrder (1 : Γ) = 0 := by
  constructor <;> simp [size2, secondaryOrder, ← WithZero.coe_one, WithZero.unzero_coe]

theorem proj_coordinates_and_ne_zero (γ : Γ) (h : γ ≠ 0) :
    size2 (proj γ) = size2 γ ∧ secondaryOrder (proj γ) = 0 ∧ proj γ ≠ 0 := by
  obtain ⟨a, rfl⟩ := WithZero.ne_zero_iff_exists.mp h
  simp [proj, projectToRealComponent, size2, secondaryOrder, WithZero.unzero_coe]

theorem exists_padic_norm_between_one {p : ℕ} [Fact p.Prime] (A : ℝ) (hA : A < 1) :
    ∃ σ : PadicAlgCl p, A < ‖σ‖ ∧ ‖σ‖ < 1 := by
  have hp2 : (2 : ℝ) ≤ p := by exact_mod_cast (Fact.out : p.Prime).two_le
  have hpn : ‖(p : PadicAlgCl p)‖ = 1 / (p : ℝ) := by
    have h := PadicAlgCl.valuation_coe p (p : PadicAlgCl p)
    rw [PadicAlgCl.valuation_p] at h
    rw [← h]
    simp
  have hLowerBound : 0 < ‖(p : PadicAlgCl p)‖ := by rw [hpn]; positivity
  have hLamBound2 : ‖(p : PadicAlgCl p)‖ < 1 := by
    rw [hpn, div_lt_one (by linarith)]
    linarith
  obtain ⟨n, hn⟩ := exists_pow_lt_of_lt_one hLowerBound (max_lt hA one_pos)
  have hnNonneg : n ≠ 0 := by
    rintro rfl
    rw [pow_zero] at hn
    linarith
  obtain ⟨x, hx⟩ := IsAlgClosed.exists_pow_nat_eq (p : PadicAlgCl p) (Nat.pos_of_ne_zero hnNonneg)
  have hxn : ‖x‖ ^ n = ‖(p : PadicAlgCl p)‖ := by rw [← norm_pow, hx]
  refine ⟨x, ?_, ?_⟩
  · by_contra hc
    rw [not_lt] at hc
    have h1 : ‖x‖ ^ n ≤ (max A 0) ^ n :=
      pow_le_pow_left₀ (norm_nonneg x) (hc.trans (le_max_left _ _)) n
    linarith
  · by_contra hc
    rw [not_lt] at hc
    have h1 : (1 : ℝ) ≤ ‖x‖ ^ n := one_le_pow₀ hc
    linarith

theorem base_indicator_dim_bound {p : ℕ} [Fact p.Prime] {F : Type} [Field F]
    [Algebra (PadicAlgCl p) F] {l : PadicAlgCl p → PadicAlgCl p}
    {D : Derivation (PadicAlgCl p) F F} {z : F} (H : AdmissibleTransformation l D z 0) (w : Valuation F Γ)
    (hw : H.Germ true w) (f : F) (hf : f ≠ 0) (ε : ℝ) (hε : 0 < ε) :
    ∃ σ : PadicAlgCl p, AdmissibleRadius 0 0 σ ∧ |size2 (H.v 0 σ f) - size2 (w f)| < ε := by
  obtain ⟨r, hr1, hr⟩ := hw.2 f hf
  set m : ℝ := (secondaryOrder (w f) : ℝ) with hm
  have hδ : 0 < ε / (|m| + 1) := by positivity
  obtain ⟨σ, hAnalytic, hSigmaNe3⟩ := exists_padic_norm_between_one (p := p) (max r (Real.exp (-(ε / (|m| + 1)))))
    (max_lt hr1 (by
      have h5 := Real.exp_lt_exp.mpr (show -(ε / (|m| + 1)) < 0 by linarith)
      simpa using h5))
  have hStrictPos : 0 < ‖σ‖ :=
    lt_of_le_of_lt (Real.exp_pos _).le (lt_of_le_of_lt (le_max_right _ _) hAnalytic)
  have hSigma : σ ≠ 0 := norm_pos_iff.mp hStrictPos
  have hadm : AdmissibleRadius (0 : PadicAlgCl p) 0 σ := ⟨Or.inr rfl, hSigma, hSigmaNe3, by simpa using hStrictPos⟩
  refine ⟨σ, hadm, ?_⟩
  have h1 := hr σ hadm (by simpa using lt_of_le_of_lt (le_max_left _ _) hAnalytic)
  simp only [↓reduceIte] at h1
  rw [h1]
  have hLogNonneg : Real.log ‖σ‖ < 0 := Real.log_neg hStrictPos hSigmaNe3
  have hLogBound2 : -(ε / (|m| + 1)) < Real.log ‖σ‖ := by
    rw [Real.lt_log_iff_exp_lt hStrictPos]
    exact lt_of_le_of_lt (le_max_right _ _) hAnalytic
  have key : |m * Real.log ‖σ‖| < ε := by
    rw [abs_mul, abs_of_neg hLogNonneg]
    have h2 : |m| * -Real.log ‖σ‖ ≤ |m| * (ε / (|m| + 1)) :=
      mul_le_mul_of_nonneg_left (by linarith) (abs_nonneg m)
    have h3 : |m| * (ε / (|m| + 1)) < ε := by
      rw [mul_div_assoc', div_lt_iff₀ (by positivity)]
      nlinarith [abs_nonneg m]
    linarith
  have h4 : size2 (w f) + m * Real.log ‖σ‖ - size2 (w f) = m * Real.log ‖σ‖ := by ring
  rw [h4]
  exact key

theorem base_indicator_order_zero {p : ℕ} [Fact p.Prime] {F : Type} [Field F]
    [Algebra (PadicAlgCl p) F] {l : PadicAlgCl p → PadicAlgCl p}
    {D : Derivation (PadicAlgCl p) F F} {z : F} (H : AdmissibleTransformation l D z 0) (w : Valuation F Γ)
    (hw : H.Germ true w) (f : F) (hf : f ≠ 0) (L : ℝ)
    (hL : ∀ σ, AdmissibleRadius 0 0 σ → size2 (H.v 0 σ f) ≤ L) : size2 (w f) ≤ L := by
  by_contra hc
  rw [not_le] at hc
  obtain ⟨σ, hσ, h1⟩ := base_indicator_dim_bound H w hw f hf (size2 (w f) - L) (by linarith)
  have h2 := hL σ hσ
  rw [abs_lt] at h1
  linarith [h1.1]

theorem base_indicator_valuation_bound {p : ℕ} [Fact p.Prime] {F : Type} [Field F]
    [Algebra (PadicAlgCl p) F] {l : PadicAlgCl p → PadicAlgCl p}
    {D : Derivation (PadicAlgCl p) F F} {z : F} (H : AdmissibleTransformation l D z 0) (w : Valuation F Γ)
    (hw : H.Germ true w) (f : F) (hf : f ≠ 0) (L : ℝ)
    (hL : ∀ σ, AdmissibleRadius 0 0 σ → L ≤ size2 (H.v 0 σ f)) : L ≤ size2 (w f) := by
  by_contra hc
  rw [not_le] at hc
  obtain ⟨σ, hσ, h1⟩ := base_indicator_dim_bound H w hw f hf (L - size2 (w f)) (by linarith)
  have h2 := hL σ hσ
  rw [abs_lt] at h1
  linarith [h1.2]

theorem compare_one_iff_dim_of_order_zero (γ : Γ) (h0 : γ ≠ 0) (ho : secondaryOrder γ = 0) :
    (γ ≤ 1 ↔ size2 γ ≤ 0) ∧ (γ < 1 ↔ size2 γ < 0) ∧ (1 ≤ γ ↔ 0 ≤ size2 γ) := by
  obtain ⟨l1, one_le_I_one⟩ := dim_order_one4
  refine ⟨?_, ?_, ?_⟩
  · rw [le_iff_dim_le_of_order_zero2 γ 1 h0 one_ne_zero ho one_le_I_one, l1]
  · rw [lt_iff_dim_lt_of_zero_orders γ 1 h0 one_ne_zero ho one_le_I_one, l1]
  · rw [le_iff_dim_le_of_order_zero2 1 γ one_ne_zero h0 one_le_I_one ho, l1]

theorem growth_lift_compare_one {p : ℕ} [Fact p.Prime] {F : Type} [Field F]
    [Algebra (PadicAlgCl p) F] {l : PadicAlgCl p → PadicAlgCl p}
    {D : Derivation (PadicAlgCl p) F F} {z : F} (H : AdmissibleTransformation l D z 0) (σ : PadicAlgCl p)
    (hσ : AdmissibleRadius 0 0 σ) : H.v 0 σ z < 1 := by
  have hg := H.coneMetricMatrix 0 σ hσ Polynomial.X
  simp only [Polynomial.aeval_X, map_zero, sub_zero, Polynomial.support_X,
    Finset.sup_singleton, Polynomial.coeff_X_one, map_one] at hg
  have hSigma : algebraMap (PadicAlgCl p) F σ ≠ 0 := (map_ne_zero _).mpr hσ.2.1
  have hNz2 : H.v 0 σ (algebraMap (PadicAlgCl p) F σ) ≠ 0 := (Valuation.ne_zero_iff _).mpr hSigma
  rw [map_div₀, div_eq_one_iff_eq hNz2] at hg
  rw [hg, (compare_one_iff_dim_of_order_zero _ hNz2 (H.real 0 σ _)).2.1, H.norm]
  exact Real.log_neg (norm_pos_iff.mpr hσ.2.1) hσ.2.2.1

theorem valuation_monomial_le_of_factor {F : Type} [Field F] (V : Valuation F Γ) (f : Fin 3 → F) (B : Γ)
    (hf : ∀ i, V (f i) ≤ 1) (j : Fin 3) (hj : V (f j) ≤ B) (m : Fin 3 →₀ ℕ) (hm : m j ≠ 0) :
    V (∏ i, f i ^ m i) ≤ B := by
  rw [map_prod, ← Finset.mul_prod_erase _ _ (Finset.mem_univ j)]
  obtain ⟨k, hk⟩ := Nat.exists_eq_succ_of_ne_zero hm
  calc V (f j ^ m j) * ∏ i ∈ Finset.univ.erase j, V (f i ^ m i) ≤ V (f j) * 1 := by
        apply mul_le_mul'
        · rw [map_pow, hk, pow_succ]
          calc V (f j) ^ k * V (f j) ≤ 1 * V (f j) :=
                mul_le_mul' (pow_le_one' (hf j) k) le_rfl
            _ = V (f j) := one_mul _
        · apply Finset.prod_le_one
          intro i _
          rw [map_pow]
          exact pow_le_one' (hf i) _
    _ = V (f j) := mul_one _
    _ ≤ B := hj

theorem valuation_monomial_le_of_uniform {F : Type} [Field F] (V : Valuation F Γ) (f : Fin 3 → F) (B : Γ)
    (hB : B ≤ 1) (hf : ∀ i, V (f i) ≤ B) (m : Fin 3 →₀ ℕ) :
    V (∏ i, f i ^ m i - ∏ i, (fun _ => (0 : F)) i ^ m i) ≤ B := by
  by_cases hm : m = 0
  · subst hm
    simp
  · obtain ⟨j, hj⟩ : ∃ j, m j ≠ 0 := by
      by_contra hc
      simp only [not_exists, not_not] at hc
      exact hm (Finsupp.ext hc)
    have h0 : ∏ i, (fun _ => (0 : F)) i ^ m i = 0 :=
      Finset.prod_eq_zero (Finset.mem_univ j) (zero_pow hj)
    rw [h0, sub_zero]
    exact valuation_monomial_le_of_factor V f B (fun i => (hf i).trans hB) j (hf j) m hj

theorem valuation_monomial_zero_middle_le {F : Type} [Field F] (V : Valuation F Γ) (x y : F) (hx : V x ≤ 1)
    (hy : V y ≤ 1) (m : Fin 3 →₀ ℕ) :
    V (∏ i, ![x, 0, y] i ^ m i - ∏ i, ![x, 0, 0] i ^ m i) ≤ V y := by
  by_cases hm : m 2 = 0
  · have h1 : ∏ i, ![x, 0, y] i ^ m i = ∏ i, ![x, 0, (0 : F)] i ^ m i := by
      simp [Fin.prod_univ_three, hm]
    rw [h1, sub_self, map_zero]
    exact zero_le
  · have h0 : ∏ i, ![x, 0, (0 : F)] i ^ m i = 0 :=
      Finset.prod_eq_zero (Finset.mem_univ 2) (by simp [hm])
    rw [h0, sub_zero]
    refine valuation_monomial_le_of_factor V _ _ ?_ 2 (by simp) m hm
    intro i
    fin_cases i <;> simp [hx, hy]

theorem valuation_polynomial_eval_bound {p : ℕ} [Fact p.Prime] {F : Type} [Field F]
    [Algebra (PadicAlgCl p) F] (V : Valuation F Γ)
    (hc : ∀ t : PadicAlgCl p, ‖t‖ ≤ 1 → V (algebraMap (PadicAlgCl p) F t) ≤ 1)
    (f f' : Fin 3 → F) (M : MvPolynomial (Fin 3) (PadicAlgCl p)) (hM : ∀ m, ‖M.coeff m‖ ≤ 1)
    (B : Γ) (hB : ∀ m : Fin 3 →₀ ℕ, V (∏ i, f i ^ m i - ∏ i, f' i ^ m i) ≤ B) :
    V (MvPolynomial.aeval f M - MvPolynomial.aeval f' M) ≤ B := by
  rw [MvPolynomial.aeval_def, MvPolynomial.aeval_def, MvPolynomial.eval₂_eq',
    MvPolynomial.eval₂_eq', ← Finset.sum_sub_distrib]
  apply V.map_sum_le
  intro m _
  rw [← mul_sub, map_mul]
  calc _ ≤ 1 * B := mul_le_mul' (hc _ (hM m)) (hB m)
    _ = B := one_mul B

theorem split_gadget_monomial_estimate {p : ℕ} [Fact p.Prime] {F : Type} [Field F]
    [Algebra (PadicAlgCl p) F] {D : Derivation (PadicAlgCl p) F F} {α : PadicAlgCl p}
    {X Y Z : F} (ht : CyclicCubicDifferentialModel D α X Y Z) (hα : α ≠ 0) :
    Z / algebraMap (PadicAlgCl p) F α * (1 - Z / algebraMap (PadicAlgCl p) F α) ^ 2 * (X / Y) =
      algebraMap (PadicAlgCl p) F (α⁻¹ ^ 3) * (1 + X / Y) ^ 2 := by
  have hA : algebraMap (PadicAlgCl p) F α ≠ 0 := (map_ne_zero _).mpr hα
  have hp := ht.prod
  have hs := ht.sum
  have hY : Y ≠ 0 := by
    rintro rfl
    simp at hp
  rw [map_pow, map_inv₀]
  set A := algebraMap (PadicAlgCl p) F α
  have h1 : 1 - Z / A = (X + Y) / A := by
    field_simp
    linear_combination -hs
  rw [h1]
  field_simp
  linear_combination (X + Y) ^ 2 * hp

theorem graded_lift_polynomial_bound {p : ℕ} [Fact p.Prime] {F : Type} [Field F] [Algebra (PadicAlgCl p) F]
    {l : PadicAlgCl p → PadicAlgCl p} {D : Derivation (PadicAlgCl p) F F}
    {α : PadicAlgCl p} {X Y Z zp : F} {grading3 : AdmissibleTransformation l D (X / Y) (α⁻¹ ^ 3)} {gradedLift :
        AdmissibleTransformation l D zp (α⁻¹ ^ 3)}
    {OperatorModel : ∀ q : UnitResidueClass p, AdmissibleTransformation l D (X / Y - algebraMap (PadicAlgCl p) F (rep q)) 0}
    {w : Option (Option (UnitResidueClass p)) → Valuation F Γ} (h : CompatibleRayValuationFamily α X Y Z zp
        grading3 gradedLift OperatorModel w) :
    ∀ g, g ≠ 0 → ∃ P Q : Polynomial (PadicAlgCl p), P ≠ 0 ∧ Q ≠ 0 ∧
      projectedUnitValuation w (g * Polynomial.aeval (X / Y) Q / Polynomial.aeval (X / Y) P - 1) < 1 := by
  intro g hg
  have hA7 : ‖rep (unitResidueOne p)‖ = 1 := norm_rep _
  have hVanish : Transcendental (PadicAlgCl p) (X / Y - algebraMap (PadicAlgCl p) F (rep (unitResidueOne p))) :=
    ((split_gadget_integral_polynomial h.degree_blockSum_ge h.hundred_le_lam).2.1 _ hA7).free
  have hα0 : α ≠ 0 := by
    rintro rfl
    have := h.hundred_le_lam
    simp at this
    linarith
  have he := split_gadget_monomial_estimate h.degree_blockSum_ge hα0
  have hSmallAux3 := fun σ (hσ : AdmissibleRadius 0 0 σ) => (h.hDF2 (unitResidueOne p)).small 0 σ hσ
  have hG : (OperatorModel (unitResidueOne p)).Germ true (w (some (some (unitResidueOne p)))) := (h.hWq (unitResidueOne p)).1
  have hRepBound2 := h.hRatioSubRepBound (unitResidueOne p) g hg
  have hXY : X / Y ≠ 0 := by
    have hp := h.degree_blockSum_ge.prod
    intro h0
    rw [div_eq_zero_iff] at h0
    rcases h0 with h0 | h0 <;> simp [h0] at hp
  set a : PadicAlgCl p := rep (unitResidueOne p) with ha
  set hOneLeZ2 := X / Y - algebraMap (PadicAlgCl p) F a with hLt
  set η := Z / algebraMap (PadicAlgCl p) F α with hη
  set H := OperatorModel (unitResidueOne p) with hH
  set hWidthBound := w (some (some (unitResidueOne p))) with hw1
  have hW : ∀ f, projectedUnitValuation w f = proj (hWidthBound f) := fun f => rfl
  have hBaseDimIff : ∀ f, f ≠ 0 → (projectedUnitValuation w f ≤ 1 ↔ size2 (hWidthBound f) ≤ 0) ∧
      (projectedUnitValuation w f < 1 ↔ size2 (hWidthBound f) < 0) ∧
      (1 ≤ projectedUnitValuation w f ↔ 0 ≤ size2 (hWidthBound f)) := by
    intro f hf
    obtain ⟨h1, h2, h3⟩ := proj_coordinates_and_ne_zero _ ((Valuation.ne_zero_iff _).mpr hf)
    rw [hW, ← h1]
    exact compare_one_iff_dim_of_order_zero _ h3 h2
  have hValDimIff : ∀ σ f, f ≠ 0 → (H.v 0 σ f ≤ 1 ↔ size2 (H.v 0 σ f) ≤ 0) ∧
      (H.v 0 σ f < 1 ↔ size2 (H.v 0 σ f) < 0) ∧ (1 ≤ H.v 0 σ f ↔ 0 ≤ size2 (H.v 0 σ f)) :=
    fun σ f hf => compare_one_iff_dim_of_order_zero _ ((Valuation.ne_zero_iff _).mpr hf) (H.real 0 σ f)
  have hle : ∀ f, (∀ σ, AdmissibleRadius 0 0 σ → H.v 0 σ f ≤ 1) → projectedUnitValuation w f ≤ 1 := by
    intro f hf
    by_cases h0 : f = 0
    · simp [h0]
    rw [(hBaseDimIff f h0).1]
    exact base_indicator_order_zero H hWidthBound hG f h0 0 (fun σ hσ => ((hValDimIff σ f h0).1).mp (hf σ hσ))
  have hControl4 : ∀ f, f ≠ 0 → (∀ σ, AdmissibleRadius 0 0 σ → 1 ≤ H.v 0 σ f) → 1 ≤ projectedUnitValuation w f := by
    intro f h0 hf
    rw [(hBaseDimIff f h0).2.2]
    exact base_indicator_valuation_bound H hWidthBound hG f h0 0 (fun σ hσ => ((hValDimIff σ f h0).2.2).mp (hf σ hσ))
  have hlt : ∀ f, f ≠ 0 → projectedUnitValuation w f < 1 → ∃ σ, AdmissibleRadius 0 0 σ ∧ H.v 0 σ f < 1 := by
    intro f h0 hf
    rw [(hBaseDimIff f h0).2.1] at hf
    obtain ⟨σ, hσ, h1⟩ := base_indicator_dim_bound H hWidthBound hG f h0 (-(size2 (hWidthBound f))) (by linarith)
    refine ⟨σ, hσ, (hValDimIff σ f h0).2.1.mpr ?_⟩
    rw [abs_lt] at h1
    linarith [h1.2]
  have hvc : ∀ σ, AdmissibleRadius 0 0 σ → ∀ t : PadicAlgCl p, ‖t‖ ≤ 1 →
      H.v 0 σ (algebraMap (PadicAlgCl p) F t) ≤ 1 := by
    intro σ hσ t ht
    by_cases t0 : t = 0
    · simp [t0]
    rw [(hValDimIff σ _ ((map_ne_zero _).mpr t0)).1, H.norm]
    exact Real.log_nonpos (norm_nonneg t) ht
  have hValLeOne2 : ∀ σ, AdmissibleRadius 0 0 σ → ∀ t : PadicAlgCl p, ‖t‖ = 1 →
      H.v 0 σ (algebraMap (PadicAlgCl p) F t) = 1 := by
    intro σ hσ t ht
    have t0 : t ≠ 0 := by
      rintro rfl
      simp at ht
    apply le_antisymm (hvc σ hσ t ht.le)
    rw [(hValDimIff σ _ ((map_ne_zero _).mpr t0)).2.2, H.norm, ht, Real.log_one]
  have hValid3 : ∀ t : PadicAlgCl p, ‖t‖ ≤ 1 → projectedUnitValuation w (algebraMap (PadicAlgCl p) F t) ≤ 1 :=
    fun t ht => hle _ (fun σ hσ => hvc σ hσ t ht)
  have hMapSmall : ∀ t : PadicAlgCl p, ‖t‖ < 1 → projectedUnitValuation w (algebraMap (PadicAlgCl p) F t) < 1 := by
    intro t ht
    by_cases t0 : t = 0
    · simp [t0]
    have ne : algebraMap (PadicAlgCl p) F t ≠ 0 := (map_ne_zero _).mpr t0
    rw [(hBaseDimIff _ ne).2.1]
    have h1 := base_indicator_order_zero H hWidthBound hG _ ne (Real.log ‖t‖) (fun σ hσ => by rw [H.norm])
    linarith [Real.log_neg (norm_pos_iff.mpr t0) ht]
  have hzAux2 : ∀ σ, AdmissibleRadius 0 0 σ → H.v 0 σ hOneLeZ2 < 1 := growth_lift_compare_one H
  have hNormLe12 : projectedUnitValuation w hOneLeZ2 ≤ 1 := hle _ (fun σ hσ => (hzAux2 σ hσ).le)
  have hEtaLeOne2 : projectedUnitValuation w η ≤ 1 := hle _ (fun σ hσ => (hSmallAux3 σ hσ).le)
  have hvs : ∀ σ, AdmissibleRadius 0 0 σ → H.v 0 σ (X / Y) = 1 := by
    intro σ hσ
    have e : X / Y = hOneLeZ2 + algebraMap (PadicAlgCl p) F a := by rw [hLt]; ring
    rw [congrArg (fun x => H.v 0 σ x) e,
      Valuation.map_add_eq_of_lt_right _ (by rw [hValLeOne2 σ hσ a hA7]; exact hzAux2 σ hσ),
      hValLeOne2 σ hσ a hA7]
  have hWs : projectedUnitValuation w (X / Y) = 1 :=
    le_antisymm (hle _ (fun σ hσ => (hvs σ hσ).le)) (hControl4 _ hXY (fun σ hσ => (hvs σ hσ).ge))
  obtain ⟨hSigmaNonneg, hAnalytic, hSigmaNe3⟩ := exists_padic_norm_between_one (p := p) 0 one_pos
  have hSigma : AdmissibleRadius (0 : PadicAlgCl p) 0 hSigmaNonneg :=
    ⟨Or.inr rfl, norm_pos_iff.mp hAnalytic, hSigmaNe3, by simpa using hAnalytic⟩
  have hEtaBound16 : projectedUnitValuation w η < 1 := by
    by_contra hc
    rw [not_lt] at hc
    have hEtaLe : projectedUnitValuation w η = 1 := le_antisymm hEtaLeOne2 hc
    have hc3 : ‖α⁻¹ ^ 3‖ < 1 := by
      rw [norm_pow, norm_inv]
      exact pow_lt_one₀ (inv_nonneg.mpr (norm_nonneg _)) (inv_lt_one_of_one_lt₀ h.hundred_le_lam) (by norm_num)
    have h1 : projectedUnitValuation w (1 - η) < 1 := by
      have h2 : projectedUnitValuation w (1 - η) ^ 2 = projectedUnitValuation w (algebraMap (PadicAlgCl p) F (α⁻¹ ^ 3)) *
          projectedUnitValuation w (1 + X / Y) ^ 2 := by
        have h5 := congrArg (projectedUnitValuation w) he
        simpa only [map_mul, map_pow, hEtaLe, hWs, one_mul, mul_one] using h5
      have hr : projectedUnitValuation w (1 - η) ^ 2 < 1 := by
        rw [h2]
        calc _ ≤ projectedUnitValuation w (algebraMap (PadicAlgCl p) F (α⁻¹ ^ 3)) * 1 :=
              mul_le_mul' le_rfl (pow_le_one' (le_trans (Valuation.map_add _ _ _)
                (max_le (by simp) hWs.le)) 2)
          _ < 1 := by rw [mul_one]; exact hMapSmall _ hc3
      by_contra h3
      rw [not_lt] at h3
      exact absurd hr (not_lt.mpr (one_le_pow_of_one_le' h3 2))
    have hNonzero : 1 - η ≠ 0 := by
      intro h0
      have h4 := hSmallAux3 hSigmaNonneg hSigma
      rw [show η = 1 by linear_combination -h0, map_one] at h4
      exact lt_irrefl _ h4
    obtain ⟨σ, hσ, h2⟩ := hlt _ hNonzero h1
    have h3 : H.v 0 σ 1 < 1 := by
      calc H.v 0 σ 1 = H.v 0 σ (η + (1 - η)) := by ring_nf
        _ ≤ max _ _ := Valuation.map_add _ _ _
        _ < 1 := max_lt (hSmallAux3 σ hσ) h2
    rw [map_one] at h3
    exact lt_irrefl _ h3

  have hfv : (![hOneLeZ2, algebraMap (PadicAlgCl p) F 0 / hOneLeZ2, η] : Fin 3 → F) = ![hOneLeZ2, 0, η] := by
    simp
  have hValBound : ∀ V : Valuation F Γ,
      (∀ t : PadicAlgCl p, ‖t‖ ≤ 1 → V (algebraMap (PadicAlgCl p) F t) ≤ 1) →
      V hOneLeZ2 ≤ 1 → V η ≤ 1 → ∀ M : MvPolynomial (Fin 3) (PadicAlgCl p), (∀ m, ‖M.coeff m‖ ≤ 1) →
      V (MvPolynomial.aeval ![hOneLeZ2, 0, η] M - algebraMap (PadicAlgCl p) F (M.coeff 0)) ≤
        max (V hOneLeZ2) (V η) := by
    intro V hc hz hHalf M hM
    have h1 := valuation_polynomial_eval_bound V hc ![hOneLeZ2, 0, η] (fun _ => 0) M hM (max (V hOneLeZ2) (V η))
      (valuation_monomial_le_of_uniform V _ _ (max_le hz hHalf) (by intro i; fin_cases i <;> simp))
    rwa [MvPolynomial.aeval_zero', MvPolynomial.constantCoeff_eq] at h1
  have hUnitAux5 : ∀ M : MvPolynomial (Fin 3) (PadicAlgCl p), (∀ m, ‖M.coeff m‖ ≤ 1) →
      ‖M.coeff 0‖ = 1 → projectedUnitValuation w (MvPolynomial.aeval ![hOneLeZ2, 0, η] M) = 1 := by
    intro M hM h0
    have hWitness : ∀ σ, AdmissibleRadius 0 0 σ → H.v 0 σ (MvPolynomial.aeval ![hOneLeZ2, 0, η] M) = 1 := by
      intro σ hσ
      have h1 := hValBound (H.v 0 σ) (hvc σ hσ) (hzAux2 σ hσ).le (hSmallAux3 σ hσ).le M hM
      rw [← hValLeOne2 σ hσ _ h0]
      apply Valuation.map_eq_of_sub_lt
      rw [hValLeOne2 σ hσ _ h0]
      exact lt_of_le_of_lt h1 (max_lt (hzAux2 σ hσ) (hSmallAux3 σ hσ))
    have hNonzero : MvPolynomial.aeval ![hOneLeZ2, 0, η] M ≠ 0 := by
      intro hAtZero
      have h2 := hWitness hSigmaNonneg hSigma
      rw [hAtZero, map_zero] at h2
      exact zero_ne_one h2
    exact le_antisymm (hle _ (fun σ hσ => (hWitness σ hσ).le)) (hControl4 _ hNonzero (fun σ hσ => (hWitness σ hσ).ge))
  have hELe : ∀ M : MvPolynomial (Fin 3) (PadicAlgCl p), (∀ m, ‖M.coeff m‖ ≤ 1) →
      projectedUnitValuation w (MvPolynomial.aeval ![hOneLeZ2, 0, η] M) ≤ 1 := by
    intro M hM
    have h1 := hValBound (projectedUnitValuation w) hValid3 hNormLe12 hEtaLeOne2 M hM
    calc projectedUnitValuation w (MvPolynomial.aeval ![hOneLeZ2, 0, η] M)
        = projectedUnitValuation w ((MvPolynomial.aeval ![hOneLeZ2, 0, η] M - algebraMap (PadicAlgCl p) F (M.coeff 0)) +
          algebraMap (PadicAlgCl p) F (M.coeff 0)) := by rw [sub_add_cancel]
      _ ≤ max _ _ := Valuation.map_add _ _ _
      _ ≤ 1 := max_le (h1.trans (max_le hNormLe12 hEtaLeOne2)) (hValid3 _ (hM 0))
  have hLast2 : ∀ M : MvPolynomial (Fin 3) (PadicAlgCl p), (∀ m, ‖M.coeff m‖ ≤ 1) →
      projectedUnitValuation w (MvPolynomial.aeval ![hOneLeZ2, 0, η] M - MvPolynomial.aeval ![hOneLeZ2, 0,
          0] M) ≤ projectedUnitValuation w η :=
    fun M hM => valuation_polynomial_eval_bound (projectedUnitValuation w) hValid3 _ _ M hM _
        (valuation_monomial_zero_middle_le (projectedUnitValuation w) hOneLeZ2 η hNormLe12 hEtaLeOne2)
  have hPolyBound4 : ∀ M : MvPolynomial (Fin 3) (PadicAlgCl p), Polynomial.aeval (X / Y)
      (MvPolynomial.aeval ![Polynomial.X - Polynomial.C a, 0, 0] M) =
        MvPolynomial.aeval ![hOneLeZ2, 0, 0] M := by
    intro M
    have h1 := DFunLike.congr_fun (MvPolynomial.comp_aeval ![Polynomial.X - Polynomial.C a, 0, 0]
      (Polynomial.aeval (R := PadicAlgCl p) (X / Y))) M
    rw [AlgHom.comp_apply] at h1
    have hWitness : (fun i => Polynomial.aeval (X / Y)
        ((![Polynomial.X - Polynomial.C a, 0, 0] : Fin 3 → Polynomial (PadicAlgCl p)) i)) =
        ![hOneLeZ2, 0, 0] := by
      funext i
      fin_cases i <;> simp [hLt]
    rw [h1, hWitness]
  have hcomp : ∀ R : Polynomial (PadicAlgCl p),
      Polynomial.aeval (X / Y) (R.comp (Polynomial.X - Polynomial.C a)) =
        Polynomial.aeval hOneLeZ2 R := by
    intro R
    rw [Polynomial.aeval_comp]
    simp [hLt]
  obtain ⟨P, Q, -, hP0, hQNonneg, hu, hu'⟩ := hRepBound2
  unfold compare_of_coordinate_dependence at hu hu'
  obtain ⟨A, B, hA, hB, hB0, hu⟩ := hu
  obtain ⟨A', B', hA', hB', hFactor9, hu'⟩ := hu'
  rw [hfv] at hu hu'
  have hPz : Polynomial.aeval hOneLeZ2 P ≠ 0 := fun h0 => hVanish ⟨P, hP0, h0⟩
  have hQz : Polynomial.aeval hOneLeZ2 Q ≠ 0 := fun h0 => hVanish ⟨Q, hQNonneg, h0⟩
  have hWeightedCoeffBound := hUnitAux5 B hB hB0
  have hBUnit := hUnitAux5 B' hB' hFactor9
  have hBEvalEtaNe : MvPolynomial.aeval ![hOneLeZ2, 0, η] B ≠ 0 := by
    intro h0
    rw [h0, map_zero] at hWeightedCoeffBound
    exact zero_ne_one hWeightedCoeffBound
  have hWNondeg : projectedUnitValuation w (g * Polynomial.aeval hOneLeZ2 Q / Polynomial.aeval hOneLeZ2 P) = 1 := by
    have h1 : projectedUnitValuation w (g * Polynomial.aeval hOneLeZ2 Q / Polynomial.aeval hOneLeZ2 P) ≤ 1 := by
      rw [hu, map_div₀, hWeightedCoeffBound, div_one]
      exact hELe A hA
    have h2 : projectedUnitValuation w (Polynomial.aeval hOneLeZ2 P / (g * Polynomial.aeval hOneLeZ2 Q)) ≤ 1 := by
      rw [hu', map_div₀, hBUnit, div_one]
      exact hELe A' hA'
    have h3 : g * Polynomial.aeval hOneLeZ2 Q / Polynomial.aeval hOneLeZ2 P *
        (Polynomial.aeval hOneLeZ2 P / (g * Polynomial.aeval hOneLeZ2 Q)) = 1 := by
      field_simp
    have h4 := congrArg (projectedUnitValuation w) h3
    rw [map_mul, map_one] at h4
    by_contra hNonzero
    have h5 : projectedUnitValuation w (g * Polynomial.aeval hOneLeZ2 Q / Polynomial.aeval hOneLeZ2 P) < 1 := lt_of_le_of_ne h1 hNonzero
    have h6 : projectedUnitValuation w (g * Polynomial.aeval hOneLeZ2 Q / Polynomial.aeval hOneLeZ2 P) *
        projectedUnitValuation w (Polynomial.aeval hOneLeZ2 P / (g * Polynomial.aeval hOneLeZ2 Q)) < 1 :=
      calc _ ≤ projectedUnitValuation w (g * Polynomial.aeval hOneLeZ2 Q / Polynomial.aeval hOneLeZ2 P) * 1 := mul_le_mul' le_rfl h2
        _ < 1 := by rw [mul_one]; exact h5
    rw [h4] at h6
    exact lt_irrefl _ h6
  have hWAux5 : projectedUnitValuation w (MvPolynomial.aeval ![hOneLeZ2, 0, η] A) = 1 := by
    have h1 : MvPolynomial.aeval ![hOneLeZ2, 0, η] A =
        g * Polynomial.aeval hOneLeZ2 Q / Polynomial.aeval hOneLeZ2 P * MvPolynomial.aeval ![hOneLeZ2, 0, η] B := by
      rw [hu]
      field_simp
    rw [h1, map_mul, hWNondeg, hWeightedCoeffBound, one_mul]
  have hAAux6 := lt_of_le_of_lt (hLast2 A hA) hEtaBound16
  have hBAux7 := lt_of_le_of_lt (hLast2 B hB) hEtaBound16
  have hAEvalUnit : projectedUnitValuation w (MvPolynomial.aeval ![hOneLeZ2, 0, 0] A) = 1 := by
    rw [← hWAux5]
    apply Valuation.map_eq_of_sub_lt
    rw [Valuation.map_sub_swap, hWAux5]
    exact hAAux6
  have hBEvalUnit : projectedUnitValuation w (MvPolynomial.aeval ![hOneLeZ2, 0, 0] B) = 1 := by
    rw [← hWeightedCoeffBound]
    apply Valuation.map_eq_of_sub_lt
    rw [Valuation.map_sub_swap, hWeightedCoeffBound]
    exact hBAux7
  have hANonzero : MvPolynomial.aeval ![hOneLeZ2, 0, 0] A ≠ 0 := by
    intro h0
    rw [h0, map_zero] at hAEvalUnit
    exact zero_ne_one hAEvalUnit
  have hBEvalNe : MvPolynomial.aeval ![hOneLeZ2, 0, 0] B ≠ 0 := by
    intro h0
    rw [h0, map_zero] at hBEvalUnit
    exact zero_ne_one hBEvalUnit
  obtain ⟨iteratedExponentialAckBound, hEA⟩ : ∃ x, x = MvPolynomial.aeval ![hOneLeZ2, 0, η] A := ⟨_, rfl⟩
  obtain ⟨EB, hTowerMono⟩ : ∃ x, x = MvPolynomial.aeval ![hOneLeZ2, 0, η] B := ⟨_, rfl⟩
  obtain ⟨hEstimate14, hNonneg⟩ : ∃ x, x = MvPolynomial.aeval ![hOneLeZ2, 0, 0] A := ⟨_, rfl⟩
  obtain ⟨importedConstantZero, hFactor9⟩ : ∃ x, x = MvPolynomial.aeval ![hOneLeZ2, 0, 0] B := ⟨_, rfl⟩
  rw [← hEA, ← hTowerMono] at hu
  rw [← hTowerMono] at hWeightedCoeffBound hBEvalEtaNe
  rw [← hNonneg] at hAEvalUnit hANonzero
  rw [← hFactor9] at hBEvalUnit hBEvalNe
  rw [← hEA, ← hNonneg] at hAAux6
  rw [← hTowerMono, ← hFactor9] at hBAux7
  refine ⟨P.comp (Polynomial.X - Polynomial.C a) *
      MvPolynomial.aeval ![Polynomial.X - Polynomial.C a, 0, 0] A,
    Q.comp (Polynomial.X - Polynomial.C a) *
      MvPolynomial.aeval ![Polynomial.X - Polynomial.C a, 0, 0] B, ?_, ?_, ?_⟩
  · intro h0
    have h1 := congrArg (Polynomial.aeval (X / Y)) h0
    rw [map_mul, hcomp, hPolyBound4, ← hNonneg, map_zero] at h1
    exact mul_ne_zero hPz hANonzero h1
  · intro h0
    have h1 := congrArg (Polynomial.aeval (X / Y)) h0
    rw [map_mul, hcomp, hPolyBound4, ← hFactor9, map_zero] at h1
    exact mul_ne_zero hQz hBEvalNe h1
  · rw [map_mul, map_mul, hcomp, hcomp, hPolyBound4, hPolyBound4, ← hNonneg, ← hFactor9]
    have key : g * (Polynomial.aeval hOneLeZ2 Q * importedConstantZero) / (Polynomial.aeval hOneLeZ2 P * hEstimate14) - 1 =
        ((iteratedExponentialAckBound - hEstimate14) * importedConstantZero - hEstimate14 * (EB -
            importedConstantZero)) / (EB * hEstimate14) := by
      have h1 : g * (Polynomial.aeval hOneLeZ2 Q * importedConstantZero) / (Polynomial.aeval hOneLeZ2 P * hEstimate14) =
          g * Polynomial.aeval hOneLeZ2 Q / Polynomial.aeval hOneLeZ2 P * importedConstantZero / hEstimate14 := by
        ring
      rw [h1, hu]
      field_simp
      ring
    rw [key, map_div₀, map_mul, hWeightedCoeffBound, hAEvalUnit, mul_one, div_one]
    calc projectedUnitValuation w ((iteratedExponentialAckBound - hEstimate14) * importedConstantZero -
        hEstimate14 * (EB - importedConstantZero))
        ≤ max (projectedUnitValuation w ((iteratedExponentialAckBound - hEstimate14) * importedConstantZero))
            (projectedUnitValuation w (hEstimate14 * (EB - importedConstantZero))) := Valuation.map_sub _ _ _
      _ < 1 := by
        rw [map_mul, map_mul, hBEvalUnit, hAEvalUnit, mul_one, one_mul]
        exact max_lt hAAux6 hBAux7

theorem eq_of_dim_order_coordinates (γ : Γ) (h : γ ≠ 0) :
    γ = ((Multiplicative.ofAdd (toLex (size2 γ, -secondaryOrder γ)) : Multiplicative (ℝ ×ₗ ℤ)) : Γ) := by
  obtain ⟨a, rfl⟩ := WithZero.ne_zero_iff_exists.mp h
  simp only [size2, secondaryOrder, WithZero.coe_ne_zero, dite_false, WithZero.unzero_coe, neg_neg]
  rfl

theorem dim_order_mul2 (γ δ : Γ) (hγ : γ ≠ 0) (hδ : δ ≠ 0) :
    size2 (γ * δ) = size2 γ + size2 δ ∧ secondaryOrder (γ * δ) = secondaryOrder γ + secondaryOrder δ := by
  obtain ⟨a, rfl⟩ := WithZero.ne_zero_iff_exists.mp hγ
  obtain ⟨b, rfl⟩ := WithZero.ne_zero_iff_exists.mp hδ
  rw [← WithZero.coe_mul]
  simp only [size2, secondaryOrder, WithZero.coe_ne_zero, dite_false, WithZero.unzero_coe, toAdd_mul, ofLex_add,
    Prod.fst_add, Prod.snd_add, neg_add, and_self]

theorem lt_iff_dim_order_lex (γ δ : Γ) (hγ : γ ≠ 0) (hδ : δ ≠ 0) :
    γ < δ ↔ size2 γ < size2 δ ∨ (size2 γ = size2 δ ∧ secondaryOrder δ < secondaryOrder γ) := by
  rw [eq_of_dim_order_coordinates γ hγ, eq_of_dim_order_coordinates δ hδ, WithZero.coe_lt_coe,
    ← Multiplicative.toAdd_lt]
  simp only [toAdd_ofAdd, Prod.Lex.toLex_lt_toLex, neg_lt_neg_iff]
  rw [← eq_of_dim_order_coordinates γ hγ, ← eq_of_dim_order_coordinates δ hδ]

theorem dim_order_one_eq_zero : size2 (1 : Γ) = 0 ∧ secondaryOrder (1 : Γ) = 0 := by
  simp only [size2, secondaryOrder, one_ne_zero, dite_false]
  exact ⟨rfl, rfl⟩

theorem lt_one_iff_dim_order (γ : Γ) (hγ : γ ≠ 0) :
    γ < 1 ↔ size2 γ < 0 ∨ (size2 γ = 0 ∧ 0 < secondaryOrder γ) := by
  rw [lt_iff_dim_order_lex γ 1 hγ one_ne_zero, dim_order_one_eq_zero.1, dim_order_one_eq_zero.2]

theorem one_lt_iff_dim_order (γ : Γ) (hγ : γ ≠ 0) :
    1 < γ ↔ 0 < size2 γ ∨ (size2 γ = 0 ∧ secondaryOrder γ < 0) := by
  rw [lt_iff_dim_order_lex 1 γ one_ne_zero hγ, dim_order_one_eq_zero.1, dim_order_one_eq_zero.2]
  constructor
  · rintro (h | ⟨h1, h2⟩)
    · exact Or.inl h
    · exact Or.inr ⟨h1.symm, h2⟩
  · rintro (h | ⟨h1, h2⟩)
    · exact Or.inl h
    · exact Or.inr ⟨h1.symm, h2⟩

theorem exists_norm_above_lt_one {p : ℕ} [Fact p.Prime] (m : ℝ) (hm : m < 1) :
    ∃ t : PadicAlgCl p, m < ‖t‖ ∧ ‖t‖ < 1 := by
  obtain ⟨x, hx0, hx1⟩ := NormedField.exists_norm_lt_one (PadicAlgCl p)
  set y := max m 0 with hy
  have hy1 : y < 1 := max_lt hm one_pos
  have hy0 : 0 ≤ y := le_max_right _ _
  obtain ⟨n, hn⟩ := exists_pow_lt_of_lt_one hx0 hy1
  obtain ⟨t, ht⟩ := IsAlgClosed.exists_pow_nat_eq x (Nat.succ_pos n)
  have hnt : ‖t‖ ^ (n + 1) = ‖x‖ := by rw [← norm_pow, ht]
  refine ⟨t, ?_, ?_⟩
  · by_contra hc
    push Not at hc
    have h1 : ‖t‖ ≤ y := hc.trans (le_max_left _ _)
    have h2 : ‖t‖ ^ (n + 1) ≤ y ^ (n + 1) := pow_le_pow_left₀ (norm_nonneg _) h1 _
    have h3 : y ^ (n + 1) ≤ y ^ n := pow_le_pow_of_le_one hy0 hy1.le (Nat.le_succ n)
    linarith
  · by_contra hc
    push Not at hc
    have : 1 ≤ ‖t‖ ^ (n + 1) := one_le_pow₀ hc
    linarith


theorem graded_lift_dim_order_bound {p : ℕ} [Fact p.Prime] {F : Type} [Field F]
    [Algebra (PadicAlgCl p) F]
    {l : PadicAlgCl p → PadicAlgCl p} {D : Derivation (PadicAlgCl p) F F}
    {z : F} {c : PadicAlgCl p} (H : AdmissibleTransformation l D z c) (b : Bool)
    (w : Valuation F Γ) (hG : H.Germ b w) (g : F) (hg : g ≠ 0) (A : ℝ) (B : ℤ) (m : ℝ)
    (hm : m < 1) (hA : ∀ ρ, AdmissibleRadius c 0 ρ → m < ‖if b then ρ else c / ρ‖ →
      size2 (H.v 0 ρ g) = A + B * Real.log ‖if b then ρ else c / ρ‖) :
    size2 (w g) = A ∧ secondaryOrder (w g) = B := by
  obtain ⟨r, hr, hρ⟩ := hG.2 g hg
  have hc := H.thin
  have key : ∀ t : PadicAlgCl p, max (max m r) ‖c‖ < ‖t‖ → ‖t‖ < 1 →
      ∃ ρ, AdmissibleRadius c 0 ρ ∧ ‖if b then ρ else c / ρ‖ = ‖t‖ := by
    intro t htLower hSq
    have hct : ‖c‖ < ‖t‖ := lt_of_le_of_lt (le_max_right _ _) htLower
    have hPos12 : t ≠ 0 := by
      rintro rfl
      simp only [norm_zero] at hct
      linarith [norm_nonneg c]
    cases b with
    | true =>
      refine ⟨t, ⟨Or.inr rfl, hPos12, hSq, ?_⟩, by simp⟩
      simpa using hct
    | false =>
      have hc0 : c ≠ 0 := hG.1 rfl
      have hn : ‖c / t‖ < 1 := by
        rw [norm_div, div_lt_one (norm_pos_iff.mpr hPos12)]
        exact hct
      refine ⟨c / t, ⟨Or.inr rfl, div_ne_zero hc0 hPos12, hn, ?_⟩, ?_⟩
      · simp only [norm_zero, norm_div]
        rw [max_eq_right (by positivity), lt_div_iff₀ (norm_pos_iff.mpr hPos12)]
        calc ‖c‖ * ‖t‖ < ‖c‖ * 1 := mul_lt_mul_of_pos_left hSq (norm_pos_iff.mpr hc0)
          _ = ‖c‖ := mul_one _
      · simp only [Bool.false_eq_true, ite_false]
        rw [div_div_cancel₀ hc0]
  have hM : max (max m r) ‖c‖ < 1 := max_lt (max_lt hm hr) hc
  obtain ⟨t1, hEleven, h12⟩ := exists_norm_above_lt_one (p := p) _ hM
  obtain ⟨t2, h21, hPowTwentyTwo⟩ := exists_norm_above_lt_one (p := p) _ (max_lt hM h12)
  have hStrictLt2 : max (max m r) ‖c‖ < ‖t2‖ := lt_of_le_of_lt (le_max_left _ _) h21
  have hProductEq6 : ‖t1‖ < ‖t2‖ := lt_of_le_of_lt (le_max_right _ _) h21
  obtain ⟨rho4, hA1, hn1⟩ := key t1 hEleven h12
  obtain ⟨hRhoMulLe2, hA2, hn2⟩ := key t2 hStrictLt2 hPowTwentyTwo
  have hm1 : m < ‖t1‖ := lt_of_le_of_lt (le_trans (le_max_left _ _) (le_max_left _ _)) hEleven
  have hHalfBound : m < ‖t2‖ := lt_of_le_of_lt (le_trans (le_max_left _ _) (le_max_left _ _)) hStrictLt2
  have hr1 : r < ‖t1‖ := lt_of_le_of_lt (le_trans (le_max_right _ _) (le_max_left _ _)) hEleven
  have hR5 : r < ‖t2‖ := lt_of_le_of_lt (le_trans (le_max_right _ _) (le_max_left _ _)) hStrictLt2
  have e1 := hA rho4 hA1 (hn1 ▸ hm1)
  have e2 := hA hRhoMulLe2 hA2 (hn2 ▸ hHalfBound)
  have f1 := hρ rho4 hA1 (hn1 ▸ hr1)
  have f2 := hρ hRhoMulLe2 hA2 (hn2 ▸ hR5)
  rw [hn1] at e1 f1
  rw [hn2] at e2 f2
  have hpos : 0 < ‖t1‖ := lt_of_le_of_lt (le_trans (norm_nonneg c) (le_max_right _ _)) hEleven
  have hx : Real.log ‖t1‖ < Real.log ‖t2‖ := Real.log_lt_log hpos hProductEq6
  have hBSubset : ((B : ℝ) - secondaryOrder (w g)) * (Real.log ‖t2‖ - Real.log ‖t1‖) = 0 := by
    linear_combination f2 - e2 - f1 + e1
  rcases mul_eq_zero.mp hBSubset with h | h
  · have hB : (secondaryOrder (w g) : ℝ) = B := by linarith
    refine ⟨?_, by exact_mod_cast hB⟩
    rw [hB] at f1
    linarith
  · linarith

theorem derivation_order_estimate {p : ℕ} [Fact p.Prime] {F : Type} [Field F]
    [Algebra (PadicAlgCl p) F]
    {D : Derivation (PadicAlgCl p) F F}
    {z : F} {c : PadicAlgCl p} (H : Hypotheses2 D z c) (ρ : PadicAlgCl p)
    (hA : AdmissibleRadius c 0 ρ) : H.v 0 ρ z = H.v 0 ρ (algebraMap (PadicAlgCl p) F ρ) := by
  have hρ : ρ ≠ 0 := hA.2.1
  have := H.coneMetricMatrix 0 ρ hA (Polynomial.monomial 1 ρ)
  rw [Polynomial.support_monomial _ hρ, Finset.sup_singleton, Polynomial.coeff_monomial_same,
    Polynomial.aeval_monomial, pow_one, map_zero, sub_zero] at this
  have hι : algebraMap (PadicAlgCl p) F ρ ≠ 0 := by simpa using hρ
  rwa [mul_div_cancel₀ _ hι] at this

theorem derivation_dim_estimate {p : ℕ} [Fact p.Prime] {F : Type} [Field F]
    [Algebra (PadicAlgCl p) F]
    {D : Derivation (PadicAlgCl p) F F}
    {z : F} {c : PadicAlgCl p} (H : Hypotheses2 D z c) (a ρ s t : PadicAlgCl p)
    (h : ‖s‖ < ‖t‖) :
    H.v a ρ (algebraMap (PadicAlgCl p) F s) < H.v a ρ (algebraMap (PadicAlgCl p) F t) := by
  have ht : t ≠ 0 := by
    rintro rfl
    simp only [norm_zero] at h
    linarith [norm_nonneg s]
  have hvt : H.v a ρ (algebraMap (PadicAlgCl p) F t) ≠ 0 := by simpa using ht
  by_cases hs : s = 0
  · subst hs
    simpa [zero_lt_iff] using hvt
  have hvs : H.v a ρ (algebraMap (PadicAlgCl p) F s) ≠ 0 := by simpa using hs
  rw [lt_iff_dim_order_lex _ _ hvs hvt, H.norm, H.norm]
  exact Or.inl (Real.log_lt_log (norm_pos_iff.mpr hs) h)

theorem graded_lift_derivation_bound {p : ℕ} [Fact p.Prime] {F : Type} [Field F]
    [Algebra (PadicAlgCl p) F]
    {l : PadicAlgCl p → PadicAlgCl p} {D : Derivation (PadicAlgCl p) F F}
    {z : F} {c : PadicAlgCl p} (H : AdmissibleTransformation l D z c) (b : Bool)
    (w : Valuation F Γ) (hG : H.Germ b w) (t : PadicAlgCl p) (ht : t ≠ 0) :
    size2 (w (algebraMap (PadicAlgCl p) F t)) = Real.log ‖t‖ ∧
      secondaryOrder (w (algebraMap (PadicAlgCl p) F t)) = 0 := by
  have := graded_lift_dim_order_bound H b w hG (algebraMap (PadicAlgCl p) F t) (by simpa using ht)
    (Real.log ‖t‖) 0 0 zero_lt_one
    (fun ρ _ _ => by simp [H.norm])
  exact_mod_cast this

theorem graded_lift_direction_bound {p : ℕ} [Fact p.Prime] {F : Type} [Field F]
    [Algebra (PadicAlgCl p) F]
    {l : PadicAlgCl p → PadicAlgCl p} {D : Derivation (PadicAlgCl p) F F}
    {z : F} {c : PadicAlgCl p} (H : AdmissibleTransformation l D z c) (w : Valuation F Γ)
    (hG : H.Germ true w) (b : PadicAlgCl p) (hz : z - algebraMap (PadicAlgCl p) F b ≠ 0) :
    secondaryOrder (w (z - algebraMap (PadicAlgCl p) F b)) = if ‖b‖ < 1 then 1 else 0 := by
  by_cases hb : ‖b‖ < 1
  · simp only [hb, ↓reduceIte]
    refine (graded_lift_dim_order_bound H true w hG _ hz 0 1 ‖b‖ hb ?_).2
    intro ρ hA hρ
    simp only [ite_true] at hρ ⊢
    rw [Valuation.map_sub_eq_of_lt_left, derivation_order_estimate H.toHypotheses2 ρ hA, H.norm]
    · simp
    · rw [derivation_order_estimate H.toHypotheses2 ρ hA]
      exact derivation_dim_estimate H.toHypotheses2 0 ρ b ρ hρ
  · simp only [hb, ↓reduceIte]
    push Not at hb
    refine (graded_lift_dim_order_bound H true w hG _ hz (Real.log ‖b‖) 0 0 zero_lt_one ?_).2
    intro ρ hA _
    rw [Valuation.map_sub_eq_of_lt_right, H.norm]
    · simp
    · rw [derivation_order_estimate H.toHypotheses2 ρ hA]
      exact derivation_dim_estimate H.toHypotheses2 0 ρ ρ b (lt_of_lt_of_le hA.2.2.1 hb)

theorem graded_lift_order_relation {p : ℕ} [Fact p.Prime] {F : Type} [Field F]
    [Algebra (PadicAlgCl p) F]
    {l : PadicAlgCl p → PadicAlgCl p} {D : Derivation (PadicAlgCl p) F F}
    {z : F} {c : PadicAlgCl p} (H : AdmissibleTransformation l D z c) (w : Valuation F Γ)
    (hG : H.Germ false w) (hz : z ≠ 0) : size2 (w z) = Real.log ‖c‖ ∧ secondaryOrder (w z) = -1 := by
  have hc0 : c ≠ 0 := hG.1 rfl
  refine graded_lift_dim_order_bound H false w hG z hz (Real.log ‖c‖) (-1) 0 zero_lt_one ?_
  intro ρ hA _
  have hρ : ρ ≠ 0 := hA.2.1
  simp only [Bool.false_eq_true, ite_false]
  rw [derivation_order_estimate H.toHypotheses2 ρ hA, H.norm, norm_div,
    Real.log_div (norm_ne_zero_iff.mpr hc0) (norm_ne_zero_iff.mpr hρ)]
  push_cast
  ring


def linearFactorOrder {p : ℕ} [Fact p.Prime] (r : PadicAlgCl p) :
    Option (Option (UnitResidueClass p)) → ℤ
  | none => if ‖r‖ < 1 then 1 else 0
  | some none => if ‖r‖ ≤ 1 then -1 else 0
  | some (some q) => if ‖r - rep q‖ < 1 then 1 else 0

theorem norm_eq_one_of_close_to_rep {p : ℕ} [Fact p.Prime] (r : PadicAlgCl p) (q : UnitResidueClass p)
    (h : ‖r - rep q‖ < 1) : ‖r‖ = 1 := by
  have hq := norm_rep q
  apply le_antisymm
  · calc ‖r‖ = ‖(r - rep q) + rep q‖ := by ring_nf
      _ ≤ max ‖r - rep q‖ ‖rep q‖ := IsUltrametricDist.norm_add_le_max _ _
      _ = 1 := by rw [hq]; exact max_eq_right h.le
  · by_contra hr
    push Not at hr
    have : ‖rep q‖ < 1 :=
      calc ‖rep q‖ = ‖(rep q - r) + r‖ := by ring_nf
        _ ≤ max ‖rep q - r‖ ‖r‖ := IsUltrametricDist.norm_add_le_max _ _
        _ < 1 := max_lt (by rwa [norm_sub_rev]) hr
    linarith

theorem residue_eq_of_close_to_reps {p : ℕ} [Fact p.Prime] (r : PadicAlgCl p) (q q' : UnitResidueClass p)
    (h1 : ‖r - rep q‖ < 1) (h2 : ‖r - rep q'‖ < 1) : q = q' := by
  have h : ‖rep q - rep q'‖ < 1 :=
    calc ‖rep q - rep q'‖ = ‖(r - rep q') + -(r - rep q)‖ := by ring_nf
      _ ≤ max ‖r - rep q'‖ ‖-(r - rep q)‖ := IsUltrametricDist.norm_add_le_max _ _
      _ < 1 := by rw [norm_neg]; exact max_lt h2 h1
  exact (Quotient.out_equiv_out (s := unitResidueSetoid p)).mp h

theorem finite_close_residue_classes {p : ℕ} [Fact p.Prime] (r : PadicAlgCl p) :
    {q : UnitResidueClass p | ‖r - rep q‖ < 1}.Finite :=
  Set.Subsingleton.finite fun q hq q' hq' => residue_eq_of_close_to_reps r q q' hq hq'

theorem linear_factor_order_finite_sum_zero {p : ℕ} [Fact p.Prime] (r : PadicAlgCl p) :
    (Function.support (linearFactorOrder r)).Finite ∧ ∑ᶠ d, linearFactorOrder r d = 0 := by
  have hBounds2 : (Function.support fun q : UnitResidueClass p => linearFactorOrder r (some (some q))).Finite := by
    refine (finite_close_residue_classes r).subset ?_
    intro q hq
    simp only [Function.mem_support, linearFactorOrder, ne_eq, ite_eq_right_iff,
      one_ne_zero, imp_false, not_not] at hq
    exact hq
  have hmid :
      (Function.support fun o : Option (UnitResidueClass p) => linearFactorOrder r (some o)).Finite := by
    refine ((hBounds2.image some).insert none).subset ?_
    rintro (_ | q) hq
    · exact Set.mem_insert _ _
    · exact Set.mem_insert_of_mem _ ⟨q, hq, rfl⟩
  have imported_bound_spec : (Function.support (linearFactorOrder r)).Finite := by
    refine ((hmid.image some).insert none).subset ?_
    rintro (_ | o) ho
    · exact Set.mem_insert _ _
    · exact Set.mem_insert_of_mem _ ⟨o, ho, rfl⟩
  refine ⟨imported_bound_spec, ?_⟩
  rw [finsum_option (f := linearFactorOrder r) hmid,
    finsum_option (f := fun o => linearFactorOrder r (some o)) hBounds2]
  have hq : (∑ᶠ q : UnitResidueClass p, linearFactorOrder r (some (some q))) =
      if ‖r‖ = 1 then 1 else 0 := by
    split_ifs with hr
    · set q0 : UnitResidueClass p := Quotient.mk (unitResidueSetoid p) ⟨r, hr⟩
      have h0 : ‖r - rep q0‖ < 1 := by
        have := Quotient.mk_out (s := unitResidueSetoid p) ⟨r, hr⟩
        rw [norm_sub_rev]
        exact this
      rw [finsum_eq_single _ q0]
      · simp [linearFactorOrder, h0]
      · intro q hq
        simp only [linearFactorOrder]
        exact ite_eq_right_iff.mpr fun h' => (hq (residue_eq_of_close_to_reps r q q0 h' h0)).elim
    · rw [finsum_eq_zero_of_forall_eq_zero]
      intro q
      simp only [linearFactorOrder]
      exact ite_eq_right_iff.mpr fun h' => (hr (norm_eq_one_of_close_to_rep r q h')).elim
  rw [hq]
  simp only [linearFactorOrder]
  rcases lt_trichotomy ‖r‖ 1 with h | h | h
  · simp [h, h.le, h.ne]
  · simp [h]
  · simp [not_le.mpr h, not_lt.mpr h.le, h.ne']

theorem ratio_sub_constant_identity {F : Type} [Field F] (A X Y Z zp c : F) (hA : A ≠ 0) (hX : X ≠ 0)
    (hDataZ : Z ≠ 0) (hFAux6 : zp = Z / X) (e3 : (X * Z)⁻¹ = Y) (hc : c = A⁻¹ ^ 3) :
    Y / A * ((X + Z) / A) ^ 2 = c / zp * ((X + Z) / X) ^ 2 := by
  rw [← e3, hFAux6, hc]
  field_simp

theorem growth_lift_ratio_order {p : ℕ} [Fact p.Prime] {F : Type} [Field F]
    [Algebra (PadicAlgCl p) F]
    {l : PadicAlgCl p → PadicAlgCl p} {D : Derivation (PadicAlgCl p) F F}
    {α : PadicAlgCl p} {X Y Z zp : F} {grading3 : AdmissibleTransformation l D (X / Y) (α⁻¹ ^ 3)}
    {gradedLift : AdmissibleTransformation l D zp (α⁻¹ ^ 3)}
    {OperatorModel : ∀ q : UnitResidueClass p, AdmissibleTransformation l D (X / Y - algebraMap (PadicAlgCl p) F (rep q)) 0}
    {w : Option (Option (UnitResidueClass p)) → Valuation F Γ} (h : CompatibleRayValuationFamily α X Y Z zp
        grading3 gradedLift OperatorModel w) :
    size2 (w (some none) (X / Y)) = 0 ∧ secondaryOrder (w (some none) (X / Y)) = -1 := by
  have hG := h.hWPrev.1
  have hsum := h.hXYZ.sum
  have hProdBound := h.hXYZ.prod
  have hX : X ≠ 0 := by rintro rfl; simp at hProdBound
  have hY : Y ≠ 0 := by rintro rfl; simp at hProdBound
  have hDataZ : Z ≠ 0 := by rintro rfl; simp at hProdBound
  have hα0 : α ≠ 0 := by
    rintro rfl
    have := h.hundred_le_lam
    simp at this
    linarith
  have hA : algebraMap (PadicAlgCl p) F α ≠ 0 := by simpa using hα0
  have hFAux6 : zp ≠ 0 := by rw [h.map_algebraic_zpow]; exact div_ne_zero hDataZ hX
  have hc : (α⁻¹ ^ 3 : PadicAlgCl p) ≠ 0 := pow_ne_zero _ (inv_ne_zero hα0)
  obtain ⟨hz4, hzEq⟩ := graded_lift_order_relation gradedLift (w (some none)) hG hFAux6
  obtain ⟨hClosed4, hSelection⟩ := graded_lift_derivation_bound gradedLift false (w (some none)) hG (α⁻¹ ^ 3) hc
  set v := w (some none) with hWitness
  set A := algebraMap (PadicAlgCl p) F α with hADef
  set u := algebraMap (PadicAlgCl p) F (α⁻¹ ^ 3) / zp with hu
  set η := Y / A with hη
  have hu0 : u ≠ 0 := div_ne_zero (by simpa using hc) hFAux6
  have hvu : size2 (v u) = 0 ∧ secondaryOrder (v u) = 1 := by
    have e : u * zp = algebraMap (PadicAlgCl p) F (α⁻¹ ^ 3) := div_mul_cancel₀ _ hFAux6
    have m := dim_order_mul2 (v u) (v zp) ((Valuation.ne_zero_iff v).mpr hu0)
      ((Valuation.ne_zero_iff v).mpr hFAux6)
    rw [← map_mul, e, hClosed4, hSelection, hz4, hzEq] at m
    constructor <;> linarith [m.1, m.2]
  have hValLtOne12 : v zp < 1 := by
    rw [lt_one_iff_dim_order _ ((Valuation.ne_zero_iff v).mpr hFAux6), hz4]
    left
    apply Real.log_neg (norm_pos_iff.mpr hc) gradedLift.thin
  have hOneZAux : v (1 + zp) = 1 := by
    rw [Valuation.map_add_eq_of_lt_left] <;> rw [Valuation.map_one]
    exact hValLtOne12
  have hOneAddZpNe : 1 + zp ≠ 0 := by
    intro h0
    rw [h0, Valuation.map_zero] at hOneZAux
    exact zero_ne_one hOneZAux
  have e1 : 1 - η = (X + Z) / A := by
    rw [hη, eq_div_iff hA, sub_mul, one_mul, div_mul_cancel₀ _ hA]
    linear_combination -hsum
  have e2 : 1 + zp = (X + Z) / X := by
    rw [h.map_algebraic_zpow]
    field_simp
  have e3 : (X * Z)⁻¹ = Y := by
    symm
    apply eq_inv_of_mul_eq_one_left
    linear_combination hProdBound
  have auxiliaryBlockCompatibility : η * (1 - η) ^ 2 = u * (1 + zp) ^ 2 := by
    rw [e1, e2, hη, hu]
    exact ratio_sub_constant_identity A X Y Z zp _ hA hX hDataZ h.map_algebraic_zpow e3 (by rw [map_pow, map_inv₀, hADef])
  have hs : X / Y * ((1 + zp) * η) = 1 - η := by
    rw [e1, e2, hη]
    field_simp
  have hEta : η ≠ 0 := div_ne_zero hY hA
  have hOneAux5 : 1 - η ≠ 0 := by
    intro h0
    have : u * (1 + zp) ^ 2 = 0 := by rw [← auxiliaryBlockCompatibility, h0]; ring
    rcases mul_eq_zero.mp this with h' | h'
    · exact hu0 h'
    · exact hOneAddZpNe (pow_eq_zero_iff (n := 2) (by norm_num) |>.mp h')
  have hEtaVal2 : v η ≠ 0 := (Valuation.ne_zero_iff v).mpr hEta
  have hValOneSubEtaNe : v (1 - η) ≠ 0 := (Valuation.ne_zero_iff v).mpr hOneAux5
  have hVal2 : size2 (v η) + (size2 (v (1 - η)) + size2 (v (1 - η))) = 0 ∧
      secondaryOrder (v η) + (secondaryOrder (v (1 - η)) + secondaryOrder (v (1 - η))) = 1 := by
    have hl := congrArg v auxiliaryBlockCompatibility
    rw [map_mul, map_mul, pow_two, pow_two, map_mul, map_mul, hOneZAux, one_mul, mul_one] at hl
    have m1 := dim_order_mul2 (v (1 - η)) (v (1 - η)) hValOneSubEtaNe hValOneSubEtaNe
    have rho_inv_mul_rho := dim_order_mul2 (v η) (v (1 - η) * v (1 - η)) hEtaVal2 (mul_ne_zero hValOneSubEtaNe hValOneSubEtaNe)
    rw [hl, hvu.1, hvu.2, m1.1, m1.2] at rho_inv_mul_rho
    exact ⟨rho_inv_mul_rho.1.symm, rho_inv_mul_rho.2.symm⟩
  have hb1 : v η < 1 ∧ v (1 - η) = 1 := by
    rcases lt_trichotomy (v η) 1 with hlt | heq | hgt
    · exact ⟨hlt, Valuation.map_one_sub_of_lt v hlt⟩
    · exfalso
      rw [heq, dim_order_one_eq_zero.2] at hVal2
      omega
    · exfalso
      have e : v (1 - η) = v η := by
        rw [Valuation.map_sub_eq_of_lt_right]
        rwa [Valuation.map_one]
      rw [e] at hVal2
      rcases (one_lt_iff_dim_order _ hEtaVal2).mp hgt with h' | ⟨h', _⟩
      · linarith [hVal2.1]
      · omega
  obtain ⟨_, hb⟩ := hb1
  rw [hb, dim_order_one_eq_zero.1, dim_order_one_eq_zero.2] at hVal2
  have hsAux7 := congrArg v hs
  rw [map_mul, map_mul, hOneZAux, one_mul, hb] at hsAux7
  have hs0 : v (X / Y) ≠ 0 := (Valuation.ne_zero_iff v).mpr (div_ne_zero hX hY)
  have m := dim_order_mul2 _ _ hs0 hEtaVal2
  rw [hsAux7, dim_order_one_eq_zero.1, dim_order_one_eq_zero.2] at m
  constructor <;> linarith [m.1, m.2, hVal2.1, hVal2.2]

theorem growth_lift_shifted_ratio_order {p : ℕ} [Fact p.Prime] {F : Type} [Field F]
    [Algebra (PadicAlgCl p) F]
    {l : PadicAlgCl p → PadicAlgCl p} {D : Derivation (PadicAlgCl p) F F}
    {α : PadicAlgCl p} {X Y Z zp : F} {grading3 : AdmissibleTransformation l D (X / Y) (α⁻¹ ^ 3)}
    {gradedLift : AdmissibleTransformation l D zp (α⁻¹ ^ 3)}
    {OperatorModel : ∀ q : UnitResidueClass p, AdmissibleTransformation l D (X / Y - algebraMap (PadicAlgCl p) F (rep q)) 0}
    {w : Option (Option (UnitResidueClass p)) → Valuation F Γ} (h : CompatibleRayValuationFamily α X Y Z zp
        grading3 gradedLift OperatorModel w)
    (r : PadicAlgCl p) (d : Option (Option (UnitResidueClass p))) :
    secondaryOrder (w d (X / Y - algebraMap (PadicAlgCl p) F r)) = linearFactorOrder r d := by
  have hz : X / Y - algebraMap (PadicAlgCl p) F r ≠ 0 := fun h0 =>
    h.degree_blockSum_ge.free (by rw [sub_eq_zero.mp h0]; exact isAlgebraic_algebraMap r)
  rcases d with _ | _ | q
  · exact graded_lift_direction_bound grading3 (w none) h.optimal_subvariety_chart.1 r hz
  · obtain ⟨hl, ho⟩ := growth_lift_ratio_order h
    simp only [linearFactorOrder]
    have hX : X / Y ≠ 0 := by
      intro h0
      apply h.degree_blockSum_ge.free
      rw [h0]
      exact isAlgebraic_zero
    have hs0 : w (some none) (X / Y) ≠ 0 := (Valuation.ne_zero_iff _).mpr hX
    have hs1 : 1 < w (some none) (X / Y) :=
      (one_lt_iff_dim_order _ hs0).mpr (Or.inr ⟨hl, by omega⟩)
    split_ifs with hr
    · have hlt : w (some none) (algebraMap (PadicAlgCl p) F r) < w (some none) (X / Y) := by
        by_cases hrZeroCond : r = 0
        · rw [hrZeroCond, map_zero, map_zero]
          exact lt_trans zero_lt_one hs1
        · obtain ⟨cl, co⟩ := graded_lift_derivation_bound gradedLift false _ h.hWPrev.1 r hrZeroCond
          have hn : w (some none) (algebraMap (PadicAlgCl p) F r) ≠ 0 :=
            (Valuation.ne_zero_iff _).mpr (by simpa using hrZeroCond)
          refine lt_of_le_of_lt (not_lt.mp fun h1 => ?_) hs1
          rcases (one_lt_iff_dim_order _ hn).mp h1 with h' | ⟨_, h'⟩
          · rw [cl] at h'
            linarith [Real.log_nonpos (norm_nonneg r) hr]
          · rw [co] at h'
            exact lt_irrefl _ h'
      rw [Valuation.map_sub_eq_of_lt_left _ hlt, ho]
    · push Not at hr
      have hrZeroCond : r ≠ 0 := by
        rintro rfl
        simp at hr
        linarith
      obtain ⟨cl, co⟩ := graded_lift_derivation_bound gradedLift false _ h.hWPrev.1 r hrZeroCond
      have hn : w (some none) (algebraMap (PadicAlgCl p) F r) ≠ 0 :=
        (Valuation.ne_zero_iff _).mpr (by simpa using hrZeroCond)
      have hlt : w (some none) (X / Y) < w (some none) (algebraMap (PadicAlgCl p) F r) := by
        rw [lt_iff_dim_order_lex _ _ hs0 hn, hl, cl]
        exact Or.inl (Real.log_pos hr)
      rw [Valuation.map_sub_eq_of_lt_right _ hlt, co]
  · have e : X / Y - algebraMap (PadicAlgCl p) F r =
        (X / Y - algebraMap (PadicAlgCl p) F (rep q)) -
          algebraMap (PadicAlgCl p) F (r - rep q) := by
      rw [map_sub]
      ring
    rw [e]
    exact graded_lift_direction_bound (OperatorModel q) _ (h.hWq q).1 (r - rep q) (e ▸ hz)

theorem graded_lift_linear_factor_order {p : ℕ} [Fact p.Prime] {F : Type} [Field F]
    [Algebra (PadicAlgCl p) F]
    {l : PadicAlgCl p → PadicAlgCl p} {D : Derivation (PadicAlgCl p) F F}
    {α : PadicAlgCl p} {X Y Z zp : F} {grading3 : AdmissibleTransformation l D (X / Y) (α⁻¹ ^ 3)}
    {gradedLift : AdmissibleTransformation l D zp (α⁻¹ ^ 3)}
    {OperatorModel : ∀ q : UnitResidueClass p, AdmissibleTransformation l D (X / Y - algebraMap (PadicAlgCl p) F (rep q)) 0}
    {w : Option (Option (UnitResidueClass p)) → Valuation F Γ} (h : CompatibleRayValuationFamily α X Y Z zp
        grading3 gradedLift OperatorModel w)
    (M : Multiset (PadicAlgCl p)) :
    (M.map fun r => X / Y - algebraMap (PadicAlgCl p) F r).prod ≠ 0 ∧
      ∀ d, secondaryOrder (w d (M.map fun r => X / Y - algebraMap (PadicAlgCl p) F r).prod) =
        (M.map fun r => linearFactorOrder r d).sum := by
  induction M using Multiset.induction_on with
  | empty =>
    refine ⟨by simp, fun d => ?_⟩
    simp only [Multiset.map_zero, Multiset.prod_zero, Multiset.sum_zero, map_one]
    exact dim_order_one_eq_zero.2
  | cons a M ih =>
    simp only [Multiset.map_cons, Multiset.prod_cons, Multiset.sum_cons]
    have ha : X / Y - algebraMap (PadicAlgCl p) F a ≠ 0 := fun h0 =>
      h.degree_blockSum_ge.free (by rw [sub_eq_zero.mp h0]; exact isAlgebraic_algebraMap a)
    refine ⟨mul_ne_zero ha ih.1, fun d => ?_⟩
    rw [map_mul, (dim_order_mul2 _ _ ((Valuation.ne_zero_iff _).mpr ha)
      ((Valuation.ne_zero_iff _).mpr ih.1)).2, growth_lift_shifted_ratio_order h a d, ih.2 d]

theorem graded_lift_factor_order_sum {p : ℕ} [Fact p.Prime] {F : Type} [Field F]
    [Algebra (PadicAlgCl p) F]
    {l : PadicAlgCl p → PadicAlgCl p} {D : Derivation (PadicAlgCl p) F F}
    {α : PadicAlgCl p} {X Y Z zp : F} {grading3 : AdmissibleTransformation l D (X / Y) (α⁻¹ ^ 3)}
    {gradedLift : AdmissibleTransformation l D zp (α⁻¹ ^ 3)}
    {OperatorModel : ∀ q : UnitResidueClass p, AdmissibleTransformation l D (X / Y - algebraMap (PadicAlgCl p) F (rep q)) 0}
    {w : Option (Option (UnitResidueClass p)) → Valuation F Γ} (h : CompatibleRayValuationFamily α X Y Z zp
        grading3 gradedLift OperatorModel w)
    (P : Polynomial (PadicAlgCl p)) (hP : P ≠ 0) :
    Polynomial.aeval (X / Y) P ≠ 0 ∧ ∀ d, secondaryOrder (w d (Polynomial.aeval (X / Y) P)) =
      (P.roots.map fun r => linearFactorOrder r d).sum := by
  have e : Polynomial.aeval (X / Y) P = algebraMap (PadicAlgCl p) F P.leadingCoeff *
      (P.roots.map fun r => X / Y - algebraMap (PadicAlgCl p) F r).prod := by
    conv_lhs => rw [← Polynomial.C_leadingCoeff_mul_prod_multiset_X_sub_C (p := P)
      (IsAlgClosed.card_roots_eq_natDegree (k := PadicAlgCl p))]
    rw [map_mul, Polynomial.aeval_C, map_multiset_prod, Multiset.map_map]
    congr 2
    apply Multiset.map_congr rfl
    intro r _
    simp
  have hl : P.leadingCoeff ≠ 0 := Polynomial.leadingCoeff_ne_zero.mpr hP
  have hl' : algebraMap (PadicAlgCl p) F P.leadingCoeff ≠ 0 := by simpa using hl
  obtain ⟨h0, hd⟩ := graded_lift_linear_factor_order h P.roots
  refine ⟨e ▸ mul_ne_zero hl' h0, fun d => ?_⟩
  rw [e, map_mul, (dim_order_mul2 _ _ ((Valuation.ne_zero_iff _).mpr hl')
    ((Valuation.ne_zero_iff _).mpr h0)).2, (growth_lift_projection h).2.2.2.2 d _, hd d, zero_add]

theorem multiset_factor_order_finite_sum_zero {p : ℕ} [Fact p.Prime] (M : Multiset (PadicAlgCl p)) :
    (Function.support fun d => (M.map fun r => linearFactorOrder r d).sum).Finite ∧
      ∑ᶠ d, (M.map fun r => linearFactorOrder r d).sum = 0 := by
  induction M using Multiset.induction_on with
  | empty => simp
  | cons a M ih =>
    simp only [Multiset.map_cons, Multiset.sum_cons]
    obtain ⟨hf, hs⟩ := linear_factor_order_finite_sum_zero a
    refine ⟨(hf.union ih.1).subset (Function.support_add _ _), ?_⟩
    rw [finsum_add_distrib hf ih.1, hs, ih.2, add_zero]

theorem graded_lift_polynomial_order_sum {p : ℕ} [Fact p.Prime] {F : Type} [Field F]
    [Algebra (PadicAlgCl p) F]
    {l : PadicAlgCl p → PadicAlgCl p} {D : Derivation (PadicAlgCl p) F F}
    {α : PadicAlgCl p} {X Y Z zp : F} {grading3 : AdmissibleTransformation l D (X / Y) (α⁻¹ ^ 3)}
    {gradedLift : AdmissibleTransformation l D zp (α⁻¹ ^ 3)}
    {OperatorModel : ∀ q : UnitResidueClass p, AdmissibleTransformation l D (X / Y - algebraMap (PadicAlgCl p) F (rep q)) 0}
    {w : Option (Option (UnitResidueClass p)) → Valuation F Γ} (h : CompatibleRayValuationFamily α X Y Z zp
        grading3 gradedLift OperatorModel w)
    (P Q : Polynomial (PadicAlgCl p)) (hP : P ≠ 0) (hQ : Q ≠ 0) :
    {d | secondaryOrder (w d (Polynomial.aeval (X / Y) P / Polynomial.aeval (X / Y) Q)) ≠ 0}.Finite ∧
      ∑ᶠ d, secondaryOrder (w d (Polynomial.aeval (X / Y) P / Polynomial.aeval (X / Y) Q)) = 0 := by
  obtain ⟨hP0, hNatDegEq⟩ := graded_lift_factor_order_sum h P hP
  obtain ⟨hQNonneg, hQAux⟩ := graded_lift_factor_order_sum h Q hQ
  have key : ∀ d, secondaryOrder (w d (Polynomial.aeval (X / Y) P / Polynomial.aeval (X / Y) Q)) =
      (P.roots.map fun r => linearFactorOrder r d).sum -
        (Q.roots.map fun r => linearFactorOrder r d).sum := by
    intro d
    have e : Polynomial.aeval (X / Y) P / Polynomial.aeval (X / Y) Q *
        Polynomial.aeval (X / Y) Q = Polynomial.aeval (X / Y) P := div_mul_cancel₀ _ hQNonneg
    have m := dim_order_mul2 _ _
      ((Valuation.ne_zero_iff (w d)).mpr (div_ne_zero hP0 hQNonneg))
      ((Valuation.ne_zero_iff (w d)).mpr hQNonneg)
    rw [← map_mul, e, hNatDegEq d, hQAux d] at m
    omega
  obtain ⟨f1, s1⟩ := multiset_factor_order_finite_sum_zero (p := p) P.roots
  obtain ⟨f2, s2⟩ := multiset_factor_order_finite_sum_zero (p := p) Q.roots
  constructor
  · change (Function.support fun d =>
      secondaryOrder (w d (Polynomial.aeval (X / Y) P / Polynomial.aeval (X / Y) Q))).Finite
    rw [funext key]
    exact (f1.union f2).subset (Function.support_sub _ _)
  · rw [finsum_congr key, finsum_sub_distrib f1 f2, s1, s2, sub_zero]

theorem graded_lift_rational_order_sum {p : ℕ} [Fact p.Prime] {F : Type} [Field F] [Algebra (PadicAlgCl p) F]
    {l : PadicAlgCl p → PadicAlgCl p} {D : Derivation (PadicAlgCl p) F F}
    {α : PadicAlgCl p} {X Y Z zp : F} {grading3 : AdmissibleTransformation l D (X / Y) (α⁻¹ ^ 3)} {gradedLift :
        AdmissibleTransformation l D zp (α⁻¹ ^ 3)}
    {OperatorModel : ∀ q : UnitResidueClass p, AdmissibleTransformation l D (X / Y - algebraMap (PadicAlgCl p) F (rep q)) 0}
    {w : Option (Option (UnitResidueClass p)) → Valuation F Γ} (h : CompatibleRayValuationFamily α X Y Z zp
        grading3 gradedLift OperatorModel w) :
    ∀ P Q : Polynomial (PadicAlgCl p), P ≠ 0 → Q ≠ 0 →
      {d | secondaryOrder (w d (Polynomial.aeval (X / Y) P / Polynomial.aeval (X / Y) Q)) ≠ 0}.Finite ∧
      ∑ᶠ d, secondaryOrder (w d (Polynomial.aeval (X / Y) P / Polynomial.aeval (X / Y) Q)) = 0 ∧
      ((∀ d, w d (Polynomial.aeval (X / Y) P / Polynomial.aeval (X / Y) Q) ≤ 1) →
        ∃ c : PadicAlgCl p, projectedUnitValuation w (Polynomial.aeval (X / Y) P / Polynomial.aeval (X / Y) Q -
          algebraMap (PadicAlgCl p) F c) < 1) := by
  intro P Q hP hQ
  obtain ⟨hfin, hsum⟩ := graded_lift_polynomial_order_sum h P Q hP hQ
  refine ⟨hfin, hsum, ?_⟩
  intro hle
  have hQNonneg := (graded_lift_factor_order_sum h Q hQ).1
  obtain ⟨t, ht⟩ := h.hWPrev.2.2.2 _ (hle (some none))
  refine ⟨t, ?_⟩
  by_cases hPAux : P - Polynomial.C t * Q = 0
  · have e : Polynomial.aeval (X / Y) P / Polynomial.aeval (X / Y) Q -
        algebraMap (PadicAlgCl p) F t = 0 := by
      rw [sub_eq_zero.mp hPAux, map_mul, Polynomial.aeval_C, mul_div_cancel_right₀ _ hQNonneg, sub_self]
    rw [e, map_zero]
    exact zero_lt_one
  have e : Polynomial.aeval (X / Y) P / Polynomial.aeval (X / Y) Q -
      algebraMap (PadicAlgCl p) F t =
        Polynomial.aeval (X / Y) (P - Polynomial.C t * Q) / Polynomial.aeval (X / Y) Q := by
    rw [map_sub, map_mul, Polynomial.aeval_C, sub_div, mul_div_cancel_right₀ _ hQNonneg]
  obtain ⟨hFinite, hsum'⟩ := graded_lift_polynomial_order_sum h _ Q hPAux hQ
  have hg0 : Polynomial.aeval (X / Y) P / Polynomial.aeval (X / Y) Q -
      algebraMap (PadicAlgCl p) F t ≠ 0 := by
    rw [e]
    exact div_ne_zero (graded_lift_factor_order_sum h _ hPAux).1 hQNonneg
  rw [← e] at hFinite hsum'
  set f := Polynomial.aeval (X / Y) P / Polynomial.aeval (X / Y) Q with hf
  set g := f - algebraMap (PadicAlgCl p) F t with hg
  have hE := growth_lift_valuation_unique h
  have hD := growth_lift_projection h
  by_contra hcon
  have hw0 : projectedUnitValuation w g ≠ 0 := (Valuation.ne_zero_iff _).mpr hg0
  have hL : 0 ≤ size2 (projectedUnitValuation w g) := by
    by_contra hneg
    push Not at hneg
    exact hcon ((lt_one_iff_dim_order _ hw0).mpr (Or.inl hneg))
  have hgt : w (some none) g < 1 := ht
  have hct : ∀ d, w d (algebraMap (PadicAlgCl p) F t) ≤ 1 := by
    intro d
    by_cases t0 : t = 0
    · rw [t0, map_zero, map_zero]
      exact zero_le
    have hι : algebraMap (PadicAlgCl p) F t ≠ 0 := by simpa using t0
    have hn : w d (algebraMap (PadicAlgCl p) F t) ≠ 0 := (Valuation.ne_zero_iff _).mpr hι
    have hn' : w (some none) (algebraMap (PadicAlgCl p) F t) ≠ 0 :=
      (Valuation.ne_zero_iff _).mpr hι
    have h1 : w (some none) (algebraMap (PadicAlgCl p) F t) ≤ 1 := by
      have e' : algebraMap (PadicAlgCl p) F t = f - g := by rw [hg]; ring
      rw [e']
      exact (Valuation.map_sub _ _ _).trans (max_le (hle _) hgt.le)
    have hLamBound2 : size2 (w (some none) (algebraMap (PadicAlgCl p) F t)) ≤ 0 := by
      by_contra hc
      push Not at hc
      exact not_lt.mpr h1 ((one_lt_iff_dim_order _ hn').mpr (Or.inl hc))
    refine not_lt.mp fun h2 => ?_
    rcases (one_lt_iff_dim_order _ hn).mp h2 with h' | ⟨_, h'⟩
    · rw [hE d, ← hE (some none)] at h'
      linarith
    · rw [hD.2.2.2.2 d t] at h'
      exact lt_irrefl _ h'
  have hle' : ∀ d, w d g ≤ 1 := fun d =>
    (Valuation.map_sub _ _ _).trans (max_le (hle d) (hct d))
  have hlg : ∀ d, size2 (w d g) = 0 ∧ 0 ≤ secondaryOrder (w d g) := by
    intro d
    have hn : w d g ≠ 0 := (Valuation.ne_zero_iff _).mpr hg0
    have h1 : ¬ 1 < w d g := not_lt.mpr (hle' d)
    rw [one_lt_iff_dim_order _ hn] at h1
    have hl : size2 (w d g) = 0 :=
      le_antisymm (not_lt.mp fun hc => h1 (Or.inl hc)) (by rw [hE d]; exact hL)
    exact ⟨hl, not_lt.mp fun hc => h1 (Or.inr ⟨hl, hc⟩)⟩
  have hpos : 0 < secondaryOrder (w (some none) g) := by
    have hn : w (some none) g ≠ 0 := (Valuation.ne_zero_iff _).mpr hg0
    rcases (lt_one_iff_dim_order _ hn).mp hgt with h' | ⟨_, h'⟩
    · linarith [(hlg (some none)).1]
    · exact h'
  have hFrameEstimate : (Function.support fun d => secondaryOrder (w d g)).Finite := hFinite
  rw [finsum_eq_sum _ hFrameEstimate] at hsum'
  have hmem : some none ∈ hFrameEstimate.toFinset := hFrameEstimate.mem_toFinset.mpr (ne_of_gt hpos)
  have := Finset.single_le_sum (f := fun d => secondaryOrder (w d g)) (fun d _ => (hlg d).2) hmem
  simp only at this
  omega

theorem dim_neg_of_order_zero_lt_one {γ : Γ} (h0 : γ ≠ 0) (reduction_main2 : secondaryOrder γ = 0) (h1 : γ < 1) : size2 γ < 0 := by
  induction γ using WithZero.recZeroCoe with
  | zero => exact absurd rfl h0
  | coe a =>
    have hOrderCoord : (ofLex (Multiplicative.toAdd a)).2 = 0 := by simpa [secondaryOrder] using reduction_main2
    simp only [size2, WithZero.coe_ne_zero, WithZero.unzero_coe] at ⊢
    rw [← WithZero.coe_one, WithZero.coe_lt_coe, ← Multiplicative.toAdd_lt, toAdd_one,
      Prod.Lex.lt_iff] at h1
    rcases h1 with h | ⟨_, h⟩
    · simpa using h
    · simp only [ofLex_zero, Prod.snd_zero] at h
      omega

theorem lt_one_of_nonzero_dim_neg {γ : Γ} (h0 : γ ≠ 0) (hlg : size2 γ < 0) : γ < 1 := by
  induction γ using WithZero.recZeroCoe with
  | zero => exact absurd rfl h0
  | coe a =>
    simp only [size2, WithZero.coe_ne_zero, WithZero.unzero_coe] at hlg
    rw [← WithZero.coe_one, WithZero.coe_lt_coe, ← Multiplicative.toAdd_lt, toAdd_one,
      Prod.Lex.lt_iff]
    left
    simpa using hlg

theorem graded_lift_strict_dim_bound {p : ℕ} [Fact p.Prime] {F : Type} [Field F]
    [Algebra (PadicAlgCl p) F] {l : PadicAlgCl p → PadicAlgCl p}
    {D : Derivation (PadicAlgCl p) F F} {α : PadicAlgCl p} {X Y Z zp : F}
    {grading3 : AdmissibleTransformation l D (X / Y) (α⁻¹ ^ 3)} {gradedLift : AdmissibleTransformation l D zp (α⁻¹ ^ 3)}
    {OperatorModel : ∀ q : UnitResidueClass p, AdmissibleTransformation l D (X / Y - algebraMap (PadicAlgCl p) F (rep q)) 0}
    {w : Option (Option (UnitResidueClass p)) → Valuation F Γ} (h : CompatibleRayValuationFamily α X Y Z zp
        grading3 gradedLift OperatorModel w)
    (g : F) (hg : g ≠ 0) :
    ∃ P Q : Polynomial (PadicAlgCl p), P ≠ 0 ∧ Q ≠ 0 ∧
      Polynomial.aeval (X / Y) P / Polynomial.aeval (X / Y) Q ≠ 0 ∧
      projectedUnitValuation w (g / (Polynomial.aeval (X / Y) P / Polynomial.aeval (X / Y) Q) - 1) < 1 ∧
      ∀ d, w d g = w d (Polynomial.aeval (X / Y) P / Polynomial.aeval (X / Y) Q) := by
  obtain ⟨P, Q, hP, hQ, hlt⟩ := graded_lift_polynomial_bound h g hg
  set r := Polynomial.aeval (X / Y) P / Polynomial.aeval (X / Y) Q with hrDef
  have hgr : g * Polynomial.aeval (X / Y) Q / Polynomial.aeval (X / Y) P = g / r := by
    rw [hrDef, div_div_eq_mul_div]
  rw [hgr] at hlt
  have hr : r ≠ 0 := by
    intro hr0
    rw [hr0, div_zero, zero_sub, Valuation.map_neg, Valuation.map_one] at hlt
    exact lt_irrefl _ hlt
  refine ⟨P, Q, hP, hQ, hr, hlt, fun d => ?_⟩
  by_cases hu : g / r - 1 = 0
  · rw [sub_eq_zero, div_eq_one_iff_eq hr] at hu
    rw [hu]
  · have hneg := dim_neg_of_order_zero_lt_one ((Valuation.ne_zero_iff _).2 hu)
      ((growth_lift_projection h).2.1 _) hlt
    have hd : w d (g / r - 1) < 1 :=
      lt_one_of_nonzero_dim_neg ((Valuation.ne_zero_iff _).2 hu) (by rw [growth_lift_valuation_unique h]; exact hneg)
    have h1 : w d (g / r) = 1 := by
      have : g / r = (g / r - 1) + 1 := by ring
      rw [this, Valuation.map_add_eq_of_lt_right _ (by rwa [Valuation.map_one]),
        Valuation.map_one]
    calc w d g = w d (g / r * r) := by rw [div_mul_cancel₀ _ hr]
      _ = w d r := by rw [Valuation.map_mul, h1, one_mul]

theorem graded_lift_strict_valuation_bound {p : ℕ} [Fact p.Prime] {F : Type} [Field F] [Algebra (PadicAlgCl p) F]
    {l : PadicAlgCl p → PadicAlgCl p} {D : Derivation (PadicAlgCl p) F F}
    {α : PadicAlgCl p} {X Y Z zp : F} {grading3 : AdmissibleTransformation l D (X / Y) (α⁻¹ ^ 3)} {gradedLift :
        AdmissibleTransformation l D zp (α⁻¹ ^ 3)}
    {OperatorModel : ∀ q : UnitResidueClass p, AdmissibleTransformation l D (X / Y - algebraMap (PadicAlgCl p) F (rep q)) 0}
    {w : Option (Option (UnitResidueClass p)) → Valuation F Γ} (h : CompatibleRayValuationFamily α X Y Z zp
        grading3 gradedLift OperatorModel w) :
    (∀ g, {d | secondaryOrder (w d g) ≠ 0}.Finite) ∧ (∀ g, ∑ᶠ d, secondaryOrder (w d g) = 0) ∧
    ∀ g, (∀ d, w d g ≤ 1) → ∃ c : PadicAlgCl p, projectedUnitValuation w (g - algebraMap (PadicAlgCl p) F c) < 1 := by
  refine ⟨fun g => ?_, fun g => ?_, fun g hg => ?_⟩
  · by_cases hg : g = 0
    · subst hg; simp [secondaryOrder]
    · obtain ⟨P, Q, hP, hQ, -, -, hw⟩ := graded_lift_strict_dim_bound h g hg
      simp_rw [hw]
      exact (graded_lift_rational_order_sum h P Q hP hQ).1
  · by_cases hg : g = 0
    · subst hg; simp [secondaryOrder]
    · obtain ⟨P, Q, hP, hQ, -, -, hw⟩ := graded_lift_strict_dim_bound h g hg
      simp_rw [hw]
      exact (graded_lift_rational_order_sum h P Q hP hQ).2.1
  · by_cases hg0 : g = 0
    · exact ⟨0, by simp [hg0]⟩
    obtain ⟨P, Q, hP, hQ, hr, hlt, hw⟩ := graded_lift_strict_dim_bound h g hg0
    set r := Polynomial.aeval (X / Y) P / Polynomial.aeval (X / Y) Q with hrDef
    have hr1 : ∀ d, w d r ≤ 1 := fun d => by rw [← hw d]; exact hg d
    obtain ⟨c, hc⟩ := (graded_lift_rational_order_sum h P Q hP hQ).2.2 hr1
    have hZero17 : projectedUnitValuation w r ≤ 1 := by
      show proj (w (some (some (unitResidueOne p))) r) ≤ 1
      calc proj (w (some (some (unitResidueOne p))) r) ≤ proj 1 := proj_monotone (hr1 _)
        _ = 1 := map_one proj
    have hgr : projectedUnitValuation w (g - r) < 1 := by
      have : g - r = (g / r - 1) * r := by rw [sub_mul, div_mul_cancel₀ _ hr, one_mul]
      rw [this, Valuation.map_mul]
      exact lt_of_le_of_lt (mul_le_of_le_one_right' hZero17) hlt
    refine ⟨c, ?_⟩
    have : g - algebraMap (PadicAlgCl p) F c = (g - r) + (r - algebraMap (PadicAlgCl p) F c) := by
      ring
    rw [this]
    exact Valuation.map_add_lt _ hgr hc

theorem dim_order_coe2 (x : Multiplicative (ℝ ×ₗ ℤ)) :
    size2 (x : Γ) = (ofLex (Multiplicative.toAdd x)).1 ∧
      secondaryOrder (x : Γ) = -(ofLex (Multiplicative.toAdd x)).2 := by
  constructor <;> simp [size2, secondaryOrder]

theorem valuation_order_zero6 : secondaryOrder (0 : Γ) = 0 := by simp [secondaryOrder]

theorem order_one2 : secondaryOrder (1 : Γ) = 0 := by
  rw [← WithZero.coe_one, (dim_order_coe2 1).2]
  simp

theorem lt_one_of_dim_zero_order_pos3 {γ : Γ} (hl : size2 γ = 0) (ho : 0 < secondaryOrder γ) : γ < 1 := by
  have hγ : γ ≠ 0 := by
    rintro rfl
    rw [valuation_order_zero6] at ho
    exact lt_irrefl _ ho
  obtain ⟨x, rfl⟩ := WithZero.ne_zero_iff_exists.mp hγ
  rw [(dim_order_coe2 x).1] at hl
  rw [(dim_order_coe2 x).2] at ho
  rw [← WithZero.coe_one, WithZero.coe_lt_coe, ← Multiplicative.toAdd_lt, toAdd_one,
    Prod.Lex.lt_iff]
  right
  simp only [ofLex_zero, Prod.fst_zero, Prod.snd_zero]
  exact ⟨hl, by omega⟩

theorem place_constant_order {p : ℕ} [Fact p.Prime] {F : Type} [Field F] [Algebra (PadicAlgCl p) F]
    {u : Valuation F Γ} (hu : IsGeometricValuation (PadicAlgCl p) u) {c : PadicAlgCl p} (hc : c ≠ 0) :
    u (algebraMap (PadicAlgCl p) F c) = 1 := by
  have hNonzero : u (algebraMap (PadicAlgCl p) F c) ≠ 0 :=
    (Valuation.ne_zero_iff u).mpr ((map_ne_zero (algebraMap (PadicAlgCl p) F)).mpr hc)
  have hl := hu.1 (algebraMap (PadicAlgCl p) F c)
  have ho := hu.2 c
  obtain ⟨x, hx⟩ := WithZero.ne_zero_iff_exists.mp hNonzero
  rw [← hx] at hl ho ⊢
  rw [(dim_order_coe2 x).1] at hl
  rw [(dim_order_coe2 x).2, neg_eq_zero] at ho
  have h0 : Multiplicative.toAdd x = 0 := by
    apply ofLex.injective
    ext
    · simpa using hl
    · simpa using ho
  rw [show x = 1 from Multiplicative.toAdd.injective (by simpa using h0)]
  rfl

theorem place_ratio_order {p : ℕ} [Fact p.Prime] {F : Type} [Field F] [Algebra (PadicAlgCl p) F]
    {u : Valuation F Γ} (hu : IsGeometricValuation (PadicAlgCl p) u) {s : F} {s0 : PadicAlgCl p}
    (hs : u (s - algebraMap (PadicAlgCl p) F s0) < 1) (P : Polynomial (PadicAlgCl p)) :
    u (Polynomial.aeval s P) ≤ 1 := by
  have hc : ∀ c : PadicAlgCl p, u (algebraMap (PadicAlgCl p) F c) ≤ 1 := by
    intro c
    by_cases h : c = 0
    · rw [h, map_zero, map_zero]
      exact zero_le
    · rw [place_constant_order hu h]
  have hs1 : u s ≤ 1 := by
    have : s = (s - algebraMap (PadicAlgCl p) F s0) + algebraMap (PadicAlgCl p) F s0 := by ring
    rw [this]
    exact (Valuation.map_add u _ _).trans (max_le hs.le (hc s0))
  rw [Polynomial.aeval_eq_sum_range]
  refine Valuation.map_sum_le u fun i _ => ?_
  rw [Algebra.smul_def, map_mul, map_pow]
  exact mul_le_one' (hc _) (pow_le_one' hs1 _)

theorem place_residue_estimate {p : ℕ} [Fact p.Prime] {F : Type} [Field F] [Algebra (PadicAlgCl p) F]
    {u : Valuation F Γ} (hu : IsGeometricValuation (PadicAlgCl p) u) {s : F} {s0 : PadicAlgCl p}
    (hs : u (s - algebraMap (PadicAlgCl p) F s0) < 1) (P : Polynomial (PadicAlgCl p))
    (hP : P.eval s0 ≠ 0) : u (Polynomial.aeval s P) = 1 := by
  obtain ⟨Q, hQ⟩ := Polynomial.X_sub_C_dvd_sub_C_eval (a := s0) (p := P)
  have hPQ : Polynomial.aeval s P = (s - algebraMap (PadicAlgCl p) F s0) * Polynomial.aeval s Q +
      algebraMap (PadicAlgCl p) F (P.eval s0) := by
    have h2 : P = (Polynomial.X - Polynomial.C s0) * Q + Polynomial.C (P.eval s0) := by
      rw [← hQ]; ring
    conv_lhs => rw [h2]
    simp [map_add, map_mul, map_sub, Polynomial.aeval_X, Polynomial.aeval_C]
  rw [hPQ, Valuation.map_add_eq_of_lt_right, place_constant_order hu hP]
  rw [place_constant_order hu hP, map_mul]
  exact lt_of_le_of_lt (mul_le_of_le_one_right' (place_ratio_order hu hs Q)) hs

theorem finite_extension_of_finrank {p : ℕ} [Fact p.Prime] {F : Type} [Field F] [Algebra (PadicAlgCl p) F]
    {s : F} (hd : Module.finrank (IntermediateField.adjoin (PadicAlgCl p) {s}) F = 3)
    {g : F} (hg : g ≠ 0) :
    ∃ (n : ℕ) (A : ℕ → Polynomial (PadicAlgCl p)), A 0 ≠ 0 ∧ A n ≠ 0 ∧
      ∑ k ∈ Finset.range (n + 1), Polynomial.aeval s (A k) * g ^ k = 0 := by
  classical
  set E := IntermediateField.adjoin (PadicAlgCl p) {s} with hE
  have : Module.Finite E F := Module.finite_of_finrank_pos (by rw [hd]; norm_num)
  have hint : IsIntegral E g := IsIntegral.of_finite E g
  set P := minpoly E g with hP
  set n := P.natDegree with hn
  have hc : ∀ k, ∃ r t : Polynomial (PadicAlgCl p), Polynomial.aeval s t ≠ 0 ∧
      ((P.coeff k : E) : F) = Polynomial.aeval s r / Polynomial.aeval s t := by
    intro k
    obtain ⟨r, t, h⟩ :=
      (IntermediateField.mem_adjoin_simple_iff (F := PadicAlgCl p) ((P.coeff k : E) : F)).mp
        (P.coeff k).2
    by_cases ht : Polynomial.aeval s t = 0
    · exact ⟨0, 1, by simp, by rw [h, ht]; simp⟩
    · exact ⟨r, t, ht, h⟩
  choose r t ht hrNeTop using hc
  have hT : Polynomial.aeval s (∏ i ∈ Finset.range (n + 1), t i) ≠ 0 := by
    rw [map_prod]
    exact Finset.prod_ne_zero_iff.mpr fun i _ => ht i
  have hA : ∀ k ∈ Finset.range (n + 1),
      Polynomial.aeval s (r k * ∏ i ∈ (Finset.range (n + 1)).erase k, t i) =
        ((P.coeff k : E) : F) * Polynomial.aeval s (∏ i ∈ Finset.range (n + 1), t i) := by
    intro k hk
    rw [← Finset.mul_prod_erase (Finset.range (n + 1)) t hk, hrNeTop k, map_mul, map_mul,
      div_mul_eq_mul_div, eq_div_iff (ht k)]
    ring
  refine ⟨n, fun k => r k * ∏ i ∈ (Finset.range (n + 1)).erase k, t i, ?_, ?_, ?_⟩
  · intro h0
    beta_reduce at h0
    have h1 := hA 0 (by simp)
    rw [h0, map_zero] at h1
    have hc0 : P.coeff 0 ≠ 0 := minpoly.coeff_zero_ne_zero hint hg
    exact mul_ne_zero (fun h => hc0 (by exact_mod_cast h)) hT h1.symm
  · intro h0
    beta_reduce at h0
    have h1 := hA n (by simp)
    rw [h0, map_zero] at h1
    have hc1 : P.coeff n = 1 := (minpoly.monic hint).coeff_natDegree
    rw [hc1] at h1
    simp only [OneMemClass.coe_one, one_mul] at h1
    exact hT h1.symm
  · calc ∑ k ∈ Finset.range (n + 1),
          Polynomial.aeval s (r k * ∏ i ∈ (Finset.range (n + 1)).erase k, t i) * g ^ k
        = ∑ k ∈ Finset.range (n + 1),
            Polynomial.aeval s (∏ i ∈ Finset.range (n + 1), t i) * (P.coeff k • g ^ k) :=
          Finset.sum_congr rfl fun k hk => by
            rw [hA k hk, Algebra.smul_def, IntermediateField.algebraMap_apply]; ring
      _ = Polynomial.aeval s (∏ i ∈ Finset.range (n + 1), t i) * Polynomial.aeval g P := by
          rw [← Finset.mul_sum, Polynomial.aeval_eq_sum_range (p := P), ← hn]
      _ = 0 := by rw [hP, minpoly.aeval, mul_zero]

theorem place_extension_order_bound {p : ℕ} [Fact p.Prime] {F : Type} [Field F] [Algebra (PadicAlgCl p) F]
    {u : Valuation F Γ} (hu : IsGeometricValuation (PadicAlgCl p) u) {s : F} {s0 : PadicAlgCl p}
    (hs : u (s - algebraMap (PadicAlgCl p) F s0) < 1) {g : F} {n : ℕ}
    {A : ℕ → Polynomial (PadicAlgCl p)}
    (hsum : ∑ k ∈ Finset.range (n + 1), Polynomial.aeval s (A k) * g ^ k = 0)
    (reduction_main2 : secondaryOrder (u g) ≠ 0) : (A 0 * A n).IsRoot s0 := by
  by_contra hr
  simp only [Polynomial.IsRoot.def, Polynomial.eval_mul, mul_eq_zero, not_or] at hr
  have h1 : u g ≠ 1 := fun h => reduction_main2 (by rw [h]; exact order_one2)
  rcases lt_or_gt_of_ne h1 with hlt | hgt
  · have hWitness : u (∑ k ∈ Finset.range (n + 1), Polynomial.aeval s (A k) * g ^ k) = 1 := by
      rw [Finset.sum_range_succ', pow_zero, mul_one, Valuation.map_add_eq_of_lt_right,
        place_residue_estimate hu hs _ hr.1]
      rw [place_residue_estimate hu hs _ hr.1]
      refine Valuation.map_sum_lt u one_ne_zero fun k _ => ?_
      rw [map_mul, map_pow]
      exact lt_of_le_of_lt (mul_le_of_le_one_left' (place_ratio_order hu hs _))
        (pow_lt_one₀ zero_le hlt (Nat.succ_ne_zero k))
    rw [hsum, map_zero] at hWitness
    exact zero_ne_one hWitness
  · have hg0 : u g ≠ 0 := ne_of_gt (lt_trans zero_lt_one hgt)
    have hWitness : u (∑ k ∈ Finset.range (n + 1), Polynomial.aeval s (A k) * g ^ k) = u g ^ n := by
      rw [Finset.sum_range_succ, Valuation.map_add_eq_of_lt_right, map_mul, map_pow,
        place_residue_estimate hu hs _ hr.2, one_mul]
      rw [map_mul, map_pow, place_residue_estimate hu hs _ hr.2, one_mul]
      refine Valuation.map_sum_lt u (pow_ne_zero _ hg0) fun k hk => ?_
      rw [map_mul, map_pow]
      exact lt_of_le_of_lt (mul_le_of_le_one_left' (place_ratio_order hu hs _))
        (pow_lt_pow_right₀ hgt (Finset.mem_range.mp hk))
    rw [hsum, map_zero] at hWitness
    exact pow_ne_zero _ hg0 hWitness.symm

theorem graded_lift_place_bound {p : ℕ} [Fact p.Prime] {F : Type} [Field F] [Algebra (PadicAlgCl p) F]
    {l : PadicAlgCl p → PadicAlgCl p} {D : Derivation (PadicAlgCl p) F F}
    {α : PadicAlgCl p} {v : Fin 3 → F} {grading3 : ∀ j : Fin 3, AdmissibleTransformation l D (v j / v (j + 1)) (α⁻¹ ^ 3)}
    {OperatorModel : ∀ (j : Fin 3) (q : UnitResidueClass p), AdmissibleTransformation l D (v j / v (j + 1) -
        algebraMap (PadicAlgCl p) F (rep (p := p) q)) 0}
    (h : StructuralData α v grading3 OperatorModel) :
    ∀ g : F, {i | ∃ a, InOpenDiscOrAnnulus (ratioScale α i) a ∧
        secondaryOrder ((IsGradedLift grading3 OperatorModel i).u a g) ≠ 0}.Finite := by
  intro g
  classical
  by_cases hg : g = 0
  · refine Set.Finite.subset Set.finite_empty ?_
    rintro i ⟨a, -, h⟩
    rw [hg, map_zero] at h
    exact h valuation_order_zero6
  have hrel : ∀ j : Fin 3, ∃ (n : ℕ) (A : ℕ → Polynomial (PadicAlgCl p)), A 0 ≠ 0 ∧ A n ≠ 0 ∧
      ∑ k ∈ Finset.range (n + 1), Polynomial.aeval (v j / v (j + 1)) (A k) * g ^ k = 0 :=
    fun j => finite_extension_of_finrank (h.degree_blockSum_ge j).deg hg
  choose n A hNonneg hAn hsum using hrel
  let B : Finset (PadicAlgCl p) :=
    Finset.univ.biUnion fun j : Fin 3 => (A j 0 * A j (n j)).roots.toFinset
  let cls : PadicAlgCl p → UnitResidueClass p := fun x =>
    if hx : ‖x‖ = 1 then Quotient.mk (unitResidueSetoid p) ⟨x, hx⟩ else unitResidueOne p
  let f : Fin 3 × Option (PadicAlgCl p) → Fin 3 × Option (UnitResidueClass p) := fun i => (i.1, i.2.map cls)
  refine (Finset.finite_toSet
    ((Finset.univ ×ˢ insert none (B.image some)).image f)).subset ?_
  rintro ⟨j, o⟩ ⟨a, ha, reduction_main2⟩
  rw [Finset.coe_image, Set.mem_image]
  cases o with
  | none => exact ⟨(j, none), by simp, rfl⟩
  | some q =>
    change InOpenDiscOrAnnulus 0 a at ha
    change secondaryOrder ((OperatorModel j q).u a g) ≠ 0 at reduction_main2
    obtain ⟨hLabelBound, hValEq⟩ := (OperatorModel j q).place a ha
    have hs : (OperatorModel j q).u a (v j / v (j + 1) - algebraMap (PadicAlgCl p) F (rep q + a)) < 1 := by
      have he : v j / v (j + 1) - algebraMap (PadicAlgCl p) F (rep q + a) =
          v j / v (j + 1) - algebraMap (PadicAlgCl p) F (rep q) -
            algebraMap (PadicAlgCl p) F a := by
        rw [map_add]; ring
      rw [he]
      exact lt_one_of_dim_zero_order_pos3 (hLabelBound.1 _) (by rw [hValEq]; norm_num)
    have hRoot5 := place_extension_order_bound hLabelBound hs (hsum j) reduction_main2
    have hmem : rep q + a ∈ B := Finset.mem_biUnion.mpr ⟨j, Finset.mem_univ _,
      Multiset.mem_toFinset.mpr ((Polynomial.mem_roots (mul_ne_zero (hNonneg j) (hAn j))).mpr hRoot5)⟩
    refine ⟨(j, some (rep q + a)), by simp [hmem], ?_⟩
    have hA7 : ‖a‖ < 1 := ha.1
    have hq := norm_rep q
    have hn1 : ‖rep q + a‖ = 1 := by
      have h1 := IsUltrametricDist.norm_add_le_max (rep q) a
      have h2 := IsUltrametricDist.norm_add_le_max (rep q + a) (-a)
      rw [add_neg_cancel_right, norm_neg, hq] at h2
      rw [hq] at h1
      apply le_antisymm
      · exact h1.trans (max_le le_rfl hA7.le)
      · rcases le_max_iff.mp h2 with h | h
        · exact h
        · exact absurd (lt_of_le_of_lt h hA7) (lt_irrefl _)
    have hc0 : cls (rep q + a) = Quotient.mk (unitResidueSetoid p) ⟨rep q + a, hn1⟩ := dif_pos hn1
    have hc : cls (rep q + a) = q := by
      rw [hc0]
      refine (Quotient.sound (s := unitResidueSetoid p) ?_).trans (Quotient.out_eq q)
      show ‖(rep q + a) - rep q‖ < 1
      rw [add_sub_cancel_left]
      exact hA7
    show (j, some (cls (rep q + a))) = (j, some q)
    rw [hc]

theorem eq_one_of_dim_order_zero6 {γ : Γ} (h0 : γ ≠ 0) (hl : size2 γ = 0) (ho : secondaryOrder γ = 0) : γ = 1 := by
  induction γ using WithZero.recZeroCoe with
  | zero => exact absurd rfl h0
  | coe g =>
    simp only [size2, secondaryOrder, WithZero.coe_ne_zero, ↓reduceDIte, WithZero.unzero_coe] at hl ho
    have h2 : ofLex (Multiplicative.toAdd g) = (0, 0) := Prod.ext hl (by simpa using ho)
    have hg : g = 1 := by
      apply Multiplicative.toAdd.injective
      apply ofLex.injective
      rw [h2]
      rfl
    rw [hg]
    rfl

theorem valuation_order_one_eq_zero : secondaryOrder (1 : Γ) = 0 := by
  simp [secondaryOrder]
  rfl

theorem valuation_order_zero_eq_zero : secondaryOrder (0 : Γ) = 0 := by
  simp [secondaryOrder]

theorem place_map_ne_zero_eq_one {K F : Type} [Field K] [Field F] [Algebra K F] {u : Valuation F Γ}
    (hu : IsGeometricValuation K u) {c : K} (hc : c ≠ 0) : u (algebraMap K F c) = 1 :=
  eq_one_of_dim_order_zero6 (by simpa using hc) (hu.1 _) (hu.2 c)

theorem place_map_le_one {K F : Type} [Field K] [Field F] [Algebra K F]
    {u : Valuation F Γ} (hu : IsGeometricValuation K u) (c : K) : u (algebraMap K F c) ≤ 1 := by
  by_cases hc : c = 0
  · simp [hc]
  · exact (place_map_ne_zero_eq_one hu hc).le

theorem eq_zero_of_place_map_lt_one {K F : Type} [Field K] [Field F] [Algebra K F]
    {u : Valuation F Γ} (hu : IsGeometricValuation K u) {c : K} (h : u (algebraMap K F c) < 1) : c = 0 := by
  by_contra hc
  rw [place_map_ne_zero_eq_one hu hc] at h
  exact lt_irrefl _ h

theorem place_exists_residue {K F : Type} [Field K] [IsAlgClosed K] [Field F] [Algebra K F]
    {u : Valuation F Γ} (hu : IsGeometricValuation K u) {g : F} (hg : u g ≤ 1) :
    ∀ (n : ℕ) (P : Polynomial K), P.natDegree = n → P ≠ 0 → u (Polynomial.aeval g P) < 1 →
      ∃ r : K, u (g - algebraMap K F r) < 1 := by
  intro n
  induction n with
  | zero =>
    intro P hn hP hlt
    rw [Polynomial.natDegree_eq_zero] at hn
    obtain ⟨c, rfl⟩ := hn
    simp only [Polynomial.aeval_C] at hlt
    have hc : c ≠ 0 := by rintro rfl; simp at hP
    exact absurd hlt (by rw [place_map_ne_zero_eq_one hu hc]; exact lt_irrefl _)
  | succ n ih =>
    intro P hn hP hlt
    obtain ⟨r, hr⟩ := IsAlgClosed.exists_root P (by
      rw [Polynomial.degree_eq_natDegree hP, hn]; exact_mod_cast Nat.succ_ne_zero n)
    have hmul := Polynomial.mul_divByMonic_eq_iff_isRoot.mpr hr
    by_cases h1 : u (g - algebraMap K F r) < 1
    · exact ⟨r, h1⟩
    · have hle : u (g - algebraMap K F r) ≤ 1 :=
        (Valuation.map_sub _ _ _).trans (max_le hg (place_map_le_one hu r))
      have heq : u (g - algebraMap K F r) = 1 := le_antisymm hle (not_lt.mp h1)
      have hQNonneg : P /ₘ (Polynomial.X - Polynomial.C r) ≠ 0 := by
        intro hQ
        rw [hQ, mul_zero] at hmul
        exact hP hmul.symm
      have hX : Polynomial.aeval g (Polynomial.X - Polynomial.C r) = g - algebraMap K F r := by
        simp
      refine ih _ ?_ hQNonneg ?_
      · rw [Polynomial.natDegree_divByMonic _ (Polynomial.monic_X_sub_C r), hn,
          Polynomial.natDegree_X_sub_C]
        rfl
      · rw [← hmul, map_mul, map_mul, hX, heq, one_mul] at hlt
        exact hlt

theorem place_aeval_le_one3 {K F : Type} [Field K] [Field F] [Algebra K F]
    {u : Valuation F Γ} (hu : IsGeometricValuation K u) {g : F} (hg : u g ≤ 1) (P : Polynomial K) :
    u (Polynomial.aeval g P) ≤ 1 := by
  rw [Polynomial.aeval_eq_sum_range]
  apply Valuation.map_sum_le
  intro i _
  rw [Algebra.smul_def, map_mul, map_pow]
  exact mul_le_one' (place_map_le_one hu _) (pow_le_one' hg _)

theorem valuation_finite_extension_bound {K F : Type} [Field K] [Field F] [Algebra K F] (u : Valuation F Γ)
    (E : IntermediateField K F) [FiniteDimensional E F] (hE : ∀ e : E, e ≠ 0 → u (e : F) = 1)
    (g : F) : u g ≤ 1 := by
  by_contra hlt
  rw [not_le] at hlt
  have hint : IsIntegral E g := IsIntegral.of_finite E g
  have h0 := minpoly.aeval E g
  rw [(minpoly.monic hint).as_sum] at h0
  simp only [map_add, map_pow, Polynomial.aeval_X, map_sum, map_mul, Polynomial.aeval_C] at h0
  have hsum : u (∑ i ∈ Finset.range (minpoly E g).natDegree,
      algebraMap E F ((minpoly E g).coeff i) * g ^ i) < u g ^ (minpoly E g).natDegree := by
    apply Valuation.map_sum_lt _ (pow_ne_zero _ (ne_of_gt (lt_trans zero_lt_one hlt)))
    intro i hi
    rw [map_mul, map_pow]
    have hc : u (algebraMap E F ((minpoly E g).coeff i)) ≤ 1 := by
      by_cases h : (minpoly E g).coeff i = 0
      · simp [h]
      · exact (hE _ h).le
    calc u (algebraMap E F ((minpoly E g).coeff i)) * u g ^ i ≤ u g ^ i :=
          mul_le_of_le_one_left' hc
      _ < u g ^ (minpoly E g).natDegree := pow_lt_pow_right₀ hlt (Finset.mem_range.mp hi)
  have h1 := eq_neg_of_add_eq_zero_left h0
  rw [← map_pow, h1, Valuation.map_neg] at hsum
  exact lt_irrefl _ hsum

theorem ne_zero_and_ne_one_of_order_ne_zero {F : Type} [Field F] {u : Valuation F Γ} {g : F}
    (hg : secondaryOrder (u g) ≠ 0) : g ≠ 0 ∧ u g ≠ 1 := by
  constructor
  · rintro rfl
    rw [map_zero, valuation_order_zero_eq_zero] at hg
    exact hg rfl
  · intro h
    rw [h, valuation_order_one_eq_zero] at hg
    exact hg rfl

theorem place_residue_of_nonzero_order {K F : Type} [Field K] [IsAlgClosed K] [Field F] [Algebra K F]
    {u : Valuation F Γ} (hu : IsGeometricValuation K u) {hStepAux5 : F} (hgNeZero3 : hStepAux5 ≠ 0) (hg0 : u hStepAux5 ≠ 1) {s : F}
    (hfin : FiniteDimensional (IntermediateField.adjoin K {s}) F) (hs : u s ≤ 1) :
    ∃ b : K, u (s - algebraMap K F b) < 1 := by
  by_contra hno
  simp only [not_exists, not_lt] at hno
  have hP : ∀ P : Polynomial K, P ≠ 0 → u (Polynomial.aeval s P) = 1 := by
    intro P hP
    refine le_antisymm (place_aeval_le_one3 hu hs P) (not_lt.mp fun hlt => ?_)
    obtain ⟨b, hb⟩ := place_exists_residue hu hs _ P rfl hP hlt
    exact (not_lt.mpr (hno b)) hb
  have hE : ∀ e : IntermediateField.adjoin K {s}, e ≠ 0 → u (e : F) = 1 := by
    intro e he
    obtain ⟨r, t, hrNeTop⟩ := (IntermediateField.mem_adjoin_simple_iff K (e : F)).mp e.2
    have heBound2 : (e : F) ≠ 0 := by simpa using he
    have hr : r ≠ 0 := by rintro rfl; simp at hrNeTop; exact he hrNeTop
    have ht : t ≠ 0 := by rintro rfl; simp at hrNeTop; exact he hrNeTop
    rw [hrNeTop, map_div₀, hP r hr, hP t ht, div_one]
  have h1 := valuation_finite_extension_bound u _ hE hStepAux5
  have h2 := valuation_finite_extension_bound u _ hE hStepAux5⁻¹
  rw [map_inv₀, inv_le_one₀ (zero_lt_iff.mpr ((Valuation.ne_zero_iff u).mpr hgNeZero3))] at h2
  exact hg0 (le_antisymm h1 h2)

theorem place_residue_add {K F : Type} [Field K] [Field F] [Algebra K F]
    {u : Valuation F Γ} (hu : IsGeometricValuation K u) {g h : F} {c d : K}
    (hg : u (g - algebraMap K F c) < 1) (hh : u (h - algebraMap K F d) < 1) (hLower : u h ≤ 1) :
    u (g * h - algebraMap K F (c * d)) < 1 := by
  have e : g * h - algebraMap K F (c * d) =
      (g - algebraMap K F c) * h + algebraMap K F c * (h - algebraMap K F d) := by
    rw [map_mul]; ring
  rw [e]
  apply Valuation.map_add_lt
  · rw [map_mul]; exact mul_lt_one_of_lt_of_le hg hLower
  · rw [map_mul, mul_comm]; exact mul_lt_one_of_lt_of_le hh (place_map_le_one hu c)

theorem place_residue_mul {K F : Type} [Field K] [Field F] [Algebra K F]
    {u : Valuation F Γ} (hu : IsGeometricValuation K u) {g h : F} {c d : K}
    (hg : u (g - algebraMap K F c) < 1) (hh : u (h - algebraMap K F d) < 1) (h1 : u h = 1) :
    u (g / h - algebraMap K F (c / d)) < 1 := by
  have hd : d ≠ 0 := by
    rintro rfl
    rw [map_zero, sub_zero, h1] at hh
    exact lt_irrefl _ hh
  have hhNonneg2 : h ≠ 0 := by
    intro h0
    rw [h0, map_zero] at h1
    exact zero_ne_one h1
  have hd' : algebraMap K F d ≠ 0 := by simpa using hd
  have e : g / h - algebraMap K F (c / d) = ((g - algebraMap K F c) * algebraMap K F d
      - algebraMap K F c * (h - algebraMap K F d)) / (h * algebraMap K F d) := by
    rw [map_div₀]
    field_simp
    ring
  rw [e, map_div₀, map_mul, h1, place_map_ne_zero_eq_one hu hd, one_mul, div_one]
  apply lt_of_le_of_lt (Valuation.map_sub _ _ _)
  apply max_lt
  · rw [map_mul, place_map_ne_zero_eq_one hu hd, mul_one]; exact hg
  · rw [map_mul, mul_comm]; exact mul_lt_one_of_lt_of_le hh (place_map_le_one hu c)

theorem norm_bound_of_sum_prod_one {p : ℕ} [Fact p.Prime] {α a b c : PadicAlgCl p} (hα : 1 < ‖α‖)
    (hs : a + b + c = α) (hp : a * b * c = 1) (hb : ‖b‖ ≤ ‖a‖) (hc : ‖c‖ ≤ ‖a‖) :
    (‖b‖ < ‖α‖ ∧ ‖c‖ < ‖α‖ ∧ ‖a‖ = ‖α‖) ∨ (‖α‖ ≤ ‖b‖ ∧ ‖c‖ < ‖α‖ ∧ ‖a‖ = ‖b‖) ∨
      (‖α‖ ≤ ‖c‖ ∧ ‖b‖ < ‖α‖ ∧ ‖c‖ = ‖a‖) := by
  have hn : ‖a‖ * ‖b‖ * ‖c‖ = 1 := by rw [← norm_mul, ← norm_mul, hp, norm_one]
  have hbc : ‖b + c‖ ≤ max ‖b‖ ‖c‖ := IsUltrametricDist.norm_add_le_max _ _
  have hsum : a + (b + c) = α := by rw [← hs]; ring
  have hA : ‖α‖ ≤ ‖a‖ := by
    rw [← hsum]
    exact (IsUltrametricDist.norm_add_le_max _ _).trans
      (max_le le_rfl (hbc.trans (max_le hb hc)))
  have hNonneg6 := norm_nonneg b
  have hc0 := norm_nonneg c
  have ha0 := norm_nonneg a
  have hPowLe : ¬ (‖α‖ ≤ ‖b‖ ∧ ‖α‖ ≤ ‖c‖) := by
    rintro ⟨h1, h2⟩
    have h3 : ‖α‖ * ‖α‖ * ‖α‖ ≤ ‖a‖ * ‖b‖ * ‖c‖ :=
      mul_le_mul (mul_le_mul hA h1 (by positivity) ha0) h2 (by positivity) (by positivity)
    rw [hn] at h3
    nlinarith
  have heq : ∀ x : ℝ, ‖b + c‖ ≤ x → x < ‖a‖ → ‖a‖ = ‖α‖ := by
    intro x hx hxa
    have hlt : ‖b + c‖ < ‖a‖ := lt_of_le_of_lt hx hxa
    have h1 := IsUltrametricDist.norm_add_eq_max_of_norm_ne_norm hlt.ne'
    rw [hsum, max_eq_left hlt.le] at h1
    exact h1.symm
  by_cases h1 : ‖b‖ < ‖α‖ ∧ ‖c‖ < ‖α‖
  · left
    exact ⟨h1.1, h1.2, heq _ hbc (max_lt (h1.1.trans_le hA) (h1.2.trans_le hA))⟩
  · right
    have hCases : ‖α‖ ≤ ‖b‖ ∨ ‖α‖ ≤ ‖c‖ := by
      by_contra h
      simp only [not_or, not_le] at h
      exact h1 h
    rcases hCases with hb1 | hc1
    · left
      have hClosed4 : ‖c‖ < ‖α‖ := not_le.mp fun h => hPowLe ⟨hb1, h⟩
      refine ⟨hb1, hClosed4, ?_⟩
      by_contra hNonzero
      have hlt' : ‖b‖ < ‖a‖ := lt_of_le_of_ne hb (Ne.symm hNonzero)
      have h2 := heq _ hbc (max_lt hlt' (hClosed4.trans_le hA))
      linarith
    · right
      have hbl : ‖b‖ < ‖α‖ := not_le.mp fun h => hPowLe ⟨h, hc1⟩
      refine ⟨hc1, hbl, ?_⟩
      by_contra hNonzero
      have hlt' : ‖c‖ < ‖a‖ := lt_of_le_of_ne hc hNonzero
      have h2 := heq _ hbc (max_lt (hbl.trans_le hA) hlt')
      linarith

theorem graded_lift_residue_bound {p : ℕ} [Fact p.Prime] {F : Type} [Field F]
    [Algebra (PadicAlgCl p) F] {l : PadicAlgCl p → PadicAlgCl p}
    {D : Derivation (PadicAlgCl p) F F} {α : PadicAlgCl p} {v : Fin 3 → F}
    {grading3 : ∀ j : Fin 3, AdmissibleTransformation l D (v j / v (j + 1)) (α⁻¹ ^ 3)}
    {OperatorModel : ∀ (j : Fin 3) (q : UnitResidueClass p),
      AdmissibleTransformation l D (v j / v (j + 1) - algebraMap (PadicAlgCl p) F (rep (p := p) q)) 0}
    (h : StructuralData α v grading3 OperatorModel) {u : Valuation F Γ} (hu : IsGeometricValuation (PadicAlgCl p) u) (j : Fin 3)
    (b t : PadicAlgCl p) (hb : ‖b‖ = 1) (ht : ‖t‖ < 1)
    (hs : u (v j / v (j + 1) - algebraMap (PadicAlgCl p) F b) < 1)
    (hη : u (v (j + 2) / algebraMap (PadicAlgCl p) F α - algebraMap (PadicAlgCl p) F t) < 1) :
    ∃ i a, InOpenDiscOrAnnulus (ratioScale α i) a ∧ ∀ g, u g ≤ 1 ↔ (IsGradedLift grading3 OperatorModel i).u a g ≤ 1 := by
  have hq : ‖rep (Quotient.mk (unitResidueSetoid p) ⟨b, hb⟩) - b‖ < 1 :=
    Quotient.mk_out (s := unitResidueSetoid p) ⟨b, hb⟩
  have hIn : InOpenDiscOrAnnulus (0 : PadicAlgCl p) (b - rep (Quotient.mk (unitResidueSetoid p) ⟨b, hb⟩)) :=
    ⟨by rw [norm_sub_rev]; exact hq, Or.inl rfl⟩
  refine ⟨(j, some (Quotient.mk (unitResidueSetoid p) ⟨b, hb⟩)), _, hIn, ?_⟩
  refine (h.hDF2 j _).only _ u t hIn hu ?_ ht hη
  convert hs using 2
  rw [map_sub (algebraMap (PadicAlgCl p) F)]
  ring

theorem graded_lift_order_balance {p : ℕ} [Fact p.Prime] {F : Type} [Field F]
    [Algebra (PadicAlgCl p) F] {l : PadicAlgCl p → PadicAlgCl p}
    {D : Derivation (PadicAlgCl p) F F} {α : PadicAlgCl p} {v : Fin 3 → F}
    {grading3 : ∀ j : Fin 3, AdmissibleTransformation l D (v j / v (j + 1)) (α⁻¹ ^ 3)}
    {OperatorModel : ∀ (j : Fin 3) (q : UnitResidueClass p),
      AdmissibleTransformation l D (v j / v (j + 1) - algebraMap (PadicAlgCl p) F (rep (p := p) q)) 0}
    (h : StructuralData α v grading3 OperatorModel) {u : Valuation F Γ} (hu : IsGeometricValuation (PadicAlgCl p) u) (j : Fin 3)
    (b t : PadicAlgCl p) (hb1 : ‖b‖ < 1) (hb2 : ‖α⁻¹ ^ 3‖ < ‖b‖) (ht : ‖t‖ < 1)
    (hs : u (v j / v (j + 1) - algebraMap (PadicAlgCl p) F b) < 1)
    (hη : u (v (j + 2) / algebraMap (PadicAlgCl p) F α - algebraMap (PadicAlgCl p) F t) < 1) :
    ∃ i a, InOpenDiscOrAnnulus (ratioScale α i) a ∧ ∀ g, u g ≤ 1 ↔ (IsGradedLift grading3 OperatorModel i).u a g ≤ 1 :=
  ⟨(j, none), b, ⟨hb1, Or.inr hb2⟩, (h.hAF2 j).only b u t ⟨hb1, Or.inr hb2⟩ hu hs ht hη⟩

theorem graded_family_of_growth_lifts {p : ℕ} [Fact p.Prime] {F : Type} [Field F] [Algebra (PadicAlgCl p) F]
    {l : PadicAlgCl p → PadicAlgCl p} {D : Derivation (PadicAlgCl p) F F}
    {α : PadicAlgCl p} {v : Fin 3 → F} {grading3 : ∀ j : Fin 3, AdmissibleTransformation l D (v j / v (j + 1)) (α⁻¹ ^ 3)}
    {OperatorModel : ∀ (j : Fin 3) (q : UnitResidueClass p), AdmissibleTransformation l D (v j / v (j + 1) -
        algebraMap (PadicAlgCl p) F (rep (p := p) q)) 0}
    (h : StructuralData α v grading3 OperatorModel) :
    ∀ u, IsGeometricValuation (PadicAlgCl p) u → (∃ g, secondaryOrder (u g) ≠ 0) →
      ∃ i a, InOpenDiscOrAnnulus (ratioScale α i) a ∧ ∀ g, u g ≤ 1 ↔ (IsGradedLift grading3 OperatorModel i).u a g ≤ 1 := by
  intro u hu hnt
  obtain ⟨hStepAux5, hg0⟩ := hnt
  obtain ⟨hgNeZero3, hRatioUnit2⟩ := ne_zero_and_ne_one_of_order_ne_zero hg0
  have h3 : ∀ j : Fin 3, j + 2 + 1 = j := by decide
  have h4 : ∀ j : Fin 3, j + 2 + 2 = j + 1 := by decide
  have hα0 : α ≠ 0 := by
    rintro rfl
    have := h.hundred_le_lam
    rw [norm_zero] at this
    linarith
  have hAlphaEq7 : u (algebraMap (PadicAlgCl p) F α) = 1 := place_map_ne_zero_eq_one hu hα0
  by_cases imported_bound_spec : ∀ i, u (v i) ≤ 1
  · have hBase4 : ∀ i, u (v i) = 1 := by
      intro i
      refine le_antisymm (imported_bound_spec i) (not_lt.mp fun hlt => ?_)
      have hp := congrArg u (h.degree_blockSum_ge i).prod
      rw [map_mul, map_mul, map_one] at hp
      have h1 : u (v i) * u (v (i + 1)) * u (v (i + 2)) < 1 :=
        mul_lt_one_of_lt_of_le (mul_lt_one_of_lt_of_le hlt (imported_bound_spec _)) (imported_bound_spec _)
      rw [hp] at h1
      exact lt_irrefl _ h1
    have hRatioResidue : ∀ j : Fin 3, ∃ b : PadicAlgCl p,
        u (v j / v (j + 1) - algebraMap (PadicAlgCl p) F b) < 1 := by
      intro j
      have hfin : FiniteDimensional (IntermediateField.adjoin (PadicAlgCl p) {v j / v (j + 1)}) F :=
        Module.finite_of_finrank_pos (by rw [(h.degree_blockSum_ge j).deg]; norm_num)
      exact place_residue_of_nonzero_order hu hgNeZero3 hRatioUnit2 hfin (by rw [map_div₀, hBase4, hBase4, div_one])
    choose bs hbs using hRatioResidue
    have hres : ∀ i : Fin 3, ∃ x : PadicAlgCl p, u (v i - algebraMap (PadicAlgCl p) F x) < 1 := by
      intro i
      have hWitness : v i ^ 3 = (v i / v (i + 1)) / (v (i + 2) / v (i + 2 + 1)) := by
        have hp := (h.degree_blockSum_ge i).prod
        have h1 : v i ≠ 0 := fun h0 => by rw [h0] at hp; simp at hp
        have h2 : v (i + 1) ≠ 0 := fun h0 => by rw [h0] at hp; simp at hp
        have h2' : v (i + 2) ≠ 0 := fun h0 => by rw [h0] at hp; simp at hp
        rw [h3]
        field_simp
        linear_combination hp
      have hIneq2 : u (v i ^ 3 - algebraMap (PadicAlgCl p) F (bs i / bs (i + 2))) < 1 := by
        rw [hWitness]
        refine place_residue_mul hu (hbs i) (hbs (i + 2)) ?_
        rw [map_div₀, hBase4, hBase4, div_one]
      refine place_exists_residue hu (hBase4 i).le 3
        (Polynomial.X ^ 3 - Polynomial.C (bs i / bs (i + 2))) Polynomial.natDegree_X_pow_sub_C
        (Polynomial.X_pow_sub_C_ne_zero (by norm_num) _) ?_
      simpa using hIneq2
    choose r hr using hres
    have hSumEq24 : ∀ j : Fin 3, r j + r (j + 1) + r (j + 2) = α := by
      intro j
      have e : algebraMap (PadicAlgCl p) F (r j + r (j + 1) + r (j + 2) - α) =
          -((v j - algebraMap (PadicAlgCl p) F (r j)) +
            (v (j + 1) - algebraMap (PadicAlgCl p) F (r (j + 1))) +
            (v (j + 2) - algebraMap (PadicAlgCl p) F (r (j + 2)))) := by
        rw [map_sub, map_add, map_add, ← (h.degree_blockSum_ge j).sum]
        ring
      have hlt : u (algebraMap (PadicAlgCl p) F (r j + r (j + 1) + r (j + 2) - α)) < 1 := by
        rw [e, Valuation.map_neg]
        exact Valuation.map_add_lt _ (Valuation.map_add_lt _ (hr j) (hr _)) (hr _)
      exact sub_eq_zero.mp (eq_zero_of_place_map_lt_one hu hlt)
    have hCyclicProd : ∀ j : Fin 3, r j * r (j + 1) * r (j + 2) = 1 := by
      intro j
      have h2 := place_residue_add hu
        (place_residue_add hu (hr j) (hr (j + 1)) (imported_bound_spec _)) (hr (j + 2)) (imported_bound_spec _)
      rw [(h.degree_blockSum_ge j).prod] at h2
      have hlt : u (algebraMap (PadicAlgCl p) F (1 - r j * r (j + 1) * r (j + 2))) < 1 := by
        rw [map_sub, map_one]
        exact h2
      exact (sub_eq_zero.mp (eq_zero_of_place_map_lt_one hu hlt)).symm
    have hr0 : ∀ j, r j ≠ 0 := fun j hj => by
      have := hCyclicProd j
      rw [hj] at this
      simp at this
    have hsj : ∀ j : Fin 3, u (v j / v (j + 1) -
        algebraMap (PadicAlgCl p) F (r j / r (j + 1))) < 1 :=
      fun j => place_residue_mul hu (hr j) (hr (j + 1)) (hBase4 _)
    have hCoordEq7 : ∀ j : Fin 3, u (v (j + 2) / algebraMap (PadicAlgCl p) F α -
        algebraMap (PadicAlgCl p) F (r (j + 2) / α)) < 1 :=
      fun j => place_residue_mul hu (hr (j + 2))
        (by rw [sub_self, map_zero]; exact zero_lt_one) hAlphaEq7
    obtain ⟨m, hm⟩ := Finite.exists_max (fun i => ‖r i‖)
    have hpos : ∀ j, 0 < ‖r j‖ := fun j => norm_pos_iff.mpr (hr0 j)
    have hA : 0 < ‖α‖ := lt_trans zero_lt_one h.hundred_le_lam
    have hn : ‖r m‖ * ‖r (m + 1)‖ * ‖r (m + 2)‖ = 1 := by
      rw [← norm_mul, ← norm_mul, hCyclicProd m, norm_one]
    rcases norm_bound_of_sum_prod_one h.hundred_le_lam (hSumEq24 m) (hCyclicProd m) (hm _) (hm _) with
      ⟨hb, hc, ha⟩ | ⟨hb, hc, ha⟩ | ⟨hb, hc, ha⟩
    · refine graded_lift_order_balance h hu (m + 2) _ _ ?_ ?_ ?_ (hsj _) (hCoordEq7 _)
      · rw [norm_div, h3, div_lt_one (hpos _), ha]
        exact hc
      · rw [ha] at hn
        have hinv : ‖α‖⁻¹ = ‖r (m + 1)‖ * ‖r (m + 2)‖ :=
          inv_eq_of_mul_eq_one_right (by rw [← mul_assoc]; exact hn)
        rw [norm_div, h3, norm_pow, norm_inv, ha, div_eq_mul_inv,
          show ‖α‖⁻¹ ^ 3 = ‖α‖⁻¹ ^ 2 * ‖α‖⁻¹ by ring]
        apply mul_lt_mul_of_pos_right _ (inv_pos.mpr hA)
        rw [hinv]
        have h1 := hpos (m + 1)
        have h2 := hpos (m + 2)
        nlinarith [mul_pos (mul_pos (mul_pos h2 h2) h1) (sub_pos.mpr hb),
          congrArg (· * ‖r (m + 2)‖) hn]
      · rw [norm_div, h4, div_lt_one hA]
        exact hb
    · refine graded_lift_residue_bound h hu m _ _ ?_ ?_ (hsj _) (hCoordEq7 _)
      · rw [norm_div, ha, div_self (hpos _).ne']
      · rw [norm_div, div_lt_one hA]
        exact hc
    · refine graded_lift_residue_bound h hu (m + 2) _ _ ?_ ?_ (hsj _) (hCoordEq7 _)
      · rw [norm_div, h3, ha, div_self (hpos _).ne']
      · rw [norm_div, h4, div_lt_one hA]
        exact hc
  · rw [not_forall] at imported_bound_spec
    obtain ⟨m, hm⟩ := imported_bound_spec
    rw [not_le] at hm
    have hPowLe : ∃ j : Fin 3, 1 < u (v j) ∧ 1 < u (v (j + 1)) ∧ u (v (j + 2)) < 1 := by
      have hOff2 := (h.degree_blockSum_ge m).sum
      have hpPow := congrArg u (h.degree_blockSum_ge m).prod
      rw [map_mul, map_mul, map_one] at hpPow
      by_cases h1 : 1 < u (v (m + 1))
      · refine ⟨m, hm, h1, not_le.mp fun hle => ?_⟩
        have h5 := one_lt_mul_of_lt_of_le (one_lt_mul_of_lt_of_le hm h1.le) hle
        rw [hpPow] at h5
        exact lt_irrefl _ h5
      · by_cases h2 : 1 < u (v (m + 2))
        · refine ⟨m + 2, h2, by rw [h3]; exact hm, ?_⟩
          rw [h4]
          refine not_le.mp fun hle => ?_
          have h5 := one_lt_mul_of_lt_of_le (one_lt_mul_of_lt_of_le hm hle) h2.le
          rw [hpPow] at h5
          exact lt_irrefl _ h5
        · exfalso
          rw [not_lt] at h1 h2
          have e : v m = algebraMap (PadicAlgCl p) F α - v (m + 1) - v (m + 2) := by
            rw [← hOff2]; ring
          have hle : u (v m) ≤ 1 := by
            rw [e]
            exact (Valuation.map_sub _ _ _).trans
              (max_le ((Valuation.map_sub _ _ _).trans (max_le hAlphaEq7.le h1)) h2)
          exact absurd hm (not_lt.mpr hle)
    obtain ⟨j, hj1, hj2, hTripleBound3⟩ := hPowLe
    refine graded_lift_residue_bound h hu j (-1) 0 (by simp) (by simp) ?_ ?_
    · have hv1 : v (j + 1) ≠ 0 := by
        intro h0
        rw [h0, map_zero] at hj2
        exact absurd hj2 (not_lt.mpr zero_le)
      have e : v j / v (j + 1) - algebraMap (PadicAlgCl p) F (-1) =
          (algebraMap (PadicAlgCl p) F α - v (j + 2)) / v (j + 1) := by
        rw [← (h.degree_blockSum_ge j).sum]
        field_simp
        simp
      rw [e, map_div₀, div_lt_one₀ (lt_trans zero_lt_one hj2)]
      exact lt_of_le_of_lt ((Valuation.map_sub _ _ _).trans (max_le hAlphaEq7.le hTripleBound3.le)) hj2
    · rw [map_zero, sub_zero, map_div₀, hAlphaEq7, div_one]
      exact hTripleBound3

end ValuationLifts2

theorem cubic_growth_of_auxiliary_hypotheses : LargeParameterChartDataReduction := by
  intro hC hG hU hFAux5 p _ F _ _ D l α x y hl hd hα
  classical
  have h3 : ∀ j : Fin 3, j + 2 + 1 = j := by decide
  have h4 : ∀ j : Fin 3, j + 2 + 2 = j + 1 := by decide
  set v := ValuationLifts2.cyclicCoordinates x y with hWitness
  have hT := ValuationLifts2.split_gadget_cubic_relation hd hα
  have hE := fun j => ValuationLifts2.split_gadget_integral_polynomial (hT j) hα
  have hα0 : α ≠ 0 := by rintro rfl; norm_num at hα
  have hc0 : α⁻¹ ^ 3 ≠ 0 := pow_ne_zero _ (inv_ne_zero hα0)
  have hPow27 : α ^ 3 ≠ 27 := by
    intro h
    have h1 : ‖α ^ 3‖ = ‖(27 : PadicAlgCl p)‖ := by rw [h]
    have h2 : ‖(27 : PadicAlgCl p)‖ ≤ 1 := by
      have := IsUltrametricDist.norm_natCast_le_one (PadicAlgCl p) 27
      simpa using this
    rw [norm_pow] at h1
    have : 1 < ‖α‖ ^ 3 := one_lt_pow₀ hα (by norm_num)
    linarith
  have hFlow : RegularDerivationWithConstantKernel D := hFAux5 p F D α x y hd hPow27
  have hGAux16 : ∀ j : Fin 3, ∃ H : AdmissibleTransformation l D (v j / v (j + 1)) (α⁻¹ ^ 3),
      H.toHypotheses2.IsAdapted3 (v (j + 2) / algebraMap (PadicAlgCl p) F α) ∧
      HasCoprimeRationalUnitFactorization (v j / v (j + 1)) (α⁻¹ ^ 3) (v (j + 2) / algebraMap (PadicAlgCl p) F α) :=
    fun j => hC p F D l _ _ _ _ hl (hE j).1 (hE j).2.2
  choose grading3 hAF hAAux using hGAux16
  have hDiscr3 : ∀ (j : Fin 3) (q : ValuationLifts2.UnitResidueClass p),
      ∃ H : AdmissibleTransformation l D (v j / v (j + 1) - algebraMap (PadicAlgCl p) F (ValuationLifts2.rep (p := p) q)) 0,
      H.toHypotheses2.IsAdapted3 (v (j + 2) / algebraMap (PadicAlgCl p) F α) ∧
      HasCoprimeRationalUnitFactorization (v j / v (j + 1) - algebraMap (PadicAlgCl p) F (ValuationLifts2.rep (p :=
          p) q)) (0 : PadicAlgCl p)
        (v (j + 2) / algebraMap (PadicAlgCl p) F α) :=
    fun j q => hC p F D l _ _ _ _ hl ((hE j).2.1 _ (ValuationLifts2.norm_rep q))
      (by rw [map_sub, Derivation.map_algebraMap, sub_zero]; exact (hE j).2.2)
  choose OperatorModel hDF hDBound3 using hDiscr3
  have hW : ∀ (i : Fin 3 × Option (ValuationLifts2.UnitResidueClass p)) (b : Bool), ∃ w : Valuation F Γ,
      (b = false → ValuationLifts2.ratioScale α i ≠ 0) → ValuationLifts2.IsGrowthLift
          (ValuationLifts2.IsGradedLift grading3 OperatorModel i) b w := by
    intro i b
    by_cases hb : b = false → ValuationLifts2.ratioScale α i ≠ 0
    · obtain ⟨w, hw⟩ := hG p F D l _ _ (ValuationLifts2.IsGradedLift grading3 OperatorModel i) b hb
      exact ⟨w, fun _ => hw⟩
    · exact ⟨(hG p F D l _ _ (ValuationLifts2.IsGradedLift grading3 OperatorModel i) true (by simp)).choose, fun h => absurd h hb⟩
  choose W hW using hW
  let thetaWronskianPower : Fin 3 → Option (Option (ValuationLifts2.UnitResidueClass p)) → Valuation F Γ :=
    fun j d => W (ValuationLifts2.directionIndex j d).1 (ValuationLifts2.directionIndex j d).2
  have hALe : ∀ j : Fin 3, ValuationLifts2.CompatibleRayValuationFamily α (v j) (v (j + 1)) (v (j + 2)) (v (j + 2) / v (j + 2 + 1))
      (grading3 j) (grading3 (j + 2)) (OperatorModel j) (thetaWronskianPower j) := by
    intro j
    have hTPow5 : ValuationLifts2.CyclicCubicDifferentialModel D α (v (j + 2)) (v j) (v (j + 1)) := by
      have := hT (j + 2); rwa [h3, h4] at this
    exact
      { shiftOverlap := hl, flow := hFlow, hundred_le_lam := hα, degree_blockSum_ge := hT j, hXYZ := hTPow5
        map_algebraic_zpow := by rw [h3]
        hAF2 := hAF j, hRatioBound12 := hAAux j
        hAFPrev := by have := hAF (j + 2); rwa [h4] at this
        hAPrev := by have := hAAux (j + 2); rwa [h4] at this
        hDF2 := hDF j, hRatioSubRepBound := hDBound3 j
        optimal_subvariety_chart := hW (j, none) true (by simp)
        hWPrev := hW (j + 2, none) false (fun _ => hc0)
        hWq := fun q => hW (j, some q) true (by simp) }
  let S : Fin 3 → DirectionalValuationSystem p (PadicAlgCl p) F D := fun j =>
    { projectedUnitValuation := ValuationLifts2.projectedUnitValuation (thetaWronskianPower j)
      δ0 := (OperatorModel j (ValuationLifts2.unitResidueOne p)).δ 0
      Dir := Option (Option (ValuationLifts2.UnitResidueClass p))
      w := thetaWronskianPower j
      δ := ValuationLifts2.growthLiftIndicator (grading3 j) (grading3 (j + 2)) (OperatorModel j)
      small := (ValuationLifts2.growth_lift_projection (hALe j)).1
      real2 := (ValuationLifts2.growth_lift_projection (hALe j)).2.1
      size := ValuationLifts2.growth_lift_valuation_unique (hALe j)
      const := (ValuationLifts2.growth_lift_projection (hALe j)).2.2.2.2
      scale := (ValuationLifts2.growth_lift_projection (hALe j)).2.2.1
      value := by
        rintro (_ | _ | q)
        · exact (hALe j).optimal_subvariety_chart.2.2.2
        · exact (hALe j).hWPrev.2.2.2
        · exact ((hALe j).hWq q).2.2.2
      fin := (ValuationLifts2.graded_lift_strict_valuation_bound (hALe j)).1
      sum := (ValuationLifts2.graded_lift_strict_valuation_bound (hALe j)).2.1
      regular := (ValuationLifts2.graded_lift_strict_valuation_bound (hALe j)).2.2
      alpha_grade_zero_projection := (ValuationLifts2.growth_lift_projection (hALe j)).2.2.2.1
      ap := by
        rintro (_ | _ | q)
        · exact (hALe j).optimal_subvariety_chart.2.1
        · exact (hALe j).hWPrev.2.1
        · exact ((hALe j).hWq q).2.1
      compat := ValuationLifts2.base_indicator_path_approximation (hALe j) hU }
  have product_le_saturatedFamily : ValuationLifts2.StructuralData α v grading3 OperatorModel :=
    { shiftOverlap := hl, flow := hFlow, hundred_le_lam := hα, degree_blockSum_ge := hT, hAF2 := hAF, hRatioBound12 :=
        hAAux, hDF2 := hDF, hRatioSubRepBound := hDBound3 }
  let A : SquareStepRayCover l D :=
    { V := Fin 3
      finite := inferInstance
      root := 0
      S := S
      I := Fin 3 × Option (ValuationLifts2.UnitResidueClass p)
      z := ValuationLifts2.shiftedCyclicRatio v
      c := ValuationLifts2.ratioScale α
      H := ValuationLifts2.IsGradedLift grading3 OperatorModel
      mkLabeled := fun e => ValuationLifts2.directionIndex e.1 e.2
      inj := by
        rintro ⟨j, d⟩ ⟨j', d'⟩ h
        rcases d with _ | _ | q <;> rcases d' with _ | _ | q' <;>
          simp only [ValuationLifts2.directionIndex, Prod.mk.injEq, reduceCtorEq, and_false, and_true,
            Option.some.injEq, add_left_inj] at h
        · subst h; rfl
        · subst h; rfl
        · obtain ⟨rfl, rfl⟩ := h; rfl
      jet_block_map_eq_top := by
        rintro ⟨j, _ | q⟩ (_ | _) hb
        · exact ⟨⟨j + 1, some none⟩, by simp [ValuationLifts2.directionIndex, add_assoc, show (1 : Fin 3) + 2 = 0 from rfl]⟩
        · exact ⟨⟨j, none⟩, rfl⟩
        · exact absurd rfl (hb rfl)
        · exact ⟨⟨j, some (some q)⟩, rfl⟩
      germ := by
        rintro ⟨j, _ | _ | q⟩
        · exact ⟨(hALe j).optimal_subvariety_chart.1, rfl⟩
        · exact ⟨(hALe j).hWPrev.1, rfl⟩
        · exact ⟨((hALe j).hWq q).1, rfl⟩
      one4 := by
        rintro ⟨j, _ | q⟩
        · exact (ValuationLifts2.growth_lift_valuation_bound (l := l) (hT j) hα).1 _ (hAF j)
        · exact (ValuationLifts2.growth_lift_valuation_bound (l := l) (hT j) hα).2 _ (ValuationLifts2.norm_rep q) _ (hDF j q)
      two := by
        intro j
        refine ⟨fun b => if b then none else some none, ?_⟩
        rintro (_ | _ | q) h
        · exact ⟨true, rfl⟩
        · exact ⟨false, rfl⟩
        · exact absurd rfl h
      conn := by
        have step : ∀ j : Fin 3, ∃ d d', (ValuationLifts2.directionIndex (p := p) j d).1 =
            (ValuationLifts2.directionIndex (p := p) (j + 1) d').1 :=
          fun j => ⟨none, some none, by simp [ValuationLifts2.directionIndex, add_assoc, show (1 : Fin 3) + 2 = 0 from rfl]⟩
        intro k
        fin_cases k
        · exact Relation.ReflTransGen.refl
        · exact Relation.ReflTransGen.single (step 0)
        · exact Relation.ReflTransGen.tail (Relation.ReflTransGen.single (step 0)) (step 1)
      unmatched_card_bound_of_mixing := ValuationLifts2.graded_lift_place_bound product_le_saturatedFamily
      all := ValuationLifts2.graded_family_of_growth_lifts product_le_saturatedFamily }
  refine ⟨A, ?_⟩
  rintro ⟨j, _ | q⟩
  · exact ⟨_, _, (hE j).1, hAF j, hAAux j⟩
  · exact ⟨_, _, (hE j).2.1 _ (ValuationLifts2.norm_rep q), hDF j q, hDBound3 j q⟩

end ArithmeticCore.PadicCubicGrowth
