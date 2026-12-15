/- Reading edition
Constructs symplectic coordinates for suitable self-dual lattices, develops compatibility
of period maps with block decompositions, and bounds the size of finite torsion subgroups.
-/

import Mathlib.Data.Rat.Star
import P.ExplicitBounds.A.AlgebraicClosureOfRationalsGaloisFacts
import P.ExplicitBounds.H.HeightsDiscriminantsAndPrimitiveElements
import P.ExplicitBounds.B.BlockPeriodsAndSymplecticLatticeBases
import P.ExplicitBounds.T.ThetaTranslationFourierDecomposition
import P.ExplicitBounds.P.PeriodMapsAndRationalComplexStructures

section

section
open ArithBounds.Embedding6
namespace ArithBounds.CoordinateBoundParameters

open Matrix
variable {n : Type} [Fintype n] [DecidableEq n] {M : AlgebraicIntermediateField} [NumberField M] {E : ℚ →
    RationalAlgebraicClosure} {θ : RationalCoordinatePair n → RationalAlgebraicClosure}
  {Φ : absoluteFixingGroup M →* AddMonoid.End (RationalCoordinatePair n ⧸ integerLattice2 n)} {e : RationalAlgebraicClosure →+* ℂ}
    {Ω : Matrix n n ℂ} {c : ℂ} {l : ℕ}
  {L : AddSubgroup (RationalCoordinatePair n)} {R : Finset (RationalCoordinatePair n)} {F : RealCoordinatePair n → ℂ}

theorem exp_two_pi_i_rat_eq_one_iff (t : ℚ) : expPiI (2 * t : ℚ) = 1 ↔ ∃ z : ℤ, t = z := by
  rw [expPiI, Complex.exp_eq_one_iff]
  refine exists_congr fun z => ?_
  have : (2 * Real.pi * Complex.I : ℂ) ≠ 0 := Complex.two_pi_I_ne_zero
  rw [← Rat.cast_inj (α := ℂ)]
  push_cast
  exact ⟨fun h => mul_right_cancel₀ this (by linear_combination h),
    fun h => by linear_combination (2 * Real.pi * Complex.I : ℂ) * h⟩

noncomputable def ratSymplecticLinearMap (n : Type) [Fintype n] : RationalCoordinatePair n →ₗ[ℚ] RationalCoordinatePair n →ₗ[ℚ] ℚ :=
  LinearMap.mk₂ ℚ rationalSymplecticPairing (fun _ _ _ => by simp [rationalSymplecticPairing]; ring) (fun _ _ _ => by
    simp [rationalSymplecticPairing]; ring)
    (fun _ _ _ => by simp [rationalSymplecticPairing]; ring) (fun _ _ _ => by simp [rationalSymplecticPairing]; ring)

omit [DecidableEq n] in
theorem rat_symplectic_eq_linear_map (a b : RationalCoordinatePair n) : rationalSymplecticPairing a b = ratSymplecticLinearMap n a b := rfl

theorem mem_lattice_of_integral_pairings {a : RationalCoordinatePair n} (h : ∀ b ∈ integerLattice2 n,
    ∃ z : ℤ, rationalSymplecticPairing a b = z) : a ∈ integerLattice2 n := by
  have o : ∀ i j : n, ∃ z : ℤ, (Pi.single i 1 : n → ℚ) j = z := fun i j =>
    ⟨if j = i then 1 else 0, by simp [Pi.single_apply]⟩
  refine mem_lattice_iff_integral_coords.2 ⟨fun i => ?_, fun i => ?_⟩
  · simpa [rationalSymplecticPairing] using h (0, Pi.single i 1) (mem_lattice_iff_integral_coords.2 ⟨fun _ =>
      ⟨0, by simp⟩, o i⟩)
  · obtain ⟨z, hz⟩ :=
      h (Pi.single i 1, 0) (mem_lattice_iff_integral_coords.2 ⟨o i, fun _ => ⟨0, by simp⟩⟩)
    exact ⟨-z, by simpa [rationalSymplecticPairing, neg_eq_iff_eq_neg] using hz⟩

end ArithBounds.CoordinateBoundParameters

end

section
open ArithBounds.ThetaUniformization ArithBounds.Embedding6
namespace ArithBounds.CoordinateBoundParameters

open Matrix
variable {n : Type} [Fintype n] [DecidableEq n] {M : AlgebraicIntermediateField} [NumberField M] {E : ℚ →
    RationalAlgebraicClosure} {θ : RationalCoordinatePair n → RationalAlgebraicClosure}
  {Φ : absoluteFixingGroup M →* AddMonoid.End (RationalCoordinatePair n ⧸ integerLattice2 n)} {e : RationalAlgebraicClosure →+* ℂ}
    {Ω : Matrix n n ℂ} {c : ℂ} {l : ℕ}
  {L : AddSubgroup (RationalCoordinatePair n)} {R : Finset (RationalCoordinatePair n)} {F : RealCoordinatePair n → ℂ}
section
variable {W κ : Type} [AddCommGroup W] [Module ℚ W] {β : W →ₗ[ℚ] W →ₗ[ℚ] ℚ} {Λ : AddSubgroup W}
  [Fintype κ] [DecidableEq κ] {u v : κ → W}

structure SymplecticLatticeFamily (β : W →ₗ[ℚ] W →ₗ[ℚ] ℚ) (Λ : AddSubgroup W) (u v : κ → W) : Prop where
  pairingUU : ∀ i j, β (u i) (u j) = 0
  pairingVV : ∀ i j, β (v i) (v j) = 0
  pairingUV : ∀ i j, β (u i) (v j) = if i = j then 1 else 0
  mem : ∀ i, u i ∈ Λ ∧ v i ∈ Λ

theorem SymplecticLatticeFamily.linear_independent_sum_elim (hSkew : ∀ x y,
    β x y = -β y x) (G : SymplecticLatticeFamily β Λ u v) :
    LinearIndependent ℚ (Sum.elim u v) := by
  rw [Fintype.linearIndependent_iff]
  intro a ha i
  rw [Fintype.sum_sum_type] at ha
  rcases i with i | i
  · simpa [LinearMap.sum_apply, G.pairingVV, G.pairingUV] using congrArg (fun x => β x (v i)) ha
  · simpa [G.pairingUU, G.pairingUV] using congrArg (β (u i)) ha

theorem SymplecticLatticeFamily.extend_of_projection_ne_zero (alt : ∀ x y, β x y = -β y x) (nd : ∀ x,
    (∀ y ∈ Λ, β x y = 0) → x = 0)
    (du : ∀ a, a ∈ Λ ↔ ∀ b ∈ Λ, ∃ z : ℤ, β a b = z) (G : SymplecticLatticeFamily β Λ u v) {w : W}
      (hΛ : w ∈ Λ)
    (hw : symplecticComplementProjection β u v w ≠ 0) :
      ∃ u' v' : Option κ → W, SymplecticLatticeFamily β Λ u' v' := by
  have valuation_eq_one_iff_unit : ∀ i j, β (v i) (u j) = if j = i then -1 else 0 := fun i j => by
    rw [alt, G.pairingUV]; split_ifs <;> simp
  have trace_zero_on_real_span : ∀ w j, β (symplecticComplementProjection β u v w) (u j) = 0 ∧
    β (symplecticComplementProjection β u v w) (v j) = 0 := fun w j => by
    constructor <;> simp [symplecticComplementProjection, LinearMap.sum_apply, G.pairingUU, G.pairingVV, G.pairingUV, valuation_eq_one_iff_unit]
  have scaleChain : ∀ {a b c}, a ∈ Λ → b ∈ Λ → c ∈ Λ → β a b • c ∈ Λ := fun ha hb hc => by
    obtain ⟨z, hz⟩ := (du _).1 ha _ hb
    rw [hz, Int.cast_smul_eq_zsmul]
    exact zsmul_mem hc z
  have mem : ∀ w ∈ Λ, symplecticComplementProjection β u v w ∈ Λ := fun w hw => sub_mem hw (sub_mem
    (sum_mem fun i _ => scaleChain hw (G.mem i).2 (G.mem i).1)
    (sum_mem fun i _ => scaleChain hw (G.mem i).1 (G.mem i).2))
  have hx := trace_zero_on_real_span w
  have hx' := mem w hΛ
  generalize symplecticComplementProjection β u v w = x at hw hx hx'
  obtain ⟨d, hd⟩ := Int.subgroup_cyclic
    ((Λ.map (β x).toAddMonoidHom).comap (Int.castAddHom ℚ))
  have k : ∀ b ∈ Λ, ∃ z : ℤ, β x b = z * d := fun b hb => by
    obtain ⟨z, hz⟩ := (du _).1 hx' b hb
    obtain ⟨t, rfl⟩ := AddSubgroup.mem_closure_singleton.1 (hd.le (show z ∈ _ from ⟨b, hb, hz⟩))
    exact ⟨t, by simpa using hz⟩
  have d0 : (d : ℚ) ≠ 0 := fun e => hw (nd x fun y hy => by simpa [e] using k y hy)
  obtain ⟨y, one_le_y, y2⟩ := hd.ge (AddSubgroup.mem_closure_singleton_self d)
  replace y2 : β x y = d := y2
  have hy := trace_zero_on_real_span y
  have a : β x (symplecticComplementProjection β u v y) = d := by simp [symplecticComplementProjection, hx, y2]
  have hy' := mem y one_le_y
  generalize symplecticComplementProjection β u v y = y at hy a hy'
  have z0 : ∀ x, β x x = 0 := fun x => by have := alt x x; linarith
  have swapLabel : ∀ {x}, (∀ j, β x (u j) = 0 ∧ β x (v j) = 0) → ∀ j, β (u j) x = 0 ∧ β (v j) x = 0 :=
    fun h j => by rw [alt (u j), alt (v j)]; simp [h]
  refine ⟨fun i => i.elim ((d : ℚ)⁻¹ • x) u, fun i => i.elim y v, ?_, ?_, ?_, ?_⟩
  · rintro (_ | i) (_ | j) <;> simp [z0, hx, swapLabel hx, G.pairingUU]
  · rintro (_ | i) (_ | j) <;> simp [z0, hy, swapLabel hy, G.pairingVV]
  · rintro (_ | i) (_ | j) <;> simp [a, d0, hx, swapLabel hy, G.pairingUV]
  · rintro (_ | i)
    · refine ⟨(du _).2 fun b hb => (k b hb).imp fun z hz => ?_, hy'⟩
      simp [hz, mul_comm (z : ℚ), d0]
    · exact G.mem i

theorem exists_symplectic_family_spanning [Module.Finite ℚ W] (alt : ∀ x y, β x y = -β y x)
    (nd : ∀ x, (∀ y ∈ Λ, β x y = 0) → x = 0)
    (du : ∀ a, a ∈ Λ ↔ ∀ b ∈ Λ, ∃ z : ℤ, β a b = z) :
    ∃ (κ : Type) (_ : Fintype κ) (_ : DecidableEq κ) (u v : κ → W),
      SymplecticLatticeFamily β Λ u v ∧ ∀ w ∈ Λ, symplecticComplementProjection β u v w = 0 := by
  by_contra! h
  have key : ∀ n : ℕ, ∃ (κ : Type) (_ : Fintype κ) (_ : DecidableEq κ) (u v : κ → W),
      SymplecticLatticeFamily β Λ u v ∧ n ≤ Fintype.card κ := fun n => by
    induction n with
    | zero => exact ⟨Empty, inferInstance, inferInstance, Empty.elim, Empty.elim,
        ⟨fun i => i.elim, fun i => i.elim, fun i => i.elim, fun i => i.elim⟩, Nat.zero_le _⟩
    | succ n ih =>
      obtain ⟨κ, _, _, u, v, G, hn⟩ := ih
      obtain ⟨w, h1, h2⟩ := h κ _ _ u v G
      obtain ⟨u', v', G'⟩ := G.extend_of_projection_ne_zero alt nd du h1 h2
      exact ⟨_, inferInstance, inferInstance, u', v', G', by simpa using hn⟩
  obtain ⟨κ, _, _, u, v, G, hn⟩ := key (Module.finrank ℚ W + 1)
  have := (G.linear_independent_sum_elim alt).fintype_card_le_finrank
  rw [Fintype.card_sum] at this
  omega

end

noncomputable def standardPairBasis2 (n : Type) [Fintype n] : Module.Basis (n ⊕ n) ℚ (RationalCoordinatePair n) :=
  (Pi.basisFun ℚ n).prod (Pi.basisFun ℚ n)

def ratSymplecticForm (n : Type) [Fintype n] : LinearMap.BilinForm ℚ (RationalCoordinatePair n) :=
  LinearMap.mk₂ ℚ rationalSymplecticPairing (fun _ _ _ => by simp [rationalSymplecticPairing]; ring) (fun _ _ _ => by
    simp [rationalSymplecticPairing]; ring)
    (fun _ _ _ => by simp [rationalSymplecticPairing]; ring) fun _ _ _ => by simp [rationalSymplecticPairing]; ring

omit [DecidableEq n] in
theorem standard_pair_basis_repr (a : RationalCoordinatePair n) :
    ∀ i, (standardPairBasis2 n).repr a i = Sum.elim a.1 a.2 i := by
  rintro (i | i) <;> simp [standardPairBasis2]

theorem symplectic_standard_basis_coords (a : RationalCoordinatePair n) (i : n) :
    rationalSymplecticPairing a (standardPairBasis2 n (.inr i)) = a.1 i ∧
      rationalSymplecticPairing a (standardPairBasis2 n (.inl i)) = -a.2 i := by
  simp [standardPairBasis2, rationalSymplecticPairing, Module.Basis.prod_apply]

omit [DecidableEq n] in
theorem rat_symplectic_form_skew (a b : RationalCoordinatePair n) :
    ratSymplecticForm n a b = -ratSymplecticForm n b a := by
  simp [ratSymplecticForm, rationalSymplecticPairing, dotProduct_comm]

omit [DecidableEq n] in
theorem mem_lattice_iff_integral_repr {a : RationalCoordinatePair n} :
    a ∈ integerLattice2 n ↔ ∀ i, ∃ z : ℤ, (standardPairBasis2 n).repr a i = z := by
  simp [integerLattice2, AddSubgroup.mem_prod, AddSubgroup.mem_pi, AddSubgroup.mem_zmultiples_iff,
    standard_pair_basis_repr,
    eq_comm]

theorem standard_pair_basis_mem_lattice2 (i) : standardPairBasis2 n i ∈ integerLattice2 n :=
    mem_lattice_iff_integral_repr.2 fun j => ⟨if i = j then 1 else 0, by
  simp [Finsupp.single_apply]⟩

omit [DecidableEq n] in
theorem integral_pairing_of_mem_lattice {a b : RationalCoordinatePair n}
    (ha : a ∈ integerLattice2 n) (hb : b ∈ integerLattice2 n) : ∃ z : ℤ, rationalSymplecticPairing a b = z := by
  choose x hx using mem_lattice_iff_integral_repr.1 ha
  choose y hy using mem_lattice_iff_integral_repr.1 hb
  simp only [standard_pair_basis_repr] at hx hy
  refine ⟨∑ i, x (.inl i) * y (.inr i) - ∑ i, x (.inr i) * y (.inl i), ?_⟩
  simp [rationalSymplecticPairing, dotProduct, ← hx, ← hy]

theorem eq_zero_of_basis_pairings_zero {ι : Type} (v : Module.Basis ι ℚ (RationalCoordinatePair n))
    {a : RationalCoordinatePair n} (h : ∀ i, rationalSymplecticPairing (v i) a = 0) :
    a = 0 := by
  have : (ratSymplecticForm n).flip a = 0 := v.ext h
  have k := fun i => (rat_symplectic_form_skew a (standardPairBasis2 n i)).trans
    (congrArg Neg.neg (LinearMap.congr_fun this _))
  refine Prod.ext (funext fun i => (symplectic_standard_basis_coords a i).1.symm.trans
    ((k _).trans neg_zero))
    (funext fun i =>
      neg_eq_zero.1 ((symplectic_standard_basis_coords a i).2.symm.trans ((k _).trans neg_zero)))

end ArithBounds.CoordinateBoundParameters

end

section
open ArithBounds.Embedding6
namespace ArithBounds.CoordinateBoundParameters

open Matrix
variable {n n' : Type} [Fintype n] [DecidableEq n] [Fintype n'] [DecidableEq n']
    {M : AlgebraicIntermediateField} [NumberField M]
  {E : ℚ → RationalAlgebraicClosure} {θ : RationalCoordinatePair n → RationalAlgebraicClosure} {Φ : absoluteFixingGroup M →* AddMonoid.End
    (RationalCoordinatePair n ⧸ integerLattice2 n)} {θ' : RationalCoordinatePair n' → RationalAlgebraicClosure}
  {Φ' : absoluteFixingGroup M →* AddMonoid.End (RationalCoordinatePair n' ⧸ integerLattice2 n')} {e : RationalAlgebraicClosure →+* ℂ}
    {Ω : Matrix n n ℂ} {Ω' : Matrix n' n' ℂ}
  {c c' : ℂ}

omit [DecidableEq n] in
theorem rat_symplectic_skew (a b : RationalCoordinatePair n) :
    rationalSymplecticPairing a b = -rationalSymplecticPairing b a := by simp [rationalSymplecticPairing, dotProduct_comm]

theorem mem_of_torsion_double_annihilator2 {l : ℕ} (hlNe6 : l ≠ 0) {Q : AddSubgroup (RationalCoordinatePair n)}
    (h : integerLattice2 n ≤ Q) {x : RationalCoordinatePair n}
    (hx : l • x ∈ integerLattice2 n) (k : ∀ b ∈ integerLattice2 n,
      (∀ y ∈ Q, l • y ∈ integerLattice2 n → ∃ z : ℤ, rationalSymplecticPairing b y = z) →
      ∃ z : ℤ, rationalSymplecticPairing x b = z) : x ∈ Q := by
  by_contra c
  obtain ⟨χ, hχ⟩ := CharacterModule.exists_character_apply_ne_zero_of_ne_zero
    (mt (QuotientAddGroup.eq_zero_iff x).1 c)
  let f : RationalCoordinatePair n →+ AddCircle (1 : ℚ) := AddMonoidHom.comp χ (QuotientAddGroup.mk' Q)
  choose s hs using fun i => QuotientAddGroup.mk_surjective (f (Pi.single i (l : ℚ)⁻¹, 0))
  choose t ht using fun i => QuotientAddGroup.mk_surjective (f (0, Pi.single i (l : ℚ)⁻¹))
  have l1 : (l : ℚ) ≠ 0 := Nat.cast_ne_zero.2 hlNe6
  have key : ∀ y : RationalCoordinatePair n, l • y ∈ integerLattice2 n →
    (f y = 0 ↔ ∃ z : ℤ, rationalSymplecticPairing y (-(l • t), l • s) = z) := fun y hy => by
    obtain ⟨h1, h2⟩ := mem_lattice_iff_integral_coords.1 hy
    choose u hu using h1
    choose v hWitness using h2
    replace hu : ∀ i, l * y.1 i = u i := fun i => (nsmul_eq_mul _ _).symm.trans (hu i)
    replace hWitness : ∀ i, l * y.2 i = v i := fun i => (nsmul_eq_mul _ _).symm.trans (hWitness i)
    have e : y = ∑ i, u i • ((Pi.single i (l : ℚ)⁻¹, 0) : RationalCoordinatePair n) +
        ∑ i, v i • ((0, Pi.single i (l : ℚ)⁻¹) : RationalCoordinatePair n) := by
      ext i <;> simp [Prod.fst_sum, Prod.snd_sum, Finset.sum_apply, Pi.single_apply, ← hu, ← hWitness] <;>
        field_simp
    have e' : rationalSymplecticPairing y (-(l • t), l • s) = ∑ i, u i • s i + ∑ i, v i • t i := by
      simp [rationalSymplecticPairing, dotProduct, ← hu, ← hWitness, mul_assoc, mul_left_comm]
    have : f y = (rationalSymplecticPairing y (-(l • t), l • s) : ℚ) := by
      rw [e']
      conv_lhs => rw [e]
      simp only [map_add, map_sum, map_zsmul, ← hs, ← ht]
      simp only [← QuotientAddGroup.mk'_apply, map_add, map_sum, map_zsmul]
    rw [this, AddCircle.coe_eq_zero_iff]
    simp [eq_comm]
  have q : ∀ y ∈ Q, l • y ∈ integerLattice2 n → ∃ z : ℤ, rationalSymplecticPairing (-(l • t), l • s) y = z :=
    fun y a b =>
    ((key y b).1 ((congrArg χ ((QuotientAddGroup.eq_zero_iff y).2 a)).trans (map_zero χ))).elim
      fun z e => ⟨-z, by rw [rat_symplectic_skew, e, Int.cast_neg]⟩
  exact hχ ((key x hx).2 (k _ (mem_lattice_of_integral_pairings fun y a =>
    q y (h a) (nsmul_mem a l)) q))

end ArithBounds.CoordinateBoundParameters

end

end

section

section
open ArithBounds.Embedding6 ArithBounds.NumberFieldHeights3
open Module Matrix

open scoped InnerProductSpace
noncomputable section
namespace ArithBounds.CoordinateBoundParameters

variable {n n' : Type} [Fintype n] [DecidableEq n] [Fintype n'] [DecidableEq n'] {Ω : Matrix n n ℂ}
  {Ω' : Matrix n' n' ℂ} {M : AlgebraicIntermediateField} [NumberField M] {e : QBar →+* ℂ} {ε : ℚ →
    QBar}

structure AlgebraicThetaModel (M : AlgebraicIntermediateField) (e : QBar →+* ℂ) (ε : ℚ →
    QBar) (n : Type) [Fintype n] [DecidableEq n] where
  θ : RationalCoordinatePair n → QBar
  Φ : absoluteFixingGroup M →* AddMonoid.End (RationalCoordinatePair n ⧸ integerLattice2 n)
  Ω : Matrix n n ℂ
  c : ℂ
  thetaData2 : ArithmeticThetaData ε θ Φ
  thetaRelation : ComplexThetaRealization e Ω c ε θ

omit [Fintype n] [DecidableEq n] in
theorem real_pair_cast_rat_smul (t : ℚ) (a : RationalCoordinatePair n) :
    rationalToRealPair (t • a) = (t : ℝ) • rationalToRealPair a := by ext <;> simp [rationalToRealPair]

structure StableSelfDualLattice2 (Φ : absoluteFixingGroup M →* AddMonoid.End (RationalCoordinatePair n ⧸ integerLattice2 n))
    (l : ℕ) (L : AddSubgroup (RationalCoordinatePair n)) :
    Prop where
  ne : l ≠ 0
  dual : ∀ a, a ∈ L ↔ ∀ b ∈ L, ∃ z : ℤ, rationalSymplecticPairing a b = z
  le : ∀ a ∈ L, l • a ∈ integerLattice2 n
  mapStable : ∀ g (a a' : RationalCoordinatePair n), Φ g a = a' → l • a ∈ L → l • a' ∈ L

end ArithBounds.CoordinateBoundParameters

end

end

section
open ArithBounds.Embedding6
open Module Matrix
noncomputable section
namespace ArithBounds.CoordinateBoundParameters.oddChar

theorem exists_algebraic_exp_pi_i_lift (e : RationalAlgebraicClosure →+* ℂ) :
    ∃ E : ℚ → RationalAlgebraicClosure, ∀ t, e (E t) = expPiI t := by
  choose E hE using fun t : ℚ => exists_preimage_of_is_algebraic e (isAlgebraic_exp_pi_i_rat t)
  exact ⟨E, hE⟩

end ArithBounds.CoordinateBoundParameters.oddChar

end

end

section
open ArithBounds.Embedding6
open Module Matrix
open scoped InnerProductSpace
noncomputable section
namespace ArithBounds.CoordinateBoundParameters

variable {n n' : Type} [Fintype n] [DecidableEq n] [Fintype n'] [DecidableEq n'] {Ω : Matrix n n ℂ}
  {Ω' : Matrix n' n' ℂ} {M : AlgebraicIntermediateField} [NumberField M] {e : RationalAlgebraicClosure →+* ℂ} {ε : ℚ →
    RationalAlgebraicClosure}

theorem period_compatible_id2 : IsPeriodCompatible Ω Ω (LinearMap.id : RationalCoordinatePair n →ₗ[ℚ] RationalCoordinatePair n) :=
  ⟨1, fun _ => (one_mulVec _).symm⟩

omit [DecidableEq n] [DecidableEq n'] in
theorem period_compatible_comp2 {m : Type} [Fintype m] [DecidableEq m] {W : Matrix m m ℂ}
    {φ : RationalCoordinatePair n →ₗ[ℚ] RationalCoordinatePair n'}
    {ψ : RationalCoordinatePair n' →ₗ[ℚ] RationalCoordinatePair m} (k : IsPeriodCompatible Ω Ω' φ)
      (k' : IsPeriodCompatible Ω' W ψ) : IsPeriodCompatible Ω W (ψ ∘ₗ φ) := by
  obtain ⟨A, p⟩ := k
  obtain ⟨B, q⟩ := k'
  exact ⟨B * A, fun a => by rw [LinearMap.comp_apply, q, p, mulVec_mulVec]⟩

section
variable {ι : Type} [Fintype ι] [DecidableEq ι] {m : ι → Type} [∀ i, Fintype (m i)]
  [∀ i, DecidableEq (m i)] {W : ∀ i, Matrix (m i) (m i) ℂ}

def blockInclusion (i : ι) : RationalCoordinatePair (m i) →ₗ[ℚ] RationalCoordinatePair (Σ i, m i) where
  toFun a := assembleRationalBlocks (Pi.single i a)
  map_add' a b := by rw [Pi.single_add]; rfl
  map_smul' c a := by rw [Pi.single_smul]; rfl

theorem block_projection_inclusion (i j : ι) (a : RationalCoordinatePair (m j)) :
    rationalBlockProjection i (blockInclusion j a) = Pi.single (M := fun i => RationalCoordinatePair (m i)) j a i :=
  rfl

theorem period_compatible_block_projection (i : ι) :
    IsPeriodCompatible (blockDiagonal' W) (W i) (rationalBlockProjection i) :=
  ⟨LinearMap.toMatrix' (LinearMap.funLeft ℂ ℂ (Sigma.mk i)), fun a => by
    rw [LinearMap.toMatrix'_mulVec]
    exact (period_block_diagonal (rationalToRealPair a) i).symm⟩

theorem period_compatible_block_inclusion (i : ι) :
    IsPeriodCompatible (W i) (blockDiagonal' W) (blockInclusion i) :=
  ⟨LinearMap.toMatrix' (LinearMap.pi fun x : Σ i, m i => LinearMap.proj x.2 ∘ₗ
    LinearMap.proj (φ := fun i => m i → ℂ) x.1 ∘ₗ LinearMap.single ℂ (fun i => m i → ℂ) i),
      fun a => by
    rw [LinearMap.toMatrix'_mulVec]
    funext ⟨j, x⟩
    refine (congrFun (period_block_diagonal (Ω := W) (rationalToRealPair (blockInclusion i a)) j) x).trans
      ?_
    exact congrFun (Pi.apply_single (fun j => periodHom (W j)) (fun _ => map_zero _) i a j) x⟩

theorem block_projection_diagonal_map (y : ∀ i, RationalCoordinatePair (m i) →ₗ[ℚ] RationalCoordinatePair (m i)) (i a) :
    rationalBlockProjection i (blockDiagonalMap y a) = y i (rationalBlockProjection i a) := rfl

end

end ArithBounds.CoordinateBoundParameters

end

end

section
open ArithBounds.Embedding6 ArithBounds.NumberFieldHeights3
open Module Matrix

open scoped InnerProductSpace
noncomputable section
namespace ArithBounds.CoordinateBoundParameters

variable {n n' : Type} [Fintype n] [DecidableEq n] [Fintype n'] [DecidableEq n'] {Ω : Matrix n n ℂ}
  {Ω' : Matrix n' n' ℂ} {M : AlgebraicIntermediateField} [NumberField M] {e : QBar →+* ℂ} {ε : ℚ →
    QBar}

theorem StableSelfDualLattice2.smul_mem_of_mem_integral_lattice {Φ : absoluteFixingGroup M →* AddMonoid.End
    (RationalCoordinatePair n ⧸ integerLattice2 n)} {l : ℕ} {L : AddSubgroup (RationalCoordinatePair n)}
    (h : StableSelfDualLattice2 Φ l L) {a : RationalCoordinatePair n} (ha : a ∈ integerLattice2 n) : l • a ∈ L :=
      (h.dual _).2 fun b hb => by
  obtain ⟨z, hz⟩ := integral_pairing_of_mem_lattice ha (h.le b hb)
  refine ⟨z, hz ▸ ?_⟩
  change ratSymplecticForm n _ _ = ratSymplecticForm n _ _
  rw [map_nsmul, map_nsmul, LinearMap.smul_apply]

theorem StableSelfDualLattice2.exists_symplectic_equiv_lattice {Φ : absoluteFixingGroup M →* AddMonoid.End
    (RationalCoordinatePair n ⧸ integerLattice2 n)} {l : ℕ} {L : AddSubgroup (RationalCoordinatePair n)}
    (h : StableSelfDualLattice2 Φ l L) : ∃ T : RationalCoordinatePair n ≃ₗ[ℚ] RationalCoordinatePair n,
      (∀ a b, rationalSymplecticPairing (T a) (T b) = rationalSymplecticPairing a b) ∧ ∀ a, T a ∈ L ↔
        a ∈ integerLattice2 n := by
  have hl := h.ne
  have hlNe6 : (l : ℚ) ≠ 0 := Nat.cast_ne_zero.2 hl
  have m : ∀ a ∈ integerLattice2 n, l • a ∈ L := fun _ => h.smul_mem_of_mem_integral_lattice
  obtain ⟨κ, _, _, u, v, G, hG⟩ :=
    exists_symplectic_family_spanning (β := ratSymplecticForm n) (Λ := L) rat_symplectic_form_skew
    (fun x hx =>
    eq_zero_of_basis_pairings_zero (standardPairBasis2 n) fun i => by
      have := hx _ (m _ (standard_pair_basis_mem_lattice2 i))
      rw [map_nsmul, rat_symplectic_form_skew] at this
      exact neg_eq_zero.1 ((nsmul_eq_zero_iff.1 this).resolve_right hl)) h.dual
  have sp : ⊤ ≤ Submodule.span ℚ (Set.range (Sum.elim u v)) := by
    rw [← (standardPairBasis2 n).span_eq, Submodule.span_le]
    rintro _ ⟨i, rfl⟩
    rw [SetLike.mem_coe, ← Submodule.smul_mem_iff _ hlNe6, Nat.cast_smul_eq_nsmul,
      sub_eq_zero.1 (hG _ (m _ (standard_pair_basis_mem_lattice2 i)))]
    exact sub_mem (sum_mem fun i _ => Submodule.smul_mem _ _ (Submodule.subset_span ⟨.inl i, rfl⟩))
      (sum_mem fun i _ => Submodule.smul_mem _ _ (Submodule.subset_span ⟨.inr i, rfl⟩))
  let B := Module.Basis.mk (G.linear_independent_sum_elim rat_symplectic_form_skew) sp
  have c := Fintype.card_congr ((standardPairBasis2 n).indexEquiv B)
  simp only [Fintype.card_sum] at c
  let σ : n ≃ κ := Fintype.equivOfCardEq (by omega)
  let T := (standardPairBasis2 n).equiv B (σ.sumCongr σ)
  have t1 : ∀ i, T (standardPairBasis2 n (.inl i)) = u (σ i) := fun i => by simp [T, B]
  have t2 : ∀ i, T (standardPairBasis2 n (.inr i)) = v (σ i) := fun i => by simp [T, B]
  have k : (ratSymplecticForm n).comp T T = ratSymplecticForm n :=
    LinearMap.BilinForm.ext_basis (standardPairBasis2 n) (by
    rintro (i | i) (j | j) <;> rw [LinearMap.BilinForm.comp_apply, LinearEquiv.coe_coe]
    · rw [t1, t1, G.pairingUU]
      simp [ratSymplecticForm, standardPairBasis2, rationalSymplecticPairing]
    · rw [t1, t2, G.pairingUV]
      simp [ratSymplecticForm, standardPairBasis2, rationalSymplecticPairing, Pi.single_apply, eq_comm]
    · rw [t2, t1, rat_symplectic_form_skew, G.pairingUV]
      simp [ratSymplecticForm, standardPairBasis2, rationalSymplecticPairing, Pi.single_apply, eq_comm]
    · rw [t2, t2, G.pairingVV]
      simp [ratSymplecticForm, standardPairBasis2, rationalSymplecticPairing])
  replace k : ∀ a b, rationalSymplecticPairing (T a) (T b) = rationalSymplecticPairing a b :=
    fun a b => LinearMap.congr_fun₂ k a b
  refine ⟨T, k, fun a => ⟨fun ha => mem_lattice_iff_integral_repr.2 ?_, fun ha => ?_⟩⟩
  · rintro (i | i)
    · rw [standard_pair_basis_repr, Sum.elim_inl, ← (symplectic_standard_basis_coords a i).1, ← k, t2]
      exact (h.dual _).1 ha _ (G.mem _).2
    · obtain ⟨z, hz⟩ := (h.dual _).1 ha _ (G.mem (σ i)).1
      rw [← t1, k, (symplectic_standard_basis_coords a i).2] at hz
      exact ⟨-z, by rw [standard_pair_basis_repr, Sum.elim_inr, Int.cast_neg, ← hz, neg_neg]⟩
  · rw [← (standardPairBasis2 n).sum_repr a, map_sum]
    refine sum_mem fun i _ => ?_
    obtain ⟨z, hz⟩ := mem_lattice_iff_integral_repr.1 ha i
    rw [hz, map_smul, Int.cast_smul_eq_zsmul]
    refine zsmul_mem ?_ z
    rcases i with i | i
    exacts [t1 i ▸ (G.mem _).1, t2 i ▸ (G.mem _).2]

end ArithBounds.CoordinateBoundParameters

end

end

section
open ArithBounds.Embedding6
open Module Matrix
noncomputable section
namespace ArithBounds.CoordinateBoundParameters.oddChar

variable {n : Type} [Fintype n] [DecidableEq n] {k : Type} [Field k] {g r : ℕ}

abbrev TorsionGaloisAction (L : AlgebraicIntermediateField) (n : Type) :=
  absoluteFixingGroup L →* AddMonoid.End (RationalCoordinatePair n ⧸ integerLattice2 n)

def ProjectiveThetaFourEquivariance {L : AlgebraicIntermediateField} (E : ℚ → RationalAlgebraicClosure) (θ : RationalCoordinatePair n →
    RationalAlgebraicClosure) (Φ : TorsionGaloisAction L n) : Prop :=
  ∀ τ (a a' : RationalCoordinatePair n), Φ τ a = a' → ∃ c : RationalAlgebraicClosure, c ≠ 0 ∧
    (fun b => τ.1 (rationalThetaCoordinates 4 E θ a b)) = c • rationalThetaCoordinates 4 E θ a'

end ArithBounds.CoordinateBoundParameters.oddChar

end

end

section
open ArithBounds.AbelianVariety2 ArithBounds.Embedding6
open Matrix Module
noncomputable section
namespace ArithBounds.CoordinateBoundParameters

variable {K M L : AlgebraicIntermediateField} [NumberField K] [NumberField M] [NumberField L] {A : AbelianVariety4 K}
    {e : RationalAlgebraicClosure →+* ℂ}
  {ε : ℚ → RationalAlgebraicClosure} {g l : ℕ} {π : RationalCoordinatePair (Fin g) →+ AlgebraicPoints2 A} {n ι : Type}
    [Fintype n] [DecidableEq n]
  [Fintype ι] {W : Matrix n n ℂ} {φ : ι → RationalCoordinatePair n →ₗ[ℚ] RationalCoordinatePair (Fin g)}

theorem torsion_finite_and_ncard_le {N g : ℕ} (hNNe6 : N ≠ 0) :
    {y : RationalCoordinatePair (Fin g) ⧸ integerLattice2 (Fin g) | N • y = 0}.Finite ∧
    {y : RationalCoordinatePair (Fin g) ⧸ integerLattice2 (Fin g) | N • y = 0}.ncard ≤ N ^ (2 * g) := by
  have s : {y : RationalCoordinatePair (Fin g) ⧸ integerLattice2 (Fin g) | N • y = 0} ⊆
      Set.range fun b : BoundedCoordinatePair (Fin g) N =>
        (boundedToRationalPair b : RationalCoordinatePair (Fin g) ⧸ integerLattice2 (Fin g)) := fun y q => by
    obtain ⟨a, rfl⟩ := QuotientAddGroup.mk_surjective y
    obtain ⟨b, k⟩ := exists_bounded_lattice_representative hNNe6 ((QuotientAddGroup.eq_zero_iff (N • a)).1 q)
    exact ⟨b, (QuotientAddGroup.eq_iff_sub_mem.2 k).symm⟩
  refine ⟨(Set.finite_range _).subset s, (Set.ncard_le_ncard s).trans ?_⟩
  rw [← Set.image_univ]
  refine (Set.ncard_image_le).trans_eq ?_
  simp [Set.ncard_univ, two_mul, pow_add]

end ArithBounds.CoordinateBoundParameters

end

end

end
