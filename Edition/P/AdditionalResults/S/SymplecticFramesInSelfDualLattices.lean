/- Reading edition
Constructs finite symplectic frames with zero remainder in self-dual lattices and
establishes coordinate, integrality and nondegeneracy properties of the standard rational
symplectic form.
-/

import P.AdditionalResults.R.RationalThetaAxiomsAndCoords
import P.AdditionalResults.S.SymplecticPairsAndPeriodMatrices

namespace Jacobian2

open AbelianVarietyArithmetic ThetaArithmetic Torsion5 Transcendence.K Matrix
variable {n : Type} [Fintype n] [DecidableEq n] {M : ComplexSubfield} [NumberField M] {E : ℚ → AlgNumbers} {θ : RatCharSpace n → AlgNumbers}
  {Φ : absoluteGaloisGroup M →* AddMonoid.End (RatCharSpace n ⧸ intLattice n)} {e : AlgNumbers →+* ℂ} {Ω : Matrix n n ℂ} {c : ℂ} {l : ℕ}
  {L : AddSubgroup (RatCharSpace n)} {R : Finset (RatCharSpace n)} {F : V n → ℂ}
section
variable {W κ : Type} [AddCommGroup W] [Module ℚ W] {β : W →ₗ[ℚ] W →ₗ[ℚ] ℚ} {Λ : AddSubgroup W}
  [Fintype κ] [DecidableEq κ] {u v : κ → W}

structure LatticeSymplecticFrame (β : W →ₗ[ℚ] W →ₗ[ℚ] ℚ) (Λ : AddSubgroup W) (u v : κ → W) : Prop where
  uIsotropic : ∀ i j, β (u i) (u j) = 0
  vIsotropic : ∀ i j, β (v i) (v j) = 0
  pairingDelta : ∀ i j, β (u i) (v j) = if i = j then 1 else 0
  mem : ∀ i, u i ∈ Λ ∧ v i ∈ Λ

theorem LatticeSymplecticFrame.indicator2 (alt : ∀ x y, β x y = -β y x) (G : LatticeSymplecticFrame β Λ u v) :
    LinearIndependent ℚ (Sum.elim u v) := by
  rw [Fintype.linearIndependent_iff]
  intro a ha i
  rw [Fintype.sum_sum_type] at ha
  rcases i with i | i
  · simpa [LinearMap.sum_apply, G.vIsotropic, G.pairingDelta] using congrArg (fun x => β x (v i)) ha
  · simpa [G.uIsotropic, G.pairingDelta] using congrArg (β (u i)) ha

theorem LatticeSymplecticFrame.exists_power_series_correction (alt : ∀ x y, β x y = -β y x) (nd : ∀ x, (∀ y ∈ Λ, β x y = 0) → x = 0)
    (du : ∀ a, a ∈ Λ ↔ ∀ b ∈ Λ, ∃ z : ℤ, β a b = z) (G : LatticeSymplecticFrame β Λ u v) {w : W} (hΛ : w ∈ Λ)
    (hw : T.symplecticRemainder β u v w ≠ 0) : ∃ u' v' : Option κ → W, LatticeSymplecticFrame β Λ u' v' := by
  have valuation_eq_one_iff_unit : ∀ i j, β (v i) (u j) = if j = i then -1 else 0 := fun i j => by
    rw [alt, G.pairingDelta]; split_ifs <;> simp
  have trace_zero_on_real_span : ∀ w j, β (T.symplecticRemainder β u v w) (u j) = 0 ∧ β (T.symplecticRemainder β u v w) (v j) = 0 := fun w j => by
    constructor <;> simp [T.symplecticRemainder, LinearMap.sum_apply, G.uIsotropic, G.vIsotropic, G.pairingDelta, valuation_eq_one_iff_unit]
  have scaleChain : ∀ {a b c}, a ∈ Λ → b ∈ Λ → c ∈ Λ → β a b • c ∈ Λ := fun ha hb hc => by
    obtain ⟨z, hz⟩ := (du _).1 ha _ hb
    rw [hz, Int.cast_smul_eq_zsmul]
    exact zsmul_mem hc z
  have mem : ∀ w ∈ Λ, T.symplecticRemainder β u v w ∈ Λ := fun w hw => sub_mem hw (sub_mem
    (sum_mem fun i _ => scaleChain hw (G.mem i).2 (G.mem i).1)
    (sum_mem fun i _ => scaleChain hw (G.mem i).1 (G.mem i).2))
  have hx := trace_zero_on_real_span w
  have hx' := mem w hΛ
  generalize T.symplecticRemainder β u v w = x at hw hx hx'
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
  have a : β x (T.symplecticRemainder β u v y) = d := by simp [T.symplecticRemainder, hx, y2]
  have hy' := mem y one_le_y
  generalize T.symplecticRemainder β u v y = y at hy a hy'
  have z0 : ∀ x, β x x = 0 := fun x => by have := alt x x; linarith
  have swapLabel : ∀ {x}, (∀ j, β x (u j) = 0 ∧ β x (v j) = 0) → ∀ j, β (u j) x = 0 ∧ β (v j) x = 0 :=
    fun h j => by rw [alt (u j), alt (v j)]; simp [h]
  refine ⟨fun i => i.elim ((d : ℚ)⁻¹ • x) u, fun i => i.elim y v, ?_, ?_, ?_, ?_⟩
  · rintro (_ | i) (_ | j) <;> simp [z0, hx, swapLabel hx, G.uIsotropic]
  · rintro (_ | i) (_ | j) <;> simp [z0, hy, swapLabel hy, G.vIsotropic]
  · rintro (_ | i) (_ | j) <;> simp [a, d0, hx, swapLabel hy, G.pairingDelta]
  · rintro (_ | i)
    · refine ⟨(du _).2 fun b hb => (k b hb).imp fun z hz => ?_, hy'⟩
      simp [hz, mul_comm (z : ℚ), d0]
    · exact G.mem i

theorem exists_frame_with_zero_remainder [Module.Finite ℚ W] (alt : ∀ x y, β x y = -β y x)
    (nd : ∀ x, (∀ y ∈ Λ, β x y = 0) → x = 0)
    (du : ∀ a, a ∈ Λ ↔ ∀ b ∈ Λ, ∃ z : ℤ, β a b = z) :
    ∃ (κ : Type) (_ : Fintype κ) (_ : DecidableEq κ) (u v : κ → W),
      LatticeSymplecticFrame β Λ u v ∧ ∀ w ∈ Λ, T.symplecticRemainder β u v w = 0 := by
  by_contra! h
  have key : ∀ n : ℕ, ∃ (κ : Type) (_ : Fintype κ) (_ : DecidableEq κ) (u v : κ → W),
      LatticeSymplecticFrame β Λ u v ∧ n ≤ Fintype.card κ := fun n => by
    induction n with
    | zero => exact ⟨Empty, inferInstance, inferInstance, Empty.elim, Empty.elim,
        ⟨fun i => i.elim, fun i => i.elim, fun i => i.elim, fun i => i.elim⟩, Nat.zero_le _⟩
    | succ n ih =>
      obtain ⟨κ, _, _, u, v, G, hn⟩ := ih
      obtain ⟨w, h1, h2⟩ := h κ _ _ u v G
      obtain ⟨u', v', G'⟩ := G.exists_power_series_correction alt nd du h1 h2
      exact ⟨_, inferInstance, inferInstance, u', v', G', by simpa using hn⟩
  obtain ⟨κ, _, _, u, v, G, hn⟩ := key (Module.finrank ℚ W + 1)
  have := (G.indicator2 alt).fintype_card_le_finrank
  rw [Fintype.card_sum] at this
  omega

end

noncomputable def ratCharBasis (n : Type) [Fintype n] : Module.Basis (n ⊕ n) ℚ (RatCharSpace n) :=
  (Pi.basisFun ℚ n).prod (Pi.basisFun ℚ n)

def ratSympForm (n : Type) [Fintype n] : LinearMap.BilinForm ℚ (RatCharSpace n) :=
  LinearMap.mk₂ ℚ hyPolar (fun _ _ _ => by simp [hyPolar]; ring) (fun _ _ _ => by simp [hyPolar]; ring)
    (fun _ _ _ => by simp [hyPolar]; ring) fun _ _ _ => by simp [hyPolar]; ring

omit [DecidableEq n] in
theorem ratCharBasis_repr (a : RatCharSpace n) : ∀ i, (ratCharBasis n).repr a i = Sum.elim a.1 a.2 i := by
  rintro (i | i) <;> simp [ratCharBasis]

theorem ratSymp_basis_coordinates (a : RatCharSpace n) (i : n) :
    hyPolar a (ratCharBasis n (.inr i)) = a.1 i ∧ hyPolar a (ratCharBasis n (.inl i)) = -a.2 i := by
  simp [ratCharBasis, hyPolar, Module.Basis.prod_apply]

omit [DecidableEq n] in
theorem ratSympForm_skew (a b : RatCharSpace n) : ratSympForm n a b = -ratSympForm n b a := by
  simp [ratSympForm, hyPolar, dotProduct_comm]

omit [DecidableEq n] in
theorem mem_intLattice_iff_integral_repr {a : RatCharSpace n} : a ∈ intLattice n ↔ ∀ i, ∃ z : ℤ, (ratCharBasis n).repr a i = z := by
  simp [intLattice, AddSubgroup.mem_prod, AddSubgroup.mem_pi, AddSubgroup.mem_zmultiples_iff, ratCharBasis_repr,
    eq_comm]

theorem ratCharBasis_mem_intLattice (i) : ratCharBasis n i ∈ intLattice n := mem_intLattice_iff_integral_repr.2 fun j => ⟨if i = j then 1 else 0, by
  simp [Finsupp.single_apply]⟩

omit [DecidableEq n] in
theorem ratSymp_integral_of_mem_lattice {a b : RatCharSpace n} (ha : a ∈ intLattice n) (hb : b ∈ intLattice n) : ∃ z : ℤ, hyPolar a b = z := by
  choose x hx using mem_intLattice_iff_integral_repr.1 ha
  choose y hy using mem_intLattice_iff_integral_repr.1 hb
  simp only [ratCharBasis_repr] at hx hy
  refine ⟨∑ i, x (.inl i) * y (.inr i) - ∑ i, x (.inr i) * y (.inl i), ?_⟩
  simp [hyPolar, dotProduct, ← hx, ← hy]

theorem eq_zero_of_ratSymp_basis_zero {ι : Type} (v : Module.Basis ι ℚ (RatCharSpace n)) {a : RatCharSpace n} (h : ∀ i, hyPolar (v i) a = 0) :
    a = 0 := by
  have : (ratSympForm n).flip a = 0 := v.ext h
  have k := fun i => (ratSympForm_skew a (ratCharBasis n i)).trans (congrArg Neg.neg (LinearMap.congr_fun this _))
  refine Prod.ext (funext fun i => (ratSymp_basis_coordinates a i).1.symm.trans ((k _).trans neg_zero))
    (funext fun i => neg_eq_zero.1 ((ratSymp_basis_coordinates a i).2.symm.trans ((k _).trans neg_zero)))

end Jacobian2
