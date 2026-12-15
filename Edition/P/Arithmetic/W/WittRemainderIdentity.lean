/- Reading edition
Proves an algebraic combination identity and Witt lift compatibility lemmas, then
constructs remainders of bounded weight so that lifted linear forms minus combined
remainders lie in the relation submodule.
-/

import P.Arithmetic.F.FlatnessAuxiliaryStatements
import P.NumberFields.W.WittRelationSpaceReindexingPart2
import P.NumberFields.W.WittWeightScalingUnderReindexingPart2
import P.NumberFields.W.WittPolynomialEvaluationUnderRenamingPart2
import P.NumberFields.F.FrobeniusLiftVariableReindexingPart2
import P.NumberFields.W.WittCoordinateEvaluationReindexingPart2

open scoped BigOperators
noncomputable section
namespace ArithmeticCore.Flat
open AuxiliaryTheory AuxiliaryTheory.CoordinateModels.WittPolynomials MvPolynomial ArithmeticCore.NumberFields
    ArithmeticCore.NumberFields.PositivelyHomogeneous.FactorExtension

namespace WittRemainderIdentity

theorem combination_identity {A Φ Ψ : Type} [CommRing A] [Fintype Φ] (use : Φ → Finset Ψ) (u M m a₀ P r₀ : A)
    (y B Λ s T : Φ → A) (Y C μ R r₁ r₂ : Φ → Ψ → A)
    (h₀ : r₀ = M * ∑ f, y f * Λ f - a₀ * u - ∑ f, B f * Λ f)
    (h₁ : ∀ f, ∀ ψ ∈ use f, r₁ f ψ = (1 + m * u) * Y f ψ - y f * μ f ψ)
    (h₂ : ∀ f, ∀ ψ ∈ use f, r₂ f ψ = B f * μ f ψ - C f ψ * u)
    (hT : ∀ f, T f = ∑ ψ ∈ use f, μ f ψ * R f ψ) (hs : ∀ f, s f = Λ f * P - T f) :
    M * ∑ f, ∑ ψ ∈ use f, Y f ψ * R f ψ =
      u * (a₀ * P + ∑ f, ∑ ψ ∈ use f, C f ψ * R f ψ - m * M * ∑ f, ∑ ψ ∈ use f, Y f ψ * R f ψ) +
        (r₀ * P + ∑ f, ∑ ψ ∈ use f, r₂ f ψ * R f ψ + ∑ f, ∑ ψ ∈ use f, r₁ f ψ * (M * R f ψ) +
          ∑ f, (B f - M * y f) * s f) := by
  have e₂ : ∑ f, ∑ ψ ∈ use f, r₂ f ψ * R f ψ =
      ∑ f, B f * T f - u * ∑ f, ∑ ψ ∈ use f, C f ψ * R f ψ := by
    rw [Finset.mul_sum, ← Finset.sum_sub_distrib]
    refine Finset.sum_congr rfl fun f _ => ?_
    rw [hT, Finset.mul_sum, Finset.mul_sum, ← Finset.sum_sub_distrib]
    exact Finset.sum_congr rfl fun ψ hψ => by rw [h₂ f ψ hψ]; ring
  have e₀ : ∑ f, ∑ ψ ∈ use f, r₁ f ψ * (M * R f ψ) = M * ∑ f, ∑ ψ ∈ use f, r₁ f ψ * R f ψ := by
    rw [Finset.mul_sum]
    refine Finset.sum_congr rfl fun f _ => ?_
    rw [Finset.mul_sum]
    exact Finset.sum_congr rfl fun ψ _ => by ring
  have e₁ : ∑ f, ∑ ψ ∈ use f, r₁ f ψ * R f ψ =
      (1 + m * u) * ∑ f, ∑ ψ ∈ use f, Y f ψ * R f ψ - ∑ f, y f * T f := by
    rw [Finset.mul_sum, ← Finset.sum_sub_distrib]
    refine Finset.sum_congr rfl fun f _ => ?_
    rw [hT, Finset.mul_sum, Finset.mul_sum, ← Finset.sum_sub_distrib]
    exact Finset.sum_congr rfl fun ψ hψ => by rw [h₁ f ψ hψ]; ring
  have e₃ : ∑ f, (B f - M * y f) * s f =
      (∑ f, B f * Λ f) * P - ∑ f, B f * T f - M * ((∑ f, y f * Λ f) * P) + M * ∑ f, y f * T f := by
    simp only [Finset.sum_mul, Finset.mul_sum, ← Finset.sum_sub_distrib, ← Finset.sum_add_distrib]
    exact Finset.sum_congr rfl fun f _ => by rw [hs f]; ring
  rw [e₀, e₁, e₂, e₃, h₀]
  ring

theorem exists_compatible_realization {K A Ψ : Type} [Field K] [CommRing A] [Algebra K A] (s : Finset Ψ) (a : Ψ → A)
    (S : Ψ → Submodule K A) (x : A) (hx : x ∈ ⨆ ψ ∈ s, Submodule.span K {a ψ} * S ψ) :
    ∃ R : Ψ → A, (∀ ψ ∈ s, R ψ ∈ S ψ) ∧ ∑ ψ ∈ s, a ψ * R ψ = x := by
  classical
  induction s using Finset.induction_on generalizing x with
  | empty =>
    simp only [Finset.notMem_empty, iSup_false, iSup_bot, Submodule.mem_bot] at hx
    exact ⟨0, by simp, by simp [hx]⟩
  | insert b s hb ih =>
    rw [Finset.iSup_insert, Submodule.mem_sup] at hx
    obtain ⟨y, hy, z, hz, rfl⟩ := hx
    obtain ⟨c, hc, rfl⟩ := Submodule.mem_span_singleton_mul.1 hy
    obtain ⟨R, hR, rfl⟩ := ih z hz
    refine ⟨Function.update R b c, fun ψ hψ => ?_, ?_⟩
    · rcases Finset.mem_insert.1 hψ with rfl | h
      · simpa using hc
      · rw [Function.update_of_ne (by rintro rfl; exact hb h)]
        exact hR ψ h
    · rw [Finset.sum_insert hb, Function.update_self]
      congr 1
      exact Finset.sum_congr rfl fun ψ h => by rw [Function.update_of_ne (by rintro rfl; exact hb h)]

theorem int_mv_polynomial_ring_hom_ext2 {σ S : Type} [CommRing S] {f g : MvPolynomial σ ℤ →+* S} (h : ∀ i, f (X i) = g (X i)) :
    f = g :=
  MvPolynomial.ringHom_ext (fun a => RingHom.congr_fun (RingHom.ext_int (f.comp C) (g.comp C)) a) h

variable {p : ℕ} [Fact p.Prime] {n : ℕ}

theorem frobenius_lift_X5 (hn : 0 < n) {ι : Type} (l : ι) :
    wittFrobeniusSubstitution p (fun _ : ι => n) (PrimeCoordinates.PrimeFieldClosure p) (X l) = X (σ :=
        CoordIndex (fun _ : ι => n)) ⟨(l, 0), hn⟩ ^ p ^ (n - 1) := by
  rw [wittFrobeniusSubstitution, aeval_X]
  simp only [wittVariables, WittVector.coeff_mk, dif_pos hn]

theorem index_weight_single_pow_of_coord_zero (hn : 0 < n) {ι : Type} (ω : ι → ℝ) (v : CoordIndex (fun _ : ι =>
    n)) (hWitness : v.1.2 = 0) :
    indexWeight p ω (Finsupp.single v (p ^ (n - 1))) = ω v.1.1 := by
  have hp : (p : ℝ) ≠ 0 := Nat.cast_ne_zero.2 (Fact.out : p.Prime).ne_zero
  obtain ⟨m, rfl⟩ : ∃ m, n = m + 1 := ⟨n - 1, by omega⟩
  simp only [indexWeight, Finsupp.weight_apply]
  rw [Finsupp.sum_single_index (by simp)]
  simp only [coordWeight, nsmul_eq_mul, Nat.cast_pow, hWitness, zero_add, Nat.add_sub_cancel]
  field_simp
  ring

theorem frobenius_lift_X_mem_weight_at_most3 (hn : 0 < n) {ι : Type} (ω : ι → ℝ) (l : ι) :
    wittFrobeniusSubstitution p (fun _ : ι => n) (PrimeCoordinates.PrimeFieldClosure p) (X l) ∈ weightAtMost p (fun _ :
        ι => n) (PrimeCoordinates.PrimeFieldClosure p) ω (ω l) := by
  classical
  let v : CoordIndex (fun _ : ι => n) := ⟨(l, 0), hn⟩
  have hsupp : (X v ^ p ^ (n - 1) : CoordPolynomial (PrimeCoordinates.PrimeFieldClosure p) (fun _ : ι => n)).support =
      {Finsupp.single v (p ^ (n - 1))} := by
    rw [X_pow_eq_monomial]
    simp [support_monomial]
  rw [frobenius_lift_X5 hn]
  refine (mem_weightAtMost_iff (p := p)).2 fun a ha => ?_
  change a ∈ (X v ^ p ^ (n - 1) : CoordPolynomial (PrimeCoordinates.PrimeFieldClosure p) (fun _ : ι => n)).support at ha
  rw [hsupp, Finset.mem_singleton] at ha
  subst ha
  exact (index_weight_single_pow_of_coord_zero hn ω _ rfl).le

theorem mem_weight_at_most_of_le11 {ι : Type} {ω : ι → ℝ} {γ γ' : ℝ} (h : γ ≤ γ') {Q : CombinationSystem p n ι}
    (hQ : Q ∈ weightAtMost p (fun _ : ι => n) (PrimeCoordinates.PrimeFieldClosure p) ω γ) : Q ∈ weightAtMost p (fun _ :
        ι => n) (PrimeCoordinates.PrimeFieldClosure p) ω γ' :=
  (mem_weightAtMost_iff (p := p)).2 fun a ha => ((mem_weightAtMost_iff (p := p)).1 hQ a ha).trans h

theorem extend_eq_rename_inl {ι Φ Ψ : Type} :
    extend2 p n (ι := ι) (Φ := Φ) (Ψ := Ψ) = reindexWittCoordinates (PrimeCoordinates.PrimeFieldClosure p) n Sum.inl := by
  refine algHom_ext fun v => ?_
  rw [extend2, ev_X, reindexWittCoordinates]
  simp only [wittVariables, WittVector.coeff_mk, dif_pos v.2]
  symm
  exact rename_X _ _

theorem extend_lift {ι Φ Ψ : Type} (f : MvPolynomial ι ℤ) :
    extend2 p n (Φ := Φ) (Ψ := Ψ) (frobeniusSymbol p n f) = frobeniusSymbol p n (rename Sum.inl f) := by
  have h : (extend2 p n (Φ := Φ) (Ψ := Ψ)).toRingHom.comp
        ((wittFrobeniusSubstitution p (fun _ : ι => n) (PrimeCoordinates.PrimeFieldClosure p)).toRingHom.comp (map (Int.castRingHom _))) =
      ((wittFrobeniusSubstitution p (fun _ : Ext ι Φ Ψ => n) (PrimeCoordinates.PrimeFieldClosure p)).toRingHom.comp
          (map (Int.castRingHom _))).comp
        (rename Sum.inl).toRingHom := by
    refine int_mv_polynomial_ring_hom_ext2 fun l => ?_
    simp only [RingHom.comp_apply, AlgHom.toRingHom_eq_coe, AlgHom.coe_toRingHom, map_X, rename_X]
    rw [extend_eq_rename_inl]
    exact reindex_frobenius_lift_X p _ _ _ n Sum.inl l
  exact RingHom.congr_fun h f

theorem symbol_eq_eval_witt_variables {ι : Type} (f : MvPolynomial ι ℤ) :
    symbol p n f = eval₂ (WittVector.map C) (wittVariables p (fun _ : ι => n) (PrimeCoordinates.PrimeFieldClosure p))
      (map (Int.castRingHom (ResidueClosureWittVectors p)) f) := by
  rw [symbol, eval₂_map]
  congr 1
  exact RingHom.ext_int _ _

theorem eq_symbol_coeff_zero_pow {ι : Type} (f : MvPolynomial ι ℤ) :
    frobeniusSymbol p n f = (symbol p n f).coeff 0 ^ p ^ (n - 1) := by
  haveI : CharP (PrimeCoordinates.PrimeFieldClosure p) p := charP_of_injective_algebraMap (algebraMap (ZMod p) _).injective p
  haveI : CharP (CombinationSystem p n ι) p := charP_of_injective_algebraMap (MvPolynomial.C_injective _ _) p
  haveI : ExpChar (CombinationSystem p n ι) p := ExpChar.prime (Fact.out : p.Prime)
  have h : (wittFrobeniusSubstitution p (fun _ : ι => n) (PrimeCoordinates.PrimeFieldClosure p)).toRingHom.comp
      (map (Int.castRingHom _)) =
      (iterateFrobenius (CombinationSystem p n ι) p (n - 1)).comp
        ((WittVector.constantCoeff (p := p)).comp
          (eval₂Hom (Int.castRingHom _) (wittVariables p (fun _ : ι => n) (PrimeCoordinates.PrimeFieldClosure p)))) := by
    refine int_mv_polynomial_ring_hom_ext2 fun l => ?_
    simp [wittFrobeniusSubstitution, iterateFrobenius_def, WittVector.constantCoeff_apply]
  have := RingHom.congr_fun h f
  simp only [RingHom.comp_apply, iterateFrobenius_def, WittVector.constantCoeff_apply, coe_eval₂Hom] at this
  exact this

theorem symbol_coeff_zero_pow_mem_relation_space (hn : 0 < n) {ι κ : Type} (k : ℕ) (hk : 1 ≤ k) (r : κ → MvPolynomial ι ℤ) (j : κ) :
    frobeniusSymbol p n (r j) ∈ relationSpace p (PrimeCoordinates.PrimeFieldClosure p) n k (fun i => symbol p n (r i)) := by
  classical
  let v : CoordIndex (fun _ : κ => n) := ⟨(j, 0), hn⟩
  have hsupp : (X v ^ p ^ (n - 1) : CoordPolynomial (PrimeCoordinates.PrimeFieldClosure p) (fun _ : κ => n)).support =
      {Finsupp.single v (p ^ (n - 1))} := by
    rw [X_pow_eq_monomial]
    simp [support_monomial]
  have hdeg : indexWeight p (1 : κ → ℝ) (Finsupp.single v (p ^ (n - 1))) = 1 := index_weight_single_pow_of_coord_zero hn 1 v rfl
  refine Submodule.mem_map.2 ⟨X v ^ p ^ (n - 1), Submodule.mem_inf.2 ⟨?_, ?_⟩, ?_⟩
  · refine (mem_weightedDegGeOne (p := p)).2 fun a ha => ?_
    rw [hsupp, Finset.mem_singleton] at ha
    subst ha
    exact hdeg.ge
  · refine (mem_weightAtMost_iff (p := p)).2 fun a ha => ?_
    rw [hsupp, Finset.mem_singleton] at ha
    subst ha
    rw [hdeg]
    exact_mod_cast hk
  · rw [eq_symbol_coeff_zero_pow]
    simp only [AlgHom.toLinearMap_apply, map_pow, ev_X]
    rfl

end WittRemainderIdentity

open WittRemainderIdentity in
theorem exists_weighted_remainders (p : ℕ) [Fact p.Prime] (n k k' G E : ℕ) (ι κ Φ Ψ : Type) [Fintype Φ] (w : ι → ℕ)
    (ρ : κ → MvPolynomial ι ℤ) (Λ : Φ → MvPolynomial ι ℤ) (lam : Φ → ℕ) (μ : Φ → Ψ → MvPolynomial ι ℤ)
    (mu : Φ → Ψ → ℕ) (use : Φ → Finset Ψ) (τ : Ext ι Φ Ψ → ℝ) (t : ℝ) (P : CombinationSystem p n ι) (hn : 0 < n)
    (hk : k + 3 ≤ k') (ht : 0 ≤ t) (hTauCoord : ∀ l, τ (.inl l) = w l * t) (hTau9 : τ (.inr (.inl 1)) = t)
    (hMapEqSum : ∀ f ψ, τ (.inr (.inr (.inr (f, ψ, false)))) ≤ ((G : ℝ) - E - lam f + mu f ψ) * t)
    (hP : P ∈ weightAtMost p _ _ 1 k) (hExp : ∀ f, InWeightedSpanModuloRelations p n k ρ w (Λ f) (μ f) (mu f) (use f) (E + lam f) P) :
    ∃ R : Φ → Ψ → CombinationSystem p n ι,
      frobeniusSymbol p n (X (.inr (.inl 1))) * ∑ f, ∑ ψ ∈ use f, frobeniusSymbol p n (X (.inr (.inr (.inr (f, ψ, false))))) *
          extend2 p n (R f ψ) ∈
        wittNullSpace p n k' (fun i => map (Int.castRingHom (ResidueClosureWittVectors p)) (extendedSystem2 ρ Λ μ use i))
            (fun _ => .inr (.inl 0))
          (fun _ => 1) τ (fun _ => (G + 1) * t) 1 ∧
      (∀ f, frobeniusSymbol p n (Λ f) * P - ∑ ψ ∈ use f, frobeniusSymbol p n (μ f ψ) * R f ψ ∈ truncatedRelationSpace p n k ρ) ∧
      ∀ f, ∀ ψ ∈ use f, R f ψ ∈ weightAtMost p (fun _ : ι => n) (PrimeCoordinates.PrimeFieldClosure p) 1 k := by
  classical
  have hR : ∀ f, ∃ R : Ψ → CombinationSystem p n ι, (∀ ψ ∈ use f, R ψ ∈ weightAtMost p (fun _ : ι =>
      n) (PrimeCoordinates.PrimeFieldClosure p) 1 k ⊓
      weightAtMost p (fun _ : ι => n) (PrimeCoordinates.PrimeFieldClosure p) (fun l => (w l : ℝ)) (((E + lam f : ℕ) : ℝ) - mu f ψ)) ∧
      frobeniusSymbol p n (Λ f) * P - ∑ ψ ∈ use f, frobeniusSymbol p n (μ f ψ) * R ψ ∈ truncatedRelationSpace p n k ρ := by
    intro f
    have h := hExp f
    unfold InWeightedSpanModuloRelations at h
    obtain ⟨x, hx, z, hz, hxz⟩ := Submodule.mem_sup.1 h
    obtain ⟨R, hSize, rfl⟩ := exists_compatible_realization (use f) _ _ x hx
    exact ⟨R, hSize, by rw [← hxz, add_sub_cancel_left]; exact hz⟩
  choose R hSize hMapMem3 using hR
  refine ⟨R, ?_, hMapMem3, fun f ψ hψ => (Submodule.mem_inf.1 (hSize f ψ hψ)).1⟩
  have hkBound5 : (k : ℝ) + 3 ≤ k' := by exact_mod_cast hk
  have hb1 : ∀ a : Ext ι Φ Ψ, frobeniusSymbol p n (X a) ∈ weightAtMost p (fun _ : Ext ι Φ Ψ =>
      n) (PrimeCoordinates.PrimeFieldClosure p) 1 1 :=
    fun a => by rw [frobeniusSymbol, map_X]; exact frobenius_lift_X_mem_weight_at_most3 hn 1 a
  have hVarWeight : ∀ a : Ext ι Φ Ψ, frobeniusSymbol p n (X a) ∈ weightAtMost p (fun _ : Ext ι Φ Ψ =>
      n) (PrimeCoordinates.PrimeFieldClosure p) τ (τ a) :=
    fun a => by rw [frobeniusSymbol, map_X]; exact frobenius_lift_X_mem_weight_at_most3 hn τ a
  have hRenameWeight := (reindex_weight_bounds p (PrimeCoordinates.PrimeFieldClosure p) ι
      (Ext ι Φ Ψ) n Sum.inl 1 1 1 k zero_le_one (fun l => by simp)).1
  have hExtendWeight : ∀ x ∈ weightAtMost p (fun _ : ι => n) (PrimeCoordinates.PrimeFieldClosure p) 1 k,
      extend2 p n (Φ := Φ) (Ψ := Ψ) x ∈ weightAtMost p (fun _ : Ext ι Φ Ψ =>
          n) (PrimeCoordinates.PrimeFieldClosure p) 1 k := fun x hx => by
    have := hRenameWeight (Submodule.mem_map_of_mem hx)
    rw [one_mul] at this
    rw [extend_eq_rename_inl]
    exact this
  have hRBound2 : ∀ f, ∀ ψ ∈ use f, extend2 p n (Φ := Φ) (Ψ := Ψ) (R f ψ) ∈
      weightAtMost p (fun _ : Ext ι Φ Ψ => n) (PrimeCoordinates.PrimeFieldClosure p) 1 k :=
    fun f ψ hψ => hExtendWeight _ (Submodule.mem_inf.1 (hSize f ψ hψ)).1
  have hPBound4 := hExtendWeight P hP
  have hRWeight3 : ∀ f, ∀ ψ ∈ use f, extend2 p n (Φ := Φ) (Ψ := Ψ) (R f ψ) ∈
      weightAtMost p (fun _ : Ext ι Φ Ψ => n) (PrimeCoordinates.PrimeFieldClosure p) τ (t * (((E + lam f :
          ℕ) : ℝ) - mu f ψ)) := fun f ψ hψ => by
    have := (reindex_weight_bounds p (PrimeCoordinates.PrimeFieldClosure p) ι (Ext ι Φ Ψ) n Sum.inl (fun l => (w l : ℝ)) τ t _ ht
      (fun l => by rw [hTauCoord, mul_comm])).1 (Submodule.mem_map_of_mem (Submodule.mem_inf.1 (hSize f ψ hψ)).2)
    rw [extend_eq_rename_inl]
    exact this
  have hS : ∑ f, ∑ ψ ∈ use f, frobeniusSymbol p n (X (Sum.inr (Sum.inr (Sum.inr (f, ψ, false))) : Ext ι Φ Ψ)) *
      extend2 p n (R f ψ) ∈ weightAtMost p (fun _ : Ext ι Φ Ψ => n) (PrimeCoordinates.PrimeFieldClosure p) 1 (1 + k) :=
    sum_mem fun f _ => sum_mem fun ψ hψ => mul_mem_weightAtMost (hb1 _) (hRBound2 f ψ hψ)
  have hOneLeZ : _ ∈ weightAtMost p (fun _ : Ext ι Φ Ψ => n) (PrimeCoordinates.PrimeFieldClosure p) 1 (k' : ℝ) :=
      mem_weight_at_most_of_le11 (by linarith) (mul_mem_weightAtMost (hb1 (Sum.inr (Sum.inl 1))) hS)
  have hSumBound28 : ∑ f, ∑ ψ ∈ use f, frobeniusSymbol p n (X (Sum.inr (Sum.inr (Sum.inr (f, ψ, false))) : Ext ι Φ Ψ)) *
      extend2 p n (R f ψ) ∈ weightAtMost p (fun _ : Ext ι Φ Ψ => n) (PrimeCoordinates.PrimeFieldClosure p) τ (G * t) :=
    sum_mem fun f _ => sum_mem fun ψ hψ => mem_weight_at_most_of_le11 (le_of_eq (by push_cast; ring))
      (mul_mem_weightAtMost (mem_weight_at_most_of_le11 (hMapEqSum f ψ) (hVarWeight _)) (hRWeight3 f ψ hψ))
  have hScaledAuxBound := hVarWeight (Sum.inr (Sum.inl 1))
  rw [hTau9] at hScaledAuxBound
  have hExpansion25 : _ ∈ weightAtMost p (fun _ : Ext ι Φ Ψ => n) (PrimeCoordinates.PrimeFieldClosure p) τ (((G : ℝ) + 1) * t) :=
    mem_weight_at_most_of_le11 (le_of_eq (by ring)) (mul_mem_weightAtMost hScaledAuxBound hSumBound28)
  have hMeasureZero : wittNullSpace p n k' (fun i => map (Int.castRingHom (ResidueClosureWittVectors p)) (extendedSystem2 ρ Λ μ use i))
      (fun _ => (Sum.inr (Sum.inl 0) : Ext ι Φ Ψ)) (fun _ => 1) τ (fun _ => ((G : ℝ) + 1) * t) 1 =
      null (φ := Unit) p (PrimeCoordinates.PrimeFieldClosure p) n k' (fun i => symbol p n (extendedSystem2 ρ Λ μ use i)) τ
        (fun _ => ((G : ℝ) + 1) * t) (fun _ _ => frobeniusSymbol p n (X (Sum.inr (Sum.inl 0)))) (0 + 1) := by
    simp only [wittNullSpace, symbol_eq_eval_witt_variables, frobeniusSymbol, map_X, pow_one]
  rw [hMeasureZero, null]
  refine Submodule.mem_sup_right (Submodule.mem_inf.2 ⟨Submodule.mem_inf.2 ⟨hOneLeZ, hExpansion25⟩,
    (Submodule.mem_iInf _).2 fun _ => SetLike.le_def.1 (mul_le_mul' le_sup_left le_rfl) ?_⟩)
  have hAux := combination_identity use (frobeniusSymbol p n (X (Sum.inr (Sum.inl 0)))) (frobeniusSymbol p n (X (Sum.inr (Sum.inl 1))))
    (frobeniusSymbol p n (X (Sum.inr (Sum.inl 2)))) (frobeniusSymbol p n (X (Sum.inr (Sum.inl 3))))
    (extend2 p n (Φ := Φ) (Ψ := Ψ) P) (frobeniusSymbol p n (extendedSystem2 ρ Λ μ use (Sum.inr (Sum.inl ()))))
    (fun f => frobeniusSymbol p n (X (Sum.inr (Sum.inr (Sum.inl (f, false))))))
    (fun f => frobeniusSymbol p n (X (Sum.inr (Sum.inr (Sum.inl (f, true))))))
    (fun f => frobeniusSymbol p n (rename Sum.inl (Λ f)))
    (fun f => extend2 p n (Φ := Φ) (Ψ := Ψ) (frobeniusSymbol p n (Λ f) * P - ∑ ψ ∈ use f, frobeniusSymbol p n (μ f ψ) * R f ψ))
    (fun f => ∑ ψ ∈ use f, frobeniusSymbol p n (rename Sum.inl (μ f ψ)) * extend2 p n (Φ := Φ) (Ψ := Ψ) (R f ψ))
    (fun f ψ => frobeniusSymbol p n (X (Sum.inr (Sum.inr (Sum.inr (f, ψ, false))))))
    (fun f ψ => frobeniusSymbol p n (X (Sum.inr (Sum.inr (Sum.inr (f, ψ, true))))))
    (fun f ψ => frobeniusSymbol p n (rename Sum.inl (μ f ψ)))
    (fun f ψ => extend2 p n (Φ := Φ) (Ψ := Ψ) (R f ψ))
    (fun f ψ => frobeniusSymbol p n (extendedSystem2 ρ Λ μ use (Sum.inr (Sum.inr (f, ψ, false)))))
    (fun f ψ => frobeniusSymbol p n (extendedSystem2 ρ Λ μ use (Sum.inr (Sum.inr (f, ψ, true)))))
    (by simp [extendedSystem2, frobeniusSymbol]) (fun f ψ hψ => by simp [extendedSystem2, hψ, frobeniusSymbol])
    (fun f ψ hψ => by simp [extendedSystem2, hψ, frobeniusSymbol]) (fun _ => rfl)
    (fun f => by simp only [map_sub, map_mul, map_sum, extend_lift])
  beta_reduce at hAux
  rw [hAux]
  have hrel : ∀ j, frobeniusSymbol p n (extendedSystem2 ρ Λ μ use j) ∈
      relationSpace p (PrimeCoordinates.PrimeFieldClosure p) n k' (fun i => symbol p n (extendedSystem2 ρ Λ μ use i)) :=
    fun j => symbol_coeff_zero_pow_mem_relation_space hn k' (by omega) _ j
  have hN : ∀ {x y : CombinationSystem p n (Ext ι Φ Ψ)}, x ∈ relationSpace p (PrimeCoordinates.PrimeFieldClosure p) n k'
      (fun i => symbol p n (extendedSystem2 ρ Λ μ use i)) →
      y ∈ weightAtMost p (fun _ : Ext ι Φ Ψ => n) (PrimeCoordinates.PrimeFieldClosure p) 1 (k' : ℝ) →
      x * y ∈ (Submodule.span (PrimeCoordinates.PrimeFieldClosure p) {frobeniusSymbol p n (X (Sum.inr (Sum.inl 0) : Ext ι Φ Ψ))} ⊔
        relationSpace p (PrimeCoordinates.PrimeFieldClosure p) n k' (fun i => symbol p n (extendedSystem2 ρ Λ μ use i))) *
          weightAtMost p (fun _ : Ext ι Φ Ψ => n) (PrimeCoordinates.PrimeFieldClosure p) 1 (k' : ℝ) :=
    fun hx hy => Submodule.mul_mem_mul (Submodule.mem_sup_right hx) hy
  have hW : frobeniusSymbol p n (X (Sum.inr (Sum.inl 3))) * extend2 p n (Φ := Φ) (Ψ := Ψ) P +
      ∑ f, ∑ ψ ∈ use f, frobeniusSymbol p n (X (Sum.inr (Sum.inr (Sum.inr (f, ψ, true))))) * extend2 p n (R f ψ) -
      frobeniusSymbol p n (X (Sum.inr (Sum.inl 2))) * frobeniusSymbol p n (X (Sum.inr (Sum.inl 1))) *
        ∑ f, ∑ ψ ∈ use f, frobeniusSymbol p n (X (Sum.inr (Sum.inr (Sum.inr (f, ψ, false))))) * extend2 p n (R f ψ) ∈
      weightAtMost p (fun _ : Ext ι Φ Ψ => n) (PrimeCoordinates.PrimeFieldClosure p) 1 (k' : ℝ) :=
    sub_mem (add_mem (mem_weight_at_most_of_le11 (by linarith) (mul_mem_weightAtMost (hb1 _) hPBound4))
      (sum_mem fun f _ => sum_mem fun ψ hψ => mem_weight_at_most_of_le11 (by linarith) (mul_mem_weightAtMost (hb1 _) (hRBound2 f ψ hψ))))
      (mem_weight_at_most_of_le11 (by linarith) (mul_mem_weightAtMost (mul_mem_weightAtMost (hb1 _) (hb1 _)) hS))
  have hRelation2 : ∀ i, (fun i => symbol p n (extendedSystem2 ρ Λ μ use i)) (Sum.inl i) =
      WittVector.map (reindexWittCoordinates (PrimeCoordinates.PrimeFieldClosure p) n (Sum.inl : ι →
          Ext ι Φ Ψ)).toRingHom (symbol p n (ρ i)) := fun i => by
    show symbol p n (rename Sum.inl (ρ i)) = _
    rw [symbol_eq_eval_witt_variables, symbol_eq_eval_witt_variables, map_rename, eval_witt_variables_rename]
  have hEstimate := reindex_relation_space_le reindex_weight_bounds ev_reindex_witt_coordinates p
      (PrimeCoordinates.PrimeFieldClosure p) ι (Ext ι Φ Ψ) κ _ n k k' Sum.inl Sum.inl
    (fun i => symbol p n (ρ i)) (fun i => symbol p n (extendedSystem2 ρ Λ μ use i)) (by omega) hRelation2
  have hOff2 : ∀ f, extend2 p n (Φ := Φ) (Ψ := Ψ) (frobeniusSymbol p n (Λ f) * P - ∑ ψ ∈ use f, frobeniusSymbol p n (μ f ψ) * R f ψ) ∈
      relationSpace p (PrimeCoordinates.PrimeFieldClosure p) n k' (fun i => symbol p n (extendedSystem2 ρ Λ μ use i)) *
        weightAtMost p (fun _ : Ext ι Φ Ψ => n) (PrimeCoordinates.PrimeFieldClosure p) 1 ((1 : ℝ) * k) := fun f => by
    rw [extend_eq_rename_inl]
    have := Submodule.mem_map_of_mem (f := (reindexWittCoordinates (PrimeCoordinates.PrimeFieldClosure p) n (Sum.inl : ι →
        Ext ι Φ Ψ)).toLinearMap) (hMapMem3 f)
    rw [truncatedRelationSpace, Submodule.map_mul] at this
    exact SetLike.le_def.1 (mul_le_mul' hEstimate hRenameWeight) this
  have hWeightMul2 : weightAtMost p (fun _ : Ext ι Φ Ψ => n) (PrimeCoordinates.PrimeFieldClosure p) 1 ((1 : ℝ) * k) *
      weightAtMost p (fun _ : Ext ι Φ Ψ => n) (PrimeCoordinates.PrimeFieldClosure p) 1 2 ≤ weightAtMost p (fun _ :
          Ext ι Φ Ψ => n) (PrimeCoordinates.PrimeFieldClosure p) 1 (k' : ℝ) :=
    Submodule.mul_le.2 fun a ha b hb => mem_weight_at_most_of_le11 (by linarith) (mul_mem_weightAtMost ha hb)
  refine add_mem (Submodule.mul_mem_mul (Submodule.mem_sup_left (Submodule.mem_span_singleton_self _)) hW) ?_
  refine add_mem (add_mem (add_mem (hN (hrel _) (mem_weight_at_most_of_le11 (by linarith) hPBound4)) ?_) ?_) (sum_mem fun f _ => ?_)
  · exact sum_mem fun f _ => sum_mem fun ψ hψ => hN (hrel _) (mem_weight_at_most_of_le11 (by linarith) (hRBound2 f ψ hψ))
  · exact sum_mem fun f _ => sum_mem fun ψ hψ => hN (hrel _) (mem_weight_at_most_of_le11 (by linarith)
      (mul_mem_weightAtMost (hb1 _) (hRBound2 f ψ hψ)))
  · rw [show ∀ a b : CombinationSystem p n (Ext ι Φ Ψ), a * b = b * a from fun a b => mul_comm a b]
    have h2 : frobeniusSymbol p n (X (Sum.inr (Sum.inr (Sum.inl (f, true))))) - frobeniusSymbol p n (X (Sum.inr (Sum.inl 1))) *
        frobeniusSymbol p n (X (Sum.inr (Sum.inr (Sum.inl (f, false))))) ∈
        weightAtMost p (fun _ : Ext ι Φ Ψ => n) (PrimeCoordinates.PrimeFieldClosure p) 1 2 :=
      sub_mem (mem_weight_at_most_of_le11 (by norm_num) (hb1 _)) (mem_weight_at_most_of_le11 (by norm_num)
          (mul_mem_weightAtMost (hb1 _) (hb1 _)))
    have h3 := Submodule.mul_mem_mul (hOff2 f) h2
    rw [mul_assoc] at h3
    exact SetLike.le_def.1 (mul_le_mul' le_sup_right le_rfl) (SetLike.le_def.1 (mul_le_mul' le_rfl hWeightMul2) h3)

theorem witt_remainder_identity : WittRemainderIdentity := by
  intro p _ n k k' G E ι κ Φ Ψ _ w ρ Λ lam μ mu use τ t P hn hk ht hTauCoord hTau9 hMapEqSum hP hExp
  obtain ⟨R, h₁, h₂, -⟩ := exists_weighted_remainders p n k k' G E ι κ Φ Ψ w ρ Λ lam μ mu use τ t P hn hk ht
      hTauCoord hTau9 hMapEqSum hP hExp
  exact ⟨R, h₁, h₂⟩

end ArithmeticCore.Flat
