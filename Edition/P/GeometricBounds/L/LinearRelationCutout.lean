/- Reading edition
Builds the linear relation cutout from bounded rational denominators, small integer
vectors respecting all rational relations, residue fields of characteristic zero, and
trailing coefficients of polynomials vanishing at uniformizer-extended points.
-/

import P.Vojta.G.GrowthIterationAndJumpClosure
import P.Vojta.B.BoundedIntegerPolynomialClosure
import P.Arithmetic.D.DegreeBoundFromInvertedCoordinate
import P.Arithmetic.V.ValuativeTracePolynomiality
import P.Arithmetic.I.InvertingIndependentCoordinates
import P.GeometricBounds.D.DivisorialLogJacobianPipelineSpec

noncomputable section

namespace ArithmeticCore.MilnorWood2.CombinedExplicitBoundsForm

open MvPolynomial Module ArithmeticCore.V ArithmeticCore.V.Vojta
open MvPolynomial Module ArithmeticCore.V ArithmeticCore.V.Vojta

namespace derive_linear_relation_cutout

theorem nat_abs_coeff_zero_le_two_pow {g : ℕ} (A : MvPolynomial Empty ℤ) (hA : Bounded2 g A) :
    (A.coeff 0).natAbs ≤ 2 ^ g := by
  by_cases h0 : A.coeff 0 = 0
  · simp [h0]
  · have hm : (0 : Empty →₀ ℕ) ∈ A.support := by simpa [MvPolynomial.mem_support_iff] using h0
    exact le_trans (Finset.single_le_sum (f := fun a => (A.coeff a).natAbs)
      (fun _ _ => Nat.zero_le _) hm) hA.2

theorem aeval_empty_eq_coeff_zero {K : Type} [CommRing K] (w : Empty → K) (A : MvPolynomial Empty ℤ) :
    aeval w A = ((A.coeff 0 : ℤ) : K) := by
  conv_lhs => rw [MvPolynomial.eq_C_of_isEmpty A]
  simp

theorem exists_rat_of_mem_gen_empty {K : Type} [Field K] [CharZero K] (x : K) (c : Empty → K) (hx : x ∈ gen c) :
    ∃ q : ℚ, (q : K) = x := by
  have : gen c = ⊥ := by
    simp only [gen, Set.range_eq_empty]
    exact IntermediateField.adjoin_empty ℚ K
  rw [this, IntermediateField.mem_bot] at hx
  obtain ⟨q, rfl⟩ := hx
  exact ⟨q, (eq_ratCast _ q).symm⟩

theorem rat_cast_mem_gen {K : Type} [Field K] [CharZero K] (c : Empty → K) (q : ℚ) :
    (q : K) ∈ gen c := by
  have := (gen c).algebraMap_mem q
  rwa [eq_ratCast] at this

theorem exists_bounded_num_den {G : ℕ → ℕ} (hQ : Size2.Quot G) (E : IndependentParameterField) (g : ℕ) (hτ : Fintype.card E.τ ≤ g)
    (q : ℚ) (hq : AlgOfSize2 g E.y (q : E.K)) : ∃ α β : ℤ, β ≠ 0 ∧ α.natAbs ≤ 2 ^ G g ∧
      β.natAbs ≤ 2 ^ G g ∧ (β : ℚ) * q = α := by
  have hF : E.StructuralData g (fun e : Empty => (e.elim : E.K)) := ⟨hτ, by simp, fun e => e.elim⟩
  obtain ⟨A, B, hA, hB, hB0, hAB⟩ := hQ E g Empty _ _ hF hq (rat_cast_mem_gen _ q)
  refine ⟨A.coeff 0, B.coeff 0, ?_, nat_abs_coeff_zero_le_two_pow A hA, nat_abs_coeff_zero_le_two_pow B hB, ?_⟩
  · intro h; apply hB0; rw [aeval_empty_eq_coeff_zero, h]; simp
  · rw [aeval_empty_eq_coeff_zero, aeval_empty_eq_coeff_zero] at hAB
    apply (Rat.cast_injective (α := E.K))
    push_cast
    exact hAB

end derive_linear_relation_cutout

namespace derive_linear_relation_cutout

theorem natAbs_prod_le_pow_card {ι : Type} (s : Finset ι) (f : ι → ℤ) (M : ℕ) (hf : ∀ j, (f j).natAbs ≤ M) :
    (∏ j ∈ s, f j).natAbs ≤ M ^ s.card := by
  classical
  induction s using Finset.induction_on with
  | empty => simp
  | insert a s ha ih =>
    rw [Finset.prod_insert ha, Finset.card_insert_of_notMem ha, Int.natAbs_mul, pow_succ, mul_comm]
    exact Nat.mul_le_mul ih (hf a)

theorem exists_bounded_int_vector_orth_relations {G : ℕ → ℕ} (hG : ∀ b, b ≤ G b) (hS : Size2.Span G) (hQ : Size2.Quot G)
    (E : IndependentParameterField) (g N : ℕ) (r : Fin N → E.K) (l₀ : Fin N) (hr1 : r l₀ = 1)
    (hτ : Fintype.card E.τ ≤ g) (hN : N ≤ g) (hr : ∀ i, AlgOfSize2 g E.y (r i)) :
    ∃ a : Fin N → ℤ, a ≠ 0 ∧ (∀ i, (a i).natAbs ≤ 2 ^ (G (G g) * N)) ∧
      ∀ c : Fin N → ℚ, ∑ i, (c i : E.K) * r i = 0 → ∑ i, c i * (a i : ℚ) = 0 := by
  classical
  have h1 : LinearIndepOn ℚ id ({1} : Set E.K) :=
    LinearIndepOn.singleton' (fun q hq => by simpa [Algebra.smul_def, eq_ratCast] using hq)
  obtain ⟨b, hbt, h1b, hSpan, hli⟩ := exists_linearIndepOn_id_extension h1
    (Set.singleton_subset_iff.2 ⟨l₀, hr1⟩ : ({1} : Set E.K) ⊆ Set.range r)
  let _ : Fintype b := ((Set.finite_range r).subset hbt).fintype
  have hLinIndep : LinearIndependent ℚ (fun t : b => (t : E.K)) := hli
  have hb : ∀ t : b, ∃ i, r i = t := fun t => hbt t.2
  choose ib hib using hb
  have hcard : Fintype.card b ≤ N := by
    have := Fintype.card_le_of_injective ib (fun s t h => Subtype.ext (by rw [← hib s, ← hib t, h]))
    simpa using this
  have hFAux4 : E.StructuralData g (fun t : b => (t : E.K)) :=
    ⟨hτ, hcard.trans hN, fun t => by show AlgOfSize2 g E.y (t : E.K); rw [← hib t]; exact hr _⟩
  have hFc : E.StructuralData g (fun e : Empty => (e.elim : E.K)) := ⟨hτ, by simp, fun e => e.elim⟩
  have hCoeffBound : ∀ i, ∃ q : b → ℚ, (∀ t, AlgOfSize2 (G g) E.y (q t : E.K)) ∧
      r i = ∑ t, (q t : E.K) * t := by
    intro i
    have hmem : r i ∈ Submodule.span (gen fun e : Empty => (e.elim : E.K))
        (Set.range fun t : b => (t : E.K)) := by
      rw [Subtype.range_coe]
      exact Submodule.span_le_restrictScalars ℚ _ _ (hSpan ⟨i, rfl⟩)
    obtain ⟨a, ha, hx⟩ := hS E g Empty (↥b) _ _ (r i) hFc hFAux4 (hr i) hmem
    choose q hq using fun t => exists_rat_of_mem_gen_empty (a t) _ (ha t).1
    refine ⟨q, fun t => by rw [hq]; exact (ha t).2, ?_⟩
    rw [hx]; simp [hq]
  choose q hqs hqr using hCoeffBound
  let t₀ : b := ⟨1, h1b rfl⟩
  have key : ∀ c : Fin N → ℚ, ∑ i, (c i : E.K) * r i = 0 → ∑ i, c i * q i t₀ = 0 := by
    intro c hc
    have : ∑ t : b, (∑ i, c i * q i t) • (t : E.K) = 0 := by
      rw [← hc]
      simp only [Algebra.smul_def, eq_ratCast, Rat.cast_sum, Rat.cast_mul, Finset.sum_mul]
      conv_rhs => arg 2; ext i; rw [hqr i, Finset.mul_sum]
      rw [Finset.sum_comm]
      exact Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun t _ => by ring
    exact Fintype.linearIndependent_iff.1 hLinIndep _ this t₀
  have hqLower : q l₀ t₀ = 1 := by
    have : ∑ t : b, (q l₀ t - if t = t₀ then 1 else 0) • (t : E.K) = 0 := by
      simp only [sub_smul, Finset.sum_sub_distrib, ite_smul, one_smul, zero_smul,
        Finset.sum_ite_eq', Finset.mem_univ, ite_true]
      rw [sub_eq_zero]
      rw [show ((t₀ : b) : E.K) = r l₀ from hr1.symm, hqr l₀]
      simp [Algebra.smul_def, eq_ratCast]
    have := Fintype.linearIndependent_iff.1 hLinIndep _ this t₀
    simpa [sub_eq_zero] using this
  choose α β hβ hα hBetaBound hαβ using fun i =>
    exists_bounded_num_den hQ E (G g) (hτ.trans (hG g)) (q i t₀) (hqs i t₀)
  have hcast : ∀ i, ((α i * ∏ j ∈ Finset.univ.erase i, β j : ℤ) : ℚ) =
      q i t₀ * ∏ j, (β j : ℚ) := by
    intro i
    rw [← Finset.mul_prod_erase Finset.univ (fun j => (β j : ℚ)) (Finset.mem_univ i), ← mul_assoc,
      mul_comm (q i t₀), hαβ i]
    push_cast; ring
  refine ⟨fun i => α i * ∏ j ∈ Finset.univ.erase i, β j, ?_, ?_, ?_⟩
  · intro h
    have := congrArg (fun f => ((f l₀ : ℤ) : ℚ)) h
    simp only [Pi.zero_apply, Int.cast_zero] at this
    rw [hcast, hqLower, one_mul] at this
    exact Finset.prod_ne_zero_iff.2 (fun j _ => by exact_mod_cast hβ j) this
  · intro i
    have hN1 : 1 ≤ N := Nat.one_le_iff_ne_zero.2 (fun h => by subst h; exact l₀.elim0)
    rw [Int.natAbs_mul]
    calc (α i).natAbs * (∏ j ∈ Finset.univ.erase i, β j).natAbs
        ≤ 2 ^ G (G g) * (2 ^ G (G g)) ^ (Finset.univ.erase i).card :=
          Nat.mul_le_mul (hα i) (natAbs_prod_le_pow_card _ _ _ hBetaBound)
      _ = 2 ^ (G (G g) * N) := by
          rw [Finset.card_erase_of_mem (Finset.mem_univ i), Finset.card_univ, Fintype.card_fin,
            ← pow_succ', ← pow_mul, Nat.sub_add_cancel hN1]
  · intro c hc
    have h0 := key c hc
    have : ∑ i, c i * ((α i * ∏ j ∈ Finset.univ.erase i, β j : ℤ) : ℚ) =
        (∑ i, c i * q i t₀) * ∏ j, (β j : ℚ) := by
      rw [Finset.sum_mul]
      exact Finset.sum_congr rfl fun i _ => by rw [hcast, mul_assoc]
    rw [this, h0, zero_mul]

end derive_linear_relation_cutout

namespace derive_linear_relation_cutout

section
variable {K : Type} [Field K] [CharZero K] (O : ValuationSubring K)

def ratHomToSubring (hO : ∀ q : ℚ, (q : K) ∈ O) : ℚ →+* O :=
  (algebraMap ℚ K).codRestrict O (fun q => by simpa [eq_ratCast] using hO q)

theorem residue_field_char_zero (hO : ∀ q : ℚ, (q : K) ∈ O) : CharZero (IsLocalRing.ResidueField O) := by
  have hf := ((IsLocalRing.residue O).comp (ratHomToSubring O hO)).injective
  exact (RingHom.charZero_iff hf).1 inferInstance

omit [CharZero K] in
theorem residue_aeval_eq_aeval_residue {σ : Type} (w : σ → O) (P : MvPolynomial σ ℤ) :
    IsLocalRing.residue O (aeval w P) = aeval (fun i => IsLocalRing.residue O (w i)) P := by
  have e : (IsLocalRing.residue O).comp (aeval (R := ℤ) w).toRingHom =
      (aeval (R := ℤ) (fun i => IsLocalRing.residue O (w i))).toRingHom := by
    apply MvPolynomial.ringHom_ext
    · intro r; simp
    · intro i; simp
  exact RingHom.congr_fun e P

theorem trailing_coeff_ne_zero_and_residue_root {σ : Type} (π : O) (hPiNeZero : π ≠ 0) (hπ : π ∈ IsLocalRing.maximalIdeal O)
    (w : σ → O) (H : MvPolynomial (Option σ) ℤ) (hH : H ≠ 0)
    (h : aeval (fun o => o.elim π w) H = 0) :
    (optionEquivLeft ℤ σ H).trailingCoeff ≠ 0 ∧
      aeval (fun i => IsLocalRing.residue O (w i)) (optionEquivLeft ℤ σ H).trailingCoeff = 0 := by
  set Q := optionEquivLeft ℤ σ H with hQ
  have hQNonneg : Q ≠ 0 := by
    intro h0; apply hH; apply (optionEquivLeft ℤ σ).injective; rw [← hQ, h0, map_zero]
  refine ⟨Polynomial.trailingCoeff_nonzero_iff_nonzero.2 hQNonneg, ?_⟩
  have heval : aeval (fun o => o.elim π w) H = Q.eval₂ (aeval (R := ℤ) w).toRingHom π := by
    have : (aeval (fun o : Option σ => o.elim π w)).toRingHom =
        (Polynomial.eval₂RingHom (aeval (R := ℤ) w).toRingHom π).comp
          (optionEquivLeft ℤ σ).toRingEquiv.toRingHom := by
      apply MvPolynomial.ringHom_ext
      · intro r; simp
      · intro o; cases o <;> simp [optionEquivLeft_X_none, optionEquivLeft_X_some]
    exact RingHom.congr_fun this H
  set f := (aeval (R := ℤ) w).toRingHom
  set hK6 := Q.natTrailingDegree
  have hsum : ∑ k ∈ Q.support, f (Q.coeff k) * π ^ (k - hK6) = 0 := by
    have h2 : (∑ k ∈ Q.support, f (Q.coeff k) * π ^ (k - hK6)) * π ^ hK6 = 0 := by
      rw [Finset.sum_mul, ← h, heval, Polynomial.eval₂_eq_sum, Polynomial.sum_def]
      refine Finset.sum_congr rfl fun k hk => ?_
      rw [mul_assoc, ← pow_add,
        Nat.sub_add_cancel (Polynomial.natTrailingDegree_le_of_mem_supp k hk)]
    rcases mul_eq_zero.1 h2 with h3 | h3
    · exact h3
    · exact absurd h3 (pow_ne_zero hK6 hPiNeZero)
  have hres := congrArg (IsLocalRing.residue O) hsum
  rw [map_sum, map_zero, Finset.sum_eq_single hK6] at hres
  · rw [map_mul, map_pow, Nat.sub_self, pow_zero, mul_one] at hres
    rw [← residue_aeval_eq_aeval_residue]
    exact hres
  · intro k hk hNonzero
    have := Polynomial.natTrailingDegree_le_of_mem_supp k hk
    rw [map_mul, map_pow, (IsLocalRing.residue_eq_zero_iff π).2 hπ, zero_pow (by omega), mul_zero]
  · intro h; exact absurd (Polynomial.natTrailingDegree_mem_support_of_nonzero hQNonneg) h

theorem residues_alg_indep_of_unit_values (hO : ∀ q : ℚ, (q : K) ∈ O) {m : ℕ} (z : Fin m → K) (hz : ∀ i, z i ∈ O)
    (hind : ∀ P : MvPolynomial (Fin m) ℚ, P ≠ 0 → O.valuation (aeval z P) = 1) :
    letI := residue_field_char_zero O hO
    AlgebraicIndependent ℚ (fun i => IsLocalRing.residue O ⟨z i, hz i⟩) := by
  letI := residue_field_char_zero O hO
  set ψ : MvPolynomial (Fin m) ℚ →+* O := eval₂Hom (ratHomToSubring O hO) (fun i => ⟨z i, hz i⟩)
  have h1 : ∀ P, ((ψ P : O) : K) = aeval z P := by
    intro P
    have e : O.subtype.comp ψ = (aeval z).toRingHom := by
      apply MvPolynomial.ringHom_ext
      · intro r; simp [ψ, ratHomToSubring, eq_ratCast]
      · intro i; simp [ψ]
    exact RingHom.congr_fun e P
  have h2 : ∀ P, IsLocalRing.residue O (ψ P) =
      aeval (fun i => IsLocalRing.residue O ⟨z i, hz i⟩) P := by
    intro P
    have e : (IsLocalRing.residue O).comp ψ =
        (aeval (fun i => IsLocalRing.residue O ⟨z i, hz i⟩)).toRingHom := by
      apply MvPolynomial.ringHom_ext
      · intro r
        simp only [RingHom.coe_comp, Function.comp_apply, AlgHom.toRingHom_eq_coe, RingHom.coe_coe,
          aeval_C]
        rw [eq_ratCast (algebraMap ℚ _) r]
        simp [ψ]
        exact eq_ratCast ((IsLocalRing.residue O).comp (ratHomToSubring O hO)) r
      · intro i; simp [ψ]
    exact RingHom.congr_fun e P
  rw [algebraicIndependent_iff]
  intro P hP
  by_contra hNonzero
  have hu : IsUnit (ψ P) := (O.valuation_eq_one_iff _).2 (by rw [h1]; exact hind P hNonzero)
  exact (IsLocalRing.residue_ne_zero_iff_isUnit _).2 hu (by rw [h2]; exact hP)

end

end derive_linear_relation_cutout

namespace derive_linear_relation_cutout

theorem alg_of_size_mono2 {g g' : ℕ} (hg : g ≤ g') {τ K : Type} [CommRing K] {y : τ → K} {x : K}
    (h : AlgOfSize2 g y x) : AlgOfSize2 g' y x := by
  obtain ⟨H, hH, hb, he⟩ := h
  exact ⟨H, hH, ⟨hb.1.trans hg, hb.2.trans (Nat.pow_le_pow_right (by norm_num) hg)⟩, he⟩

theorem map_aeval_int {R S : Type} [CommRing R] [CommRing S] (f : R →+* S) {σ : Type} (w : σ → R)
    (P : MvPolynomial σ ℤ) : f (aeval w P) = aeval (fun i => f (w i)) P := by
  have e : f.comp (aeval (R := ℤ) w).toRingHom = (aeval (R := ℤ) (fun i => f (w i))).toRingHom := by
    apply MvPolynomial.ringHom_ext
    · intro r; simp
    · intro i; simp
  exact RingHom.congr_fun e P

theorem bounded_option_equiv_left_coeff3 {σ : Type} {g : ℕ} (H : MvPolynomial (Option σ) ℤ) (hH : Bounded2 g H)
    (k : ℕ) :
    Bounded2 g ((optionEquivLeft ℤ σ H).coeff k) := by
  obtain ⟨-, -, -, -, -, -, -, -, -, -, -, -, -, -, -, hInjOpt, -⟩ := polynomial_bound_properties2 σ σ g g 0 0
  exact (hInjOpt H hH).2 k

end derive_linear_relation_cutout

theorem derive_linear_relation_cutout : DeriveLinearRelationCutout := by
  classical
  intro G G' hL hEstimates s d N X φ O hy hφ hUpper hl
  obtain ⟨hMAux8, -, hSize5, -, hQuot, hSpan4, -⟩ := hEstimates
  have hGrowth9 := hL.1
  have hG : ∀ b, b ≤ G b := fun b => (hGrowth9.lowerTail b).le
  let E : IndependentParameterField := { K := X.K, τ := Fin X.n, y := X.τ, indep := X.basis.1 }
  have hn : X.n ≤ s := by
    have hT : Function.Injective X.T := fun a b h =>
      X.basis.1.injective (by show X.y (X.T a) = X.y (X.T b); rw [h])
    have := Fintype.card_le_of_injective _ hT
    simp only [Fintype.card_fin] at this
    exact this.trans hy.1
  obtain ⟨z, ⟨hOrdBound, hEvalMem3⟩, hzs, hind⟩ := hUpper
  obtain ⟨l, hl⟩ := hl
  obtain ⟨l₀, -, hl₀⟩ :=
    Finset.univ.exists_max_image (fun i => O.valuation (φ i)) ⟨l, Finset.mem_univ _⟩
  have hφ₀ : φ l₀ ∉ O := by
    intro h
    apply hl
    rw [← O.valuation_le_one_iff] at h ⊢
    exact (hl₀ l (Finset.mem_univ _)).trans h
  have hPhiNe : φ l₀ ≠ 0 := fun h => hφ₀ (h ▸ O.zero_mem)
  set π := (φ l₀)⁻¹ with hPermDef
  have hValLtOne11 : O.valuation π < 1 := by
    rw [← O.mem_nonunits_iff, O.mem_nonunits_iff_or]
    right; rwa [inv_inv]
  have hPiMem : π ∈ O := O.mem_of_valuation_le_one _ hValLtOne11.le
  have hPiNeZero : π ≠ 0 := inv_ne_zero hPhiNe
  set x : Fin N → X.K := fun i => φ i * π with hxDef
  have hx : ∀ i, x i ∈ O := by
    intro i
    rw [← O.valuation_le_one_iff]
    simp only [hxDef, hPermDef, map_mul, map_inv₀]
    exact mul_inv_le_one_of_le₀ (hl₀ i (Finset.mem_univ _)) zero_le
  letI : CharZero (IsLocalRing.ResidueField O) := derive_linear_relation_cutout.residue_field_char_zero O hOrdBound
  let E' : IndependentParameterField :=
    { K := IsLocalRing.ResidueField O
      τ := Fin (X.n - 1)
      y := fun j => IsLocalRing.residue O ⟨z j, hEvalMem3 j⟩
      indep := derive_linear_relation_cutout.residues_alg_indep_of_unit_values O hOrdBound z hEvalMem3 hind }
  let r : Fin N → E'.K := fun i => IsLocalRing.residue O ⟨x i, hx i⟩
  have hPiSurj : AlgOfSize2 (G s) E.y π := (hMAux8 E s (φ l₀) (φ l₀) (hφ.2 l₀) (hφ.2 l₀)).2.2.2.1
  have hxs : ∀ i, AlgOfSize2 (G (G s)) E.y (x i) := fun i =>
    (hMAux8 E (G s) (φ i) π (derive_linear_relation_cutout.alg_of_size_mono2 (hG s) (hφ.2 i)) hPiSurj).2.1
  have hr : ∀ i, AlgOfSize2 (G (G (G s))) E'.y (r i) := by
    intro i
    let w : Option (Option (Fin (X.n - 1))) → X.K := fun o => o.elim π fun o' => o'.elim (x i) z
    have hSqrtLe4 : s ≤ G (G s) := (hG s).trans (hG _)
    have hComm : E.StructuralData (G (G s)) w := by
      refine ⟨?_, ?_, ?_⟩
      · show Fintype.card (Fin X.n) ≤ _; simp only [Fintype.card_fin]; exact hn.trans hSqrtLe4
      · simp only [Fintype.card_option, Fintype.card_fin]
        have := hGrowth9.add_two_le_growth s
        have := hG (G s)
        omega
      · rintro (_ | _ | j)
        · exact derive_linear_relation_cutout.alg_of_size_mono2 (hG _) hPiSurj
        · exact hxs i
        · exact derive_linear_relation_cutout.alg_of_size_mono2 hSqrtLe4 (hzs j)
    have hnot : ¬ AlgebraicIndependent ℚ w := by
      intro hw
      have h1 := hw.cardinalMk_le_trdeg
      rw [← X.basis.cardinalMk_eq_trdeg] at h1
      simp only [Cardinal.mk_fintype, Fintype.card_option, Fintype.card_fin, Nat.cast_le] at h1
      omega
    obtain ⟨H, hHNonneg, hErrorBound, hEigen⟩ := hSize5 E (G (G s)) _ w hComm hnot
    let π' : O := ⟨π, hPiMem⟩
    let w' : Option (Fin (X.n - 1)) → O := fun o => o.elim ⟨x i, hx i⟩ fun j => ⟨z j, hEvalMem3 j⟩
    have hOAux : aeval (fun o => o.elim π' w') H = 0 := by
      have e : O.subtype (aeval (fun o => o.elim π' w') H) = 0 := by
        rw [derive_linear_relation_cutout.map_aeval_int]
        have hEvalSingle : (fun o : Option (Option (Fin (X.n - 1))) => O.subtype (o.elim π' w')) = w := by
          funext o; rcases o with _ | _ | j <;> rfl
        rw [hEvalSingle]; exact hEigen
      exact (map_eq_zero_iff O.subtype Subtype.val_injective).1 e
    have hPiMemMaximal2 : π' ∈ IsLocalRing.maximalIdeal O := (O.valuation_lt_one_iff π').2 hValLtOne11
    have hPiPrimeNe : π' ≠ 0 := fun h => hPiNeZero (congrArg Subtype.val h)
    obtain ⟨hP0, hP⟩ := derive_linear_relation_cutout.trailing_coeff_ne_zero_and_residue_root O π' hPiPrimeNe
        hPiMemMaximal2 w' H hHNonneg hOAux
    refine ⟨_, hP0, derive_linear_relation_cutout.bounded_option_equiv_left_coeff3 H hErrorBound _, ?_⟩
    have hEvalSingle : (fun j => IsLocalRing.residue O (w' j)) = fun o => o.elim (r i) E'.y := by
      funext o; rcases o with _ | j <;> rfl
    rw [← hEvalSingle]; exact hP
  have hr1 : r l₀ = 1 := by
    show IsLocalRing.residue O ⟨x l₀, hx l₀⟩ = 1
    rw [show (⟨x l₀, hx l₀⟩ : O) = 1 from Subtype.ext (by simp [hxDef, hPermDef, hPhiNe])]
    exact map_one _
  have hg1 : s ≤ G (G (G s)) := (hG s).trans ((hG _).trans (hG _))
  obtain ⟨a, ha0, habs, hrel⟩ := derive_linear_relation_cutout.exists_bounded_int_vector_orth_relations hG hSpan4 hQuot E'
      (G (G (G s))) N r l₀
    hr1 (by show Fintype.card (Fin (X.n - 1)) ≤ _; simp only [Fintype.card_fin]; omega)
    (hφ.1.trans hg1) hr
  refine ⟨a, ha0, fun i => (habs i).trans (Nat.pow_le_pow_right (by norm_num) ?_), ?_⟩
  · have h5 : G (G (G (G (G s)))) = G^[5] s := rfl
    have hPowerBound2 : N ≤ G^[5] s := hφ.1.trans (hGrowth9.le_growth_iterate 5 s)
    rw [h5]
    exact hL.le (hGrowth9.val_prod_le_add le_rfl hPowerBound2) (by norm_num)
  · intro c hc
    apply hrel c
    have e : (∑ i, derive_linear_relation_cutout.ratHomToSubring O hOrdBound (c i) * (⟨x i, hx i⟩ : O)) =
        (⟨π, hPiMem⟩ : O) * ⟨_, hc⟩ := by
      apply Subtype.ext
      simp only [AddSubmonoidClass.coe_finsetSum, MulMemClass.coe_mul, Finset.mul_sum,
        Algebra.smul_def]
      refine Finset.sum_congr rfl fun i _ => ?_
      simp [derive_linear_relation_cutout.ratHomToSubring, hxDef, eq_ratCast]
      ring
    have e2 := congrArg (IsLocalRing.residue O) e
    rw [map_mul, (IsLocalRing.residue_eq_zero_iff (⟨π, hPiMem⟩ : O)).2
      ((O.valuation_lt_one_iff ⟨π, hPiMem⟩).2 hValLtOne11),
      zero_mul, map_sum] at e2
    rw [← e2]
    refine Finset.sum_congr rfl fun i _ => ?_
    rw [map_mul]
    congr 1
    exact (eq_ratCast ((IsLocalRing.residue O).comp (derive_linear_relation_cutout.ratHomToSubring O hOrdBound)) (c i)).symm

end ArithmeticCore.MilnorWood2.CombinedExplicitBoundsForm
