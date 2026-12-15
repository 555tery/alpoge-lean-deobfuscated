/- Reading edition
Proves nonvanishing criteria for bounded specializations, extends specialization by an
inverse polynomial value and establishes monotonicity of bounds on frame data.
-/

module
public import P.Consequences.U.UniformBoundsForArithmeticPointActions
public import P.Vojta.P.PolynomialCoefficientNormEstimates

@[expose] public section

noncomputable section
namespace ArithmeticResults.LogCotangent2
open MvPolynomial ArithmeticCore.V.Vojta

section ImportedGeneralCase
variable {e : ℕ} {ι τ E Ω : Type} [Field E] [Field Ω] [Algebra E Ω]

private theorem aeval_option_eq_eval_option_equiv_left2 {R σ A : Type} [CommRing R] [CommRing A] [Algebra R A] (a : A) (v : σ → A)
    (P : MvPolynomial (Option σ) R) :
    aeval (fun o : Option σ => o.elim a v) P = (optionEquivLeft R σ P).eval₂ (aeval v).toRingHom a := by
  induction P using MvPolynomial.induction_on with
  | C r => rw [optionEquivLeft_C, Polynomial.eval₂_C]; simp
  | add p q hp hq => simp [hp, hq]
  | mul_X p o hp => cases o <;> simp [hp, optionEquivLeft_X_none, optionEquivLeft_X_some]

theorem ImportedGeneralCase.mono {e' : ℕ} {W : ι → Ω} {T : Finset ι} {w : ι → E} (h : ImportedGeneralCase e W T w) (he : e' ≤ e) :
    ImportedGeneralCase e' W T w :=
  ⟨h.1, fun hx => h.2 (hx.mono he)⟩

theorem general_case_of_bounded_nonvanishing [CharZero E] {W : ι → Ω} {T : Finset ι} {w : ι → E} (hs : SpecializesPolynomialRelations E W w)
    (hind : AlgebraicIndependent E fun t : T => W t)
    (h : ∀ H : MvPolynomial ι ℤ, Bounded2 e H → aeval W H ≠ 0 → aeval w H ≠ 0) : ImportedGeneralCase e W T w := by
  refine ⟨hs, ?_⟩
  rintro ⟨H, hHNeZero7, hHSpec18, hEstimate11⟩
  refine h (rename Subtype.val H) (hHSpec18.rename _) ?_ ?_
  · rw [aeval_rename]
    intro h0
    apply hHNeZero7
    have h1 : aeval (fun t : T => W t) (MvPolynomial.map (algebraMap ℤ E) H) = 0 := by
      rw [aeval_map_algebraMap]; exact h0
    have h2 := algebraicIndependent_iff.1 hind _ h1
    exact MvPolynomial.map_injective _ (RingHom.injective_int _) (by rw [h2, map_zero])
  · rw [aeval_rename]; exact hEstimate11

theorem SpecializesPolynomialRelations.adjoin_inverse {W : ι → Ω} {w : ι → E} (hs : SpecializesPolynomialRelations E W w) (B : MvPolynomial ι E)
    (hB : aeval w B ≠ 0) :
    SpecializesPolynomialRelations E (fun o : Option ι => o.elim (aeval W B)⁻¹ W) (fun o : Option ι => o.elim (aeval w B)⁻¹ w) := by
  classical
  have hB' : aeval W B ≠ 0 := fun h0 => hB (hs B h0)
  intro Q hQ
  obtain ⟨p, hp⟩ : ∃ p, p = optionEquivLeft E ι Q := ⟨_, rfl⟩
  have key : ∀ {A : Type} [Field A] [Algebra E A] (v : ι → A), aeval v B ≠ 0 →
      aeval (fun o : Option ι => o.elim (aeval v B)⁻¹ v) Q * aeval v B ^ p.natDegree =
        aeval v (∑ i ∈ Finset.range (p.natDegree + 1), p.coeff i * B ^ (p.natDegree - i)) := by
    intro A _ _ v hWitness
    rw [aeval_option_eq_eval_option_equiv_left2, ← hp, Polynomial.eval₂_eq_sum_range' _ (Nat.lt_succ_self _), Finset.sum_mul, map_sum]
    refine Finset.sum_congr rfl fun i hi => ?_
    have upperScaleNN : i ≤ p.natDegree := Nat.lt_succ_iff.1 (Finset.mem_range.1 hi)
    rw [map_mul, map_pow]
    change aeval v (p.coeff i) * ((aeval v) B)⁻¹ ^ i * (aeval v) B ^ p.natDegree = _
    rw [mul_assoc, inv_pow, pow_sub₀ _ hWitness upperScaleNN, mul_comm (_⁻¹)]
  have h1 := key W hB'
  rw [hQ, zero_mul] at h1
  have h2 := key w hB
  rw [hs _ h1.symm] at h2
  exact (mul_eq_zero.1 h2).resolve_right (pow_ne_zero _ hB)

theorem aeval_ne_zero_of_bounded_algebraicity [CharZero E] {W : ι → Ω} {w : ι → E} (hs : SpecializesPolynomialRelations E W w) (j : τ → ι)
    (hind : AlgebraicIndependent E (W ∘ j)) (hw : ¬ Exceptional2 e (w ∘ j)) (A : MvPolynomial ι E)
    (hA : AlgOfSize2 e (W ∘ j) (aeval W A)) (h0 : aeval W A ≠ 0) : aeval w A ≠ 0 := by
  classical
  intro hUpper4
  obtain ⟨H, hHNeZero7, hHSpec18, hEstimate11⟩ := hA
  obtain ⟨p, hp⟩ : ∃ p, p = optionEquivLeft ℤ τ H := ⟨_, rfl⟩
  have hp0 : p ≠ 0 := fun h => hHNeZero7 ((optionEquivLeft ℤ τ).injective (by rw [← hp, h, map_zero]))
  obtain ⟨m, hm⟩ : ∃ m, m = p.natTrailingDegree := ⟨_, rfl⟩
  obtain ⟨q, hq⟩ : Polynomial.X ^ m ∣ p :=
    Polynomial.X_pow_dvd_iff.2 fun _ hd => Polynomial.coeff_eq_zero_of_lt_natTrailingDegree (hm ▸ hd)
  have hqPos2 : q.coeff 0 = p.trailingCoeff := by
    rw [Polynomial.trailingCoeff, ← hm, hq]
    simp [Polynomial.coeff_X_pow_mul']
  have hqa : q.eval₂ (aeval (W ∘ j)).toRingHom (aeval W A) = 0 := by
    rw [aeval_option_eq_eval_option_equiv_left2, ← hp, hq, Polynomial.eval₂_mul, Polynomial.eval₂_X_pow] at hEstimate11
    exact (mul_eq_zero.1 hEstimate11).resolve_left (pow_ne_zero _ h0)
  have key : ∀ {B : Type} [CommRing B] [Algebra E B] (v : ι → B),
      aeval v ((q.map ((MvPolynomial.map (algebraMap ℤ E)).comp (rename j).toRingHom)).eval A) =
        q.eval₂ (aeval (v ∘ j)).toRingHom (aeval v A) := by
    intro B _ _ v
    rw [Polynomial.eval, ← AlgHom.coe_toRingHom, Polynomial.hom_eval₂, Polynomial.eval₂_map]
    congr 1
    exact MvPolynomial.ringHom_ext (fun r => by simp) fun i => by simp
  have h1 := hs _ ((key W).trans hqa)
  rw [key, hUpper4, Polynomial.eval₂_at_zero, hqPos2] at h1
  refine hw ⟨p.trailingCoeff, mt Polynomial.trailingCoeff_eq_zero.1 hp0, ?_, h1⟩
  rw [Polynomial.trailingCoeff, hp]
  exact hHSpec18.coeff_option_equiv_left _

theorem ImportedGeneralCase.aeval_numerator_ne_zero [CharZero E] {W : ι → Ω} {T : Finset ι} {w : ι → E} (h : ImportedGeneralCase e W T w)
    (hind : AlgebraicIndependent E fun t : T => W t) {a : Ω} (A B : MvPolynomial ι E) (hB : aeval w B ≠ 0)
    (ha : a * aeval W B = aeval W A) (hsize : AlgOfSize2 e (fun t : T => W t) a) (h0 : a ≠ 0) :
    aeval w A ≠ 0 := by
  have hB' : aeval W B ≠ 0 := fun h0 => hB (h.1 B h0)
  have hRealization : ∀ {F : Type} [Field F] [Algebra E F] (v : ι → F) (u : F),
      aeval (fun o : Option ι => o.elim u v) (X none * rename some A) = u * aeval v A := by
    intro F _ _ v u
    rw [map_mul, aeval_X, aeval_rename]
    rfl
  have ha' : aeval (fun o : Option ι => o.elim (aeval W B)⁻¹ W) (X none * rename some A) = a := by
    rw [hRealization, ← ha]
    field_simp
  have key := aeval_ne_zero_of_bounded_algebraicity (h.1.adjoin_inverse B hB) (fun t : T => some (t : ι)) hind h.2
    (X none * rename some A) (by rw [ha']; exact hsize) (by rw [ha']; exact h0)
  exact fun hA => key (by rw [hRealization, hA, mul_zero])

end ImportedGeneralCase

theorem BoundedExceptionalSet.mono {g g' : ℕ} {E : Type} [Field E] {V : Finset E} (h : BoundedExceptionalSet g V) (hg : g ≤ g') :
    BoundedExceptionalSet g' V :=
  ⟨h.1.trans hg, fun t ht => (h.2 t ht).mono hg⟩

theorem BoundedExceptionalSet.union2 {g g' : ℕ} {E : Type} [Field E] [DecidableEq E] {V V' : Finset E} (h : BoundedExceptionalSet g V)
    (h' : BoundedExceptionalSet g' V') : BoundedExceptionalSet (g + g') (V ∪ V') := by
  refine ⟨(Finset.card_union_le V V').trans (Nat.add_le_add h.1 h'.1), fun t ht => ?_⟩
  rcases Finset.mem_union.1 ht with ht | ht
  · exact (h.2 t ht).mono (Nat.le_add_right g g')
  · exact (h'.2 t ht).mono (Nat.le_add_left g' g)

namespace ProductCompatibility

theorem DataAndLawsOfSize.mono {S : ProductCompatibility} {g g' : ℕ} {θ : S.k} (h : S.DataAndLawsOfSize g θ) (hg : g ≤ g') : S.DataAndLawsOfSize g' θ := by
  obtain ⟨hι, hD, hL⟩ := h
  obtain ⟨h1, ⟨μ, hμ, hb, hz⟩, h3, h4, h5, h6, h7, hAuxBound⟩ := hD
  refine ⟨hι, ⟨h1, ⟨μ, hμ, hb.mono hg, hz⟩, h3.trans hg, h4.trans hg, h5.trans hg, h6.trans hg, fun i => ?_,
    fun a b l => ?_⟩, fun j l => ?_⟩
  · obtain ⟨q, hq, e⟩ := h7 i; exact ⟨q, hq.mono hg, e⟩
  · obtain ⟨q, hq, e⟩ := hAuxBound a b l; exact ⟨q, hq.mono hg, e⟩
  · obtain ⟨q, hq, e⟩ := hL j l; exact ⟨q, hq.mono hg, e⟩

theorem PointOfSize.mono {S : ProductCompatibility} {g g' : ℕ} {L : Type} [Field L] [Algebra S.k L] [Algebra S.E L]
    {δ : S.G.RationalPoint2 L} {o : Fin (S.r + 1)} {b : Fin (S.r + 1) → L} {T : Finset (Fin (S.r + 1))}
    (h : S.PointOfSize g δ o b T) (hg : g ≤ g') : S.PointOfSize g' δ o b T :=
  ⟨h.1, h.2.1, h.2.2.1, fun l => (h.2.2.2 l).mono hg⟩

theorem BoundedDataWithUniversalPoint.mono {S : ProductCompatibility} {g g' : ℕ} {θ : S.k} (h : S.BoundedDataWithUniversalPoint g θ) (hg : g ≤ g') : S.BoundedDataWithUniversalPoint g' θ := by
  obtain ⟨hS, hΛ, K₀, one_le_I_two, alpha_add_three_le_two_pow_I_two, one_le_second_constant, scaled_second_constant_le_aux, Z, pt0, ζ, T₀, hDataZ, hloc⟩ := h
  exact ⟨hS.mono hg, hΛ, K₀, one_le_I_two, alpha_add_three_le_two_pow_I_two, one_le_second_constant, scaled_second_constant_le_aux, Z, pt0, ζ, T₀, hDataZ.mono hg, hloc⟩

def SpecialisationSubgroupData.mono {S : ProductCompatibility} {g g' : ℕ} {Ω : Type} [Field Ω] [Algebra S.k Ω] [Algebra S.E Ω]
    [IsScalarTower S.k S.E Ω] {P : S.G.RationalPoint2 Ω} {o : Fin (S.r + 1)} {ξ : Fin (S.r + 1) → Ω}
    {T : Finset (Fin (S.r + 1))} (Ψ : S.SpecialisationSubgroupData g P o ξ T) (hg : g ≤ g') : S.SpecialisationSubgroupData g' P o ξ T where
  H := Ψ.H
  Q := Ψ.Q
  η := Ψ.η
  p := Ψ.p
  lam := Ψ.lam
  n := Ψ.n
  V := Ψ.V
  sized := Ψ.sized.mono hg
  basis := Ψ.basis
  has_transfer := ⟨Ψ.has_transfer.1, Ψ.has_transfer.2.1, fun l => (Ψ.has_transfer.2.2 l).mono hg⟩
  hHyp3 := Ψ.hHyp3
  size_sub_le := by obtain ⟨o', b, T', h⟩ := Ψ.size_sub_le; exact ⟨o', b, T', h.mono hg⟩
  le := Ψ.le
  exists_semiabelian_pow_eq := Ψ.exists_semiabelian_pow_eq
  index := ⟨Ψ.index.1, Ψ.index.2.1.trans hg, Ψ.index.2.2⟩
  constants := ⟨Ψ.constants.1.mono hg, Ψ.constants.2.1.trans hg, Ψ.constants.2.2⟩
  frame := Ψ.frame
  mapColumn := Ψ.mapColumn
  has_finite_field_model := Ψ.has_finite_field_model

end ProductCompatibility
end ArithmeticResults.LogCotangent2
