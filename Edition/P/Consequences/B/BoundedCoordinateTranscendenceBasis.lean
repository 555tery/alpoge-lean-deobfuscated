/- Reading edition
Uses a bounded generic lift to select a transcendence basis over ℚ from generic point
coordinates with uniformly bounded algebraic relations for all coordinates.
-/

module
public import P.Consequences.E.EffectiveFrameAndLocalHeightStatements
public import P.Consequences.G.GenericFramesAndBaseLocusDimension
public import P.Consequences.E.EvaluationAfterParameterSpecialization
public import Mathlib.FieldTheory.AlgebraicClosure
public import Mathlib.FieldTheory.IsAlgClosed.AlgebraicClosure
public import Mathlib.RingTheory.AlgebraicIndependent.AlgebraicClosure
public import Mathlib.RingTheory.AlgebraicIndependent.TranscendenceBasis
import P.Vojta.P.PolynomialCoefficientNormEstimates

@[expose] public section

noncomputable section
namespace ArithmeticResults.LogCotangent2
namespace DeriveBoundedFrameExistence
open MvPolynomial ArithmeticCore.V.Vojta

private theorem mem_range_algebraMap_of_isRoot {E Ω : Type} [Field E] [CharZero E] [IsAlgClosed E] [Field Ω] [Algebra E Ω]
    {μ : MvPolynomial Unit ℤ} (hμ : μ ≠ 0) {c : Ω} (hc : aeval (fun _ => c) μ = 0) : ∃ e, algebraMap E Ω e = c := by
  have hDataZ : IsAlgebraic ℤ c := by
    by_contra h
    have hind : AlgebraicIndependent ℤ fun _ : Unit => c := algebraicIndependent_unique_type_iff.2 h
    exact hμ (hind (hc.trans (map_zero _).symm))
  have hint : IsIntegral E c := (hDataZ.extendScalars (algebraMap ℤ E).injective_int).isIntegral
  exact RingHom.mem_range.1 (minpoly.mem_range_of_degree_eq_one E c
    (IsAlgClosed.degree_eq_one_of_irreducible E (minpoly.irreducible hint)))

private theorem algOfSize_comp_equiv {τ τ' K : Type} [CommRing K] (e : τ ≃ τ') {y : τ' → K} {a : K} {g : ℕ}
    (h : AlgOfSize2 g y a) : AlgOfSize2 g (y ∘ e) a := by
  obtain ⟨H, hHNonneg, hErrorBound, hH⟩ := h
  refine ⟨rename (Option.map e.symm) H, fun h0 => hHNonneg ?_, hErrorBound.rename _, ?_⟩
  · exact rename_injective _ (Option.map_injective e.symm.injective) (h0.trans (map_zero _).symm)
  · rw [aeval_rename]
    refine (congrArg (fun v => aeval v H) ?_).trans hH
    funext o
    cases o <;> simp

theorem exists_bounded_coord_trans_basis {G G' : ℕ → ℕ} (hG : Good G) (hGEstimate : BoundedGenericLift G G') {g : ℕ} {k : Type}
    [Field k] [NumberField k] {θ : k} {r : ℕ} {ι : Type} [Fintype ι] {ρ : ι → MvPolynomial (Fin (r + 1)) k}
    (hρ : Homogeneous2 ρ) {ω : importedLogForms ρ} (hD : DataOfSize2 g θ ρ ω) {K : Type} [Field K] [CharZero K] [Algebra k K]
    {o : Fin (r + 1)} {ξ : Fin (r + 1) → K} (hξ : ω.IsGenericPoint2 o ξ) :
    ∃ (m : ℕ) (T : Finset (Fin (r + 1))), g ≤ m ∧ G^[50] m ≤ G' g ∧
      IsTranscendenceBasis ℚ (fun t : T => ξ t) ∧ ∀ l, AlgOfSize2 m (fun t : T => ξ t) (ξ l) := by
  classical
  have hLogEq : r + 1 ≤ g := hD.2.2.2.1
  have hRhoAux5 : ∀ i, Sized2 g θ (ρ i) := hD.2.2.2.2.2.2.1
  obtain ⟨μ, hμ0, hSpan5, hRelBound4⟩ := hD.2.1
  have auxiliaryBlockCompatibility : ∀ b, b ≤ G b := fun b => le_trans (by omega) (le_trans (Nat.le_self_pow (by omega) (b + 2)) (hG.2 b))
  haveI : CharZero (AlgebraicClosure K) :=
    charZero_of_injective_algebraMap (algebraMap K (AlgebraicClosure K)).injective
  let y : Option (Fin (r + 1)) → K := fun i => i.elim (algebraMap k K θ) ξ
  let x : Option (Fin (r + 1)) → AlgebraicClosure K := fun i => algebraMap K (AlgebraicClosure K) (y i)
  obtain ⟨m, Ω, _, _, _, W, T, hgm, hMG, hspec, hbasis, hsize, hActionAux⟩ :=
    hGEstimate g (Option (Fin (r + 1))) (AlgebraicClosure K) x (by simp; omega)
  letI algW : Algebra k Ω := ((algebraMap (AlgebraicClosure K) Ω).comp
    ((algebraMap K (AlgebraicClosure K)).comp (algebraMap k K))).toAlgebra
  have h2 : 2 ≤ G^[50] m :=
    le_trans (le_trans (by omega) (le_trans (Nat.le_self_pow (by omega) (m + 2)) (hG.2 m)))
      (Function.id_le_iterate_of_id_le auxiliaryBlockCompatibility 49 (G m))
  have hgLe : g ≤ G^[50] m := hgm.trans (Function.id_le_iterate_of_id_le auxiliaryBlockCompatibility 50 m)
  have hxy : ∀ h : MvPolynomial (Option (Fin (r + 1))) ℤ,
      aeval x h = algebraMap K (AlgebraicClosure K) (aeval y h) :=
    fun h => (comp_aeval_apply (f := y) (algebraMap K (AlgebraicClosure K)).toIntAlgHom h).symm
  have hEvalZero : ∀ h : MvPolynomial (Option (Fin (r + 1))) ℤ, Bounded2 (G^[50] m) h → aeval y h = 0 →
      aeval W h = 0 := fun h hh hy =>
    by_contra fun hNonzero => hActionAux h hh hNonzero ((hxy h).trans (by rw [hy, map_zero]))
  have hInvSmul : ∀ h : MvPolynomial (Option (Fin (r + 1))) ℤ, aeval W h = 0 → aeval y h = 0 := by
    intro h hW
    have h1 := hspec (MvPolynomial.map (algebraMap ℤ (AlgebraicClosure K)) h)
      (by rw [aeval_map_algebraMap]; exact hW)
    rw [aeval_map_algebraMap, hxy] at h1
    exact (algebraMap K (AlgebraicClosure K)).injective (h1.trans (map_zero _).symm)
  have hWNone : W none = algebraMap k Ω θ := by
    have hMuSpec11 : aeval (fun _ : Unit => W none) μ = 0 := by
      have h := hEvalZero (rename (fun _ => none) μ) ((hSpan5.rename _).mono hgLe) (by
        rw [aeval_rename]
        have h := comp_aeval_apply (f := fun _ : Unit => θ) (algebraMap k K).toIntAlgHom μ
        rw [hRelBound4, map_zero] at h
        exact h.symm)
      rwa [aeval_rename] at h
    obtain ⟨e, he⟩ := mem_range_algebraMap_of_isRoot (E := AlgebraicClosure K) hμ0 hMuSpec11
    have hx0 := hspec (X none - C e) (by
      rw [map_sub, aeval_X, aeval_C, ← he]
      exact sub_self _)
    rw [map_sub, aeval_X, aeval_C, sub_eq_zero, Algebra.algebraMap_self, RingHom.id_apply] at hx0
    rw [← he, ← hx0]
    rfl
  let combined : Fin (r + 1) → Ω := fun l => W (some l)
  have hTransfer26 : ∀ p : MvPolynomial (Fin (r + 1)) k, Sized2 g θ p → aeval ξ p = 0 → aeval combined p = 0 := by
    intro p ⟨q, hq, hqp⟩ hp
    have hy0 : aeval y q = 0 := by
      rw [GeneratedCotangent2.aeval_eq_aeval_specialise θ q y rfl, hqp]
      exact hp
    have h := hEvalZero q (hq.mono hgLe) hy0
    rwa [GeneratedCotangent2.aeval_eq_aeval_specialise θ q W hWNone, hqp] at h
  have hOrigin : combined o = 1 := by
    have h := hEvalZero (X (some o) - 1) (((bounded_X _).sub2 (bounded_one 1)).mono h2) (by
      rw [map_sub, aeval_X, map_one]
      exact sub_eq_zero.2 hξ.1.2.1)
    rwa [map_sub, aeval_X, map_one, sub_eq_zero] at h
  have hRhoVanish : ∀ i, aeval combined (ρ i) = 0 := fun i => hTransfer26 _ (hRhoAux5 i) (hξ.1.2.2 i)
  have hrel : ∀ p : MvPolynomial (Fin (r + 1)) k, aeval ξ p = 0 → aeval combined p = 0 := by
    intro p hp
    have h := CodimensionTwoHeightTransfer.aeval_normalized_eq_zero_of_generic ω hρ hξ combined hRhoVanish
        (by rw [hOrigin]; exact one_ne_zero) p hp
    have he : (fun l => combined l / combined o) = combined := by
      funext l
      rw [hOrigin, div_one]
    rwa [he] at h
  have hnone : none ∉ T := by
    intro hT
    refine hbasis.1.transcendental ⟨none, hT⟩ ?_
    change IsAlgebraic (AlgebraicClosure K) (W none)
    rw [hWNone]
    exact isAlgebraic_algebraMap (algebraMap K (AlgebraicClosure K) (algebraMap k K θ))
  let T₀ : Finset (Fin (r + 1)) := Finset.univ.filter fun l => some l ∈ T
  let e : T₀ ≃ T := Equiv.ofBijective (fun t => ⟨some t.1, (Finset.mem_filter.1 t.2).2⟩) (by
    constructor
    · intro a b hab
      exact Subtype.ext (Option.some_injective _ (congrArg Subtype.val hab))
    · rintro ⟨_ | l, hl⟩
      · exact absurd hl hnone
      · exact ⟨⟨l, Finset.mem_filter.2 ⟨Finset.mem_univ _, hl⟩⟩, rfl⟩)
  have hAevalKernel : ∀ p : MvPolynomial T₀ k, aeval (fun t : T₀ => combined t) p = 0 → p = 0 := by
    intro p hp
    have hE : AlgebraicIndependent (AlgebraicClosure K) fun t : T₀ => combined t := hbasis.1.comp e e.injective
    have h0 := algebraicIndependent_iff.1 hE
      (MvPolynomial.map ((algebraMap K (AlgebraicClosure K)).comp (algebraMap k K)) p) (by
        rw [aeval_def, eval₂_map]
        exact hp)
    exact MvPolynomial.map_injective _ (RingHom.injective _) (h0.trans (map_zero _).symm)
  have hAlgIndep12 : AlgebraicIndependent k fun t : T₀ => ξ t := by
    rw [algebraicIndependent_iff]
    intro p hp
    apply hAevalKernel p
    have h := hrel (rename (fun t : T₀ => t.1) p) (by rw [aeval_rename]; exact hp)
    rwa [aeval_rename] at h
  have hXiIndependent : AlgebraicIndependent ℚ fun t : T₀ => ξ t :=
    hAlgIndep12.restrictScalars (algebraMap ℚ k).injective
  have hAtomCount2 : ∀ l, AlgOfSize2 m (fun t : T₀ => ξ t) (ξ l) := by
    intro l
    obtain ⟨H, hHNonneg, hErrorBound, hH⟩ := algOfSize_comp_equiv e (hsize (some l))
    refine ⟨H, hHNonneg, hErrorBound, ?_⟩
    let f : Option T₀ → Option (Fin (r + 1)) := fun o => o.elim (some l) fun t => some t.1
    have h := hInvSmul (rename f H) (by
      rw [aeval_rename]
      refine (congrArg (fun v => aeval v H) ?_).trans hH
      funext o
      cases o <;> rfl)
    rw [aeval_rename] at h
    refine (congrArg (fun v => aeval v H) ?_).trans h
    funext o
    cases o <;> rfl
  have hXiAlgebraic : ∀ l, IsAlgebraic (IntermediateField.adjoin ℚ (Set.range fun t : T₀ => ξ t)) (ξ l) := by
    intro l
    have hnot : ¬ AlgebraicIndependent ℚ (fun o : Option T₀ => o.elim (ξ l) fun t : T₀ => ξ t) := by
      intro hi
      obtain ⟨H, hHNonneg, -, hH⟩ := hAtomCount2 l
      exact hHNonneg ((hi.restrictScalars (algebraMap ℤ ℚ).injective_int) (hH.trans (map_zero _).symm))
    rw [hXiIndependent.option_iff_transcendental] at hnot
    rw [IntermediateField.isAlgebraic_adjoin_iff]
    by_contra hc
    exact hnot hc
  have hBaseAlgebraic : ∀ c : k,
      IsAlgebraic (IntermediateField.adjoin ℚ (Set.range fun t : T₀ => ξ t)) (algebraMap k K c) := by
    intro c
    have hc : IsAlgebraic ℚ (algebraMap k K c) := (Algebra.IsAlgebraic.isAlgebraic (R := ℚ) c).algebraMap
    exact IsAlgebraic.tower_top _ hc
  have imported_bound_spec : ∀ z : K, IsAlgebraic (IntermediateField.adjoin ℚ (Set.range fun t : T₀ => ξ t)) z := by
    let L : IntermediateField k K :=
      (algebraicClosure (IntermediateField.adjoin ℚ (Set.range fun t : T₀ => ξ t)) K).toSubfield.toIntermediateField
        fun c => mem_algebraicClosure_iff.2 (hBaseAlgebraic c)
    have hle : IntermediateField.adjoin k (Set.range ξ) ≤ L :=
      IntermediateField.adjoin_le_iff.2 (Set.range_subset_iff.2 fun l => mem_algebraicClosure_iff.2 (hXiAlgebraic l))
    intro z
    have hz : z ∈ L := hle (by rw [hξ.2.1]; exact IntermediateField.mem_top)
    exact mem_algebraicClosure_iff.1 hz
  have hXiBasis : IsTranscendenceBasis ℚ fun t : T₀ => ξ t := by
    rw [hXiIndependent.isTranscendenceBasis_iff_isAlgebraic, ← IntermediateField.isAlgebraic_adjoin_iff_top]
    exact ⟨imported_bound_spec⟩
  exact ⟨m, T₀, hgm, hMG, hXiBasis, hAtomCount2⟩

end DeriveBoundedFrameExistence
end ArithmeticResults.LogCotangent2
