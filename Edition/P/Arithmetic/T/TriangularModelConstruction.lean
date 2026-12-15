/- Reading edition
Builds finitely generated integral models compatible with derivations by triangular
induction over finite degree steps, using monotonicity of the model property and the
trivial case over the empty basis.
-/

module
public import P.Arithmetic.S.ShiftChainIterationAndJacobianBounds

@[expose] public section

noncomputable section
namespace ArithmeticCore.EffectiveTranscendence
open MvPolynomial ArithmeticCore.V ArithmeticCore.V.Vojta ArithmeticCore.EffectiveHeights.LiftedPairHeightBounds

namespace TriangularModelConstruction

private theorem bounded_rename_of_injective33 {σ τ : Type} {f : σ → τ} (hf : Function.Injective f) {b : ℕ}
    {P : MvPolynomial σ ℤ} (h : Bounded2 b P) : Bounded2 b (rename f P) := by
  classical
  refine ⟨(totalDegree_rename_le f P).trans h.1, ?_⟩
  rw [support_rename_of_injective hf,
    Finset.sum_image fun _ _ _ _ h => Finsupp.mapDomain_injective hf h]
  simpa only [coeff_rename_mapDomain f hf] using h.2

private theorem algOfSize_of_comp_injective {κ ι K : Type} [CommRing K] {g : ℕ} {y : ι → K} {φ : κ → ι}
    (hφ : Function.Injective φ) {x : K} (h : AlgOfSize2 g (y ∘ φ) x) : AlgOfSize2 g y x := by
  obtain ⟨H, hHNonneg, hErrorBound, hH⟩ := h
  have heq : (fun o : Option ι => o.elim x y) ∘ Option.map φ = fun o => o.elim x (y ∘ φ) := by
    funext o
    cases o <;> rfl
  refine ⟨rename (Option.map φ) H, fun h0 => hHNonneg (rename_injective _ (Option.map_injective hφ) ?_),
    bounded_rename_of_injective33 (Option.map_injective hφ) hErrorBound, ?_⟩
  · rw [h0, map_zero]
  · rw [aeval_rename, heq]
    exact hH

private theorem importedIsModel_mono {M ι κ : Type} [Field M] [CharZero M] {O : ValuationSubring M} {S S' : Set M}
    {ξ : ι → M} {compositeMap : κ → M} {R : Subalgebra ℚ M} (h : importedIsModel O S ξ R) (hS : S' ⊆ S)
    (hξ : ∀ j, ∃ l, ξ j = compositeMap l) : importedIsModel O S' compositeMap R := by
  obtain ⟨hfg, hO, hmem, hD⟩ := h
  refine ⟨hfg, hO, fun s hs => hmem s (hS hs), fun D hDXi => ?_⟩
  obtain ⟨h₁, h₂⟩ := hD D fun j => by
    obtain ⟨l, hl⟩ := hξ j
    rw [hl]
    exact hDXi l
  exact ⟨h₁, fun s hs => h₂ s (hS hs)⟩

private theorem mem_bot_of_quot_of_size_of_is_empty {M σ : Type} [Field M] [CharZero M] [IsEmpty σ] {g : ℕ} {w : σ → M} {x : M}
    (h : QuotOfSize2 g w x) : x ∈ (⊥ : Subalgebra ℚ M) := by
  obtain ⟨A, B, -, -, hB, hAB⟩ := h
  rw [eq_C_of_isEmpty A, eq_C_of_isEmpty B, aeval_C, aeval_C] at *
  simp only [algebraMap_int_eq, eq_intCast] at hB hAB
  have hx : x = ((A.coeff 0 / B.coeff 0 : ℚ) : M) := by
    rw [Rat.cast_div, Rat.cast_intCast, Rat.cast_intCast]
    exact eq_div_of_mul_eq hB (by rw [mul_comm]; exact hAB)
  rw [hx]
  exact Algebra.mem_bot.2 ⟨_, eq_ratCast _ _⟩

private theorem importedIsModel_empty_basis {M σ ι : Type} [Field M] [CharZero M] [IsEmpty σ] (O : ValuationSubring M)
    (hq : ∀ q : ℚ, (q : M) ∈ O) (g : ℕ) (w : σ → M) (ξ : ι → M) :
    importedIsModel O {x | QuotOfSize2 g w x} ξ ⊥ := by
  have hD : ∀ (D : Derivation ℚ M M) (r : M), r ∈ (⊥ : Subalgebra ℚ M) → D r = 0 := by
    intro D r hr
    obtain ⟨q, rfl⟩ := Algebra.mem_bot.1 hr
    exact D.map_algebraMap q
  refine ⟨Subalgebra.fg_bot, fun r hr => ?_, fun s hs _ => mem_bot_of_quot_of_size_of_is_empty hs, fun D _ =>
      ⟨fun r hr => ?_, fun s hs => ?_⟩⟩
  · obtain ⟨q, rfl⟩ := Algebra.mem_bot.1 hr
    simpa using hq q
  · rw [hD D r hr]
    exact isIntegral_zero
  · rw [hD D s (mem_bot_of_quot_of_size_of_is_empty hs), zero_div]
    exact isIntegral_zero

end TriangularModelConstruction

open TriangularModelConstruction in
theorem triangular_model_construction : EffectiveTranscendence.TriangularModelConstruction := by
  intro a G G' hG hG' hAlg hFiniteDegreeSteps M _ _ _ O n g t hq ht hn
  classical
  have derivation_triangular_induction : ∀ k ≤ n, ∀ h, ∃ (α : Fin n → M) (R : Subalgebra ℚ M),
      (∀ j : Fin n, (j : ℕ) < k →
        AlgOfSize2 (G^[2 * k] h) (fun l : {l : Fin n // (l : ℕ) < j} => t l) (α j)) ∧
      importedIsModel O {x | AlgOfSize2 h (fun l : {l : Fin n // (l : ℕ) < k} => t l) x}
        (fun l : {l : Fin n // (l : ℕ) < k} => t l - α l) R := by
    intro k
    induction k with
    | zero =>
      intro _ h
      have : IsEmpty {l : Fin n // (l : ℕ) < 0} := ⟨fun l => Nat.not_lt_zero _ l.2⟩
      obtain ⟨R, hR⟩ := hAlg M {l : Fin n // (l : ℕ) < 0} {l : Fin n // (l : ℕ) < 0} O n h t Subtype.val
        (fun l => t l - (0 : Fin n → M) l) ⊥ hq ht hn Subtype.val_injective (importedIsModel_empty_basis O hq _ _ _)
      exact ⟨0, R, fun j hj => absurd hj (Nat.not_lt_zero _), hR⟩
    | succ k ih =>
      intro hk h
      obtain ⟨α, R, hTriangle, hR⟩ := ih (by omega) (G (G h))
      let levelStepCount : Fin n := ⟨k, by omega⟩
      let e : Option {l : Fin n // (l : ℕ) < k} → Fin n := fun o => o.elim levelStepCount Subtype.val
      have he : Function.Injective e := by
        rintro (_ | a) (_ | b) hab
        · rfl
        · have : k = (b : Fin n) := congrArg Fin.val hab
          exact absurd b.2 (by omega)
        · have : ((a : Fin n) : ℕ) = k := congrArg Fin.val hab
          exact absurd a.2 (by omega)
        · exact congrArg some (Subtype.ext hab)
      obtain ⟨β, R₁, hβ, hR₁⟩ := hFiniteDegreeSteps M {l : Fin n // (l : ℕ) < k} {l : Fin n // (l : ℕ) < k} O (G h) (t ∘ e)
        (fun l => t l - α l) R (ht.1.comp e he) hR
      obtain ⟨R₂, hR₂⟩ := hAlg M _ _ O n h t e _ R₁ hq ht hn he hR₁
      refine ⟨Function.update α levelStepCount β, R₂, fun j hj => ?_, importedIsModel_mono hR₂ ?_ ?_⟩
      · rcases Nat.lt_succ_iff_lt_or_eq.1 hj with hj | hj
        · rw [Function.update_of_ne (fun h' => by rw [h'] at hj; exact lt_irrefl _ hj)]
          have hsize : G^[2 * (k + 1)] h = G^[2 * k] (G (G h)) := by
            rw [show 2 * (k + 1) = 2 * k + 2 by ring, Function.iterate_add_apply]
            rfl
          rw [hsize]
          exact hTriangle j hj
        · have hj' : j = levelStepCount := Fin.ext hj
          subst hj'
          rw [Function.update_self]
          exact alg_of_size_mono2 (hG.iterate_mono_in_count (i := 2) (by omega) le_rfl) hβ
      · intro x hx
        let φ : {l : Fin n // (l : ℕ) < k + 1} → Option {l : Fin n // (l : ℕ) < k} :=
          fun l => if hl : (l : ℕ) < k then some ⟨l, hl⟩ else none
        have hPhiEq3 : ∀ l, e (φ l) = l := by
          intro l
          simp only [φ]
          split_ifs with hl
          · rfl
          · show levelStepCount = (l : Fin n)
            exact Fin.ext (show k = ((l : Fin n) : ℕ) by have := l.2; omega)
        have hφ : Function.Injective φ := fun l m hlm => Subtype.ext (by rw [← hPhiEq3 l, ← hPhiEq3 m, hlm])
        have hcomp : (t ∘ e) ∘ φ = fun l : {l : Fin n // (l : ℕ) < k + 1} => t l := by
          funext l
          simp only [Function.comp_apply, hPhiEq3]
        exact algOfSize_of_comp_injective hφ (hcomp ▸ hx)
      · rintro (_ | m)
        · refine ⟨⟨levelStepCount, Nat.lt_succ_self k⟩, ?_⟩
          show (t ∘ e) none - β = t levelStepCount - Function.update α levelStepCount β levelStepCount
          rw [Function.update_self]
          rfl
        · refine ⟨⟨m, Nat.lt_succ_of_lt m.2⟩, ?_⟩
          have hm : (m : Fin n) ≠ levelStepCount := fun h' =>
            absurd (congrArg Fin.val h') (show ((m : Fin n) : ℕ) ≠ k from m.2.ne)
          show t m - α m = t m - Function.update α levelStepCount β m
          rw [Function.update_of_ne hm]
  obtain ⟨α, R, hTriangle, hR⟩ := derivation_triangular_induction n le_rfl g
  refine ⟨α, R, fun j => ?_, importedIsModel_mono hR (fun x hx => ?_) fun l => ⟨l, rfl⟩⟩
  · have hsize : G^[2 * n] g ≤ G' g :=
      (hG.iterate_mono_in_count (by omega) le_rfl).trans (hG' g)
    refine algOfSize_of_comp_injective (φ := fun l : Set.Iio j => (⟨l, Set.mem_Iio.1 l.2⟩ : {l : Fin n // (l : ℕ) < j}))
      (fun l m hlm => Subtype.ext (congrArg Subtype.val hlm)) ?_
    exact alg_of_size_mono2 hsize (hTriangle j j.isLt)
  · exact algOfSize_of_comp_injective (φ := fun j : Fin n => (⟨j, j.isLt⟩ : {l : Fin n // (l : ℕ) < n}))
      (fun l m hlm => congrArg Subtype.val hlm) hx

end ArithmeticCore.EffectiveTranscendence
