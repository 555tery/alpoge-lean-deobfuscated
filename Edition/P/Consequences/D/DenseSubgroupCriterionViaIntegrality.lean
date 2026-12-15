/- Reading edition
Combines linear equations for spans after scalar extension with finite integrality tests
for finitely generated subgroups to establish the unrestricted logarithmic form criterion.
-/

module
public import P.Consequences.L.LinearEquationsForExtendedSpans
public import P.Consequences.D.DerivationRigidityForSpanningForms
public import P.Consequences.S.SpecializationTupleExtension
public import P.Consequences.P.ProjectivePointsAndInvariantFormEvaluation

@[expose] public section

noncomputable section
namespace ArithmeticResults.LogCotangent2
open MvPolynomial

namespace IntegralPointReductionStatement
open DeriveBaseSpanFromDescent

theorem exists_equations_for_span_baseChange {E : Type} [Field E] {g m : ℕ} (e : Fin m → Fin g → E) :
    ∃ (p : ℕ) (lam : Fin p → Fin g → E), ∀ (L : Type) [Field L] [Algebra E L] (t : Fin g → L),
      (∀ i, ∑ a, lam i a • t a = 0) ↔ t ∈ Submodule.span L (Set.range fun j a => algebraMap E L (e j a)) := by
  classical
  obtain ⟨m', e', σ, hOneLeE4, -, hSpan⟩ := FieldDerivations.exists_coordinate_basis (Submodule.span E (Set.range e))
  refine ⟨g, fun i a => (if a = i then 1 else 0) - ∑ s, if a = σ s then e' s i else 0, fun L _ _ t => ?_⟩
  have hExp : ∀ (t : Fin g → L) (i : Fin g),
      ∑ a, ((if a = i then 1 else 0) - ∑ s, if a = σ s then e' s i else 0) • t a =
        t i - ∑ s, e' s i • t (σ s) := by
    intro t i
    simp only [sub_smul, Finset.sum_smul, ite_smul, one_smul, zero_smul, Finset.sum_sub_distrib,
      Finset.sum_ite_eq', Finset.mem_univ, if_true]
    rw [Finset.sum_comm]
    simp only [Finset.sum_ite_eq', Finset.mem_univ, if_true]
  refine ⟨fun ht => ?_, fun ht => ?_⟩
  · have key : t = ∑ s, t (σ s) • fun a => algebraMap E L (e' s a) := by
      funext i
      have hi := ht i
      rw [hExp, sub_eq_zero] at hi
      rw [hi, Finset.sum_apply]
      refine Finset.sum_congr rfl fun s _ => ?_
      rw [Pi.smul_apply, smul_eq_mul, Algebra.smul_def, mul_comm]
    rw [key]
    exact Submodule.sum_mem _ fun s _ => Submodule.smul_mem _ _ (algebra_map_mem_span_of_mem_span (hOneLeE4 s))
  · intro i
    rw [hExp]
    induction ht using Submodule.span_induction with
    | mem x hx =>
      obtain ⟨j, rfl⟩ := hx
      have hj := congrFun (hSpan (e j) (Submodule.subset_span ⟨j, rfl⟩)) i
      simp only [Finset.sum_apply, Pi.smul_apply, smul_eq_mul] at hj
      show algebraMap E L (e j i) - ∑ s, e' s i • algebraMap E L (e j (σ s)) = 0
      rw [sub_eq_zero, hj, map_sum]
      refine Finset.sum_congr rfl fun s _ => ?_
      rw [map_mul, Algebra.smul_def, mul_comm]
    | zero => simp
    | add x y _ _ hx hy =>
      simp only [Pi.add_apply, smul_add, Finset.sum_add_distrib]
      rw [add_sub_add_comm, hx, hy, add_zero]
    | smul c x _ hx =>
      have hc : ∀ s, e' s i • (c • x) (σ s) = c * (e' s i • x (σ s)) := fun s => by
        rw [Pi.smul_apply, smul_eq_mul, mul_smul_comm]
      simp only [hc, ← Finset.mul_sum]
      rw [Pi.smul_apply, smul_eq_mul, ← mul_sub, hx, mul_zero]

theorem exists_finite_integrality_test_fg (hIS : IntegralDifferenceTransfer) {k : Type} [Field k] {r : ℕ} {ι : Type}
    {ρ : ι → MvPolynomial (Fin (r + 1)) k} (hρ : Homogeneous2 ρ) (ω : importedLogForms ρ) (G : ω.importedGroupLaw)
    (E : Type) [Field E] [Algebra k E] (Γ : AddSubgroup (G.RationalPoint2 E)) (hΓ : Γ.FG) :
    ∃ T : Finset E, ∀ O : ValuationSubring E, (∀ t ∈ T, t ∈ O) →
      ∀ γ ∈ Γ, ∀ x, importedLogForms.RationalPoint2.Has2 γ x → HasIntegralChartWithEmptyBoundary ω.Λ O x := by
  classical
  obtain ⟨T₀, hT₀⟩ := hIS k r ι ρ hρ ω G
  obtain ⟨S, hS⟩ := hΓ
  have hch : ∀ P : G.RationalPoint2 E, ∃ (o : Fin (r + 1)) (x : Fin (r + 1) → E), ω.InChart2 o x ∧
      importedLogForms.RationalPoint2.Has2 P x :=
    fun P => importedLogForms.RationalPoint2.exists_normalized_rep hρ (P : ω.RationalPoint2 E)
  choose planeOcticPoly indexedWittVariables hxc using hch
  refine ⟨T₀.image (algebraMap k E) ∪ S.biUnion fun P => Finset.univ.image (indexedWittVariables P), fun O hO γ hγ x hx => ?_⟩
  obtain ⟨H, hH⟩ := hT₀ E O fun t ht => hO _ (Finset.mem_union_left _ (Finset.mem_image_of_mem _ ht))
  have hle : Γ ≤ H := by
    rw [← hS, AddSubgroup.closure_le]
    intro P hP
    refine (hH P (indexedWittVariables P) (hxc P).2).2 ⟨planeOcticPoly P,
        (hxc P).1.1, by rw [(hxc P).1.2.1]; exact one_ne_zero, fun l => ?_⟩
    rw [(hxc P).1.2.1, div_one]
    exact hO _ (Finset.mem_union_right _
      (Finset.mem_biUnion.2 ⟨P, hP, Finset.mem_image_of_mem _ (Finset.mem_univ l)⟩))
  exact (hH γ x hx).1 (hle hγ)

end IntegralPointReductionStatement

open ExactFormsToStableDerivations DeriveBaseSpanFromDescent IntegralPointReductionStatement

theorem dense_subgroup_log_form_criterion : IntegralPointReductionStatement := by
  intro hCK hIdealLe3 hSI hIS hFG hND k _ _ r ι ρ hρ ω G hSp hKeyIneq _ E K _ _ _ _ _ _ _ o ξ h hξ Γ hΓ hd
  classical
  haveI : IsAlgClosed E := IsAlgClosure.isAlgClosed k
  haveI : CharZero E := charZero_of_injective_algebraMap (algebraMap k E).injective
  obtain ⟨⟨m, e, he⟩, C, hN, hCSpec9⟩ := hCK k r ι ρ hρ ω hSp hKeyIneq E K o ξ h hξ
  have hN' : ∀ D : Derivation E K K, PreservesFormImage (logFormLinearMap (E := E) ω o ξ) D ↔ ∀ f ∈ C, D f = 0 := hN
  have hOneLeE4 : ∀ t, (∃ D, PreservesFormImage (logFormLinearMap (E := E) ω o ξ) D ∧ logFormLinearMap ω o ξ D = t) ↔
      t ∈ Submodule.span K (Set.range fun j a => algebraMap E K (e j a)) := he
  obtain ⟨p, lam, hLamBound⟩ := exists_equations_for_span_baseChange e
  have hLamBound4 : ∀ t : Fin ω.g → K, (∀ i, ∑ a, lam i a • t a = 0) →
      ∃ D, PreservesFormImage (logFormLinearMap (E := E) ω o ξ) D ∧ logFormLinearMap ω o ξ D = t :=
    fun t ht => (hOneLeE4 t).2 ((hLamBound K t).1 ht)
  by_cases imported_bound_spec : ∀ D' : Derivation E C C, D' = 0
  · have hVanish2 : ∀ D : Derivation E K K, PreservesFormImage (logFormLinearMap (E := E) ω o ξ) D := fun D => (hN' D).2 fun f hf => by
      obtain ⟨c, hc⟩ := exists_algebra_map_eq_of_is_algebraic (C := C)
        (FieldDerivations.isAlgebraic_of_derivations_zero (K := C) (x := ⟨f, hf⟩) fun D' => by rw [imported_bound_spec D']; rfl)
      have hfc : f = algebraMap E K c := by
        rw [IsScalarTower.algebraMap_apply E C K, hc]
        rfl
      rw [hfc, D.map_algebraMap]
    refine ⟨m, e, fun t => ?_⟩
    rw [← hOneLeE4 t]
    exact ⟨fun ⟨D, _, hD⟩ => ⟨D, hVanish2 D, hD⟩, fun ⟨D, _, hD⟩ => ⟨D, trivial, hD⟩⟩
  · push_neg at imported_bound_spec
    obtain ⟨D', hD'⟩ := imported_bound_spec
    have hmax : ∀ f : K, (∀ v : Derivation C K K, v f = 0) → f ∈ (algebraMap C K).range := by
      intro f hf
      refine ⟨⟨f, hCSpec9 f fun D hD => ?_⟩, rfl⟩
      obtain ⟨v, hWitness⟩ := FieldDerivations.exists_derivation_over_of_vanishes (C := C) D fun c => (hN' D).1 hD _ c.2
      rw [← hWitness]
      exact hf v
    have hSumZero2 : ∀ (v : Derivation C K K) i, ∑ a, lam i a • ω.value2 a o ξ v = 0 := by
      intro v i
      have hV5 : PreservesFormImage (logFormLinearMap (E := E) ω o ξ) (v.restrictScalars E) :=
        (hN' _).2 fun f hf => v.map_algebraMap ⟨f, hf⟩
      exact (hLamBound K _).2 ((hOneLeE4 _).1 ⟨_, hV5, rfl⟩) i
    have hLambdaAux4 : ∀ t : Fin ω.g → E, (∀ i, ∑ a, lam i a * t a = 0) → t ∈ Submodule.span E (Set.range e) := by
      intro t ht
      have h1 := (hLamBound E t).1 fun i => by simpa [smul_eq_mul] using ht i
      simpa using h1
    have hRealization : ∀ j, ∃ v : Derivation C K K, ∀ a, ω.value2 a o ξ v = algebraMap E K (e j a) := by
      intro j
      obtain ⟨D, hD, hScoreEq⟩ := (hOneLeE4 _).2 (Submodule.subset_span ⟨j, rfl⟩)
      obtain ⟨v, hWitness⟩ := FieldDerivations.exists_derivation_over_of_vanishes (C := C) D fun c => (hN' D).1 hD _ c.2
      refine ⟨v, fun a => ?_⟩
      rw [show (⇑v : K → K) = ⇑D from funext hWitness]
      exact (log_form_linear_map_apply ω o ξ D a).symm.trans (congrFun hScoreEq a)
    obtain ⟨N, n, o', y, hy, hcov⟩ := hIdealLe3 k r ι ρ hρ ω G hSp hKeyIneq E C K o ξ h hξ hmax m p e lam
        hLambdaAux4 hSumZero2 hRealization
    obtain ⟨j₀, -⟩ := hcov ⊤ (fun _ => ValuationSubring.mem_top _)
      ⟨o, h.1, by rw [h.2.1]; exact one_ne_zero, fun _ => ValuationSubring.mem_top _⟩
    haveI : CharZero K := charZero_of_injective_algebraMap (algebraMap E K).injective
    set w : Derivation E C C → Fin p → C :=
      fun D i => (n j₀ : C)⁻¹ * ∑ a, lam i a • ω.value2 a (o' j₀) (y j₀) D
    have hrel : ∀ (D : Derivation E K K) (D' : Derivation E C C),
        (∀ f, D (algebraMap C K f) = algebraMap C K (D' f)) →
        ∀ i, algebraMap C K (w D' i) = 1 • ∑ a, lam i a • ω.value2 a o ξ D := by
      intro D D' hD i
      have h1 := (hy j₀).2.2 D D' hD i
      have hnNonneg : (n j₀ : K) ≠ 0 := Nat.cast_ne_zero.2 (hy j₀).1.ne'
      show algebraMap C K ((n j₀ : C)⁻¹ * ∑ a, lam i a • ω.value2 a (o' j₀) (y j₀) D') = _
      rw [map_mul, map_inv₀, map_natCast, h1, one_smul, nsmul_eq_mul, inv_mul_cancel_left₀ hnNonneg]
    have hFormRelation : ∀ j (D' : Derivation E C C) i,
        ∑ a, lam i a • ω.value2 a (o' j) (y j) D' = n j • w D' i := by
      intro j D' i
      apply (algebraMap C K).injective
      obtain ⟨D, hD⟩ := FieldDerivations.exists_derivation_extension (K := K) D'
      rw [(hy j).2.2 D D' hD i, map_nsmul, hrel D D' hD i, one_smul]
    obtain ⟨F, hDiff, hGammaInvariant⟩ := hFG k r ι ρ hρ ω G E Γ hΓ
    obtain ⟨F', hFPrime4, -, hBaseCase5⟩ := exists_coupling ξ hξ (fun j l => algebraMap C K (y j l)) F hDiff
    obtain ⟨T₁, hT₁⟩ := exists_finite_integrality_test_fg hIS hρ ω G E Γ hΓ
    obtain ⟨T₂, hT₂⟩ := hSI r N ω.Λ E K (combinedPointCoords ξ fun j l => algebraMap C K (y j l)) fun O hO hint => hcov O hO hint
    obtain ⟨q, hq, hzEq2⟩ := hND k r ι ρ hρ ω E C N p n o' (fun i => y i.1 i.2) lam w
      (fun j => ⟨(hy j).1, (hy j).2.1, hFormRelation j⟩) ⟨D', hD'⟩
      (fun _ h0 => derivation_eq_zero_of_eval_zero (w' := w) hN' hLamBound4 one_pos hrel hSp h hξ h0)
      (fun _ hs => derivation_eq_zero_of_stability (w' := w) hN' hLamBound4 one_pos hrel hSp hKeyIneq h hξ hs) F' hFPrime4 (T₁ ∪ T₂)
    have hRename : ∀ q₁ : MvPolynomial (Fin N × Fin (r + 1)) E,
        aeval (combinedPointCoords ξ fun j l => algebraMap C K (y j l)) (rename (fun i => (some i.1, i.2)) q₁) =
          algebraMap C K (aeval (fun i => y i.1 i.2) q₁) := by
      intro q₁
      rw [aeval_rename, ← aeval_algebraMap_apply]
      rfl
    obtain ⟨q₀, hq₀, hx₀⟩ := hBaseCase5 (rename (fun i => (some i.1, i.2)) q) (by
      rw [hRename]
      exact (map_ne_zero _).2 hq)
    obtain ⟨γ, hγ, x, hx, hxq, hAevalZero4⟩ := hd q₀ hq₀
    have hxo : x o = 1 := by
      have h1 := hAevalZero4 (X o - 1) (by simp [h.2.1])
      simpa [sub_eq_zero] using h1
    obtain ⟨x', hXPrimeMem4, hXPrimeSpec, hEvalVanish2, hXPrimeAux2, hMapScale⟩ := hx₀ x (fun l =>
        hGammaInvariant γ hγ x o hx hxo l) hxq hAevalZero4
    obtain ⟨O, hTerm, hnot⟩ := hzEq2 (fun i => x' (some i.1, i.2)) (fun i => hXPrimeSpec _)
      (fun q₁ hq₁ => by
        have h1 := hEvalVanish2 (rename (fun i => (some i.1, i.2)) q₁) (by rw [hRename, hq₁, map_zero])
        rw [aeval_rename] at h1
        exact h1)
      (by
        rw [aeval_rename] at hMapScale
        exact hMapScale)
    have hint : HasIntegralChartWithEmptyBoundary ω.Λ O x := hT₁ O (fun t ht => hTerm t (Finset.mem_union_left _ ht)) γ hγ x hx
    have hint' : HasIntegralChartWithEmptyBoundary ω.Λ O fun l => x' (none, l) := by
      have h1 : (fun l => x' (none, l)) = x := funext hXPrimeMem4
      rw [h1]
      exact hint
    obtain ⟨j, hj⟩ := hT₂ x' hEvalVanish2 hXPrimeAux2 O (fun t ht => hTerm t (Finset.mem_union_right _ ht)) hint'
    exact (hnot j hj).elim

end ArithmeticResults.LogCotangent2
