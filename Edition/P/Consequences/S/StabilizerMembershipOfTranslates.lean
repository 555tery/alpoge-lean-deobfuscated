/- Reading edition
Specializes law polynomials at constant coordinates and combines generic point and growth
hypotheses to show that a bounded rational point whose translate lies in the
specialisation locus belongs to its stabilizer.
-/

module
public import P.Consequences.B.BoundedSpecializationAndFrameMonotonicity
public import P.Consequences.B.BoundedChartArithmetic
import P.Consequences.S.SpecialisationLocusInterface

@[expose] public section

noncomputable section
namespace ArithmeticResults.LogCotangent2.ArithmeticDifferencePolyStatement
open MvPolynomial ArithmeticCore.V.Vojta

variable (S : ProductCompatibility)

private theorem const_self (c : S.G.RationalPoint2 S.E) : S.const S.E c = c :=
  (S.G.map_has_coords S.homogeneous _ (importedLogForms.RationalPoint2.has_rep c)).ext
    (by simpa using importedLogForms.RationalPoint2.has_rep c)

private def lawAtConstant (j : Fin S.G.n) (c : Fin (S.r + 1) → S.E) (l : Fin (S.r + 1)) :
    MvPolynomial (Fin (S.r + 1)) S.E :=
  aeval (Sum.elim X fun i => C (c i)) (S.G.law j l)

private theorem aeval_lawAtConstant {L : Type} [Field L] [Algebra S.k L] [Algebra S.E L]
    [IsScalarTower S.k S.E L]
    (j : Fin S.G.n) (c : Fin (S.r + 1) → S.E) (l : Fin (S.r + 1)) (v : Fin (S.r + 1) → L) :
    aeval v (lawAtConstant S j c l) = aeval (Sum.elim v fun i => algebraMap S.E L (c i)) (S.G.law j l) := by
  change ((aeval v).restrictScalars S.k) (lawAtConstant S j c l) = _
  rw [lawAtConstant, ← AlgHom.comp_apply, comp_aeval]
  congr 2
  funext s
  cases s <;> simp

theorem mem_stabilizer_of_translate_mem_locus {G : ℕ → ℕ} (hG : Good G) (hT : QuantitativeInputs G) (lowerBound10 : SpecialisationSizeBound G)
    {g m : ℕ} {θ : S.k} (hS : S.DataAndLawsOfSize g θ) (hgm : g ≤ m) {Ω : Type} [Field Ω] [CharZero Ω]
        [Algebra S.k Ω]
    [Algebra S.E Ω] [IsScalarTower S.k S.E Ω] {P : S.G.RationalPoint2 Ω} {o : Fin (S.r + 1)} {ξ : Fin
        (S.r + 1) → Ω}
    {T : Finset (Fin (S.r + 1))} (hP : S.PointOfSize g P o ξ T) {x : S.G.RationalPoint2 S.E} {w : Fin
        (S.r + 1) → S.E}
    (hx : x.Has2 w) (hgen : ImportedGeneralCase (G^[6] m) ξ T w) {u : S.G.RationalPoint2 S.E} {c : Fin (S.r + 1) → S.E}
        (hu : u.Has2 c)
    (hc : ∀ l, Exceptional2 m fun _ : Unit => c l)
        (hxu : x + u ∈ S.specialisations P) : u ∈ S.specialisationStabilizer P := by
  classical
  have hR : Size2.QuotientClosure G := hT.1.2.1
  have hr : S.r + 1 ≤ g := by
    obtain ⟨_, hD, -⟩ := hS
    exact hD.2.2.2.1
  have hyT : AlgebraicIndependent ℚ fun t : T => ξ t :=
    (S.algebraic_independent_iff_rat _).1 hP.2.2.1
  set c' := (-u).1.rep
  have hNegHas : (-u).Has2 c' := importedLogForms.RationalPoint2.has_rep _
  obtain ⟨j, l₀, hj⟩ := S.G.complete S.E x (-u) w c' hx hNegHas
  have hj' : aeval w (lawAtConstant S j c' l₀) ≠ 0 := by
    rw [aeval_lawAtConstant]
    simpa using hj
  have hAddHas : (x + u).Has2 fun l => aeval w (lawAtConstant S j c' l) := by
    have h : (x - -u).Has2 fun l => aeval (Sum.elim w c') (S.G.law j l) :=
      S.G.sound S.E x (-u) w c' hx hNegHas j l₀ hj
    rw [sub_neg_eq_add] at h
    convert h using 2 with l
    rw [aeval_lawAtConstant]
    simp
  have hLawEvalNe : aeval ξ (lawAtConstant S j c' l₀) ≠ 0 := fun h0 => hj' (hgen.1 _ h0)
  have hConstCoords : (S.const Ω (-u)).Has2 fun l => algebraMap S.E Ω (c' l) :=
    S.G.map_has_coords S.homogeneous _ hNegHas
  have hη : (P + S.const Ω u).Has2 fun l => aeval ξ (lawAtConstant S j c' l) := by
    have hNonzero : aeval (Sum.elim ξ fun l => algebraMap S.E Ω (c' l)) (S.G.law j l₀) ≠ 0 := by
      rwa [← aeval_lawAtConstant]
    have h : (P - S.const Ω (-u)).Has2 fun l =>
        aeval (Sum.elim ξ fun l => algebraMap S.E Ω (c' l)) (S.G.law j l) :=
      S.G.sound Ω P _ ξ _ hP.2.1 hConstCoords j l₀ hNonzero
    rw [map_neg, sub_neg_eq_add] at h
    convert h using 2 with l
    exact aeval_lawAtConstant S j c' l ξ
  have hcs : ∀ l, AlgOfSize2 m (fun t : T => ξ t) (algebraMap S.E Ω (c l)) := by
    intro l
    obtain ⟨H, hH, hb, hz⟩ := hc l
    refine ⟨rename (fun _ : Unit => (none : Option T)) H, fun h => hH ?_, hb.rename _, ?_⟩
    · exact rename_injective _ (fun a b _ => Subsingleton.elim a b) (by rw [h, map_zero])
    · rw [aeval_rename]
      have : ((fun o : Option T => o.elim (algebraMap S.E Ω (c l)) fun t : T => ξ t) ∘
          fun _ : Unit => (none : Option T)) = algebraMap S.E Ω ∘ fun _ => c l := rfl
      rw [this, aeval_algebraMap_apply, hz, map_zero]
  have hMapped4 : (S.const Ω u).Has2 fun l => algebraMap S.E Ω (c l) := S.G.map_has_coords S.homogeneous _ hu
  obtain ⟨-, b, -, hb, hbs⟩ := ProductCompatibility.exists_chart_add_bounded S hR hG (hS.mono hgm) hyT hP.2.1 hMapped4
    (fun l => (hP.2.2.2 l).mono hgm) hcs
  have hr' : S.r + 1 ≤ G^[3] m := hr.trans (hgm.trans (hG.le_growth_iterate 3 m))
  have hle : G (G^[3] m) ≤ G^[6] m := by
    rw [← Function.iterate_succ_apply' G 3 m]
    exact hG.iterate_growth_le_tower (by norm_num) le_rfl
  have hTranslate3 : P.Specialises2 S.E (P + S.const Ω u) :=
    lowerBound10 S (G^[3] m) Ω Ω P o ξ T hr' (hP.mono (hgm.trans (hG.le_growth_iterate 3 m))) (Fin (S.r + 1)) ξ T w
      (by simpa using hr') hP.2.2.1 (hgen.mono hle) (P + S.const Ω u) (x + u)
      (fun l => lawAtConstant S j c' l) b hη hAddHas hb hbs hxu
  rw [S.mem_stabilizer_iff2]
  intro p hp
  have h := ProductCompatibility.SpecialisationLemmas.specialises_add_const S hp u
  rw [const_self] at h
  exact importedLogForms.RationalPoint2.Specialises2.trans hTranslate3 h

end ArithmeticResults.LogCotangent2.ArithmeticDifferencePolyStatement
