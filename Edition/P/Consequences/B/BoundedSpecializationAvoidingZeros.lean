/- Reading edition
Uses bounded specialization to find a point in the same chart with bounded exceptional
coordinates where a prescribed polynomial with exceptional parameters remains nonzero.
-/

module
public import P.Consequences.B.BoundedSpecializationAndFrameMonotonicity
public import P.Consequences.S.SpecialisationLocusInterface
public import P.Consequences.E.EmbeddedGeneratorIndependence
public import P.Consequences.B.BoundedConstantFieldSpecialisation
public import P.Consequences.G.GrowthBoundsForIntegralPointTransfer

@[expose] public section

noncomputable section
namespace ArithmeticResults.LogCotangent2.PolynomialQuotientMapStatement
open MvPolynomial ArithmeticCore.V.Vojta

private theorem exceptional_map {σ A B : Type} [CommRing A] [CommRing B] (f : A →+* B) {e : ℕ} {v : σ → A}
    (h : Exceptional2 e v) : Exceptional2 e fun i => f (v i) := by
  obtain ⟨H, hH, hb, hz⟩ := h
  exact ⟨H, hH, hb, (SpecialisationsClosedUnderSubAdd.aeval_comp_alg_hom4 f.toIntAlgHom v H).trans (by rw [hz, map_zero])⟩

private theorem algOfSize_of_exceptional {τ F : Type} [CommRing F] {m : ℕ} {y : τ → F} {x : F}
    (h : Exceptional2 m fun _ : Unit => x) : AlgOfSize2 m y x := by
  obtain ⟨H, hH, hb, hz⟩ := h
  have hinj : Function.Injective (fun _ : Unit => (none : Option τ)) := fun _ _ _ => rfl
  refine ⟨rename (fun _ : Unit => (none : Option τ)) H,
    fun h0 => hH (rename_injective _ hinj (by rw [h0, map_zero])), hb.rename _, ?_⟩
  rw [aeval_rename]
  exact hz

private theorem aeval_algebra_map_int {σ A B : Type} [CommRing A] [CommRing B] [Algebra A B] (v : σ → A)
    (p : MvPolynomial σ ℤ) : aeval (fun i => algebraMap A B (v i)) p = algebraMap A B (aeval v p) :=
  SpecialisationsClosedUnderSubAdd.aeval_comp_alg_hom4 (algebraMap A B).toIntAlgHom v p

private theorem aeval_aeval_sum_elim_C {n κ E A : Type} [CommRing E] [CommRing A] [Algebra E A] (c : κ → E)
    (y : n ⊕ Unit → A) (F : MvPolynomial (n ⊕ κ) ℤ) :
    aeval y (aeval (Sum.elim (fun l => X (Sum.inl l)) fun i => C (c i) : n ⊕ κ → MvPolynomial (n ⊕ Unit) E) F) =
      aeval (Sum.elim (fun l => y (Sum.inl l)) fun i => algebraMap E A (c i)) F := by
  refine (SpecialisationsClosedUnderSubAdd.aeval_comp_alg_hom4 (aeval y : MvPolynomial (n ⊕ Unit) E →ₐ[E] A).toRingHom.toIntAlgHom
    _ F).symm.trans ?_
  refine congrArg (fun f => (aeval f : MvPolynomial (n ⊕ κ) ℤ →ₐ[ℤ] A) F) ?_
  funext j
  rcases j with l | i <;> simp

theorem exists_bounded_point_aeval_ne_zero {G : ℕ → ℕ} (hG : Good G) (hT : QuantitativeInputs G) (specialisation2 : BoundedSpecialisation2 G) (S : ProductCompatibility) {g m : ℕ}
    (hgm : g ≤ m) (hr : S.r + 1 ≤ m) {K₀ : Type} [Field K₀] [Algebra S.k K₀] [Algebra S.E K₀]
    [IsScalarTower S.k S.E K₀] {Z : S.G.RationalPoint2 K₀} {chartIndex4 : Fin (S.r + 1)} {ζ : Fin (S.r + 1) → K₀}
    {T₀ : Finset (Fin (S.r + 1))} (hDataZ : S.PointOfSize g Z chartIndex4 ζ T₀) {κ : Type} (c : κ → S.E)
    (hc : ∀ i, Exceptional2 m fun _ : Unit => c i)
    (F : MvPolynomial (Fin (S.r + 1) ⊕ κ) ℤ) (hF : Bounded2 m F)
    (hF0 : aeval (Sum.elim ζ fun i => algebraMap S.E K₀ (c i)) F ≠ 0) :
    ∃ (q : S.G.RationalPoint2 S.E) (x : Fin (S.r + 1) → S.E), S.ω.InChart2 chartIndex4 x ∧ q.Has2 x ∧
      (∀ l, Exceptional2 (G^[6] m) fun _ : Unit => x l) ∧ aeval (Sum.elim x c) F ≠ 0 := by
  classical
  have : CharZero S.E := charZero_of_injective_algebraMap (algebraMap S.k S.E).injective
  have : CharZero K₀ := charZero_of_injective_algebraMap (algebraMap S.E K₀).injective
  have hGAux2 : ∀ b, b ≤ G b := IntegralApproximationReduction.le_growth_function2 hG
  set v₀ : Fin (S.r + 1) ⊕ κ → K₀ := Sum.elim ζ fun i => algebraMap S.E K₀ (c i) with hv₀
  set inv₀ : K₀ := (aeval v₀ F)⁻¹ with hFactorEq10
  let v : Fin (S.r + 1) ⊕ Unit → K₀ := Sum.elim ζ fun _ => inv₀
  let t : T₀ → AlgebraicClosure K₀ := fun s => algebraMap K₀ (AlgebraicClosure K₀) (ζ s)
  let w : Fin (S.r + 1) ⊕ Unit → AlgebraicClosure K₀ := fun j => algebraMap K₀ (AlgebraicClosure K₀) (v j)
  obtain ⟨hind, hRangeAux, hsize⟩ :=
    BoundedTranslatesFromSpecialisation.algIndependent_rat_embedded S (Ω := AlgebraicClosure K₀) hDataZ.2.2.1 hDataZ.2.2.2
  let E : IndependentParameterField := IndependentParameterField.mk (AlgebraicClosure K₀) (Empty ⊕ T₀)
    (BoundedTranslatesFromSpecialisation.embeddedGenerators S (Ω := AlgebraicClosure K₀) ζ T₀) hind
  have hinv : AlgOfSize2 (G m) (BoundedTranslatesFromSpecialisation.embeddedGenerators S (Ω := AlgebraicClosure K₀) ζ T₀)
      (algebraMap K₀ (AlgebraicClosure K₀) inv₀) := by
    refine (hT.1.2.1 E m (Fin (S.r + 1) ⊕ κ)).1 (fun j => algebraMap K₀ (AlgebraicClosure K₀) (v₀ j)) _
      (fun j => ?_) ⟨1, F, bounded_one m, hF, ?_, ?_⟩
    · rcases j with l | i
      · exact (hsize l).mono hgm
      · change AlgOfSize2 m _ (algebraMap K₀ (AlgebraicClosure K₀) (algebraMap S.E K₀ (c i)))
        rw [← IsScalarTower.algebraMap_apply]
        exact algOfSize_of_exceptional (exceptional_map (algebraMap S.E (AlgebraicClosure K₀)) (hc i))
    · rw [aeval_algebra_map_int]
      exact (map_ne_zero _).2 hF0
    · rw [aeval_algebra_map_int, map_one, ← map_mul, hFactorEq10, mul_inv_cancel₀ hF0, map_one]
  have hw : ∀ j, AlgOfSize2 (G m) (BoundedTranslatesFromSpecialisation.embeddedGenerators S (Ω := AlgebraicClosure K₀) ζ T₀) (w j) := by
    rintro (l | ⟨⟩)
    · exact (hsize l).mono (hgm.trans (hGAux2 m))
    · exact hinv
  have hcard : Fintype.card Empty + Fintype.card T₀ + Fintype.card (Fin (S.r + 1) ⊕ Unit) ≤ G m := by
    have h1 : T₀.card ≤ S.r + 1 := by simpa using Finset.card_le_univ T₀
    have h2 : 2 * m + 2 ≤ G m := le_trans (by nlinarith)
      ((Nat.pow_le_pow_right (by omega : 0 < m + 2) (by omega : 2 ≤ m + 2)).trans (hG.2 m))
    simp only [Fintype.card_empty, Fintype.card_coe, Fintype.card_sum, Fintype.card_fin, Fintype.card_unit]
    omega
  obtain ⟨a, ha0, haDegreeBound, ha⟩ := specialisation2 (G m) (AlgebraicClosure K₀) S.E Empty T₀ (Fin (S.r + 1) ⊕ Unit)
    (fun i => i.elim) t w hcard hind hRangeAux hw
  obtain ⟨cg, hcg, hEvalNeZero17⟩ := ProductCompatibility.exists_small_nat_nonvanishing ha0 haDegreeBound
  obtain ⟨w', hWitness12, homogeneous_eq_span_variable_pow⟩ := ha (G (G m)) cg (hG.1 (hGAux2 m)) hcg hEvalNeZero17
  have hspec : ∀ q : MvPolynomial (Fin (S.r + 1) ⊕ Unit) S.E, aeval v q = 0 → aeval w' q = 0 := fun q hq => by
    have h := homogeneous_eq_span_variable_pow (rename Sum.inr q) (by
      rw [aeval_rename]
      exact (SpecialisationsClosedUnderSubAdd.aeval_comp_alg_hom4 (IsScalarTower.toAlgHom S.E K₀ (AlgebraicClosure K₀)) v q).trans
        (by rw [hq, map_zero]))
    rw [aeval_rename] at h
    exact h
  obtain ⟨hΛ, hMkEq2, hρ⟩ := hDataZ.1
  have hxo : w' (Sum.inl chartIndex4) = 1 := by
    have h := hspec (X (Sum.inl chartIndex4) - 1) (by simp [v, hMkEq2])
    rw [map_sub, aeval_X, map_one] at h
    exact sub_eq_zero.1 h
  have hRhoEvalZero : ∀ i, aeval (fun l => w' (Sum.inl l)) (S.ρ i) = 0 := fun i => by
    have h := hspec (rename Sum.inl (map (algebraMap S.k S.E) (S.ρ i))) (by
      rw [aeval_rename, aeval_map_algebraMap]
      exact hρ i)
    rw [aeval_rename, aeval_map_algebraMap] at h
    exact h
  obtain ⟨q, hq⟩ := importedLogForms.RationalPoint2.exists_point_of_equations (ω := S.ω) S.homogeneous hRhoEvalZero
    ⟨chartIndex4, hΛ, show w' (Sum.inl chartIndex4) ≠ 0 by rw [hxo]; exact one_ne_zero⟩
  refine ⟨q, fun l => w' (Sum.inl l), ⟨hΛ, hxo, hRhoEvalZero⟩, hq, fun l => ?_, ?_⟩
  · have h3 : G^[3] m ≤ G^[6] m := Function.monotone_iterate_of_id_le hGAux2 (by norm_num) m
    exact (BoundedTranslatesFromSpecialisation.exceptional_of_algOfSize_empty (hWitness12 (Sum.inl l))).mono h3
  ·
    let P : MvPolynomial (Fin (S.r + 1) ⊕ Unit) S.E :=
      aeval (Sum.elim (fun l => X (Sum.inl l)) fun i => C (c i)) F
    have h := hspec (P * X (Sum.inr ()) - 1) (by
      rw [map_sub, map_mul, aeval_X, map_one, aeval_aeval_sum_elim_C]
      exact sub_eq_zero.2 (mul_inv_cancel₀ hF0))
    rw [map_sub, map_mul, aeval_X, map_one, aeval_aeval_sum_elim_C, sub_eq_zero] at h
    intro h0
    simp only [Algebra.algebraMap_self, RingHom.id_apply] at h
    rw [show (Sum.elim (fun l => w' (Sum.inl l)) fun i => c i) = Sum.elim (fun l => w' (Sum.inl l)) c from rfl,
      h0, zero_mul] at h
    exact zero_ne_one h

end ArithmeticResults.LogCotangent2.PolynomialQuotientMapStatement
