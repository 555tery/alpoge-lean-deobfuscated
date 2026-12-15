/- Reading edition
Constructs the quotient ring for two normalized charts, realizes both universal coordinate
tuples as points, and relates normalized coordinates to arbitrary representatives.
-/

module
public import P.Consequences.C.ClearingTwoChartDenominators

@[expose] public section

noncomputable section
namespace ArithmeticResults.LogCotangent2
open MvPolynomial

namespace PolynomialSubtractionLawExistence
variable {k : Type} [Field k] {r : ℕ} {ι : Type} {ρ : ι → MvPolynomial (Fin (r + 1)) k} (T : ProjectiveGroupFunctor ρ)

def chartPairIdeal (ρ : ι → MvPolynomial (Fin (r + 1)) k) (b b' : Fin (r + 1)) :
    Ideal (MvPolynomial (Fin (r + 1) ⊕ Fin (r + 1)) k) :=
  Ideal.span ({X (Sum.inl b) - 1, X (Sum.inr b') - 1} ∪ Set.range (fun i => rename Sum.inl (ρ i)) ∪
    Set.range (fun i => rename Sum.inr (ρ i)))

theorem aeval_quotient_X (I : Ideal (MvPolynomial (Fin (r + 1) ⊕ Fin (r + 1)) k)) (q) :
    aeval (fun v => Ideal.Quotient.mk I (X v)) q = Ideal.Quotient.mk I q :=
  (DFunLike.congr_fun (aeval_unique (Ideal.Quotient.mkₐ k I)) q).symm

theorem exists_universal_left_chart_point {b b' : Fin (r + 1)} (hb : T.degreeBound30 b) :
    ∃ P : T.CoordinateFamily (MvPolynomial (Fin (r + 1) ⊕ Fin (r + 1)) k ⧸ chartPairIdeal ρ b b'),
      T.FieldInequalityAt P b fun l => Ideal.Quotient.mk _ (X (Sum.inl l)) := by
  refine T.exists_point_of_chart_solution hb ?_ fun i => ?_
  · rw [← map_one (Ideal.Quotient.mk (chartPairIdeal ρ b b')), Ideal.Quotient.eq]
    exact Ideal.subset_span (Or.inl (Or.inl (Or.inl rfl)))
  · rw [show (fun l => Ideal.Quotient.mk (chartPairIdeal ρ b b') (X (Sum.inl l))) =
      (fun v => Ideal.Quotient.mk (chartPairIdeal ρ b b') (X v)) ∘ Sum.inl from rfl, ← aeval_rename, aeval_quotient_X,
      Ideal.Quotient.eq_zero_iff_mem]
    exact Ideal.subset_span (Or.inl (Or.inr ⟨i, rfl⟩))

theorem exists_universal_right_chart_point {b b' : Fin (r + 1)} (hb' : T.degreeBound30 b') :
    ∃ Q : T.CoordinateFamily (MvPolynomial (Fin (r + 1) ⊕ Fin (r + 1)) k ⧸ chartPairIdeal ρ b b'),
      T.FieldInequalityAt Q b' fun l => Ideal.Quotient.mk _ (X (Sum.inr l)) := by
  refine T.exists_point_of_chart_solution hb' ?_ fun i => ?_
  · rw [← map_one (Ideal.Quotient.mk (chartPairIdeal ρ b b')), Ideal.Quotient.eq]
    exact Ideal.subset_span (Or.inl (Or.inl (Or.inr rfl)))
  · rw [show (fun l => Ideal.Quotient.mk (chartPairIdeal ρ b b') (X (Sum.inr l))) =
      (fun v => Ideal.Quotient.mk (chartPairIdeal ρ b b') (X v)) ∘ Sum.inr from rfl, ← aeval_rename, aeval_quotient_X,
      Ideal.Quotient.eq_zero_iff_mem]
    exact Ideal.subset_span (Or.inr ⟨i, rfl⟩)

def chartPairEval (b b' : Fin (r + 1)) {L : Type} [Field L] [Algebra k L] (x y : Fin (r + 1) → L) (hx : x b = 1)
    (hy : y b' = 1) (hRhoX : ∀ i, aeval x (ρ i) = 0) (hRhoAux2 : ∀ i, aeval y (ρ i) = 0) :
    (MvPolynomial (Fin (r + 1) ⊕ Fin (r + 1)) k ⧸ chartPairIdeal ρ b b') →ₐ[k] L :=
  Ideal.Quotient.liftₐ _ (aeval (Sum.elim x y)) fun a ha => by
    have hle : chartPairIdeal ρ b b' ≤ RingHom.ker (aeval (Sum.elim x y) : _ →ₐ[k] L) := by
      refine Ideal.span_le.mpr ?_
      rintro t (((rfl | rfl) | ⟨i, rfl⟩) | ⟨i, rfl⟩)
      · simp [hx]
      · simp [hy]
      · simp [aeval_rename, hRhoX]
      · simp [aeval_rename, hRhoAux2]
    exact hle ha

theorem chart_rep_of_normalize {L : Type} [Field L] [Algebra k L] {P : T.CoordinateFamily L} {x : Fin (r + 1) → L} (h : T.Has2 P x)
    {b : Fin (r + 1)} (hb : T.degreeBound30 b) (hxb : x b ≠ 0) : T.FieldInequalityAt P b ((x b)⁻¹ • x) := by
  obtain ⟨j, hj, hP⟩ := h
  have h' := T.smul (u := x j / x b) hb hP (by rw [Pi.smul_apply, smul_eq_mul]; field_simp)
  convert h' using 1
  ext l
  simp only [Pi.smul_apply, smul_eq_mul]
  field_simp

theorem has_smul_of_chart_rep {L : Type} [Field L] [Algebra k L] {P : T.CoordinateFamily L} {j : Fin (r + 1)} {v : Fin (r + 1) → L}
    (h : T.FieldInequalityAt P j v) {u : L} (hu : u ≠ 0) : T.Has2 P (u • v) := by
  have hWitness : v j = 1 := (T.pointLift h).1
  refine ⟨j, by simp [hWitness, hu], ?_⟩
  convert h using 1
  ext l
  simp [hWitness, hu]

end PolynomialSubtractionLawExistence
end ArithmeticResults.LogCotangent2
