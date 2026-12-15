/- Reading edition
Constructs common polynomial representatives for differences and natural multiples under
specialization, establishes rigidity of zero, and proves algebraicity of torsion
coordinates.
-/

module
public import P.Consequences.P.ProductCompatibilityBoundStatements
public import P.Consequences.S.SpecialisationLocusInterface
public import P.Consequences.D.DerivationsAndTranscendenceBases

@[expose] public section

noncomputable section
namespace ArithmeticResults.LogCotangent2.TorsionCoordinatesStatement
open MvPolynomial ArithmeticCore.V.Vojta importedLogForms

variable (S : ProductCompatibility) {Ω : Type} [Field Ω] [Algebra S.k Ω] [Algebra S.E Ω] [IsScalarTower S.k S.E
    Ω]

private theorem aeval_aeval_pair {ι L : Type} [Field L] [Algebra S.k L] [Algebra S.E L]
    [IsScalarTower S.k S.E L]
    (v : ι → L) (a : Fin (S.r + 1) ⊕ Fin (S.r + 1) → MvPolynomial ι S.E)
    (f : MvPolynomial (Fin (S.r + 1) ⊕ Fin (S.r + 1)) S.k) :
    aeval v (aeval a f) = aeval (fun i => aeval v (a i)) f := by
  induction f using MvPolynomial.induction_on with
  | C c => simp [← IsScalarTower.algebraMap_apply]
  | add p q hp hq => simp only [map_add, hp, hq]
  | mul_X p i hp => simp only [map_mul, hp, aeval_X]

theorem exists_sub_reps_of_specialization {ι : Type} {ξ : ι → Ω} {y : ι → S.E} (hs : SpecializesPolynomialRelations S.E ξ y) {P Q :
    S.G.RationalPoint2 Ω}
    {p q : S.G.RationalPoint2 S.E} {a b : Fin (S.r + 1) → MvPolynomial ι S.E} (hP : P.Has2 fun l => aeval ξ (a
        l))
    (hQ : Q.Has2 fun l => aeval ξ (b l)) (hp : p.Has2 fun l => aeval y (a l)) (hq : q.Has2 fun l =>
        aeval y (b l)) :
    ∃ c : Fin (S.r + 1) → MvPolynomial ι S.E,
      (P - Q).Has2 (fun l => aeval ξ (c l)) ∧ (p - q).Has2 fun l => aeval y (c l) := by
  obtain ⟨j, l₀, hj⟩ := S.G.complete S.E p q _ _ hp hq
  have hRealization : ∀ {L : Type} [Field L] [Algebra S.k L] [Algebra S.E L] [IsScalarTower S.k S.E L] (v : ι
      → L) l,
      aeval v (aeval (Sum.elim a b) (S.G.law j l)) =
        aeval (Sum.elim (fun l => aeval v (a l)) fun l => aeval v (b l)) (S.G.law j l) := by
    intro L _ _ _ _ v l
    rw [aeval_aeval_pair]
    exact congrArg (fun w => aeval w (S.G.law j l)) (funext fun i => by rcases i with i | i <;> rfl)
  have hy0 : aeval y (aeval (Sum.elim a b) (S.G.law j l₀)) ≠ 0 := by rw [hRealization]; exact hj
  have hXiNeZero : aeval ξ (aeval (Sum.elim a b) (S.G.law j l₀)) ≠ 0 := fun h => hy0 (hs _ h)
  refine ⟨fun l => aeval (Sum.elim a b) (S.G.law j l), ?_, ?_⟩
  · have h := S.G.sound Ω P Q _ _ hP hQ j l₀ (by rw [← hRealization]; exact hXiNeZero)
    simp only [← hRealization] at h
    exact h
  · have h := S.G.sound S.E p q _ _ hp hq j l₀ hj
    simp only [← hRealization] at h
    exact h

theorem exists_nsmul_reps_of_specialization {ι : Type} {ξ : ι → Ω} {y : ι → S.E} (hs : SpecializesPolynomialRelations S.E ξ y) {P :
    S.G.RationalPoint2 Ω}
    {p : S.G.RationalPoint2 S.E} {a : Fin (S.r + 1) → MvPolynomial ι S.E} (hP : P.Has2 fun l => aeval ξ (a l))
    (hp : p.Has2 fun l => aeval y (a l)) (n : ℕ) :
    ∃ c : Fin (S.r + 1) → MvPolynomial ι S.E,
      (n • P).Has2 (fun l => aeval ξ (c l)) ∧ (n • p).Has2 fun l => aeval y (c l) := by
  obtain ⟨z, hz, hz'⟩ := exists_sub_reps_of_specialization S hs hP hP hp hp
  rw [sub_self] at hz hz'
  induction n with
  | zero => exact ⟨z, by simpa using hz, by simpa using hz'⟩
  | succ n ih =>
    obtain ⟨c, hc, hc'⟩ := ih
    obtain ⟨d, hd, hd'⟩ := exists_sub_reps_of_specialization S hs hz hc hz' hc'
    obtain ⟨e, he, heBound2⟩ := exists_sub_reps_of_specialization S hs hP hd hp hd'
    refine ⟨e, ?_, ?_⟩
    · rwa [zero_sub, sub_neg_eq_add, ← succ_nsmul'] at he
    · rwa [zero_sub, sub_neg_eq_add, ← succ_nsmul'] at heBound2

theorem normalized_zero_rep_descends {x : Fin (S.r + 1) → Ω} {o : Fin (S.r + 1)} (hx : (0 : S.G.RationalPoint2
    Ω).Has2 x)
    (ho : x o = 1) : ∃ e : Fin (S.r + 1) → S.E, ∀ l, algebraMap S.E Ω (e l) = x l := by
  obtain ⟨-, e, -, he⟩ := RationalPoint2.exists_normalized_rep S.homogeneous (0 : S.G.RationalPoint2 S.E)
  have h0 : (0 : S.G.RationalPoint2 Ω).Has2 fun l => algebraMap S.E Ω (e l) := by
    have h := S.G.map_has_coords S.homogeneous (IsScalarTower.toAlgHom S.k S.E Ω) he
    rw [map_zero] at h
    exact h
  obtain ⟨u, hu, huSpec⟩ := hx.exists_finite_approx_smul h0
  have hEquivAux3 : algebraMap S.E Ω (e o) = u := by simpa [ho] using congrFun huSpec o
  have heO : e o ≠ 0 := fun h => hu (by rw [← hEquivAux3, h, map_zero])
  refine ⟨fun l => e l / e o, fun l => ?_⟩
  have hl : algebraMap S.E Ω (e l) = u * x l := by simpa using congrFun huSpec l
  rw [map_div₀, hl, hEquivAux3]
  field_simp

theorem eq_zero_of_specialises_zero {η : S.G.RationalPoint2 Ω} (h : (0 : S.G.RationalPoint2 Ω).Specialises2 S.E η) : η = 0
    := by
  obtain ⟨o, x, hx, hEtaLeInvX⟩ := RationalPoint2.exists_normalized_rep S.homogeneous η
  obtain ⟨-, c, -, hZeroBound5⟩ := RationalPoint2.exists_normalized_rep S.homogeneous (0 : S.G.RationalPoint2 Ω)
  have hc0 : c o ≠ 0 := RationalPoint2.Specialises2.ne_zero_of_ne_zero h hZeroBound5 hEtaLeInvX (by rw [hx.2.1]; exact one_ne_zero)
  have hZeroCoords : (0 : S.G.RationalPoint2 Ω).Has2 ((c o)⁻¹ • c) := hZeroBound5.smul (inv_ne_zero hc0)
  have hNormalizedOne : ((c o)⁻¹ • c) o = 1 := by simp [hc0]
  obtain ⟨e, he⟩ := normalized_zero_rep_descends S hZeroCoords hNormalizedOne
  have homogeneous_eq_span_variable_pow := (RationalPoint2.specialises_iff_normalized_aeval hZeroCoords
      hEtaLeInvX hNormalizedOne hx.2.1).1 h
  have hxe : x = (c o)⁻¹ • c := funext fun l => by
    have h1 := homogeneous_eq_span_variable_pow (X l - C (e l)) (by simp [he])
    rw [map_sub, aeval_X, aeval_C, sub_eq_zero, he] at h1
    exact h1
  rw [hxe] at hEtaLeInvX
  exact hEtaLeInvX.ext hZeroCoords

theorem zero_mem_specializations_zero : (0 : S.G.RationalPoint2 S.E) ∈ S.specialisations (0 : S.G.RationalPoint2 Ω) := by
  have h := S.locus_map_eq (Algebra.ofId S.E Ω) (0 : S.G.RationalPoint2 S.E)
  rw [map_zero] at h
  rw [h]
  exact fun _ _ _ h0 => h0

theorem is_algebraic_coord_of_torsion [CharZero Ω] {P : S.G.RationalPoint2 Ω} {o : Fin (S.r + 1)} {ξ : Fin
    (S.r + 1) → Ω}
    (hP : P.Has2 ξ) (hIn : S.ω.InChart2 o ξ) {n : ℕ} (hn : n ≠ 0) (hLogBound : n • P = 0) (l : Fin (S.r +
        1)) :
    IsAlgebraic S.E (ξ l) := by
  have : CharZero S.E := charZero_of_injective_algebraMap (algebraMap S.k S.E).injective
  refine FieldDerivations.isAlgebraic_of_derivations_zero fun D => ?_
  have hVal2 : ∀ a, S.ω.value2 a o ξ (D.restrictScalars S.k) = 0 := by
    intro a
    have h2 : S.G.tripleForm S.homogeneous a (D.restrictScalars S.k) (n • P) =
        n • S.G.tripleForm S.homogeneous a (D.restrictScalars S.k) P := map_nsmul _ _ _
    rw [hLogBound, map_zero] at h2
    rw [← S.G.sum_term_eq_triple_form S.homogeneous a _ hP hIn]
    have h3 : (n : Ω) * S.G.tripleForm S.homogeneous a (D.restrictScalars S.k) P = 0 := by
      rw [← nsmul_eq_mul]; exact h2.symm
    exact (mul_eq_zero.1 h3).resolve_left (Nat.cast_ne_zero.2 hn)
  exact S.spanning Ω o ξ hIn (D.restrictScalars S.k) hVal2 l

end ArithmeticResults.LogCotangent2.TorsionCoordinatesStatement
