/- Reading edition
Shows that exceptional specialised coordinates determine their original values, transports
chart membership through specialisation and automorphisms, and recovers chart membership
from bounded relations.
-/

module
public import P.Consequences.B.BoundedSpecializationAndFrameMonotonicity
public import P.Consequences.S.SpecialisationLocusInterface

@[expose] public section

noncomputable section
namespace ArithmeticResults.LogCotangent2.FramePeriodReduction
open MvPolynomial ArithmeticCore.V.Vojta

theorem eq_algebraMap_of_exceptional_coord {E Ω ι : Type} [Field E] [IsAlgClosed E] [CharZero E] [Field Ω] [Algebra E Ω]
    (W : ι → Ω) (modularRelationBound : ι → E) (hspec : SpecializesPolynomialRelations E W modularRelationBound) {M : ℕ}
    (hrel : ∀ h : MvPolynomial ι ℤ, Bounded2 M h → aeval modularRelationBound h = 0 → aeval W h = 0) (j : ι)
    (hj : Exceptional2 M fun _ : Unit => modularRelationBound j) : W j = algebraMap E Ω (modularRelationBound j) := by
  obtain ⟨H, hHNonneg, hErrorBound, hEstimate11⟩ := hj
  have h1 : aeval W (rename (fun _ : Unit => j) H) = 0 :=
    hrel _ (hErrorBound.rename _) (by rw [aeval_rename]; exact hEstimate11)
  rw [aeval_rename] at h1
  have hint : IsIntegral E (W j) := by
    refine IsAlgebraic.isIntegral (not_not.1 fun hStepError => hHNonneg ?_)
    have hind : AlgebraicIndependent E fun _ : Unit => W j := algebraicIndependent_unique_type_iff.2 hStepError
    have h2 : aeval (fun _ : Unit => W j) (MvPolynomial.map (algebraMap ℤ E) H) = 0 := by
      rw [aeval_map_algebraMap]; exact h1
    have h3 := algebraicIndependent_iff.1 hind _ h2
    exact MvPolynomial.map_injective _ (RingHom.injective_int _) (by rw [h3, map_zero])
  obtain ⟨c, hc⟩ := minpoly.mem_range_of_degree_eq_one E _
    (IsAlgClosed.degree_eq_one_of_irreducible E (minpoly.irreducible hint))
  have h2 := hspec (X j - C c) (by rw [map_sub, aeval_X, aeval_C, hc, sub_self])
  rw [map_sub, aeval_X, aeval_C, sub_eq_zero] at h2
  rw [← hc, h2]
  rfl

theorem aeval_specialise2 {k L : Type} [Field k] [CommRing L] [Algebra k L] {r : ℕ} (θ : k)
    (q : MvPolynomial (Option (Fin (r + 1))) ℤ) (y : Fin (r + 1) → L) :
    aeval y (GeneratedCotangent2.specialise2 θ q) = aeval (fun o : Option (Fin (r + 1)) => o.elim (algebraMap k L θ) y) q := by
  rw [GeneratedCotangent2.specialise2]
  induction q using MvPolynomial.induction_on with
  | C a => simp
  | add p q hp hq => simp [hp, hq]
  | mul_X p o hp => cases o <;> simp [hp]

theorem in_chart_of_specialisation (S : ProductCompatibility) {Ω : Type} [Field Ω] [Algebra S.k Ω] [Algebra S.E Ω]
    [IsScalarTower S.k S.E Ω] {o : Fin (S.r + 1)} {ξ : Fin (S.r + 1) → Ω} {w : Fin (S.r + 1) → S.E}
    (ho : S.ω.InChart2 o ξ) (h : SpecializesPolynomialRelations S.E ξ w) : S.ω.InChart2 o w := by
  refine ⟨ho.1, ?_, fun i => ?_⟩
  · have := h (X o - 1) (by rw [map_sub, aeval_X, map_one, ho.2.1, sub_self])
    rwa [map_sub, aeval_X, map_one, sub_eq_zero] at this
  · have e : ∀ {L : Type} [Field L] [Algebra S.k L] [Algebra S.E L] [IsScalarTower S.k S.E L] (x : Fin (S.r + 1) → L),
        aeval x (MvPolynomial.map (algebraMap S.k S.E) (S.ρ i)) = aeval x (S.ρ i) := fun x =>
      aeval_map_algebraMap _ _ _
    have := h _ (by rw [e, ho.2.2 i])
    rwa [e] at this

theorem arithmetic_action_pow_eq_action_pow (S : ProductCompatibility) (σ : S.E ≃ₐ[S.k] S.E) (j : ℕ) : S.act2 σ ^ j = S.act2 (σ ^ j) := by
  induction j with
  | zero => rw [pow_zero, pow_zero, S.arithmeticAction_one_apply]
  | succ j ih => rw [pow_succ, ih, pow_succ, S.arithmeticAction_mul_apply]

theorem has_arithmetic_action (S : ProductCompatibility) (σ : S.E ≃ₐ[S.k] S.E) {x : S.G.RationalPoint2 S.E} {w :
    Fin (S.r + 1) → S.E} (h : x.Has2 w) :
    (S.act2 σ x).Has2 fun l => σ (w l) :=
  S.G.map_has_coords S.homogeneous (σ : S.E →ₐ[S.k] S.E) h

theorem in_chart_map_aut (S : ProductCompatibility) (σ : S.E ≃ₐ[S.k] S.E) {o : Fin (S.r + 1)} {w : Fin (S.r + 1) → S.E}
    (ho : S.ω.InChart2 o w) : S.ω.InChart2 o fun l => σ (w l) := by
  refine ⟨ho.1, show σ (w o) = 1 by rw [ho.2.1, map_one], fun i => ?_⟩
  rw [← AlgHom.coe_ofClass σ, ← MvPolynomial.comp_aeval_apply]
  exact (congrArg σ (ho.2.2 i)).trans (map_zero σ)

theorem in_chart_of_bounded_relations (S : ProductCompatibility) {g : ℕ} {θ : S.k} (hS : S.DataAndLawsOfSize g θ) {Ω₁ ι : Type} [Field Ω₁]
    [Algebra S.k Ω₁] (W : ι → Ω₁) (modularRelationBound : ι → S.E) {M : ℕ} (hMemSpan : 2 + g ≤ M)
    (hrel : ∀ h : MvPolynomial ι ℤ, Bounded2 M h → aeval modularRelationBound h = 0 → aeval W h = 0) (baseCoord2 : ι)
    (hWNone : W baseCoord2 = algebraMap S.k Ω₁ θ) (hLogXLe3 : modularRelationBound baseCoord2 =
        algebraMap S.k S.E θ) (boxCoord : Fin (S.r + 1) → ι)
    {o : Fin (S.r + 1)} (ho : S.ω.InChart2 o fun l => modularRelationBound (boxCoord l)) : S.ω.InChart2 o fun l => W (boxCoord l) := by
  obtain ⟨_, ⟨-, -, -, -, -, -, hRhoAux5, -⟩, -⟩ := hS
  refine ⟨ho.1, ?_, fun i => ?_⟩
  · have h1 : modularRelationBound (boxCoord o) = 1 := ho.2.1
    have h := hrel (X (boxCoord o) - 1) (((bounded_X _).sub2 (bounded_one _)).mono (by omega))
      (by rw [map_sub, aeval_X, map_one, h1, sub_self])
    rwa [map_sub, aeval_X, map_one, sub_eq_zero] at h
  · obtain ⟨q, hq, hqBound2⟩ := hRhoAux5 i
    let f : Option (Fin (S.r + 1)) → ι := fun o' => o'.elim baseCoord2 boxCoord
    have e : ∀ {L : Type} [Field L] [Algebra S.k L] (v : ι → L), v baseCoord2 = algebraMap S.k L θ →
        aeval v (rename f q) = aeval (fun l => v (boxCoord l)) (S.ρ i) := by
      intro L _ _ v hWitness
      rw [aeval_rename, ← hqBound2, aeval_specialise2]
      refine congrArg (fun y => aeval y q) (funext fun o' => ?_)
      cases o' <;> simp [f, hWitness]
    have h := hrel (rename f q) ((hq.rename f).mono (by omega)) (by rw [e modularRelationBound hLogXLe3, ho.2.2 i])
    rwa [e W hWNone] at h

end ArithmeticResults.LogCotangent2.FramePeriodReduction
