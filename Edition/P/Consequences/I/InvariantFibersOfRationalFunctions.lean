/- Reading edition
Transports preservation of the logarithmic derivative image along field embeddings and
establishes equality of specialised rational function values under the stated stabilizer
hypotheses.
-/

module
public import P.Consequences.P.ProductCompatibilityBoundStatements
public import P.Consequences.S.SpecialisationLocusInterface
public import P.Consequences.D.DivisibleStabilizerFixedField
public import P.Consequences.S.SpecializationOfInvariantRatios
public import P.Consequences.C.ClosedLogFormsAndInvariantDerivations
public import P.Consequences.D.DerivationsAndTranscendenceBases

@[expose] public section

noncomputable section
namespace ArithmeticResults.LogCotangent2.UniformArithmeticBoundsReduction
open MvPolynomial ArithmeticCore.V.Vojta

namespace InvariantFibers

variable (S : ProductCompatibility)

def specialise2 (θ : S.k) (a : MvPolynomial (Option (Fin (S.r + 1))) ℤ) : MvPolynomial (Fin (S.r + 1)) S.E :=
  aeval (fun i : Option (Fin (S.r + 1)) => i.elim (C (algebraMap S.k S.E θ)) X) a

theorem aeval_specialise3 (θ : S.k) {L : Type} [Field L] [Algebra S.k L] [Algebra S.E L] [IsScalarTower S.k S.E L]
    (z : Fin (S.r + 1) → L) (a : MvPolynomial (Option (Fin (S.r + 1))) ℤ) :
    aeval z (specialise2 S θ a) = aeval (fun i => i.elim (algebraMap S.k L θ) z) a := by
  rw [specialise2, ← AlgHom.restrictScalars_apply ℤ (aeval z), comp_aeval_apply]
  refine congrArg (fun w => aeval w a) (funext fun i => ?_)
  cases i with
  | none => simp [IsScalarTower.algebraMap_apply S.k S.E L]
  | some l => simp

theorem preserves_form_image_of_extension {K₀ Ω : Type} [Field K₀] [Algebra S.k K₀] [Algebra S.E K₀] [IsScalarTower S.k S.E K₀]
    [Field Ω] [Algebra S.k Ω] [Algebra S.E Ω] [IsScalarTower S.k S.E Ω] (ι : K₀ →ₐ[S.E] Ω) (P₀ : S.G.RationalPoint2 K₀)
    {D : Derivation S.E K₀ K₀} (hD : PreservesFormImage (fun U : Derivation S.E K₀ K₀ => S.logDerivative U P₀) D)
    {D' : Derivation S.E Ω Ω} (hD' : ∀ c, D' (ι c) = ι (D c)) :
    PreservesFormImage (fun V : Derivation S.E Ω Ω => S.logDerivative V (S.G.map S.homogeneous (ι.restrictScalars S.k) P₀)) D' := by
  set W := Submodule.span Ω (Set.range fun (U : Derivation S.E K₀ K₀) (_ : Unit) a => ι (S.logDerivative U P₀ a))
  have key : ∀ v ∈ W, (fun i a => D' (v i a)) ∈ W := by
    intro v hvSpan
    induction hvSpan using Submodule.span_induction with
    | mem x hx =>
      obtain ⟨U, rfl⟩ := hx
      obtain ⟨U', hU'⟩ := hD U
      refine Submodule.subset_span ⟨U', funext fun _ => funext fun a => ?_⟩
      rw [hD']
      exact congrArg ι (congrFun hU' a).symm
    | zero =>
      convert W.zero_mem using 1
      funext i a
      simp
    | add x y _ _ hx hy =>
      convert W.add_mem hx hy using 1
      funext i a
      simp
    | smul c x hxW hx =>
      convert W.add_mem (W.smul_mem c hx) (W.smul_mem (D' c) hxW) using 1
      funext i a
      simp only [Pi.add_apply, Pi.smul_apply, smul_eq_mul, Derivation.leibniz]
      ring
  intro V
  have hV : (fun _ : Unit => S.logDerivative V (S.G.map S.homogeneous (ι.restrictScalars S.k) P₀)) ∈ W :=
    (S.derivation_values_span_iff ι (fun _ : Unit => P₀) _).1 ⟨V, fun _ => rfl⟩
  obtain ⟨V', hV'⟩ := (S.derivation_values_span_iff ι (fun _ : Unit => P₀) _).2 (key _ hV)
  exact ⟨V', funext fun a => (congrFun (hV' ()) a).symm⟩

end InvariantFibers

theorem aeval_div_eq_of_invariant_fibers (S : ProductCompatibility) {g : ℕ} {θ : S.k} {Ω : Type} [Field Ω] [CharZero Ω] [IsAlgClosed Ω]
    [Algebra S.k Ω] [Algebra S.E Ω] [IsScalarTower S.k S.E Ω] {P : S.G.RationalPoint2 Ω} {o : Fin (S.r + 1)}
    {ξ : Fin (S.r + 1) → Ω} (C : IntermediateField S.E Ω) (Γ : S.DifferentialBasisData g θ P o ξ C)
    {H : AddSubgroup (S.G.RationalPoint2 S.E)} (hH : H ≤ S.specialisationStabilizer P) (hDivEq2 : isDivisibleSubgroup H)
    {a b : MvPolynomial (Option (Fin (S.r + 1))) ℤ} {f : Ω} (hf : f ∈ C)
    (hab : f * aeval (fun i => i.elim (algebraMap S.k Ω θ) ξ) b = aeval (fun i => i.elim (algebraMap S.k Ω θ) ξ) a)
    {p : S.G.RationalPoint2 S.E} {x y : Fin (S.r + 1) → S.E} (hp : p.Has2 x) (hx : SpecializesPolynomialRelations S.E ξ x)
    {s : S.G.RationalPoint2 S.E} (hs : s ∈ H) (hy : (p + s).Has2 y) (hyo : y o = 1)
    (hbx : aeval (fun i => i.elim (algebraMap S.k S.E θ) x) b ≠ 0)
    (hby : aeval (fun i => i.elim (algebraMap S.k S.E θ) y) b ≠ 0) :
    aeval (fun i => i.elim (algebraMap S.k S.E θ) x) a / aeval (fun i => i.elim (algebraMap S.k S.E θ) x) b =
      aeval (fun i => i.elim (algebraMap S.k S.E θ) y) a / aeval (fun i => i.elim (algebraMap S.k S.E θ) y) b := by
  classical
  obtain ⟨K₀, P₀, hgen, hP₀⟩ := S.exists_generating_model P
  have hGenAux2 := hgen
  obtain ⟨o', combined, hSelection4, hCombined11, -⟩ := hGenAux2
  have hPBound10 : P.Has2 fun l => K₀.val (combined l) := by
    rw [← hP₀]
    exact S.G.map_has_coords S.homogeneous (K₀.val.restrictScalars S.k) hCombined11
  obtain ⟨u, -, hAdmissibleWidth⟩ := hPBound10.exists_finite_approx_smul Γ.has_transfer
  have hu1 : 1 = u * K₀.val (combined o) := by
    have h := congrFun hAdmissibleWidth o
    rwa [Γ.inChart.2.1] at h
  have hOrigin : combined o ≠ 0 := fun h0 => by simp [h0] at hu1
  set pZero : Fin (S.r + 1) → K₀ := fun l => combined l / combined o with hNormalizeEq
  have hGen2 : (fun l => K₀.val (pZero l)) = ξ := by
    funext l
    have h1 : ξ l = u * K₀.val (combined l) := congrFun hAdmissibleWidth l
    have hNonzero : K₀.val (combined o) ≠ 0 := (map_ne_zero _).2 hOrigin
    rw [hNormalizeEq, map_div₀, div_eq_iff hNonzero, h1]
    linear_combination K₀.val (combined l) * hu1
  have hPZeroValid : P₀.Has2 pZero := by
    convert hCombined11.smul (inv_ne_zero hOrigin) using 1
    funext l
    simp [hNormalizeEq, div_eq_inv_mul]
  have hPZeroOrigin : pZero o = 1 := div_self hOrigin
  have hcoe : ∀ q : MvPolynomial (Fin (S.r + 1)) S.E, K₀.val (aeval pZero q) = aeval ξ q := fun q => by
    rw [comp_aeval_apply, hGen2]
  set a' := InvariantFibers.specialise2 S θ a
  set b' := InvariantFibers.specialise2 S θ b
  have hDual2 : aeval ξ b' ≠ 0 := fun h => hbx (by rw [← InvariantFibers.aeval_specialise3]; exact hx _ h)
  have hfab : f = aeval ξ a' / aeval ξ b' := by
    rw [eq_div_iff hDual2, InvariantFibers.aeval_specialise3, InvariantFibers.aeval_specialise3]
    exact hab
  set f₀ : K₀ := aeval pZero a' / aeval pZero b' with hfZeroEq
  have hf₀ : K₀.val f₀ = f := by rw [hfZeroEq, map_div₀, hcoe, hcoe, hfab]
  obtain ⟨CK, hN, hCK⟩ :=
    ExactFormsToStableDerivations.exists_field_of_range_preservers (k := S.k) (ω := S.ω) (E := S.E) (K := K₀) S.closed hSelection4
  have hLogDerivativeEq : ∀ U : Derivation S.E K₀ K₀, S.logDerivative U P₀ = ExactFormsToStableDerivations.logFormLinearMap (E := S.E) S.ω o' combined U :=
    fun U => funext fun a => S.G.sum_term_eq_triple_form S.homogeneous a _ hCombined11 hSelection4
  have hVanish2 : ∀ D : Derivation S.E K₀ K₀,
      PreservesFormImage (ExactFormsToStableDerivations.logFormLinearMap (E := S.E) S.ω o' combined) D → D f₀ = 0 := by
    intro D hD
    have hDSpec : PreservesFormImage (fun U : Derivation S.E K₀ K₀ => S.logDerivative U P₀) D := by
      intro U
      obtain ⟨U', hU'⟩ := hD U
      exact ⟨U', by simpa only [hLogDerivativeEq] using hU'⟩
    obtain ⟨D', hD'⟩ := FieldDerivations.exists_derivation_extension (E := S.E) (C := K₀) (K := Ω) D
    have hst := InvariantFibers.preserves_form_image_of_extension S K₀.val P₀ hDSpec (D' := D') fun c => hD' c
    rw [hP₀] at hst
    have hu : ∀ i, D' (algebraMap C Ω (Γ.u i)) = 0 := (Γ.stationary D').1 hst
    have hCNonneg : D' f = 0 :=
      FieldDerivations.derivation_zero_of_algebraic_adjoin (D'.restrictScalars ℚ)
        (by rintro _ ⟨j, rfl⟩; exact hu j) ((Γ.closure f).1 ⟨⟨f, hf⟩, rfl⟩)
    have h1 := hD' f₀
    rw [show algebraMap K₀ Ω f₀ = K₀.val f₀ from rfl, hf₀, hCNonneg] at h1
    exact (algebraMap K₀ Ω).injective (h1.symm.trans (map_zero _).symm)
  have hfZeroMem2 : f₀ ∈ CK := hCK f₀ hVanish2
  have hstab : S.specialisationStabilizer P = S.specialisationStabilizer P₀ := by
    rw [← hP₀, ProductCompatibility.specialisationStabilizer, ProductCompatibility.specialisationStabilizer, S.locus_map_eq]
  have hHs : H ≤ S.specialisationStabilizer P₀ := hstab ▸ hH
  obtain ⟨T, hT⟩ := ProductCompatibility.Generates2.exists_stabilizer_galois_action S hgen
  set τ : K₀ →ₐ[S.E] K₀ := (T (.ofAdd ⟨s, hHs hs⟩) : K₀ →ₐ[S.E] K₀)
  have hτ : S.G.map S.homogeneous (τ.restrictScalars S.k) P₀ = P₀ + S.const K₀ s := hT ⟨s, hHs hs⟩
  have hRegular20 : τ f₀ = f₀ :=
    IntegralSelfStepsReduction.translation_fixes_intermediate_field S hgen hHs hDivEq2 hSelection4 hCombined11 CK hN hs τ hτ f₀ hfZeroMem2
  have hrel : ∀ q : MvPolynomial (Fin (S.r + 1)) S.E, aeval pZero q = 0 → eval x q = 0 := fun q hq => by
    rw [← aeval_eq_eval]
    exact hx q (by rw [← hcoe, hq, map_zero])
  have hScaleEq18 : eval x b' ≠ 0 := by rwa [← aeval_eq_eval, InvariantFibers.aeval_specialise3]
  have hbyAux : eval y b' ≠ 0 := by rwa [← aeval_eq_eval, InvariantFibers.aeval_specialise3]
  have key := IntegralSelfStepsReduction.specialized_ratio_eq_of_translation S hPZeroValid hPZeroOrigin τ hτ hRegular20 hp hrel hy hyo hScaleEq18 hbyAux
  simp only [← aeval_eq_eval, a', b', InvariantFibers.aeval_specialise3] at key
  exact key

end ArithmeticResults.LogCotangent2.UniformArithmeticBoundsReduction
