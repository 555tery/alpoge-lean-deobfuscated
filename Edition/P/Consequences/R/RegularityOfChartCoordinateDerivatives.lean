/- Reading edition
Uses translation compatibility and regularity at every specialisation to show that
constant logarithmic derivatives yield polynomial derivatives of normalized chart
coordinates under the subgroup hypothesis.
-/

module
public import Mathlib.RingTheory.Nullstellensatz
public import P.Consequences.S.StabilizersDifferentialsAndArithmeticDescent
public import P.Consequences.S.SpecialisationLocusInterface

@[expose] public section

noncomputable section
namespace ArithmeticResults.LogCotangent2.GenericFrameExistenceReduction
open MvPolynomial importedLogForms


section Regular
variable {n E K : Type} [Field E] [Field K] [Algebra E K]

private def RationalSpecialisation (ξ : n → K) (y : n → E) (w : K) (v : E) : Prop :=
  ∃ a h : MvPolynomial n E, aeval y h ≠ 0 ∧ w * aeval ξ h = aeval ξ a ∧ v * aeval y h = aeval y a

private theorem regular_at_aeval (ξ : n → K) (y : n → E) (q : MvPolynomial n E) :
    RationalSpecialisation ξ y (aeval ξ q) (aeval y q) :=
  ⟨q, 1, by simp, by simp, by simp⟩

private theorem RationalSpecialisation.add {ξ : n → K} {y : n → E} {w₁ w₂ : K} {v₁ v₂ : E} (h₁ : RationalSpecialisation ξ y w₁ v₁)
    (h₂ : RationalSpecialisation ξ y w₂ v₂) : RationalSpecialisation ξ y (w₁ + w₂) (v₁ + v₂) := by
  obtain ⟨a₁, d₁, hd₁, e₁, f₁⟩ := h₁
  obtain ⟨a₂, d₂, hd₂, e₂, f₂⟩ := h₂
  refine ⟨a₁ * d₂ + a₂ * d₁, d₁ * d₂, by rw [map_mul]; exact mul_ne_zero hd₁ hd₂, ?_, ?_⟩
  · simp only [map_add, map_mul]
    linear_combination aeval ξ d₂ * e₁ + aeval ξ d₁ * e₂
  · simp only [map_add, map_mul]
    linear_combination aeval y d₂ * f₁ + aeval y d₁ * f₂

private theorem RationalSpecialisation.neg2 {ξ : n → K} {y : n → E} {w : K} {v : E} (h : RationalSpecialisation ξ y w v) :
    RationalSpecialisation ξ y (-w) (-v) := by
  obtain ⟨a, d, hd, e, f⟩ := h
  exact ⟨-a, d, hd, by rw [map_neg, neg_mul, e], by rw [map_neg, neg_mul, f]⟩

private theorem RationalSpecialisation.mul {ξ : n → K} {y : n → E} {w₁ w₂ : K} {v₁ v₂ : E} (h₁ : RationalSpecialisation ξ y w₁ v₁)
    (h₂ : RationalSpecialisation ξ y w₂ v₂) : RationalSpecialisation ξ y (w₁ * w₂) (v₁ * v₂) := by
  obtain ⟨a₁, d₁, hd₁, e₁, f₁⟩ := h₁
  obtain ⟨a₂, d₂, hd₂, e₂, f₂⟩ := h₂
  refine ⟨a₁ * a₂, d₁ * d₂, by rw [map_mul]; exact mul_ne_zero hd₁ hd₂, ?_, ?_⟩
  · simp only [map_mul]
    linear_combination w₂ * aeval ξ d₂ * e₁ + aeval ξ a₁ * e₂
  · simp only [map_mul]
    linear_combination v₂ * aeval y d₂ * f₁ + aeval y a₁ * f₂

private theorem RationalSpecialisation.inv_of_ne_zero2 {ξ : n → K} {y : n → E} (hy : ∀ q : MvPolynomial n E,
    aeval ξ q = 0 → aeval y q = 0)
    {w : K} {v : E} (h : RationalSpecialisation ξ y w v) (hWitness : v ≠ 0) : RationalSpecialisation ξ y w⁻¹ v⁻¹ := by
  obtain ⟨a, d, hd, e, f⟩ := h
  have ha : aeval y a ≠ 0 := by rw [← f]; exact mul_ne_zero hWitness hd
  have haK : aeval ξ a ≠ 0 := fun h0 => ha (hy a h0)
  have hw : w ≠ 0 := by
    rintro rfl
    rw [zero_mul] at e
    exact haK e.symm
  exact ⟨d, a, ha, by rw [← e, inv_mul_cancel_left₀ hw], by rw [← f, inv_mul_cancel_left₀ hWitness]⟩

private theorem regular_at_aeval_of_regular_at {ξ : n → K} {y : n → E} {g : n → K} {u : n → E}
    (hg : ∀ m, RationalSpecialisation ξ y (g m) (u m)) (q : MvPolynomial n E) : RationalSpecialisation ξ y (aeval g q) (aeval u q) := by
  induction q using MvPolynomial.induction_on with
  | C t => exact ⟨C t, 1, by simp, by simp, by simp⟩
  | add p q hp hq =>
    rw [map_add, map_add]
    exact hp.add hq
  | mul_X p m hp =>
    rw [map_mul, map_mul, aeval_X, aeval_X]
    exact hp.mul (hg m)

private theorem exists_regular_at_deriv_aeval {ξ : n → K} {y : n → E} (D : Derivation E K K)
    (hD : ∀ m, ∃ v, RationalSpecialisation ξ y (D (ξ m)) v) (q : MvPolynomial n E) : ∃ v,
        RationalSpecialisation ξ y (D (aeval ξ q)) v := by
  induction q using MvPolynomial.induction_on with
  | C t =>
    refine ⟨0, ?_⟩
    rw [aeval_C, D.map_algebraMap]
    exact ⟨0, 1, by simp, by simp, by simp⟩
  | add p q hp hq =>
    obtain ⟨v₁, h₁⟩ := hp
    obtain ⟨v₂, h₂⟩ := hq
    exact ⟨v₁ + v₂, by rw [map_add, map_add]; exact h₁.add h₂⟩
  | mul_X p m hp =>
    obtain ⟨v₁, h₁⟩ := hp
    obtain ⟨v₂, h₂⟩ := hD m
    have hX : RationalSpecialisation ξ y (ξ m) (y m) := by simpa using regular_at_aeval ξ y (X m)
    refine ⟨aeval y p * v₂ + y m * v₁, ?_⟩
    rw [map_mul, aeval_X, Derivation.leibniz, smul_eq_mul, smul_eq_mul]
    exact ((regular_at_aeval ξ y p).mul h₂).add (hX.mul h₁)

private theorem RationalSpecialisation.map {ξ : n → K} {y z : n → E} (hy : ∀ q : MvPolynomial n E, aeval ξ q = 0 → aeval y q = 0)
    (hz : ∀ q : MvPolynomial n E, aeval ξ q = 0 → aeval z q = 0) (σ : K →ₐ[E] K)
    (hσ : ∀ m, RationalSpecialisation ξ y (σ (ξ m)) (z m)) {w : K} {v : E} (hw : RationalSpecialisation ξ z w v) :
    ∃ v', RationalSpecialisation ξ y (σ w) v' := by
  obtain ⟨a, d, hd, e, -⟩ := hw
  have hSigmaEq : σ (aeval ξ d) ≠ 0 := (map_ne_zero σ).2 fun h0 => hd (hz d h0)
  have hw' : σ w = σ (aeval ξ a) * (σ (aeval ξ d))⁻¹ := by rw [← e, map_mul, mul_inv_cancel_right₀ hSigmaEq]
  rw [hw', comp_aeval_apply, comp_aeval_apply]
  exact ⟨_, (regular_at_aeval_of_regular_at hσ a).mul ((regular_at_aeval_of_regular_at hσ d).inv_of_ne_zero2 hy hd)⟩

private theorem exists_specialisation_avoiding_zero [Finite n] [IsAlgClosed E] {ξ : n → K} {h : MvPolynomial n E} (hh : aeval ξ h ≠ 0) :
    ∃ y : n → E, (∀ q : MvPolynomial n E, aeval ξ q = 0 → aeval y q = 0) ∧ aeval y h ≠ 0 := by
  by_contra! H
  apply hh
  have hmem : h ∈ vanishingIdeal E (zeroLocus E (RingHom.ker (aeval ξ : MvPolynomial n E →ₐ[E] K))) :=
    fun y hy => H y fun q hq => hy q (RingHom.mem_ker.2 hq)
  rw [vanishingIdeal_zeroLocus_eq_radical, (RingHom.ker_isPrime _).radical] at hmem
  exact RingHom.mem_ker.1 hmem

private theorem mem_aeval_range_of_regular_at_all [Finite n] [IsAlgClosed E] {ξ : n → K} {f : K}
    (hf : ∀ y : n → E, (∀ q : MvPolynomial n E, aeval ξ q = 0 → aeval y q = 0) → ∃ v, RationalSpecialisation ξ y f v) :
    f ∈ (aeval ξ : MvPolynomial n E →ₐ[E] K).range := by
  let J : Ideal (MvPolynomial n E) :=
    { carrier := {q | ∃ a, aeval ξ q * f = aeval ξ a}
      add_mem' := fun {p q} ⟨a, ha⟩ ⟨b, hb⟩ => ⟨a + b, by rw [map_add, map_add, add_mul, ha, hb]⟩
      zero_mem' := ⟨0, by simp⟩
      smul_mem' := fun c {q} ⟨a, ha⟩ => ⟨c * a, by rw [smul_eq_mul, map_mul, map_mul, mul_assoc, ha]⟩ }
  by_cases hIndexJ : J = ⊤
  · obtain ⟨a, ha⟩ : (1 : MvPolynomial n E) ∈ J := hIndexJ ▸ Submodule.mem_top
    exact ⟨a, by simpa using ha.symm⟩
  · obtain ⟨y, hy⟩ : ∃ y : n → E, ∀ q ∈ J, aeval y q = 0 := by
      by_contra! H
      apply hIndexJ
      have h1 : (1 : MvPolynomial n E) ∈ vanishingIdeal E (zeroLocus E J) := fun y hy' => by
        obtain ⟨q, hq, hqPos2⟩ := H y
        exact absurd (hy' q hq) hqPos2
      rw [vanishingIdeal_zeroLocus_eq_radical] at h1
      exact Ideal.radical_eq_top.1 ((Ideal.eq_top_iff_one _).2 h1)
    obtain ⟨-, a, d, hd, e, -⟩ := hf y fun q hq => hy q ⟨0, by rw [hq, zero_mul, map_zero]⟩
    exact absurd (hy d ⟨a, by rw [mul_comm]; exact e⟩) hd

end Regular

variable (S : ProductCompatibility) {K : Type} [Field K] [Algebra S.k K] [Algebra S.E K] [IsScalarTower S.k S.E K]

private theorem const_self4 (c : S.G.RationalPoint2 S.E) : S.const S.E c = c := by
  have := S.G.map_has_coords S.homogeneous (IsScalarTower.toAlgHom S.k S.E S.E) (RationalPoint2.has_rep c)
  simp only [IsScalarTower.toAlgHom_apply, Algebra.algebraMap_self, RingHom.id_apply] at this
  exact RationalPoint2.Has2.ext this (RationalPoint2.has_rep c)

private theorem exists_conjugate_derivation2 (τ : K ≃ₐ[S.E] K) (D : Derivation S.E K K) :
    ∃ D' : Derivation S.E K K, ∀ t, D' (τ t) = τ (D t) := by
  refine ⟨Derivation.mk' (τ.toLinearMap.comp (D.toLinearMap.comp τ.symm.toLinearMap)) fun a b => ?_, fun t => ?_⟩
  · show τ (D (τ.symm (a * b))) = a • τ (D (τ.symm b)) + b • τ (D (τ.symm a))
    simp only [map_mul, Derivation.leibniz, smul_eq_mul, map_add, AlgEquiv.apply_symm_apply]
  · show τ (D (τ.symm (τ t))) = τ (D t)
    rw [AlgEquiv.symm_apply_apply]

private theorem log_form_apply_eq_map_of_translation {P : S.G.RationalPoint2 K} {o : Fin (S.r + 1)} {ξ : Fin (S.r + 1) →
    K} (h : S.ω.InChart2 o ξ)
    (hHas : P.Has2 ξ) {b : S.G.RationalPoint2 S.E} (τ : K ≃ₐ[S.E] K)
    (hτ : S.G.map S.homogeneous ((τ : K →ₐ[S.E] K).restrictScalars S.k) P = P + S.const K b)
    (D D' : Derivation S.E K K) (hD : ∀ t, D' (τ t) = τ (D t)) (a : Fin S.ω.g) :
    S.ω.value2 a o ξ D' = τ (S.ω.value2 a o ξ D) := by
  have h1 := S.G.invariant_form_map S.homogeneous ((τ : K →ₐ[S.E] K).restrictScalars S.k) a (D.restrictScalars S.k)
    (D'.restrictScalars S.k) (fun t => hD t) P
  have h2 := congrFun (S.log_derivative_const D' b) a
  change S.G.tripleForm S.homogeneous a (D'.restrictScalars S.k) (S.const K b) = 0 at h2
  have e1 := S.G.sum_term_eq_triple_form S.homogeneous a (D'.restrictScalars S.k) hHas h
  have e2 := S.G.sum_term_eq_triple_form S.homogeneous a (D.restrictScalars S.k) hHas h
  rw [hτ, map_add, h2, add_zero, e1, e2] at h1
  exact h1

private theorem derivation_commutes_with_translation {P : S.G.RationalPoint2 K} {b : Fin (S.r + 1)} {ξ : Fin (S.r + 1) → K}
    (hBounds2 : S.ω.InChart2 b ξ) (hHas : P.Has2 ξ) (hgen : IntermediateField.adjoin S.E (Set.range ξ) = ⊤)
    (D : Derivation S.E K K) (v : Fin S.ω.g → S.E) (hD : S.logDerivative D P = fun a => algebraMap S.E K (v a))
    {c : S.G.RationalPoint2 S.E} (τ : K ≃ₐ[S.E] K)
    (hτ : S.G.map S.homogeneous ((τ : K →ₐ[S.E] K).restrictScalars S.k) P = P + S.const K c) (w : K) :
    D (τ w) = τ (D w) := by
  obtain ⟨D', hD'⟩ := exists_conjugate_derivation2 S τ D
  have hVal2 : ∀ a, S.ω.value2 a b ξ D' = S.ω.value2 a b ξ D := by
    intro a
    have h1 : S.ω.value2 a b ξ D = algebraMap S.E K (v a) := by
      rw [← congrFun hD a]
      exact (S.G.sum_term_eq_triple_form S.homogeneous a (D.restrictScalars S.k) hHas hBounds2).symm
    rw [log_form_apply_eq_map_of_translation S hBounds2 hHas τ hτ D D' hD' a, h1, AlgEquiv.commutes]
  have hZeroTerm : ∀ m, (D' - D) (ξ m) = 0 := by
    intro m
    refine S.spanning K b ξ hBounds2 ((D' - D).restrictScalars S.k) (fun a => ?_) m
    have := hVal2 a
    simp only [importedLogForms.value2, Derivation.coe_restrictScalars, Derivation.coe_sub, Pi.sub_apply, mul_sub,
      Finset.sum_sub_distrib] at this ⊢
    rw [this, sub_self]
  have imported_bound_spec : ∀ t, (D' - D) t = 0 := by
    intro t
    have ht : t ∈ IntermediateField.adjoin S.E (Set.range ξ) := hgen ▸ IntermediateField.mem_top
    exact FieldDerivations.derivation_zero_of_algebraic_adjoin (D' - D) (S := Set.range ξ)
      (by rintro _ ⟨m, rfl⟩; exact hZeroTerm m)
      (isAlgebraic_algebraMap (⟨t, ht⟩ : IntermediateField.adjoin S.E (Set.range ξ)))
  have := imported_bound_spec (τ w)
  rw [Derivation.sub_apply, sub_eq_zero, hD'] at this
  exact this.symm

private theorem exists_point_of_chart_specialisation2 {P : S.G.RationalPoint2 K} {ξ : Fin (S.r + 1) →
    K} (hHas : P.Has2 ξ) {b : Fin (S.r + 1)}
    (hb : S.ω.Λ b = ∅) (hXiAux2 : ξ b = 1) {y : Fin (S.r + 1) → S.E}
    (hy : ∀ q : MvPolynomial (Fin (S.r + 1)) S.E, aeval ξ q = 0 → aeval y q = 0) :
    ∃ p : S.G.RationalPoint2 S.E, p.Has2 y ∧ y b = 1 ∧ p ∈ S.specialisations P := by
  have hyb : y b = 1 := by
    have h := hy (X b - 1) (by simp [hXiAux2])
    simpa [sub_eq_zero] using h
  have hρ : ∀ i, aeval y (S.ρ i) = 0 := fun i => by
    have h := hy (map (algebraMap S.k S.E) (S.ρ i))
      (by rw [aeval_map_algebraMap]; exact hHas.satisfies_equations S.homogeneous i)
    rwa [aeval_map_algebraMap] at h
  obtain ⟨p, hp⟩ := importedLogForms.RationalPoint2.exists_point_of_equations (ω := S.ω) S.homogeneous hρ ⟨b,
      hb, by rw [hyb]; exact one_ne_zero⟩
  exact ⟨p, hp, hyb, (importedLogForms.RationalPoint2.specialises_iff_normalized_aeval hHas hp hXiAux2 hyb).2 hy⟩

private theorem exists_common_translation_polys {P : S.G.RationalPoint2 K} {ξ : Fin (S.r + 1) →
    K} (hHas : P.Has2 ξ) {a : S.G.RationalPoint2 S.E}
    {α : Fin (S.r + 1) → S.E} (ha : a.Has2 α)
    (hα : ∀ q : MvPolynomial (Fin (S.r + 1)) S.E, aeval ξ q = 0 → aeval α q = 0) (c : S.G.RationalPoint2 S.E) :
    ∃ L : Fin (S.r + 1) → MvPolynomial (Fin (S.r + 1)) S.E,
      (P + S.const K c).Has2 (fun m => aeval ξ (L m)) ∧ (a + c).Has2 fun m => aeval α (L m) := by
  let A := (aeval ξ : MvPolynomial (Fin (S.r + 1)) S.E →ₐ[S.E] K).range
  obtain ⟨φ, hφ⟩ := SpecialisationsClosedUnderSubAdd.exists_lift_of_relations (E := S.E) ξ α hα
  obtain ⟨J, hIndexJ, hc⟩ := S.exists_coupling A.val Subtype.val_injective φ
  let xiSubalgebra : Fin (S.r + 1) → A := fun l => ⟨ξ l, X l, aeval_X ξ l⟩
  have hPhiXiEq : (fun l => φ (xiSubalgebra l)) = α := funext hφ
  have hPa : (P, a) ∈ J := (hIndexJ P a).2 ⟨xiSubalgebra, hHas, by rw [hPhiXiEq]; exact ha⟩
  have hsum : (P + S.const K c, a + c) ∈ J := by
    have h := J.add_mem hPa (hc c)
    rwa [Prod.mk_add_mk, const_self4] at h
  obtain ⟨z, hLt, hz2⟩ := (hIndexJ _ _).1 hsum
  choose L hL using fun m => (z m).2
  have hLevel : ∀ m, z m = aeval xiSubalgebra (L m) := fun m =>
    Subtype.ext (by rw [← hL m]; exact (comp_aeval_apply xiSubalgebra A.val (L m)).symm)
  refine ⟨L, ?_, ?_⟩
  · have e : (fun m => aeval ξ (L m)) = fun l => A.val (z l) := funext fun m => hL m
    rw [e]
    exact hLt
  · have e : (fun m => aeval α (L m)) = fun l => φ (z l) := funext fun m => by
      rw [hLevel m, comp_aeval_apply, hPhiXiEq]
    rw [e]
    exact hz2

private theorem exists_regular_at_coord_deriv {P : S.G.RationalPoint2 K} (hP : S.Generates2 P) (H : AddSubgroup (S.G.RationalPoint2 S.E))
    (hH : S.specialisations P = (H : Set (S.G.RationalPoint2 S.E))) (D : Derivation S.E K K) (v : Fin S.ω.g → S.E)
    (hD : S.logDerivative D P = fun a => algebraMap S.E K (v a)) {b : Fin (S.r + 1)} {ξ : Fin (S.r + 1) → K}
    (hBounds2 : S.ω.InChart2 b ξ) (hHas : P.Has2 ξ) (hgen : IntermediateField.adjoin S.E (Set.range ξ) = ⊤)
    (l : Fin (S.r + 1)) {y : Fin (S.r + 1) → S.E}
    (hy : ∀ q : MvPolynomial (Fin (S.r + 1)) S.E, aeval ξ q = 0 → aeval y q = 0) :
    ∃ v', RationalSpecialisation ξ y (D (ξ l)) v' := by
  classical
  obtain ⟨p, hp, hyb, hSeriesAux⟩ := exists_point_of_chart_specialisation2 S hHas hBounds2.1 hBounds2.2.1 hy
  have hK : ∀ w : K, ∃ a d : MvPolynomial (Fin (S.r + 1)) S.E, aeval ξ d ≠ 0 ∧ w * aeval ξ d = aeval ξ a := by
    intro w
    have hw : w ∈ IntermediateField.adjoin S.E (Set.range ξ) := hgen ▸ IntermediateField.mem_top
    obtain ⟨a, d, rfl⟩ := (IntermediateField.mem_adjoin_range_iff S.E ξ w).1 hw
    by_cases hd : aeval ξ d = 0
    · exact ⟨0, 1, by simp, by simp [hd]⟩
    · exact ⟨a, d, hd, div_mul_cancel₀ _ hd⟩
  choose hInPolar hDA2 hda hDenom4 using fun m => hK (D (ξ m))
  obtain ⟨z, hz, hZero⟩ := exists_specialisation_avoiding_zero (ξ := ξ) (h := ∏ m, hDA2 m) (by
    rw [map_prod]; exact Finset.prod_ne_zero_iff.2 fun m _ => hda m)
  rw [map_prod, Finset.prod_ne_zero_iff] at hZero
  obtain ⟨g, hg, hzb, hGH2⟩ := exists_point_of_chart_specialisation2 S hHas hBounds2.1 hBounds2.2.1 hz
  have hDz : ∀ m, ∃ v', RationalSpecialisation ξ z (D (ξ m)) v' := fun m =>
    ⟨aeval z (hInPolar m) / aeval z (hDA2 m), hInPolar m, hDA2 m, hZero m (Finset.mem_univ m), hDenom4 m,
      div_mul_cancel₀ _ (hZero m (Finset.mem_univ m))⟩
  have hc : p - g ∈ S.specialisationStabilizer P := by
    rw [S.mem_stabilizer_iff2]
    intro q hq
    rw [hH] at hq hSeriesAux hGH2 ⊢
    exact H.add_mem hq (H.sub_mem hSeriesAux hGH2)
  obtain ⟨T, hT⟩ := ProductCompatibility.Generates2.exists_stabilizer_galois_action S hP
  let c : S.specialisationStabilizer P := ⟨p - g, hc⟩
  let τ := T (.ofAdd c)
  let σ := T (.ofAdd (-c))
  have hστ : ∀ w, σ (τ w) = w := by
    intro w
    have h1 : σ * τ = 1 := by rw [← map_mul, ← ofAdd_add, neg_add_cancel, ofAdd_zero, map_one]
    rw [← AlgEquiv.mul_apply, h1, AlgEquiv.one_apply]
  have hTAuxiliary : S.G.map S.homogeneous ((τ : K →ₐ[S.E] K).restrictScalars S.k) P = P + S.const K (p - g) := hT c
  have hStep37 : S.G.map S.homogeneous ((σ : K →ₐ[S.E] K).restrictScalars S.k) P = P + S.const K (-(p - g)) :=
    hT (-c)
  obtain ⟨L, hLBound2, hL2⟩ := exists_common_translation_polys S hHas hg hz (p - g)
  rw [show g + (p - g) = p by abel] at hL2
  obtain ⟨u, hu, hNondegL2⟩ := hp.exists_finite_approx_smul hL2
  have hLUpper : aeval z (L b) ≠ 0 := by
    have h := congrFun hNondegL2 b
    simp only [Pi.smul_apply, smul_eq_mul, hyb, mul_one] at h
    rw [h]
    exact hu
  have hHasTauXi : (P + S.const K (p - g)).Has2 fun m => τ (ξ m) := by
    rw [← hTAuxiliary]
    exact S.G.map_has_coords S.homogeneous _ hHas
  obtain ⟨w, -, hwe⟩ := hLBound2.exists_finite_approx_smul hHasTauXi
  have hwb : w * aeval ξ (L b) = 1 := by
    have h := congrFun hwe b
    simp only [Pi.smul_apply, smul_eq_mul, hBounds2.2.1, map_one] at h
    exact h.symm
  have hTauCoord : τ (ξ l) = aeval ξ (L l) * (aeval ξ (L b))⁻¹ := by
    have h := congrFun hwe l
    simp only [Pi.smul_apply, smul_eq_mul] at h
    rw [h, eq_inv_of_mul_eq_one_left hwb, mul_comm]
  have hRegular20 : ∃ v', RationalSpecialisation ξ z (τ (D (ξ l))) v' := by
    rw [← derivation_commutes_with_translation S hBounds2 hHas hgen D v hD τ hTAuxiliary, hTauCoord,
        Derivation.leibniz, Derivation.leibniz_inv]
    obtain ⟨v₁, h₁⟩ := exists_regular_at_deriv_aeval D hDz (L l)
    obtain ⟨v₂, h₂⟩ := exists_regular_at_deriv_aeval D hDz (L b)
    have hi := (regular_at_aeval ξ z (L b)).inv_of_ne_zero2 hz hLUpper
    simp only [smul_eq_mul, pow_two]
    exact ⟨_, ((regular_at_aeval ξ z (L l)).mul ((hi.mul hi).neg2.mul h₂)).add (hi.mul h₁)⟩
  obtain ⟨M, hM1, hM2⟩ := exists_common_translation_polys S hHas hp hy (-(p - g))
  rw [show p + -(p - g) = g by abel] at hM2
  obtain ⟨u', hu', hMAux3⟩ := hg.exists_finite_approx_smul hM2
  have hMove : ∀ m, aeval y (M m) = u' * z m := fun m => by
    have h := congrFun hMAux3 m
    simpa only [Pi.smul_apply, smul_eq_mul] using h
  have hSigma13 : (P + S.const K (-(p - g))).Has2 fun m => σ (ξ m) := by
    rw [← hStep37]
    exact S.G.map_has_coords S.homogeneous _ hHas
  obtain ⟨w', -, hSmulEq4⟩ := hM1.exists_finite_approx_smul hSigma13
  have hMulEqOne3 : w' * aeval ξ (M b) = 1 := by
    have h := congrFun hSmulEq4 b
    simp only [Pi.smul_apply, smul_eq_mul, hBounds2.2.1, map_one] at h
    exact h.symm
  have hSigmaEq4 : ∀ m, RationalSpecialisation ξ y ((σ : K →ₐ[S.E] K) (ξ m)) (z m) := by
    intro m
    have h := congrFun hSmulEq4 m
    simp only [Pi.smul_apply, smul_eq_mul] at h
    have hMb : aeval y (M b) ≠ 0 := by rw [hMove, hzb, mul_one]; exact hu'
    have e3 : z m = aeval y (M m) * (aeval y (M b))⁻¹ := by
      rw [hMove, hMove, hzb, mul_one, mul_comm u', mul_inv_cancel_right₀ hu']
    show RationalSpecialisation ξ y (σ (ξ m)) (z m)
    rw [h, eq_inv_of_mul_eq_one_left hMulEqOne3, mul_comm, e3]
    exact (regular_at_aeval ξ y (M m)).mul ((regular_at_aeval ξ y (M b)).inv_of_ne_zero2 hy hMb)
  obtain ⟨v₀, h₀⟩ := hRegular20
  obtain ⟨v', h'⟩ := h₀.map hy hz (σ : K →ₐ[S.E] K) hSigmaEq4
  exact ⟨v', by simpa only [AlgEquiv.coe_algHom, hστ] using h'⟩

theorem deriv_ratio_mem_chart_algebra {P : S.G.RationalPoint2 K} (hP : S.Generates2 P) (H : AddSubgroup (S.G.RationalPoint2 S.E))
    (hH : S.specialisations P = (H : Set (S.G.RationalPoint2 S.E))) (D : Derivation S.E K K) (v : Fin S.ω.g → S.E)
    (hD : S.logDerivative D P = fun a => algebraMap S.E K (v a)) {x : Fin (S.r + 1) → K} (hx : P.Has2 x)
    {b : Fin (S.r + 1)} (hb : S.ω.Λ b = ∅) (hxb : x b ≠ 0) (l : Fin (S.r + 1)) :
    D (x l / x b) ∈ Algebra.adjoin S.E (Set.range fun j => x j / x b) := by
  set ξ : Fin (S.r + 1) → K := fun j => x j / x b
  have hHas : P.Has2 ξ := by
    have h := hx.smul (inv_ne_zero hxb)
    convert h using 1
    funext j
    simp [ξ, div_eq_inv_mul]
  have hXiAux2 : ξ b = 1 := div_self hxb
  have hBounds2 : S.ω.InChart2 b ξ := ⟨hb, hXiAux2, fun i => hHas.satisfies_equations S.homogeneous i⟩
  have hgen := ProductCompatibility.Generates2.adjoin_eq_top2 S hP hHas hXiAux2
  rw [Algebra.adjoin_range_eq_range_aeval]
  exact mem_aeval_range_of_regular_at_all fun y hy => exists_regular_at_coord_deriv S hP H hH D v hD hBounds2 hHas hgen l hy

end ArithmeticResults.LogCotangent2.GenericFrameExistenceReduction
