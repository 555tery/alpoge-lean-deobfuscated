/- Reading edition
Establishes stability of the coordinate field under suitable derivations and constructs a
generic frame after extending the coefficient field.
-/

module
public import P.Consequences.L.LogDerivativeDualCoordinates
public import P.Consequences.C.ChartNormalizationAndBaseChange
public import P.Consequences.A.AlgebraicSizeTransportAndGeneration

@[expose] public section

noncomputable section
namespace ArithmeticResults.LogCotangent2.exists_differential_basis_generators
open MvPolynomial Module

variable (S : ProductCompatibility) {Ω : Type} [Field Ω] [CharZero Ω] [Algebra S.k Ω] [Algebra S.E Ω] [IsScalarTower S.k S.E Ω]
  (k' : IntermediateField ℚ Ω) (ξ : Fin (S.r + 1) → Ω)

def adjoinedCoordinates : Fin (S.r + 1) → IntermediateField.adjoin k' (Set.range ξ) :=
  fun l => ⟨ξ l, IntermediateField.subset_adjoin k' _ ⟨l, rfl⟩⟩

theorem coe_aeval_adjoined_coordinates (f : S.k →+* k') (hf : ∀ a, (f a : Ω) = algebraMap S.k Ω a)
    (p : MvPolynomial (Fin (S.r + 1)) S.k) :
    ((aeval (adjoinedCoordinates S k' ξ) (map f p) : IntermediateField.adjoin k' (Set.range ξ)) : Ω) = aeval ξ p := by
  induction p using MvPolynomial.induction_on with
  | C a => simp [hf]
  | add p q hp hq => simp only [map_add, IntermediateField.coe_add, hp, hq]
  | mul_X p i hp => simp only [map_mul, map_X, aeval_X, IntermediateField.coe_mul, hp]; rfl

theorem derivation_mem_coordinate_field (D : Derivation S.E Ω Ω) (hk : ∀ x ∈ k', D x = 0)
    (hξ : ∀ l, D (ξ l) ∈ IntermediateField.adjoin k' (Set.range ξ)) {x : Ω}
    (hx : x ∈ IntermediateField.adjoin k' (Set.range ξ)) : D x ∈ IntermediateField.adjoin k' (Set.range ξ) := by
  induction hx using IntermediateField.adjoin_induction with
  | mem x hx =>
    obtain ⟨l, rfl⟩ := hx
    exact hξ l
  | algebraMap c =>
    rw [show D (algebraMap k' Ω c) = 0 from hk _ c.2]
    exact zero_mem _
  | add x y _ _ hx hy =>
    rw [map_add]
    exact add_mem hx hy
  | inv x hx' hx =>
    rw [Derivation.leibniz_inv, smul_eq_mul]
    exact mul_mem (neg_mem (pow_mem (inv_mem hx') 2)) hx
  | mul x y hx' hy' hx hy =>
    rw [Derivation.leibniz, smul_eq_mul, smul_eq_mul]
    exact add_mem (mul_mem hx' hy) (mul_mem hy' hx)

set_option maxHeartbeats 800000 in
theorem exists_generic_frame_over_adjoin (derivExpansion : PolynomialDerivativeExpansion) (hΛ : ∀ b, S.ω.Λ b = ∅) (K : Type) [Field K]
    [Algebra S.k K] (o₁ : Fin (S.r + 1)) (ζ : Fin (S.r + 1) → K) (hgen : S.ω.IsGenericPoint2 o₁ ζ)
    {P : S.G.RationalPoint2 Ω} {o : Fin (S.r + 1)} (hBounds2 : S.ω.InChart2 o ξ) (hP : P.Has2 ξ) (f : S.k →+* k')
    (hf : ∀ a, (f a : Ω) = algebraMap S.k Ω a) {n : ℕ} (D : Fin n → Derivation S.E Ω Ω)
    (e : Fin n → Fin S.ω.g → S.E) (σ : Fin n → Fin S.ω.g) (hδ : ∀ i j, e i (σ j) = if i = j then 1 else 0)
    (he : ∀ i a, algebraMap S.E Ω (e i a) ∈ k')
    (hLogDerivativeEq : ∀ i, S.logDerivative (D i) P = fun a => algebraMap S.E Ω (e i a)) (hAuxiliary2 : ∀ i, ∀ x ∈ k', D i x = 0)
    (hSpan : ∀ D' : Derivation S.E Ω Ω, (∀ x ∈ k', D' x = 0) → D' = ∑ s, S.logDerivative D' P (σ s) • D s) :
    ∃ (Φ : (S.ω.baseChange2 f).GenericFrame o (adjoinedCoordinates S k' ξ)) (a : Fin Φ.n → Fin S.ω.g),
      (∀ i j, Φ.e i (a j) = if i = j then 1 else 0) ∧
        ∀ i l, ∃ j, (Φ.D i (adjoinedCoordinates S k' ξ l) : Ω) = D j (ξ l) := by
  classical
  haveI : CharZero S.E := charZero_of_injective_algebraMap (algebraMap S.k S.E).injective
  let K' := IntermediateField.adjoin k' (Set.range ξ)
  let combined := adjoinedCoordinates S k' ξ
  have hRealization := coe_aeval_adjoined_coordinates S k' ξ f hf
  have hiBound4 : (S.ω.baseChange2 f).InChart2 o combined :=
    ⟨hBounds2.1, Subtype.ext hBounds2.2.1, fun i => Subtype.ext ((hRealization (S.ρ i)).trans (hBounds2.2.2 i))⟩
  obtain ⟨d, hd⟩ := derivExpansion S.k S.r S.ι S.ρ S.homogeneous S.ω S.G S.spanning S.closed K o₁ ζ hgen o (hΛ o)
  have hDXi : ∀ i l, D i (ξ l) ∈ K' := by
    intro i l
    have h := hd Ω ξ hBounds2 ((D i).restrictScalars S.k) l
    simp only [Derivation.coe_restrictScalars] at h
    rw [h]
    refine K'.sum_mem fun a _ => K'.mul_mem ?_ ?_
    · have hWitness : S.ω.value2 a o ξ (D i) = algebraMap S.E Ω (e i a) := by
        rw [← congrFun (hLogDerivativeEq i) a, log_derivative_eq_chart_sum S hBounds2 hP]
        rfl
      rw [hWitness]
      exact K'.algebraMap_mem (⟨_, he i a⟩ : k')
    · rw [← hRealization]
      exact (aeval combined (map f (d a l))).2
  have hDAux4 : ∀ i, ∀ x ∈ K', D i x ∈ K' := fun i x hx =>
    derivation_mem_coordinate_field S k' ξ (D i) (hAuxiliary2 i) (hDXi i) hx
  let R : Fin n → Derivation k' K' K' := fun i =>
    { toFun := fun x => ⟨D i x, hDAux4 i x x.2⟩
      map_add' := fun x y => Subtype.ext (map_add (D i) (x : Ω) y)
      map_smul' := fun c x => Subtype.ext (by
        change D i ((c : Ω) * x) = (c : Ω) * D i x
        rw [Derivation.leibniz, hAuxiliary2 i _ c.2, smul_zero, add_zero, smul_eq_mul])
      map_one_eq_zero' := Subtype.ext (D i).map_one_eq_zero
      leibniz' := fun x y => Subtype.ext (by
        change D i ((x : Ω) * y) = (x : Ω) * D i y + (y : Ω) * D i x
        rw [Derivation.leibniz, smul_eq_mul, smul_eq_mul]) }
  have hValueAux4 : ∀ (E : Derivation k' K' K') a,
      (((S.ω.baseChange2 f).value2 a o combined E : K') : Ω) = ∑ l, aeval ξ (S.ω.c a o l) * (E (combined l) : Ω) := by
    intro E a
    have hc : ∀ l, (S.ω.baseChange2 f).c a o l = map f (S.ω.c a o l) := fun l => rfl
    have hDerivAux5 : ∀ p, ((aeval combined (map f p) : K') : Ω) = aeval ξ p := hRealization
    unfold importedLogForms.value2
    rw [IntermediateField.coe_sum]
    refine Finset.sum_congr rfl fun l _ => ?_
    rw [IntermediateField.coe_mul, hc, hDerivAux5]
  let e' : Fin n → Fin S.ω.g → k' := fun i a => ⟨_, he i a⟩
  have hDualBasis3 : ∀ i j, e' i (σ j) = if i = j then 1 else 0 := fun i j => by
    apply Subtype.ext
    change algebraMap S.E Ω (e i (σ j)) = _
    rw [hδ i j]
    split_ifs <;> simp
  have hREq : ∀ i a, (S.ω.baseChange2 f).value2 a o combined (R i) = algebraMap k' K' (e' i a) := by
    intro i a
    apply Subtype.ext
    rw [hValueAux4, IntermediateField.coe_algebraMap_apply]
    have h1 : ∑ l, aeval ξ (S.ω.c a o l) * ((R i (combined l) : K') : Ω) = ∑ l, aeval ξ (S.ω.c a o l) * D i (ξ l) := rfl
    rw [h1, ← log_derivative_eq_chart_sum S hBounds2 hP (D i) a, hLogDerivativeEq i]
    rfl
  let val : Derivation k' K' K' →ₗ[K'] (Fin S.ω.g → K') :=
    { toFun := fun E a => (S.ω.baseChange2 f).value2 a o combined E
      map_add' := fun E E' => by
        funext a
        simp [importedLogForms.value2, mul_add, Finset.sum_add_distrib]
      map_smul' := fun c E => by
        funext a
        simp [importedLogForms.value2, Finset.mul_sum, mul_left_comm] }
  have hli : LinearIndependent K' R := by
    rw [Fintype.linearIndependent_iff]
    intro c hc j
    have h := congrFun (congrArg val hc) (σ j)
    have hR : ∀ i, val (R i) (σ j) = if i = j then 1 else 0 := fun i => by
      refine (hREq i (σ j)).trans ?_
      rw [hDualBasis3]
      split_ifs <;> simp
    simpa [map_sum, hR] using h
  have hSumD : ∀ (c : Fin n → Ω) (t : Ω), (∑ s, c s • D s) t = ∑ s, c s * D s t := fun c t => by
    change ((∑ s, c s • D s : Derivation S.E Ω Ω) : Ω →ₗ[S.E] Ω) t = _
    rw [Derivation.coe_sum_linearMap, LinearMap.sum_apply]
    rfl
  have hSum11 : ∀ (c : Fin n → K') (x : K'), ((∑ s, c s • R s) x : Ω) = ∑ s, (c s : Ω) * D s x := by
    intro c x
    change (((∑ s, c s • R s : Derivation k' K' K') : K' →ₗ[k'] K') x : Ω) = _
    rw [Derivation.coe_sum_linearMap, LinearMap.sum_apply, IntermediateField.coe_sum]
    rfl
  have homogeneous_eq_span_variable_pow : ⊤ ≤ Submodule.span K' (Set.range R) := by
    intro E _
    obtain ⟨D₁, hDBound⟩ := FieldDerivations.exists_derivation_extension (E := k') (C := K') (K := Ω) E
    have hDRestrict : ∀ s : S.E, D₁.restrictScalars ℚ (algebraMap S.E Ω s) = 0 := fun s => by
      have hs : IsAlgebraic S.k (algebraMap S.E Ω s) := (Algebra.IsAlgebraic.isAlgebraic s).algebraMap
      exact FieldDerivations.derivation_eq_zero_of_isAlgebraic (D₁.restrictScalars ℚ) (hs.restrictScalars_of_isIntegral ℚ)
    obtain ⟨D', hD'⟩ := FieldDerivations.exists_derivation_over_of_vanishes (E := ℚ) (C := S.E) (K := Ω) (D₁.restrictScalars ℚ) hDRestrict
    have hDZero6 : ∀ x ∈ k', D' x = 0 := fun x hx => by
      rw [hD']
      exact D₁.map_algebraMap (⟨x, hx⟩ : k')
    have hMapGenerators : ∀ s, S.logDerivative D' P (σ s) = (val E (σ s) : Ω) := by
      intro s
      rw [log_derivative_eq_chart_sum S hBounds2 hP]
      refine Eq.trans ?_ (hValueAux4 E (σ s)).symm
      refine Finset.sum_congr rfl fun l _ => ?_
      rw [hD']
      exact congrArg _ (hDBound (combined l))
    have hE : E = ∑ s, val E (σ s) • R s := by
      ext x
      rw [hSum11]
      have h := congrArg (fun D'' : Derivation S.E Ω Ω => D'' x) (hSpan D' hDZero6)
      rw [hD', hSumD] at h
      have h2 : D₁ (x : Ω) = (E x : Ω) := hDBound x
      have h3 : (D₁.restrictScalars ℚ) (x : Ω) = D₁ x := rfl
      rw [← h2, ← h3, h]
      exact Finset.sum_congr rfl fun s _ => by rw [hMapGenerators]
    rw [hE]
    exact Submodule.sum_mem _ fun s _ => Submodule.smul_mem _ _ (Submodule.subset_span ⟨s, rfl⟩)
  have hadj : IntermediateField.adjoin k' (Set.range combined) = ⊤ :=
    adjoin_eq_top_of_map_mem_adjoin K'.val combined fun z => z.2
  have hExpandEq := importedLogForms.baseChangeChartProperty derivExpansion S.homogeneous S.ω S.G S.spanning S.closed K o₁ ζ hgen hΛ f o combined
    hiBound4
  have hvAux : ∀ i a, (S.ω.baseChange2 f).value2 a o combined (Basis.mk hli homogeneous_eq_span_variable_pow i) = algebraMap k' K' (e' i a) := by
    intro i a
    rw [Basis.mk_apply]
    exact hREq i a
  have hreg : ∀ b, (S.ω.baseChange2 f).Λ b = ∅ → ∀ i l,
      Basis.mk hli homogeneous_eq_span_variable_pow i (combined l / combined b) ∈ Algebra.adjoin k' (Set.range fun j => combined j / combined b) := by
    intro b _ i l
    rw [Basis.mk_apply]
    exact hExpandEq (R i) (fun a => ⟨e' i a, (hREq i a).symm⟩) b l
  have hind : LinearIndependent k' e' := by
    rw [Fintype.linearIndependent_iff]
    intro c hc s
    have := congrFun hc (σ s)
    simpa [Finset.sum_apply, hDualBasis3] using this
  exact ⟨⟨hiBound4, hadj, n, Basis.mk hli homogeneous_eq_span_variable_pow, e', hind, hvAux, hreg⟩, σ, hDualBasis3, fun i l =>
    ⟨i, by rw [Basis.mk_apply]; rfl⟩⟩

end ArithmeticResults.LogCotangent2.exists_differential_basis_generators
