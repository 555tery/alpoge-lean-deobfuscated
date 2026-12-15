/- Reading edition
Constructs lattice basis data for the inverse parameter by rescaling basis and dual
vectors, reflecting multiplication polynomials and transforming the derivation.
-/

module
public import P.Consequences.B.BasisHeightBoundStatements

@[expose] public section

noncomputable section
namespace ArithmeticResults.Curves2
open Module Polynomial IntermediateField

variable {k K : Type} [Field k] [Field K] [Algebra k K]

private theorem adjoin_simple_eq_adjoin_inv (t : K) : k⟮t⟯ = k⟮t⁻¹⟯ := by
  apply le_antisymm
  · rw [adjoin_simple_le_iff]
    simpa using inv_mem (mem_adjoin_simple_self k t⁻¹)
  · rw [adjoin_simple_le_iff]
    exact inv_mem (mem_adjoin_simple_self k t)

private def transportIntermediateFieldBasis {A B : IntermediateField k K} (h : A = B) {ι : Type} (b : Basis ι A K) :
    Basis ι B K :=
  Basis.mk (v := b) (by subst h; exact b.linearIndependent) (by subst h; exact b.span_eq.ge)

private theorem transportIntermediateFieldBasis_apply {A B : IntermediateField k K} (h : A = B) {ι : Type}
    (b : Basis ι A K) (i : ι) : transportIntermediateFieldBasis h b i = b i :=
  Basis.mk_apply _ _ _

private theorem coe_trace_eq_of_field_eq {A B : IntermediateField k K} (h : A = B) (x : K) :
    ((Algebra.trace B K x : B) : K) = ((Algebra.trace A K x : A) : K) := by
  subst h
  rfl

private theorem coe_trace_base_mul {A : IntermediateField k K} (c : A) (x : K) :
    ((Algebra.trace A K ((c : K) * x) : A) : K) = (c : K) * ((Algebra.trace A K x : A) : K) := by
  have h := (Algebra.trace A K).map_smul c x
  rw [Algebra.smul_def, IntermediateField.algebraMap_apply, smul_eq_mul] at h
  rw [h, IntermediateField.coe_mul]

private theorem ne_zero_of_transcendental {t : K} (ht : Transcendental k t) : t ≠ 0 := by
  rintro rfl
  exact ht isAlgebraic_zero

private def inversePowerUnit {t : K} (ht : t ≠ 0) (n : ℕ) : (k⟮t⁻¹⟯)ˣ :=
  Units.mk0 ⟨t⁻¹ ^ n, pow_mem (mem_adjoin_simple_self k t⁻¹) n⟩ (by
    intro h
    have h' := congrArg (fun x : k⟮t⁻¹⟯ => (x : K)) h
    simp [ht] at h')

private def inverseChartBasis (𝓑 : IntegralBasisData k K) : Basis (Fin (𝓑.m + 1)) k⟮𝓑.t⁻¹⟯ K :=
  (transportIntermediateFieldBasis (adjoin_simple_eq_adjoin_inv 𝓑.t) 𝓑.ω).unitsSMul fun l =>
    inversePowerUnit (ne_zero_of_transcendental 𝓑.transcendental) (𝓑.d l)

private theorem inverseChartBasis_apply (𝓑 : IntegralBasisData k K) (l : Fin (𝓑.m + 1)) :
    inverseChartBasis 𝓑 l = 𝓑.ω l / 𝓑.t ^ 𝓑.d l := by
  simp only [inverseChartBasis, Basis.unitsSMul_apply, transportIntermediateFieldBasis_apply, Units.smul_def,
    inversePowerUnit, Units.val_mk0, Algebra.smul_def, IntermediateField.algebraMap_apply]
  rw [inv_pow, div_eq_mul_inv, mul_comm]

private def reflectedTable2 (𝓑 : IntegralBasisData k K) (l l' a : Fin (𝓑.m + 1)) : k[X] :=
  reflect (𝓑.d l + 𝓑.d l' - 𝓑.d a) (𝓑.table l l' a)

private theorem scaled_table_term_eq_reflected (𝓑 : IntegralBasisData k K) (l l' a : Fin (𝓑.m + 1)) :
    aeval 𝓑.t (𝓑.table l l' a) * 𝓑.ω a / 𝓑.t ^ (𝓑.d l + 𝓑.d l') =
      aeval 𝓑.t⁻¹ (reflectedTable2 𝓑 l l' a) * (𝓑.ω a / 𝓑.t ^ 𝓑.d a) := by
  have ht := ne_zero_of_transcendental 𝓑.transcendental
  by_cases h0 : 𝓑.table l l' a = 0
  · simp [reflectedTable2, h0]
  have hle := 𝓑.tableBound l l' a h0
  let := invertibleOfNonzero ht
  have key := eval₂_reflect_mul_pow (algebraMap k K) 𝓑.t (𝓑.d l + 𝓑.d l' - 𝓑.d a)
    (𝓑.table l l' a) (by omega)
  rw [invOf_eq_inv, ← aeval_def, ← aeval_def] at key
  have hPowBound8 : 𝓑.t ^ (𝓑.d l + 𝓑.d l') = 𝓑.t ^ (𝓑.d l + 𝓑.d l' - 𝓑.d a) * 𝓑.t ^ 𝓑.d a := by
    rw [← pow_add]
    congr 1
    omega
  rw [reflectedTable2, ← key, hPowBound8]
  field_simp

private def inverseParameterData (𝓑 : IntegralBasisData k K) : IntegralBasisData k K where
  t := 𝓑.t⁻¹
  transcendental := fun h => 𝓑.transcendental (IsAlgebraic.inv_iff.1 h)
  m := 𝓑.m
  ω := inverseChartBasis 𝓑
  d := 𝓑.d
  atZero := by rw [inverseChartBasis_apply, 𝓑.atZero, 𝓑.d_zero, pow_zero, div_one]
  d_zero := 𝓑.d_zero
  d_pos := 𝓑.d_pos
  trace_pow_eq := by
    intro l hl
    have ht := ne_zero_of_transcendental 𝓑.transcendental
    apply Subtype.ext
    rw [inverseChartBasis_apply, coe_trace_eq_of_field_eq (adjoin_simple_eq_adjoin_inv 𝓑.t), div_eq_mul_inv,
      mul_comm]
    have hc : (𝓑.t ^ 𝓑.d l)⁻¹ ∈ k⟮𝓑.t⟯ :=
      inv_mem (pow_mem (mem_adjoin_simple_self k 𝓑.t) _)
    have h := coe_trace_base_mul (⟨_, hc⟩ : k⟮𝓑.t⟯) (𝓑.ω l)
    simp only at h
    rw [h, 𝓑.trace_pow_eq l hl]
    simp
  table := reflectedTable2 𝓑
  mul_eq := by
    intro l l'
    simp only [inverseChartBasis_apply]
    rw [div_mul_div_comm, ← pow_add, 𝓑.mul_eq, Finset.sum_div]
    exact Finset.sum_congr rfl fun a _ => scaled_table_term_eq_reflected 𝓑 l l' a
  tableBound := by
    intro l l' a h
    have h0 : 𝓑.table l l' a ≠ 0 := by
      rintro h0
      exact h (by simp [reflectedTable2, h0])
    have hle := 𝓑.tableBound l l' a h0
    have hr : (reflectedTable2 𝓑 l l' a).natDegree ≤
        max (𝓑.d l + 𝓑.d l' - 𝓑.d a) (𝓑.table l l' a).natDegree := natDegree_reflect_le
    omega
  dual := fun l => 𝓑.t ^ 𝓑.d l * 𝓑.dual l
  trace_dualBasis_mul := by
    intro l l'
    have ht := ne_zero_of_transcendental 𝓑.transcendental
    apply Subtype.ext
    rw [inverseChartBasis_apply, coe_trace_eq_of_field_eq (adjoin_simple_eq_adjoin_inv 𝓑.t)]
    have hc : 𝓑.t ^ 𝓑.d l' * (𝓑.t ^ 𝓑.d l)⁻¹ ∈ k⟮𝓑.t⟯ :=
      mul_mem (pow_mem (mem_adjoin_simple_self k 𝓑.t) _)
        (inv_mem (pow_mem (mem_adjoin_simple_self k 𝓑.t) _))
    have h := coe_trace_base_mul (⟨_, hc⟩ : k⟮𝓑.t⟯) (𝓑.ω l * 𝓑.dual l')
    simp only at h
    have hx : 𝓑.ω l / 𝓑.t ^ 𝓑.d l * (𝓑.t ^ 𝓑.d l' * 𝓑.dual l') =
        𝓑.t ^ 𝓑.d l' * (𝓑.t ^ 𝓑.d l)⁻¹ * (𝓑.ω l * 𝓑.dual l') := by
      field_simp
    rw [hx, h, 𝓑.trace_dualBasis_mul l l']
    split_ifs with hll
    · subst hll
      simp [ht]
    · simp
  D := -(𝓑.t ^ 2 • 𝓑.D)
  hTrans4 := by
    have ht := ne_zero_of_transcendental 𝓑.transcendental
    simp only [Derivation.neg_apply, Derivation.smul_apply, smul_eq_mul, Derivation.leibniz_inv,
      𝓑.hTrans4]
    field_simp

theorem exists_inverse_parameter_basis : InvertedParameterBasis := by
  intro k K _ _ _ _ 𝓑
  refine ⟨inverseParameterData 𝓑, Equiv.refl _, rfl, fun l => inverseChartBasis_apply 𝓑 l,
    fun l => rfl, fun f => ?_, fun l => rfl, fun l l' a j => ⟨revAt (𝓑.d l + 𝓑.d l' - 𝓑.d a) j,
      coeff_reflect _ _ _⟩⟩
  simp [inverseParameterData, smul_eq_mul]

end ArithmeticResults.Curves2
