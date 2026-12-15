/- Reading edition
Defines descended pluricanonical spaces, proves closure under weighted products, and
establishes compatibility of differentiation and parameter changes with scalar extension.
-/

module
public import P.Arithmetic.A.AutomorphismActionsAndLinearDescent
public import P.AdditionalResults.C.CanonicalDifferentialDimensions

@[expose] public section

noncomputable section

namespace ArithmeticCore.FrobeniusProjectiveFiltration

open IntermediateField Module coordinateData.V FunctionFields

variable (F : Type) {K : Type} (k L : Type) [Field F] [Field K] [Field k] [Field L] [Algebra F K] [Algebra F k]
  [Algebra K L] [Algebra k L] [Algebra F L] [IsScalarTower F K L] [IsScalarTower F k L]

def descendedPluricanonicalSpace (x : K) (n : ℕ) : Submodule F K :=
  ((pluricanonicalSpace k (algebraMap K L x) n).restrictScalars F).comap (IsScalarTower.toAlgHom F K L).toLinearMap

variable {F k L}

theorem mem_descended_pluricanonical_space {x h : K} {n : ℕ} :
    h ∈ descendedPluricanonicalSpace F k L x n ↔ algebraMap K L h ∈ pluricanonicalSpace k (algebraMap K L x) n := Iff.rfl

variable [IsAlgClosed k] [hasGraphSizeBound k L]

omit [IsAlgClosed k] [hasGraphSizeBound k L] in
theorem mul_mem_regularFunctions {x h h' : K} {m n : ℕ} (hh : h ∈ descendedPluricanonicalSpace F k L x m) (hh' : h' ∈ descendedPluricanonicalSpace F k L x n) :
    h * h' ∈ descendedPluricanonicalSpace F k L x (m + n) := by
  rw [mem_descended_pluricanonical_space, map_mul]
  unfold pluricanonicalSpace at *
  rw [Nat.cast_add, add_smul]
  exact mul_mem_combinedStageValue hh hh'

omit [IsAlgClosed k] [hasGraphSizeBound k L] in
theorem prod_mem_regularFunctions {x : K} {m n : ℕ} {h : Fin m → K} (hh : ∀ i, h i ∈ descendedPluricanonicalSpace F k L x n) :
    ∏ i, h i ∈ descendedPluricanonicalSpace F k L x (n * m) := by
  induction m with
  | zero =>
    rw [Finset.univ_eq_empty, Finset.prod_empty, mul_zero, mem_descended_pluricanonical_space, map_one]
    exact fun P => by simp
  | succ m ih =>
    rw [Fin.prod_univ_succ, show n * (m + 1) = n + n * m by ring]
    exact mul_mem_regularFunctions (hh 0) (ih fun i => hh i.succ)

variable [Algebra.IsPushout F K k L] [IsGalois F k] [CharZero F]

omit [IsGalois F k] [CharZero F] in
variable (F K k L) in
include k L in
theorem exists_transcendental2 : ∃ x : K, Transcendental F x := by
  by_contra hK
  push Not at hK
  obtain ⟨t, ht, -⟩ := exists_separating_function (k := k) (F := L)
  have hle : ⊤ ≤ algebraicClosure k L := by
    rw [← adjoin_eq_top_base_change k L (adjoin_univ F K), adjoin_le_iff]
    rintro _ ⟨y, -, rfl⟩
    rw [SetLike.mem_coe, mem_algebraicClosure_iff]
    by_contra h
    exact hK y ((transcendental_base_change_iff k L).1 h)
  exact ht (mem_algebraicClosure_iff.1 (hle (mem_top (x := t))))

omit [IsAlgClosed k] [IsGalois F k] in
variable (k L) in
theorem separating_of_transcendental_map {x : K} (hx : Transcendental F x) : isSeparatingParameter k (algebraMap K L x) := by
  have ht := (transcendental_base_change_iff k L).2 hx
  have := finite_dimensional_over_parameter ht
  have : CharZero k := charZero_of_injective_algebraMap (algebraMap F k).injective
  have : CharZero k⟮algebraMap K L x⟯ := charZero_of_injective_algebraMap (algebraMap k _).injective
  exact ⟨ht, inferInstance⟩

omit [IsAlgClosed k] [IsGalois F k] [CharZero F] in
variable (k L) in
include k L in
theorem finite_dimensional_over_simple_adjoin {x : K} (hx : Transcendental F x) : FiniteDimensional F⟮x⟯ K := by
  have := finite_dimensional_over_parameter ((transcendental_base_change_iff k L).2 hx)
  refine Module.finite_of_finrank_pos ?_
  rw [finrank_simple_adjoin_base_change k L hx]
  exact Module.finrank_pos

omit [IsGalois F k] in
private theorem derivation_eq_zero_of_apply_eq_zero {x : K} [FiniteDimensional F⟮x⟯ K] (d : Derivation F K K)
    (hd : d x = 0) : d = 0 := by
  have : CharZero K := charZero_of_injective_algebraMap (algebraMap F K).injective
  have : CharZero F⟮x⟯ := charZero_of_injective_algebraMap (algebraMap F F⟮x⟯).injective
  let E : IntermediateField F K :=
    { carrier := {y | d y = 0}
      mul_mem' := fun {a b} (ha : d a = 0) (hb : d b = 0) => by simp [Derivation.leibniz, ha, hb]
      add_mem' := fun {a b} (ha : d a = 0) (hb : d b = 0) => by simp [ha, hb]
      algebraMap_mem' := fun c => d.map_algebraMap c
      inv_mem' := fun a (ha : d a = 0) => by simp [Derivation.leibniz_inv, ha] }
  have hE : ∀ c : F⟮x⟯, d c = 0 := fun c => (adjoin_simple_le_iff.2 (show x ∈ E from hd)) c.2
  let d' : Derivation F⟮x⟯ K K := Derivation.mk'
    { toFun := d, map_add' := d.map_add,
      map_smul' := fun c y => by simp [Algebra.smul_def, Derivation.leibniz, hE] }
    (fun a b => d.leibniz a b)
  ext y
  have hy := d'.map_aeval (minpoly F⟮x⟯ y) y
  rw [minpoly.aeval, map_zero] at hy
  exact (smul_eq_zero.1 hy.symm).resolve_left
    ((Algebra.IsSeparable.isSeparable F⟮x⟯ y).aeval_derivative_ne_zero (minpoly.aeval _ _))

variable (k L) in
theorem differential_base_change {x : K} (hx : Transcendental F x) (f : K) :
    algebraMap K L (derivWithRespectTo F x f) = derivWithRespectTo k (algebraMap K L x) (algebraMap K L f) := by
  have hsep := separating_of_transcendental_map k L hx
  have := finite_dimensional_over_simple_adjoin k L hx
  set hDepL := derivWithRespectTo k (algebraMap K L x)
  obtain ⟨act, hact⟩ := exists_extended_automorphism_action F K k L
  have hfix (f : K) : ∃ g : K, algebraMap K L g = hDepL (algebraMap K L f) := by
    refine (fixed_iff_mem_algebraMap_range hact).1 fun s => ?_
    set φ := act s
    have hφ (c : k) : φ.symm (algebraMap k L c) = algebraMap k L (s.symm c) :=
      φ.injective (by rw [AlgEquiv.apply_symm_apply, hact, AlgEquiv.apply_symm_apply])
    have hφ' (c : k) : φ (algebraMap k L c) = algebraMap k L (s c) := hact s c
    let d' : Derivation k L L := Derivation.mk'
      { toFun := fun u => φ (hDepL (φ.symm u))
        map_add' := fun u v => by simp
        map_smul' := fun c u => by
          simp [Algebra.smul_def, hφ, hφ', Derivation.leibniz] }
      (fun a b => by simp [Derivation.leibniz, smul_eq_mul])
    have h1 : d' = hDepL := by
      have h0 : d' (algebraMap K L x) = 1 := by
        simp [d', AlgEquiv.commutes, hDepL, deriv_self_of_separating hsep]
      rw [derivation_eq_smul_normalized hsep d', h0, one_smul]
    have h2 : d' (algebraMap K L f) = hDepL (algebraMap K L f) := by rw [h1]
    simpa [d', AlgEquiv.commutes] using h2
  choose g hg using hfix
  have hc (c : F) : hDepL (algebraMap K L (algebraMap F K c)) = 0 := by
    rw [← IsScalarTower.algebraMap_apply, IsScalarTower.algebraMap_apply F k L, Derivation.map_algebraMap]
  let D : Derivation F K K := Derivation.mk'
    { toFun := g
      map_add' := fun a b => (algebraMap K L).injective (by simp [hg])
      map_smul' := fun c a => (algebraMap K L).injective (by
        simp [hg, Algebra.smul_def, Derivation.leibniz, hc]) }
    (fun a b => (algebraMap K L).injective (by simp [hg, Derivation.leibniz, smul_eq_mul]))
  have hD : D x = 1 := (algebraMap K L).injective (by simp [D, hg, hDepL, deriv_self_of_separating hsep])
  have hex : ∃ d : Derivation F K K, d x = 1 := ⟨D, hD⟩
  have hdx : derivWithRespectTo F x = D := by
    rw [derivWithRespectTo, dite_eq_left_of_eq_true (eq_true hex)]
    exact sub_eq_zero.1 (derivation_eq_zero_of_apply_eq_zero (hex.choose - D)
      (by rw [Derivation.coe_sub, Pi.sub_apply, hex.choose_spec, hD, sub_self]))
  rw [hdx]
  exact hg f

theorem mem_regularFunctions_change_parameter {x z : K} (hx : Transcendental F x) (hz : Transcendental F z) {h : K} {n : ℕ} :
    h ∈ descendedPluricanonicalSpace F k L x n ↔ h * derivWithRespectTo F z x ^ n ∈ descendedPluricanonicalSpace F k L z n := by
  have hxs := separating_of_transcendental_map k L hx
  have hzs := separating_of_transcendental_map k L hz
  set b := derivWithRespectTo k (algebraMap K L z) (algebraMap K L x)
  have hab : b * derivWithRespectTo k (algebraMap K L x) (algebraMap K L z) = 1 := by
    have := normalized_deriv_chain_rule hzs hxs (algebraMap K L z)
    rw [deriv_self_of_separating hzs] at this
    exact this.symm
  have hb : b ≠ 0 := left_ne_zero_of_mul_eq_one hab
  rw [mem_descended_pluricanonical_space, mem_descended_pluricanonical_space, map_mul, map_pow, differential_base_change k L hz]
  rcases eq_or_ne (algebraMap K L h) 0 with h0 | h0
  · rw [h0, zero_mul]
    exact iff_of_true (zero_mem _) (zero_mem _)
  have hOneLe12 : b ^ n ≠ 0 := pow_ne_zero _ hb
  have e1 : coordWeight k (b ^ n) = (n : ℤ) • coordWeight k b := by rw [← zpow_natCast, principal_divisor_zpow]
  have e2 : coordWeight k b⁻¹ = -coordWeight k b := by rw [← zpow_neg_one, principal_divisor_zpow, neg_one_smul]
  unfold pluricanonicalSpace
  rw [mem_riemann_roch_iff_effective h0, mem_riemann_roch_iff_effective (mul_ne_zero h0 hOneLe12), principal_divisor_mul h0 hOneLe12, differential_divisor_change_variable hxs hzs,
    eq_inv_of_mul_eq_one_right hab, e1, e2, smul_add, smul_neg, add_add_add_comm, add_neg_cancel, add_zero]

end ArithmeticCore.FrobeniusProjectiveFiltration
