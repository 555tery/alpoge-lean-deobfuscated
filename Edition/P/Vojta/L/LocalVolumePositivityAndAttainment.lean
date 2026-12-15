/- Reading edition
Proves logarithmic-derivative scaling for 1 + t and 1 + t⁻¹, p-adic unit selection, and
positivity and attainment of the local volume supremum to establish the volume bound
package.
-/

module
public import P.Vojta.F.FirstIntegralVolumeExcessAssembly

@[expose] public section

namespace ArithmeticCore.V.AbcCriteria.FirstIntegralHeightBound.VolumeAxioms
open NumberField Filter TensorValuationExtension Assumptions2 Matrix

theorem exists_nonsingular_column_minor_of_indep_rows {K : Type} [Field K] {r s : ℕ} (N : Matrix (Fin r) (Fin s) K)
    (hN : LinearIndependent K N) : ∃ J : Fin r → Fin s, (N.submatrix id J).det ≠ 0 := by
  obtain ⟨κ, a, ha, homogeneous_eq_span_variable_pow, hli⟩ : ∃ (κ : Type) (a : κ → Fin s), Function.Injective a ∧
      Submodule.span K (Set.range (N.col ∘ a)) = Submodule.span K (Set.range N.col) ∧
      LinearIndependent K (N.col ∘ a) := exists_linearIndependent' K N.col
  have hAction4 : LinearIndependent K N.row := hN
  have hrank : N.rank = r := by
    rw [rank_eq_finrank_span_row, finrank_span_eq_card hAction4, Fintype.card_fin]
  have htop : Submodule.span K (Set.range N.col) = ⊤ := by
    apply Submodule.eq_top_of_finrank_eq
    rw [← rank_eq_finrank_span_cols, hrank, Module.finrank_fin_fun]
  haveI : Finite κ := Finite.of_injective a ha
  haveI := Fintype.ofFinite κ
  let b := Module.Basis.mk hli (by rw [homogeneous_eq_span_variable_pow, htop])
  have hcard : Fintype.card κ = r := by
    rw [← Module.finrank_eq_card_basis b, Module.finrank_fin_fun]
  let e : Fin r ≃ κ := (Fintype.equivFinOfCardEq hcard).symm
  refine ⟨a ∘ e, ?_⟩
  have hcols : LinearIndependent K (N.submatrix id (a ∘ e)).col := by
    have := hli.comp e e.injective
    convert this using 1
    funext k x
    rfl
  exact ((isUnit_iff_isUnit_det _).1 (linearIndependent_cols_iff_isUnit.1 hcols)).ne_zero

theorem linearIndependent_deriv_basis_matrix {𝒮 : ProductCompatibility} (X : ScaledEmbedding 𝒮) (expansion : DerivationBasisExpansion) {r : ℕ}
    {v : Fin r → Derivation ℚ X.K X.K} (hWitness : X.IndependentVerticalDerivations v) :
    LinearIndependent X.K (Matrix.of fun a j => v a (X.T j)) := by
  refine Fintype.linearIndependent_iff.2 fun g hg => ?_
  have hSumApply : ∀ x, (∑ a, g a • v a) x = ∑ a, g a * v a x := fun x => by
    rw [show (∑ a, g a • v a) x = Derivation.coeFnAddMonoidHom (∑ a, g a • v a) x from rfl, map_sum,
      Finset.sum_apply]
    simp [Derivation.smul_apply]
  have hE := expansion X.K X.κ X.s X.T X.D X.basis ⟨fun i x hx => X.vertical i x hx, X.dual⟩ (∑ a, g a • v a)
    (fun x hx => by rw [hSumApply]; exact Finset.sum_eq_zero fun a _ => by rw [hWitness.1 a x hx, mul_zero])
  have h0 : ∑ a, g a • v a = 0 := by
    rw [hE]
    refine Finset.sum_eq_zero fun j _ => ?_
    have hj := congrFun hg j
    simp only [Finset.sum_apply, Pi.smul_apply, smul_eq_mul, Matrix.of_apply, Pi.zero_apply] at hj
    rw [hSumApply, hj, zero_smul]
  exact Fintype.linearIndependent_iff.1 hWitness.2 g h0

theorem log_deriv_one_add {K : Type} [Field K] [CharZero K] (δ : Derivation ℚ K K) {t : K} (ht : t ≠ 0) (ht' : 1 + t ≠ 0) :
    δ (1 + t) / (1 + t) = t / (1 + t) * (δ t / t) := by
  rw [δ.map_add, δ.map_one_eq_zero, zero_add]
  field_simp

theorem log_deriv_one_add_inv {K : Type} [Field K] [CharZero K] (δ : Derivation ℚ K K) {t : K} (ht : t ≠ 0) (ht' : 1 + t ≠ 0) :
    δ (1 + t⁻¹) / (1 + t⁻¹) = -(1 + t)⁻¹ * (δ t / t) := by
  rw [δ.map_add, δ.map_one_eq_zero, zero_add, Derivation.leibniz_inv, smul_eq_mul]
  have h : 1 + t⁻¹ = (1 + t) / t := by field_simp; ring
  rw [h]
  field_simp

theorem log_jacobian_det_mul_cols {K : Type} [Field K] [CharZero K] {r : ℕ} (v : Fin r → Derivation ℚ K K)
    (f g c : Fin r → K) (h : ∀ a k, v a (f k) / f k = c k * (v a (g k) / g k)) :
    logJacobianDet v f = (∏ k, c k) * logJacobianDet v g := by
  unfold logJacobianDet
  rw [← det_mul_row]
  congr 1
  ext a k
  simp only [of_apply, h]

theorem padicNorm_eq_one_or_one_add (q : ℕ) [Fact q.Prime] {t : ℚ} (ht : t ≠ 0) :
    padicNorm q t = 1 ∨ padicNorm q (1 + t) = 1 ∨ padicNorm q (1 + t⁻¹) = 1 := by
  rcases lt_trichotomy (padicNorm q t) 1 with h | h | h
  · right; left
    rw [padicNorm.add_eq_max_of_ne (by rw [padicNorm.one]; exact h.ne'), padicNorm.one, max_eq_left h.le]
  · left; exact h
  · right; right
    have hinv : padicNorm q t⁻¹ < 1 := by
      rw [inv_eq_one_div, padicNorm.div, padicNorm.one]
      exact (div_lt_one (by linarith)).2 h
    rw [padicNorm.add_eq_max_of_ne (by rw [padicNorm.one]; exact hinv.ne'), padicNorm.one, max_eq_left hinv.le]

theorem place_norm_zero (w : Option Nat.Primes) : placeNorm w 0 = 0 := by
  cases w <;> simp [placeNorm]

theorem place_norm_pos5 (w : Option Nat.Primes) {x : ℚ} (hx : x ≠ 0) : 0 < placeNorm w x := by
  cases w with
  | none => simpa [placeNorm] using hx
  | some q =>
    haveI : Fact (q : ℕ).Prime := ⟨q.2⟩
    have h := lt_of_le_of_ne (padicNorm.nonneg (p := (q : ℕ)) x) (padicNorm.nonzero hx).symm
    simpa [placeNorm] using h

theorem det_log_deriv_vectors_eq_map_log_jacobian {𝒮 : ProductCompatibility} (X : ScaledEmbedding 𝒮) {r : ℕ} (v : Fin r → Derivation ℚ X.K X.K) (f : Fin r → X.K) :
    (Matrix.of fun a k => X.logDerivVector v (f k) a).det = X.ι (logJacobianDet v f) := by
  rw [logJacobianDet, RingHom.map_det]
  rfl

theorem exists_admissible_scaled_log_deriv {𝒮 : ProductCompatibility} (X : ScaledEmbedding 𝒮) {Φ : Finset X.K} (hΦ : X.RepresentsWithOpposite Φ) {r : ℕ}
    (v : Fin r → Derivation ℚ X.K X.K) (i : ℕ) (w : Option Nat.Primes) (j : Fin X.s)
    (h0 : 𝒮.𝔸.val i (X.ι (X.T j)) ≠ 0)
    (h1 : 𝒮.𝔸.val i (X.ι (1 + X.T j)) = 1 + 𝒮.𝔸.val i (X.ι (X.T j)))
    (h2 : 𝒮.𝔸.val i (X.ι (1 + (X.T j)⁻¹)) = 1 + (𝒮.𝔸.val i (X.ι (X.T j)))⁻¹) :
    ∃ c l : X.K, c ∈ Φ ∧ X.admissibleTermAssignment i w c ∧ l ≠ 0 ∧ ∀ a, v a c / c = l * (v a (X.T j) / X.T j) := by
  obtain ⟨hNonzero, hT⟩ := hΦ
  obtain ⟨hm0, hm1, hHalfBound⟩ := hT j
  have ht : X.T j ≠ 0 := hNonzero _ hm0
  have htLower : 1 + X.T j ≠ 0 := hNonzero _ hm1
  have hGrowthLe3 : X.admissibleTermAssignment i w (X.T j) → ∃ c l : X.K, c ∈ Φ ∧ X.admissibleTermAssignment i w c ∧ l ≠ 0 ∧
      ∀ a, v a c / c = l * (v a (X.T j) / X.T j) :=
    fun h => ⟨X.T j, 1, hm0, h, one_ne_zero, fun a => (one_mul _).symm⟩
  by_cases hw : ∃ q, w = some q ∧ q ∉ 𝒮.E i
  · obtain ⟨q, rfl, hq⟩ := hw
    haveI : Fact (q : ℕ).Prime := ⟨q.2⟩
    rcases padicNorm_eq_one_or_one_add (q : ℕ) h0 with h | h | h
    · refine hGrowthLe3 fun q' hq' _ => ?_
      obtain rfl := Option.some.inj hq'
      show ((padicNorm q (𝒮.𝔸.val i (X.ι (X.T j))) : ℚ) : ℝ) = 1
      rw [h]; simp
    · refine ⟨1 + X.T j, X.T j / (1 + X.T j), hm1, fun q' hq' _ => ?_, div_ne_zero ht htLower,
        fun a => log_deriv_one_add _ ht htLower⟩
      obtain rfl := Option.some.inj hq'
      show ((padicNorm q (𝒮.𝔸.val i (X.ι (1 + X.T j))) : ℚ) : ℝ) = 1
      rw [h1, h]; simp
    · refine ⟨1 + (X.T j)⁻¹, -(1 + X.T j)⁻¹, hHalfBound, fun q' hq' _ => ?_, neg_ne_zero.2 (inv_ne_zero htLower),
        fun a => log_deriv_one_add_inv _ ht htLower⟩
      obtain rfl := Option.some.inj hq'
      show ((padicNorm q (𝒮.𝔸.val i (X.ι (1 + (X.T j)⁻¹))) : ℚ) : ℝ) = 1
      rw [h2, h]; simp
  · push_neg at hw
    exact hGrowthLe3 fun q hq hqAux6 => absurd (hw q hq) hqAux6

theorem localVolume_pos_and_attained {𝒮 : ProductCompatibility} (X : ScaledEmbedding 𝒮) {Φ : Finset X.K} {r : ℕ} (v : Fin r → Derivation ℚ X.K X.K)
    (i : ℕ) (w : Option Nat.Primes) (hZeroTerm : 𝒮.𝔸.val i 0 = 0)
    (hValEq14 : ∀ f : Fin r → X.K, (∀ k, f k ∈ Φ) → logJacobianDet v f ≠ 0 → 𝒮.𝔸.val i (X.ι (logJacobianDet v f)) ≠ 0)
    (hex : ∃ f : Fin r → X.K, (∀ k, f k ∈ Φ ∧ X.admissibleTermAssignment i w (f k)) ∧ logJacobianDet v f ≠ 0) :
    0 < X.localVolume Φ (X.logDerivVector v) i w ∧
      (∃ f : Fin r → X.K, (∀ k, f k ∈ Φ ∧ X.admissibleTermAssignment i w (f k)) ∧ logJacobianDet v f ≠ 0 ∧
        X.localVolume Φ (X.logDerivVector v) i w = placeNorm w (𝒮.𝔸.val i (X.ι (logJacobianDet v f)))) ∧
      ∀ f : Fin r → X.K, (∀ k, f k ∈ Φ ∧ X.admissibleTermAssignment i w (f k)) →
        placeNorm w (𝒮.𝔸.val i (X.ι (logJacobianDet v f))) ≤ X.localVolume Φ (X.logDerivVector v) i w := by
  have hvol : X.localVolume Φ (X.logDerivVector v) i w = ⨆ f : {f : Fin r → X.K // ∀ k, f k ∈ Φ ∧ X.admissibleTermAssignment i w (f k)},
      placeNorm w (𝒮.𝔸.val i (X.ι (logJacobianDet v f.1))) := by
    simp only [ScaledEmbedding.localVolume, det_log_deriv_vectors_eq_map_log_jacobian]
  rw [hvol]
  let m : {f : Fin r → X.K // ∀ k, f k ∈ Φ ∧ X.admissibleTermAssignment i w (f k)} → ℝ :=
    fun f => placeNorm w (𝒮.𝔸.val i (X.ι (logJacobianDet v f.1)))
  haveI : Finite {f : Fin r → X.K // ∀ k, f k ∈ Φ ∧ X.admissibleTermAssignment i w (f k)} :=
    Finite.of_injective (fun f k => (⟨f.1 k, (f.2 k).1⟩ : Φ)) fun f g h =>
      Subtype.ext (funext fun k => congrArg Subtype.val (congrFun h k))
  obtain ⟨hAtZero3, hfNeZero2, hj0⟩ := hex
  haveI : Nonempty {f : Fin r → X.K // ∀ k, f k ∈ Φ ∧ X.admissibleTermAssignment i w (f k)} := ⟨⟨hAtZero3, hfNeZero2⟩⟩
  have hle : ∀ f, m f ≤ ⨆ f, m f := fun f => le_ciSup (Set.finite_range m).bddAbove f
  have hpos : 0 < ⨆ f, m f := (place_norm_pos5 w (hValEq14 hAtZero3 (fun k => (hfNeZero2 k).1) hj0)).trans_le (hle ⟨hAtZero3, hfNeZero2⟩)
  obtain ⟨f1, hf1⟩ := exists_eq_ciSup_of_finite (f := m)
  refine ⟨hpos, ⟨f1.1, f1.2, fun h => ?_, hf1.symm⟩, fun f hf => hle ⟨f, hf⟩⟩
  rw [← hf1] at hpos
  simp only [m, h, map_zero, hZeroTerm, place_norm_zero, lt_self_iff_false] at hpos

end ArithmeticCore.V.AbcCriteria.FirstIntegralHeightBound.VolumeAxioms

namespace ArithmeticCore.V.AbcCriteria.FirstIntegralHeightBound
open Filter TensorValuationExtension Assumptions2 Matrix VolumeAxioms

theorem local_volume_bound_of_product : LocalVolumePropertiesStep := by
  intro values expansion product 𝒮 X Φ r v hΦ hWitness
  classical
  obtain ⟨hq, -, hinv, hNonzero, -⟩ := values 𝒮.U 𝒮.J (fun _ => ℚ) 𝒮.𝔸
  obtain ⟨J, hIndexJ⟩ := exists_nonsingular_column_minor_of_indep_rows _ (linearIndependent_deriv_basis_matrix X expansion hWitness)
  have hT0 : ∀ j, X.T j ≠ 0 := fun j => hΦ.1 _ (hΦ.2 j).1
  have hInvSize : logJacobianDet v (X.T ∘ J) ≠ 0 := by
    have h : logJacobianDet v (X.T ∘ J) =
        (∏ k, (X.T (J k))⁻¹) * ((Matrix.of fun a j => v a (X.T j)).submatrix id J).det := by
      unfold logJacobianDet
      rw [← det_mul_row]
      congr 1
      ext a k
      simp [div_eq_mul_inv, mul_comm]
    rw [h]
    exact mul_ne_zero (Finset.prod_ne_zero_iff.2 fun k _ => inv_ne_zero (hT0 _)) hIndexJ
  let jac : (Fin r → Φ) → X.K := fun g => logJacobianDet v fun k => (g k : X.K)
  let S : Finset (Fin r → Φ) := Finset.univ.filter fun g => jac g ≠ 0
  choose C hC using fun g : Fin r → Φ => 𝒮.𝔸.bounded (X.ι (jac g))
  refine ⟨∑ g ∈ S, 2 * C g, ?_⟩
  have coe_generator_eval_eq_aeval : ∀ᶠ i in 𝒮.U, 𝒮.𝔸.val i 0 = 0 := by
    filter_upwards [hq 0] with i hi
    simpa using hi
  have coordinates_reindex : ∀ᶠ i in 𝒮.U, ∀ g ∈ S, 𝒮.𝔸.val i (X.ι (jac g)) ≠ 0 ∧
      StatementData.ht (𝒮.𝔸.val i (X.ι (jac g))) ≤ C g * 𝒮.J i := by
    refine (Filter.eventually_all_finset S).2 fun g hg => ?_
    have hg' : jac g ≠ 0 := (Finset.mem_filter.1 hg).2
    filter_upwards [hNonzero _ ((map_ne_zero X.ι).2 hg'), hC g] with i h1 h2
    exact ⟨h1, h2⟩
  have isScalar_eval : ∀ᶠ i in 𝒮.U, ∀ j, 𝒮.𝔸.val i (X.ι (X.T j)) ≠ 0 ∧
      𝒮.𝔸.val i (X.ι (1 + X.T j)) = 1 + 𝒮.𝔸.val i (X.ι (X.T j)) ∧
      𝒮.𝔸.val i (X.ι (1 + (X.T j)⁻¹)) = 1 + (𝒮.𝔸.val i (X.ι (X.T j)))⁻¹ := by
    refine Filter.eventually_all.2 fun j => ?_
    filter_upwards [hNonzero _ ((map_ne_zero X.ι).2 (hT0 j)), 𝒮.𝔸.val_one, 𝒮.𝔸.val_add 1 (X.ι (X.T j)),
      𝒮.𝔸.val_add 1 (X.ι (X.T j))⁻¹, hinv (X.ι (X.T j))] with i h0 h1 h2 h3 h4
    refine ⟨h0, ?_, ?_⟩
    · rw [map_add, map_one, h2, h1]
    · rw [map_add, map_one, map_inv₀, h3, h1, h4]
  filter_upwards [coe_generator_eval_eq_aeval, coordinates_reindex, isScalar_eval] with i h0 hS hT
  have hValEq14 : ∀ f : Fin r → X.K, (∀ k, f k ∈ Φ) → logJacobianDet v f ≠ 0 → 𝒮.𝔸.val i (X.ι (logJacobianDet v f)) ≠ 0 :=
    fun f hf hj => (hS (fun k => ⟨f k, hf k⟩) (Finset.mem_filter.2 ⟨Finset.mem_univ _, hj⟩)).1
  have hex : ∀ w, ∃ f : Fin r → X.K, (∀ k, f k ∈ Φ ∧ X.admissibleTermAssignment i w (f k)) ∧ logJacobianDet v f ≠ 0 := by
    intro w
    choose c l hc using fun k =>
      exists_admissible_scaled_log_deriv X hΦ v i w (J k) (hT (J k)).1 (hT (J k)).2.1 (hT (J k)).2.2
    refine ⟨c, fun k => ⟨(hc k).1, (hc k).2.1⟩, ?_⟩
    rw [log_jacobian_det_mul_cols v c (X.T ∘ J) l fun a k => (hc k).2.2.2 a]
    exact mul_ne_zero (Finset.prod_ne_zero_iff.2 fun k _ => (hc k).2.2.1) hInvSize
  have hloc := fun w => localVolume_pos_and_attained X v i w h0 hValEq14 (hex w)
  have hPick : ∀ w, ∃ g ∈ S, X.localVolume Φ (X.logDerivVector v) i w = placeNorm w (𝒮.𝔸.val i (X.ι (jac g))) := by
    intro w
    obtain ⟨f, hf, hj, heq⟩ := (hloc w).2.1
    exact ⟨fun k => ⟨f k, (hf k).1⟩, Finset.mem_filter.2 ⟨Finset.mem_univ _, hj⟩, heq⟩
  have hfin : ∀ g ∈ S, (Function.support fun w => Real.log (placeNorm w (𝒮.𝔸.val i (X.ι (jac g))))).Finite :=
    fun g hg => (product _ (hS g hg).1).1
  let P : Finset (Option Nat.Primes) := S.attach.biUnion fun g => (hfin g.1 g.2).toFinset
  have hmem : ∀ g (hg : g ∈ S) w, Real.log (placeNorm w (𝒮.𝔸.val i (X.ι (jac g)))) ≠ 0 → w ∈ P :=
    fun g hg w hw => Finset.mem_biUnion.2 ⟨⟨g, hg⟩, Finset.mem_attach _ _, (hfin g hg).mem_toFinset.2 hw⟩
  have hsupp : (Function.support fun w => Real.log (X.localVolume Φ (X.logDerivVector v) i w)) ⊆ P := by
    intro w hw
    obtain ⟨g, hg, heq⟩ := hPick w
    rw [Function.mem_support, heq] at hw
    exact hmem g hg w hw
  refine ⟨fun w => hloc w, P.finite_toSet.subset hsupp, ?_⟩
  rw [finsum_eq_sum_of_support_subset _ hsupp]
  calc |∑ w ∈ P, Real.log (X.localVolume Φ (X.logDerivVector v) i w)|
      ≤ ∑ w ∈ P, |Real.log (X.localVolume Φ (X.logDerivVector v) i w)| := Finset.abs_sum_le_sum_abs _ _
    _ ≤ ∑ w ∈ P, ∑ g ∈ S, |Real.log (placeNorm w (𝒮.𝔸.val i (X.ι (jac g))))| := by
        refine Finset.sum_le_sum fun w _ => ?_
        obtain ⟨g, hg, heq⟩ := hPick w
        rw [heq]
        exact Finset.single_le_sum (f := fun g => |Real.log (placeNorm w (𝒮.𝔸.val i (X.ι (jac g))))|)
          (fun _ _ => abs_nonneg _) hg
    _ = ∑ g ∈ S, ∑ w ∈ P, |Real.log (placeNorm w (𝒮.𝔸.val i (X.ι (jac g))))| := Finset.sum_comm
    _ ≤ ∑ g ∈ S, 2 * C g * 𝒮.J i := by
        refine Finset.sum_le_sum fun g hg => ?_
        have hsub : (Function.support fun w => |Real.log (placeNorm w (𝒮.𝔸.val i (X.ι (jac g))))|) ⊆ P := by
          intro w hw
          rw [Function.mem_support, abs_ne_zero] at hw
          exact hmem g hg w hw
        rw [← finsum_eq_sum_of_support_subset _ hsub]
        have h2 := (product _ (hS g hg).1).2.2
        have h3 := (hS g hg).2
        rw [mul_assoc]
        linarith
    _ = (∑ g ∈ S, 2 * C g) * 𝒮.J i := by rw [Finset.sum_mul]

end ArithmeticCore.V.AbcCriteria.FirstIntegralHeightBound
