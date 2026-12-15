/- Reading edition
Proves density of generated submodules after scalar extension and uses Minkowski bounds to
characterize nonnegative logarithmically additive functions with prescribed growth and
integer values.
-/

import P.NumberFields.S.ScalarExtensionAndWittReductionData
import P.Auxiliary.M.MatrixRestrictionOfScalars

noncomputable section
namespace ArithmeticCore.NumberFields
open AuxiliaryTheory NumberField Module

private def basisBlockMatrix {𝔽 n : Type} [Field 𝔽] [Algebra ℚ 𝔽] (b : Basis n ℚ 𝔽) (ι : Type)
    [DecidableEq ι] :
    Matrix ι (ι × n) 𝔽 :=
  Matrix.of fun i p => if i = p.1 then b p.2 else 0

private theorem expand_rational_matrix_eq_blockDiag {𝔽 n ι κ : Type} [Field 𝔽] [Algebra ℚ 𝔽] [Fintype n]
    [DecidableEq n]
    (b : Basis n ℚ 𝔽) (t : Matrix κ ι ℚ) :
    restrictScalarsMatrix b (t.map (algebraMap ℚ 𝔽)) = Matrix.blockDiagonal fun _ : n => t :=
  ScalarExtension.restrict_matrix_algebra_map b t

private theorem comap_blockDiagonal_stack {M : FiniteRankModel.{0} ℚ} {ι κ J : Type} [Fintype ι] [Fintype κ]
    [Fintype J] [DecidableEq J]
    (t : Matrix κ ι ℚ) (B : M.Sub κ) :
    (SubmoduleModel.Sub.stack fun _ : J => B).comap2 (Matrix.blockDiagonal fun _ : J => t) = SubmoduleModel.Sub.stack fun _ : J =>
        B.comap2 t :=
  SubmoduleModel.Sub.ext fun x => by simp only [SubmoduleModel.Sub.mem_comap2, SubmoduleModel.Sub.mem_pi2, ScalarExtension.arithmeticAction_blockDiagonal]

namespace EquivariantScalarExtension
variable {A : ArithmeticModel} {𝔽 : Type} [Field 𝔽] [NumberField 𝔽] {ω : Basis (Fin (finrank ℚ 𝔽)) ℤ (𝓞 𝔽)}
  (E : EquivariantScalarExtension A.toEquivariantModel 𝔽 ω)

private theorem card_fin_finrank_pos : (0 : ℝ) < Fintype.card (Fin (finrank ℚ 𝔽)) := by
  rw [Fintype.card_fin]; exact_mod_cast Module.finrank_pos

private theorem embed_le_embed_iff {ι : Type} [Fintype ι] {S T : E.B.M.Sub ι} : E.st.e ι S ≤ E.st.e ι T ↔
    S ≤ T := by
  refine ⟨fun h => ?_, fun h => OrderHomClass.mono (E.st.e ι) h⟩
  have h1 : E.st.e ι (S ⊓ T) = E.st.e ι S := by rw [map_inf, inf_eq_left.2 h]
  have h2 : FiniteRankModel.size2 (S ⊓ T) = FiniteRankModel.size2 S := by
    have h3 := congrArg FiniteRankModel.size2 h1
    rw [E.st.size2, E.st.size2] at h3
    exact mul_left_cancel₀ card_fin_finrank_pos.ne' h3
  exact inf_eq_left.1 (inf_le_left.eq_of_not_lt fun hlt => (FiniteRankModel.dim_strictMono hlt).ne h2)

private theorem embed_injective2 {ι : Type} [Fintype ι] : Function.Injective (E.st.e ι) := fun _ _ h =>
  le_antisymm (E.embed_le_embed_iff.1 h.le) (E.embed_le_embed_iff.1 h.ge)

private theorem ext_bot {ι : Type} [Fintype ι] : E.ext ι ⊥ = ⊥ :=
  E.embed_injective2 (by rw [map_bot (E.st.e ι), E.st_ext]; exact SubmoduleModel.Sub.pi_bot)

private theorem ext_inf {ι : Type} [Fintype ι] (U V : A.M.Sub ι) : E.ext ι (U ⊓ V) =
    E.ext ι U ⊓ E.ext ι V :=
  E.embed_injective2 (by rw [map_inf (E.st.e ι), E.st_ext, E.st_ext, E.st_ext]; exact SubmoduleModel.Sub.pi_inf
                               (fun _ => U) fun _ => V)

private theorem ext_sup {ι : Type} [Fintype ι] (U V : A.M.Sub ι) : E.ext ι (U ⊔ V) =
    E.ext ι U ⊔ E.ext ι V :=
  E.embed_injective2 (by rw [map_sup (E.st.e ι), E.st_ext, E.st_ext, E.st_ext]; exact SubmoduleModel.Sub.pi_sup
                               (fun _ => U) fun _ => V)

private theorem ext_map {ι κ : Type} [Fintype ι] [Fintype κ] (t : Matrix κ ι ℚ) (U : A.M.Sub ι) :
    E.ext κ (U.map t) = (E.ext ι U).map (t.map (algebraMap ℚ 𝔽)) :=
  E.embed_injective2 (by rw [E.st.map, E.st_ext, E.st_ext, expand_rational_matrix_eq_blockDiag, ScalarExtension.map_stack_block_diagonal])

private theorem ext_comap {ι κ : Type} [Fintype ι] [Fintype κ] (t : Matrix κ ι ℚ) (U : A.M.Sub κ) :
    E.ext ι (U.comap2 t) = (E.ext κ U).comap2 (t.map (algebraMap ℚ 𝔽)) :=
  E.embed_injective2 (by rw [E.st.comap, E.st_ext, E.st_ext, expand_rational_matrix_eq_blockDiag, comap_blockDiagonal_stack])

private theorem dim_ext {ι : Type} [Fintype ι] (U : A.M.Sub ι) : FiniteRankModel.size2 (E.ext ι U) =
    FiniteRankModel.size2 U := by
  have h := E.st.size2 (E.ext ι U)
  rw [E.st_ext, FiniteRankModel.dim_prod, Finset.sum_const, Finset.card_univ, nsmul_eq_mul] at h
  exact (mul_left_cancel₀ card_fin_finrank_pos.ne' h).symm

private theorem dist_ext {ι : Type} [Fintype ι] (U V : A.M.Sub ι) :
    ValuedLattice.dist2 (E.ext ι U) (E.ext ι V) = ValuedLattice.dist2 U V := by
  rw [ValuedLattice.dist2, ValuedLattice.dist2, ← E.ext_sup, ← E.ext_inf, FiniteRankModel.val_eq_dim, FiniteRankModel.val_eq_dim,
      FiniteRankModel.val_eq_dim,
    FiniteRankModel.val_eq_dim, E.dim_ext, E.dim_ext]

private theorem map_smul_one_le {ι : Type} [Fintype ι] [DecidableEq ι] (c : 𝔽) (S : E.B.M.Sub ι) :
    S.map (c • (1 : Matrix ι ι 𝔽)) ≤ S := by
  rintro _ ⟨x, hx, rfl⟩
  rw [arithmeticAction_smul_apply, arithmeticAction_one_apply]
  exact S.1.smul_mem c hx

private theorem sum_repr_one_mul_repr_mul_basis {n : Type} [Fintype n] [DecidableEq n] (b : Basis n ℚ 𝔽)
    (j k : n) :
    ∑ m, b.repr 1 m * b.repr (b j * b m) k = if j = k then 1 else 0 := by
  have h : ∑ m, b.repr 1 m • (b j * b m) = b j := by
    simp_rw [← mul_smul_comm, ← Finset.mul_sum, b.sum_repr, mul_one]
  have h2 := congrArg (fun y => b.repr y k) h
  simp only [map_sum, map_smul, Finsupp.coe_finsetSum, Finset.sum_apply, Finsupp.smul_apply,
      smul_eq_mul,
    b.repr_self, Finsupp.single_apply] at h2
  exact h2

private theorem map_injMatrix_ext_embed {ι : Type} [Fintype ι] [DecidableEq ι] (S : E.B.M.Sub ι) :
    (E.ext _ (E.st.e ι S)).map (basisBlockMatrix E.b ι) = S := by
  refine E.embed_injective2 ?_
  rw [E.st.map, E.st_ext]
  refine le_antisymm ?_ fun x hx => ?_
  · rintro _ ⟨v, hv, rfl⟩
    have key : AuxiliaryTheory.act2 A.M.W (restrictScalarsMatrix E.b (basisBlockMatrix E.b ι)) v =
        ∑ m, AuxiliaryTheory.act2 A.M.W (restrictScalarsMatrix E.b (E.b m • (1 : Matrix ι ι 𝔽))) fun p => v (p, m) := by
      funext ⟨i, k⟩
      simp only [arithmeticAction_apply, Finset.sum_apply, restrictScalarsMatrix, basisBlockMatrix, Matrix.of_apply, Matrix.smul_apply,
        Matrix.one_apply, Algebra.leftMulMatrix_eq_repr_mul, Fintype.sum_prod_type]
      simp only [smul_eq_mul, mul_ite, mul_one, mul_zero, ite_mul, zero_mul, map_zero,
          Finsupp.coe_zero, Pi.zero_apply,
        zero_smul, apply_ite (fun y : 𝔽 => E.b.repr y k), ite_smul, Finset.sum_ite_irrel,
            Finset.sum_const_zero,
        Finset.sum_ite_eq, Finset.mem_univ, ite_true]
      rw [Finset.sum_comm]
      exact Finset.sum_congr rfl fun _ _ => Finset.sum_congr rfl fun _ _ => by rw [mul_comm]
    rw [key]
    refine (E.st.e ι S).1.sum_mem fun m _ => ?_
    have hle : (E.st.e ι S).map (restrictScalarsMatrix E.b (E.b m • (1 : Matrix ι ι 𝔽))) ≤ E.st.e ι S := by
      rw [← E.st.map]; exact OrderHomClass.mono _ (E.map_smul_one_le _ S)
    exact hle ⟨_, SubmoduleModel.Sub.mem_pi2.1 hv m, rfl⟩
  · refine ⟨fun q => E.b.repr 1 q.2 • x q.1, SubmoduleModel.Sub.mem_pi2.2 fun m =>
        (E.st.e ι S).1.smul_mem (E.b.repr 1 m) hx, ?_⟩
    funext ⟨i, k⟩
    simp only [arithmeticAction_apply, restrictScalarsMatrix, basisBlockMatrix, Matrix.of_apply, Algebra.leftMulMatrix_eq_repr_mul,
        Fintype.sum_prod_type]
    simp only [ite_mul, zero_mul, map_zero, Finsupp.coe_zero, Pi.zero_apply, zero_smul,
      apply_ite (fun y : 𝔽 => E.b.repr y k), ite_smul, Finset.sum_ite_irrel, Finset.sum_const_zero,
          Finset.sum_ite_eq,
      Finset.mem_univ, ite_true, smul_smul, ← Finset.sum_smul]
    simp only [mul_comm _ (E.b.repr 1 _), sum_repr_one_mul_repr_mul_basis, ite_smul, one_smul, zero_smul,
        Finset.sum_ite_eq',
      Finset.mem_univ, ite_true]

private theorem generated_embed {ι : Type} [Fintype ι] {S : E.B.M.Sub ι} (h : SubmoduleModel.Generated E.B.basicSubs ι S) :
    SubmoduleModel.Generated A.basicSubs (ι × Fin (finrank ℚ 𝔽)) (E.st.e ι S) := by
  induction h with
  | gen hU =>
    obtain ⟨x, a, hx, rfl⟩ := hU
    rw [E.step, E.st_ext]
    exact SubmoduleModel.Generated.stack fun _ => SubmoduleModel.Generated.gen ⟨x, a, hx, rfl⟩
  | bot => rw [map_bot]; exact SubmoduleModel.Generated.bot _
  | inf _ _ a b => rw [map_inf]; exact a.inf b
  | sup _ _ a b => rw [map_sup]; exact a.sup b
  | map t _ a => rw [E.st.map]; exact a.map _
  | comap t _ a => rw [E.st.comap]; exact a.comap _

private theorem generated_ext {ι : Type} [Fintype ι] {U : A.M.Sub ι} (h : SubmoduleModel.Generated A.basicSubs ι U) :
    SubmoduleModel.Generated E.B.basicSubs ι (E.ext ι U) := by
  induction h with
  | gen hU =>
    obtain ⟨x, a, hx, rfl⟩ := hU
    rw [← E.step]
    exact SubmoduleModel.Generated.gen ⟨x, a, hx, rfl⟩
  | bot => rw [E.ext_bot]; exact SubmoduleModel.Generated.bot _
  | inf _ _ a b => rw [E.ext_inf]; exact a.inf b
  | sup _ _ a b => rw [E.ext_sup]; exact a.sup b
  | map t _ a => rw [E.ext_map]; exact a.map _
  | comap t _ a => rw [E.ext_comap]; exact a.comap _

private theorem exists_generated_dist_lt {ι : Type} [Fintype ι] (S : E.B.M.Sub ι) (ε : ℝ) (hε : 0 < ε) :
    ∃ S', SubmoduleModel.Generated E.B.basicSubs ι S' ∧ ValuedLattice.dist2 S S' < ε := by
  classical
  obtain ⟨Y, hY, hd⟩ := A.dense _ (E.st.e ι S) ε hε
  refine ⟨(E.ext _ Y).map (basisBlockMatrix E.b ι), (E.generated_ext hY).map _, ?_⟩
  calc ValuedLattice.dist2 S ((E.ext _ Y).map (basisBlockMatrix E.b ι))
      = ValuedLattice.dist2 ((E.ext _ (E.st.e ι S)).map (basisBlockMatrix E.b ι))
          ((E.ext _ Y).map (basisBlockMatrix E.b ι)) := by
        rw [E.map_injMatrix_ext_embed]
    _ ≤ ValuedLattice.dist2 (E.ext _ (E.st.e ι S)) (E.ext _ Y) := FiniteRankModel.dist_map_le2 _ _ _
    _ = ValuedLattice.dist2 (E.st.e ι S) Y := E.dist_ext _ _
    _ < ε := hd

end EquivariantScalarExtension

theorem generated_extension_and_density : GeneratedExtensionAndDensity := fun _ _ _ _ _ E =>
  ⟨fun _ _ _ h => E.generated_embed h, fun _ _ _ h => E.generated_ext h, fun _ _ S ε hε =>
      E.exists_generated_dist_lt S ε hε⟩

end ArithmeticCore.NumberFields

end

namespace ArithmeticCore.NumberFields
open NumberField Module NumberField.mixedEmbedding HeightElimination
open scoped nonZeroDivisors

variable {𝔽 : Type} [Field 𝔽] [NumberField 𝔽]

private lemma minkowskiBound_eq_absNorm_mul (I : (FractionalIdeal (𝓞 𝔽)⁰ 𝔽)ˣ) :
    minkowskiBound 𝔽 I = ENNReal.ofReal (FractionalIdeal.absNorm (I : FractionalIdeal (𝓞 𝔽)⁰ 𝔽)) *
      minkowskiBound 𝔽 1 := by
  rw [minkowskiBound, minkowskiBound, volume_fundamentalDomain_fractionalIdealLatticeBasis,
    volume_fundamentalDomain_fractionalIdealLatticeBasis]
  simp only [Units.val_one, map_one, Rat.cast_one, ENNReal.ofReal_one, one_mul, mul_assoc]

private noncomputable def minkowskiHouseConstant (𝔽 : Type) [Field 𝔽] [NumberField 𝔽] : ℝ :=
  (minkowskiBound 𝔽 1).toReal + 1

private lemma one_le_minkowskiHouseConstant : 1 ≤ minkowskiHouseConstant 𝔽 := by
  unfold minkowskiHouseConstant
  linarith [ENNReal.toReal_nonneg (a := minkowskiBound 𝔽 1)]

private lemma one_le_abs_norm_of_ne_zero {x : 𝓞 𝔽} (hx : x ≠ 0) :
    (1 : ℝ) ≤ |((Algebra.norm ℤ x : ℤ) : ℝ)| := by
  have h : Algebra.norm ℤ x ≠ 0 := (Algebra.norm_ne_zero_iff).2 hx
  have : (1 : ℤ) ≤ |Algebra.norm ℤ x| := Int.one_le_abs h
  exact_mod_cast this

private lemma exists_multiple_house_le_norm_bound {x : 𝓞 𝔽} (hx : x ≠ 0) :
    ∃ y : 𝓞 𝔽, y ≠ 0 ∧ x ∣ y ∧
      house (y : 𝔽) ≤ (minkowskiHouseConstant 𝔽 * |((Algebra.norm ℤ x : ℤ) : ℝ)|) ^ ((finrank ℚ 𝔽 :
          ℝ)⁻¹) := by
  classical
  set N : ℝ := |((Algebra.norm ℤ x : ℤ) : ℝ)| with hNSpec
  have hN : 1 ≤ N := one_le_abs_norm_of_ne_zero hx
  set M := minkowskiHouseConstant 𝔽
  have hM : 1 ≤ M := one_le_minkowskiHouseConstant
  have hd : (0 : ℝ) < finrank ℚ 𝔽 := by exact_mod_cast Module.finrank_pos
  set t : ℝ := (M * N) ^ ((finrank ℚ 𝔽 : ℝ)⁻¹) with htDef2
  have hTNonneg : 0 ≤ t := Real.rpow_nonneg (by positivity) _
  have htd : t ^ finrank ℚ 𝔽 = M * N := by
    rw [htDef2, ← Real.rpow_natCast, ← Real.rpow_mul (by positivity), inv_mul_cancel₀ hd.ne',
        Real.rpow_one]
  have hx' : ((x : 𝔽)) ≠ 0 := by exact_mod_cast hx
  let I : (FractionalIdeal (𝓞 𝔽)⁰ 𝔽)ˣ :=
    Units.mk0 (FractionalIdeal.spanSingleton _ (x : 𝔽))
        (by rw [Ne, FractionalIdeal.spanSingleton_eq_zero_iff]; exact hx')
  have habs : ((FractionalIdeal.absNorm (I : FractionalIdeal (𝓞 𝔽)⁰ 𝔽) : ℚ) : ℝ) = N := by
    rw [Units.val_mk0, FractionalIdeal.absNorm_span_singleton, ← Algebra.coe_norm_int, hNSpec]
    push_cast
    rfl
  have hvol : minkowskiBound 𝔽 I < MeasureTheory.volume (convexBodyLT 𝔽 fun _ => t.toNNReal) := by
    rw [minkowskiBound_eq_absNorm_mul, convexBodyLT_volume, habs, Finset.prod_pow_eq_pow_sum,
      InfinitePlace.sum_mult_eq, ← Real.toNNReal_pow hTNonneg, htd]
    have hB : minkowskiBound 𝔽 1 ≠ ⊤ := (minkowskiBound_lt_top 𝔽 1).ne
    calc ENNReal.ofReal N * minkowskiBound 𝔽 1 =
          ENNReal.ofReal (N * (minkowskiBound 𝔽 1).toReal) := by
          rw [ENNReal.ofReal_mul (by positivity), ENNReal.ofReal_toReal hB]
      _ < ENNReal.ofReal (M * N) := by
          rw [ENNReal.ofReal_lt_ofReal_iff (by positivity)]
          have : M = (minkowskiBound 𝔽 1).toReal + 1 := rfl
          rw [this]
          nlinarith
      _ = 1 * ((M * N).toNNReal : ENNReal) := by rw [one_mul]; rfl
      _ ≤ (convexBodyLTFactor 𝔽 : ENNReal) * ((M * N).toNNReal : ENNReal) := by
          gcongr
          exact_mod_cast one_le_convexBodyLTFactor 𝔽
  obtain ⟨y, hyI, hy0, hyw⟩ := exists_ne_zero_mem_ideal_lt 𝔽 I hvol
  rw [Units.val_mk0, FractionalIdeal.mem_spanSingleton] at hyI
  obtain ⟨z, rfl⟩ := hyI
  have hzx : ((z * x : 𝓞 𝔽) : 𝔽) = z • (x : 𝔽) := by
    rw [Algebra.smul_def]; rfl
  refine ⟨z * x, ?_, dvd_mul_left x z, ?_⟩
  · intro h
    apply hy0
    rw [← hzx, h]
    rfl
  · rw [hzx, house, canonicalEmbedding.norm_le_iff]
    intro φ
    have := hyw (InfinitePlace.mk φ)
    rw [InfinitePlace.apply, Real.coe_toNNReal _ hTNonneg] at this
    exact this.le

private lemma log_additive_pow (χ : 𝓞 𝔽 → ℝ) (hmul : ∀ a b, a ≠ 0 → b ≠ 0 → χ (a * b) = χ a + χ b)
    {a : 𝓞 𝔽} (ha : a ≠ 0) : ∀ k : ℕ, χ (a ^ k) = k * χ a
  | 0 => by
      have h := hmul 1 1 one_ne_zero one_ne_zero
      rw [one_mul] at h
      simp only [pow_zero, Nat.cast_zero, zero_mul]
      linarith
  | k + 1 => by
      rw [pow_succ, hmul _ _ (pow_ne_zero k ha) ha, log_additive_pow χ hmul ha k]
      push_cast
      ring

private lemma integer_log_height_eq_log {q : ℤ} (hq : (1 : ℝ) ≤ |(q : ℝ)|) : integerLogHeight q = Real.log |(q : ℝ)| := by
  rw [integerLogHeight, max_eq_right hq]

private lemma log_additive_le_mul_logNorm (χ : 𝓞 𝔽 → ℝ) (c C : ℝ) (hc : 0 ≤ c)
    (hmul : ∀ a b, a ≠ 0 → b ≠ 0 → χ (a * b) = χ a + χ b)
    (hBounded3 : ∀ a, a ≠ 0 → 0 ≤ χ a ∧ χ a ≤ c * logHouse a + C) {a : 𝓞 𝔽} (ha : a ≠ 0) :
    χ a ≤ c * logNorm2 a := by
  set d : ℝ := (finrank ℚ 𝔽 : ℝ)
  have hd : 0 < d := Nat.cast_pos.2 Module.finrank_pos
  set N : ℝ := |((Algebra.norm ℤ a : ℤ) : ℝ)|
  have hN : 1 ≤ N := one_le_abs_norm_of_ne_zero ha
  set M := minkowskiHouseConstant 𝔽
  have hM : 1 ≤ M := one_le_minkowskiHouseConstant
  have hLogNorm : logNorm2 a = Real.log N / d := by
    rw [logNorm2, integer_log_height_eq_log hN]
  set K : ℝ := c * Real.log M / d + C
  have key : ∀ k : ℕ, (k : ℝ) * (χ a - c * (Real.log N / d)) ≤ K := by
    intro k
    obtain ⟨y, hy0, ⟨z, hz⟩, hy⟩ := exists_multiple_house_le_norm_bound (pow_ne_zero k ha)
    have hZNeZero : z ≠ 0 := by rintro rfl; exact hy0 (by rw [hz, mul_zero])
    have h1 : (k : ℝ) * χ a ≤ χ y := by
      rw [hz, hmul _ _ (pow_ne_zero k ha) hZNeZero, log_additive_pow χ hmul ha k]
      linarith [(hBounded3 z hZNeZero).1]
    have hNormPow : |((Algebra.norm ℤ (a ^ k) : ℤ) : ℝ)| = N ^ k := by
      rw [map_pow]; push_cast; rw [abs_pow]
    rw [hNormPow] at hy
    have hMN : 0 < M * N ^ k := by positivity
    have hOneLeRpow : 1 ≤ (M * N ^ k) ^ d⁻¹ :=
      Real.one_le_rpow (one_le_mul_of_one_le_of_one_le hM (one_le_pow₀ hN)) (inv_nonneg.2 hd.le)
    have h2 : logHouse y ≤ (Real.log M + k * Real.log N) / d := by
      rw [logHouse]
      calc Real.log (max 1 (house (y : 𝔽))) ≤ Real.log ((M * N ^ k) ^ d⁻¹) :=
            Real.log_le_log (by positivity) (max_le hOneLeRpow hy)
        _ = (Real.log M + k * Real.log N) / d := by
            rw [Real.log_rpow hMN, Real.log_mul (by positivity) (by positivity), Real.log_pow]
            field_simp
    have h3 := (hBounded3 y hy0).2
    have h4 : c * logHouse y ≤ c * ((Real.log M + k * Real.log N) / d) := mul_le_mul_of_nonneg_left h2 hc
    have : c * ((Real.log M + k * Real.log N) / d) =
        c * Real.log M / d + k * (c * (Real.log N / d)) := by
      field_simp
    nlinarith
  rw [hLogNorm]
  by_contra hlt
  push Not at hlt
  set ε := χ a - c * (Real.log N / d)
  have hε : 0 < ε := by simp only [ε]; linarith
  obtain ⟨k, hk⟩ := exists_nat_gt (K / ε)
  have := key k
  rw [div_lt_iff₀ hε] at hk
  linarith

theorem log_norm_characterization : LogNormCharacterization := by
  intro 𝔽 _ _ χ c C hc hmul hBounded3 hint a ha
  set n : ℤ := Algebra.norm ℤ a with hn
  have hNNeZero : n ≠ 0 := (Algebra.norm_ne_zero_iff).2 ha
  have hN : (1 : ℝ) ≤ |(n : ℝ)| := one_le_abs_norm_of_ne_zero ha
  set d : ℕ := finrank ℚ 𝔽 with hd
  have hDPos : 0 < d := Module.finrank_pos
  obtain ⟨b, hb⟩ : a ∣ (n : 𝓞 𝔽) := by
    have := Algebra.dvd_algebraMap_intNorm_self ℤ (𝓞 𝔽) a
    rwa [Algebra.intNorm_eq_norm, algebraMap_int_eq, eq_intCast] at this
  have hBNeZero : b ≠ 0 := by
    rintro rfl
    rw [mul_zero, Int.cast_eq_zero] at hb
    exact hNNeZero hb
  have hnb : Algebra.norm ℤ b = n ^ (d - 1) := by
    have h := congrArg (Algebra.norm ℤ) hb
    rw [map_mul, ← hn, ← eq_intCast (algebraMap ℤ (𝓞 𝔽)), Algebra.norm_algebraMap,
        RingOfIntegers.rank] at h
    have hd' : d = (d - 1) + 1 := (Nat.succ_pred_eq_of_pos hDPos).symm
    rw [← hd, hd', pow_succ'] at h
    exact (mul_left_cancel₀ hNNeZero h).symm
  have hsum : χ a + χ b = c * Real.log |(n : ℝ)| := by
    rw [← hmul a b ha hBNeZero, ← hb, hint n hNNeZero, integer_log_height_eq_log hN]
  have hLogB := log_additive_le_mul_logNorm χ c C hc hmul hBounded3 hBNeZero
  have hLogA := log_additive_le_mul_logNorm χ c C hc hmul hBounded3 ha
  have hlb : logNorm2 b = (((d - 1 : ℕ) : ℝ) * Real.log |(n : ℝ)|) / d := by
    rw [logNorm2, hnb, integer_log_height_eq_log (by push_cast; rw [abs_pow]; exact one_le_pow₀ hN)]
    push_cast
    rw [abs_pow, Real.log_pow]
  have hla : logNorm2 a = Real.log |(n : ℝ)| / d := by
    rw [logNorm2, ← hn, integer_log_height_eq_log hN]
  rw [hlb] at hLogB
  rw [hla] at hLogA ⊢
  have hdR : (0 : ℝ) < d := by exact_mod_cast hDPos
  have hcast : (((d - 1 : ℕ) : ℝ)) = d - 1 := by
    rw [Nat.cast_sub (by omega)]; push_cast; ring
  rw [hcast] at hLogB
  have e1 : c * ((((d : ℝ) - 1) * Real.log |(n : ℝ)|) / d) =
      c * Real.log |(n : ℝ)| - c * (Real.log |(n : ℝ)| / d) := by
    field_simp
  apply le_antisymm hLogA
  linarith

end ArithmeticCore.NumberFields
