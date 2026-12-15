/- Reading edition
Constructs a derivation sending the curve parameter to one and bounds the degrees needed
to represent multivariate polynomial evaluations in compatible coordinates.
-/

module
public import P.Consequences.T.TriangularDerivativesAndPointSelection

@[expose] public section

noncomputable section
namespace ArithmeticResults.Curves2.CurveDegreeCompatibility
open NumberField Module Polynomial ArithmeticCore.V ArithmeticCore.V.Vojta StatementData ArithmeticResults.RelativeHeightBounds

open IntermediateField in
theorem exists_derivation_apply_param_eq_one {F K : Type} [Field F] [NumberField F] [Field K] [Algebra F K]
    {P₀ : F[X][X]} {t y : K} (h : importedIsModel P₀ t y) : ∃ D : Derivation F K K, D t = 1 := by
  classical
  have : CharZero K := charZero_of_injective_algebraMap (algebraMap F K).injective
  have hfin : FiniteDimensional F⟮t⟯ K :=
    Module.finite_of_finrank_pos (h.natDegree_eq ▸ h.natDegree_pos)
  set x : Unit → K := fun _ => t with hxDef
  have hx : AlgebraicIndependent F x := algebraicIndependent_unique_type_iff.mpr h.transcendental
  let hSigmaNonneg : MvPolynomial Unit F →ₐ[F] TrivSqZeroExt K K :=
    MvPolynomial.aeval fun _ => TrivSqZeroExt.inl t + TrivSqZeroExt.inr 1
  have h0 : (TrivSqZeroExt.fstHom F K K).comp hSigmaNonneg = MvPolynomial.aeval x :=
    MvPolynomial.algHom_ext fun i => by
      change (hSigmaNonneg (MvPolynomial.X i)).fst = MvPolynomial.aeval x (MvPolynomial.X i)
      simp only [hSigmaNonneg, MvPolynomial.aeval_X, TrivSqZeroExt.fst_add, TrivSqZeroExt.fst_inl,
        TrivSqZeroExt.fst_inr, add_zero, hxDef]
  have hZero10 : ∀ p, (hSigmaNonneg p).fst = MvPolynomial.aeval x p := fun p => by
    rw [← h0]; rfl
  have hunit : ∀ q : nonZeroDivisors (MvPolynomial Unit F), IsUnit (hSigmaNonneg q) := by
    intro q
    rw [TrivSqZeroExt.isUnit_iff_isUnit_fst, hZero10, isUnit_iff_ne_zero]
    intro hq
    exact nonZeroDivisors.coe_ne_zero q (hx (by rw [hq, map_zero]))
  let σ1 : FractionRing (MvPolynomial Unit F) →+* TrivSqZeroExt K K :=
    IsLocalization.lift (M := nonZeroDivisors (MvPolynomial Unit F)) (g := hSigmaNonneg.toRingHom) hunit
  have hσ1 : ∀ p, σ1 (algebraMap (MvPolynomial Unit F) (FractionRing (MvPolynomial Unit F)) p) = hSigmaNonneg
      p :=
    fun p => IsLocalization.lift_eq _ _
  let e : FractionRing (MvPolynomial Unit F) ≃+* IntermediateField.adjoin F (Set.range x) :=
    hx.aevalEquivField.toRingEquiv
  have he : ∀ p, (e (algebraMap (MvPolynomial Unit F) (FractionRing (MvPolynomial Unit F)) p) : K) =
      MvPolynomial.aeval x p := hx.aevalEquivField_algebraMap_apply_coe
  let L := IntermediateField.adjoin F (Set.range x)
  let sigmaDual : L →+* TrivSqZeroExt K K := σ1.comp e.symm.toRingHom
  have hfst : ∀ l : L, (sigmaDual l).fst = l := by
    intro l
    obtain ⟨a, rfl⟩ := e.surjective l
    have key : (TrivSqZeroExt.fstHom F K K).toRingHom.comp σ1 = L.val.toRingHom.comp e.toRingHom :=
        by
      refine IsLocalization.ringHom_ext (nonZeroDivisors (MvPolynomial Unit F))
          (RingHom.ext fun p => ?_)
      change (σ1 (algebraMap _ _ p)).fst = ((e (algebraMap _ _ p) : L) : K)
      rw [hσ1, hZero10, he]
    change (σ1 (e.symm (e a))).fst = ((e a : L) : K)
    rw [RingEquiv.symm_apply_apply]
    exact RingHom.congr_fun key a
  have hVal2 : ∀ (p : MvPolynomial Unit F) (z : K) (hz : z ∈ L), MvPolynomial.aeval x p = z →
      sigmaDual ⟨z, hz⟩ = hSigmaNonneg p := by
    intro p z hz hpz
    have : e.symm ⟨z, hz⟩ = algebraMap (MvPolynomial Unit F) (FractionRing (MvPolynomial Unit F)) p
        := by
      rw [RingEquiv.symm_apply_eq]
      exact Subtype.ext ((he p).trans hpz).symm
    change σ1 (e.symm _) = _
    rw [this, hσ1]
  have hLogRatio : L = F⟮t⟯ := by
    change IntermediateField.adjoin F (Set.range x) = IntermediateField.adjoin F {t}
    rw [hxDef, Set.range_const]
  have : FiniteDimensional L K := by rw [hLogRatio]; exact hfin
  have : Algebra.IsAlgebraic L K := Algebra.IsAlgebraic.of_finite L K
  have : Algebra.IsSeparable L K := Algebra.IsAlgebraic.isSeparable_of_perfectField
  have : Algebra.FormallyEtale L K := Algebra.FormallyEtale.of_isSeparable L K
  let : Algebra L (TrivSqZeroExt K K) := sigmaDual.toAlgebra
  let π : TrivSqZeroExt K K →ₐ[L] K :=
    { (TrivSqZeroExt.fstHom F K K).toRingHom with commutes' := fun l => hfst l }
  have hπ : Function.Surjective π := fun z => ⟨TrivSqZeroExt.inl z, rfl⟩
  have hKerNilpotent : IsNilpotent (RingHom.ker π) := by
    refine ⟨2, ?_⟩
    rw [pow_two, Ideal.zero_eq_bot, eq_bot_iff, Ideal.mul_le]
    intro a ha b hb
    rw [RingHom.mem_ker] at ha hb
    change a.fst = 0 at ha
    change b.fst = 0 at hb
    rw [Ideal.mem_bot]
    ext <;> simp [ha, hb]
  let σ : K →ₐ[L] TrivSqZeroExt K K :=
    Algebra.FormallySmooth.liftOfSurjective (AlgHom.id L K) π hπ hKerNilpotent
  have hσ : ∀ z, (σ z).fst = z := fun z => Algebra.FormallySmooth.liftOfSurjective_apply _ π hπ
      hKerNilpotent z
  have hLAux5 : ∀ (z : K) (hz : z ∈ L), σ z = sigmaDual ⟨z, hz⟩ := fun z hz => σ.commutes ⟨z, hz⟩
  have hconst : ∀ c : F, σ (algebraMap F K c) = TrivSqZeroExt.inl (algebraMap F K c) := by
    intro c
    have hcLarge : algebraMap F K c ∈ L := L.algebraMap_mem c
    rw [hLAux5 _ hcLarge, hVal2 (MvPolynomial.C c) _ hcLarge (MvPolynomial.aeval_C _ _)]
    simp only [hSigmaNonneg, MvPolynomial.aeval_C]
    rfl
  let f : K →ₗ[F] K :=
    { toFun := fun z => (σ z).snd
      map_add' := fun a b => by simp
      map_smul' := fun c z => by
        rw [Algebra.smul_def, map_mul, hconst, RingHom.id_apply, Algebra.smul_def]
        simp [TrivSqZeroExt.snd_mul, smul_eq_mul] }
  refine ⟨Derivation.mk' f fun a b => ?_, ?_⟩
  · simp [f, TrivSqZeroExt.snd_mul, hσ, smul_eq_mul]
    ring
  · have hxL : t ∈ L := IntermediateField.subset_adjoin _ _ ⟨(), rfl⟩
    change (σ t).snd = 1
    rw [hLAux5 t hxL, hVal2 (MvPolynomial.X ()) t hxL (MvPolynomial.aeval_X _ _)]
    simp only [hSigmaNonneg, MvPolynomial.aeval_X, TrivSqZeroExt.snd_add, TrivSqZeroExt.snd_inl,
      TrivSqZeroExt.snd_inr, zero_add]


private def BidegreeLe {F : Type} [Field F] (A : F[X][X]) (a b : ℕ) : Prop :=
  A.natDegree ≤ b ∧ ∀ i, (A.coeff i).natDegree ≤ a

private theorem BidegreeLe.mono {F : Type} [Field F] {A : F[X][X]} {a b a' b' : ℕ}
    (h : BidegreeLe A a b)
    (ha : a ≤ a') (hb : b ≤ b') : BidegreeLe A a' b' :=
  ⟨h.1.trans hb, fun i => (h.2 i).trans ha⟩

private theorem BidegreeLe.mul {F : Type} [Field F] {A B : F[X][X]} {a b a' b' : ℕ}
    (hA : BidegreeLe A a b)
    (hB : BidegreeLe B a' b') : BidegreeLe (A * B) (a + a') (b + b') := by
  refine ⟨natDegree_mul_le.trans (add_le_add hA.1 hB.1), fun k => ?_⟩
  rw [coeff_mul]
  exact natDegree_sum_le_of_forall_le _ _ fun x _ => natDegree_mul_le.trans
      (add_le_add (hA.2 _) (hB.2 _))

private theorem BidegreeLe.one2 {F : Type} [Field F] : BidegreeLe (1 : F[X][X]) 0 0 :=
  ⟨by simp, fun i => by rw [coeff_one]; split_ifs <;> simp⟩

private theorem BidegreeLe.const {F : Type} [Field F] (b : F[X]) : BidegreeLe (Polynomial.C b)
    b.natDegree 0 :=
  ⟨by simp, fun i => by rw [coeff_C]; split_ifs <;> simp⟩

private theorem BidegreeLe.pow {F : Type} [Field F] {A : F[X][X]} {a b : ℕ} (h : BidegreeLe A a b)
    (n : ℕ) :
    BidegreeLe (A ^ n) (n * a) (n * b) := by
  induction n with
  | zero => simpa using BidegreeLe.one2
  | succ n ih =>
    rw [pow_succ]
    have := ih.mul h
    rwa [show (n + 1) * a = n * a + a by ring, show (n + 1) * b = n * b + b by ring]

private theorem BidegreeLe.prod9 {F ι : Type} [Field F] (s : Finset ι) (A : ι → F[X][X]) (a b : ℕ)
    (h : ∀ i ∈ s, BidegreeLe (A i) a b) : BidegreeLe (∏ i ∈ s, A i) (s.card * a) (s.card * b) := by
  classical
  induction s using Finset.induction_on with
  | empty => simpa using BidegreeLe.one2
  | insert j s hj ih =>
    rw [Finset.prod_insert hj, Finset.card_insert_of_notMem hj]
    have := (h j (Finset.mem_insert_self _ _)).mul
        (ih fun i hi => h i (Finset.mem_insert_of_mem hi))
    rwa [show (s.card + 1) * a = a + s.card * a by ring, show (s.card + 1) * b = b + s.card * b by
        ring]

private theorem BidegreeLe.sum2 {F ι : Type} [Field F] (s : Finset ι) (A : ι → F[X][X]) {a b : ℕ}
    (h : ∀ i ∈ s, BidegreeLe (A i) a b) : BidegreeLe (∑ i ∈ s, A i) a b :=
  ⟨natDegree_sum_le_of_forall_le _ _ fun i hi => (h i hi).1, fun k => by
    rw [finsetSum_coeff]
    exact natDegree_sum_le_of_forall_le _ _ fun i hi => (h i hi).2 k⟩

private theorem exists_common_coeff_height_bound {F : Type} [Field F] [NumberField F] (A : F[X][X]) (B : F[X])
    (H₀ : ℝ) :
    ∃ H' ≥ H₀, (∀ i j, ht ((A.coeff i).coeff j) ≤ H') ∧ ∀ j, ht (B.coeff j) ≤ H' := by
  classical
  set S₁ := ∑ i ∈ A.support, ∑ j ∈ (A.coeff i).support, |ht ((A.coeff i).coeff j)|
  set S₂ := ∑ j ∈ B.support, |ht (B.coeff j)|
  have h1 : 0 ≤ S₁ := Finset.sum_nonneg fun _ _ => Finset.sum_nonneg fun _ _ => abs_nonneg _
  have h2 : 0 ≤ S₂ := Finset.sum_nonneg fun _ _ => abs_nonneg _
  have h0 := abs_nonneg (ht (0 : F))
  have hZero10 := le_abs_self (ht (0 : F))
  have hH := abs_nonneg H₀
  refine ⟨|H₀| + |ht (0 : F)| + S₁ + S₂, by linarith [le_abs_self H₀], fun i j => ?_, fun j => ?_⟩
  · by_cases hi : i ∈ A.support
    · by_cases hj : j ∈ (A.coeff i).support
      · have : |ht ((A.coeff i).coeff j)| ≤ S₁ :=
          calc _ ≤ ∑ j ∈ (A.coeff i).support, |ht ((A.coeff i).coeff j)| :=
                Finset.single_le_sum (f := fun j => |ht ((A.coeff i).coeff j)|)
                  (fun _ _ => abs_nonneg _) hj
            _ ≤ S₁ := Finset.single_le_sum
                (f := fun i => ∑ j ∈ (A.coeff i).support, |ht ((A.coeff i).coeff j)|)
                (fun _ _ => Finset.sum_nonneg fun _ _ => abs_nonneg _) hi
        linarith [le_abs_self (ht ((A.coeff i).coeff j))]
      · rw [Polynomial.notMem_support_iff.mp hj]
        linarith
    · rw [Polynomial.notMem_support_iff.mp hi, Polynomial.coeff_zero]
      linarith
  · by_cases hj : j ∈ B.support
    · have : |ht (B.coeff j)| ≤ S₂ :=
        Finset.single_le_sum (f := fun j => |ht (B.coeff j)|) (fun _ _ => abs_nonneg _) hj
      linarith [le_abs_self (ht (B.coeff j))]
    · rw [Polynomial.notMem_support_iff.mp hj]
      linarith

theorem exists_degree_compatible_mv_aeval {F K : Type} [Field F] [NumberField F] [Field K] [Algebra F K] {t y : K} {g D : ℕ}
    {ψ : Type} [Fintype ψ] (Ψ : ψ → K) (hΨ : ∀ f, ∃ H, DegreeCompatible F t y g H (Ψ f)) (q : MvPolynomial ψ F)
    (hq : q.totalDegree ≤ D) (H₀ : ℝ) :
    ∃ H' ≥ H₀, DegreeCompatible F t y ((Fintype.card ψ + 1) * (D + 1) * (g + 1)) H' (MvPolynomial.aeval Ψ q) :=
        by
  classical
  simp only [DegreeCompatible] at hΨ
  choose H₁ A₁ B₁ hB₁ hA₁ hDegreeLe8 _ _ heq using hΨ
  set c := Fintype.card ψ
  set n := (c + 1) * (D + 1) * (g + 1)
  have hMD : ∀ m ∈ q.support, ∀ f, m f ≤ D := fun m hm f =>
    (MvPolynomial.monomial_le_degreeOf f hm).trans
        ((MvPolynomial.degreeOf_le_totalDegree q f).trans hq)
  have hn : c * (D * g) ≤ n := by
    rw [← mul_assoc]
    exact Nat.mul_le_mul (Nat.mul_le_mul (by omega) (by omega)) (by omega)
  set B : F[X] := ∏ f, B₁ f ^ D
  set A : F[X][X] := ∑ m ∈ q.support, Polynomial.C (Polynomial.C (q.coeff m)) *
    ∏ f, (A₁ f ^ m f * Polynomial.C (B₁ f) ^ (D - m f))
  obtain ⟨H', hHReal, hHtLe4, hHeightBound32⟩ := exists_common_coeff_height_bound A B H₀
  refine ⟨H', hHReal, A, B, ?_, ?_, ?_, hHtLe4, hHeightBound32, ?_⟩
  · exact Finset.prod_ne_zero_iff.mpr fun f _ => pow_ne_zero _ (hB₁ f)
  · have hfac : ∀ m ∈ q.support, ∀ f,
        BidegreeLe (A₁ f ^ m f * Polynomial.C (B₁ f) ^ (D - m f)) (D * g) (D * g) := by
      intro m hm f
      have h1 : BidegreeLe (A₁ f) g g := ⟨(hA₁ f).1, (hA₁ f).2⟩
      have h2 := (h1.pow (m f)).mul
          (((BidegreeLe.const (B₁ f)).mono (hDegreeLe8 f) le_rfl).pow (D - m f))
      refine h2.mono ?_ ?_
      · rw [← add_mul, Nat.add_sub_cancel' (hMD m hm f)]
      · nlinarith [hMD m hm f]
    have hsum : BidegreeLe A (c * (D * g)) (c * (D * g)) := by
      refine BidegreeLe.sum2 _ _ fun m hm => ?_
      have := ((BidegreeLe.const (Polynomial.C (q.coeff m))).mono (a' := 0) (by simp) le_rfl).mul
        (BidegreeLe.prod9 Finset.univ _ _ _ (fun f _ => hfac m hm f))
      simpa [c] using this
    exact ⟨hsum.1.trans hn, fun i => (hsum.2 i).trans hn⟩
  · refine le_trans (natDegree_prod_le _ _) ((Finset.sum_le_sum fun f _ => natDegree_pow_le.trans
      (Nat.mul_le_mul_left D (hDegreeLe8 f))).trans ?_)
    simp only [Finset.sum_const, Finset.card_univ, smul_eq_mul]
    exact hn
  · rw [MvPolynomial.aeval_def, MvPolynomial.eval₂_eq', Finset.mul_sum]
    simp only [A, eval₂_finsetSum, eval₂_mul, eval₂_C, Polynomial.eval₂_finsetProd, eval₂_pow]
    refine Finset.sum_congr rfl fun m hm => ?_
    simp only [B, map_prod, map_pow, AlgHom.toRingHom_eq_coe, RingHom.coe_coe, aeval_C]
    simp only [AlgHom.toRingHom_eq_coe] at heq
    simp only [← heq]
    have hD : ∀ f, aeval t (B₁ f) ^ D = aeval t (B₁ f) ^ m f * aeval t (B₁ f) ^ (D - m f) := fun f
        => by
      rw [← pow_add, Nat.add_sub_cancel' (hMD m hm f)]
    simp only [hD, mul_pow, Finset.prod_mul_distrib]
    ring

theorem exists_degree_compatible_parameter {F K : Type} [Field F] [NumberField F] [Field K] [Algebra F K] (t y : K) :
    ∃ H, DegreeCompatible F t y 1 H t := by
  have hPair2 : ∀ v : F, (v = 0 ∨ v = 1) → ht v ≤ |ht (0 : F)| + |ht (1 : F)| := by
    rintro v (rfl | rfl)
    · exact (le_abs_self _).trans (le_add_of_nonneg_right (abs_nonneg _))
    · exact (le_abs_self _).trans (le_add_of_nonneg_left (abs_nonneg _))
  refine ⟨|ht (0 : F)| + |ht (1 : F)|, Polynomial.C Polynomial.X, 1, one_ne_zero,
      ⟨?_, fun i => ?_⟩, ?_,
    fun i j => hPair2 _ ?_, fun j => hPair2 _ ?_, ?_⟩
  · simp
  · rw [Polynomial.coeff_C]
    split_ifs
    · exact (natDegree_X_le).trans le_rfl
    · simp
  · simp
  · rw [Polynomial.coeff_C]
    split_ifs
    · rw [Polynomial.coeff_X]
      split_ifs <;> simp
    · simp
  · rw [Polynomial.coeff_one]
    split_ifs <;> simp
  · simp


section Mono
variable {F K : Type} [Field F] [NumberField F] [Field K] [Algebra F K]
theorem degree_compatible_mono {t y f : K} {g g' : ℕ} {H H' : ℝ} (h : DegreeCompatible F t y g H f) (hg : g ≤ g')
    (hH : H ≤ H') :
    DegreeCompatible F t y g' H' f := by
  obtain ⟨A, B, hB, ⟨h1, h2⟩, h3, h4, h5, h6⟩ := h
  exact ⟨A, B, hB, ⟨h1.trans hg, fun i => (h2 i).trans hg⟩, h3.trans hg, fun i j => (h4 i j).trans
      hH,
    fun j => (h5 j).trans hH, h6⟩

end Mono

end ArithmeticResults.Curves2.CurveDegreeCompatibility
