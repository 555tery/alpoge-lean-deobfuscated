/- Reading edition
Bounds the S-part logarithm of the norm of the minimal polynomial derivative at a
primitive element by discriminant and index data, and gives archimedean lower bounds from
root separation.
-/

module
public import P.AbelianHeights.S.SPartLogHeightsAtPlaces
import P.Arithmetic.N.NumberFieldHeightUnderExtension

@[expose] public section

noncomputable section

namespace ArithmeticCore.AbelianHeights2.SPartHeights

open MvPolynomial NumberField Height Module AuxiliaryPointData

section Field

variable {L L' : Type} [Field L] [NumberField L] [Field L'] [NumberField L'] [Algebra L L']

lemma aeval_derivative_minpoly_ne_zero2 (primElt : L) :
    Polynomial.aeval primElt (Polynomial.derivative (minpoly ℚ primElt)) ≠ 0 :=
  (Algebra.IsSeparable.isSeparable ℚ primElt).aeval_derivative_ne_zero (minpoly.aeval ℚ primElt)

lemma s_part_log_int_le_log_abs {S : Finset ℕ} (hS : ∀ q ∈ S, q.Prime) {z : ℤ}
    (hz : z ≠ 0) : sPartLog S z ≤ Real.log |(z : ℝ)| := by
  have hdvd : ∀ T : Finset ℕ, (∀ q ∈ T, q.Prime) →
      ∏ q ∈ T, q ^ padicValNat q z.natAbs ∣ z.natAbs := by
    intro T hT
    induction T using Finset.induction_on with
    | empty => simp
    | insert p T hp ih =>
      rw [Finset.prod_insert hp]
      have hT' : ∀ q ∈ T, q.Prime := fun q hq => hT q (Finset.mem_insert_of_mem hq)
      have hpp : p.Prime := hT p (Finset.mem_insert_self p T)
      refine Nat.Coprime.mul_dvd_of_dvd_of_dvd ?_ pow_padicValNat_dvd (ih hT')
      refine Nat.Coprime.prod_right fun q hq => ?_
      refine Nat.Coprime.pow _ _ ((Nat.coprime_primes hpp (hT' q hq)).mpr ?_)
      rintro rfl
      exact hp hq
  have hpos : 0 < z.natAbs := Int.natAbs_pos.mpr hz
  have hd := hdvd S hS
  have hle : ((∏ q ∈ S, q ^ padicValNat q z.natAbs : ℕ) : ℝ) ≤ (z.natAbs : ℝ) := by
    exact_mod_cast Nat.le_of_dvd hpos hd
  have hProdPos : (0 : ℝ) < ((∏ q ∈ S, q ^ padicValNat q z.natAbs : ℕ) : ℝ) := by
    exact_mod_cast Nat.pos_of_dvd_of_pos hd hpos
  have hLogEq : sPartLog S z = Real.log ((∏ q ∈ S, q ^ padicValNat q z.natAbs : ℕ) : ℝ) := by
    rw [Nat.cast_prod, Real.log_prod]
    · unfold sPartLog
      refine Finset.sum_congr rfl fun q hq => ?_
      rw [Nat.cast_pow, Real.log_pow, padicValRat.of_int]
      simp [padicValInt]
    · intro q hq
      have := (hS q hq).pos
      positivity
  rw [hLogEq, show |(z : ℝ)| = (z.natAbs : ℝ) by simp]
  exact Real.log_le_log hProdPos hle

lemma s_part_log_nat_abs (S : Finset ℕ) (z : ℤ) :
    sPartLog S z = sPartLog S (z.natAbs : ℤ) := by
  unfold sPartLog
  refine Finset.sum_congr rfl fun q _ => ?_
  rw [padicValRat.of_int, padicValRat.of_int]
  simp [padicValInt, Int.natAbs_abs]

lemma s_part_log_neg_one (S : Finset ℕ) : sPartLog S (-1) = 0 := by
  unfold sPartLog
  refine Finset.sum_eq_zero fun q _ => ?_
  simp [padicValRat.neg]

lemma s_part_log_norm_deriv_minpoly_le {S : Finset ℕ} (hS : ∀ q ∈ S, q.Prime) {c₀ : ℕ} {primElt : L}
    (hGenerates3 : IntermediateField.adjoin ℚ {primElt} = ⊤)
    (hint : ∃ θ : 𝓞 L, primElt = θ ∧ ∀ q ∈ S, padicValNat q
      (Algebra.adjoin ℤ {θ}).toSubmodule.toAddSubgroup.index ≤ padicValNat q c₀) :
    sPartLog S (Algebra.norm ℚ (algebraMap L L'
        (Polynomial.aeval primElt (Polynomial.derivative (minpoly ℚ primElt))))) ≤
      finrank L L' * (Real.log |(discr L : ℝ)| + 2 * Real.log (c₀ + 1)) := by
  obtain ⟨θ, rfl, hθ⟩ := hint
  set c : L := Polynomial.aeval (θ : L) (Polynomial.derivative (minpoly ℚ (θ : L)))
  have hc0 : c ≠ 0 := aeval_derivative_minpoly_ne_zero2 _
  have hNormNe : Algebra.norm ℚ c ≠ 0 := Algebra.norm_ne_zero_iff.mpr hc0
  have hNormMap : Algebra.norm ℚ (algebraMap L L' c) = Algebra.norm ℚ c ^ finrank L L' := by
    rw [← Algebra.norm_norm (S := L), Algebra.norm_algebraMap, map_pow]
  rw [hNormMap, s_part_log_pow hS hNormNe]
  refine mul_le_mul_of_nonneg_left ?_ (Nat.cast_nonneg _)
  have hThetaIntQ : IsIntegral ℚ (θ : L) := Algebra.IsIntegral.isIntegral _
  have hThetaIntZ : IsIntegral ℤ θ := Algebra.IsIntegral.isIntegral θ
  let pb2 := IntermediateField.adjoin.powerBasis hThetaIntQ
  let pb : PowerBasis ℚ L :=
    pb2.map ((IntermediateField.equivOfEq hGenerates3).trans IntermediateField.topEquiv)
  have hgen : pb.gen = (θ : L) := by
    simp [pb, pb2, IntermediateField.adjoin.powerBasis_gen]
  have hDimEq7 : pb.dim = finrank ℚ L := pb.finrank.symm
  have hNatDeg4 : (minpoly ℤ θ).natDegree = pb.dim := by
    have hfin := IntermediateField.adjoin.finrank hThetaIntQ
    rw [hGenerates3, IntermediateField.finrank_top'] at hfin
    rw [hDimEq7, hfin, show (θ : L) = algebraMap (𝓞 L) L θ from rfl,
      minpoly.isIntegrallyClosed_eq_field_fractions ℚ L hThetaIntZ]
    exact ((minpoly.monic hThetaIntZ).natDegree_map _).symm
  have hrank : finrank ℤ (𝓞 L) = pb.dim := by rw [RingOfIntegers.rank, hDimEq7]
  let B : Basis (Fin pb.dim) ℤ (𝓞 L) := Module.finBasisOfFinrankEq ℤ (𝓞 L) hrank
  set N : Submodule ℤ (𝓞 L) := (Algebra.adjoin ℤ {θ}).toSubmodule
  let bN : Basis (Fin pb.dim) ℤ N :=
    ((Algebra.adjoin.powerBasis' hThetaIntZ).basis.map
      (Subalgebra.toSubmoduleEquiv _).symm).reindex (finCongr hNatDeg4)
  have hb := Submodule.natAbs_det_basis_change B N bN
  have hcoe : ((↑) ∘ bN : Fin pb.dim → 𝓞 L) = fun j : Fin pb.dim => θ ^ (j : ℕ) := by
    funext j
    simp only [bN, Function.comp_apply, Basis.reindex_apply, Basis.map_apply,
      PowerBasis.coe_basis, Algebra.adjoin.powerBasis'_gen]
    change ((⟨θ, _⟩ : Algebra.adjoin ℤ {θ}) ^ ((finCongr hNatDeg4).symm j : ℕ) : 𝓞 L) = _
    simp
  rw [hcoe] at hb
  have hidx : (Algebra.adjoin ℤ {θ}).toSubmodule.toAddSubgroup.index =
      (B.det fun j : Fin pb.dim => θ ^ (j : ℕ)).natAbs := by
    change Submodule.cardQuot N = _
    rw [Submodule.cardQuot_apply, ← hb]
  set P : Matrix (Fin pb.dim) (Fin pb.dim) ℤ := B.toMatrix fun j => θ ^ (j : ℕ)
  have hDetEq : B.det (fun j : Fin pb.dim => θ ^ (j : ℕ)) = P.det := Basis.det_apply _ _
  let basisQ : Basis (Fin pb.dim) ℚ L := B.localizationLocalization ℚ (nonZeroDivisors ℤ) L
  have hBasisEq : ∀ i, basisQ i = ((B i : 𝓞 L) : L) := fun i => by
    simp [basisQ, Basis.localizationLocalization_apply]
  have hPowerBasisEq : (pb.basis : Fin pb.dim → L) =
      Matrix.vecMul basisQ ((P.map (Int.castRingHom ℚ)).map (algebraMap ℚ L)) := by
    funext j
    rw [PowerBasis.coe_basis, hgen]
    have h := congrArg (fun z : 𝓞 L => (z : L)) (B.sum_toMatrix_smul_self
      (fun j : Fin pb.dim => θ ^ (j : ℕ)) j)
    change (θ : L) ^ (j : ℕ) = _
    rw [show (θ : L) ^ (j : ℕ) = ((θ ^ (j : ℕ) : 𝓞 L) : L) by push_cast; rfl, ← h]
    simp only [Matrix.vecMul, dotProduct, hBasisEq, P, Matrix.map_apply, map_sum, map_zsmul]
    refine Finset.sum_congr rfl fun i _ => ?_
    rw [zsmul_eq_mul, Int.coe_castRingHom, map_intCast, mul_comm]
  have hDiscrEq : Algebra.discr ℚ pb.basis = (P.det : ℚ) ^ 2 * (discr L : ℚ) := by
    rw [hPowerBasisEq, Algebra.discr_of_matrix_vecMul,
      show (P.map (Int.castRingHom ℚ)).det = (P.det : ℚ) from
        ((Int.castRingHom ℚ).map_det P).symm,
      Algebra.discr_localizationLocalization ℤ (nonZeroDivisors ℤ) L B, discr_eq_discr]
    rfl
  have hDiscrNorm := Algebra.discr_powerBasis_eq_norm (K := ℚ) (L := L) pb
  rw [hgen, hDiscrEq] at hDiscrNorm
  set k := finrank ℚ L * (finrank ℚ L - 1) / 2
  have hsq : ((-1 : ℚ) ^ k) * (-1) ^ k = 1 := by rw [← mul_pow]; norm_num
  have hnorm : Algebra.norm ℚ c = (-1) ^ k * ((P.det : ℚ) ^ 2 * (discr L : ℚ)) := by
    rw [hDiscrNorm, ← mul_assoc, hsq, one_mul]
  have hD0 : (discr L : ℚ) ≠ 0 := by exact_mod_cast discr_ne_zero L
  have hDetNe : (P.det : ℚ) ≠ 0 := by
    intro h
    apply hNormNe
    rw [hnorm, h]
    ring
  have hSignZero : sPartLog S ((-1) ^ k) = 0 := by
    rw [s_part_log_pow hS (by norm_num), s_part_log_neg_one, mul_zero]
  rw [hnorm, s_part_log_mul hS (pow_ne_zero _ (by norm_num)) (mul_ne_zero (pow_ne_zero _ hDetNe) hD0),
    hSignZero, zero_add, s_part_log_mul hS (pow_ne_zero _ hDetNe) hD0, s_part_log_pow hS hDetNe]
  have hDetNeInt : P.det ≠ 0 := by exact_mod_cast hDetNe
  have hIndexPos : 0 < (Algebra.adjoin ℤ {θ}).toSubmodule.toAddSubgroup.index := by
    rw [hidx, hDetEq]
    exact Int.natAbs_pos.mpr hDetNeInt
  have hI : sPartLog S (P.det : ℚ) ≤ Real.log (c₀ + 1) := by
    have e : ((P.det.natAbs : ℤ) : ℚ) =
        (((Algebra.adjoin ℤ {θ}).toSubmodule.toAddSubgroup.index : ℤ) : ℚ) := by
      rw [hidx, hDetEq]
    rw [s_part_log_nat_abs, e]
    refine s_part_log_le_log_succ hS (by exact_mod_cast hIndexPos) fun q hq => ?_
    rw [padicValInt.of_nat]
    exact hθ q hq
  have hDiscrBound := s_part_log_int_le_log_abs hS (discr_ne_zero L)
  push_cast at hI hDiscrBound ⊢
  linarith

lemma exp_bound_prod_differences {C : ℝ} (z : ℂ) (s : Multiset ℂ)
    (hs : ∀ a ∈ s, Real.exp (-C) ≤ ‖z - a‖) :
    Real.exp (-(Multiset.card s : ℝ) * C) ≤ ‖(s.map (z - ·)).prod‖ := by
  induction s using Multiset.induction_on with
  | empty => simp
  | cons a s ih =>
    rw [Multiset.map_cons, Multiset.prod_cons, norm_mul, Multiset.card_cons]
    have h1 := hs a (Multiset.mem_cons_self a s)
    have h2 := ih fun b hb => hs b (Multiset.mem_cons_of_mem hb)
    have e : Real.exp (-((Multiset.card s + 1 : ℕ) : ℝ) * C) =
        Real.exp (-C) * Real.exp (-(Multiset.card s : ℝ) * C) := by
      rw [← Real.exp_add]; push_cast; ring_nf
    rw [e]
    exact mul_le_mul h1 h2 (Real.exp_pos _).le (norm_nonneg _)

omit [NumberField L'] in
lemma log_place_deriv_minpoly_lower {C : ℝ} (hC : 0 ≤ C) {primElt : L}
    (hGenerates3 : IntermediateField.adjoin ℚ {primElt} = ⊤)
    (hsep : ∀ φ ψ : L →+* ℂ, φ ≠ ψ → Real.exp (-C) ≤ ‖φ primElt - ψ primElt‖) (v : InfinitePlace L') :
    -(finrank ℚ L : ℝ) * C ≤
      Real.log
        (v (algebraMap L L' (Polynomial.aeval primElt (Polynomial.derivative (minpoly ℚ primElt))))) := by
  classical
  have hint : IsIntegral ℚ primElt := Algebra.IsIntegral.isIntegral primElt
  set P := minpoly ℚ primElt with hP
  set ψ : L →+* ℂ := v.embedding.comp (algebraMap L L')
  have hcomm : ∀ p : Polynomial ℚ, Polynomial.aeval (ψ primElt) p = ψ (Polynomial.aeval primElt p) := by
    intro p
    simpa using Polynomial.aeval_algHom_apply ψ.toRatAlgHom primElt p
  have hValDeriv : v (algebraMap L L' (Polynomial.aeval primElt (Polynomial.derivative P))) =
      ‖Polynomial.eval (ψ primElt) (Polynomial.derivative (P.map (algebraMap ℚ ℂ)))‖ := by
    rw [← InfinitePlace.norm_embedding_eq, Polynomial.derivative_map,
      Polynomial.eval_map_algebraMap, hcomm]
    rfl
  have hsplit : (P.map (algebraMap ℚ ℂ)).Splits := IsAlgClosed.splits _
  have hmonic : (P.map (algebraMap ℚ ℂ)).Monic := (minpoly.monic hint).map _
  have hMapNe : P.map (algebraMap ℚ ℂ) ≠ 0 := Polynomial.map_ne_zero (minpoly.ne_zero hint)
  have hRootMem : ψ primElt ∈ (P.map (algebraMap ℚ ℂ)).roots := by
    rw [Polynomial.mem_roots hMapNe, Polynomial.IsRoot, Polynomial.eval_map_algebraMap, hcomm,
      hP, minpoly.aeval, map_zero]
  have hRootsNodup : (P.map (algebraMap ℚ ℂ)).roots.Nodup :=
    Polynomial.nodup_roots (Polynomial.Separable.map (Algebra.IsSeparable.isSeparable ℚ primElt))
  rw [hValDeriv, hsplit.eval_root_derivative hmonic hRootMem]
  have hfac : ∀ a ∈ (P.map (algebraMap ℚ ℂ)).roots.erase (ψ primElt), Real.exp (-C) ≤ ‖ψ primElt - a‖ := by
    intro a ha
    rw [hRootsNodup.mem_erase_iff] at ha
    obtain ⟨hane, hRootMem2⟩ := ha
    have hAevalZero : Polynomial.aeval a P = 0 := by
      rw [Polynomial.mem_roots hMapNe, Polynomial.IsRoot, Polynomial.eval_map_algebraMap] at hRootMem2
      exact hRootMem2
    let φ₀ := (IntermediateField.algHomAdjoinIntegralEquiv ℚ hint).symm
      ⟨a, Polynomial.mem_aroots.mpr ⟨minpoly.ne_zero hint, hAevalZero⟩⟩
    let ψ' : L →ₐ[ℚ] ℂ :=
      φ₀.comp ((IntermediateField.equivOfEq hGenerates3).trans IntermediateField.topEquiv).symm.toAlgHom
    have hψ' : ψ' primElt = a := IntermediateField.algHomAdjoinIntegralEquiv_symm_apply_gen ℚ hint _
    have hneq : ψ ≠ (ψ' : L →+* ℂ) := by
      intro h
      apply hane
      rw [← hψ']
      exact (congrArg (fun f : L →+* ℂ => f primElt) h).symm
    have := hsep ψ (ψ' : L →+* ℂ) hneq
    simpa [hψ'] using this
  have hb := exp_bound_prod_differences (ψ primElt) _ hfac
  have hpos : 0 < ‖(((P.map (algebraMap ℚ ℂ)).roots.erase (ψ primElt)).map (ψ primElt - ·)).prod‖ :=
    lt_of_lt_of_le (Real.exp_pos _) hb
  rw [Real.le_log_iff_exp_le hpos]
  refine le_trans (Real.exp_le_exp.mpr ?_) hb
  have hcard : Multiset.card ((P.map (algebraMap ℚ ℂ)).roots.erase (ψ primElt)) ≤ finrank ℚ L :=
    (Multiset.card_erase_le).trans ((Polynomial.card_roots' _).trans
      ((Polynomial.natDegree_map _).le.trans (minpoly.natDegree_le primElt)))
  have : (Multiset.card ((P.map (algebraMap ℚ ℂ)).roots.erase (ψ primElt)) : ℝ) ≤ finrank ℚ L := by
    exact_mod_cast hcard
  nlinarith

omit [NumberField L] [NumberField L'] in
lemma aeval_scaled_eq_pow_mul (𝒞 : Cone) (s : L) (t : 𝒞.θ → L) (y : 𝒞.η → L') (f : 𝒞.Φ) :
    aeval (𝒞.scaledCoordinates s t y) (𝒞.W f) =
      algebraMap L L' s ^ 𝒞.k₁ * aeval (𝒞.combineConeCoordinates t y) (𝒞.W f) := by
  classical
  set c := algebraMap L L' s
  set w : 𝒞.θ ⊕ 𝒞.η → ℕ := Sum.elim (fun _ => 1) 𝒞.wt
  have hx : 𝒞.scaledCoordinates s t y = fun v => c ^ w v * 𝒞.combineConeCoordinates t y v := by
    funext v
    rcases v with a | j <;> simp [Cone.scaledCoordinates, Cone.combineConeCoordinates, w, c, map_mul]
  rw [hx]
  conv_lhs => rw [(𝒞.W f).as_sum]
  conv_rhs => rw [(𝒞.W f).as_sum]
  simp only [map_sum, Finset.mul_sum]
  refine Finset.sum_congr rfl fun m hm => ?_
  have hw : Finsupp.weight w m = 𝒞.k₁ := 𝒞.weightedHomogeneous f (mem_support_iff.mp hm)
  rw [aeval_monomial, aeval_monomial]
  have hProdEq : (m.prod fun i k => (c ^ w i * 𝒞.combineConeCoordinates t y i) ^ k) =
      c ^ 𝒞.k₁ * m.prod fun i k => 𝒞.combineConeCoordinates t y i ^ k := by
    simp only [mul_pow, ← pow_mul]
    rw [Finsupp.prod_mul]
    congr 1
    rw [← hw, Finsupp.weight_apply, Finsupp.prod, Finsupp.sum, Finset.prod_pow_eq_pow_sum]
    congr 1
    refine Finset.sum_congr rfl fun i _ => ?_
    rw [smul_eq_mul, mul_comm]
  rw [hProdEq]
  ring

lemma log_height_scale_base_change {ι : Type} [Finite ι] {s : L} (hs : s ≠ 0) (t : ι → L) :
    logHeight (fun a => algebraMap L L' (s * t a)) = finrank L L' * logHeight t := by
  rw [← logHeight_smul_eq_logHeight t hs, ← ArithmeticCore.HeightUnderFieldExtension.log_height_algebra_map (L' := L') (s • t)]
  rfl

end Field

end ArithmeticCore.AbelianHeights2.SPartHeights
