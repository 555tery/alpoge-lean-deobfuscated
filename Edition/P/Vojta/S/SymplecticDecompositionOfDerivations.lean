/- Reading edition
Builds the radical of the antisymmetric bracket correction form on the kernel of the
logarithmic pairing, bounds its dimension, and splits a bracket closed derivation space
into an isotropic part and a nondegenerate complement.
-/

module
public import P.Vojta.D.DeterminantVolumeAndDerivationAlgebra

@[expose] public section

noncomputable section

namespace ArithmeticCore.V.AbcCriteria.RationalPlaces.System
open Module

variable {K ι : Type} [Field K] [Fintype ι]

def weightedSumMap (g : ι → K) : (ι → K) →ₗ[K] K where
  toFun y := ∑ i, g i * y i
  map_add' y z := by simp [mul_add, Finset.sum_add_distrib]
  map_smul' c y := by simp [Finset.mul_sum, mul_left_comm]

theorem sum_mul_single_sub_smul_single [DecidableEq ι] (a : ι → K) (c : K) (j k : ι) :
    ∑ i, a i * (Pi.single j 1 - c • Pi.single k 1 : ι → K) i = a j - c * a k := by
  simp [Pi.single_apply, mul_sub, Finset.sum_sub_distrib, mul_comm]

theorem finrank_ker_lt_card [DecidableEq ι] {φ : (ι → K) →ₗ[K] K} (i : ι) (hφ : φ (Pi.single i 1) ≠ 0) :
    finrank K (LinearMap.ker φ) < Fintype.card ι := by
  have h : LinearMap.ker φ ≠ ⊤ := fun h => hφ (LinearMap.mem_ker.1 (by rw [h]; exact Submodule.mem_top))
  simpa [Module.finrank_fintype_fun_eq_card] using Submodule.finrank_lt h

def bilinearRadical {M : Type} [AddCommGroup M] [Module K M] (H : Submodule K M) (B : M →ₗ[K] M →ₗ[K] K) :
    Submodule K M where
  carrier := {u | u ∈ H ∧ ∀ x ∈ H, B u x = 0}
  add_mem' {u v} hu hWitness := ⟨H.add_mem hu.1 hWitness.1, fun x hx => by simp [hu.2 x hx, hWitness.2 x hx]⟩
  zero_mem' := ⟨H.zero_mem, fun x _ => by simp⟩
  smul_mem' c u hu := ⟨H.smul_mem c hu.1, fun x hx => by simp [hu.2 x hx]⟩

theorem mem_bilinearRadical {M : Type} [AddCommGroup M] [Module K M] {H : Submodule K M} {B : M →ₗ[K] M →ₗ[K] K} {u : M} :
    u ∈ bilinearRadical H B ↔ u ∈ H ∧ ∀ x ∈ H, B u x = 0 := Iff.rfl

theorem bilinearRadical_le {M : Type} [AddCommGroup M] [Module K M] (H : Submodule K M) (B : M →ₗ[K] M →ₗ[K] K) :
    bilinearRadical H B ≤ H := fun _ hu => hu.1

theorem span_basis_coe_eq {M κ : Type} [AddCommGroup M] [Module K M] {P : Submodule K M} (b : Basis κ K P) :
    Submodule.span K (Set.range fun a => (b a : M)) = P := by
  rw [show (fun a => (b a : M)) = P.subtype ∘ b from rfl, Set.range_comp, Submodule.span_image, b.span_eq,
    Submodule.map_subtype_top]

variable [CharZero K]

theorem mul_bracket_logDeriv_expand (f g : K) (v h : Derivation ℚ K K) :
    g * (⁅v, h⁆ f / f) = v (g * (h f / f)) - h (g * (v f / f)) + (h g * (v f / f) - v g * (h f / f)) := by
  rcases eq_or_ne f 0 with rfl | hf
  · simp
  · simp only [Derivation.commutator_apply, Derivation.leibniz, Derivation.leibniz_div, smul_eq_mul]
    field_simp
    ring

theorem logDerivPairing_bracket (f g : ι → K) (v h : Derivation ℚ K K) :
    logDerivPairing f g ⁅v, h⁆ = v (logDerivPairing f g h) - h (logDerivPairing f g v) + logDifferentialPairing f g v h := by
  simp only [logDerivPairing, logDifferentialPairing]
  rw [map_sum, map_sum, ← Finset.sum_sub_distrib, ← Finset.sum_add_distrib]
  exact Finset.sum_congr rfl fun i _ => mul_bracket_logDeriv_expand (f i) (g i) v h

def logDerivMap (f : ι → K) : Derivation ℚ K K →ₗ[K] ι → K where
  toFun v i := v (f i) / f i
  map_add' v w := by ext i; simp [add_div]
  map_smul' c v := by ext i; simp [mul_div_assoc]

def derivationEvaluation (g : ι → K) : Derivation ℚ K K →ₗ[K] ι → K where
  toFun v i := v (g i)
  map_add' v w := by ext i; simp
  map_smul' c v := by ext i; simp

def pairingMap (f g : ι → K) : Derivation ℚ K K →ₗ[K] K := weightedSumMap g ∘ₗ logDerivMap f

theorem pairingMap_apply (f g : ι → K) (v : Derivation ℚ K K) : pairingMap f g v = logDerivPairing f g v := rfl

def bracketCorrectionForm (f g : ι → K) : Derivation ℚ K K →ₗ[K] Derivation ℚ K K →ₗ[K] K :=
  LinearMap.mk₂ K (logDifferentialPairing f g)
    (fun v w h => by
      simp only [logDifferentialPairing, Derivation.add_apply, ← Finset.sum_add_distrib]
      exact Finset.sum_congr rfl fun i _ => by ring)
    (fun c v h => by
      simp only [logDifferentialPairing, Derivation.smul_apply, smul_eq_mul, Finset.mul_sum]
      exact Finset.sum_congr rfl fun i _ => by ring)
    (fun v h k => by
      simp only [logDifferentialPairing, Derivation.add_apply, ← Finset.sum_add_distrib]
      exact Finset.sum_congr rfl fun i _ => by ring)
    (fun c v h => by
      simp only [logDifferentialPairing, Derivation.smul_apply, smul_eq_mul, Finset.mul_sum]
      exact Finset.sum_congr rfl fun i _ => by ring)

theorem bracketCorrectionForm_apply (f g : ι → K) (v h : Derivation ℚ K K) :
    bracketCorrectionForm f g v h = logDifferentialPairing f g v h := rfl

theorem bracketCorrectionForm_swap (f g : ι → K) (v h : Derivation ℚ K K) : bracketCorrectionForm f g h v = -bracketCorrectionForm f g v h := by
  simp only [bracketCorrectionForm_apply, logDifferentialPairing, ← Finset.sum_neg_distrib]
  exact Finset.sum_congr rfl fun i _ => by ring

def pairingKernel (W : Submodule K (Derivation ℚ K K)) (f g : ι → K) : Submodule K (Derivation ℚ K K) :=
  W ⊓ LinearMap.ker (pairingMap f g)

section Kernel

variable {W : Submodule K (Derivation ℚ K K)} {f g : ι → K}

theorem mem_pairingKernel {x : Derivation ℚ K K} : x ∈ pairingKernel W f g ↔ x ∈ W ∧ logDerivPairing f g x = 0 := by
  simp [pairingKernel, Submodule.mem_inf, LinearMap.mem_ker, pairingMap_apply]

theorem pairing_bracket_eq_form (bracket : DerivationIndependence) {x y : Derivation ℚ K K} (hx : x ∈ pairingKernel W f g)
    (hy : y ∈ pairingKernel W f g) : logDerivPairing f g ⁅x, y⁆ = bracketCorrectionForm f g x y :=
  bracket K ι f g x y (mem_pairingKernel.1 hx).2 (mem_pairingKernel.1 hy).2

theorem bracket_mem_pairingKernel (bracket : DerivationIndependence) (hW : IsLieClosed W) {x y : Derivation ℚ K K}
    (hx : x ∈ pairingKernel W f g) (hy : y ∈ pairingKernel W f g) (hxy : bracketCorrectionForm f g x y = 0) :
    ⁅x, y⁆ ∈ pairingKernel W f g :=
  mem_pairingKernel.2 ⟨hW x (mem_pairingKernel.1 hx).1 y (mem_pairingKernel.1 hy).1,
    by rw [pairing_bracket_eq_form bracket hx hy, hxy]⟩

theorem radical_bracket_closed (bracket : DerivationIndependence) (hW : IsLieClosed W) :
    IsLieClosed (bilinearRadical (pairingKernel W f g) (bracketCorrectionForm f g)) := by
  intro u hu x hx
  rw [mem_bilinearRadical] at hu hx ⊢
  have huSpec := bracket_mem_pairingKernel bracket hW hu.1 hx.1 (hu.2 x hx.1)
  refine ⟨huSpec, fun y hy => ?_⟩
  have hxy := bracket_mem_pairingKernel bracket hW hx.1 hy (hx.2 y hy)
  have huy := bracket_mem_pairingKernel bracket hW hu.1 hy (hu.2 y hy)
  rw [← pairing_bracket_eq_form bracket huSpec hy, lie_lie, ← pairingMap_apply, map_sub, pairingMap_apply,
    pairingMap_apply, pairing_bracket_eq_form bracket hu.1 hxy, pairing_bracket_eq_form bracket hx.1 huy, hu.2 _ hxy,
    hx.2 _ huy, sub_zero]

theorem radical_apply_eq_zero {i₀ : ι} (hi₀ : g i₀ = 1)
    (hsurj : ∀ y : ι → K, ∃ v ∈ W, ∀ i, v (f i) / f i = y i) {u : Derivation ℚ K K}
    (hu : u ∈ bilinearRadical (pairingKernel W f g) (bracketCorrectionForm f g)) (hdu : ∀ i, u (f i) / f i = 0) (j : ι) :
    u (g j) = 0 := by
  classical
  obtain ⟨v, hW2, hWitness⟩ := hsurj (Pi.single j 1 - g j • Pi.single i₀ 1)
  have hInitial3 : v ∈ pairingKernel W f g := mem_pairingKernel.2 ⟨hW2, by
    simp only [logDerivPairing, hWitness, sum_mul_single_sub_smul_single, hi₀, mul_one, sub_self]⟩
  have h := (mem_bilinearRadical.1 hu).2 v hInitial3
  rw [bracketCorrectionForm_apply, logDifferentialPairing] at h
  simp only [hdu, hWitness, mul_zero, zero_sub, Finset.sum_neg_distrib, neg_eq_zero, sum_mul_single_sub_smul_single, hi₀,
    Derivation.map_one_eq_zero, sub_zero] at h
  exact h

theorem radical_finrank_lt_card {i₀ : ι} (hi₀ : g i₀ = 1) (hsurj : ∀ y : ι → K, ∃ v ∈ W, ∀ i, v (f i) / f i = y i)
    (hinj : ∀ v ∈ W, (∀ i, v (f i) / f i = 0 ∧ v (g i) = 0) → v = 0) :
    FiniteDimensional K (bilinearRadical (pairingKernel W f g) (bracketCorrectionForm f g)) ∧
      finrank K (bilinearRadical (pairingKernel W f g) (bracketCorrectionForm f g)) < Fintype.card ι := by
  classical
  let R := bilinearRadical (pairingKernel W f g) (bracketCorrectionForm f g)
  let S := LinearMap.ker (weightedSumMap g)
  let φ : R →ₗ[K] S := LinearMap.codRestrict S (logDerivMap f ∘ₗ R.subtype) fun x =>
    LinearMap.mem_ker.2 (mem_pairingKernel.1 (mem_bilinearRadical.1 x.2).1).2
  have hφ : Function.Injective φ := by
    rw [← LinearMap.ker_eq_bot, LinearMap.ker_eq_bot']
    intro x hx
    have h1 : logDerivMap f x = 0 := by simpa [φ] using congrArg (fun p : S => (p : ι → K)) hx
    exact Subtype.ext (hinj x (mem_pairingKernel.1 (mem_bilinearRadical.1 x.2).1).1 fun i =>
      ⟨congrFun h1 i, radical_apply_eq_zero hi₀ hsurj x.2 (fun k => congrFun h1 k) i⟩)
  have := FiniteDimensional.of_injective φ hφ
  exact ⟨inferInstance, (LinearMap.finrank_le_finrank_of_injective hφ).trans_lt
    (finrank_ker_lt_card i₀ (by simp [weightedSumMap, Pi.single_apply, hi₀]))⟩

theorem finrank_add_two_le {i₀ : ι} (hi₀ : g i₀ = 1)
    (hinj : ∀ v ∈ W, (∀ i, v (f i) / f i = 0 ∧ v (g i) = 0) → v = 0) {P : Submodule K (Derivation ℚ K K)}
    (hP : P ≤ pairingKernel W f g) : FiniteDimensional K P ∧ finrank K P + 2 ≤ 2 * Fintype.card ι := by
  classical
  let S := LinearMap.ker (weightedSumMap g)
  let T := LinearMap.ker (LinearMap.proj i₀ : (ι → K) →ₗ[K] K)
  let φ : P →ₗ[K] S × T :=
    (LinearMap.codRestrict S (logDerivMap f ∘ₗ P.subtype) fun x =>
      LinearMap.mem_ker.2 (mem_pairingKernel.1 (hP x.2)).2).prod
    (LinearMap.codRestrict T (derivationEvaluation g ∘ₗ P.subtype) fun x =>
      LinearMap.mem_ker.2 (by simp [derivationEvaluation, hi₀]))
  have hφ : Function.Injective φ := by
    rw [← LinearMap.ker_eq_bot, LinearMap.ker_eq_bot']
    intro x hx
    have h1 : logDerivMap f x = 0 := by simpa [φ] using congrArg (fun p : S × T => (p.1 : ι → K)) hx
    have h2 : derivationEvaluation g x = 0 := by simpa [φ] using congrArg (fun p : S × T => (p.2 : ι → K)) hx
    exact Subtype.ext (hinj x (mem_pairingKernel.1 (hP x.2)).1 fun i => ⟨congrFun h1 i, congrFun h2 i⟩)
  have := FiniteDimensional.of_injective φ hφ
  refine ⟨inferInstance, ?_⟩
  have h := LinearMap.finrank_le_finrank_of_injective hφ
  rw [Module.finrank_prod] at h
  have hS : finrank K S < Fintype.card ι := finrank_ker_lt_card (φ := weightedSumMap g) i₀ (by simp [weightedSumMap, Pi.single_apply, hi₀])
  have hT : finrank K T < Fintype.card ι := finrank_ker_lt_card (φ := (LinearMap.proj i₀ : (ι → K) →ₗ[K] K)) i₀ (by simp)
  omega

theorem chartMatrix_det_ne_zero (bracket : DerivationIndependence) {C : Submodule K (Derivation ℚ K K)} (hC : C ≤ pairingKernel W f g)
    (hdisj : Disjoint (bilinearRadical (pairingKernel W f g) (bracketCorrectionForm f g)) C)
    (hsup : pairingKernel W f g ≤ bilinearRadical (pairingKernel W f g) (bracketCorrectionForm f g) ⊔ C) {c : ℕ}
    {h : Fin c → Derivation ℚ K K} (hh : LinearIndependent K h) (hSpan : Submodule.span K (Set.range h) = C) :
    (Matrix.of fun a a' => logDerivPairing f g ⁅h a, h a'⁆).det ≠ 0 := by
  have hmem : ∀ a, h a ∈ C := fun a => hSpan ▸ Submodule.subset_span (Set.mem_range_self a)
  intro hDetAux4
  obtain ⟨z, hz, hzM⟩ := Matrix.exists_vecMul_eq_zero_iff.2 hDetAux4
  have hxC : ∑ a, z a • h a ∈ C := C.sum_mem fun a _ => C.smul_mem _ (hmem a)
  have hxh : ∀ a', bracketCorrectionForm f g (∑ a, z a • h a) (h a') = 0 := by
    intro a'
    have hcol : ∑ a, z a * logDerivPairing f g ⁅h a, h a'⁆ = 0 := by
      simpa [Matrix.vecMul, dotProduct] using congrFun hzM a'
    calc bracketCorrectionForm f g (∑ a, z a • h a) (h a') = ∑ a, z a * bracketCorrectionForm f g (h a) (h a') := by
          simp only [map_sum, map_smul, LinearMap.sum_apply, LinearMap.smul_apply, smul_eq_mul]
      _ = ∑ a, z a * logDerivPairing f g ⁅h a, h a'⁆ := Finset.sum_congr rfl fun a _ => by
          rw [pairing_bracket_eq_form bracket (hC (hmem a)) (hC (hmem a'))]
      _ = 0 := hcol
  have hCLeKer : C ≤ LinearMap.ker (bracketCorrectionForm f g (∑ a, z a • h a)) :=
    hSpan ▸ Submodule.span_le.2 (Set.range_subset_iff.2 hxh)
  have hxR : ∑ a, z a • h a ∈ bilinearRadical (pairingKernel W f g) (bracketCorrectionForm f g) := by
    refine mem_bilinearRadical.2 ⟨hC hxC, fun y hy => ?_⟩
    obtain ⟨r, hr, y', hy', rfl⟩ := Submodule.mem_sup.1 (hsup hy)
    rw [map_add, bracketCorrectionForm_swap f g r, (mem_bilinearRadical.1 hr).2 _ (hC hxC), neg_zero, zero_add]
    exact LinearMap.mem_ker.1 (hCLeKer hy')
  exact hz (funext (Fintype.linearIndependent_iff.1 hh z (Submodule.disjoint_def.1 hdisj _ hxR hxC)))

end Kernel

end ArithmeticCore.V.AbcCriteria.RationalPlaces.System

namespace ArithmeticCore.V.AbcCriteria.RationalPlaces
open Module ArithmeticCore.V.AbcCriteria.RationalPlaces.System

theorem bracket_pairing_identity : DerivationIndependence := by
  intro K ι _ _ _ f g v h hWitness hh
  rw [logDerivPairing_bracket, hWitness, hh, map_zero, map_zero, sub_zero, zero_add]

theorem symplectic_decomposition_holds : DerivationImplication := by
  intro bracket K ι _ _ _ W f g hW ⟨i₀, hi₀⟩ hsurj hinj
  classical
  obtain ⟨hFiniteBound2, hDimensionBound3⟩ := radical_finrank_lt_card hi₀ hsurj hinj
  set H := pairingKernel W f g
  set R := bilinearRadical H (bracketCorrectionForm f g)
  obtain ⟨q, hq⟩ := Submodule.exists_isCompl (R.comap H.subtype)
  set C := q.map H.subtype
  have hCAux4 : C ≤ H := Submodule.map_subtype_le H q
  have hBalance : R ≤ H := bilinearRadical_le H _
  have hHMem2 : H ≤ W := fun x hx => (mem_pairingKernel.1 hx).1
  have hdisj : Disjoint R C := by
    rw [Submodule.disjoint_def]
    rintro _ hxR ⟨y, hBnd, rfl⟩
    have : y = 0 := Submodule.disjoint_def.1 hq.disjoint y hxR hBnd
    simp [this]
  have hsup : H ≤ R ⊔ C := by
    intro x hx
    have hmem : (⟨x, hx⟩ : H) ∈ R.comap H.subtype ⊔ q := hq.sup_eq_top ▸ Submodule.mem_top
    obtain ⟨a, ha, b, hb, hab⟩ := Submodule.mem_sup.1 hmem
    exact Submodule.mem_sup.2 ⟨a, ha, b, ⟨b, hb, rfl⟩, by rw [← Submodule.coe_add, hab]⟩
  obtain ⟨hCFinite, hIndependentAux⟩ := finrank_add_two_le hi₀ hinj hCAux4
  obtain ⟨e, heAux5, he⟩ := hsurj (Pi.single i₀ 1)
  have hValueEq2 : logDerivPairing f g e = 1 := by
    simp only [logDerivPairing, he]
    simp [Pi.single_apply, hi₀]
  have he0 : e ≠ 0 := by
    rintro rfl
    simp [logDerivPairing] at hValueEq2
  let hRAuxiliary := Module.finBasis K R
  let baseOffset := Module.finBasis K C
  let u : Fin (finrank K R) → Derivation ℚ K K := fun a => hRAuxiliary a
  let w : Fin (finrank K C) → Derivation ℚ K K := fun a => baseOffset a
  have hu : Submodule.span K (Set.range u) = R := span_basis_coe_eq hRAuxiliary
  have hw : Submodule.span K (Set.range w) = C := span_basis_coe_eq baseOffset
  have hMemRange3 : ∀ a, u a ∈ R := fun a => (hRAuxiliary a).2
  have hMem18 : ∀ a, w a ∈ C := fun a => (baseOffset a).2
  have hDiffMem6 : ∀ x, Sum.elim u w x ∈ H := by
    rintro (a | a)
    exacts [hBalance (hMemRange3 a), hCAux4 (hMem18 a)]
  have hUIndep : LinearIndependent K u := hRAuxiliary.linearIndependent.map' R.subtype R.ker_subtype
  have hwLin : LinearIndependent K w := baseOffset.linearIndependent.map' C.subtype C.ker_subtype
  have hSpanSum : Submodule.span K (Set.range (Sum.elim u w)) = R ⊔ C := by
    rw [Set.Sum.elim_range, Submodule.span_union, hu, hw]
  have hDisjointSpan : Disjoint (R ⊔ C) (Submodule.span K {e}) := by
    rw [Submodule.disjoint_def]
    intro x hx hxe
    obtain ⟨t, rfl⟩ := Submodule.mem_span_singleton.1 hxe
    have h0 := (mem_pairingKernel.1 (sup_le hBalance hCAux4 hx)).2
    rw [← pairingMap_apply, map_smul, pairingMap_apply, hValueEq2, smul_eq_mul, mul_one] at h0
    rw [h0, zero_smul]
  refine ⟨finrank K R, finrank K C, Sum.elim (Sum.elim u w) fun _ => e, hDimensionBound3, hIndependentAux, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · refine (hUIndep.sum_type hwLin (by rw [hu, hw]; exact hdisj)).sum_type (linearIndependent_unique_iff.2 he0) ?_
    rw [hSpanSum, Set.range_const]
    exact hDisjointSpan
  · rw [Set.Sum.elim_range, Submodule.span_union, hSpanSum, Set.range_const]
    refine le_antisymm (sup_le (sup_le (hBalance.trans hHMem2) (hCAux4.trans hHMem2))
      (Submodule.span_le.2 (Set.singleton_subset_iff.2 heAux5))) fun x hx => ?_
    have hxH : x - logDerivPairing f g x • e ∈ H := mem_pairingKernel.2 ⟨W.sub_mem hx (W.smul_mem _ heAux5), by
      rw [← pairingMap_apply, map_sub, map_smul, pairingMap_apply, pairingMap_apply, hValueEq2, smul_eq_mul, mul_one,
        sub_self]⟩
    have hsum := Submodule.add_mem_sup (hsup hxH)
      (Submodule.mem_span_singleton.2 ⟨logDerivPairing f g x, rfl⟩ : logDerivPairing f g x • e ∈ Submodule.span K {e})
    simpa using hsum
  · show IsLieClosed (Submodule.span K (Set.range u))
    rw [hu]
    exact radical_bracket_closed bracket hW
  · intro x
    exact (mem_pairingKernel.1 (hDiffMem6 x)).2
  · show logDerivPairing f g e ≠ 0
    rw [hValueEq2]
    exact one_ne_zero
  · intro a x
    exact (pairing_bracket_eq_form bracket (hBalance (hMemRange3 a)) (hDiffMem6 x)).trans ((mem_bilinearRadical.1 (hMemRange3 a)).2 _ (hDiffMem6 x))
  · exact chartMatrix_det_ne_zero bracket hCAux4 hdisj hsup hwLin hw

end ArithmeticCore.V.AbcCriteria.RationalPlaces
