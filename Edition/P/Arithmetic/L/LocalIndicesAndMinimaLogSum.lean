/- Reading edition
Combines block factorization of local indices, unimodular elimination, maximal minor
reductions, and admissible subgroup estimates to bound the logarithmic sum of successive
minima.
-/

import P.Arithmetic.S.SuccessiveMinimaAndLocalLatticeIndices
import P.Arithmetic.M.MixedEmbeddingCovolumeAndLocalIndices
import P.Arithmetic.A.AdmissibleMinimaAndArchimedeanSize
import P.Arithmetic.A.AdelicMinimaAndMixedEmbeddingMatrices
import P.Arithmetic.M.MixedEmbeddingMinimaProduct
import P.Arithmetic.F.FinitePlaceApproximationAndLocalIndices
import P.Arithmetic.L.LocalIndexByBlockInduction

noncomputable section
namespace ArithmeticCore.FixedDegree2
open NumberField Matrix
open scoped Classical

namespace LocalIndexBlockProduct

theorem relIndex_prod_eq_mul {G G' : Type*} [AddGroup G] [AddGroup G'] (H K : AddSubgroup G)
    (H' K' : AddSubgroup G') :
    (H.prod H').relIndex (K.prod K') = H.relIndex K * H'.relIndex K' := by
  let f : (K.prod K') →+ K × K' :=
    { toFun := fun x => (⟨x.1.1, x.2.1⟩, ⟨x.1.2, x.2.2⟩)
      map_zero' := rfl
      map_add' := fun _ _ => rfl }
  have hf : Function.Surjective f := fun p => ⟨⟨(p.1.1, p.2.1), p.1.2, p.2.2⟩, rfl⟩
  have hc : (H.prod H').addSubgroupOf (K.prod K') =
      ((H.addSubgroupOf K).prod (H'.addSubgroupOf K')).comap f := by
    ext x
    simp [f, AddSubgroup.mem_addSubgroupOf, AddSubgroup.mem_prod]
  rw [AddSubgroup.relIndex, AddSubgroup.relIndex, AddSubgroup.relIndex, hc,
    AddSubgroup.index_comap_of_surjective _ hf, AddSubgroup.index_prod]

def finSuccEquiv2 (F : Type) [Field F] (n : ℕ) : (Fin (n + 1) → F) ≃+ (Fin 1 → F) × (Fin n → F) where
  toFun a := (fun _ => a 0, Fin.tail a)
  invFun p := Fin.cons (p.1 0) p.2
  left_inv a := Fin.cons_self_tail a
  right_inv p := by
    ext i
    · simp [Subsingleton.elim i 0]
    · simp
  map_add' _ _ := rfl

variable {F : Type} [Field F] {n : ℕ}

theorem scalar_block_mulVec_zero (d : F) (B : Matrix (Fin n) (Fin n) F) (a : Fin (n + 1) → F) :
    (scalarBlockDiagonal d B *ᵥ a) 0 = d * a 0 := by
  simp [scalarBlockDiagonal, Matrix.mulVec, dotProduct, Fin.sum_univ_succ]

theorem scalar_block_mulVec_succ (d : F) (B : Matrix (Fin n) (Fin n) F) (a : Fin (n + 1) → F)
    (i : Fin n) : (scalarBlockDiagonal d B *ᵥ a) i.succ = (B *ᵥ Fin.tail a) i := by
  simp [scalarBlockDiagonal, Matrix.mulVec, dotProduct, Fin.sum_univ_succ, Fin.tail]

variable [NumberField F]

theorem local_integral_vectors_eq_comap_prod (w : FinitePlace F) :
    localIntegralVectors (n + 1) w = ((localIntegralVectors 1 w).prod (localIntegralVectors n w)).comap (finSuccEquiv2 F n) := by
  ext a
  rw [AddSubgroup.mem_comap, AddSubgroup.mem_prod]
  change (∀ k, w (a k) ≤ 1) ↔ (∀ _ : Fin 1, w (a 0) ≤ 1) ∧ ∀ k, w (Fin.tail a k) ≤ 1
  simp [Fin.forall_fin_succ, Fin.tail]

theorem local_preimage_block_eq_comap_prod (w : FinitePlace F) (d : F)
    (B : Matrix (Fin n) (Fin n) F) :
    localIntegralPreimage w (scalarBlockDiagonal d B) =
      ((localIntegralPreimage w !![d]).prod (localIntegralPreimage w B)).comap (finSuccEquiv2 F n) := by
  ext a
  rw [AddSubgroup.mem_comap, AddSubgroup.mem_prod]
  change (∀ k, w ((scalarBlockDiagonal d B *ᵥ a) k) ≤ 1) ↔
    (∀ k, w ((!![d] *ᵥ fun _ : Fin 1 => a 0) k) ≤ 1) ∧ ∀ k, w ((B *ᵥ Fin.tail a) k) ≤ 1
  simp only [Fin.forall_fin_succ, scalar_block_mulVec_zero, scalar_block_mulVec_succ]
  simp [Matrix.mulVec, dotProduct]

end LocalIndexBlockProduct

theorem local_index_block_product : LocalIndexBlockProduct := by
  intro F _ _ n w d B
  unfold localPreimageIndex
  change (localIntegralVectors (n + 1) w).relIndex (localIntegralPreimage w (scalarBlockDiagonal d B)) =
    (localIntegralVectors 1 w).relIndex (localIntegralPreimage w !![d]) * (localIntegralVectors n w).relIndex (localIntegralPreimage w B)
  rw [LocalIndexBlockProduct.local_integral_vectors_eq_comap_prod, LocalIndexBlockProduct.local_preimage_block_eq_comap_prod,
    AddSubgroup.comap_equiv_eq_map_symm, AddSubgroup.comap_equiv_eq_map_symm,
    AddSubgroup.relIndex_map_map_of_injective _ _ (LocalIndexBlockProduct.finSuccEquiv2 F n).symm.injective,
    LocalIndexBlockProduct.relIndex_prod_eq_mul]

end ArithmeticCore.FixedDegree2

end

noncomputable section
namespace ArithmeticCore.FixedDegree2
open NumberField Matrix
open scoped Classical

namespace EliminationStatement

variable {F : Type} [Field F] [NumberField F] (w : FinitePlace F) {n : ℕ}

theorem matrix_mul_entry_le_one {A B : Matrix (Fin n) (Fin n) F} (hA : ∀ i k, w (A i k) ≤ 1)
    (hB : ∀ i k, w (B i k) ≤ 1) (i k : Fin n) : w ((A * B) i k) ≤ 1 := by
  rw [Matrix.mul_apply]
  refine Finset.sum_induction _ (fun x => w x ≤ 1)
    (fun a b ha hb => (FinitePlace.add_le w a b).trans (max_le ha hb)) (by simp) fun j _ => ?_
  rw [map_mul]
  exact (mul_le_mul (hA i j) (hB j k) (apply_nonneg w _) zero_le_one).trans_eq (one_mul 1)

theorem isLocallyUnimodular_mul {U V : Matrix (Fin n) (Fin n) F} (hU : IsLocallyUnimodular w U)
    (hV : IsLocallyUnimodular w V) : IsLocallyUnimodular w (U * V) :=
  ⟨matrix_mul_entry_le_one w hU.1 hV.1, by rw [det_mul, map_mul, hU.2, hV.2, one_mul]⟩

theorem isLocallyUnimodular_perm (σ : Equiv.Perm (Fin n)) :
    IsLocallyUnimodular w (σ.toPEquiv.toMatrix : Matrix (Fin n) (Fin n) F) := by
  refine ⟨fun i k => ?_, ?_⟩
  · rw [PEquiv.toMatrix_apply]
    split_ifs <;> simp
  · have h := det_permutation (R := F) σ
    simp only [Equiv.Perm.permMatrix] at h
    rw [h]
    rcases Int.units_eq_one_or (Equiv.Perm.sign σ) with hs | hs <;> simp [hs]

def firstColumnShear (c : Fin (n + 1) → F) : Matrix (Fin (n + 1)) (Fin (n + 1)) F :=
  Matrix.of fun i j => if i = j then 1 else if j = 0 then c i else 0

def elementaryMatrix (c : Fin (n + 1) → F) : Matrix (Fin (n + 1)) (Fin (n + 1)) F :=
  Matrix.of fun i j => if i = j then 1 else if i = 0 then c j else 0

theorem isLocallyUnimodular_firstColumnShear (c : Fin (n + 1) → F) (hc : ∀ i, w (c i) ≤ 1) :
    IsLocallyUnimodular w (firstColumnShear c) := by
  refine ⟨fun i k => ?_, ?_⟩
  · simp only [firstColumnShear, of_apply]
    split_ifs <;> simp [hc]
  · rw [det_of_isLowerTriangular]
    · simp [firstColumnShear]
    · intro i j hij
      have hij' : i < j := hij
      have hj : j ≠ 0 := by rintro rfl; exact absurd hij' (Fin.not_lt_zero _)
      simp [firstColumnShear, hij'.ne, hj]

theorem isLocallyUnimodular_firstRowShear (c : Fin (n + 1) → F) (hc : ∀ i, w (c i) ≤ 1) :
    IsLocallyUnimodular w (elementaryMatrix c) := by
  refine ⟨fun i k => ?_, ?_⟩
  · simp only [elementaryMatrix, of_apply]
    split_ifs <;> simp [hc]
  · rw [det_of_isUpperTriangular]
    · simp [elementaryMatrix]
    · intro i j hij
      have hij' : j < i := hij
      have hi : i ≠ 0 := by rintro rfl; exact absurd hij' (Fin.not_lt_zero _)
      simp [elementaryMatrix, hij'.ne', hi]

theorem isLocallyUnimodular_one : IsLocallyUnimodular w (1 : Matrix (Fin n) (Fin n) F) := by
  refine ⟨fun i k => ?_, by simp⟩
  rw [one_apply]
  split_ifs <;> simp

theorem mul_div_le_one_of_le_pivot {a b p : F} (ha : w a ≤ 1) (hb : w b ≤ w p) :
    w (a * b / p) ≤ 1 := by
  rw [mul_div_assoc, map_mul, map_div₀]
  exact (mul_le_mul ha (div_le_one_of_le₀ hb (apply_nonneg w _)) (by positivity)
    zero_le_one).trans_eq (one_mul 1)

omit [NumberField F] in
theorem shear_mul_eq_scalar_block_diagonal (C : Matrix (Fin (n + 1)) (Fin (n + 1)) F) (hp : C 0 0 ≠ 0) :
    firstColumnShear (fun i => -(C i 0 / C 0 0)) * C * elementaryMatrix (fun k => -(C 0 k / C 0 0)) =
      scalarBlockDiagonal (C 0 0)
        (Matrix.of fun i k => C i.succ k.succ - C i.succ 0 * C 0 k.succ / C 0 0) := by
  have h0 : ∀ j : Fin n, ((0 : Fin (n + 1)) = j.succ) ↔ False :=
    fun j => ⟨fun h => Fin.succ_ne_zero j h.symm, False.elim⟩
  ext i k
  refine Fin.cases ?_ (fun i => ?_) i <;> refine Fin.cases ?_ (fun k => ?_) k <;>
    simp [Matrix.mul_apply, Fin.sum_univ_succ, firstColumnShear, elementaryMatrix, scalarBlockDiagonal,
      Fin.succ_ne_zero, h0] <;>
    field_simp <;> ring

end EliminationStatement

open EliminationStatement in
theorem local_unimodular_block_reduction : EliminationStatement := by
  intro F _ _ n w B hB
  obtain ⟨⟨i₀, k₀⟩, hmax⟩ :=
    Finite.exists_max fun x : Fin (n + 1) × Fin (n + 1) => w (B x.1 x.2)
  by_cases hz : B i₀ k₀ = 0
  · have hB0 : ∀ i k, B i k = 0 := fun i k => by
      by_contra h
      have := (hmax (i, k)).trans_eq (by simp [hz] : w (B i₀ k₀) = 0)
      exact absurd (FinitePlace.pos_iff.2 h) (not_lt.2 this)
    refine ⟨1, 1, 0, 0, isLocallyUnimodular_one w, isLocallyUnimodular_one w, ?_, fun _ _ => by simp⟩
    ext i k
    refine Fin.cases ?_ (fun i => ?_) i <;> refine Fin.cases ?_ (fun k => ?_) k <;>
      simp [scalarBlockDiagonal, hB0]
  set σ : Equiv.Perm (Fin (n + 1)) := Equiv.swap 0 i₀
  set τ : Equiv.Perm (Fin (n + 1)) := Equiv.swap 0 k₀
  set C := σ.toPEquiv.toMatrix * B * τ.toPEquiv.toMatrix with hSum14
  have hC : ∀ i k, C i k = B (σ i) (τ k) := fun i k => by
    simp [hSum14, PEquiv.toMatrix_toPEquiv_mul, PEquiv.mul_toMatrix_toPEquiv, τ]
  have hCNonneg : C 0 0 = B i₀ k₀ := by simp [hC, σ, τ]
  have hCSpec9 : ∀ i k, w (C i k) ≤ w (C 0 0) := fun i k => by
    rw [hC, hCNonneg]; exact hmax (σ i, τ k)
  have hCProp2 : ∀ i k, w (C i k) ≤ 1 := fun i k => by rw [hC]; exact hB _ _
  have hp : C 0 0 ≠ 0 := hCNonneg ▸ hz
  have hquot : ∀ i k, w (-(C i k / C 0 0)) ≤ 1 := fun i k => by
    rw [map_neg_eq_map, map_div₀]
    exact div_le_one_of_le₀ (hCSpec9 i k) (apply_nonneg w _)
  refine ⟨firstColumnShear (fun i => -(C i 0 / C 0 0)) * σ.toPEquiv.toMatrix,
    τ.toPEquiv.toMatrix * elementaryMatrix (fun k => -(C 0 k / C 0 0)), C 0 0,
    Matrix.of fun i k => C i.succ k.succ - C i.succ 0 * C 0 k.succ / C 0 0,
    isLocallyUnimodular_mul w (isLocallyUnimodular_firstColumnShear w _ fun i => hquot i 0) (isLocallyUnimodular_perm w σ),
    isLocallyUnimodular_mul w (isLocallyUnimodular_perm w τ) (isLocallyUnimodular_firstRowShear w _ fun k => hquot 0 k), ?_,
    fun i k => ?_⟩
  · rw [← shear_mul_eq_scalar_block_diagonal C hp, hSum14]
    simp only [Matrix.mul_assoc]
  · rw [of_apply, sub_eq_add_neg]
    refine (FinitePlace.add_le w _ _).trans (max_le (hCProp2 _ _) ?_)
    rw [map_neg_eq_map]
    exact mul_div_le_one_of_le_pivot w (hCProp2 _ _) (hCSpec9 _ _)

end ArithmeticCore.FixedDegree2

end

noncomputable section
namespace ArithmeticCore.FixedDegree2
open NumberField Matrix
open scoped Classical

namespace SinglePlaceReductionFromMaximalMinor

variable {F ι : Type} [Field F] {n : ℕ}

theorem dot_product_le_one [NumberField F] (w : FinitePlace F) (c b : Fin n → F) (hc : ∀ r, w (c r) ≤ 1)
    (hb : ∀ r, w (b r) ≤ 1) : w (∑ r, c r * b r) ≤ 1 := by
  refine Finset.sum_induction _ (fun x => w x ≤ 1) (fun x y hx hy => ?_) (by simp) ?_
  · exact (FinitePlace.add_le w x y).trans (max_le hx hy)
  · intro r _
    rw [map_mul]
    simpa using mul_le_mul (hc r) (hb r) (by positivity) zero_le_one

theorem mulVec_of_row_linear_combination (N : Matrix ι (Fin n) F) (τ : Fin n → ι) (l : ι) (c : Fin n → F)
    (hc : ∀ k, N l k = ∑ r, c r * N (τ r) k) (a : Fin n → F) :
    (N *ᵥ a) l = ∑ r, c r * (N.submatrix τ id *ᵥ a) r := by
  simp only [mulVec, dotProduct, submatrix_apply, id, hc, Finset.sum_mul, Finset.mul_sum]
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun r _ => Finset.sum_congr rfl fun k _ => by ring

end SinglePlaceReductionFromMaximalMinor

open SinglePlaceReductionFromMaximalMinor in
theorem single_place_of_maximal_minor : SinglePlaceReductionFromMaximalMinor := by
  intro hInj hRank F ι _ _ _ _ n M Φ w hM hDetAux4 hint
  have hN : Function.Injective (Φ w * M).mulVec := by
    intro a b hab
    rw [← mulVec_mulVec, ← mulVec_mulVec] at hab
    exact hM ((mulVec_injective_iff_isUnit.mpr
      ((isUnit_iff_isUnit_det _).mpr (Ne.isUnit hDetAux4))) hab)
  obtain ⟨τ, hτ, hmax, hrows⟩ := hRank F ι w.1 n (Φ w * M) (hInj F ι n _ hN)
  refine ⟨τ, hτ, hmax, ?_⟩
  ext a
  simp only [restrictedAdmissibleVectors, Finset.mem_singleton, Set.mem_ofPred_eq]
  constructor
  · rintro ⟨h1, h2⟩
    exact ⟨fun r => h1 w rfl (τ r), h2⟩
  · rintro ⟨h1, h2⟩
    refine ⟨?_, h2⟩
    intro v hWitness l
    rw [hWitness]
    obtain ⟨c, hc, hcRow⟩ := hrows l
    rw [mulVec_of_row_linear_combination _ τ l c hcRow a]
    exact dot_product_le_one w c _ hc h1

end ArithmeticCore.FixedDegree2

end

noncomputable section
namespace ArithmeticCore.FixedDegree2
open NumberField Matrix

theorem single_place_index_of_minor_bound : SinglePlaceBoundFromSquareMatrix := by
  intro hRecInput hTate F ι _ _ _ _ n M Φ G w o hG hinj hDetAux4 hint hbound
  obtain ⟨τ, hτ, -, hLevelSet⟩ := hRecInput F ι n M Φ w hinj hDetAux4 hint
  have hIndex6 := hTate F n ((Φ w * M).submatrix τ id) w G (hG.trans hLevelSet) hτ
    (fun i k => hint (τ i) k)
  have hpos : 0 < w ((Φ w * M).submatrix τ id).det := FinitePlace.pos_iff.mpr hτ
  calc Real.exp (-o) = (Real.exp o)⁻¹ := Real.exp_neg o
    _ ≤ (w ((Φ w * M).submatrix τ id).det)⁻¹ := inv_anti₀ hpos (hbound τ)
    _ ≤ _ := hIndex6

end ArithmeticCore.FixedDegree2

end

noncomputable section
namespace ArithmeticCore.FixedDegree2
open NumberField Matrix LocalLatticeDenominatorBound

namespace AdmissibleSubgroupIndexProperties

variable {F ι : Type} [Field F] [NumberField F] [Fintype ι] {n : ℕ}

omit [Fintype ι] in
theorem mulVec_entry_le_one (w : FinitePlace F) (A : Matrix ι (Fin n) F) (a : Fin n → F)
    (hA : ∀ l k, w (A l k) ≤ 1) (ha : ∀ k, w (a k) ≤ 1) (l : ι) : w ((A *ᵥ a) l) ≤ 1 := by
  simp only [Matrix.mulVec, dotProduct]
  refine finite_place_sum_le_one w _ _ fun k _ => ?_
  rw [map_mul]
  simpa using mul_le_mul (hA l k) (ha k) (apply_nonneg w _) zero_le_one

theorem finite_place_mul_entry_le_one_of_single_mem {M : Matrix ι (Fin n) F} {Φ : FinitePlace F → Matrix ι ι F}
    (h : ∀ k, Pi.single k 1 ∈ integralLattice2 M Φ) (w : FinitePlace F) (l : ι) (k : Fin n) :
    w ((Φ w * M) l k) ≤ 1 := by
  have hk : ∀ (w : FinitePlace F) l, w (((Φ w * M) *ᵥ Pi.single k 1) l) ≤ 1 := h k
  simpa [Matrix.mulVec_single_one] using hk w l

def integerOfIntegral (x : F) (hx : IsIntegral ℤ x) : 𝓞 F := ⟨x, (mem_integralClosure_iff ℤ F).2 hx⟩

omit [NumberField F] in
@[simp] theorem coe_integerOfIntegral (x : F) (hx : IsIntegral ℤ x) : (integerOfIntegral x hx : F) = x := rfl

theorem relative_index_ne_zero_of_le (G : AddSubgroup (Fin n → F)) (N : ℕ) (hN : 0 < N)
    (hG : ∀ a ∈ G, ∀ k, IsIntegral ℤ ((N : F) * a k)) :
    ((integralVectorSubgroup F n).addSubgroupOf G).index ≠ 0 := by
  let I : Ideal (𝓞 F) := Ideal.span {(N : 𝓞 F)}
  have hI : I ≠ ⊥ := by
    rw [Ne, Ideal.span_singleton_eq_bot]
    exact_mod_cast hN.ne'
  have : Finite (𝓞 F ⧸ I) := I.finiteQuotientOfFreeOfNeBot hI
  let f : G →+ (Fin n → 𝓞 F ⧸ I) :=
    { toFun := fun a k => Ideal.Quotient.mk I (integerOfIntegral ((N : F) * a.1 k) (hG a.1 a.2 k))
      map_zero' := by
        funext k
        simp only [AddSubgroup.coe_zero, Pi.zero_apply, mul_zero]
        exact (Ideal.Quotient.mk I).map_zero
      map_add' := fun a b => by
        funext k
        refine (congrArg (Ideal.Quotient.mk I) ?_).trans (map_add _ _ _)
        exact RingOfIntegers.ext (by simp [mul_add]) }
  have hKerLe : f.ker ≤ (integralVectorSubgroup F n).addSubgroupOf G := by
    intro a ha
    rw [AddSubgroup.mem_addSubgroupOf]
    intro k
    have hk := congr_fun ((AddMonoidHom.mem_ker).1 ha) k
    obtain ⟨c, hc⟩ := Ideal.mem_span_singleton.1 (Ideal.Quotient.eq_zero_iff_mem.1 hk)
    have hc' : ((integerOfIntegral _ (hG a.1 a.2 k) : 𝓞 F) : F) = (((N : 𝓞 F) * c : 𝓞 F) : F) :=
      congrArg _ hc
    rw [coe_integerOfIntegral] at hc'
    push_cast at hc'
    have hN' : (N : F) ≠ 0 := by exact_mod_cast hN.ne'
    rw [mul_left_cancel₀ hN' hc']
    exact RingOfIntegers.isIntegral_coe c
  have hf : f.ker.index ≠ 0 := by
    rw [AddSubgroup.index_ker]
    exact Nat.card_ne_zero.2 ⟨inferInstance, inferInstance⟩
  exact ne_zero_of_dvd_ne_zero hf (AddSubgroup.index_dvd_of_le hKerLe)

end AdmissibleSubgroupIndexProperties

open AdmissibleSubgroupIndexProperties in
theorem admissible_subgroup_index_properties : AdmissibleSubgroupIndexProperties := by
  intro F ι _ _ _ _ n M Φ S T G G' hst hunit hG hG'
  refine ⟨fun a ha => ?_, fun a ha => ?_, ?_⟩
  · have ha' : ∀ k, IsIntegral ℤ (a k) := ha
    rw [← SetLike.mem_coe, hG']
    refine ⟨fun w _ l => mulVec_entry_le_one w _ a (finite_place_mul_entry_le_one_of_single_mem hunit w) ?_ l,
      fun w _ k => finite_place_le_one_of_is_integral13 w (ha' k)⟩
    exact fun k => finite_place_le_one_of_is_integral13 w (ha' k)
  · rw [← SetLike.mem_coe, hG'] at ha
    rw [← SetLike.mem_coe, hG]
    intro w l
    by_cases hw : w ∈ T
    · exact ha.1 w hw l
    · exact mulVec_entry_le_one w _ a (finite_place_mul_entry_le_one_of_single_mem hunit w) (ha.2 w hw) l
  · obtain ⟨N, hN, hden⟩ := local_lattice_denominator_bound F ι n M Φ S hst
    refine relative_index_ne_zero_of_le G N hN fun a ha k => hden a ?_ k
    rw [← hG]
    exact ha

end ArithmeticCore.FixedDegree2

end

noncomputable section
namespace ArithmeticCore.FixedDegree2
open NumberField Module Matrix
open scoped Classical

namespace minimaLogSumBoundStatement
open LocalLatticeDenominatorBound
variable {F : Type} [Field F] [NumberField F] {n : ℕ}

theorem mem_local_integral_preimage_iff (w : FinitePlace F) (B : Matrix (Fin n) (Fin n) F) (a : Fin n → F) :
    a ∈ localIntegralPreimage w B ↔ ∀ k, w ((B *ᵥ a) k) ≤ 1 := Iff.rfl

theorem mulVec_entry_le_one (w : FinitePlace F) (B : Matrix (Fin n) (Fin n) F)
    (hB : ∀ i k, w (B i k) ≤ 1) (a : Fin n → F) (ha : ∀ k, w (a k) ≤ 1) (r : Fin n) :
    w ((B *ᵥ a) r) ≤ 1 := by
  simp only [Matrix.mulVec, dotProduct]
  refine finite_place_sum_le_one w _ _ fun k _ => ?_
  rw [map_mul]
  calc w (B r k) * w (a k) ≤ 1 * 1 :=
        mul_le_mul (hB r k) (ha k) (AbsoluteValue.nonneg w.1 _) zero_le_one
    _ = 1 := one_mul 1

theorem single_place_index_of_local_bound : GlobalIndexBoundFromApproximation := by
  intro hA hPremise F _ _ n B w G hG hDetAux4 hB
  have hMemGIff : ∀ a, a ∈ G ↔ (∀ r, w ((B *ᵥ a) r) ≤ 1) ∧ ∀ v ≠ w, ∀ k, v (a k) ≤ 1 := by
    intro a; rw [← SetLike.mem_coe, hG]; rfl
  have hI : G ⊓ localIntegralVectors n w = integralVectorSubgroup F n := by
    ext a
    simp only [AddSubgroup.mem_inf, hMemGIff]
    constructor
    · rintro ⟨⟨-, h1⟩, h2⟩ k
      refine is_integral_of_finite_places_le_one2 fun v => ?_
      by_cases hWitness : v = w
      · subst hWitness; exact h2 k
      · exact h1 v hWitness k
    · intro ha
      have ha' : ∀ v : FinitePlace F, ∀ k, v (a k) ≤ 1 := fun v k => finite_place_le_one_of_is_integral13 v (ha k)
      exact ⟨⟨mulVec_entry_le_one w B hB a (ha' w), fun v _ k => ha' v k⟩, ha' w⟩
  have hS : G ⊔ localIntegralVectors n w = localIntegralPreimage w B := by
    apply le_antisymm
    · refine sup_le (fun a ha => ?_) (fun a ha => ?_)
      · exact ((hMemGIff a).mp ha).1
      · exact mulVec_entry_le_one w B hB a ha
    · intro x hx
      choose a hDiffMem13 hSpec65 using fun k => hA F w (x k)
      have hxa : x - a ∈ localIntegralVectors n w := fun k => hDiffMem13 k
      have haG : a ∈ G := by
        refine (hMemGIff a).mpr ⟨fun r => ?_, fun v hWitness k => hSpec65 k v hWitness⟩
        have e : B *ᵥ a = B *ᵥ x - B *ᵥ (x - a) := by
          rw [Matrix.mulVec_sub]; abel
        rw [e, Pi.sub_apply, sub_eq_add_neg]
        exact (FinitePlace.add_le w _ _).trans (max_le ((mem_local_integral_preimage_iff w B x).mp hx r)
          (by rw [map_neg_eq_map]; exact mulVec_entry_le_one w B hB _ hxa r))
      have : x = a + (x - a) := by abel
      rw [this]
      exact AddSubgroup.add_mem_sup haG hxa
  have hcard := hPremise F n w B hDetAux4 hB
  rw [← hcard, localPreimageIndex]
  apply le_of_eq
  change ((localIntegralVectors n w).relIndex (localIntegralPreimage w B) : ℝ) = ((integralVectorSubgroup F n).relIndex G : ℝ)
  rw [← hS, AddSubgroup.relIndex_sup_right, ← hI, AddSubgroup.inf_relIndex_left]

end minimaLogSumBoundStatement

theorem minima_log_sum_bound : minimaLogSumBoundStatement :=
  minima_bound_from_initial_columns initial_columns_realize_minima
    (standard_minima_bound_from_lattices archimedean_size_properties injective_matrix_has_nonzero_minor maximal_minor_row_expansion (minima_product_from_mixed_embedding mixed_embedding_matrix_bound)
      (local_minor_covolume_reduction local_lattice_denominator_bound admissible_sets_are_subgroups admissible_subgroup_index_properties
        (single_place_index_bound_of_reduction single_place_integral_approximation scalar_local_index_formula local_index_unimodular_invariance local_index_block_product
          local_unimodular_block_reduction local_index_of_block_reduction minimaLogSumBoundStatement.single_place_index_of_local_bound injective_matrix_has_nonzero_minor
          maximal_minor_row_expansion single_place_of_maximal_minor single_place_index_of_minor_bound)
        index_product_bound_on_insert mixed_embedding_covolume_bound) discriminant_log_quadratic_bound)

end ArithmeticCore.FixedDegree2

end
