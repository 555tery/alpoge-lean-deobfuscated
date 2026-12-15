/- Reading edition
Defines compatibility between encoded data and certificates, transfers comparison tests
through an embedding and proves that the canonical subset belongs to the given nonempty
family.
-/

import P.Periods.D.DotProductSeparationAndEncodingUniqueness
import P.Periods.P.PeriodMatricesAndThetaTableCriterion
import P.Periods.S.SubalgebraInertiaCriteria
import P.Periods.P.PartialPeriodSearchAndDecoding
import P.Periods.M.MinorRankSpanCharacterization
import P.Periods.T.ThetaTableRealizationAtDividingLevels

open ArithBounds.IsArithmeticSubgroup
namespace Reduction24.PeriodEncodingEnumeration

variable {s n g k q d : ℕ} {f : Fin (s + 1) → ℤ} {φ : CompanionAlgebra f →+* AlgebraicClosureRat} {K : AlgebraicIntermediateField2}

def CertificateData2.RepresentsCertificate2 (φ : CompanionAlgebra f →+* AlgebraicClosureRat) (β : Module.Basis (Fin n) ℚ K) (x : CertificateData2 n g k f)
    (c : ThetaCertificate2 g k x.1) : Prop :=
  c.origin = φ ∘ x.2.1.1 ∧ (∀ i, c.value i = φ ∘ x.2.1.2 i) ∧ ∀ A : AbelianVariety5 K, c.PresentsVariety2 A →
    EncodesVariety (x.2.2.toVarietyEncoding2 β) A

private theorem minorRank_ne_iff_exists_separating (h : Function.Injective φ) {α β : Type} [Fintype α] [Fintype β]
    (w : β → CompanionAlgebra f)
    (A : α → β → CompanionAlgebra f) : minorRank2 (fun z : Option α => z.elim w A) ≠ minorRank2 A ↔
      ∃ v : β → AlgebraicClosureRat, v ⬝ᵥ φ ∘ w ≠ 0 ∧ ∀ a, v ⬝ᵥ φ ∘ A a = 0 := by
  rw [minorRank_eq_finrank_span h, minorRank_eq_finrank_span h, Option.range_eq, ← not_iff_not,
    not_not]
  refine .trans (b := φ ∘ w ∈ Submodule.span AlgebraicClosureRat (Set.range fun a => φ ∘ A a)) ⟨fun e => ?_,
    fun m => ?_⟩ ?_
  · exact (Submodule.eq_of_le_of_finrank_eq (Submodule.span_mono (Set.subset_insert _ _)) e.symm).ge
      (Submodule.subset_span (Set.mem_insert _ _))
  · exact congrArg (fun W : Submodule AlgebraicClosureRat _ =>
      Module.finrank AlgebraicClosureRat W) (Submodule.span_insert_eq_span m)
  · simp only [mem_span_iff_dotProduct_vanishes, Set.forall_mem_range, not_exists, not_and', not_not]

private theorem matchesUpToScalar_iff_certificate (h : Function.Injective φ) {m m' : ℕ} {o : Fin m → CompanionAlgebra f}
    {v : Fin m → TableIndex g k → CompanionAlgebra f} {v' : Fin m' → TableIndex g k →
      CompanionAlgebra f} {c : ThetaCertificate2 g k m}
    {c' : ThetaCertificate2 g k m'} (ho : c.origin = φ ∘ o) (hWitness : ∀ i, c.value i = φ ∘ v i) (hv' : ∀ i,
      c'.value i = φ ∘ v' i)
    (S : Finset (TableIndex g k × TableIndex g k)) : RelationWitness2 q d o v v' S ↔ c.RelationWitness2 c' q d S := by
  refine and_congr (by simp only [congr_iff_exists_smul_shift, zero_add, Finset.mem_coe]) ?_
  simp only [minorRank_ne_iff_exists_separating h]
  rw [exists_comm]
  refine (Equiv.curry _ _ _).exists_congr fun G =>
    exists_and_right.trans (and_congr (exists_congr fun i => ?_) ?_)
  · simp [dotProduct, Fintype.sum_prod_type, apply_ite φ, ho]
  · simp only [Prod.forall (α := S), Subtype.forall, Prod.forall (α := Fin m'), Finset.mem_coe]
    refine forall₄_congr fun p _ i j => ?_
    simp [dotProduct, Fintype.sum_prod_type, apply_ite φ, hWitness, hv', mul_sub, sub_eq_zero,
      Finset.sum_mul, mul_assoc]

private theorem affineCompatible_iff_certificate2 (h : Function.Injective φ) {m : ℕ} {v : Fin m → TableIndex g k →
    CompanionAlgebra f}
    {c : ThetaCertificate2 g k m} (hWitness : ∀ i, c.value i = φ ∘ v i) {r : CompanionAlgebra f} {γ : RingAut AlgebraicClosureRat}
    (hγ : ∀ x, γ (φ x) = φ (quadratic_packing_normal_form r x)) (l l' : TableIndex g k) :
      AffineCompatible r v l l' ↔ c.AffineCompatible γ l l' := by
  simp only [AffineCompatible, ThetaCertificate2.AffineCompatible, hWitness, Function.comp_apply, hγ, ← map_mul, h.eq_iff]

theorem IsGaloisEmbedding2.correspond_iff_certificate {Z : Finset (CompanionAlgebra f)} (h : IsGaloisEmbedding2 Z φ)
    {β : Module.Basis (Fin n) ℚ K}
    {κ : Fin n → CompanionAlgebra f} (hκ : ∀ i, φ (κ i) = β i) {x y : CertificateData2 n g k f} {c c'}
      (hx : x.RepresentsCertificate2 φ β c) (hy : y.RepresentsCertificate2 φ β c') :
    EncodingsCorrespond2 Z κ q d x y ↔ c.HasCorrespondence2 c' K q d := by
  have double (a b : (Fin g → ℤ) × (Fin g → ℤ)) : ModEqPair (16 * k * certificateDenominator g k) a (2 • b) ↔
      ∃ t, a = 2 • (b + (8 * k * certificateDenominator g k) • t) := by
    simp only [congr_iff_exists_smul_shift, smul_add, smul_smul, ← mul_assoc, Nat.reduceMul]
  have swap (S : Finset (TableIndex g k × TableIndex g k)) :
      (S.image Prod.swap : Set (TableIndex g k × TableIndex g k)) = Prod.swap ⁻¹'
        (SetLike.coe S) := by
    rw [Finset.coe_image, Set.image_swap_eq_preimage_swap]
  have hFixed67 (S : Finset (TableIndex g k × TableIndex g k)) :
    (∀ r ∈ Z, (∀ i, quadratic_packing_normal_form r (κ i) = κ i) →
      ∀ p ∈ S, ∃ p' ∈ S, AffineCompatible r x.2.1.2 p.1 p'.1 ∧ AffineCompatible r y.2.1.2 p.2 p'.2) ↔
        ∀ γ : absoluteFixingGroup2 K, ∀ p ∈ S, ∃ p' ∈ S, c.AffineCompatible γ.1 p.1 p'.1 ∧
          c'.AffineCompatible γ.1 p.2 p'.2 := by
    refine ⟨fun H γ => ?_, fun H r hr fix => ?_⟩
    · obtain ⟨r, hr, hγ⟩ := h.restrict γ.1
      simpa only [affineCompatible_iff_certificate2 h.injective hx.2.1 hγ, affineCompatible_iff_certificate2 h.injective hy.2.1 hγ] using
        H r hr fun i => h.injective (by rw [← hγ, hκ, γ.2 _ (β i).2])
    · obtain ⟨-, γ, hγ⟩ := h.extend r hr
      simp only [affineCompatible_iff_certificate2 h.injective hx.2.1 hγ, affineCompatible_iff_certificate2 h.injective hy.2.1 hγ]
      exact H ⟨γ, mem_of_basis_mem β (AlgHom.equalizer γ.toRingHom.toRatAlgHom (.id ℚ AlgebraicClosureRat)) fun i =>
        show γ (β i) = β i by rw [← hκ, hγ, fix]⟩
  simp only [EncodingsCorrespond2, double, hFixed67, matchesUpToScalar_iff_certificate h.injective hx.1 hx.2.1 hy.2.1,
    matchesUpToScalar_iff_certificate h.injective hy.1 hy.2.1 hx.2.1, swap]
  refine ⟨fun ⟨S, a, b, c, d, e⟩ => ⟨S, a, b, c, d, e⟩, fun ⟨S, l⟩ => ?_⟩
  obtain ⟨S, rfl⟩ := S.toFinite.exists_finset_coe
  exact ⟨S, l.zero, l.double, l.hFixed67, l.forward, l.backward⟩

theorem RawEncoding.encoding_code_injective : Function.Injective (RawEncoding.encodingCode (n := n)) := by
  intro x y e
  obtain ⟨a, b⟩ := Prod.ext_iff.1 (Encodable.encode_injective e)
  exact Prod.ext (List.ofFn_injective.list_map a)
    ((List.ofFn_injective.prodMap Function.injective_id).list_map.list_map b)

theorem initial_subset_mem {S : Finset (Finset (RawEncoding n))} (h : S.Nonempty) : minimalCodeUnion S ∈ S := by
  obtain ⟨o, ho, least⟩ := S.exists_min_image (fun o => ∑ x ∈ o, 2 ^ x.encodingCode) h
  have sum (a : Finset (RawEncoding n)) : ∑ i ∈ a.image RawEncoding.encodingCode, 2 ^ i = ∑ x ∈ a, 2 ^ x.encodingCode :=
    Finset.sum_image RawEncoding.encoding_code_injective.injOn
  rwa [minimalCodeUnion, Finset.eq_singleton_iff_unique_mem.2 ⟨Finset.mem_filter.2 ⟨ho, least⟩, fun a ha =>
    ?_⟩,
    Finset.singleton_biUnion]
  rw [Finset.mem_filter] at ha
  exact Finset.image_injective RawEncoding.encoding_code_injective (Finset.geomSum_injective le_rfl
    ((sum a).trans (((ha.2 o ho).antisymm (least a ha.1)).trans (sum o).symm)))

end Reduction24.PeriodEncodingEnumeration
