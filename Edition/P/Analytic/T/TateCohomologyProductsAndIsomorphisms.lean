/- Reading edition
Shows equivariant isomorphisms induce isomorphisms of even and odd Tate cohomology groups,
and that Tate cohomology of a product with diagonal endomorphism splits as a product.
-/

import Mathlib
import P.Analytic.C.CyclicTateCohomologyQuotient

namespace Deduction2

namespace RayNormReciprocity

namespace CyclicCohomology

variable {A : Type*} [AddCommGroup A]

private theorem nonempty_quotient_equiv_of_surjective {Q : Type*} [AddCommGroup Q] (K R : AddSubgroup A)
    (φ : K →+ Q) (hs : Function.Surjective φ) (hk : ∀ x : K, φ x = 0 ↔ (x : A) ∈ R) :
    Nonempty ((K ⧸ R.addSubgroupOf K) ≃+ Q) := by
  have h : R.addSubgroupOf K = φ.ker := by
    ext x
    rw [AddSubgroup.mem_addSubgroupOf, AddMonoidHom.mem_ker, hk]
  exact ⟨(QuotientAddGroup.quotientAddEquivOfEq h).trans
    (QuotientAddGroup.quotientKerEquivOfSurjective φ hs)⟩

private theorem intertwine_pow_apply {B : Type*} [AddCommGroup B] (σA : AddMonoid.End A)
    (sigmaMap2 : AddMonoid.End B) (e : A →+ B) (he : ∀ a, e (σA a) = sigmaMap2 (e a)) (i : ℕ) (a : A) :
    e ((σA ^ i) a) = (sigmaMap2 ^ i) (e a) := by
  induction i generalizing a with
  | zero => simp only [pow_zero, AddMonoid.End.one_apply]
  | succ i ih =>
    rw [pow_succ, pow_succ]
    change e ((σA ^ i) (σA a)) = (sigmaMap2 ^ i) (sigmaMap2 (e a))
    rw [ih, he]

private theorem normSumEnd_apply {C : Type*} [AddCommGroup C] (τ : AddMonoid.End C) (n : ℕ) (c : C) :
    normSumEnd τ n c = ∑ i ∈ Finset.range n, (τ ^ i) c :=
  AddMonoidHom.finsetSum_apply _ _ _

private theorem intertwine_normSumEnd {B : Type*} [AddCommGroup B] (σA : AddMonoid.End A)
    (sigmaMap2 : AddMonoid.End B) (e : A →+ B) (he : ∀ a, e (σA a) = sigmaMap2 (e a)) (n : ℕ) (a : A) :
    e (normSumEnd σA n a) = normSumEnd sigmaMap2 n (e a) := by
  rw [normSumEnd_apply, normSumEnd_apply, map_sum]
  exact Finset.sum_congr rfl fun i _ => intertwine_pow_apply σA sigmaMap2 e he i a

private theorem intertwine_one_sub {B : Type*} [AddCommGroup B] (σA : AddMonoid.End A)
    (sigmaMap2 : AddMonoid.End B) (e : A →+ B) (he : ∀ a, e (σA a) = sigmaMap2 (e a)) (a : A) :
    e ((1 - σA) a) = (1 - sigmaMap2) (e a) := by
  change e (a - σA a) = e a - sigmaMap2 (e a)
  rw [map_sub, he]

private theorem nonempty_kerRangeQuotient_equiv {B : Type*} [AddCommGroup B] (f g : AddMonoid.End A)
    (f' g' : AddMonoid.End B) (e : A ≃+ B) (hf : ∀ a, e (f a) = f' (e a))
    (hg : ∀ a, e (g a) = g' (e a)) :
    Nonempty ((f.ker ⧸ g.range.addSubgroupOf f.ker) ≃+
      (f'.ker ⧸ g'.range.addSubgroupOf f'.ker)) := by
  have hmem : ∀ x : f.ker, e x ∈ f'.ker := fun x => by
    show f' (e x) = 0
    rw [← hf, show f x = 0 from x.2, map_zero]
  let ψ : f.ker →+ f'.ker :=
    AddMonoidHom.codRestrict ((e : A →+ B).comp f.ker.subtype) f'.ker hmem
  refine nonempty_quotient_equiv_of_surjective f.ker g.range ((QuotientAddGroup.mk' _).comp ψ) ?_ ?_
  · intro q
    induction q using QuotientAddGroup.induction_on with
    | H y =>
      have hy : e.symm y ∈ f.ker := by
        show f (e.symm y) = 0
        apply e.injective
        rw [hf, e.apply_symm_apply, map_zero]
        exact y.2
      exact ⟨⟨e.symm y, hy⟩,
        congrArg (QuotientAddGroup.mk' _) (Subtype.ext (e.apply_symm_apply (y : B)))⟩
  · intro x
    change (QuotientAddGroup.mk (ψ x) : f'.ker ⧸ g'.range.addSubgroupOf f'.ker) = 0 ↔ _
    rw [QuotientAddGroup.eq_zero_iff, AddSubgroup.mem_addSubgroupOf]
    change (∃ b, g' b = e x) ↔ ∃ a, g a = (x : A)
    constructor
    · rintro ⟨b, hb⟩
      exact ⟨e.symm b, e.injective (by rw [hg, e.apply_symm_apply, hb])⟩
    · rintro ⟨a, ha⟩
      exact ⟨e a, by rw [← hg, ha]⟩

private theorem nonempty_kerRangeQuotient_prod_equiv {B : Type*} [AddCommGroup B] (f1 g1 : AddMonoid.End A)
    (f2 g2 : AddMonoid.End B) (f g : AddMonoid.End (A × B)) (hf : ∀ x, f x = (f1 x.1, f2 x.2))
    (hg : ∀ x, g x = (g1 x.1, g2 x.2)) :
    Nonempty ((f.ker ⧸ g.range.addSubgroupOf f.ker) ≃+
      (f1.ker ⧸ g1.range.addSubgroupOf f1.ker) × (f2.ker ⧸ g2.range.addSubgroupOf f2.ker)) := by
  have h1 : ∀ x : f.ker, (x : A × B).1 ∈ f1.ker := fun x => by
    show f1 (x : A × B).1 = 0
    exact congrArg Prod.fst ((hf x).symm.trans (show f x = 0 from x.2))
  have h2 : ∀ x : f.ker, (x : A × B).2 ∈ f2.ker := fun x => by
    show f2 (x : A × B).2 = 0
    exact congrArg Prod.snd ((hf x).symm.trans (show f x = 0 from x.2))
  let fstKer : f.ker →+ f1.ker :=
    AddMonoidHom.codRestrict ((AddMonoidHom.fst A B).comp f.ker.subtype) f1.ker h1
  let sndKer : f.ker →+ f2.ker :=
    AddMonoidHom.codRestrict ((AddMonoidHom.snd A B).comp f.ker.subtype) f2.ker h2
  refine nonempty_quotient_equiv_of_surjective f.ker g.range
    (((QuotientAddGroup.mk' _).comp fstKer).prod ((QuotientAddGroup.mk' _).comp sndKer)) ?_ ?_
  · rintro ⟨quotElem, hxMem⟩
    induction quotElem using QuotientAddGroup.induction_on with
    | H firstComponent2 =>
      induction hxMem using QuotientAddGroup.induction_on with
      | H y2 =>
        have hy : ((firstComponent2 : A), (y2 : B)) ∈ f.ker := by
          show f ((firstComponent2 : A), (y2 : B)) = 0
          rw [hf]
          exact Prod.ext (show f1 firstComponent2 = 0 from firstComponent2.2) (show f2 y2 = 0 from y2.2)
        exact ⟨⟨_, hy⟩, rfl⟩
  · intro x
    change ((QuotientAddGroup.mk (fstKer x) : f1.ker ⧸ g1.range.addSubgroupOf f1.ker),
      (QuotientAddGroup.mk (sndKer x) : f2.ker ⧸ g2.range.addSubgroupOf f2.ker)) = 0 ↔ _
    rw [Prod.mk_eq_zero, QuotientAddGroup.eq_zero_iff, QuotientAddGroup.eq_zero_iff,
      AddSubgroup.mem_addSubgroupOf, AddSubgroup.mem_addSubgroupOf]
    change ((∃ a, g1 a = (x : A × B).1) ∧ ∃ b, g2 b = (x : A × B).2) ↔
      ∃ c, g c = (x : A × B)
    constructor
    · rintro ⟨⟨a, ha⟩, ⟨b, hb⟩⟩
      exact ⟨(a, b), by rw [hg]; exact Prod.ext ha hb⟩
    · rintro ⟨⟨a, b⟩, h⟩
      rw [hg] at h
      exact ⟨⟨a, congrArg Prod.fst h⟩, ⟨b, congrArg Prod.snd h⟩⟩

theorem tateCohomology_prod_equiv {B : Type*} [AddCommGroup B] (σA : AddMonoid.End A) (sigmaMap2 : AddMonoid.End B)
    (σ : AddMonoid.End (A × B)) (hσ : ∀ x, σ x = (σA x.1, sigmaMap2 x.2)) (n : ℕ) :
    Nonempty (FixedPointsModNorm σ n ≃+ FixedPointsModNorm σA n × FixedPointsModNorm sigmaMap2 n) ∧ Nonempty (oddTateCohomology σ n ≃+ oddTateCohomology σA n × oddTateCohomology sigmaMap2 n) := by
  have h1 : ∀ x, (AddMonoidHom.fst A B) (σ x) = σA ((AddMonoidHom.fst A B) x) :=
    fun x => congrArg Prod.fst (hσ x)
  have h2 : ∀ x, (AddMonoidHom.snd A B) (σ x) = sigmaMap2 ((AddMonoidHom.snd A B) x) :=
    fun x => congrArg Prod.snd (hσ x)
  have hN : ∀ x, normSumEnd σ n x = (normSumEnd σA n x.1, normSumEnd sigmaMap2 n x.2) := fun x =>
    Prod.ext (intertwine_normSumEnd σ σA (AddMonoidHom.fst A B) h1 n x)
      (intertwine_normSumEnd σ sigmaMap2 (AddMonoidHom.snd A B) h2 n x)
  have hS : ∀ x, (1 - σ) x = ((1 - σA) x.1, (1 - sigmaMap2) x.2) := fun x =>
    Prod.ext (intertwine_one_sub σ σA (AddMonoidHom.fst A B) h1 x)
      (intertwine_one_sub σ sigmaMap2 (AddMonoidHom.snd A B) h2 x)
  exact ⟨nonempty_kerRangeQuotient_prod_equiv (1 - σA) (normSumEnd σA n) (1 - sigmaMap2) (normSumEnd sigmaMap2 n) (1 - σ) (normSumEnd σ n) hS hN,
    nonempty_kerRangeQuotient_prod_equiv (normSumEnd σA n) (1 - σA) (normSumEnd sigmaMap2 n) (1 - sigmaMap2) (normSumEnd σ n) (1 - σ) hN hS⟩

theorem tateCohomology_equiv_of_addEquiv {B : Type*} [AddCommGroup B] (σA : AddMonoid.End A) (sigmaMap2 : AddMonoid.End B)
    (n : ℕ) (e : A ≃+ B) (he : ∀ a, e (σA a) = sigmaMap2 (e a)) :
    Nonempty (FixedPointsModNorm σA n ≃+ FixedPointsModNorm sigmaMap2 n) ∧ Nonempty (oddTateCohomology σA n ≃+ oddTateCohomology sigmaMap2 n) := by
  have hN : ∀ a, e (normSumEnd σA n a) = normSumEnd sigmaMap2 n (e a) :=
    intertwine_normSumEnd σA sigmaMap2 e.toAddMonoidHom he n
  have hS : ∀ a, e ((1 - σA) a) = (1 - sigmaMap2) (e a) :=
    intertwine_one_sub σA sigmaMap2 e.toAddMonoidHom he
  exact ⟨nonempty_kerRangeQuotient_equiv (1 - σA) (normSumEnd σA n) (1 - sigmaMap2) (normSumEnd sigmaMap2 n) e hS hN,
    nonempty_kerRangeQuotient_equiv (normSumEnd σA n) (1 - σA) (normSumEnd sigmaMap2 n) (1 - sigmaMap2) e hN hS⟩

end CyclicCohomology

end RayNormReciprocity

end Deduction2
