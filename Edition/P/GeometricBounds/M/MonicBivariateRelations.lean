/- Reading edition
Constructs a monic bivariate polynomial relation of degree a in the second variable for
elements of a domain or Laurent series subalgebra that is finite of rank a over K[y].
-/

import P.GeometricBounds.F.FiltrationTheoremDependencies

noncomputable section

open scoped LaurentSeries

namespace ArithmeticCore.MilnorWood2.Genus2.LaurentFiltrations.MonicBivariateRelations
open ArithmeticCore.MilnorWood2.Genus2 MvPolynomial

private theorem exists_monic_relation_of_pid {B A : Type} [CommRing B] [IsDomain B] [IsPrincipalIdealRing B]
    [CommRing A] [Algebra B A] [Module.Finite B A] [Module.IsTorsionFree B A] (z : A) :
    ∃ c : ℕ → B, z ^ Module.finrank B A +
      ∑ j ∈ Finset.range (Module.finrank B A), algebraMap B A (c j) * z ^ j = 0 := by
  set p := (LinearMap.mulLeft B z).charpoly with hp
  have hmonic : p.Monic := LinearMap.charpoly_monic _
  have hdeg : p.natDegree = Module.finrank B A := by rw [hp, LinearMap.charpoly_natDegree]
  have hRoot5 : Polynomial.aeval z p = 0 := by
    have h1 := LinearMap.aeval_self_charpoly (LinearMap.mulLeft B z)
    have h2 : Polynomial.aeval (LinearMap.mulLeft B z) p = Algebra.lmul B A (Polynomial.aeval z p) := by
      rw [← Polynomial.aeval_algHom_apply]; rfl
    have h3 := congrArg (fun f : Module.End B A => f 1) (h2.symm.trans h1)
    simpa using h3
  refine ⟨p.coeff, ?_⟩
  rw [hmonic.as_sum, hdeg] at hRoot5
  simpa [Polynomial.aeval_X_pow, map_sum, Algebra.smul_def] using hRoot5

private theorem aeval_bivariate_monomial2 {K S : Type} [Field K] [CommRing S] [Algebra K S] (y z : S) (i j : ℕ)
    (c : K) : aeval ![y, z] (monomial (Finsupp.single 0 i + Finsupp.single 1 j) c) =
      algebraMap K S c * (y ^ i * z ^ j) := by
  rw [aeval_monomial, Finsupp.prod_add_index' (fun _ => pow_zero _) (fun _ _ _ => pow_add _ _ _)]
  simp [Finsupp.prod_single_index]

private theorem exists_monic_bivariate_relation {K A : Type} [Field K] [CommRing A] [IsDomain A] [Algebra K A]
    (y z : A) (a : ℕ) (hfin : Module.Finite (Algebra.adjoin K {y}) A)
    (hrank : Module.finrank (Algebra.adjoin K {y}) A = a) :
    ∃ L : MvPolynomial (Fin 2) K, (∀ m ∈ L.support, m 1 < a) ∧ aeval ![y, z] (X 1 ^ a + L) = 0 := by
  classical
  have hrange : ∀ x : Algebra.adjoin K {y}, ∃ q : Polynomial K, Polynomial.aeval y q = (x : A) := by
    intro x
    have hx : (x : A) ∈ (Polynomial.aeval (R := K) y).range := by
      rw [← Algebra.adjoin_singleton_eq_range_aeval K y]; exact x.2
    obtain ⟨q, hq⟩ := hx
    exact ⟨q, hq⟩
  let φ : Polynomial K →ₐ[K] Algebra.adjoin K {y} :=
    (Polynomial.aeval (R := K) y).codRestrict (Algebra.adjoin K {y}) (fun q => by
      rw [Algebra.adjoin_singleton_eq_range_aeval K y]; exact ⟨q, rfl⟩)
  have hφ : Function.Surjective φ := by
    intro x
    obtain ⟨q, hq⟩ := hrange x
    exact ⟨q, Subtype.ext hq⟩
  have : IsPrincipalIdealRing (Algebra.adjoin K {y}) := IsPrincipalIdealRing.of_surjective φ hφ
  have : Module.IsTorsionFree (Algebra.adjoin K {y}) A := Subalgebra.instIsTorsionFree' _
  obtain ⟨c, hc⟩ := exists_monic_relation_of_pid (B := Algebra.adjoin K {y}) (A := A) z
  rw [hrank] at hc
  choose q hq using hrange
  refine ⟨∑ j ∈ Finset.range a, ∑ i ∈ Finset.range ((q (c j)).natDegree + 1),
    monomial (Finsupp.single 0 i + Finsupp.single 1 j) ((q (c j)).coeff i), ?_, ?_⟩
  · intro m hm
    obtain ⟨j, hj, hm⟩ := Finset.mem_biUnion.1 (support_sum hm)
    obtain ⟨i, -, hm⟩ := Finset.mem_biUnion.1 (support_sum hm)
    rw [Finset.mem_singleton.1 (support_monomial_subset hm)]
    simpa using Finset.mem_range.1 hj
  · rw [← hc, map_add, map_pow, aeval_X, map_sum]
    congr 1
    refine Finset.sum_congr rfl fun j _ => ?_
    rw [show algebraMap (Algebra.adjoin K {y}) A (c j) = (c j : A) from rfl, ← hq (c j),
      Polynomial.aeval_def, Polynomial.eval₂_eq_sum_range, map_sum, Finset.sum_mul]
    refine Finset.sum_congr rfl fun i _ => ?_
    rw [aeval_bivariate_monomial2, mul_assoc]

theorem exists_laurent_bivariate_relation {K : Type} [Field K] (A : Subalgebra K K⸨X⸩) (y z : A) (a : ℕ)
    (hfin : Module.Finite (Algebra.adjoin K {y}) A) (hrank : Module.finrank (Algebra.adjoin K {y}) A = a) :
    ∃ L : MvPolynomial (Fin 2) K, (∀ m ∈ L.support, m 1 < a) ∧
      aeval ![(y : K⸨X⸩), (z : K⸨X⸩)] (X 1 ^ a + L) = 0 := by
  obtain ⟨L, hL, h⟩ := exists_monic_bivariate_relation y z a hfin hrank
  refine ⟨L, hL, ?_⟩
  have hWitness : (![(y : K⸨X⸩), (z : K⸨X⸩)] : Fin 2 → K⸨X⸩) = fun i => A.val (![y, z] i) := by
    funext i; fin_cases i <;> rfl
  rw [hWitness, ← comp_aeval_apply, h, map_zero]

end ArithmeticCore.MilnorWood2.Genus2.LaurentFiltrations.MonicBivariateRelations
