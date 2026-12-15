/- Reading edition
Constructs p-adic embeddings above finite places, bounds products of residue cardinalities
and proves that inertia fixes roots of unity of order prime to the residue characteristic.
-/

import Mathlib.RepresentationTheory.Basic
import P.ExplicitBounds.A.AlgebraicClosureOfRationalsGaloisFacts
import P.ExplicitBounds.P.PadicRootsOfUnityAndNormDescent

section
open ArithBounds.Embedding6
namespace ArithBounds.AbelianVariety2

open NumberField
variable {K : AlgebraicIntermediateField} [NumberField K]

theorem nonempty_padic_embedding_above (w : IndexSet K) : Nonempty (PadicEmbeddingAbove w) := by
  have := w.isMaximal
  obtain ⟨p, -, -, hAux3, hp, -⟩ := Ideal.exists_prime_and_absNorm_eq_pow w.asIdeal
  have := Fact.mk hp
  have : Algebra.IsAlgebraic ℚ RationalAlgebraicClosure := AlgebraicClosure.isAlgebraic ℚ
  let e : RationalAlgebraicClosure →+* PadicAlgCl p :=
    (IsAlgClosed.lift : RationalAlgebraicClosure →ₐ[ℚ] PadicAlgCl p).toRingHom
  obtain ⟨Q, h1, h2⟩ :=
    Ideal.exists_ideal_over_maximal_of_isIntegral (S := 𝓞 RationalAlgebraicClosure) w.asIdeal (by
    rw [(RingHom.injective_iff_ker_eq_bot _).1 (FaithfulSMul.algebraMap_injective (𝓞 K)
      (𝓞 RationalAlgebraicClosure))]
    exact bot_le)
  have key : ∀ R : Ideal (𝓞 RationalAlgebraicClosure), R.IsPrime → (p : 𝓞 RationalAlgebraicClosure) ∈ R → ∀ n : ℤ,
      (n : 𝓞 RationalAlgebraicClosure) ∈ R ↔ (p : ℤ) ∣ n := fun R h5 h6 n => by
    have h3 : (Ideal.span {(p : ℤ)}).IsMaximal := Int.ideal_span_isMaximal_of_prime p
    have h4 := h3.eq_of_le (Ideal.IsPrime.under ℤ R).ne_top
      ((Ideal.span_singleton_le_iff_mem _).2 (by simpa [Ideal.mem_comap] using h6))
    rw [← Ideal.mem_span_singleton, h4, Ideal.mem_comap, eq_intCast]
  have m1 : (p : 𝓞 RationalAlgebraicClosure) ∈ IndexSet.openUnitIdeal e := by
    change ‖e ((p : 𝓞 RationalAlgebraicClosure) : RationalAlgebraicClosure)‖ < 1
    rw [show ((p : 𝓞 RationalAlgebraicClosure) : RationalAlgebraicClosure) = p from map_natCast
      (algebraMap (𝓞 RationalAlgebraicClosure) RationalAlgebraicClosure) p, map_natCast,
      torsionInput.norm_natCast_lt_one_iff_dvd]
  have rho_inv_mul_rho : (p : 𝓞 RationalAlgebraicClosure) ∈ Q := by rwa [← h2, Ideal.mem_comap, map_natCast] at hAux3
  obtain ⟨g, hg⟩ := exists_galois_conj_of_primes_same_under ℚ (IndexSet.openUnitIdeal e) Q (Ideal.ext fun x => by
    obtain ⟨n, rfl⟩ := Rat.ringOfIntegersEquiv.symm.surjective x
    rw [Ideal.mem_comap, Ideal.mem_comap, eq_intCast, map_intCast, key _ inferInstance m1,
      key _ h1.isPrime rho_inv_mul_rho])
  exact ⟨⟨p, e.comp (g : RationalAlgebraicClosure →+* RationalAlgebraicClosure), fun z => by
    rw [← h2, Ideal.mem_comap, hg]; rfl⟩⟩

theorem PadicEmbeddingAbove.factor_membership_iff_prime_dvd {w : IndexSet K} (E : PadicEmbeddingAbove w) (n : ℤ) :
    PlaceDividesInt w n ↔ (E.p : ℤ) ∣ n := by
  rw [PlaceDividesInt, E.above, show (((n : 𝓞 K) : K) : RationalAlgebraicClosure) = n from map_intCast
    (algebraMap (𝓞 K) RationalAlgebraicClosure) n,
    map_intCast, IndexSet.norm_intCast_eq_padic, Padic.norm_intCast_lt_one_iff]

theorem exists_places_prod_residue_card_le {n : ℕ} (hn : n ≠ 0) :
    ∃ S : Finset (IndexSet K), (∀ w, w ∈ S ↔ PlaceDividesInt w n) ∧
    ∏ w ∈ S, residueCard w ≤ n ^ Module.finrank ℚ K := by
  have n0 : Ideal.span {(n : 𝓞 K)} ≠ 0 := by
    rw [Ne, Ideal.zero_eq_bot, Ideal.span_singleton_eq_bot]; exact_mod_cast hn
  have fin := Ideal.finite_factors n0
  have mem (w : IndexSet K) : w ∈ fin.toFinset ↔ w.asIdeal ∣ Ideal.span {(n : 𝓞 K)} := by simp
  refine ⟨fin.toFinset, fun w => by
    rw [mem, Ideal.dvd_span_singleton, PlaceDividesInt, Int.cast_natCast], ?_⟩
  have d : ∏ w ∈ fin.toFinset, w.asIdeal ∣ Ideal.span {(n : 𝓞 K)} :=
    Finset.prod_dvd_of_coprime (fun v _ w _ h => v.isCoprime_of_ne w h) fun w hw => (mem w).1 hw
  have e := map_dvd Ideal.absNorm d
  rw [map_prod, Ideal.absNorm_span_natCast, RingOfIntegers.rank] at e
  exact Nat.le_of_dvd (Nat.pow_pos (Nat.pos_of_ne_zero hn)) e

end ArithBounds.AbelianVariety2

end

section
open ArithBounds.Embedding6
namespace ArithBounds.AbelianVariety2

open NumberField
variable {K : AlgebraicIntermediateField} [NumberField K]

theorem finite_places_norm_lt_one2 {c : RationalAlgebraicClosure} (hc : IsIntegral ℤ c) (h0 : c ≠ 0) :
    {w : IndexSet K | ∃ E : PadicEmbeddingAbove w, ‖E.e c‖ < 1}.Finite := by
  obtain ⟨c, rfl⟩ : ∃ x : 𝓞 RationalAlgebraicClosure, (x : RationalAlgebraicClosure) = c := ⟨⟨c, hc⟩, rfl⟩
  have h1 : c ≠ 0 := fun h => h0 (by rw [h]; rfl)
  obtain ⟨r, hr, d, hd⟩ := (Algebra.IsIntegral.isIntegral (R := ℤ) c).isAlgebraic.exists_nonzero_dvd
    (mem_nonZeroDivisors_of_ne_zero h1)
  obtain ⟨T, hT, -⟩ := exists_places_prod_residue_card_le (K := K) (Int.natAbs_ne_zero.2 hr)
  refine T.finite_toSet.subset fun w ⟨E, hE⟩ => (hT w).2 ?_
  rw [E.factor_membership_iff_prime_dvd, Int.dvd_natAbs, ← Padic.norm_intCast_lt_one_iff,
    ← IndexSet.norm_intCast_eq_padic,
    ← map_intCast E.e, ← map_intCast (algebraMap (𝓞 RationalAlgebraicClosure) RationalAlgebraicClosure),
      ← eq_intCast (algebraMap ℤ (𝓞 RationalAlgebraicClosure)),
    hd, map_mul, map_mul, norm_mul]
  exact mul_lt_one_of_nonneg_of_lt_one_left (norm_nonneg _) hE
    (IndexSet.norm_integer_le_one2 E.e d)

theorem finite_places_inertia_moves2 (z : RationalAlgebraicClosure) :
    {w : IndexSet K | ∃ g, IsInertiaElement2 w g ∧ g.1 z ≠ z}.Finite := by
  have alg : IsAlgebraic ℤ z :=
    (IsFractionRing.isAlgebraic_iff ℤ ℚ RationalAlgebraicClosure).2
      ((AlgebraicClosure.isAlgebraic ℚ).isAlgebraic z)
  obtain ⟨m, hm, ha⟩ := alg.exists_integral_multiple
  rw [zsmul_eq_mul] at ha
  obtain ⟨P, hP, hPa⟩ := id ha
  have fin : {b : RationalAlgebraicClosure | (IsIntegral ℤ b ∧ b ≠ m * z) ∧ Polynomial.aeval b P = 0}.Finite :=
    (P.rootSet_finite RationalAlgebraicClosure).subset fun b hb => (hP.mem_rootSet).2 hb.2
  refine (fin.biUnion fun b hb =>
    finite_places_norm_lt_one2 (K := K) (hb.1.1.sub ha) (sub_ne_zero.2 hb.1.2)).subset ?_
  rintro w ⟨g, ⟨E, hg⟩, hz⟩
  refine Set.mem_biUnion (x := g.1 (m * z)) ⟨⟨ha.map (g.1 : RationalAlgebraicClosure →+* RationalAlgebraicClosure).toIntAlgHom,
    ?_⟩, ?_⟩
    ⟨E, by simpa using hg _ (IndexSet.norm_le_one_of_integral2 (ha.map E.e.toIntAlgHom))⟩
  · rw [map_mul, map_intCast]
    exact fun h => hz (mul_left_cancel₀ (Int.cast_ne_zero.2 hm) h)
  · exact (Polynomial.aeval_algHom_apply (g.1 : RationalAlgebraicClosure →+* RationalAlgebraicClosure).toIntAlgHom _ P).trans
      ((congrArg _ hPa).trans (map_zero _))

theorem finite_places_inertia_outside_fixer {N : Subgroup (absoluteFixingGroup K)} (ho : ContainsFiniteSetFixer N) :
    {w : IndexSet K | ∃ g, IsInertiaElement2 w g ∧ g ∉ N}.Finite := by
  obtain ⟨S, hS⟩ := ho
  refine (S.finite_toSet.biUnion fun z _ => finite_places_inertia_moves2 (K := K) z).subset ?_
  rintro w ⟨g, hg, hN⟩
  by_contra h
  exact hN (hS g fun z hz => by_contra fun e => h (Set.mem_biUnion hz ⟨g, hg, e⟩))

end ArithBounds.AbelianVariety2

end

section
open ArithBounds.Embedding6
namespace ArithBounds.AbelianVariety2

open NumberField
variable {K : AlgebraicIntermediateField}
section
variable {R M M' Γ : Type} [CommRing R] [AddCommGroup M] [Module R M] [AddCommGroup M']
    [Module R M']
  [Group Γ] {ρ : Representation R (absoluteFixingGroup K) M} {ρ' : Representation R (absoluteFixingGroup K) M'}
  {e : M →+ M' →+ Additive RationalAlgebraicClosureˣ} {i : Γ →* absoluteFixingGroup K}
variable [NumberField K] [Finite M] {w : IndexSet K} {E : PadicEmbeddingAbove w}

theorem finite_places_inertia_not_in_subgroup {N : Subgroup (absoluteFixingGroup K)} (ho : ContainsFiniteSetFixer N) :
    {w : IndexSet K | ∃ g, IsInertiaElement2 w g ∧ g ∉ N}.Finite :=
  finite_places_inertia_outside_fixer ho

end

end ArithBounds.AbelianVariety2

end

section
open ArithBounds.Embedding6
namespace ArithBounds.AbelianVariety2

open NumberField
variable {K : AlgebraicIntermediateField}
variable [NumberField K] {w : IndexSet K}

theorem residue_power_action_on_roots_unity (E : PadicEmbeddingAbove w) {N q : ℕ} (hw : ¬ PlaceDividesInt w N)
    {g : RingAut RationalAlgebraicClosure} (hg : IsResiduePowerAction E.e q g)
    {z : RationalAlgebraicClosure} (hz : z ^ N = 1) : g z = z ^ q := by
  rw [E.factor_membership_iff_prime_dvd, Int.natCast_dvd_natCast] at hw
  by_contra e
  have h1 := hg z (IndexSet.norm_eq_one_of_prime_to_p_root hw (by rw [← map_pow, hz, map_one])).le
  rw [map_sub] at h1
  exact (IndexSet.one_le_norm_sub_of_distinct_roots2 hw (by rw [← map_pow, ← map_pow, hz, map_one, map_one])
    (by rw [← map_pow, pow_right_comm, hz, one_pow, map_one])
    fun e' => e (E.e.injective e')).not_gt h1

end ArithBounds.AbelianVariety2

end

section
open ArithBounds.Embedding6
namespace ArithBounds.AbelianVariety2

open NumberField
variable {K : AlgebraicIntermediateField} [NumberField K] {w : IndexSet K}

theorem inertia_fixes_root_of_unity2 (E : PadicEmbeddingAbove w) {N : ℕ} (hw : ¬ PlaceDividesInt w N)
    {g : absoluteFixingGroup K} (hg : E.IsInertialAt g) {z : RationalAlgebraicClosure}
    (hz : z ^ N = 1) : g.1 z = z := by
  simpa using residue_power_action_on_roots_unity E hw hg hz

end ArithBounds.AbelianVariety2

end

section
open ArithBounds.Embedding6
namespace ArithBounds.AbelianVariety2

open NumberField IsDedekindDomain WithZero
variable {K : AlgebraicIntermediateField} [NumberField K] {w : IndexSet K}

theorem place_of_embedding_above (E : PadicEmbeddingAbove w) :
    IndexSet.primeOfPadicEmbedding (E.e.comp (algebraMap K RationalAlgebraicClosure)) = w :=
  HeightOneSpectrum.ext (Ideal.ext fun z => (E.above z).symm)

theorem valuation_le_one_iff_norm_le_one2 (E : PadicEmbeddingAbove w) {a : K} :
    w.valuation K a ≤ 1 ↔ ‖E.e a‖ ≤ 1 := by
  have := IndexSet.val_le_one_iff_norm_le_one (E.e.comp (algebraMap K RationalAlgebraicClosure)) (z := a)
  rwa [place_of_embedding_above] at this

end ArithBounds.AbelianVariety2

end
