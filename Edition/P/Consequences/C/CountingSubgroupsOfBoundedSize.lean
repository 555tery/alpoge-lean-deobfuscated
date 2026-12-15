/- Reading edition
Counts bounded integer polynomials by their coefficient tables and constructs a finite
family containing every subgroup satisfying the size condition, with an explicit iterated
growth bound.
-/

module
public import P.Consequences.E.EffectiveSubgroupAndCosetBounds
public import P.Consequences.F.FinitePrimesOverCoordinateRelations
public import P.Vojta.G.GrowthIterationAndJumpClosure
public import Mathlib.FieldTheory.IsAlgClosed.AlgebraicClosure

@[expose] public section

noncomputable section
namespace ArithmeticResults.LogCotangent2
open MvPolynomial ArithmeticCore.V.Vojta

namespace SizedSubgroupCounting

section Count
variable {σ : Type} [Fintype σ] {e : ℕ}

private def boundedExponentFinsupp (v : σ → Fin (e + 1)) : σ →₀ ℕ := Finsupp.equivFunOnFinite.symm fun i => v i

private theorem exists_bounded_exponent_of_support {H : MvPolynomial σ ℤ} (hH : Bounded2 e H) {a : σ →₀ ℕ} (ha : a ∈ H.support) :
    ∃ v : σ → Fin (e + 1), boundedExponentFinsupp v = a :=
  ⟨fun i => ⟨a i, Nat.lt_succ_of_le ((Finsupp.le_degree i a).trans ((le_totalDegree ha).trans hH.1))⟩,
    Finsupp.ext fun i => by simp [boundedExponentFinsupp]⟩

private theorem coeff_nat_abs_le_two_pow_of_bounded {H : MvPolynomial σ ℤ} (hH : Bounded2 e H) (a : σ →₀ ℕ) :
    (H.coeff a).natAbs ≤ 2 ^ e := by
  by_cases ha : a ∈ H.support
  · exact (Finset.single_le_sum (fun _ _ => Nat.zero_le _) ha).trans hH.2
  · simp [notMem_support_iff.1 ha]

private theorem bounded_poly_ext_on_box {H H' : MvPolynomial σ ℤ} (hH : Bounded2 e H) (hOneLeH3 : Bounded2 e H')
    (h : ∀ v : σ → Fin (e + 1), H.coeff (boundedExponentFinsupp v) = H'.coeff (boundedExponentFinsupp v)) : H = H' := by
  ext a
  by_cases ha : a ∈ H.support
  · obtain ⟨v, rfl⟩ := exists_bounded_exponent_of_support hH ha
    exact h v
  by_cases ha' : a ∈ H'.support
  · obtain ⟨v, rfl⟩ := exists_bounded_exponent_of_support hOneLeH3 ha'
    exact h v
  rw [notMem_support_iff.1 ha, notMem_support_iff.1 ha']

private theorem coeff_mem_bounded_interval {H : MvPolynomial σ ℤ} (hH : Bounded2 e H) (v : σ → Fin (e + 1)) :
    H.coeff (boundedExponentFinsupp v) ∈ Finset.Icc (-(2 ^ e : ℤ)) (2 ^ e) := by
  have := coeff_nat_abs_le_two_pow_of_bounded hH (boundedExponentFinsupp v)
  exact Finset.mem_Icc.2 (abs_le.1 (by rw [Int.abs_eq_natAbs]; exact_mod_cast this))

private theorem finite_bounded_polynomials3 (σ : Type) [Fintype σ] (e : ℕ) :
    {H : MvPolynomial σ ℤ | Bounded2 e H}.Finite :=
  Set.Finite.of_injOn (f := fun H v => H.coeff (boundedExponentFinsupp v))
    (t := Set.univ.pi fun _ : σ → Fin (e + 1) => (Finset.Icc (-(2 ^ e : ℤ)) (2 ^ e) : Set ℤ))
    (fun H hH v _ => coeff_mem_bounded_interval hH v) (fun H hH H' hOneLeH3 h => bounded_poly_ext_on_box hH hOneLeH3 (congrFun h))
    (Set.Finite.pi fun _ => Finset.finite_toSet _)

private theorem card_bounded_polynomials_le :
    (finite_bounded_polynomials3 σ e).toFinset.card ≤ (2 * 2 ^ e + 1) ^ (e + 1) ^ Fintype.card σ := by
  classical
  calc (finite_bounded_polynomials3 σ e).toFinset.card
      ≤ (Fintype.piFinset fun _ : σ → Fin (e + 1) => Finset.Icc (-(2 ^ e : ℤ)) (2 ^ e)).card := by
        refine Finset.card_le_card_of_injOn (fun H v => H.coeff (boundedExponentFinsupp v)) (fun H hH => ?_)
          (fun H hH H' hOneLeH3 h => ?_)
        · exact Fintype.mem_piFinset.2 fun v => coeff_mem_bounded_interval ((Set.Finite.mem_toFinset
            (finite_bounded_polynomials3 σ e)).1 hH) v
        · exact bounded_poly_ext_on_box ((Set.Finite.mem_toFinset (finite_bounded_polynomials3 σ e)).1 hH)
            ((Set.Finite.mem_toFinset (finite_bounded_polynomials3 σ e)).1 hOneLeH3) (congrFun h)
    _ = (2 * 2 ^ e + 1) ^ (e + 1) ^ Fintype.card σ := by
        rw [Fintype.card_piFinset, Finset.prod_const, Finset.card_univ, Fintype.card_fun, Fintype.card_fin,
          Int.card_Icc]
        congr 1
        have h : ((2 : ℤ) ^ e) = ((2 ^ e : ℕ) : ℤ) := by push_cast; rfl
        rw [h]
        omega

end Count

private theorem aeval_smul_of_homogeneous {R S σ : Type} [CommSemiring R] [CommSemiring S] [Algebra R S]
    [Fintype σ] {p : MvPolynomial σ R} {e : ℕ} (hp : p.IsHomogeneous e) (u : S) (x : σ → S) :
    aeval (u • x) p = u ^ e * aeval x p := by
  classical
  simp only [aeval_eq_eval₂Hom, coe_eval₂Hom, eval₂_eq', Finset.mul_sum]
  refine Finset.sum_congr rfl fun d hd => ?_
  have hdeg : ∑ i, d i = e := by
    have := hp (mem_support_iff.mp hd)
    simpa [Finsupp.weight_apply, Finsupp.sum_fintype] using this
  simp only [Pi.smul_apply, smul_eq_mul, mul_pow, Finset.prod_mul_distrib, Finset.prod_pow_eq_pow_sum, hdeg]
  ring

private theorem map_aeval_int {S S' σ F : Type} [CommRing S] [CommRing S'] [Algebra ℤ S] [Algebra ℤ S']
    [FunLike F S S'] [RingHomClass F S S'] (φ : F) (x : σ → S) (H : MvPolynomial σ ℤ) :
    φ (aeval x H) = aeval (fun i => φ (x i)) H := by
  induction H using MvPolynomial.induction_on with
  | C a => simp
  | add p q hp hq => simp [hp, hq]
  | mul_X p i hp => simp [hp]

variable {E : Type} [Field E] {r : ℕ} (T : Finset (Fin (r + 1)))

private theorem specialized_natDegree_le_totalDegree (H : MvPolynomial (Option T) ℤ) :
    (FiniteRelationFamilies.univariateRelation (E := E) T H).natDegree ≤ H.totalDegree := by
  have : (aeval (fun o : Option T => o.elim Polynomial.X fun t =>
      Polynomial.C (algebraMap (MvPolynomial T E) (FractionRing (MvPolynomial T E)) (X t))) :
        MvPolynomial (Option T) ℤ →ₐ[ℤ] Polynomial (FractionRing (MvPolynomial T E))).toRingHom =
      (Polynomial.mapRingHom (aeval fun t : T =>
        algebraMap (MvPolynomial T E) (FractionRing (MvPolynomial T E)) (X t) :
          MvPolynomial T ℤ →ₐ[ℤ] FractionRing (MvPolynomial T E)).toRingHom).comp
        (optionEquivLeft ℤ T).toAlgHom.toRingHom := by
    refine MvPolynomial.ringHom_ext' (RingHom.ext_int _ _) fun o => ?_
    cases o <;> simp
  rw [FiniteRelationFamilies.univariateRelation]
  refine (congrArg Polynomial.natDegree (RingHom.congr_fun this H)).trans_le ?_
  exact Polynomial.natDegree_map_le.trans
    ((natDegree_optionEquivLeft (p := H)).trans_le (degreeOf_le_totalDegree H none))

private theorem count_bound_le_growth_iterate {Γ : ℕ → ℕ} (hΓ : Good Γ) (g : ℕ) :
    2 ^ g * (((2 * 2 ^ g + 1) ^ (g + 1) ^ (g + 1)) ^ g * g ^ g) ≤ Γ^[6] g := by
  have h0 : g ≤ Γ^[0] g := le_rfl
  have hc : 2 * 2 ^ g + 1 ≤ Γ^[1] g := by
    have h1 : (g + 2) ^ (g + 2) ≤ Γ g := hΓ.2 g
    have h2 : 2 ^ (g + 2) ≤ (g + 2) ^ (g + 2) := Nat.pow_le_pow_left (by omega) _
    have h4 : 2 ^ (g + 2) = 4 * 2 ^ g := by rw [pow_add]; ring
    have h5 : 0 < 2 ^ g := by positivity
    show _ ≤ Γ g
    omega
  have hg1 : g + 1 ≤ Γ^[1] g := by
    have := hΓ.add_two_le_growth g
    show _ ≤ Γ g
    omega
  have he : (g + 1) ^ (g + 1) ≤ Γ^[2] g := hΓ.twice_pow_le hg1 hg1
  have hN : (2 * 2 ^ g + 1) ^ (g + 1) ^ (g + 1) ≤ Γ^[3] g := hΓ.twice_pow_le (hΓ.up hc (by norm_num)) he
  have hNLe3 : ((2 * 2 ^ g + 1) ^ (g + 1) ^ (g + 1)) ^ g ≤ Γ^[4] g := hΓ.twice_pow_le hN (hΓ.up h0 (by norm_num))
  have hgg : g ^ g ≤ Γ^[1] g := hΓ.twice_pow_le h0 h0
  have hProdBound : ((2 * 2 ^ g + 1) ^ (g + 1) ^ (g + 1)) ^ g * g ^ g ≤ Γ^[5] g :=
    hΓ.val_prod_le_add hNLe3 (hΓ.up hgg (by norm_num))
  have h2 : 2 ^ g ≤ Γ^[1] g := hΓ.two_pow_le_growth h0
  exact hΓ.val_prod_le_add (hΓ.up h2 (by norm_num)) hProdBound

end SizedSubgroupCounting

open FiniteRelationFamilies SizedSubgroupCounting in
theorem exists_finset_cover_sized_subgroups {Γ : ℕ → ℕ} (hΓ : Good Γ) {k : Type} [Field k] [CharZero k] {r : ℕ} {ι : Type}
    {ρ : ι → MvPolynomial (Fin (r + 1)) k} {ω : importedLogForms ρ} (G : ω.importedGroupLaw) {g : ℕ} (hr : r + 1 ≤ g)
    (E : Type) [Field E] [Algebra k E] :
    ∃ S : Finset (AddSubgroup (G.RationalPoint2 E)), S.card ≤ Γ^[9] g ∧ ∀ H, G.SizedSubgroup2 g H → H ∈ S := by
  haveI : CharZero E := charZero_of_injective_algebraMap (algebraMap k E).injective
  classical
  let zeroSet : Ideal (MvPolynomial (Fin (r + 1)) E) → Set (G.RationalPoint2 E) := fun J =>
    {p | ∀ (q : MvPolynomial (Fin (r + 1)) E) (e : ℕ), q.IsHomogeneous e → q ∈ J → aeval p.1.rep q = 0}
  let B : (T : Finset (Fin (r + 1))) → Finset (MvPolynomial (Option T) ℤ) := fun T =>
    (finite_bounded_polynomials3 (Option T) g).toFinset
  let roots : (T : Finset (Fin (r + 1))) → (Fin (r + 1) → MvPolynomial (Option T) ℤ) →
      Finset (Fin (r + 1) → AlgebraicClosure (FractionRing (MvPolynomial T E))) := fun T hs =>
    Fintype.piFinset fun l =>
      ((univariateRelation (E := E) T (hs l)).aroots (AlgebraicClosure (FractionRing (MvPolynomial T E)))).toFinset
  let genericPointMap : (T : Finset (Fin (r + 1))) → (Fin (r + 1) → AlgebraicClosure (FractionRing (MvPolynomial T E))) →
      Ideal (MvPolynomial (Fin (r + 1)) E) := fun T α =>
    (RingHom.ker (eval₂Hom (algebraMap (FractionRing (MvPolynomial T E))
      (AlgebraicClosure (FractionRing (MvPolynomial T E)))) α)).comap
        (MvPolynomial.map (algebraMap E (FractionRing (MvPolynomial T E))))
  let inner : Finset (Fin (r + 1)) → Finset (Set (G.RationalPoint2 E)) := fun T =>
    (Fintype.piFinset fun _ : Fin (r + 1) => B T).biUnion fun hs =>
      (roots T hs).image fun α => zeroSet (genericPointMap T α)
  let Sets : Finset (Set (G.RationalPoint2 E)) := Finset.univ.biUnion inner
  set N := (2 * 2 ^ g + 1) ^ (g + 1) ^ (g + 1)
  have hg : 1 ≤ g := by omega
  have hNPos : 1 ≤ N := Nat.one_le_iff_ne_zero.2 (by positivity)
  have hinner : ∀ T, (inner T).card ≤ N ^ g * g ^ g := fun T => by
    have hroots : ∀ hs ∈ Fintype.piFinset fun _ : Fin (r + 1) => B T, (roots T hs).card ≤ g ^ (r + 1) :=
      fun hs hNormAux2 => by
      rw [Fintype.card_piFinset]
      calc ∏ l, ((univariateRelation (E := E) T (hs l)).aroots _).toFinset.card ≤ ∏ _l : Fin (r + 1), g :=
            Finset.prod_le_prod fun l _ =>
              (Multiset.toFinset_card_le _).trans ((Polynomial.card_roots' _).trans
                (Polynomial.natDegree_map_le.trans ((specialized_natDegree_le_totalDegree T (hs l)).trans
                  ((Set.Finite.mem_toFinset (finite_bounded_polynomials3 (Option T) g)).1
                    (Fintype.mem_piFinset.1 hNormAux2 l)).1)))
        _ = g ^ (r + 1) := by rw [Finset.prod_const, Finset.card_univ, Fintype.card_fin]
    have hB : (B T).card ≤ N := by
      refine card_bounded_polynomials_le.trans (Nat.pow_le_pow_right (by omega) (Nat.pow_le_pow_right (by omega) ?_))
      have := T.card_le_univ
      simp only [Fintype.card_option, Fintype.card_coe, Fintype.card_fin] at this ⊢
      omega
    calc (inner T).card
        ≤ ∑ hs ∈ Fintype.piFinset (fun _ : Fin (r + 1) => B T), ((roots T hs).image _).card :=
          Finset.card_biUnion_le
      _ ≤ ∑ _hs ∈ Fintype.piFinset (fun _ : Fin (r + 1) => B T), g ^ (r + 1) :=
          Finset.sum_le_sum fun hs hNormAux2 => Finset.card_image_le.trans (hroots hs hNormAux2)
      _ = (B T).card ^ (r + 1) * g ^ (r + 1) := by
          rw [Finset.sum_const, smul_eq_mul, Fintype.card_piFinset, Finset.prod_const, Finset.card_univ,
            Fintype.card_fin]
      _ ≤ N ^ g * g ^ g := Nat.mul_le_mul
          ((Nat.pow_le_pow_left hB _).trans (Nat.pow_le_pow_right hNPos hr))
          (Nat.pow_le_pow_right hg hr)
  have hSetsCard : Sets.card ≤ Γ^[9] g := by
    calc Sets.card ≤ ∑ T, (inner T).card := Finset.card_biUnion_le
      _ ≤ ∑ _T : Finset (Fin (r + 1)), N ^ g * g ^ g := Finset.sum_le_sum fun T _ => hinner T
      _ = 2 ^ (r + 1) * (N ^ g * g ^ g) := by
          rw [Finset.sum_const, smul_eq_mul, Finset.card_univ, Fintype.card_finset, Fintype.card_fin]
      _ ≤ 2 ^ g * (N ^ g * g ^ g) := Nat.mul_le_mul_right _ (Nat.pow_le_pow_right (by norm_num) hr)
      _ ≤ Γ^[6] g := count_bound_le_growth_iterate hΓ g
      _ ≤ Γ^[9] g := hΓ.iterate_growth_le_tower (by norm_num) le_rfl
  refine ⟨Sets.preimage (fun H : AddSubgroup (G.RationalPoint2 E) => (H : Set (G.RationalPoint2 E)))
    (SetLike.coe_injective.injOn), ?_, fun H hH => ?_⟩
  · refine le_trans (Finset.card_le_card_of_injOn (fun H : AddSubgroup (G.RationalPoint2 E) => (H : Set (G.RationalPoint2 E)))
      (fun H hH => Finset.mem_preimage.1 hH) SetLike.coe_injective.injOn) hSetsCard
  rw [Finset.mem_preimage]
  obtain ⟨L, _, _, _, _, δ, o, b, T, hb, -, hind, hsize, hmem⟩ := hH
  choose hs hNonzero hBounded3 homogeneousEvaluation using hsize
  have hg' : Function.Injective (aeval fun t : T => b t : MvPolynomial T E →ₐ[E] L) :=
    algebraicIndependent_iff_injective_aeval.1 hind
  set φ := IsFractionRing.liftAlgHom (K := FractionRing (MvPolynomial T E)) hg' with hφ
  set ψ := eval₂Hom (φ : FractionRing (MvPolynomial T E) →+* L) b with hψ
  have hPhiAux3 : ∀ t : T, φ (algebraMap (MvPolynomial T E) (FractionRing (MvPolynomial T E)) (X t)) = b t := fun t => by
    simp [hφ, IsFractionRing.liftAlgHom_apply, IsFractionRing.lift_algebraMap]
  have hcomap : (RingHom.ker ψ).comap (MvPolynomial.map (algebraMap E (FractionRing (MvPolynomial T E)))) =
      RingHom.ker (aeval b : MvPolynomial (Fin (r + 1)) E →ₐ[E] L) := by
    ext q
    simp only [Ideal.mem_comap, RingHom.mem_ker, RingHom.coe_coe]
    rw [hψ, coe_eval₂Hom, eval₂_map, AlgHom.comp_algebraMap, aeval_def]
  have hrel : coordinateRelationIdeal T hs ≤ RingHom.ker ψ := by
    refine Ideal.span_le.2 ?_
    rintro _ ⟨l, rfl⟩
    rw [SetLike.mem_coe, RingHom.mem_ker]
    simp only [genericRelation]
    rw [map_aeval_int]
    convert homogeneousEvaluation l using 3
    funext o
    cases o <;> simp [hψ, hPhiAux3]
  set K := FractionRing (MvPolynomial T E)
  set P := RingHom.ker ψ with hP
  haveI : P.IsPrime := RingHom.ker_isPrime ψ
  have hPointNondeg : ∀ l, Polynomial.aeval (Ideal.Quotient.mk P (X l)) (univariateRelation T (hs l)) = 0 := fun l => by
    rw [← Ideal.Quotient.mkₐ_eq_mk K, Polynomial.aeval_algHom_apply, ← relation_poly_eq_aeval_univariate,
      Ideal.Quotient.mkₐ_eq_mk]
    exact Ideal.Quotient.eq_zero_iff_mem.2 (hrel (Ideal.subset_span ⟨l, rfl⟩))
  haveI : Algebra.IsIntegral K (MvPolynomial (Fin (r + 1)) K ⧸ P) := ⟨fun a => by
    obtain ⟨p, rfl⟩ := Ideal.Quotient.mk_surjective a
    induction p using MvPolynomial.induction_on with
    | C c =>
      have := isIntegral_algebraMap (R := K) (A := MvPolynomial (Fin (r + 1)) K ⧸ P) (x := c)
      rwa [← Ideal.Quotient.mk_algebraMap, MvPolynomial.algebraMap_eq] at this
    | add p q hp hq => rw [map_add]; exact hp.add hq
    | mul_X p l hp =>
      rw [map_mul]
      exact hp.mul (IsAlgebraic.isIntegral ⟨univariateRelation T (hs l), univariate_relation_ne_zero T (hNonzero l), hPointNondeg l⟩)⟩
  haveI : IsDomain (MvPolynomial (Fin (r + 1)) K ⧸ P) := Ideal.Quotient.isDomain P
  haveI : Module.IsTorsionFree K (MvPolynomial (Fin (r + 1)) K ⧸ P) :=
    Module.isTorsionFree_iff_algebraMap_injective.2 (algebraMap K _).injective
  haveI : Module.IsTorsionFree K (AlgebraicClosure K) :=
    Module.isTorsionFree_iff_algebraMap_injective.2 (algebraMap K _).injective
  let f := IsAlgClosed.lift (M := AlgebraicClosure K) (R := K) (S := MvPolynomial (Fin (r + 1)) K ⧸ P)
  let α : Fin (r + 1) → AlgebraicClosure K := fun l => f (Ideal.Quotient.mk P (X l))
  have hfα : eval₂Hom (algebraMap K (AlgebraicClosure K)) α = (f : _ →+* AlgebraicClosure K).comp
      (Ideal.Quotient.mk P) := by
    refine MvPolynomial.ringHom_ext (fun c => ?_) (fun l => ?_)
    · simp only [coe_eval₂Hom, eval₂_C, RingHom.coe_comp, Function.comp_apply, RingHom.coe_coe]
      rw [← MvPolynomial.algebraMap_eq, Ideal.Quotient.mk_algebraMap, AlgHom.commutes]
    · simp [α]
  have hmax : P.IsMaximal := Ideal.Quotient.maximal_of_isField _
    (isField_of_isIntegral_of_isField' (Field.toIsField K))
  have hKer : RingHom.ker (eval₂Hom (algebraMap K (AlgebraicClosure K)) α) = P := by
    rw [hfα]
    refine (hmax.eq_of_le (RingHom.ker_ne_top _) fun x hx => ?_).symm
    rw [RingHom.mem_ker, RingHom.comp_apply, Ideal.Quotient.eq_zero_iff_mem.2 hx, map_zero]
  have hLevelSet : (H : Set (G.RationalPoint2 E)) = zeroSet (genericPointMap T α) := by
    show _ = zeroSet ((RingHom.ker (eval₂Hom (algebraMap K (AlgebraicClosure K)) α)).comap _)
    rw [hKer, hP, hcomap]
    obtain ⟨u, hu, hrep⟩ := hb.exists_finite_approx_smul (importedLogForms.RationalPoint2.has_rep δ)
    ext p
    simp only [zeroSet, Set.mem_setOf_eq, SetLike.mem_coe, hmem p, importedLogForms.RationalPoint2.Specialises2]
    refine forall_congr' fun q => forall_congr' fun e => forall_congr' fun hq => imp_congr_left ?_
    rw [RingHom.mem_ker, hrep, aeval_smul_of_homogeneous hq, mul_eq_zero, or_iff_right (pow_ne_zero _ hu)]
  rw [hLevelSet]
  refine Finset.mem_biUnion.2 ⟨T, Finset.mem_univ _, Finset.mem_biUnion.2 ⟨hs, ?_, Finset.mem_image.2 ⟨α, ?_, rfl⟩⟩⟩
  · exact Fintype.mem_piFinset.2 fun l => (Set.Finite.mem_toFinset (finite_bounded_polynomials3 (Option T) g)).2 (hBounded3 l)
  · refine Fintype.mem_piFinset.2 fun l => Multiset.mem_toFinset.2 (Polynomial.mem_aroots.2
      ⟨univariate_relation_ne_zero T (hNonzero l), ?_⟩)
    show Polynomial.aeval (f (Ideal.Quotient.mk P (X l))) _ = 0
    rw [Polynomial.aeval_algHom_apply, hPointNondeg l, map_zero]

end ArithmeticResults.LogCotangent2
