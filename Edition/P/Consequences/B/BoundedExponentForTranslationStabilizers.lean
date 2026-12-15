/- Reading edition
Uses bounds on roots over algebraically independent parameters to find a factorially
bounded positive multiple carrying every translation stabilizer element into a specified
subgroup.
-/

module
public import P.Consequences.S.StabilizerTranslationsByAutomorphisms
public import P.Vojta.P.PolynomialCoefficientNormEstimates

@[expose] public section

noncomputable section
namespace ArithmeticResults.LogCotangent2.UniformFrameExistenceStatement
open MvPolynomial ArithmeticCore.V.Vojta Pointwise

theorem aeval_option_elim_eq_eval2_optionEquivLeft {R σ A : Type} [CommRing R] [CommRing A] [Algebra R A] (x : A) (v : σ → A)
    (F : MvPolynomial (Option σ) R) :
    aeval (fun o : Option σ => o.elim x v) F = (optionEquivLeft R σ F).eval₂ (aeval v).toRingHom x := by
  induction F using MvPolynomial.induction_on with
  | C r => rw [optionEquivLeft_C, Polynomial.eval₂_C]; simp
  | add p q hp hq => simp [hp, hq]
  | mul_X p o hp => cases o <;> simp [hp, optionEquivLeft_X_none, optionEquivLeft_X_some]

theorem exists_bounded_root_set {Ω : Type} [Field Ω] [CharZero Ω] {a M : ℕ} {w : Fin a → Ω}
    (hw : AlgebraicIndependent ℚ w) {F : MvPolynomial (Option (Fin a)) ℤ} (hF : F ≠ 0) (hb : Bounded2 M F) :
    ∃ R : Finset Ω, R.card ≤ M ∧ ∀ x, aeval (fun o : Option (Fin a) => o.elim x w) F = 0 → x ∈ R := by
  classical
  set p : Polynomial Ω := (optionEquivLeft ℤ (Fin a) F).map (aeval w).toRingHom with hp
  have hinj : Function.Injective (aeval w : MvPolynomial (Fin a) ℤ →ₐ[ℤ] Ω) := by
    intro c c' h
    refine MvPolynomial.map_injective (algebraMap ℤ ℚ) (RingHom.injective_int _) (hw ?_)
    rw [aeval_map_algebraMap, aeval_map_algebraMap]
    exact h
  have hp0 : p ≠ 0 := by
    rw [hp, Ne, Polynomial.map_eq_zero_iff hinj]
    exact fun h => hF ((optionEquivLeft ℤ (Fin a)).injective (by rw [h, map_zero]))
  refine ⟨p.roots.toFinset, (Multiset.toFinset_card_le _).trans ((Polynomial.card_roots' p).trans ?_),
    fun x hx => ?_⟩
  · rw [hp]
    refine Polynomial.natDegree_map_le.trans ?_
    rw [natDegree_optionEquivLeft]
    exact (degreeOf_le_totalDegree F none).trans hb.1
  · rw [Multiset.mem_toFinset, Polynomial.mem_roots hp0, Polynomial.IsRoot, hp, Polynomial.eval_map,
      ← aeval_option_elim_eq_eval2_optionEquivLeft]
    exact hx

theorem exists_nsmul_mem_of_stabilizer_factorial_bound {S : ProductCompatibility} {Ω : Type} [Field Ω]
    [CharZero Ω] [IsAlgClosed Ω] [Algebra S.k Ω]
    [Algebra S.E Ω] [IsScalarTower S.k S.E Ω] (P : S.G.RationalPoint2 Ω) {a M : ℕ} {w : Fin a → Ω}
    (hw : AlgebraicIndependent ℚ w) (hfix : ∀ (σ : Ω ≃ₐ[S.E] Ω) (s : S.G.RationalPoint2 S.E),
      S.G.map S.homogeneous ((σ : Ω →ₐ[S.E] Ω).restrictScalars S.k) P = P + S.const Ω s → ∀ i, σ (w i) = w i)
    {Q : S.G.RationalPoint2 Ω} {η : Fin (S.r + 1) → Ω} (hQ : Q.Has2 η) (hEtaLe4 : ∀ l, AlgOfSize2 M w (η l))
    {H : AddSubgroup (S.G.RationalPoint2 S.E)} (hH : S.specialisations (P - Q) = H) :
    ∃ n, 0 < n ∧ n ≤ (M ^ (S.r + 1)).factorial ∧ ∀ s ∈ S.specialisationStabilizer P, n • s ∈ H := by
  classical
  choose F hF0 hF2 hFAux4 using hEtaLe4
  choose R hWeighted2 hR using fun l => exists_bounded_root_set hw (hF0 l) (hF2 l)
  choose σ hσ using fun s : S.specialisationStabilizer P => exists_aut_of_mem_stabilizer P s.2
  let f : S.specialisationStabilizer P → S.G.RationalPoint2 Ω →+ S.G.RationalPoint2 Ω := fun s =>
    S.G.map S.homogeneous (((σ s : Ω ≃ₐ[S.E] Ω) : Ω →ₐ[S.E] Ω).restrictScalars S.k)
  let φ : S.specialisationStabilizer P → Fin (S.r + 1) → Ω := fun s l => σ s (η l)
  have hMemR : ∀ s, φ s ∈ Fintype.piFinset R := by
    intro s
    rw [Fintype.mem_piFinset]
    intro l
    apply hR
    have e : (fun o : Option (Fin a) => o.elim (φ s l) w) =
        fun o : Option (Fin a) => (σ s).toAlgHom.toRingHom.toIntAlgHom (o.elim (η l) w) := by
      funext o
      cases o with
      | none => rfl
      | some i => exact (hfix (σ s) s (hσ s) i).symm
    rw [e, ← MvPolynomial.comp_aeval_apply, hFAux4 l, map_zero]
  have hAux : ∀ s t : S.specialisationStabilizer P, φ s = φ t → (s : S.G.RationalPoint2 S.E) - t ∈ H := by
    intro s t h
    have hQs : ∀ s, (f s Q).Has2 (φ s) := fun s => S.G.map_has_coords S.homogeneous _ hQ
    have hQLe2 : f s Q = f t Q := (hQs s).ext (h ▸ hQs t)
    have hloc : ∀ s, S.specialisations (f s (P - Q)) = H := fun s => by
      rw [← hH]
      exact ProductCompatibility.SpecialisationLemmas.locus_map_eq S ((σ s : Ω ≃ₐ[S.E] Ω) : Ω →ₐ[S.E] Ω) (P - Q)
    have hsum : f s (P - Q) = f t (P - Q) + S.const Ω ((s : S.G.RationalPoint2 S.E) - t) := by
      simp only [map_sub, f, hσ, hQLe2]
      abel
    have h1 := hloc s
    rw [hsum, ProductCompatibility.TranslationStabilizer.specialisations_add_const, hloc t] at h1
    have h0 : ((s : S.G.RationalPoint2 S.E) - t) + 0 ∈ ((s : S.G.RationalPoint2 S.E) - t) +ᵥ (H : Set (S.G.RationalPoint2 S.E)) :=
      Set.vadd_mem_vadd_set H.zero_mem
    rwa [h1, add_zero] at h0
  let K := H.addSubgroupOf (S.specialisationStabilizer P)
  let ψ : S.specialisationStabilizer P ⧸ K → Fintype.piFinset R := fun q => ⟨φ q.out, hMemR _⟩
  have hψ : Function.Injective ψ := by
    intro q q' h
    rw [← QuotientAddGroup.out_eq' q, ← QuotientAddGroup.out_eq' q', QuotientAddGroup.eq,
      AddSubgroup.mem_addSubgroupOf]
    have h2 := H.neg_mem (hAux _ _ (congrArg Subtype.val h))
    rw [neg_sub] at h2
    simpa [sub_eq_neg_add] using h2
  have : Finite (S.specialisationStabilizer P ⧸ K) := Finite.of_injective ψ hψ
  have hcard : Nat.card (S.specialisationStabilizer P ⧸ K) ≤ M ^ (S.r + 1) := by
    refine (Nat.card_le_card_of_injective ψ hψ).trans ?_
    rw [Nat.card_eq_fintype_card, Fintype.card_coe, Fintype.card_piFinset]
    simpa using Finset.prod_le_pow_card Finset.univ (fun l => (R l).card) M fun l _ => hWeighted2 l
  refine ⟨(M ^ (S.r + 1)).factorial, Nat.factorial_pos _, le_rfl, fun s hs => ?_⟩
  have hdvd : addOrderOf (QuotientAddGroup.mk ⟨s, hs⟩ : S.specialisationStabilizer P ⧸ K) ∣ (M ^ (S.r + 1)).factorial :=
    (addOrderOf_dvd_natCard _).trans (Nat.dvd_factorial Nat.card_pos hcard)
  have h0 := addOrderOf_dvd_iff_nsmul_eq_zero.1 hdvd
  rw [← QuotientAddGroup.mk_nsmul, QuotientAddGroup.eq_zero_iff, AddSubgroup.mem_addSubgroupOf] at h0
  simpa using h0

end ArithmeticResults.LogCotangent2.UniformFrameExistenceStatement
