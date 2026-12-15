/- Reading edition
Builds additive subgroups of compatible point pairs from algebra maps to show
specialisation is stable under integer multiples and constant translates, and
characterizes loci and uniqueness of maps for generating points.
-/

module
public import P.Consequences.P.ProductCompatibilitySetup
public import P.Consequences.C.CompositumSpecialisationDifferences

@[expose] public section

noncomputable section
namespace ArithmeticResults.LogCotangent2.ProductCompatibility.SpecialisationLemmas
open NumberField MvPolynomial importedLogForms
variable (S : ProductCompatibility) {K L : Type} [Field K] [Algebra S.k K] [Algebra S.E K] [IsScalarTower S.k S.E K]
  [Field L] [Algebra S.k L] [Algebra S.E L] [IsScalarTower S.k S.E L]

private theorem algHom_aeval_map {A B : Type} [CommRing A] [Algebra S.E A] [CommRing B] [Algebra S.k B] [Algebra S.E B]
    [IsScalarTower S.k S.E B] (f : A →ₐ[S.E] B) (z w : Fin (S.r + 1) → A) (p : MvPolynomial (Fin (S.r + 1) ⊕ Fin (S.r + 1)) S.k) :
    f (aeval (Sum.elim z w) (MvPolynomial.map (algebraMap S.k S.E) p)) =
      aeval (Sum.elim (fun l => f (z l)) fun l => f (w l)) p := by
  have e : (fun s => f (Sum.elim z w s)) = Sum.elim (fun l => f (z l)) fun l => f (w l) := by
    funext s
    cases s <;> rfl
  rw [← SpecialisationsClosedUnderSubAdd.aeval_comp_alg_hom4, aeval_map_algebraMap, e]

theorem exists_coupling {A : Type} [CommRing A] [Algebra S.E A] (i : A →ₐ[S.E] K) (hi : Function.Injective i)
    (φ : A →ₐ[S.E] L) : ∃ J : AddSubgroup (S.G.RationalPoint2 K × S.G.RationalPoint2 L),
      (∀ P p, (P, p) ∈ J ↔ ∃ z : Fin (S.r + 1) → A, P.Has2 (fun l => i (z l)) ∧ p.Has2 fun l => φ (z l)) ∧
      ∀ c, (S.const K c, S.const L c) ∈ J := by
  let s : Set (S.G.RationalPoint2 K × S.G.RationalPoint2 L) :=
    {x | ∃ z : Fin (S.r + 1) → A, x.1.Has2 (fun l => i (z l)) ∧ x.2.Has2 fun l => φ (z l)}
  have hc : ∀ c, (S.const K c, S.const L c) ∈ s := by
    intro c
    refine ⟨fun l => algebraMap S.E A (c.1.rep l), ?_, ?_⟩
    · have := S.G.map_has_coords S.homogeneous (IsScalarTower.toAlgHom S.k S.E K) (RationalPoint2.has_rep c)
      simpa [ProductCompatibility.const, AlgHom.commutes] using this
    · have := S.G.map_has_coords S.homogeneous (IsScalarTower.toAlgHom S.k S.E L) (RationalPoint2.has_rep c)
      simpa [ProductCompatibility.const, AlgHom.commutes] using this
  have hsub : ∀ x ∈ s, ∀ y ∈ s, x - y ∈ s := by
    rintro ⟨P, p⟩ ⟨z, hPz, hpz⟩ ⟨Q, q⟩ ⟨w, hPowNonnegQ, hqw⟩
    obtain ⟨j, l, hjl⟩ := S.G.complete L p q _ _ hpz hqw
    let v : Fin (S.r + 1) → A := fun m => aeval (Sum.elim z w) (MvPolynomial.map (algebraMap S.k S.E) (S.G.law j m))
    have hNonzero : aeval (Sum.elim (fun l => i (z l)) fun l => i (w l)) (S.G.law j l) ≠ 0 := by
      rw [← algHom_aeval_map]
      intro h0
      apply hjl
      rw [← algHom_aeval_map, hi (h0.trans (map_zero i).symm), map_zero]
    refine ⟨v, ?_, ?_⟩
    · have := S.G.sound K P Q _ _ hPz hPowNonnegQ j l hNonzero
      simp only [← algHom_aeval_map] at this
      exact this
    · have := S.G.sound L p q _ _ hpz hqw j l hjl
      simp only [← algHom_aeval_map] at this
      exact this
  refine ⟨AddSubgroup.ofSub s ⟨_, hc 0⟩ fun x hx y hy => by rw [← sub_eq_add_neg]; exact hsub x hx y hy,
    fun P p => Iff.rfl, hc⟩

private theorem exists_specialising_subgroup {P : S.G.RationalPoint2 K} {p : S.G.RationalPoint2 L} (h : P.Specialises2 S.E p) :
    ∃ J : AddSubgroup (S.G.RationalPoint2 K × S.G.RationalPoint2 L), (P, p) ∈ J ∧ (∀ c, (S.const K c, S.const L c) ∈ J) ∧
      ∀ Q q, (Q, q) ∈ J → Q.Specialises2 S.E q := by
  obtain ⟨b, ξ, x, hHas, hpx, -, -, hs⟩ := h.local_model_log_estimate S.homogeneous
  obtain ⟨φ, hφ⟩ := SpecialisationsClosedUnderSubAdd.exists_lift_of_relations (E := S.E) ξ x hs
  let A := (aeval ξ : MvPolynomial (Fin (S.r + 1)) S.E →ₐ[S.E] K).range
  obtain ⟨J, hIndexJ, hc⟩ := exists_coupling S A.val Subtype.val_injective φ
  refine ⟨J, (hIndexJ P p).2 ⟨fun l => ⟨ξ l, X l, aeval_X ξ l⟩, hHas, ?_⟩, hc, fun Q q hQ => ?_⟩
  · convert hpx using 1
    funext l
    exact hφ l
  · obtain ⟨z, h1, h2⟩ := (hIndexJ Q q).1 hQ
    exact RationalPoint2.specialises_of_common_coordinates A.val Subtype.val_injective φ z h1 h2

theorem specialises_zsmul {P : S.G.RationalPoint2 K} {p : S.G.RationalPoint2 L} (h : P.Specialises2 S.E p) (n : ℤ) :
    (n • P).Specialises2 S.E (n • p) := by
  obtain ⟨J, hP, -, hIndexJ⟩ := exists_specialising_subgroup S h
  exact hIndexJ _ _ (J.zsmul_mem hP n)

theorem specialises_add_const {P : S.G.RationalPoint2 K} {p : S.G.RationalPoint2 L} (h : P.Specialises2 S.E p)
    (c : S.G.RationalPoint2 S.E) :
    (P + S.const K c).Specialises2 S.E (p + S.const L c) := by
  obtain ⟨J, hP, hc, hIndexJ⟩ := exists_specialising_subgroup S h
  exact hIndexJ _ _ (J.add_mem hP (hc c))

private theorem aeval_eq_zero_iff_of_has_coords {M : Type} [Field M] [Algebra S.k M] [Algebra S.E M] {P : S.G.RationalPoint2 M}
    {x y : Fin (S.r + 1) → M} (hx : P.Has2 x) (hy : P.Has2 y) {q : MvPolynomial (Fin (S.r + 1)) S.E} {e : ℕ}
    (hq : q.IsHomogeneous e) : aeval x q = 0 ↔ aeval y q = 0 := by
  obtain ⟨u, hu, rfl⟩ := hx.exists_finite_approx_smul hy
  rw [SpecialisationsClosedUnderSubAdd.aeval_smul_of_is_homogeneous4 hq, mul_eq_zero, or_iff_right (pow_ne_zero _ hu)]

theorem locus_vanishing_iff_specialises (P : S.G.RationalPoint2 K) (δ : S.G.RationalPoint2 L) :
    S.zariskiDominated (S.specialisations P) δ ↔ P.Specialises2 S.E δ := by
  haveI : IsAlgClosed S.E := IsAlgClosure.isAlgClosed S.k
  refine ⟨fun h q e hq h0 => h q e hq fun p hp => hp q e hq h0, fun hPDelta q e hq hEvalZero => hPDelta q e hq ?_⟩
  obtain ⟨o, ξ, ho, hξ⟩ := RationalPoint2.exists_normalized_rep S.homogeneous P
  rw [aeval_eq_zero_iff_of_has_coords S (RationalPoint2.has_rep P) hξ hq]
  let I := RingHom.ker (aeval ξ : MvPolynomial (Fin (S.r + 1)) S.E →ₐ[S.E] K)
  have hmem : q ∈ vanishingIdeal S.E (zeroLocus S.E I) := by
    intro x hx
    have hxo : x o = 1 := by
      have := hx (X o - 1) (by simp [I, ho.2.1])
      simpa [sub_eq_zero] using this
    have hρ : ∀ i, aeval x (S.ρ i) = 0 := fun i => by
      have := hx (MvPolynomial.map (algebraMap S.k S.E) (S.ρ i))
        (by simp only [I, RingHom.mem_ker, AlgHom.coe_toRingHom, aeval_map_algebraMap]; exact ho.2.2 i)
      rwa [aeval_map_algebraMap] at this
    obtain ⟨p, hp⟩ := RationalPoint2.exists_point_of_equations S.homogeneous hρ ⟨o, ho.1, by rw [hxo]; exact one_ne_zero⟩
    have hPp : P.Specialises2 S.E p :=
      (RationalPoint2.specialises_iff_normalized_aeval hξ hp ho.2.1 hxo).2 fun q' hq' => hx q' hq'
    exact (aeval_eq_zero_iff_of_has_coords S (RationalPoint2.has_rep p) hp hq).1 (hEvalZero p hPp)
  rw [vanishingIdeal_zeroLocus_eq_radical] at hmem
  obtain ⟨n, hn⟩ := hmem
  have : (aeval ξ q) ^ n = 0 := by
    rw [← map_pow]
    exact hn
  exact IsReduced.eq_zero _ ⟨n, this⟩

theorem exists_generating_model (P : S.G.RationalPoint2 K) : ∃ (K₀ : IntermediateField S.E K) (P₀ : S.G.RationalPoint2 K₀),
    S.Generates2 P₀ ∧ S.G.map S.homogeneous (K₀.val.restrictScalars S.k) P₀ = P := by
  obtain ⟨o, ξ, ho, hP⟩ := RationalPoint2.exists_normalized_rep S.homogeneous P
  let K₀ := IntermediateField.adjoin S.E (Set.range ξ)
  let pZero : Fin (S.r + 1) → K₀ := fun l => ⟨ξ l, IntermediateField.subset_adjoin _ _ ⟨l, rfl⟩⟩
  have hZeroChart : S.ω.InChart2 o pZero := by
    refine ⟨ho.1, Subtype.ext ho.2.1, fun i => Subtype.val_injective ?_⟩
    have := SpecialisationsClosedUnderSubAdd.aeval_comp_alg_hom4 (K₀.val.restrictScalars S.k) pZero (S.ρ i)
    exact this.symm.trans (ho.2.2 i)
  obtain ⟨P₀, hP₀⟩ := RationalPoint2.exists_point_of_equations (ω := S.ω) S.homogeneous hZeroChart.2.2 ⟨o,
      ho.1, by rw [hZeroChart.2.1]; exact one_ne_zero⟩
  refine ⟨K₀, P₀, ⟨o, pZero, hZeroChart, hP₀, ?_⟩, RationalPoint2.Has2.ext (S.G.map_has_coords S.homogeneous _ hP₀) hP⟩
  apply IntermediateField.lift_injective
  rw [IntermediateField.lift_adjoin, IntermediateField.lift_top, ← Set.range_comp]
  rfl

theorem Generates2.adjoin_eq_top2 {P : S.G.RationalPoint2 K} (h : S.Generates2 P) {ξ : Fin (S.r + 1) → K} (hξ : P.Has2 ξ) :
    IntermediateField.adjoin S.E (Set.range ξ) = ⊤ := by
  obtain ⟨o, η, ho, hη, htop⟩ := h
  obtain ⟨u, hu, hEtaAux13⟩ := hξ.exists_finite_approx_smul hη
  have hu' : u = (ξ o)⁻¹ := by
    have := congrFun hEtaAux13 o
    simp only [ho.2.1, Pi.smul_apply, smul_eq_mul] at this
    exact eq_inv_of_mul_eq_one_left this.symm
  rw [eq_top_iff, ← htop, IntermediateField.adjoin_le_iff]
  rintro _ ⟨l, rfl⟩
  rw [hEtaAux13, Pi.smul_apply, smul_eq_mul, hu']
  exact mul_mem (inv_mem (IntermediateField.subset_adjoin _ _ ⟨o, rfl⟩))
    (IntermediateField.subset_adjoin _ _ ⟨l, rfl⟩)

theorem locus_map_eq (f : K →ₐ[S.E] L) (P : S.G.RationalPoint2 K) :
    S.specialisations (S.G.map S.homogeneous (f.restrictScalars S.k) P) = S.specialisations P := by
  have h1 : P.Specialises2 S.E (S.G.map S.homogeneous (f.restrictScalars S.k) P) :=
    RationalPoint2.specialises_of_common_coordinates (AlgHom.id S.E K) Function.injective_id f P.1.rep (RationalPoint2.has_rep P)
      (S.G.map_has_coords S.homogeneous _ (RationalPoint2.has_rep P))
  have h2 : (S.G.map S.homogeneous (f.restrictScalars S.k) P).Specialises2 S.E P :=
    RationalPoint2.specialises_of_common_coordinates f f.toRingHom.injective (AlgHom.id S.E K) P.1.rep
      (S.G.map_has_coords S.homogeneous _ (RationalPoint2.has_rep P)) (RationalPoint2.has_rep P)
  ext p
  exact ⟨fun h => h1.trans h, fun h => h2.trans h⟩

theorem Generates2.algHom_ext_of_map_eq {P : S.G.RationalPoint2 K} (h : S.Generates2 P) {f g : K →ₐ[S.E] L}
    (hfg : S.G.map S.homogeneous (f.restrictScalars S.k) P = S.G.map S.homogeneous (g.restrictScalars S.k) P) :
    f = g := by
  obtain ⟨o, ξ, ho, hξ, htop⟩ := h
  have h1 := S.G.map_has_coords S.homogeneous (f.restrictScalars S.k) hξ
  have h2 := S.G.map_has_coords S.homogeneous (g.restrictScalars S.k) hξ
  rw [hfg] at h1
  obtain ⟨u, -, he⟩ := h1.exists_finite_approx_smul h2
  have hu : u = 1 := by
    have := congrFun he o
    simp only [ho.2.1, map_one, Pi.smul_apply, smul_eq_mul, mul_one] at this
    exact this.symm
  have hEqOnGenerators : ∀ l, f (ξ l) = g (ξ l) := fun l => by
    have := congrFun he l
    simp only [hu, one_smul] at this
    exact this.symm
  have hle : Algebra.adjoin S.E (Set.range ξ) ≤ AlgHom.equalizer f g :=
    Algebra.adjoin_le fun x hx => by obtain ⟨l, rfl⟩ := hx; exact hEqOnGenerators l
  ext z
  have hz : z ∈ IntermediateField.adjoin S.E (Set.range ξ) := htop ▸ IntermediateField.mem_top
  obtain ⟨a, ha, b, hb, rfl⟩ := IntermediateField.mem_adjoin_iff_div.1 hz
  rw [map_div₀, map_div₀, (hle ha : f a = g a), (hle hb : f b = g b)]

theorem Generates2.exists_algHom_of_mutual_specialisation {P : S.G.RationalPoint2 K} (h : S.Generates2 P) {Q :
    S.G.RationalPoint2 L} (hPQ : P.Specialises2 S.E Q)
    (hQP : Q.Specialises2 S.E P) : ∃ f : K →ₐ[S.E] L, S.G.map S.homogeneous (f.restrictScalars S.k) P = Q := by
  obtain ⟨o, ξ, ho, hξ, htop⟩ := h
  have hy0 : Q.1.rep o ≠ 0 := hQP.ne_zero_of_ne_zero (RationalPoint2.has_rep Q) hξ (by rw [ho.2.1]; exact one_ne_zero)
  let y := (Q.1.rep o)⁻¹ • Q.1.rep
  have hQLe8 : Q.Has2 y := (RationalPoint2.has_rep Q).smul (inv_ne_zero hy0)
  have hyo : y o = 1 := by simp [y, hy0]
  have h1 := (RationalPoint2.specialises_iff_normalized_aeval hξ hQLe8 ho.2.1 hyo).1 hPQ
  have h2 := (RationalPoint2.specialises_iff_normalized_aeval hQLe8 hξ hyo ho.2.1).1 hQP
  obtain ⟨φ, hφ⟩ := SpecialisationsClosedUnderSubAdd.exists_lift_of_relations (E := S.E) ξ y h1
  let T := (aeval ξ : MvPolynomial (Fin (S.r + 1)) S.E →ₐ[S.E] K).range
  let gen : Fin (S.r + 1) → T := fun l => ⟨ξ l, X l, aeval_X ξ l⟩
  have hinj : Function.Injective φ := by
    rw [injective_iff_map_eq_zero]
    rintro ⟨a, q, hq⟩ ha
    have hAuxBound6 : (⟨a, q, hq⟩ : T) = aeval gen q :=
      Subtype.ext (hq.symm.trans (SpecialisationsClosedUnderSubAdd.aeval_comp_alg_hom4 T.val gen q))
    rw [hAuxBound6, ← SpecialisationsClosedUnderSubAdd.aeval_comp_alg_hom4] at ha
    have hy : (fun l => φ (gen l)) = y := funext hφ
    have hq : aeval y q = 0 := by rw [← hy]; exact ha
    rw [hAuxBound6]
    exact Subtype.ext ((SpecialisationsClosedUnderSubAdd.aeval_comp_alg_hom4 T.val gen q).symm.trans (h2 q hq))
  haveI : IsFractionRing T K := IsFractionRing.of_field T K fun z => by
    have hz : z ∈ IntermediateField.adjoin S.E (Set.range ξ) := htop ▸ IntermediateField.mem_top
    obtain ⟨a, ha, b, hb, rfl⟩ := IntermediateField.mem_adjoin_iff_div.1 hz
    rw [Algebra.adjoin_range_eq_range_aeval] at ha hb
    exact ⟨⟨a, ha⟩, ⟨b, hb⟩, rfl⟩
  refine ⟨IsFractionRing.liftAlgHom (K := K) hinj, RationalPoint2.Has2.ext (S.G.map_has_coords S.homogeneous _ hξ) ?_⟩
  convert hQLe8 using 1
  funext l
  exact (IsFractionRing.lift_algebraMap hinj (gen l)).trans (hφ l)

end ArithmeticResults.LogCotangent2.ProductCompatibility.SpecialisationLemmas
