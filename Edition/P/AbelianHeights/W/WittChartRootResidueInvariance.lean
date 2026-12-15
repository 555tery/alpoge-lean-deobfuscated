/- Reading edition
Uses homogenized chart relations and the first two Witt coordinates of polynomial
evaluations to show that chart root values agree for roots with equal residues.
-/

module
public import P.AbelianHeights.A.AtlasCoordinatesAndStageEquations

@[expose] public section

noncomputable section

namespace ArithmeticCore.AbelianHeights2

open MvPolynomial AuxiliaryTheory AuxiliaryTheory.CoordinateModels.WittPolynomials

section PolynomialLifting

variable {p : ℕ} [Fact p.Prime] {S : Type} [CommRing S]

private theorem eq_teichmuller_add_verschiebung2 (t : WittVector p S) :
    t = WittVector.teichmuller p (t.coeff 0) +
      WittVector.verschiebung (WittVector.mk p fun n => t.coeff (n + 1)) := by
  ext n
  rw [WittVector.coeff_add_of_disjoint]
  · rcases n with _ | n
    · simp [WittVector.teichmuller_coeff_zero]
    · rw [WittVector.teichmuller_coeff_pos _ _ _ (Nat.succ_pos n),
        WittVector.verschiebung_coeff_succ]
      simp
  · intro n
    rcases n with _ | n
    · right; simp
    · left; exact WittVector.teichmuller_coeff_pos _ _ _ (Nat.succ_pos n)

private theorem add_verschiebung_coeff_one (t z : WittVector p S) :
    (t + WittVector.verschiebung z).coeff 1 = t.coeff 1 + z.coeff 0 := by
  have h : t + WittVector.verschiebung z = WittVector.teichmuller p (t.coeff 0) +
      WittVector.verschiebung ((WittVector.mk p fun n => t.coeff (n + 1)) + z) := by
    conv_lhs => rw [eq_teichmuller_add_verschiebung2 t]
    rw [map_add, add_assoc]
  rw [h, WittVector.coeff_add_of_disjoint]
  · rw [WittVector.teichmuller_coeff_pos _ _ _ one_pos, WittVector.verschiebung_coeff_succ,
      WittVector.add_coeff_zero]
    simp
  · intro n
    rcases n with _ | n
    · right; exact WittVector.verschiebung_coeff_zero _
    · left; exact WittVector.teichmuller_coeff_pos _ _ _ (Nat.succ_pos n)

private theorem witt_eval_coeff_zero2 (h : Polynomial (WittVector p S)) (t : WittVector p S) :
    (h.eval t).coeff 0 = (h.map WittVector.constantCoeff).eval (t.coeff 0) := by
  rw [Polynomial.eval_map, ← WittVector.constantCoeff_apply, ← WittVector.constantCoeff_apply]
  change WittVector.constantCoeff (h.eval₂ (RingHom.id _) t) = _
  rw [Polynomial.hom_eval₂, RingHom.comp_id]

private theorem witt_eval_coeff_zero_congr (h : Polynomial (WittVector p S)) {t t' : WittVector p S}
    (ht : t.coeff 0 = t'.coeff 0) : (h.eval t).coeff 0 = (h.eval t').coeff 0 := by
  rw [witt_eval_coeff_zero2, witt_eval_coeff_zero2, ht]

private theorem witt_eval_coeff_one [CharP S p] (h : Polynomial (WittVector p S)) (t : WittVector p S) :
    (h.eval t).coeff 1 = (h.eval (WittVector.teichmuller p (t.coeff 0))).coeff 1 +
      ((Polynomial.derivative h).eval t).coeff 0 ^ p * t.coeff 1 := by
  set u := WittVector.teichmuller p (t.coeff 0)
  set s : WittVector p S := WittVector.mk p fun n => t.coeff (n + 1) with hs
  have ht : t = u + WittVector.verschiebung s := eq_teichmuller_add_verschiebung2 t
  have hu0 : u.coeff 0 = t.coeff 0 := WittVector.teichmuller_coeff_zero _ _
  obtain ⟨k, hk⟩ := Polynomial.binomExpansion h u (WittVector.verschiebung s)
  have hsq : k * WittVector.verschiebung s ^ 2 = WittVector.verschiebung
      (WittVector.verschiebung (WittVector.frobenius (s * s)) * WittVector.frobenius k) := by
    have h1 : WittVector.verschiebung s * WittVector.verschiebung s =
        WittVector.verschiebung (WittVector.verschiebung (WittVector.frobenius (s * s))) := by
      rw [← WittVector.verschiebung_mul_frobenius, WittVector.frobenius_verschiebung,
        WittVector.verschiebung_frobenius, mul_assoc]
    rw [sq, h1, WittVector.verschiebung_mul_frobenius]
    exact mul_comm _ _
  have hDerivEval : (Polynomial.derivative h).eval u * WittVector.verschiebung s =
      WittVector.verschiebung (s * WittVector.frobenius ((Polynomial.derivative h).eval u)) := by
    rw [WittVector.verschiebung_mul_frobenius, mul_comm]
  have hsum : h.eval t = h.eval u + WittVector.verschiebung
      (s * WittVector.frobenius ((Polynomial.derivative h).eval u) +
        WittVector.verschiebung (WittVector.frobenius (s * s)) * WittVector.frobenius k) := by
    conv_lhs => rw [ht]
    rw [hk, hDerivEval, hsq, map_add, add_assoc]
  have hd : ((Polynomial.derivative h).eval u).coeff 0 =
      ((Polynomial.derivative h).eval t).coeff 0 := witt_eval_coeff_zero_congr _ hu0
  rw [hsum, add_verschiebung_coeff_one, WittVector.add_coeff_zero, WittVector.mul_coeff_zero,
    WittVector.mul_coeff_zero, WittVector.verschiebung_coeff_zero, zero_mul, add_zero,
    WittVector.coeff_frobenius_charP, hd]
  simp [hs, mul_comm]

end PolynomialLifting

section AlgebraicPoints

variable {ι : Type} (T : ι → Prop) [DecidablePred T]

private theorem partial_homogenize_eq_of_supported {s : Set ι} {n : ι} {E : MvPolynomial ι ℤ}
    (hE : E ∈ supported ℤ s) (hT : ∀ i ∈ s, ¬ T i) : homogenize14 T n E = E := by
  have hVarsSub3 : ↑E.vars ⊆ s := mem_supported.mp hE
  have hpd : ∀ m ∈ E.support, markedDegree T m = 0 := by
    intro m hm
    unfold markedDegree Finsupp.sum
    refine Finset.sum_eq_zero fun i hi => ?_
    have : ¬ T i := hT i (hVarsSub3 ((mem_vars_iff_mem_support i).mpr ⟨m, hm, hi⟩))
    simp [this]
  have hsup : E.support.sup (markedDegree T) = 0 := by
    exact Nat.eq_zero_of_le_zero (Finset.sup_le fun m hm => (hpd m hm).le)
  unfold homogenize14
  conv_rhs => rw [← E.support_sum_monomial_coeff]
  refine Finset.sum_congr rfl fun m hm => ?_
  rw [hsup, hpd m hm]
  simp

private theorem homogenize_mem_supported_insert {s : Set ι} {n : ι} {E : MvPolynomial ι ℤ}
    (hE : E ∈ supported ℤ s) : homogenize14 T n E ∈ supported ℤ (insert n s) := by
  have hVarsSub3 : ↑E.vars ⊆ s := mem_supported.mp hE
  unfold homogenize14
  refine Subalgebra.sum_mem _ fun m hm => ?_
  rw [monomial_add_single]
  refine Subalgebra.mul_mem _ ?_
    (Subalgebra.pow_mem _ ((X_mem_supported).mpr (Set.mem_insert _ _)) _)
  refine supported_mono (Set.subset_insert _ _) (mem_supported.mpr ?_)
  rw [vars_monomial (mem_support_iff.mp hm)]
  intro i hi
  exact hVarsSub3 ((mem_vars_iff_mem_support i).mpr ⟨m, hm, hi⟩)

private theorem monomial_prod_eq_scaled_mul_pow {R : Type} [CommRing R] (x : ι → R) (u : R) (hu : IsUnit u)
    (m : ι →₀ ℕ) :
    m.prod (fun i k => x i ^ k) =
      m.prod (fun i k => (if T i then x i * Ring.inverse u else x i) ^ k) *
        u ^ markedDegree T m := by
  unfold markedDegree Finsupp.prod Finsupp.sum
  rw [← Finset.prod_pow_eq_pow_sum, ← Finset.prod_mul_distrib]
  refine Finset.prod_congr rfl fun i _ => ?_
  by_cases hi : T i
  · simp only [hi, ite_true]
    rw [← mul_pow, mul_assoc, Ring.inverse_mul_cancel _ hu, mul_one]
  · simp [hi]

private theorem aeval_partial_homogenization {R : Type} [CommRing R] (x : ι → R) {n : ι} (hu : IsUnit (x n))
    (E : MvPolynomial ι ℤ) :
    aeval x (homogenize14 T n E) = x n ^ (E.support.sup (markedDegree T)) *
      aeval (fun i => if T i then x i * Ring.inverse (x n) else x i) E := by
  have hE : aeval (fun i => if T i then x i * Ring.inverse (x n) else x i) E =
      ∑ m ∈ E.support, aeval (fun i => if T i then x i * Ring.inverse (x n) else x i)
        (monomial m (E.coeff m)) := by
    conv_lhs => rw [← E.support_sum_monomial_coeff]
    rw [map_sum]
  unfold homogenize14
  rw [hE, map_sum, Finset.mul_sum]
  refine Finset.sum_congr rfl fun m hm => ?_
  have hle : markedDegree T m ≤ E.support.sup (markedDegree T) := Finset.le_sup hm
  rw [monomial_add_single, map_mul, map_pow, aeval_X, aeval_monomial, aeval_monomial,
    monomial_prod_eq_scaled_mul_pow T x (x n) hu m]
  conv_rhs => rw [← Nat.sub_add_cancel hle, pow_add]
  ring

end AlgebraicPoints

section Auxiliary54

variable {𝒞 : Cone} {d₀ d' : ℕ}

open AtlasAssembly

private theorem chart_eq_of_common_var {c c' : Bool} {t : AtlasAssembly 𝒞 d₀ d'} (h : isCopyCoord c t)
    (h' : isCopyCoord c' t) : c = c' := by
  rcases t with ⟨c₁, _ | _⟩ | _ <;> simp_all [isCopyCoord]

private theorem chart_var_not_auxiliary_var {c : Bool} {t : AtlasAssembly 𝒞 d₀ d'} (h : isCopyCoord c t) :
    ¬ isTransitionCoord t := by
  rcases t with ⟨c₁, _ | _⟩ | (_ | _) | _ <;> simp_all [isCopyCoord, isTransitionCoord]

private theorem not_selected_den (c c' : Bool) :
    ¬ isCopyCoord c (den c' : AtlasAssembly 𝒞 d₀ d') := by
  simp [isCopyCoord, den]

private theorem extMinpoly_monic (c : Bool) : (extMinpoly (𝒞 := 𝒞) (d₀ := d₀) (d' := d') c).Monic :=
  Polynomial.monic_X_pow_add (Polynomial.degree_sum_fin_lt _)

private theorem chart_polynomial_degree_le (c : Bool) :
    (extMinpoly (𝒞 := 𝒞) (d₀ := d₀) (d' := d') c).degree ≤ d' :=
  (Polynomial.degree_add_le _ _).trans
    (max_le (Polynomial.degree_X_pow_le _) (Polynomial.degree_sum_fin_lt _).le)

variable {p : ℕ} [Fact p.Prime] {S : Type} [CommRing S]

private theorem exists_pow_mul_chart_eval (c : Bool) {E : CoordPoly 𝒞 d₀ d'}
    (hE : E ∈ supported ℤ {t | isCopyCoord c t}) (x : CoordinateFamily p (AtlasAssembly 𝒞 d₀ d') S)
    (hu : IsUnit (x (den c))) : ∃ N : ℕ, aeval x (homogenizeAll E) = x (den c) ^ N * evalAtPoint3 x E := by
  have hVarsSub3 : (E.vars : Set (AtlasAssembly 𝒞 d₀ d')) ⊆ {t | isCopyCoord c t} :=
    mem_supported.mp hE
  have hRenameFix : homogenize14 isTransitionCoord sharedDen E = E :=
    partial_homogenize_eq_of_supported _ hE fun i hi => chart_var_not_auxiliary_var hi
  have hAevalEq : aeval (fun i => if isCopyCoord c i then x i * Ring.inverse (x (den c)) else x i) E =
      evalAtPoint3 x E := by
    rw [evalAtPoint3, coe_eval₂Hom, aeval_def, algebraMap_int_eq]
    apply eval₂_congr
    intro i m hi hm
    have hci : isCopyCoord c i :=
      hVarsSub3 ((mem_vars_iff_mem_support i).mpr ⟨m, mem_support_iff.mpr hm, hi⟩)
    cases c
    · have hnt : ¬ isCopyCoord true i := fun h => absurd (chart_eq_of_common_var hci h) (by decide)
      simp [dehomogenizedPoint, hci, hnt]
    · simp [dehomogenizedPoint, hci]
  unfold homogenizeAll
  rw [hRenameFix]
  cases c
  · have hmem := homogenize_mem_supported_insert (isCopyCoord false) (n := den false) hE
    rw [partial_homogenize_eq_of_supported (isCopyCoord true) hmem, aeval_partial_homogenization _ x hu]
    · exact ⟨_, by rw [hAevalEq]⟩
    · rintro i (rfl | hi)
      · exact not_selected_den _ _
      · exact fun h => absurd (chart_eq_of_common_var hi h) (by decide)
  · rw [partial_homogenize_eq_of_supported (isCopyCoord false) hE, aeval_partial_homogenization _ x hu]
    · exact ⟨_, by rw [hAevalEq]⟩
    · exact fun i hi h => absurd (chart_eq_of_common_var hi h) (by decide)

private theorem chart_comp_relation_supported (g : ℕ) (c : Bool) (k : Fin d') :
    copyEquation (𝒞 := 𝒞) (d₀ := d₀) g c (Sum.inl k) ∈
      supported ℤ {t : AtlasAssembly 𝒞 d₀ d' | isCopyCoord c t} := by
  set B := supported ℤ {t : AtlasAssembly 𝒞 d₀ d' | isCopyCoord c t}
  have hX : ∀ t : AtlasAssembly 𝒞 d₀ d', isCopyCoord c t → (X t : CoordPoly 𝒞 d₀ d') ∈ B :=
    fun t ht => X_mem_supported.mpr ht
  let monicPoly : Polynomial B := Polynomial.X ^ d₀ + ∑ k : Fin d₀,
    Polynomial.C ⟨X (baseIndex6 c k), hX _ (by simp [isCopyCoord, baseIndex6])⟩ *
      Polynomial.X ^ (k : ℕ)
  let mc' : Polynomial B := Polynomial.X ^ d' + ∑ k : Fin d',
    Polynomial.C ⟨X (extMinpolyCoeffCoord c k), hX _ (by simp [isCopyCoord, extMinpolyCoeffCoord])⟩ *
      Polynomial.X ^ (k : ℕ)
  let tailPoly : Polynomial B := ∑ k : Fin d',
    Polynomial.C ⟨X (embeddingCoord c k), hX _ (by simp [isCopyCoord, embeddingCoord])⟩ *
      Polynomial.X ^ (k : ℕ)
  have hMonicMap : monicPoly.map (algebraMap B (CoordPoly 𝒞 d₀ d')) = baseMinpoly c := by
    simp [monicPoly, baseMinpoly, Polynomial.map_sum]
  have hMcMap : mc'.map (algebraMap B (CoordPoly 𝒞 d₀ d')) = extMinpoly c := by
    simp [mc', extMinpoly, Polynomial.map_sum]
  have hpe : tailPoly.map (algebraMap B (CoordPoly 𝒞 d₀ d')) = embeddingPoly c := by
    simp [tailPoly, embeddingPoly, polyOfCoeffs12, Polynomial.map_sum]
  have hMonic69 : mc'.Monic := Polynomial.monic_X_pow_add (Polynomial.degree_sum_fin_lt _)
  have heq : copyEquation (𝒞 := 𝒞) (d₀ := d₀) g c (Sum.inl k) =
      (((monicPoly.comp tailPoly) %ₘ mc').map (algebraMap B (CoordPoly 𝒞 d₀ d'))).coeff k := by
    rw [Polynomial.map_modByMonic _ hMonic69, Polynomial.map_comp, hMonicMap, hMcMap, hpe]
    rfl
  rw [heq, Polynomial.coeff_map]
  exact SetLike.coe_mem _

end Auxiliary54

section Roots

variable {𝒞 : Cone} {d₀ d' : ℕ} {p : ℕ} [Fact p.Prime] {S : Type} [CommRing S]

open AtlasAssembly Polynomial

private theorem chart_comp_relation_eval_zero {g : ℕ} {c : Bool}
    {x : CoordinateFamily p (AtlasAssembly 𝒞 d₀ d') S}
    (hAevalZero21 : ∀ i, aeval x (homogenizeAll (copyEquation (𝒞 := 𝒞) (d₀ := d₀) (d' := d') g c i)) = 0)
    (hu : IsUnit (x (den c))) {ρ : WittVector p S}
    (hρ : ((extMinpoly (𝒞 := 𝒞) (d₀ := d₀) (d' := d') c).map (evalAtPoint3 x)).eval ρ = 0) :
    ((baseMinpoly c).map (evalAtPoint3 x)).eval (((embeddingPoly c).map (evalAtPoint3 x)).eval ρ) = 0 := by
  have hk : ∀ k : Fin d',
      evalAtPoint3 x (copyEquation (𝒞 := 𝒞) (d₀ := d₀) g c (Sum.inl k)) = 0 := by
    intro k
    obtain ⟨N, hN⟩ := exists_pow_mul_chart_eval c (chart_comp_relation_supported g c k) x hu
    have h := hAevalZero21 (Sum.inl k)
    rw [hN] at h
    exact (hu.pow N).mul_right_eq_zero.mp h
  have hMonic69 := extMinpoly_monic (𝒞 := 𝒞) (d₀ := d₀) (d' := d') c
  have hr : ((baseMinpoly c).comp (embeddingPoly c) %ₘ extMinpoly c).map (evalAtPoint3 x) = 0 := by
    refine Polynomial.ext fun n => ?_
    rw [Polynomial.coeff_map, Polynomial.coeff_zero]
    by_cases hn : n < d'
    · exact hk ⟨n, hn⟩
    · rw [Polynomial.coeff_eq_zero_of_degree_lt, map_zero]
      exact lt_of_lt_of_le (Polynomial.degree_modByMonic_lt _ hMonic69)
        ((chart_polynomial_degree_le c).trans (by exact_mod_cast not_lt.mp hn))
  rw [map_modByMonic _ hMonic69, modByMonic_eq_zero_iff_dvd (hMonic69.map _)] at hr
  obtain ⟨q, hq⟩ := hr
  have h := congrArg (eval ρ) hq
  rwa [Polynomial.eval_mul, hρ, zero_mul, Polynomial.map_comp, Polynomial.eval_comp] at h

end Roots

section Evaluation

variable {p : ℕ} {ι : Type} {dep : ι → ℕ} {K S : Type} [CommRing K] [CommRing S] [Algebra K S]

private theorem ev_eq_of_eq_on_support (y y' : CoordinateFamily p ι S) (F : CoordPolynomial K dep)
    (h : ∀ m ∈ F.support, ∀ v ∈ m.support, (y v.1.1).coeff v.1.2 = (y' v.1.1).coeff v.1.2) :
    ev K dep y F = ev K dep y' F := by
  change aeval _ F = aeval _ F
  rw [aeval_def, aeval_def]
  apply eval₂_congr
  intro i m hi hm
  exact h m (mem_support_iff.mpr hm) i hi

end Evaluation

open AtlasAssembly in
public theorem chart_root_value_eq_of_coeff_zero_eq : rootContributionWellDefined := by
  intro 𝒞 d₀ d' g e a b a₀ c p _ P hP S _ _ x ρ ρ' hAevalZero21 hu hρ hRhoSpec h0
  have : CharP S p := charP_of_injective_algebraMap (algebraMap (PrimeCoordinates.PrimeFieldClosure p) S).injective p
  have hu' : IsUnit (x (den c)) := WittVector.isUnit_of_coeff_zero_ne_zero _ hu.ne_zero
  have hCoeffZero : (((embeddingPoly c).map (evalAtPoint3 x)).eval ρ).coeff 0 =
      (((embeddingPoly c).map (evalAtPoint3 x)).eval ρ').coeff 0 := witt_eval_coeff_zero_congr _ h0
  have hD : (((Polynomial.derivative (baseMinpoly c)).map (evalAtPoint3 x)).eval
      (((embeddingPoly c).map (evalAtPoint3 x)).eval ρ)).coeff 0 =
      (((Polynomial.derivative (baseMinpoly c)).map (evalAtPoint3 x)).eval
        (((embeddingPoly c).map (evalAtPoint3 x)).eval ρ')).coeff 0 := witt_eval_coeff_zero_congr _ hCoeffZero
  have hy0 : ∀ v, (copyPointAt c x ρ v).coeff 0 = (copyPointAt c x ρ' v).coeff 0 :=
    fun v => witt_eval_coeff_zero_congr _ h0
  have hB0 : ∀ f, (((formCoeffPoly c f).map (evalAtPoint3 x)).eval ρ).coeff 0 =
      (((formCoeffPoly c f).map (evalAtPoint3 x)).eval ρ').coeff 0 := fun f => witt_eval_coeff_zero_congr _ h0
  have hEvalSpec : (∀ f, ev (PrimeCoordinates.PrimeFieldClosure p) 𝒞.depth (copyPointAt c x ρ) (P f) =
      ev (PrimeCoordinates.PrimeFieldClosure p) 𝒞.depth (copyPointAt c x ρ') (P f)) →
      rootContribution g a b a₀ c P x ρ = rootContribution g a b a₀ c P x ρ' := by
    intro hEq
    simp only [rootContribution, hD, hB0, hEq, hy0]
  by_cases hD0 : (((Polynomial.derivative (baseMinpoly c)).map (evalAtPoint3 x)).eval
      (((embeddingPoly c).map (evalAtPoint3 x)).eval ρ)).coeff 0 = 0
  · by_cases hg : g = 0
    · refine hEvalSpec fun f => ev_eq_of_eq_on_support _ _ _ fun m hm v hvMem => ?_
      have hw : Finsupp.weight (fun v : CoordinateModels.WittPolynomials.CoordIndex 𝒞.depth => v.1.2) m = 0 :=
        Nat.eq_zero_of_le_zero ((le_weightedTotalDegree _ hm).trans (hg ▸ (hP.1 f).2.2))
      rw [Finsupp.weight_apply, Finsupp.sum, Finset.sum_eq_zero_iff] at hw
      have hMvNeZero : m v ≠ 0 := Finsupp.mem_support_iff.mp hvMem
      have hVZero : v.1.2 = 0 := by
        have := hw v hvMem
        simp only [smul_eq_mul, mul_eq_zero] at this
        exact this.resolve_left hMvNeZero
      rw [hVZero]
      exact hy0 _
    · by_cases ha : a = 0
      · simp only [rootContribution, ha, hy0, mul_zero, pow_zero, zero_mul, Nat.sub_zero]
      · have hProductNeZero2 : p * g * a ≠ 0 :=
          mul_ne_zero (mul_ne_zero (Fact.out : p.Prime).ne_zero hg) ha
        simp only [rootContribution, ← hD, hD0, zero_pow hProductNeZero2, zero_mul]
  · have hC := chart_comp_relation_eval_zero hAevalZero21 hu' hρ
    have hC' := chart_comp_relation_eval_zero hAevalZero21 hu' hRhoSpec
    have e1 := witt_eval_coeff_one ((baseMinpoly c).map (evalAtPoint3 x))
      (((embeddingPoly c).map (evalAtPoint3 x)).eval ρ)
    have e2 := witt_eval_coeff_one ((baseMinpoly c).map (evalAtPoint3 x))
      (((embeddingPoly c).map (evalAtPoint3 x)).eval ρ')
    rw [hC, Polynomial.derivative_map] at e1
    rw [hC', Polynomial.derivative_map, ← hCoeffZero, ← hD] at e2
    have hCoeffOne : (((embeddingPoly c).map (evalAtPoint3 x)).eval ρ).coeff 1 =
        (((embeddingPoly c).map (evalAtPoint3 x)).eval ρ').coeff 1 := by
      refine mul_left_cancel₀ (pow_ne_zero p hD0) ?_
      rw [WittVector.zero_coeff] at e1 e2
      linear_combination e2 - e1
    have hInlEval : ∀ (a' : 𝒞.θ) (r : WittVector p S), copyPointAt c x r (Sum.inl a') =
        (∑ k : Fin d₀, Polynomial.C (evalAtPoint3 x (X (baseVarCoord c a' k))) * Polynomial.X ^ (k : ℕ)).eval
          (((embeddingPoly c).map (evalAtPoint3 x)).eval r) := by
      intro a' r
      simp [copyPointAt, coordinatePolynomial2, baseElementPoly, Polynomial.map_sum, Polynomial.eval_finsetSum]
    refine hEvalSpec fun f => ev_eq_of_eq_on_support _ _ _ fun m _ v _ => ?_
    obtain ⟨⟨l, n⟩, hn⟩ := v
    rcases l with a' | j
    · change n < 2 at hn
      interval_cases n
      · exact hy0 _
      · change (copyPointAt c x ρ (Sum.inl a')).coeff 1 = (copyPointAt c x ρ' (Sum.inl a')).coeff 1
        rw [hInlEval, hInlEval]
        conv_lhs => rw [witt_eval_coeff_one]
        conv_rhs => rw [witt_eval_coeff_one]
        rw [← hCoeffZero, hCoeffOne, witt_eval_coeff_zero_congr (Polynomial.derivative _) hCoeffZero]
    · change n < 1 at hn
      obtain rfl : n = 0 := by omega
      exact hy0 _

end ArithmeticCore.AbelianHeights2
