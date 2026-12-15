/- Reading edition
Shows adjoin elements are bivariate polynomial values and field elements are quotients,
then builds a Frobenius point reduction from a valuation subring when generic and reduced
plane models match.
-/

module
public import P.Arithmetic.L.LocalizationForPointReduction
public import P.Arithmetic.G.GoodReductionFrameConstruction
public import P.Arithmetic.P.PlaneModelsAndSeparatingParameters

@[expose] public section

noncomputable section

namespace ArithmeticCore.FrobeniusProjectiveFiltration

open coordinateData.V FunctionFields IntermediateField Module Polynomial
open scoped Polynomial.Bivariate

variable {k L residueField6 boundedField : Type} [Field k] [Field L] [Algebra k L] [Field residueField6] [Field boundedField] [Algebra residueField6 boundedField]

theorem exists_bivariate_poly_of_mem_adjoin {F E : Type} [Field F] [Field E] [Algebra F E] {x y z : E}
    (hz : z ∈ Algebra.adjoin F {x, y}) : ∃ p : F[X][Y], aevalAeval x y p = z := by
  have hle : Algebra.adjoin F {x, y} ≤ (aevalAeval x y : F[X][Y] →ₐ[F] E).range := by
    rw [Algebra.adjoin_le_iff, Set.insert_subset_iff, Set.singleton_subset_iff]
    exact ⟨⟨C X, aevalAeval_X x y⟩, ⟨Y, aevalAeval_Y x y⟩⟩
  exact hle hz

theorem exists_bivariate_fraction {F E : Type} [Field F] [Field E] [Algebra F E] {x y : E}
    (htop : adjoin F {x, y} = ⊤) (g : E) :
    ∃ p q : F[X][Y], aevalAeval x y q ≠ 0 ∧ g = aevalAeval x y p / aevalAeval x y q := by
  have hg : g ∈ adjoin F {x, y} := htop ▸ IntermediateField.mem_top
  obtain ⟨a, ha, b, hb, rfl⟩ := mem_adjoin_iff_div.1 hg
  obtain ⟨p, rfl⟩ := exists_bivariate_poly_of_mem_adjoin ha
  obtain ⟨q, rfl⟩ := exists_bivariate_poly_of_mem_adjoin hb
  by_cases hq : aevalAeval x y q = 0
  · exact ⟨0, 1, by simp, by simp [hq]⟩
  · exact ⟨p, q, hq, rfl⟩

theorem exists_frobenius_point_reduction (V : ValuationSubring k) (r : V →+* residueField6) (hr : Function.Surjective r)
    (hr₀ : ∀ a : V, r a = 0 ↔ V.valuation (a : k) < 1) {G : V[X][Y]} {x y : L} {stageCost yb : boundedField}
    (h : IsPlaneModel x y (G.map (mapRingHom (algebraMap V k))))
    (hb : IsPlaneModel stageCost yb (G.map (mapRingHom r))) :
    ∃ R : FrobeniusPointReduction k L residueField6 boundedField, R.baseValuationSubring = V ∧ (∀ a : V, R.reduceBase a = r a) ∧ y ∈ R.W ∧
      R.residueMap8 x = stageCost ∧ R.residueMap8 y = yb ∧ R.IsGoodReductionParameter x := by
  set f : V →+* k := algebraMap V k with hf
  have hinj : Function.Injective (mapRingHom f) :=
    map_injective f (show Function.Injective (fun a : V => (a : k)) from Subtype.val_injective)
  have hGAux2 : G.Monic := monic_of_injective hinj h.monic
  have hNatDeg3 : (G.map (mapRingHom f)).natDegree = G.natDegree := hGAux2.natDegree_map _
  have hNatDeg6 : (G.map (mapRingHom r)).natDegree = G.natDegree := hGAux2.natDegree_map _
  let ev : V[X][Y] →+* L :=
    (aevalAeval x y : k[X][Y] →ₐ[k] L).toRingHom.comp (mapRingHom (mapRingHom f))
  let norm_eval_le_pow : V[X][Y] →+* boundedField :=
    (aevalAeval stageCost yb : residueField6[X][Y] →ₐ[residueField6] boundedField).toRingHom.comp (mapRingHom (mapRingHom r))
  have hRealization : ∀ u, ev u = aevalAeval x y (u.map (mapRingHom f)) := fun _ => rfl
  have hEvalDef7 : ∀ u, norm_eval_le_pow u = aevalAeval stageCost yb (u.map (mapRingHom r)) := fun _ => rfl
  have hKer : ∀ u, ev u = 0 → norm_eval_le_pow u = 0 := by
    intro u hu
    have hDivEq2 := modByMonic_add_div u G
    have hCongr3 : (u %ₘ G).map (mapRingHom f) = 0 := by
      apply h.eq_zero_of_degree_lt_of_eval_zero
      · rw [degree_map_eq_of_injective hinj, hNatDeg3]
        exact (degree_modByMonic_lt _ hGAux2).trans_eq (degree_eq_natDegree hGAux2.ne_zero)
      · have h1 := congrArg ev hDivEq2
        rw [map_add, map_mul, hu, hRealization G, h.aeval_eq_zero, zero_mul, add_zero] at h1
        rw [← hRealization]
        exact h1
    rw [Polynomial.map_eq_zero_iff hinj] at hCongr3
    rw [← hDivEq2, hCongr3, zero_add, map_mul, hEvalDef7 G, hb.aeval_eq_zero, zero_mul]
  let A : Subring L := ev.range
  have hsurj : Function.Surjective ev.rangeRestrict := RingHom.rangeRestrict_surjective ev
  have hKerEq : RingHom.ker ev.rangeRestrict ≤ RingHom.ker norm_eval_le_pow := fun u hu => by
    rw [RingHom.mem_ker] at hu ⊢
    exact hKer u (congrArg Subtype.val hu)
  let ρ : A →+* boundedField := ev.rangeRestrict.liftOfSurjective hsurj ⟨norm_eval_le_pow, hKerEq⟩
  have hρ : ∀ u, ρ (ev.rangeRestrict u) = norm_eval_le_pow u := fun u =>
    RingHom.liftOfRightInverse_comp_apply _ _ _ _ _
  have hEvalC2 : ∀ a : V, ev (C (C a)) = algebraMap k L a := fun a => by
    rw [hRealization]; simp [hf]
  have hEvalC4 : ∀ a : V, norm_eval_le_pow (C (C a)) = algebraMap residueField6 boundedField (r a) := fun a => by
    rw [hEvalDef7]; simp
  have hVAux8 : ∀ a : V, algebraMap k L a ∈ A := fun a => ⟨C (C a), hEvalC2 a⟩
  have hRhoNe : ∀ a : V, ρ ⟨algebraMap k L a, hVAux8 a⟩ = algebraMap residueField6 boundedField (r a) := fun a => by
    rw [← hEvalC4, ← hρ]
    congr 1
    exact Subtype.ext (hEvalC2 a).symm
  have hLUpper : ∀ g : boundedField, ∃ a b : A, ρ b ≠ 0 ∧ g = ρ a / ρ b := by
    intro g
    obtain ⟨p, q, hq, rfl⟩ := exists_bivariate_fraction hb.heightBound22 g
    have hs := map_surjective (mapRingHom r) (map_surjective r hr)
    obtain ⟨P, rfl⟩ := hs p
    obtain ⟨Q, rfl⟩ := hs q
    refine ⟨ev.rangeRestrict P, ev.rangeRestrict Q, ?_, ?_⟩
    · rw [hρ, hEvalDef7]; exact hq
    · rw [hρ, hρ, hEvalDef7, hEvalDef7]
  have hScale9 : ∀ p : k[X][Y], aevalAeval x y p ≠ 0 →
      ∃ (c : k) (u : V[X][Y]), norm_eval_le_pow u ≠ 0 ∧ aevalAeval x y p = algebraMap k L c * ev u := by
    intro p hp
    set hgLe2 := G.map (mapRingHom f) with hGrowth5
    set p' := p %ₘ hgLe2 with hScale19
    have hp' : aevalAeval x y p' = aevalAeval x y p := by
      have h1 := congrArg (aevalAeval x y : k[X][Y] →ₐ[k] L) (modByMonic_add_div p hgLe2)
      rw [map_add, map_mul, h.aeval_eq_zero, zero_mul, add_zero] at h1
      exact h1
    have hpPrimeNeZero : p' ≠ 0 := fun h0 => hp (by rw [← hp', h0, map_zero])
    have hDegLt4 : p'.degree < G.natDegree := by
      rw [← hNatDeg3]
      exact (degree_modByMonic_lt _ h.monic).trans_eq (degree_eq_natDegree h.monic.ne_zero)
    let s : Finset (Σ _ : ℕ, ℕ) := p'.support.sigma fun j => (p'.coeff j).support
    have hs : s.Nonempty := by
      obtain ⟨j, hj⟩ : ∃ j, p'.coeff j ≠ 0 := by
        by_contra hc
        push Not at hc
        exact hpPrimeNeZero (Polynomial.ext hc)
      obtain ⟨i, hi⟩ : ∃ i, (p'.coeff j).coeff i ≠ 0 := by
        by_contra hc
        push Not at hc
        exact hj (Polynomial.ext hc)
      exact ⟨⟨j, i⟩, Finset.mem_sigma.2 ⟨mem_support_iff.2 hj, mem_support_iff.2 hi⟩⟩
    obtain ⟨⟨j₀, i₀⟩, hmem, hmax⟩ :=
      s.exists_max_image (fun termIndex => V.valuation ((p'.coeff termIndex.1).coeff termIndex.2)) hs
    set c := (p'.coeff j₀).coeff i₀ with hcEq
    have hc : c ≠ 0 := mem_support_iff.1 (Finset.mem_sigma.1 hmem).2
    have hle : ∀ j i, V.valuation ((p'.coeff j).coeff i) ≤ V.valuation c := by
      intro j i
      by_cases h0 : (p'.coeff j).coeff i = 0
      · rw [h0, map_zero]; exact zero_le
      · have hj : p'.coeff j ≠ 0 := fun h1 => h0 (by rw [h1, coeff_zero])
        exact hmax ⟨j, i⟩ (Finset.mem_sigma.2 ⟨mem_support_iff.2 hj, mem_support_iff.2 h0⟩)
    set q := C (C c⁻¹) * p' with hqDef2
    have hqc : ∀ j i, (q.coeff j).coeff i = c⁻¹ * (p'.coeff j).coeff i := fun j i => by
      rw [hqDef2, coeff_C_mul, coeff_C_mul]
    have hqV : ∀ j i, (q.coeff j).coeff i ∈ V := fun j i => by
      rw [← V.valuation_le_one_iff, hqc, map_mul, map_inv₀]
      have hWitness : V.valuation c ≠ 0 := by rwa [ne_eq, map_eq_zero]
      calc (V.valuation c)⁻¹ * V.valuation ((p'.coeff j).coeff i)
          ≤ (V.valuation c)⁻¹ * V.valuation c := by gcongr; exact hle j i
        _ = 1 := inv_mul_cancel₀ hWitness
    obtain ⟨Q, hQ⟩ : ∃ Q : V[X][Y], Q.map (mapRingHom f) = q := by
      refine (mem_lifts (f := mapRingHom f) q).1 ((lifts_iff_coeff_lifts q).2 fun j => ?_)
      obtain ⟨P, hP⟩ := (mem_lifts (f := f) (q.coeff j)).1
        ((lifts_iff_coeff_lifts (q.coeff j)).2 fun i => ⟨⟨_, hqV j i⟩, rfl⟩)
      exact ⟨P, hP⟩
    have hQLower : (Q.coeff j₀).coeff i₀ = 1 := by
      have h1 := congrArg (fun P : k[X][Y] => (P.coeff j₀).coeff i₀) hQ
      simp only [coeff_map, coe_mapRingHom] at h1
      rw [hqc, inv_mul_cancel₀ hc] at h1
      exact Subtype.ext h1
    refine ⟨c, Q, ?_, ?_⟩
    · intro h0
      rw [hEvalDef7] at h0
      have hz := hb.eq_zero_of_degree_lt_of_eval_zero ?_ h0
      · have h2 := congrArg (fun P : residueField6[X][Y] => (P.coeff j₀).coeff i₀) hz
        simp only [coeff_map, coe_mapRingHom, hQLower, map_one, coeff_zero] at h2
        exact one_ne_zero h2
      · rw [hNatDeg6]
        calc (Q.map (mapRingHom r)).degree ≤ Q.degree := degree_map_le
          _ = q.degree := by rw [← hQ, degree_map_eq_of_injective hinj]
          _ = p'.degree := by rw [hqDef2, degree_C_mul (C_ne_zero.2 (inv_ne_zero hc))]
          _ < G.natDegree := hDegLt4
    · rw [hRealization, hQ, hqDef2, map_mul, ← hp', aevalAeval_C, aeval_C, ← mul_assoc, ← map_mul,
        mul_inv_cancel₀ hc, map_one, one_mul]
  have hL : ∀ g : L, g ≠ 0 → ∃ (c : k) (a b : A), ρ a ≠ 0 ∧ ρ b ≠ 0 ∧ g = algebraMap k L c * a / b := by
    intro g hg
    obtain ⟨p, q, hq, rfl⟩ := exists_bivariate_fraction h.heightBound22 g
    have hp : aevalAeval x y p ≠ 0 := fun h0 => hg (by rw [h0, zero_div])
    obtain ⟨c₁, u₁, hu₁, e₁⟩ := hScale9 p hp
    obtain ⟨c₂, secondVolume, hu₂, e₂⟩ := hScale9 q hq
    rw [e₂] at hq
    obtain ⟨hc₂, hv₂⟩ := mul_ne_zero_iff.1 hq
    refine ⟨c₁ / c₂, ev.rangeRestrict u₁, ev.rangeRestrict secondVolume, by rwa [hρ], by rwa [hρ], ?_⟩
    rw [e₁, e₂, map_div₀]
    simp only [RingHom.coe_rangeRestrict]
    field_simp
  obtain ⟨R, hSubset2, hWeighted2, hRA⟩ := exists_reduction_of_fraction_reps V r hr hr₀ A ρ hVAux8 hRhoNe hL hLUpper
  have hres : ∀ u, ev u ∈ R.W ∧ R.residueMap8 (ev u) = norm_eval_le_pow u := fun u => by
    have := hRA (ev.rangeRestrict u)
    rwa [hρ] at this
  have hx : ev (C X) = x := by rw [hRealization]; simp
  have hy : ev Y = y := by rw [hRealization]; simp
  have hxb : norm_eval_le_pow (C X) = stageCost := by rw [hEvalDef7]; simp
  have hyb : norm_eval_le_pow Y = yb := by rw [hEvalDef7]; simp
  obtain ⟨hxW, hxr⟩ := hres (C X)
  obtain ⟨hyAux8, hyr⟩ := hres Y
  rw [hx] at hxW hxr
  rw [hxb] at hxr
  rw [hy] at hyAux8 hyr
  rw [hyb] at hyr
  refine ⟨R, hSubset2, hWeighted2, hyAux8, hxr, hyr, hxW, hxr ▸ hb.transcendental, ?_⟩
  rw [hxr, ← hb.natDegree_eq, ← h.natDegree_eq, hNatDeg6, hNatDeg3]

end ArithmeticCore.FrobeniusProjectiveFiltration
