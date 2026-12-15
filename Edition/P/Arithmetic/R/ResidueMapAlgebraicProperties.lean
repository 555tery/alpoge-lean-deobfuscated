/- Reading edition
Proves that the residue reduction map is additive, multiplicative and compatible with
inverses, sums, products, polynomial evaluation and spans on the valuation ring, and that
good parameters behave well under inversion.
-/

module
public import P.Arithmetic.R.ResidueReductionOfFunctionFields

@[expose] public section

noncomputable section

namespace ArithmeticCore.FrobeniusProjectiveFiltration

open coordinateData.V FunctionFields IntermediateField Module Polynomial

namespace FrobeniusPointReduction

variable {k L residueField6 boundedField : Type} [Field k] [Field L] [Algebra k L] [Field residueField6] [Field boundedField] [Algebra residueField6 boundedField]
  {R : FrobeniusPointReduction k L residueField6 boundedField}

theorem mem_iff_valuation_le_one {f : L} : f ∈ R.W ↔ R.valuation4 f ≤ 1 :=
  (R.W.valuation_le_one_iff f).symm

private theorem reduce_eq_of_mem (f : L) (hf : f ∈ R.W) : R.residueMap8 f = R.residueMap10 ⟨f, hf⟩ := by
  simp [residueMap8, hf]

private theorem reduceBase_eq_of_mem (a : k) (ha : a ∈ R.baseValuationSubring) :
    R.reduceBase a = R.baseMap9 ⟨a, ha⟩ := by
  simp [reduceBase, ha]

theorem reduce_coe (f : R.W) : R.residueMap8 f = R.residueMap10 f :=
  reduce_eq_of_mem _ f.2

theorem reduce_of_not_mem {f : L} (hf : f ∉ R.W) : R.residueMap8 f = 0 := by
  simp [residueMap8, hf]

theorem reduceBase_coe (a : R.baseValuationSubring) : R.reduceBase a = R.baseMap9 a :=
  reduceBase_eq_of_mem _ a.2

@[simp] theorem reduce_zero2 : R.residueMap8 0 = 0 := by
  rw [reduce_eq_of_mem 0 (zero_mem _), ← map_zero R.residueMap10]
  rfl

@[simp] theorem reduce_one2 : R.residueMap8 1 = 1 := by
  rw [reduce_eq_of_mem 1 (one_mem _), ← map_one R.residueMap10]
  rfl

theorem reduce_add2 {f g : L} (hf : f ∈ R.W) (hg : g ∈ R.W) :
    R.residueMap8 (f + g) = R.residueMap8 f + R.residueMap8 g := by
  rw [reduce_eq_of_mem _ (add_mem hf hg), reduce_eq_of_mem _ hf, reduce_eq_of_mem _ hg, ← map_add]
  rfl

theorem reduce_neg (f : L) : R.residueMap8 (-f) = -R.residueMap8 f := by
  by_cases hf : f ∈ R.W
  · rw [reduce_eq_of_mem _ (neg_mem hf), reduce_eq_of_mem _ hf, ← map_neg]
    rfl
  · rw [reduce_of_not_mem hf, reduce_of_not_mem (by rwa [neg_mem_iff]), neg_zero]

theorem reduce_sub {f g : L} (hf : f ∈ R.W) (hg : g ∈ R.W) :
    R.residueMap8 (f - g) = R.residueMap8 f - R.residueMap8 g := by
  rw [sub_eq_add_neg, reduce_add2 hf (neg_mem hg), reduce_neg, sub_eq_add_neg]

theorem reduce_mul3 {f g : L} (hf : f ∈ R.W) (hg : g ∈ R.W) :
    R.residueMap8 (f * g) = R.residueMap8 f * R.residueMap8 g := by
  rw [reduce_eq_of_mem _ (mul_mem hf hg), reduce_eq_of_mem _ hf, reduce_eq_of_mem _ hg, ← map_mul]
  rfl

theorem reduce_pow2 (f : L) (n : ℕ) : R.residueMap8 (f ^ n) = R.residueMap8 f ^ n := by
  by_cases hf : f ∈ R.W
  · rw [reduce_eq_of_mem _ (pow_mem hf n), reduce_eq_of_mem _ hf, ← map_pow]
    rfl
  · cases n with
    | zero => simp
    | succ n =>
      have hfNeZero2 : f ≠ 0 := fun h => hf (h ▸ zero_mem _)
      have hinv : f⁻¹ ∈ R.W := (R.W.mem_or_inv_mem f).resolve_left hf
      have hPowBound8 : f ^ (n + 1) ∉ R.W := fun h => hf (by
        have : f ^ (n + 1) * f⁻¹ ^ n = f := by
          rw [inv_pow, pow_succ, mul_comm (f ^ n) f, mul_assoc, mul_inv_cancel₀ (pow_ne_zero n hfNeZero2),
            mul_one]
        exact this ▸ mul_mem h (pow_mem hinv n))
      rw [reduce_of_not_mem hPowBound8, reduce_of_not_mem hf, zero_pow n.succ_ne_zero]

theorem reduce_sum2 {ι : Type} {s : Finset ι} {f : ι → L} (hf : ∀ i ∈ s, f i ∈ R.W) :
    R.residueMap8 (∑ i ∈ s, f i) = ∑ i ∈ s, R.residueMap8 (f i) := by
  classical
  induction s using Finset.induction_on with
  | empty => simp
  | insert a s ha ih =>
    have hs : ∀ i ∈ s, f i ∈ R.W := fun i hi => hf i (Finset.mem_insert_of_mem hi)
    rw [Finset.sum_insert ha, Finset.sum_insert ha,
      reduce_add2 (hf a (Finset.mem_insert_self a s)) (sum_mem hs), ih hs]

theorem reduce_prod {ι : Type} {s : Finset ι} {f : ι → L} (hf : ∀ i ∈ s, f i ∈ R.W) :
    R.residueMap8 (∏ i ∈ s, f i) = ∏ i ∈ s, R.residueMap8 (f i) := by
  classical
  induction s using Finset.induction_on with
  | empty => simp
  | insert a s ha ih =>
    have hs : ∀ i ∈ s, f i ∈ R.W := fun i hi => hf i (Finset.mem_insert_of_mem hi)
    rw [Finset.prod_insert ha, Finset.prod_insert ha,
      reduce_mul3 (hf a (Finset.mem_insert_self a s)) (prod_mem hs), ih hs]

theorem reduce_eq_zero_iff_valuation_lt_one2 {f : L} (hf : f ∈ R.W) : R.residueMap8 f = 0 ↔ R.valuation4 f < 1 := by
  rw [reduce_eq_of_mem _ hf, R.redEqZeroIff]

theorem reduce_ne_zero_iff_valuation_eq_one {f : L} : R.residueMap8 f ≠ 0 ↔ R.valuation4 f = 1 := by
  by_cases hf : f ∈ R.W
  · rw [ne_eq, reduce_eq_zero_iff_valuation_lt_one2 hf, not_lt]
    exact ⟨fun h => le_antisymm (mem_iff_valuation_le_one.1 hf) h, fun h => h.ge⟩
  · rw [reduce_of_not_mem hf]
    exact ⟨fun h => absurd rfl h, fun h => absurd (mem_iff_valuation_le_one.2 h.le) hf⟩

private theorem reduce_eq_zero_of_inv_not_mem {f : L} (hinv : f⁻¹ ∉ R.W) :
    R.residueMap8 f = 0 := by
  by_contra h
  have h1 := reduce_ne_zero_iff_valuation_eq_one.1 h
  exact hinv (mem_iff_valuation_le_one.2 (by rw [map_inv₀, h1, inv_one]))

theorem reduce_inv (f : L) : R.residueMap8 f⁻¹ = (R.residueMap8 f)⁻¹ := by
  by_cases hf : f ∈ R.W
  · by_cases hinv : f⁻¹ ∈ R.W
    · by_cases h0 : f = 0
      · simp [h0]
      · refine eq_inv_of_mul_eq_one_right ?_
        rw [← reduce_mul3 hf hinv, mul_inv_cancel₀ h0, reduce_one2]
    · rw [reduce_of_not_mem hinv, reduce_eq_zero_of_inv_not_mem hinv, inv_zero]
  · rw [reduce_of_not_mem hf, inv_zero,
      reduce_eq_zero_of_inv_not_mem (f := f⁻¹) (by rwa [inv_inv])]

theorem div_mem_and_reduce_div {f g : L} (hf : f ∈ R.W) (hg : R.valuation4 g = 1) :
    f / g ∈ R.W ∧ R.residueMap8 (f / g) = R.residueMap8 f / R.residueMap8 g := by
  have hinv : g⁻¹ ∈ R.W := mem_iff_valuation_le_one.2 (by rw [map_inv₀, hg, inv_one])
  refine ⟨div_eq_mul_inv f g ▸ mul_mem hf hinv, ?_⟩
  rw [div_eq_mul_inv, reduce_mul3 hf hinv, reduce_inv, div_eq_mul_inv]

theorem reduce_surjective (b : boundedField) : ∃ f ∈ R.W, R.residueMap8 f = b := by
  obtain ⟨f, rfl⟩ := R.residue_surjective2 b
  exact ⟨f, f.2, reduce_coe f⟩

theorem reduceBase_surjective (b : residueField6) : ∃ a ∈ R.baseValuationSubring, R.reduceBase a = b := by
  obtain ⟨a, rfl⟩ := R.baseRedSurjective b
  exact ⟨a, a.2, reduceBase_coe a⟩

theorem reduce_algebraMap (a : k) :
    R.residueMap8 (algebraMap k L a) = algebraMap residueField6 boundedField (R.reduceBase a) := by
  by_cases ha : a ∈ R.baseValuationSubring
  · rw [reduce_eq_of_mem _ ha, reduceBase_eq_of_mem _ ha]
    exact R.redAlgebraMap ⟨a, ha⟩
  · rw [reduce_of_not_mem ha]
    simp [reduceBase, ha]

theorem reduceBase_eq_zero_iff {a : k} (ha : a ∈ R.baseValuationSubring) :
    R.reduceBase a = 0 ↔ R.valuation4 (algebraMap k L a) < 1 := by
  rw [← map_eq_zero_iff _ (algebraMap residueField6 boundedField).injective, ← reduce_algebraMap,
    reduce_eq_zero_iff_valuation_lt_one2 ha]

theorem smul_mem_and_reduce_smul {a : k} {f : L} (ha : a ∈ R.baseValuationSubring) (hf : f ∈ R.W) :
    a • f ∈ R.W ∧ R.residueMap8 (a • f) = R.reduceBase a • R.residueMap8 f := by
  rw [Algebra.smul_def, Algebra.smul_def]
  exact ⟨mul_mem ha hf, by rw [reduce_mul3 ha hf, reduce_algebraMap]⟩

private def baseToValuationRing (R : FrobeniusPointReduction k L residueField6 boundedField) : R.baseValuationSubring →+* R.W :=
  (algebraMap k L).restrict R.baseValuationSubring R.W fun _ ha => ha

private theorem residue_comp_baseInclusion :
    R.residueMap10.comp (baseToValuationRing R) = (algebraMap residueField6 boundedField).comp R.baseMap9 :=
  RingHom.ext fun a => R.redAlgebraMap a

private theorem aeval_eq_coe_eval_two {x : L} (hx : x ∈ R.W) (p : R.baseValuationSubring[X]) :
    aeval x p = ((p.eval₂ (baseToValuationRing R) ⟨x, hx⟩ : R.W) : L) := by
  rw [aeval_def, ← R.W.subtype_apply, hom_eval₂]
  rfl

private theorem residue_eval_eq_aeval {x : L} (hx : x ∈ R.W) (p : R.baseValuationSubring[X]) :
    R.residueMap10 (p.eval₂ (baseToValuationRing R) ⟨x, hx⟩) = aeval (R.residueMap8 x) (p.map R.baseMap9) := by
  rw [hom_eval₂, residue_comp_baseInclusion, aeval_def, eval₂_map, reduce_eq_of_mem _ hx]

theorem aeval_mem_and_reduce_aeval {x : L} (hx : x ∈ R.W) (p : R.baseValuationSubring[X]) :
    aeval x p ∈ R.W ∧ R.residueMap8 (aeval x p) = aeval (R.residueMap8 x) (p.map R.baseMap9) := by
  rw [aeval_eq_coe_eval_two hx]
  exact ⟨Subtype.prop _, by rw [reduce_coe, residue_eval_eq_aeval]⟩

theorem aevalAeval_mem_and_reduce {x y : L} (hx : x ∈ R.W) (hy : y ∈ R.W) (p : R.baseValuationSubring[X][X]) :
    aevalAeval x y p ∈ R.W ∧ R.residueMap8 (aevalAeval x y p) =
      aevalAeval (R.residueMap8 x) (R.residueMap8 y) (p.map (mapRingHom R.baseMap9)) := by
  let E : R.baseValuationSubring[X][X] →+* R.W :=
    eval₂RingHom (eval₂RingHom (baseToValuationRing R) ⟨x, hx⟩) ⟨y, hy⟩
  have h1 : ((aevalAeval x y : R.baseValuationSubring[X][X] →ₐ[R.baseValuationSubring] L) : _ →+* L) =
      R.W.subtype.comp E := by
    refine ringHom_ext (fun a => ?_) ?_
    · simp only [RingHom.coe_coe, aevalAeval_C, RingHom.comp_apply,
        E, eval₂_C, coe_eval₂RingHom]
      exact aeval_eq_coe_eval_two hx a
    · simp [E]
  have h2 : R.residueMap10.comp E = ((aevalAeval (R.residueMap8 x) (R.residueMap8 y) :
      residueField6[X][X] →ₐ[residueField6] boundedField) : _ →+* boundedField).comp (mapRingHom (mapRingHom R.baseMap9)) := by
    refine ringHom_ext (fun a => ?_) ?_
    · simp only [RingHom.comp_apply, E, eval₂_C, coe_eval₂RingHom,
        coe_mapRingHom, map_C, RingHom.coe_coe, aevalAeval_C]
      exact residue_eval_eq_aeval hx a
    · simp [E, reduce_eq_of_mem _ hy]
  have h3 : aevalAeval x y p = (E p : L) := congrArg (fun φ : _ →+* L => φ p) h1
  refine ⟨h3 ▸ (E p).2, ?_⟩
  rw [h3, reduce_coe]
  exact congrArg (fun φ : _ →+* boundedField => φ p) h2

theorem exists_poly_lift_of_coeff_mem {p : k[X]} (hp : ∀ i, p.coeff i ∈ R.baseValuationSubring) :
    ∃ q : R.baseValuationSubring[X], q.map (algebraMap R.baseValuationSubring k) = p ∧ q.natDegree = p.natDegree := by
  have hl : p ∈ lifts (algebraMap R.baseValuationSubring k) :=
    (lifts_iff_coeff_lifts p).2 fun n => ⟨⟨p.coeff n, hp n⟩, rfl⟩
  obtain ⟨q, hq⟩ := (mem_lifts p).1 hl
  refine ⟨q, hq, ?_⟩
  rw [← hq, natDegree_map_eq_of_injective fun a b h => Subtype.ext h]

theorem mem_reducedSubmodule_iff {E : Submodule k L} {b : boundedField} :
    b ∈ R.reducedSubmodule E ↔ ∃ f ∈ E, f ∈ R.W ∧ R.residueMap8 f = b := by
  refine ⟨fun hb => ?_, fun ⟨f, hfE, _, hf⟩ => hf ▸ Submodule.subset_span ⟨f, hfE, rfl⟩⟩
  induction hb using Submodule.span_induction with
  | mem b hb =>
    obtain ⟨f, hfE, rfl⟩ := hb
    by_cases hf : f ∈ R.W
    · exact ⟨f, hfE, hf, rfl⟩
    · exact ⟨0, E.zero_mem, zero_mem _, by rw [reduce_zero2, reduce_of_not_mem hf]⟩
  | zero => exact ⟨0, E.zero_mem, zero_mem _, reduce_zero2⟩
  | add b c _ _ hb hc =>
    obtain ⟨f, hfE, hResult3, rfl⟩ := hb
    obtain ⟨g, hg4, hMemW, rfl⟩ := hc
    exact ⟨f + g, E.add_mem hfE hg4, add_mem hResult3 hMemW, reduce_add2 hResult3 hMemW⟩
  | smul c b _ hb =>
    obtain ⟨f, hfE, hResult3, rfl⟩ := hb
    obtain ⟨a, ha, rfl⟩ := R.reduceBase_surjective c
    exact ⟨a • f, E.smul_mem a hfE, (smul_mem_and_reduce_smul ha hResult3).1, (smul_mem_and_reduce_smul ha hResult3).2⟩

theorem reducedSubmodule_le_iff {E : Submodule k L} {E' : Submodule residueField6 boundedField} :
    R.reducedSubmodule E ≤ E' ↔ ∀ f ∈ E, R.residueMap8 f ∈ E' := by
  rw [reducedSubmodule, Submodule.span_le, Set.image_subset_iff]
  exact ⟨fun h f hf => h hf, fun h f hf => h f hf⟩

theorem valuation_eq_one_of_transcendental {x : L} (hx : Transcendental residueField6 (R.residueMap8 x)) :
    R.valuation4 x = 1 :=
  reduce_ne_zero_iff_valuation_eq_one.1 fun h => hx (h ▸ isAlgebraic_zero)

private theorem adjoin_inv_eq_adjoin3 {K E : Type} [Field K] [Field E] [Algebra K E] (y : E) :
    K⟮y⁻¹⟯ = K⟮y⟯ :=
  le_antisymm (adjoin_simple_le_iff.2 (inv_mem (mem_adjoin_simple_self K y)))
    (adjoin_simple_le_iff.2 (by simpa using inv_mem (mem_adjoin_simple_self K y⁻¹)))

theorem IsGoodReductionParameter.inv2 {x : L} (hx : R.IsGoodReductionParameter x) : R.IsGoodReductionParameter x⁻¹ := by
  have h1 := valuation_eq_one_of_transcendental hx.transcendental
  refine ⟨mem_iff_valuation_le_one.2 (by rw [map_inv₀, h1, inv_one]), ?_, ?_⟩
  · rw [reduce_inv]
    exact fun h => hx.transcendental (IsAlgebraic.inv_iff.1 h)
  · rw [reduce_inv, adjoin_inv_eq_adjoin3, adjoin_inv_eq_adjoin3]
    exact hx.finrank_eq

theorem IsGoodReductionOver.is_good_reduction {K : Type} [Field K] [Algebra K L] (h : R.IsGoodReductionOver K) : R.IsGoodReduction := by
  obtain ⟨x, hx⟩ := h.exists_base_element
  exact ⟨⟨_, hx⟩, h.genusEq⟩

theorem IsGoodReduction.isGoodReductionOver_self (h : R.IsGoodReduction) : R.IsGoodReductionOver L := by
  obtain ⟨x, hx⟩ := h.exists_base_element
  refine ⟨⟨x, by simpa using hx⟩, h.genusEq, eq_top_iff.2 fun b _ => ?_⟩
  obtain ⟨f, -, hf⟩ := R.reduce_surjective b
  exact subset_adjoin residueField6 _ ⟨f, by simpa using hf⟩

end FrobeniusPointReduction

end ArithmeticCore.FrobeniusProjectiveFiltration
