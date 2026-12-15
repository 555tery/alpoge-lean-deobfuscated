/- Reading edition
Constructs a valuation ring for a rational function field using polynomial denominators
with nonzero reduction and combines residue and Laurent series arguments for genus zero
reduction.
-/

import P.Curves.A.AuxiliaryNonvanishingDependencyAssembly

noncomputable section

namespace ArithmeticCore.SmoothCurveData

open MilnorWood2

namespace rational_model_reduction

open Module IntermediateField NumberField Polynomial IsLocalRing
open ArithmeticCore.MilnorWood2.Field (IsRegularAwayFromCenter forAllLocalDerivations)
open scoped LaurentSeries

section Gauss
variable {F K : Type} [Field F] [Field K] [Algebra F K] (O : ValuationSubring F)

def HasNonzeroReduction (q : O[X]) : Prop := q.map (IsLocalRing.residue O) ≠ 0

theorem nonzero_reduction_mul {p q : O[X]} (hp : HasNonzeroReduction O p) (hq : HasNonzeroReduction O q) : HasNonzeroReduction O (p * q) := by
  unfold HasNonzeroReduction at *; rw [Polynomial.map_mul]; exact mul_ne_zero hp hq

theorem hasNonzeroReduction_one : HasNonzeroReduction O 1 := by unfold HasNonzeroReduction; simp

theorem ne_zero_of_nonzero_reduction {q : O[X]} (hq : HasNonzeroReduction O q) : q ≠ 0 := by
  rintro rfl; exact hq (by simp)

theorem exists_primitive_factorization2 (r : F[X]) (hr : r ≠ 0) : ∃ c : F, c ≠ 0 ∧ ∃ r' : O[X],
    HasNonzeroReduction O r' ∧ r = C c * r'.map (algebraMap O F) := by
  obtain ⟨n, hn, hmax⟩ := r.support.exists_max_image (fun m => O.valuation (r.coeff m))
    (Polynomial.support_nonempty.mpr hr)
  have hc : r.coeff n ≠ 0 := Polynomial.mem_support_iff.mp hn
  have hcoeff : ∀ m, (C (r.coeff n)⁻¹ * r).coeff m ∈ O := by
    intro m
    rw [coeff_C_mul, ← O.valuation_le_one_iff, map_mul, map_inv₀]
    by_cases hm : m ∈ r.support
    · have h0 : (0 : _) < O.valuation (r.coeff n) := by
        rw [zero_lt_iff, Ne, map_eq_zero]; exact hc
      exact (inv_mul_le_one₀ h0).mpr (hmax m hm)
    · rw [Polynomial.notMem_support_iff.mp hm]; simp
  have hl : C (r.coeff n)⁻¹ * r ∈ Polynomial.lifts (algebraMap O F) := by
    rw [Polynomial.lifts_iff_coeff_lifts]
    intro m; exact ⟨⟨_, hcoeff m⟩, rfl⟩
  obtain ⟨r', hr'⟩ := Polynomial.mem_lifts _ |>.mp hl
  refine ⟨r.coeff n, hc, r', ?_, ?_⟩
  · intro h
    have h1 : r'.coeff n = 1 := by
      apply Subtype.ext
      have := congrArg (fun p => p.coeff n) hr'
      simp only [Polynomial.coeff_map, coeff_C_mul] at this
      simpa [inv_mul_cancel₀ hc] using this
    have := congrArg (fun p => p.coeff n) h
    simp [h1] at this
  · rw [hr', ← mul_assoc, ← C_mul, mul_inv_cancel₀ hc, C_1, one_mul]

end Gauss


section Specialization5
variable {F K : Type} [Field F] [Field K] [Algebra F K] (O : ValuationSubring F) (y : K)

theorem aeval_map_algebraMap2 (q : O[X]) : aeval y (q.map (algebraMap O F)) = aeval y q :=
  Polynomial.aeval_map_algebraMap F y q

theorem aeval_ne_zero_of_transcendental7 (hy : Transcendental F y) {q : O[X]} (hq : q ≠ 0) : aeval y q ≠ 0 := by
  rw [← aeval_map_algebraMap2]
  intro h
  apply hq
  have h2 := (transcendental_iff.mp hy) _ h
  exact Polynomial.map_injective _ Subtype.val_injective (by simpa using h2)

def gaussFractionSet : Set K := {f | ∃ p q : O[X], HasNonzeroReduction O q ∧ aeval y q * f = aeval y p}

def gaussSubring : Subring K where
  carrier := gaussFractionSet O y
  zero_mem' := ⟨0, 1, hasNonzeroReduction_one O, by simp⟩
  one_mem' := ⟨1, 1, hasNonzeroReduction_one O, by simp⟩
  add_mem' := by
    rintro a b ⟨p, q, hq, ha⟩ ⟨p', q', hq', hb⟩
    refine ⟨p * q' + p' * q, q * q', nonzero_reduction_mul O hq hq', ?_⟩
    simp only [map_mul, map_add]; rw [← ha, ← hb]; ring
  mul_mem' := by
    rintro a b ⟨p, q, hq, ha⟩ ⟨p', q', hq', hb⟩
    refine ⟨p * p', q * q', nonzero_reduction_mul O hq hq', ?_⟩
    simp only [map_mul]; rw [← ha, ← hb]; ring
  neg_mem' := by
    rintro a ⟨p, q, hq, ha⟩
    exact ⟨-p, q, hq, by simp [← ha]⟩

variable {y}

def gaussValuationSubring (hy : Transcendental F y) (htop : F⟮y⟯ = ⊤) : ValuationSubring K where
  toSubring := gaussSubring O y
  mem_or_inv_mem' := by
    intro f
    have hf : f ∈ F⟮y⟯ := by rw [htop]; trivial
    obtain ⟨r, s, rfl⟩ := (IntermediateField.mem_adjoin_simple_iff F _).mp hf
    by_cases hr : r = 0
    · left; exact ⟨0, 1, hasNonzeroReduction_one O, by simp [hr]⟩
    by_cases hs : s = 0
    · left; exact ⟨0, 1, hasNonzeroReduction_one O, by simp [hs]⟩
    obtain ⟨c, hc, r', hr', rfl⟩ := exists_primitive_factorization2 O r hr
    obtain ⟨d, hd, s', hs', rfl⟩ := exists_primitive_factorization2 O s hs
    have hr0 : aeval y r' ≠ 0 := aeval_ne_zero_of_transcendental7 O y hy (ne_zero_of_nonzero_reduction O hr')
    have hs0 : aeval y s' ≠ 0 := aeval_ne_zero_of_transcendental7 O y hy (ne_zero_of_nonzero_reduction O hs')
    have hdNonneg : algebraMap F K d ≠ 0 := by simpa using hd
    have hc0 : algebraMap F K c ≠ 0 := by simpa using hc
    simp only [map_mul, aeval_C, aeval_map_algebraMap2]
    rcases O.mem_or_inv_mem (c / d) with h | h
    · left
      refine ⟨C ⟨c / d, h⟩ * r', s', hs', ?_⟩
      simp only [map_mul, aeval_C]
      show _ = algebraMap O K ⟨c / d, h⟩ * _
      rw [IsScalarTower.algebraMap_apply O F K]
      change _ = algebraMap F K (c / d) * _
      rw [map_div₀]
      field_simp
    · right
      rw [inv_div] at h
      refine ⟨C ⟨d / c, h⟩ * s', r', hr', ?_⟩
      simp only [map_mul, aeval_C]
      show _ = algebraMap O K ⟨d / c, h⟩ * _
      rw [IsScalarTower.algebraMap_apply O F K]
      change _ = algebraMap F K (d / c) * _
      rw [map_div₀, inv_div]
      field_simp

end Specialization5

section FieldExtension3
variable {F K : Type} [Field F] [Field K] [Algebra F K] {O : ValuationSubring F} {y : K}
variable (hy : Transcendental F y) (htop : F⟮y⟯ = ⊤)

include hy htop in
theorem aeval_mem_gauss (p : O[X]) : aeval y p ∈ gaussValuationSubring O hy htop := ⟨p, 1, hasNonzeroReduction_one O, by simp⟩

include hy htop in
theorem inv_aeval_mem {p : O[X]} (hp : HasNonzeroReduction O p) : (aeval y p)⁻¹ ∈ gaussValuationSubring O hy htop :=
  ⟨1, p, hp, by rw [mul_inv_cancel₀ (aeval_ne_zero_of_transcendental7 O y hy (ne_zero_of_nonzero_reduction O hp))]; simp⟩

theorem exists_isUnit {q : O[X]} (hq : HasNonzeroReduction O q) : ∃ n, IsUnit (q.coeff n) := by
  by_contra h
  push Not at h
  apply hq
  ext n
  simp only [Polynomial.coeff_map, Polynomial.coeff_zero]
  exact (IsLocalRing.residue_eq_zero_iff _).mpr ((IsLocalRing.mem_maximalIdeal _).mpr (h n))

include hy in
theorem eq_of_aeval_eq_transcendental {r s : F[X]} (h : aeval y r = aeval y s) : r = s := by
  have := (transcendental_iff.mp hy) (r - s) (by rw [map_sub, h, sub_self])
  exact sub_eq_zero.mp this

include hy htop in
theorem algebraMap_mem_gauss_iff (a : F) : algebraMap F K a ∈ gaussValuationSubring O hy htop ↔ a ∈ O := by
  constructor
  · rintro ⟨p, q, hq, h⟩
    obtain ⟨n, hn⟩ := exists_isUnit hq
    have h2 : C a * q.map (algebraMap O F) = p.map (algebraMap O F) := by
      apply eq_of_aeval_eq_transcendental hy
      rw [map_mul, aeval_C, aeval_map_algebraMap2, aeval_map_algebraMap2, ← h, mul_comm]
    have h3 := congrArg (fun r => r.coeff n) h2
    simp only [coeff_C_mul, Polynomial.coeff_map] at h3
    have hWitness : O.valuation ((q.coeff n : O) : F) = 1 := (O.valuation_eq_one_iff _).mp hn
    rw [← O.valuation_le_one_iff]
    have h4 : O.valuation a * O.valuation ((q.coeff n : O) : F) ≤ 1 := by
      rw [← map_mul]; exact (O.valuation_le_one_iff _).mpr (by
        change a * algebraMap O F (q.coeff n) ∈ O
        rw [h3]; exact (p.coeff n).2)
    rwa [hWitness, mul_one] at h4
  · intro ha
    exact ⟨C ⟨a, ha⟩, 1, hasNonzeroReduction_one O, by
      simp only [map_one, one_mul, aeval_C]; rfl⟩

include hy htop in
theorem mem_lifts_of_aeval_mem_gauss {r : F[X]} (hr : aeval y r ∈ gaussValuationSubring O hy htop) :
    r ∈ Polynomial.lifts (algebraMap O F) := by
  by_cases h0 : r = 0
  · rw [h0]; exact (Polynomial.lifts _).zero_mem
  obtain ⟨c, hc, r', hr', rfl⟩ := exists_primitive_factorization2 O r h0
  have hc' : c ∈ O := by
    rw [← algebraMap_mem_gauss_iff hy htop]
    have := (gaussValuationSubring O hy htop).mul_mem _ _ hr (inv_aeval_mem hy htop hr')
    rwa [map_mul, aeval_C, aeval_map_algebraMap2, mul_assoc,
      mul_inv_cancel₀ (aeval_ne_zero_of_transcendental7 O y hy (ne_zero_of_nonzero_reduction O hr')), mul_one] at this
  rw [Polynomial.lifts_iff_coeff_lifts]
  intro n
  refine ⟨⟨c, hc'⟩ * r'.coeff n, ?_⟩
  simp [coeff_C_mul]

end FieldExtension3

section JointEstimates
variable {F K : Type} [Field F] [Field K] [Algebra F K] {O : ValuationSubring F} {y : K}

def genericFiberProjection {A B : Subring K} (h : ∀ a ∈ A, a ∈ B) : A →+* B where
  toFun a := ⟨a.1, h a.1 a.2⟩
  map_one' := rfl
  map_mul' _ _ := rfl
  map_zero' := rfl
  map_add' _ _ := rfl

theorem isIntegral_of_subring_le {A B : Subring K} (h : ∀ a ∈ A, a ∈ B) {f : K} (hf : IsIntegral A f) :
    IsIntegral B f :=
  IsIntegral.map_of_comp_eq (genericFiberProjection h) (RingHom.id K) (RingHom.ext fun _ => rfl) hf

variable (hy : Transcendental F y) (htop : F⟮y⟯ = ⊤)

include hy htop in
theorem closure_eq_adjoin_over_valuation (hClosed4 : integralClosureAdjoin F y = Algebra.adjoin F {y}) :
    integralClosureAdjoin O y = Algebra.adjoin O {y} := by
  apply le_antisymm
  · intro f hf
    have hi : IsIntegral (Algebra.adjoin O {y}).toSubring f := hf
    have hAdjoin3 : ∀ a ∈ (Algebra.adjoin O {y}).toSubring, a ∈ (Algebra.adjoin F {y}).toSubring := by
      intro a ha
      change a ∈ Algebra.adjoin O {y} at ha
      rw [Algebra.adjoin_singleton_eq_range_aeval] at ha
      obtain ⟨q, rfl⟩ := ha
      change aeval y q ∈ Algebra.adjoin F {y}
      rw [← aeval_map_algebraMap2, Algebra.adjoin_singleton_eq_range_aeval]
      exact ⟨_, rfl⟩
    have hExt2 : ∀ a ∈ (Algebra.adjoin O {y}).toSubring, a ∈ (gaussValuationSubring O hy htop).toSubring := by
      intro a ha
      change a ∈ Algebra.adjoin O {y} at ha
      rw [Algebra.adjoin_singleton_eq_range_aeval] at ha
      obtain ⟨q, rfl⟩ := ha
      exact aeval_mem_gauss hy htop q
    have hF : f ∈ integralClosureAdjoin F y := isIntegral_of_subring_le hAdjoin3 hi
    have hV : IsIntegral (gaussValuationSubring O hy htop) f := isIntegral_of_subring_le hExt2 hi
    obtain ⟨v, hWitness⟩ := IsIntegrallyClosed.isIntegral_iff.mp hV
    have hMapAux2 : f ∈ gaussValuationSubring O hy htop := by rw [← hWitness]; exact v.2
    rw [hClosed4, Algebra.adjoin_singleton_eq_range_aeval] at hF
    obtain ⟨r, rfl⟩ := hF
    obtain ⟨q, rfl⟩ := (Polynomial.mem_lifts _).mp (mem_lifts_of_aeval_mem_gauss hy htop hMapAux2)
    change aeval y (q.map (algebraMap O F)) ∈ _
    rw [aeval_map_algebraMap2, Algebra.adjoin_singleton_eq_range_aeval]
    exact ⟨q, rfl⟩
  · intro f hf
    show IsIntegral (Algebra.adjoin O {y}) f
    exact isIntegral_algebraMap (x := (⟨f, hf⟩ : Algebra.adjoin O {y}))

end JointEstimates

section Reduction2
variable {F K : Type} [Field F] [Field K] [Algebra F K] (O : ValuationSubring F) {y : K}
variable (hy : Transcendental F y) (htop : F⟮y⟯ = ⊤)

def baseRingHom : O →+* gaussValuationSubring O hy htop where
  toFun a := ⟨algebraMap O K a, by
    rw [IsScalarTower.algebraMap_apply O F K]; exact (algebraMap_mem_gauss_iff hy htop _).mpr a.2⟩
  map_one' := by ext; simp
  map_mul' _ _ := by ext; simp
  map_zero' := by ext; simp
  map_add' _ _ := by ext; simp

theorem coe_gauss_base_map (a : O) : (baseRingHom O hy htop a).1 = algebraMap F K (a : F) := by
  change algebraMap O K a = _; rw [IsScalarTower.algebraMap_apply O F K]; rfl

theorem gauss_base_map_isLocalHom : IsLocalHom (baseRingHom O hy htop) := by
  constructor
  intro a ha
  have hNonzero : (a : F) ≠ 0 := by
    intro h0
    have : baseRingHom O hy htop a = 0 := by
      ext; rw [coe_gauss_base_map, h0]; simp
    rw [this] at ha; exact not_isUnit_zero ha
  obtain ⟨u, hu⟩ := ha
  have hinv : algebraMap F K (a : F)⁻¹ ∈ gaussValuationSubring O hy htop := by
    have h1 : ((u⁻¹ : (gaussValuationSubring O hy htop)ˣ) : gaussValuationSubring O hy htop).1 * (baseRingHom O hy htop a).1 = 1 := by
      rw [← hu]; exact congrArg Subtype.val (Units.inv_mul u)
    rw [coe_gauss_base_map] at h1
    rw [map_inv₀, inv_eq_of_mul_eq_one_left h1]
    exact ((u⁻¹ : (gaussValuationSubring O hy htop)ˣ) : gaussValuationSubring O hy htop).2
  have ha' := (algebraMap_mem_gauss_iff hy htop _).mp hinv
  exact IsUnit.of_mul_eq_one (⟨_, ha'⟩ : O) (Subtype.ext (mul_inv_cancel₀ hNonzero))

def residueFieldMap2 : IsLocalRing.ResidueField O →+* IsLocalRing.ResidueField (gaussValuationSubring O hy htop) :=
  @IsLocalRing.ResidueField.map _ _ _ _ _ _ (baseRingHom O hy htop) (gauss_base_map_isLocalHom O hy htop)

theorem gauss_residue_map_apply (a : O) : residueFieldMap2 O hy htop (IsLocalRing.residue O a) =
    IsLocalRing.residue _ (baseRingHom O hy htop a) := by
  have := gauss_base_map_isLocalHom O hy htop
  exact IsLocalRing.ResidueField.map_residue _ a

def gen : gaussValuationSubring O hy htop := ⟨y, by simpa using aeval_mem_gauss hy htop (Polynomial.X : O[X])⟩

def polyEvalHom2 : O[X] →+* gaussValuationSubring O hy htop := Polynomial.eval₂RingHom (baseRingHom O hy htop) (gen O hy htop)

theorem coe_gauss_eval (p : O[X]) : (polyEvalHom2 O hy htop p).1 = aeval y p := by
  have : (gaussValuationSubring O hy htop).subtype.comp (polyEvalHom2 O hy htop) = (aeval y).toRingHom := by
    apply Polynomial.ringHom_ext
    · intro a
      simp only [RingHom.comp_apply, polyEvalHom2, Polynomial.coe_eval₂RingHom, eval₂_C]
      change (baseRingHom O hy htop a).1 = _
      rw [coe_gauss_base_map]; simp [IsScalarTower.algebraMap_apply O F K]
    · simp [polyEvalHom2, gen]
  exact congrArg (fun φ => φ p) this

theorem residue_gauss_eval (p : O[X]) : IsLocalRing.residue _ (polyEvalHom2 O hy htop p) =
    (p.map (IsLocalRing.residue O)).eval₂ (residueFieldMap2 O hy htop)
      (IsLocalRing.residue _ (gen O hy htop)) := by
  have : (residueFieldMap2 O hy htop).comp (IsLocalRing.residue O) =
      (IsLocalRing.residue _).comp (baseRingHom O hy htop) := RingHom.ext (gauss_residue_map_apply O hy htop)
  rw [Polynomial.eval₂_map, this, polyEvalHom2, Polynomial.coe_eval₂RingHom, Polynomial.hom_eval₂]

theorem residue_gauss_eval_ne_zero {p : O[X]} (hp : HasNonzeroReduction O p) :
    IsLocalRing.residue _ (polyEvalHom2 O hy htop p) ≠ 0 := by
  rw [IsLocalRing.residue_ne_zero_iff_isUnit]
  refine IsUnit.of_mul_eq_one (⟨_, inv_aeval_mem hy htop hp⟩ : gaussValuationSubring O hy htop) (Subtype.ext ?_)
  change (polyEvalHom2 O hy htop p).1 * (aeval y p)⁻¹ = 1
  rw [coe_gauss_eval]; exact mul_inv_cancel₀ (aeval_ne_zero_of_transcendental7 O y hy (ne_zero_of_nonzero_reduction O hp))

end Reduction2

section ReductionPreservesGenus
variable {F K : Type} [Field F] [Field K] [Algebra F K] (O : ValuationSubring F) {y : K}
variable (hy : Transcendental F y) (htop : F⟮y⟯ = ⊤)

theorem cancelsAt_gen (hGProperty2 : GenusZeroGeneratorCriterion) (hPerfect : PerfectField (IsLocalRing.ResidueField O))
    (w : AbsoluteValue F ℝ) (hw : ∀ a, a ∈ O ↔ w a ≤ 1) : GoodReductionWitness 0 w (gen O hy htop) := by
  let _ : Algebra (IsLocalRing.ResidueField O) (IsLocalRing.ResidueField (gaussValuationSubring O hy htop)) :=
    (residueFieldMap2 O hy htop).toAlgebra
  have hx : Transcendental (IsLocalRing.ResidueField O)
      (IsLocalRing.residue _ (gen O hy htop)) := by
    rw [transcendental_iff]
    intro p hp
    by_contra h0
    obtain ⟨q, rfl⟩ := Polynomial.map_surjective _ IsLocalRing.residue_surjective p
    apply residue_gauss_eval_ne_zero O hy htop h0
    rw [residue_gauss_eval]; rw [Polynomial.aeval_def] at hp; exact hp
  have hWeightSpan : (IsLocalRing.ResidueField O)⟮IsLocalRing.residue _ (gen O hy htop)⟯ = ⊤ := by
    rw [eq_top_iff]; rintro ℓ -
    obtain ⟨f, rfl⟩ := IsLocalRing.residue_surjective ℓ
    obtain ⟨p, q, hq, h⟩ : ∃ p q : O[X], HasNonzeroReduction O q ∧ aeval y q * f.1 = aeval y p := f.2
    have h1 : polyEvalHom2 O hy htop q * f = polyEvalHom2 O hy htop p := Subtype.ext (by
      change (polyEvalHom2 O hy htop q).1 * f.1 = (polyEvalHom2 O hy htop p).1
      rw [coe_gauss_eval, coe_gauss_eval, h])
    have h2 := congrArg (IsLocalRing.residue _) h1
    have hNonzero := residue_gauss_eval_ne_zero O hy htop hq
    rw [map_mul, residue_gauss_eval, residue_gauss_eval] at h2
    rw [residue_gauss_eval] at hNonzero
    refine (IntermediateField.mem_adjoin_simple_iff _ _).mpr
      ⟨p.map (IsLocalRing.residue O), q.map (IsLocalRing.residue O), ?_⟩
    rw [Polynomial.aeval_def, Polynomial.aeval_def]
    exact eq_div_of_mul_eq hNonzero (by rw [mul_comm]; exact h2)
  refine ⟨IsLocalRing.ResidueField O, IsLocalRing.ResidueField (gaussValuationSubring O hy htop), inferInstance,
    inferInstance, inferInstance, IsLocalRing.residue _, ?_, IsLocalRing.residue_surjective,
    ?_, ?_, ?_, ?_⟩
  · intro a; rw [algebraMap_mem_gauss_iff hy htop, hw]
  · ext ℓ; constructor
    · rintro ⟨f, ⟨a, ha⟩, rfl⟩
      have haMemO : a ∈ O := (algebraMap_mem_gauss_iff hy htop a).mp (by rw [ha]; exact f.2)
      refine ⟨IsLocalRing.residue O ⟨a, haMemO⟩, ?_⟩
      change residueFieldMap2 O hy htop _ = _
      rw [gauss_residue_map_apply]; congr 1; ext; rw [coe_gauss_base_map]; exact ha
    · rintro ⟨c, rfl⟩
      obtain ⟨a, rfl⟩ := IsLocalRing.residue_surjective c
      refine ⟨baseRingHom O hy htop a, ⟨a, (coe_gauss_base_map O hy htop a).symm⟩, ?_⟩
      change _ = residueFieldMap2 O hy htop _; rw [gauss_residue_map_apply]
  · have := hPerfect
    exact ((hGProperty2 _ _).1 _ hx hWeightSpan).1
  · rintro ⟨c, hc⟩
    exact hx (hc ▸ isAlgebraic_algebraMap c)
  · rw [IntermediateField.finrank_eq_one_iff_eq_top.mpr hWeightSpan,
      IntermediateField.finrank_eq_one_iff_eq_top.mpr (show F⟮(gen O hy htop).1⟯ = ⊤ from htop)]

end ReductionPreservesGenus

section ChineseRemainderApprox
variable {F : Type} [Field F]

theorem coeff_order_ne_zero {z : F⸨X⸩} (hz : z ≠ 0) : z.coeff z.order ≠ 0 :=
  fun h => hz (HahnSeries.coeff_order_eq_zero.mp h)

theorem algebraMap_laurent_eq_C3 (c : F) : algebraMap F F⸨X⸩ c = HahnSeries.C c := by
  rw [HahnSeries.algebraMap_apply', ← HahnSeries.ofPowerSeries_C]; rfl

theorem ofPowerSeries_order_nonneg (z : F⸨X⸩) (h : ∀ m < 0, z.coeff m = 0) : 0 ≤ z.order := by
  by_contra hlt
  push Not at hlt
  have hz : z ≠ 0 := by rintro rfl; simp at hlt
  exact coeff_order_ne_zero hz (h _ hlt)

theorem coeff_algebraMap_mul5 (c : F) (z : F⸨X⸩) (m : ℤ) :
    (algebraMap F F⸨X⸩ c * z).coeff m = c * z.coeff m := by
  rw [algebraMap_laurent_eq_C3, HahnSeries.C_mul_eq_smul, HahnSeries.coeff_smul, smul_eq_mul]

theorem order_eq_neg_one_of_scaled_auto {μ : Fˣ} {Φ : F⸨X⸩ ≃ₐ[F] F⸨X⸩} (hΦ : Genus2.IsLeadingScaledAuto μ Φ) {z : F⸨X⸩}
    (h : (Φ z).order = -1) : z.order = -1 := by
  have hPhiEval6 : Φ z ≠ 0 := by intro h0; rw [h0, HahnSeries.order_zero] at h; norm_num at h
  have hz : z ≠ 0 := by rintro rfl; exact hPhiEval6 (map_zero Φ)
  rcases lt_trichotomy z.order (-1) with hlt | heq | hgt
  · have h1 := (hΦ z.order z (fun m hm => HahnSeries.coeff_eq_zero_of_lt_order hm)).2
    have h2 : (Φ z).coeff z.order ≠ 0 := by
      rw [h1]
      exact mul_ne_zero (Units.ne_zero _) (coeff_order_ne_zero hz)
    have := HahnSeries.order_le_of_coeff_ne_zero h2
    omega
  · exact heq
  · have h1 := (hΦ 0 z (fun m hm => HahnSeries.coeff_eq_zero_of_lt_order (by omega))).1
    have h3 := coeff_order_ne_zero hPhiEval6
    rw [h] at h3
    exact absurd (h1 _ (by omega)) h3

end ChineseRemainderApprox

section Generate2
variable {F K : Type} [Field F] [PerfectField F] [Field K] [Algebra F K]

theorem adjoin_eq_top_of_simple_pole2 (hPL : Field.PlaceProperties) (hPl : FieldProperties) {j : K →ₐ[F] F⸨X⸩} (hg : HasRiemannRochGenus F K 0)
    (ht : ∃ t, (j t).order = 1) {u f : K} (hu : F⟮u⟯ = ⊤) (hEvalNoneNeZero : IsRegularAwayFromCenter j u) (hUnitAux : (j u).order = -1)
    (hOfEq : IsRegularAwayFromCenter j f) (hVarMem : (j f).order = -1) : F⟮f⟯ = ⊤ := by
  have hImageNe3 : j f ≠ 0 := by intro h0; rw [h0, HahnSeries.order_zero] at hVarMem; norm_num at hVarMem
  have hMapUNe : j u ≠ 0 := by intro h0; rw [h0, HahnSeries.order_zero] at hUnitAux; norm_num at hUnitAux
  have cf : (j f).coeff (-1) ≠ 0 := hVarMem ▸ coeff_order_ne_zero hImageNe3
  have hAdmissible4 : (j u).coeff (-1) ≠ 0 := hUnitAux ▸ coeff_order_ne_zero hMapUNe
  set a := (j f).coeff (-1) / (j u).coeff (-1) with ha
  have ha0 : a ≠ 0 := div_ne_zero cf hAdmissible4
  set g := f - algebraMap F K a * u with hgDef
  have hNotMem3 : 0 ≤ (j g).order := by
    apply ofPowerSeries_order_nonneg
    intro m hm
    rw [hgDef, map_sub, map_mul, AlgHom.commutes, HahnSeries.coeff_sub, coeff_algebraMap_mul5]
    rcases lt_or_eq_of_le (show m ≤ -1 by omega) with hm' | rfl
    · rw [HahnSeries.coeff_eq_zero_of_lt_order (hVarMem ▸ hm'),
        HahnSeries.coeff_eq_zero_of_lt_order (hUnitAux ▸ hm')]; simp
    · rw [ha]; field_simp; ring
  have imported_bound_spec : ∀ W : ValuationSubring K, (∀ c : F, algebraMap F K c ∈ W) → g ∈ W := by
    intro W hW
    by_cases hp : ∃ y ∈ W, (j y).order < 0
    · exact sub_mem (hOfEq W hW hp) (mul_mem (hW a) (hEvalNoneNeZero W hW hp))
    · push Not at hp
      exact (hPL F K 0 j hg ht).2 W hW hp g hNotMem3
  have hExt2 : IsOneVariableFunctionField F K := by
    obtain ⟨φ, hφ⟩ := hg.1
    exact ⟨φ, (hg.2 φ hφ).1, (hg.2 φ hφ).2.1⟩
  have hAlg12 : IsAlgebraic F g := ((hPl F K hExt2).2.1 g).mp imported_bound_spec
  obtain ⟨b, hb⟩ : g ∈ (algebraMap F K).range := by
    by_contra hn
    exact (hg.2 g hn).1 hAlg12
  have huAux2 : u = (algebraMap F K a)⁻¹ * (f - algebraMap F K b) := by
    have hak : algebraMap F K a ≠ 0 := by simpa using ha0
    rw [hb, hgDef]; field_simp; ring
  rw [eq_top_iff, ← hu, IntermediateField.adjoin_simple_le_iff, huAux2]
  exact mul_mem (IntermediateField.inv_mem _ (IntermediateField.algebraMap_mem _ _))
    (sub_mem (IntermediateField.mem_adjoin_simple_self F f) (IntermediateField.algebraMap_mem _ _))

end Generate2

section Main
open NumberField

theorem not_constant_of_negative_order {F K : Type} [Field F] [Field K] [Algebra F K] (j : K →ₐ[F] F⸨X⸩) {y : K}
    (h : (j y).order < 0) : y ∉ (algebraMap F K).range := by
  rintro ⟨c, rfl⟩
  rw [AlgHom.commutes, algebraMap_laurent_eq_C3, HahnSeries.order_C] at h
  exact lt_irrefl _ h

theorem rationalModelReduction_holds : ReductionChain2 := by
  intro b hGProperty2 hA hFBound F K _ _ _ _ g w O j hO hg ht hg0
  subst hg0
  have hDVAux := (b.hSubspaceInput F K w O ∅ 0 hO).1
  have hPerfect : PerfectField (IsLocalRing.ResidueField O) := by
    have := hDVAux.2; exact PerfectField.ofFinite
  have saturated_subring_count_le : ∀ y : K, F⟮y⟯ = ⊤ → (j y).order < 0 → ∃ (V : ValuationSubring K) (φ : V),
      φ.1 = y ∧ IsReduciblePoleParameter 0 w.1 j φ ∧ integralClosureAdjoin O y = Algebra.adjoin O {y} := by
    intro y htop hValEq
    have hy : Transcendental F y := (hg.2 y (not_constant_of_negative_order j hValEq)).1
    have hClosed4 := ((hGProperty2 F K).1 y hy htop).2
    have hoff := (((hGProperty2 F K).2 j hg ht).2 y htop hValEq).1
    exact ⟨gaussValuationSubring O hy htop, gen O hy htop, rfl,
      ⟨cancelsAt_gen O hy htop hGProperty2 hPerfect w.1 hO, hoff, hValEq⟩, closure_eq_adjoin_over_valuation hy htop hClosed4⟩
  refine ⟨saturated_subring_count_le, ?_⟩
  intro V φ hφ
  obtain ⟨μ, Φ, hΦ, -, hex⟩ := hA F K 0 w O j hO hg ht V φ hφ.1
  obtain ⟨f, hfo, hfMem5, -, hFSpec⟩ := hex 1 (by norm_num)
  have hFSpec := hFSpec one_pos
  have hVarMem : (j f.1).order = -1 := order_eq_neg_one_of_scaled_auto hΦ (by rw [hfMem5]; rfl)
  obtain ⟨u, hu, hUnitAux⟩ := ((hGProperty2 F K).2 j hg ht).1
  obtain ⟨hEvalNoneNeZero, hUnitSpec5⟩ := ((hGProperty2 F K).2 j hg ht).2 u hu hUnitAux
  have hftop : F⟮f.1⟯ = ⊤ := adjoin_eq_top_of_simple_pole2 b.place_properties b.hLocalData9 hg ht hu hEvalNoneNeZero hUnitSpec5 hfo hVarMem
  have hSecondJoint : (j f.1).order < 0 := by rw [hVarMem]; norm_num
  obtain ⟨-, -, -, -, hClosed4⟩ := saturated_subring_count_le f.1 hftop hSecondJoint
  refine ⟨f.1, hftop, hSecondJoint, ?_⟩
  have e1 := (hFBound F K 0 w O j hO hg ht V φ hφ).1
  have e2 := (hFBound F K 0 w O j hO hg ht V f hFSpec).1
  have : integralClosureAdjoin O φ.1 = integralClosureAdjoin O f.1 := by
    ext x; rw [e1, e2]
  rw [this, hClosed4]

end Main

end rational_model_reduction

theorem rational_model_reduction : ReductionChain2 := by
  exact _root_.ArithmeticCore.SmoothCurveData.rational_model_reduction.rationalModelReduction_holds

end ArithmeticCore.SmoothCurveData
