import Mathlib.Algebra.MvPolynomial.Supported
import Mathlib.Algebra.MvPolynomial.NoZeroDivisors
import Mathlib.RingTheory.Localization.FractionRing
import Mathlib.RingTheory.MvPolynomial.Ideal
import Mathlib.RingTheory.Polynomial.Basic
import Mathlib.Tactic.Ring

/-!
# Localizing complementary variables and descending a monic relation

Project 11, P.M90908. Original mathematics: Alpöge–Anonymous–Claude.

Separate the selected variables using the embedding f; view the others
as coefficients in the fraction field of their polynomial ring. The
resulting polynomial map is injective because splitting the variables
has a left inverse before localization. Nonzero complementary
polynomials become units. A triangular substitution fixing complementary
variables commutes with this localization.

Clear denominators first in coefficients, then in polynomial rings and
finally in the ideal span. Monicity ensures that the descended relation
has nonzero leading coefficient supported entirely in the complementary
variables. The original proof is retained with descriptive names.
-/

open MvPolynomial
noncomputable section
namespace RationalAbcReading.Elimination

variable {σ φ K : Type} [Field K] (f : φ ↪ σ)

-- Project 11 · P.M90908 · lines 9–10
abbrev ComplementFractionField (f : φ ↪ σ) (K : Type) [Field K] : Type :=
  FractionRing (MvPolynomial {s : σ // s ∉ Set.range f} K)

-- Project 11 · P.M90908 · lines 12–14
def localizeComplement : MvPolynomial σ K →ₐ[K] MvPolynomial φ (ComplementFractionField f K) :=
  open Classical in aeval fun s => if h : s ∈ Set.range f then X (Classical.choose h)
    else C (algebraMap (MvPolynomial {s : σ // s ∉ Set.range f} K) _ (X ⟨s, h⟩))

-- Project 11 · P.M90908 · lines 16–19
theorem localize_selected_variable (v : φ) : localizeComplement f (K := K) (X (f v)) = X v := by
  have h : f v ∈ Set.range f := ⟨v, rfl⟩
  rw [localizeComplement, aeval_X, dite_eq_left h]
  exact congrArg X (f.injective (Classical.choose_spec h))

-- Project 11 · P.M90908 · lines 21–23
private theorem localize_complement_variable {s : σ} (h : s ∉ Set.range f) :
    localizeComplement f (K := K) (X s) = C (algebraMap (MvPolynomial {s : σ // s ∉ Set.range f} K) _ (X ⟨s, h⟩)) := by
  rw [localizeComplement, aeval_X, dite_eq_right h]

-- Project 11 · P.M90908 · lines 25–29
private theorem complement_algebraMap_C (r : K) :
    algebraMap (MvPolynomial {s : σ // s ∉ Set.range f} K) (ComplementFractionField f K) (C r) =
      algebraMap K (ComplementFractionField f K) r := by
  rw [IsScalarTower.algebraMap_apply K (MvPolynomial {s : σ // s ∉ Set.range f} K) (ComplementFractionField f K),
    MvPolynomial.algebraMap_eq]

-- Project 11 · P.M90908 · lines 31–33
private def splitVariables :
    MvPolynomial σ K →ₐ[K] MvPolynomial φ (MvPolynomial {s : σ // s ∉ Set.range f} K) :=
  open Classical in aeval fun s => if h : s ∈ Set.range f then X (Classical.choose h) else C (X ⟨s, h⟩)

-- Project 11 · P.M90908 · lines 35–37
private def recombineVariables :
    MvPolynomial φ (MvPolynomial {s : σ // s ∉ Set.range f} K) →+* MvPolynomial σ K :=
  eval₂Hom (rename Subtype.val).toRingHom fun v => X (f v)

-- Project 11 · P.M90908 · lines 39–50
private theorem recombine_split (p : MvPolynomial σ K) : recombineVariables f (splitVariables f p) = p := by
  have key : (recombineVariables f).comp (splitVariables f (K := K)).toRingHom = RingHom.id _ := by
    apply MvPolynomial.ringHom_ext
    · intro r
      simp [splitVariables, recombineVariables, MvPolynomial.algebraMap_eq]
    · intro s
      by_cases h : s ∈ Set.range f
      · simp only [RingHom.coe_comp, Function.comp_apply, AlgHom.toRingHom_eq_coe, RingHom.coe_coe,
          splitVariables, aeval_X, dite_eq_left h, recombineVariables, eval₂Hom_X', RingHom.id_apply]
        exact congrArg X (Classical.choose_spec h)
      · simp [splitVariables, aeval_X, dite_eq_right h, recombineVariables]
  exact DFunLike.congr_fun key p

-- Project 11 · P.M90908 · lines 52–63
private theorem localize_eq_map_split (p : MvPolynomial σ K) :
    localizeComplement f p = MvPolynomial.map (algebraMap _ (ComplementFractionField f K)) (splitVariables f p) := by
  have key : (localizeComplement f (K := K)).toRingHom =
      (MvPolynomial.map (algebraMap _ (ComplementFractionField f K))).comp (splitVariables f (K := K)).toRingHom := by
    apply MvPolynomial.ringHom_ext
    · intro r
      simp [MvPolynomial.algebraMap_eq, complement_algebraMap_C]
    · intro s
      by_cases h : s ∈ Set.range f
      · simp [localizeComplement, splitVariables, aeval_X, dite_eq_left h]
      · simp [localizeComplement, splitVariables, aeval_X, dite_eq_right h]
  exact DFunLike.congr_fun key p

-- Project 11 · P.M90908 · lines 65–70
theorem localize_injective : Function.Injective (localizeComplement f (K := K)) := by
  intro p q h
  rw [localize_eq_map_split, localize_eq_map_split] at h
  have h' := MvPolynomial.map_injective _
    (IsFractionRing.injective (MvPolynomial {s : σ // s ∉ Set.range f} K) (ComplementFractionField f K)) h
  rw [← recombine_split f p, ← recombine_split f q, h']

-- Project 11 · P.M90908 · lines 72–77
private theorem localize_renamed_complement (q : MvPolynomial {s : σ // s ∉ Set.range f} K) :
    localizeComplement f (rename Subtype.val q) = C (algebraMap _ (ComplementFractionField f K) q) := by
  induction q using MvPolynomial.induction_on with
  | C a => simp [localizeComplement, MvPolynomial.algebraMap_eq, complement_algebraMap_C]
  | add p q hp hq => simp only [map_add, hp, hq]
  | mul_X p s hp => simp only [map_mul, hp, rename_X, localize_complement_variable f s.2]

-- Project 11 · P.M90908 · lines 79–91
theorem localize_complement_isUnit {R : MvPolynomial σ K} (hR : R ≠ 0) (hs : R ∈ supported K (Set.range f)ᶜ) :
    IsUnit (localizeComplement f R) := by
  rw [supported_eq_range_rename] at hs
  obtain ⟨q, rfl⟩ : ∃ q : MvPolynomial {s : σ // s ∉ Set.range f} K, rename Subtype.val q = R :=
    (AlgHom.mem_range _).mp hs
  have hq : q ≠ 0 := by
    rintro rfl
    exact hR (map_zero _)
  have h0 : algebraMap (MvPolynomial {s : σ // s ∉ Set.range f} K) (ComplementFractionField f K) q ≠ 0 := by
    rw [Ne, ← map_zero (algebraMap (MvPolynomial {s : σ // s ∉ Set.range f} K) (ComplementFractionField f K))]
    exact (IsFractionRing.injective _ _).ne hq
  rw [localize_renamed_complement f q]
  exact (isUnit_iff_ne_zero.mpr h0).map C

-- Project 11 · P.M90908 · lines 93–95
def localizedShift (τ : MvPolynomial σ K →ₐ[K] MvPolynomial φ (MvPolynomial σ K)) :
    MvPolynomial φ (ComplementFractionField f K) →ₐ[ComplementFractionField f K] MvPolynomial φ (MvPolynomial φ (ComplementFractionField f K)) :=
  aeval fun v => MvPolynomial.map (localizeComplement f (K := K)).toRingHom (τ (X (f v)))

-- Project 11 · P.M90908 · lines 97–113
theorem localizedShift_commutes (τ : MvPolynomial σ K →ₐ[K] MvPolynomial φ (MvPolynomial σ K))
    (hτ : ∀ v ∉ Set.range f, τ (X v) = C (X v)) (Q : MvPolynomial σ K) :
    localizedShift f τ (localizeComplement f Q) = MvPolynomial.map (localizeComplement f (K := K)).toRingHom (τ Q) := by
  have key : (localizedShift f τ).toRingHom.comp (localizeComplement f (K := K)).toRingHom =
      (MvPolynomial.map (localizeComplement f (K := K)).toRingHom).comp τ.toRingHom := by
    apply MvPolynomial.ringHom_ext
    · intro r
      have hr : (C r : MvPolynomial σ K) = algebraMap K _ r := rfl
      simp only [RingHom.coe_comp, Function.comp_apply, AlgHom.toRingHom_eq_coe, RingHom.coe_coe, hr,
        AlgHom.commutes]
      simp [MvPolynomial.algebraMap_eq, localizedShift, localizeComplement]
    · intro s
      by_cases h : s ∈ Set.range f
      · obtain ⟨v, rfl⟩ := h
        simp [localize_selected_variable, localizedShift]
      · simp [localize_complement_variable f h, localizedShift, hτ s h, MvPolynomial.algebraMap_eq]
  exact DFunLike.congr_fun key Q

-- Project 11 · P.M90908 · lines 115–116
def localizeNested : MvPolynomial φ (Polynomial (MvPolynomial σ K)) →+* MvPolynomial φ (Polynomial (MvPolynomial φ (ComplementFractionField f K))) :=
  MvPolynomial.map (Polynomial.mapRingHom (localizeComplement f (K := K)).toRingHom)

-- Project 11 · P.M90908 · lines 118–133
private theorem clear_polynomial_denominator {A B : Type*} [CommRing A] [CommRing B] (g : A →+* B)
    (D : Submonoid A) (h : ∀ b, ∃ d ∈ D, ∃ a, g a = g d * b) (b : Polynomial B) :
    ∃ d ∈ D.map (Polynomial.C : A →+* Polynomial A), ∃ a,
      Polynomial.mapRingHom g a = Polynomial.mapRingHom g d * b := by
  induction b using Polynomial.induction_on' with
  | add p q hp hq =>
    obtain ⟨d₁, hd₁, a₁, ha₁⟩ := hp
    obtain ⟨d₂, hd₂, a₂, ha₂⟩ := hq
    refine ⟨d₁ * d₂, Submonoid.mul_mem _ hd₁ hd₂, d₂ * a₁ + d₁ * a₂, ?_⟩
    simp only [map_add, map_mul, ha₁, ha₂]
    ring
  | monomial n c =>
    obtain ⟨d, hd, a, ha⟩ := h c
    refine ⟨Polynomial.C d, ⟨d, hd, rfl⟩, Polynomial.monomial n a, ?_⟩
    simp only [Polynomial.coe_mapRingHom, Polynomial.map_monomial, Polynomial.map_C, ha,
      Polynomial.C_mul_monomial]

-- Project 11 · P.M90908 · lines 135–148
private theorem clear_mvPolynomial_denominator {ι A B : Type*} [CommRing A] [CommRing B] (g : A →+* B)
    (D : Submonoid A) (h : ∀ b, ∃ d ∈ D, ∃ a, g a = g d * b) (b : MvPolynomial ι B) :
    ∃ d ∈ D.map (C : A →+* MvPolynomial ι A), ∃ a, MvPolynomial.map g a = MvPolynomial.map g d * b := by
  induction b using MvPolynomial.induction_on' with
  | add p q hp hq =>
    obtain ⟨d₁, hd₁, a₁, ha₁⟩ := hp
    obtain ⟨d₂, hd₂, a₂, ha₂⟩ := hq
    refine ⟨d₁ * d₂, Submonoid.mul_mem _ hd₁ hd₂, d₂ * a₁ + d₁ * a₂, ?_⟩
    simp only [map_add, map_mul, ha₁, ha₂]
    ring
  | monomial u c =>
    obtain ⟨d, hd, a, ha⟩ := h c
    refine ⟨C d, ⟨d, hd, rfl⟩, monomial u a, ?_⟩
    simp only [MvPolynomial.map_monomial, MvPolynomial.map_C, ha, C_mul_monomial]

-- Project 11 · P.M90908 · lines 150–170
private theorem clear_ideal_denominator {A B : Type*} [CommRing A] [CommRing B] (g : A →+* B)
    (D : Submonoid A) (h : ∀ b, ∃ d ∈ D, ∃ a, g a = g d * b) (G : Set A) {y : B}
    (hy : y ∈ Ideal.span (g '' G)) : ∃ d ∈ D, ∃ x ∈ Ideal.span G, g x = g d * y := by
  induction hy using Submodule.span_induction with
  | mem y hy =>
    obtain ⟨x, hx, rfl⟩ := hy
    exact ⟨1, D.one_mem, x, Ideal.subset_span hx, by simp⟩
  | zero => exact ⟨1, D.one_mem, 0, Ideal.zero_mem _, by simp⟩
  | add y₁ y₂ _ _ h₁ h₂ =>
    obtain ⟨d₁, hd₁, x₁, hx₁, e₁⟩ := h₁
    obtain ⟨d₂, hd₂, x₂, hx₂, e₂⟩ := h₂
    refine ⟨d₁ * d₂, D.mul_mem hd₁ hd₂, d₂ * x₁ + d₁ * x₂,
      Ideal.add_mem _ (Ideal.mul_mem_left _ _ hx₁) (Ideal.mul_mem_left _ _ hx₂), ?_⟩
    simp only [map_add, map_mul, e₁, e₂]
    ring
  | smul c y _ hy' =>
    obtain ⟨d₁, hd₁, x₁, e₁⟩ := h c
    obtain ⟨d₂, hd₂, x₂, hx₂, e₂⟩ := hy'
    refine ⟨d₁ * d₂, D.mul_mem hd₁ hd₂, x₁ * x₂, Ideal.mul_mem_left _ _ hx₂, ?_⟩
    simp only [map_mul, e₁, e₂, smul_eq_mul]
    ring

-- Project 11 · P.M90908 · lines 172–173
private abbrev ComplementDenominators (f : φ ↪ σ) (K : Type) [Field K] : Submonoid (MvPolynomial σ K) :=
  (nonZeroDivisors (MvPolynomial {s : σ // s ∉ Set.range f} K)).map (rename Subtype.val)

-- Project 11 · P.M90908 · lines 175–193
private theorem clear_localized_denominator (y : MvPolynomial φ (ComplementFractionField f K)) :
    ∃ d ∈ ComplementDenominators f K, ∃ x, (localizeComplement f (K := K)).toRingHom x = (localizeComplement f (K := K)).toRingHom d * y := by
  simp only [AlgHom.toRingHom_eq_coe, RingHom.coe_coe]
  induction y using MvPolynomial.induction_on with
  | C a =>
    obtain ⟨⟨n, d⟩, e⟩ := IsLocalization.surj (R := MvPolynomial {s : σ // s ∉ Set.range f} K)
      (nonZeroDivisors (MvPolynomial {s : σ // s ∉ Set.range f} K)) a
    refine ⟨rename Subtype.val (d : MvPolynomial {s : σ // s ∉ Set.range f} K), ⟨d, d.2, rfl⟩,
      rename Subtype.val n, ?_⟩
    rw [localize_renamed_complement, localize_renamed_complement, ← e, map_mul, mul_comm]
  | add p q hp hq =>
    obtain ⟨d₁, hd₁, a₁, ha₁⟩ := hp
    obtain ⟨d₂, hd₂, a₂, ha₂⟩ := hq
    refine ⟨d₁ * d₂, Submonoid.mul_mem _ hd₁ hd₂, d₂ * a₁ + d₁ * a₂, ?_⟩
    simp only [map_add, map_mul, ha₁, ha₂]
    ring
  | mul_X p v hp =>
    obtain ⟨d, hd, a, ha⟩ := hp
    exact ⟨d, hd, a * X (f v), by rw [map_mul, ha, localize_selected_variable, mul_assoc]⟩

-- Project 11 · P.M90908 · lines 195–237
set_option maxHeartbeats 8000000 in
theorem descend_monic_relation (G : Set (MvPolynomial φ (Polynomial (MvPolynomial σ K))))
    (p : Polynomial (MvPolynomial φ (ComplementFractionField f K))) (hp : p.Monic)
    (hmem : (C p : MvPolynomial φ (Polynomial (MvPolynomial φ (ComplementFractionField f K)))) ∈ Ideal.span (localizeNested f '' G)) :
    ∃ M : Polynomial (MvPolynomial σ K), M.leadingCoeff ≠ 0 ∧ M.leadingCoeff ∈ supported K (Set.range f)ᶜ ∧
      (C M : MvPolynomial φ (Polynomial (MvPolynomial σ K))) ∈ Ideal.span G := by
  -- Explicit ring types prevent elaboration from inferring a different coefficient ring.
  let D : Submonoid (MvPolynomial σ K) := ComplementDenominators f K
  let g : MvPolynomial σ K →+* MvPolynomial φ (ComplementFractionField f K) :=
    (localizeComplement f (K := K)).toRingHom
  let Dp : Submonoid (Polynomial (MvPolynomial σ K)) := D.map Polynomial.C
  let gp : Polynomial (MvPolynomial σ K) →+* Polynomial (MvPolynomial φ (ComplementFractionField f K)) :=
    Polynomial.mapRingHom g
  have hBase (b : MvPolynomial φ (ComplementFractionField f K)) :
      ∃ d ∈ D, ∃ a, g a = g d * b := by
    exact clear_localized_denominator f b
  have hPoly (b : Polynomial (MvPolynomial φ (ComplementFractionField f K))) :
      ∃ d ∈ Dp, ∃ a, gp a = gp d * b := by
    exact clear_polynomial_denominator g D hBase b
  have hNested (b : MvPolynomial φ (Polynomial (MvPolynomial φ (ComplementFractionField f K)))) :
      ∃ d ∈ Dp.map (C : Polynomial (MvPolynomial σ K) →+* MvPolynomial φ (Polynomial (MvPolynomial σ K))),
        ∃ a, localizeNested f a = localizeNested f d * b := by
    change ∃ d ∈ Dp.map (C : Polynomial (MvPolynomial σ K) →+* MvPolynomial φ (Polynomial (MvPolynomial σ K))),
      ∃ a, MvPolynomial.map gp a = MvPolynomial.map gp d * b
    have h := @clear_mvPolynomial_denominator φ
      (Polynomial (MvPolynomial σ K)) (Polynomial (MvPolynomial φ (ComplementFractionField f K)))
      _ _ gp Dp hPoly b
    exact h
  obtain ⟨d, hd, x, hx, e⟩ := clear_ideal_denominator
    (localizeNested f (K := K))
    (Dp.map (C : Polynomial (MvPolynomial σ K) →+* MvPolynomial φ (Polynomial (MvPolynomial σ K))))
    hNested G hmem
  obtain ⟨d₁, ⟨d₀, ⟨q, hq, rfl⟩, rfl⟩, rfl⟩ := hd
  set t := localizeComplement f (K := K) (rename Subtype.val q)
  have hlift : ∀ M : Polynomial (MvPolynomial σ K),
      localizeNested f (C M) = C (M.map (localizeComplement f (K := K)).toRingHom) := by
    intro M
    simp [localizeNested]
  have hd : localizeNested f (C (Polynomial.C (rename Subtype.val q))) = C (Polynomial.C t) := by
    rw [hlift, Polynomial.map_C]
    rfl
  rw [hd, ← map_mul] at e
  set M := x.coeff 0
  have hConstant : x = C M := by
    apply MvPolynomial.map_injective (Polynomial.mapRingHom (localizeComplement f (K := K)).toRingHom)
      (Polynomial.map_injective _ (localize_injective f))
    change localizeNested f x = localizeNested f (C M)
    rw [hlift, e]
    congr 1
    have h0 := congrArg (fun y => y.coeff 0) e
    simp only [localizeNested, MvPolynomial.coeff_map] at h0
    simp at h0
    exact h0.symm
  have hMap : M.map (localizeComplement f (K := K)).toRingHom = Polynomial.C t * p := by
    have := e
    rw [hConstant, hlift] at this
    exact C_injective _ _ this
  have hlc : M.leadingCoeff = rename Subtype.val q := by
    apply localize_injective f
    have h1 := Polynomial.leadingCoeff_map_of_injective (localize_injective f (K := K)) M
    rw [hMap, Polynomial.leadingCoeff_mul, Polynomial.leadingCoeff_C, hp.leadingCoeff, mul_one] at h1
    exact h1.symm
  refine ⟨M, ?_, ?_, hConstant ▸ hx⟩
  · rw [hlc]
    exact fun h0 => nonZeroDivisors.ne_zero hq
      (rename_injective _ Subtype.val_injective (h0.trans (map_zero _).symm))
  · rw [hlc, supported_eq_range_rename]
    exact (AlgHom.mem_range _).mpr ⟨q, rfl⟩

end RationalAbcReading.Elimination
