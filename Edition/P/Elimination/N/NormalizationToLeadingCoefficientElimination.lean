/- Reading edition
Combines normalization with weighted filtration estimates for parameterized polynomial
shears to obtain an ideal relation whose nonzero leading coefficient uses only
complementary variables.
-/

import P.Elimination.C.ComplementLocalizationAndNormalization
import P.Elimination.W.WeightedFiltrationAndMonicRelations

open MvPolynomial Finsupp
noncomputable section
namespace ArithmeticCore.PolynomialElimination

section Weight

variable {φ S : Type} [CommRing S] (u : φ → ℕ)

private theorem weight_bound_add {p q : MvPolynomial φ S} {y : ℕ} (hp : HasWeightBound u p y)
    (hq : HasWeightBound u q y) :
    HasWeightBound u (p + q) y := by
  classical
  intro b hb
  rcases Finset.mem_union.1 (MvPolynomial.support_add hb) with h | h
  exacts [hp b h, hq b h]

private theorem weight_bound_mul {p q : MvPolynomial φ S} {y y' : ℕ} (hp : HasWeightBound u p y)
    (hq : HasWeightBound u q y') :
    HasWeightBound u (p * q) (y + y') := by
  classical
  intro b hb
  obtain ⟨c, hc, d, hd, rfl⟩ := Finset.mem_add.1 (MvPolynomial.support_mul p q hb)
  rw [map_add]
  exact add_le_add (hp c hc) (hq d hd)

private theorem weight_bound_mono {p : MvPolynomial φ S} {y y' : ℕ} (hp : HasWeightBound u p y) (h : y ≤ y') :
    HasWeightBound u p y' :=
  fun b hb => (hp b hb).trans h

private theorem weight_bound_C (c : S) : HasWeightBound u (C c : MvPolynomial φ S) 0 := by
  classical
  intro b hb
  rw [C_apply] at hb
  rw [Finset.mem_singleton.1 (support_monomial_subset hb)]
  simp

private theorem weight_bound_pow {p : MvPolynomial φ S} {y : ℕ} (hp : HasWeightBound u p y) (n : ℕ) :
    HasWeightBound u (p ^ n) (n * y) := by
  induction n with
  | zero => simpa using weight_bound_C u (1 : S)
  | succ n ih => simpa [pow_succ, add_mul] using weight_bound_mul u ih hp

private theorem weight_bound_X (v : φ) : HasWeightBound u (X v : MvPolynomial φ S) (u v) := by
  classical
  intro b hb
  have hX : (X v : MvPolynomial φ S) = monomial (Finsupp.single v 1) 1 := rfl
  rw [hX] at hb
  rw [Finset.mem_singleton.1 (support_monomial_subset hb)]
  simp [Finsupp.weight_apply, Finsupp.sum_single_index]

private theorem weight_bound_sum {ι : Type} (s : Finset ι) (p : ι → MvPolynomial φ S) {y : ℕ}
    (hp : ∀ i ∈ s, HasWeightBound u (p i) y) : HasWeightBound u (∑ i ∈ s, p i) y := by
  classical
  induction s using Finset.induction_on with
  | empty => intro b hb; simp at hb
  | insert i s hi ih =>
    rw [Finset.sum_insert hi]
    exact weight_bound_add u (hp i (Finset.mem_insert_self _ _))
        (ih fun j hj => hp j (Finset.mem_insert_of_mem hj))

private theorem weight_bound_pow_sub_X_pow (v : φ) (hWitness : 0 < u v) {q : MvPolynomial φ S}
    (hq : HasWeightBound u (q - X v) (u v - 1)) (a : ℕ) : HasWeightBound u (q ^ a - X v ^ a) (a * u v - 1) := by
  obtain ⟨w', hw'⟩ : ∃ w', u v = w' + 1 := ⟨u v - 1, by omega⟩
  have hq' : q = (q - X v) + X v := by ring
  rw [hq', add_pow, Finset.sum_range_succ']
  simp only [pow_zero, one_mul, Nat.sub_zero, Nat.choose_zero_right, Nat.cast_one, mul_one,
      add_sub_cancel_right]
  refine weight_bound_sum u _ _ fun m hm => ?_
  have hm : m + 1 ≤ a := Finset.mem_range.1 hm
  obtain ⟨k, rfl⟩ : ∃ k, a = m + 1 + k := ⟨a - (m + 1), by omega⟩
  have h1 := weight_bound_mul u (weight_bound_mul u (weight_bound_pow u hq (m + 1))
      (weight_bound_pow u (weight_bound_X u v) (m + 1 + k - (m + 1))))
    (by simpa using weight_bound_C u ((m + 1 + k).choose (m + 1) : S))
  refine weight_bound_mono u (by simpa using h1) ?_
  rw [hw']
  simp only [Nat.add_sub_cancel]
  apply Nat.le_sub_of_add_le
  nlinarith

end Weight

section Abstract

variable {R A : Type} [CommSemiring R] [CommSemiring A] [Algebra R A]

private theorem sup_lower_filtration_pow_le (T : Submodule R A) (F : ℕ → Submodule R A) (g : ℕ) (hg : 0 < g)
    (hmul : ∀ y y', F y * F y' ≤ F (y + y')) (hmono : ∀ {y y'}, y ≤ y' → F y ≤ F y')
    (hT : ∀ n, T ^ n ≤ F (n * g)) (n : ℕ) :
    (T ⊔ F (g - 1)) ^ (n + 1) ≤ T ^ (n + 1) ⊔ F ((n + 1) * g - 1) := by
  induction n with
  | zero => simp
  | succ n ih =>
    have hn : (n + 1 + 1) * g = (n + 1) * g + g := by rw [add_mul, one_mul]
    have hTLeFg : T ≤ F g := by simpa using hT 1
    have hgn : g ≤ (n + 1) * g := Nat.le_mul_of_pos_left _ (Nat.succ_pos n)
    rw [pow_succ]
    refine (mul_le_mul' ih le_rfl).trans (Submodule.mul_le.2 fun x hx y hy => ?_)
    obtain ⟨p, hp, q, hq, rfl⟩ := Submodule.mem_sup.1 hx
    obtain ⟨t, ht, c, hc, rfl⟩ := Submodule.mem_sup.1 hy
    have e1 : p * t ∈ T ^ (n + 1 + 1) := by rw [pow_succ]; exact Submodule.mul_mem_mul hp ht
    have e2 : p * c ∈ F ((n + 1 + 1) * g - 1) :=
      hmono (by rw [hn]; omega) (hmul _ _ (Submodule.mul_mem_mul (hT _ hp) hc))
    have hqtMem : q * t ∈ F ((n + 1 + 1) * g - 1) :=
      hmono (by rw [hn]; omega) (hmul _ _ (Submodule.mul_mem_mul hq (hTLeFg ht)))
    have hqcMem : q * c ∈ F ((n + 1 + 1) * g - 1) :=
      hmono (by rw [hn]; omega) (hmul _ _ (Submodule.mul_mem_mul hq hc))
    rw [mul_add (p + q) t c, add_mul p q t, add_mul p q c]
    exact add_mem (add_mem (Submodule.mem_sup_left e1) (Submodule.mem_sup_right hqtMem))
      (add_mem (Submodule.mem_sup_right e2) (Submodule.mem_sup_right hqcMem))

end Abstract

section Ring

variable {K L φ : Type} [Field K] [Field L] [Algebra K L]

private def liftShearCoeffs (shear3 : MvPolynomial φ L →ₐ[L] MvPolynomial φ (MvPolynomial φ L)) :
    MvPolynomial φ L →ₐ[L] MvPolynomial φ (Polynomial (MvPolynomial φ L)) :=
  (MvPolynomial.mapAlgHom Polynomial.CAlgHom).comp shear3

private def extendShearToParameter (shear3 : MvPolynomial φ L →ₐ[L] MvPolynomial φ (MvPolynomial φ L)) :
    Polynomial (MvPolynomial φ L) →ₐ[L] MvPolynomial φ (Polynomial (MvPolynomial φ L)) :=
  Polynomial.eval₂AlgHom (liftShearCoeffs shear3) (C Polynomial.X) fun _ => Commute.all _ _

private def parameterShearLinearMap (shear3 : MvPolynomial φ L →ₐ[L] MvPolynomial φ (MvPolynomial φ L)) :
    MvPolynomial φ L →ₗ[K] MvPolynomial φ (Polynomial (MvPolynomial φ L)) :=
  (LinearMap.mulLeft K (C Polynomial.X)).comp ((liftShearCoeffs shear3).restrictScalars K).toLinearMap

private def parameterShearSpan (shear3 : MvPolynomial φ L →ₐ[L] MvPolynomial φ (MvPolynomial φ L))
    (U : Submodule K (MvPolynomial φ L)) :
    Submodule (MvPolynomial φ L) (MvPolynomial φ (Polynomial (MvPolynomial φ L))) :=
  Submodule.span _ (U.map (parameterShearLinearMap shear3) : Set (MvPolynomial φ (Polynomial (MvPolynomial φ L))))

variable (shear3 : MvPolynomial φ L →ₐ[L] MvPolynomial φ (MvPolynomial φ L))

private theorem lift_shear_coeffs_apply (q : MvPolynomial φ L) : liftShearCoeffs shear3 q =
    MvPolynomial.map Polynomial.C (shear3 q) := rfl

private theorem extend_shear_C (q : MvPolynomial φ L) : extendShearToParameter shear3 (Polynomial.C q) =
    liftShearCoeffs shear3 q := by
  simp [extendShearToParameter]

private theorem extend_shear_monomial_one (q : MvPolynomial φ L) :
    extendShearToParameter shear3 (Polynomial.monomial 1 q) = C Polynomial.X * liftShearCoeffs shear3 q := by
  simp [extendShearToParameter, mul_comm]

private theorem parameter_shear_mem_span {U : Submodule K (MvPolynomial φ L)} {q : MvPolynomial φ L} (hq : q ∈ U) :
    C Polynomial.X * liftShearCoeffs shear3 q ∈ parameterShearSpan shear3 U :=
  Submodule.subset_span ⟨q, hq, rfl⟩

private theorem parameter_shear_span_fg {U : Submodule K (MvPolynomial φ L)} (hU : U.FG) : (parameterShearSpan shear3 U).FG := by
  obtain ⟨S, hS⟩ := hU.map (parameterShearLinearMap shear3)
  refine ⟨S, ?_⟩
  rw [parameterShearSpan, ← hS, Submodule.span_span_of_tower K]

variable (w : φ → ℕ) (g : ℕ)

private theorem parameter_mem_filtration_of_span_top {U : Submodule K (MvPolynomial φ L)}
    (hU : Ideal.span (U : Set (MvPolynomial φ L)) = ⊤) :
    ∃ y, (C Polynomial.X : MvPolynomial φ (Polynomial (MvPolynomial φ L))) ∈ weightedFiltration w g
        (parameterShearSpan shear3 U) y := by
  classical
  have hbound : ∀ q : MvPolynomial φ (MvPolynomial φ L), ∃ y, HasWeightBound w q y :=
    fun q => ⟨q.support.sup (weight w), fun b hb => Finset.le_sup hb⟩
  let J : Ideal (MvPolynomial φ L) :=
    { carrier := {q | ∃ y, C Polynomial.X * liftShearCoeffs shear3 q ∈ weightedFiltration w g (parameterShearSpan shear3 U) y}
      add_mem' := by
        rintro q q' ⟨y, hy⟩ ⟨y', hy'⟩
        refine ⟨y + y', ?_⟩
        rw [map_add, mul_add]
        exact add_mem (weighted_filtration_mono _ _ _ (Nat.le_add_right _ _) hy)
          (weighted_filtration_mono _ _ _ (Nat.le_add_left _ _) hy')
      zero_mem' := ⟨0, by simp⟩
      smul_mem' := by
        rintro c q ⟨y, hy⟩
        obtain ⟨y', hy'⟩ := hbound (shear3 c)
        refine ⟨y' + y, ?_⟩
        have e : C Polynomial.X * liftShearCoeffs shear3 (c • q) =
            liftShearCoeffs shear3 c * (C Polynomial.X * liftShearCoeffs shear3 q) := by
          rw [smul_eq_mul, map_mul]; ring
        rw [e]
        exact weighted_filtration_mul_le _ _ _ _ _
            (Submodule.mul_mem_mul (map_C_mem_weighted_filtration _ _ _ hy') hy) }
  have hSpanULeJ : Ideal.span (U : Set (MvPolynomial φ L)) ≤ J := by
    refine Ideal.span_le.2 fun q hq => ?_
    exact ⟨g, submodule_le_weighted_filtration _ _ _ (parameter_shear_mem_span shear3 hq)⟩
  obtain ⟨y, hy⟩ : (1 : MvPolynomial φ L) ∈ J := hSpanULeJ (hU ▸ Submodule.mem_top)
  exact ⟨y, by simpa using hy⟩

end Ring

section Relation

variable {K L φ : Type} [Field K] [Field L] [Algebra K L]
  (shear3 : MvPolynomial φ L →ₐ[L] MvPolynomial φ (MvPolynomial φ L)) (w : φ → ℕ) (g : ℕ)
  {U : Submodule K (MvPolynomial φ L)} (a : φ → ℕ)

private theorem extend_shear_C_X_pow (v : φ) : extendShearToParameter shear3 (Polynomial.C (X v ^ a v)) =
    X v ^ a v + MvPolynomial.map Polynomial.C (shear3 (X v) ^ a v - X v ^ a v) := by
  rw [extend_shear_C, lift_shear_coeffs_apply]
  simp only [map_pow, map_sub, MvPolynomial.map_X]
  ring

private theorem normalization_space_le_comap (hWeightedDegree : ∀ v, a v * w v = g)
    (hlead : ∀ v, HasWeightBound w (shear3 (X v) - X v) (w v - 1)) :
    normalizationSpace U a ≤ ((weightedFiltration w g (parameterShearSpan shear3 U) g).restrictScalars K).comap
        ((extendShearToParameter shear3).restrictScalars K).toLinearMap := by
  refine sup_le (Submodule.span_le.2 ?_) (Submodule.map_le_iff_le_comap.2 fun x hx => ?_)
  · rintro _ ⟨v, rfl⟩
    simp only [SetLike.mem_coe, Submodule.mem_comap, Submodule.restrictScalars_mem,
        AlgHom.toLinearMap_apply,
      AlgHom.coe_restrictScalars']
    rw [extend_shear_C, lift_shear_coeffs_apply, map_pow]
    refine map_C_mem_weighted_filtration _ _ _ ?_
    have hw : HasWeightBound w (shear3 (X v)) (w v) := by
      have := weight_bound_add w (weight_bound_mono _ (hlead v) (Nat.sub_le _ _)) (weight_bound_X w v)
      simpa using this
    have := weight_bound_pow w hw (a v)
    rwa [hWeightedDegree v] at this
  · simp only [Submodule.mem_comap, Submodule.restrictScalars_mem, AlgHom.toLinearMap_apply,
      AlgHom.coe_restrictScalars', LinearMap.coe_restrictScalars]
    rw [extend_shear_monomial_one]
    exact submodule_le_weighted_filtration _ _ _ (parameter_shear_mem_span shear3 hx)

private theorem normalization_pow_le_comap (hWeightedDegree : ∀ v, a v * w v = g)
    (hlead : ∀ v, HasWeightBound w (shear3 (X v) - X v) (w v - 1))
    (n : ℕ) : Submodule.span L (normalizationSpace U a : Set (Polynomial (MvPolynomial φ L))) ^ n ≤
      ((weightedFiltration w g (parameterShearSpan shear3 U) (n * g)).restrictScalars L).comap
          (extendShearToParameter shear3).toLinearMap := by
  induction n with
  | zero =>
    rw [pow_zero, Submodule.one_le]
    simp only [Submodule.mem_comap, Submodule.restrictScalars_mem, AlgHom.toLinearMap_apply,
        map_one, zero_mul]
    simpa using map_C_mem_weighted_filtration w g (parameterShearSpan shear3 U) (weight_bound_C w (1 : MvPolynomial φ L))
  | succ n ih =>
    rw [pow_succ, Submodule.mul_le]
    intro x hx y hy
    have hy' : extendShearToParameter shear3 y ∈ weightedFiltration w g (parameterShearSpan shear3 U) g :=
      (Submodule.span_le (p := ((weightedFiltration w g (parameterShearSpan shear3 U) g).restrictScalars L).comap
          (extendShearToParameter shear3).toLinearMap)).2
        (fun z hz => by
          have := normalization_space_le_comap shear3 w g a hWeightedDegree hlead hz
          simp only [SetLike.mem_coe, Submodule.mem_comap, Submodule.restrictScalars_mem,
              AlgHom.toLinearMap_apply,
            AlgHom.coe_restrictScalars'] at this ⊢
          exact this) hy
    simp only [Submodule.mem_comap, Submodule.restrictScalars_mem, AlgHom.toLinearMap_apply,
        map_mul]
    rw [add_mul, one_mul]
    exact weighted_filtration_mul_le _ _ _ _ _ (Submodule.mul_mem_mul (ih hx) hy')

end Relation

section Power

variable {K L φ : Type} [Field K] [Field L] [Algebra K L]
  (shear3 : MvPolynomial φ L →ₐ[L] MvPolynomial φ (MvPolynomial φ L)) (w : φ → ℕ) (g : ℕ)
  {U : Submodule K (MvPolynomial φ L)} (a : φ → ℕ)

private theorem shear_power_error_weight_bound (hg : 0 < g) (hWeightedDegree : ∀ v, a v * w v = g)
    (hlead : ∀ v, HasWeightBound w (shear3 (X v) - X v) (w v - 1)) (v : φ) :
    HasWeightBound w (shear3 (X v) ^ a v - X v ^ a v) (g - 1) := by
  have hw : 0 < w v := Nat.pos_of_ne_zero fun h => by
    have := hWeightedDegree v; rw [h, mul_zero] at this; omega
  have := weight_bound_pow_sub_X_pow w v hw (hlead v) (a v)
  rwa [hWeightedDegree v] at this

private theorem normalized_pow_le_ideal_filtration (hg : 0 < g) (hWeightedDegree : ∀ v, a v * w v = g)
    (hlead : ∀ v, HasWeightBound w (shear3 (X v) - X v) (w v - 1)) (f₀ : MvPolynomial φ L)
    (h : φ → MvPolynomial φ L) (s : ℕ)
    (hs : Submodule.span L (normalizationSpace U a : Set (Polynomial (MvPolynomial φ L))) ^ (s + 1) ≤
      Submodule.span L (insert (Polynomial.monomial 1 f₀)
          (Set.range fun v => Polynomial.C (X v ^ a v) + Polynomial.monomial 1 (h v))) *
        Submodule.span L (normalizationSpace U a : Set (Polynomial (MvPolynomial φ L))) ^ s ⊔
      ⨆ j ≤ s, Submodule.span L (normalizationSpace U a : Set (Polynomial (MvPolynomial φ L))) ^ j)
    (I : Ideal (MvPolynomial φ (Polynomial (MvPolynomial φ L))))
    (hI0 : C Polynomial.X * liftShearCoeffs shear3 f₀ ∈ I)
    (hIndicator : ∀ v, X v ^ a v + C Polynomial.X * liftShearCoeffs shear3 (h v) ∈ I) :
    Submodule.span L (normalizationSpace U a : Set (Polynomial (MvPolynomial φ L))) ^ (s + 1) ≤
      ((I.restrictScalars (MvPolynomial φ L) ⊔ weightedFiltration w g (parameterShearSpan shear3 U)
          ((s + 1) * g - 1)).restrictScalars L).comap
        (extendShearToParameter shear3).toLinearMap := by
  have hV : Submodule.span L (insert (Polynomial.monomial 1 f₀)
      (Set.range fun v => Polynomial.C (X v ^ a v) + Polynomial.monomial 1 (h v))) ≤
      ((I.restrictScalars (MvPolynomial φ L) ⊔ weightedFiltration w g (parameterShearSpan shear3 U)
          (g - 1)).restrictScalars L).comap (extendShearToParameter shear3).toLinearMap := by
    refine Submodule.span_le.2 ?_
    rintro _ (rfl | ⟨v, rfl⟩)
    · simp only [SetLike.mem_coe, Submodule.mem_comap, Submodule.restrictScalars_mem,
          AlgHom.toLinearMap_apply]
      rw [extend_shear_monomial_one]
      exact Submodule.mem_sup_left hI0
    · simp only [SetLike.mem_coe, Submodule.mem_comap, Submodule.restrictScalars_mem,
          AlgHom.toLinearMap_apply]
      rw [map_add, extend_shear_C_X_pow, extend_shear_monomial_one]
      rw [show X v ^ a v + MvPolynomial.map Polynomial.C (shear3 (X v) ^ a v - X v ^ a v) +
          C Polynomial.X * liftShearCoeffs shear3 (h v) = (X v ^ a v + C Polynomial.X * liftShearCoeffs shear3 (h v)) +
          MvPolynomial.map Polynomial.C (shear3 (X v) ^ a v - X v ^ a v) by ring]
      exact Submodule.add_mem_sup (hIndicator v)
        (map_C_mem_weighted_filtration _ _ _ (shear_power_error_weight_bound shear3 w g a hg hWeightedDegree hlead v))
  refine hs.trans (sup_le ?_ (iSup₂_le fun j hj => ?_))
  · rw [Submodule.mul_le]
    intro x hx y hy
    have hx' := hV hx
    have hy' := normalization_pow_le_comap shear3 w g a hWeightedDegree hlead s hy
    simp only [Submodule.mem_comap, Submodule.restrictScalars_mem,
        AlgHom.toLinearMap_apply] at hx' hy' ⊢
    rw [map_mul]
    obtain ⟨i, hi, e, he, hAddEq⟩ := Submodule.mem_sup.1 hx'
    rw [← hAddEq, add_mul i e]
    refine Submodule.add_mem_sup (I.mul_mem_right _ hi) ?_
    refine weighted_filtration_mono _ _ _ ?_
        (weighted_filtration_mul_le _ _ _ _ _ (Submodule.mul_mem_mul he hy'))
    rw [add_mul s 1 g, one_mul]
    omega
  · intro x hx
    have := normalization_pow_le_comap shear3 w g a hWeightedDegree hlead j hx
    simp only [Submodule.mem_comap, Submodule.restrictScalars_mem,
        AlgHom.toLinearMap_apply] at this ⊢
    refine Submodule.mem_sup_right (weighted_filtration_mono _ _ _ ?_ this)
    have := Nat.mul_le_mul_right g hj
    rw [add_mul s 1 g, one_mul]
    omega

private theorem shear_span_pow_reduction (hg : 0 < g) (hWeightedDegree : ∀ v, a v * w v = g)
    (hlead : ∀ v, HasWeightBound w (shear3 (X v) - X v) (w v - 1)) (f₀ : MvPolynomial φ L)
    (h : φ → MvPolynomial φ L) (s : ℕ)
    (hs : Submodule.span L (normalizationSpace U a : Set (Polynomial (MvPolynomial φ L))) ^ (s + 1) ≤
      Submodule.span L (insert (Polynomial.monomial 1 f₀)
          (Set.range fun v => Polynomial.C (X v ^ a v) + Polynomial.monomial 1 (h v))) *
        Submodule.span L (normalizationSpace U a : Set (Polynomial (MvPolynomial φ L))) ^ s ⊔
      ⨆ j ≤ s, Submodule.span L (normalizationSpace U a : Set (Polynomial (MvPolynomial φ L))) ^ j)
    (I : Ideal (MvPolynomial φ (Polynomial (MvPolynomial φ L))))
    (hI0 : C Polynomial.X * liftShearCoeffs shear3 f₀ ∈ I)
    (hIndicator : ∀ v, X v ^ a v + C Polynomial.X * liftShearCoeffs shear3 (h v) ∈ I) :
    (Submodule.span (MvPolynomial φ L) (Set.range fun v =>
        (X v ^ a v : MvPolynomial φ (Polynomial (MvPolynomial φ L)))) ⊔ parameterShearSpan shear3 U) ^ (s + 1) ≤
      I.restrictScalars (MvPolynomial φ L) ⊔ weightedFiltration w g (parameterShearSpan shear3 U)
          ((s + 1) * g - 1) := by
  let T : Submodule (MvPolynomial φ L) (MvPolynomial φ (Polynomial (MvPolynomial φ L))) :=
      Submodule.span _
    ((Submodule.span L (normalizationSpace U a : Set (Polynomial (MvPolynomial φ L)))).map
        (extendShearToParameter shear3).toLinearMap : Set _)
  have hMemT : ∀ y ∈ Submodule.span L (normalizationSpace U a : Set (Polynomial (MvPolynomial φ L))),
      extendShearToParameter shear3 y ∈ T :=
    fun y hy => Submodule.subset_span (Submodule.mem_map_of_mem hy)
  have hTPowLeFiltration : ∀ n, T ^ n ≤ weightedFiltration w g (parameterShearSpan shear3 U) (n * g) := by
    intro n
    refine (Submodule.span_pow _ _).le.trans
        ((Submodule.span_mono (Submodule.pow_subset_pow _)).trans ?_)
    rw [← Submodule.map_pow, Submodule.span_le]
    rintro _ ⟨y, hy, rfl⟩
    exact normalization_pow_le_comap shear3 w g a hWeightedDegree hlead n hy
  have hT1 : Submodule.span (MvPolynomial φ L) (Set.range fun v =>
      (X v ^ a v : MvPolynomial φ (Polynomial (MvPolynomial φ L)))) ⊔ parameterShearSpan shear3 U ≤
      T ⊔ weightedFiltration w g (parameterShearSpan shear3 U) (g - 1) := by
    refine sup_le (Submodule.span_le.2 ?_) (Submodule.span_le.2 ?_)
    · rintro _ ⟨v, rfl⟩
      have hY : (X v ^ a v : MvPolynomial φ (Polynomial (MvPolynomial φ L))) =
          extendShearToParameter shear3 (Polynomial.C (X v ^ a v)) -
          MvPolynomial.map Polynomial.C (shear3 (X v) ^ a v - X v ^ a v) := by
        rw [extend_shear_C_X_pow]; ring
      simp only [SetLike.mem_coe]
      rw [hY]
      exact Submodule.sub_mem_sup (hMemT _ (Submodule.subset_span (Submodule.mem_sup_left
        (Submodule.subset_span ⟨v, rfl⟩))))
        (map_C_mem_weighted_filtration _ _ _ (shear_power_error_weight_bound shear3 w g a hg hWeightedDegree hlead v))
    · rintro _ ⟨q, hq, rfl⟩
      refine Submodule.mem_sup_left ?_
      have e : parameterShearLinearMap (K := K) shear3 q = extendShearToParameter shear3 (Polynomial.monomial 1 q) := by
        rw [extend_shear_monomial_one]; rfl
      rw [e]
      exact hMemT _ (Submodule.subset_span (Submodule.mem_sup_right (Submodule.mem_map_of_mem hq)))
  have hTCube : T ^ (s + 1) ≤ I.restrictScalars (MvPolynomial φ L) ⊔ weightedFiltration w g (parameterShearSpan shear3 U)
      ((s + 1) * g - 1) := by
    refine (Submodule.span_pow _ _).le.trans
        ((Submodule.span_mono (Submodule.pow_subset_pow _)).trans ?_)
    rw [← Submodule.map_pow, Submodule.span_le]
    rintro _ ⟨y, hy, rfl⟩
    exact normalized_pow_le_ideal_filtration shear3 w g a hg hWeightedDegree hlead f₀ h s hs I hI0 hIndicator hy
  calc _ ≤ (T ⊔ weightedFiltration w g (parameterShearSpan shear3 U) (g - 1)) ^ (s + 1) := pow_le_pow_left' hT1 _
    _ ≤ T ^ (s + 1) ⊔ weightedFiltration w g (parameterShearSpan shear3 U) ((s + 1) * g - 1) :=
      sup_lower_filtration_pow_le T _ g hg (weighted_filtration_mul_le _ _ _) (weighted_filtration_mono _ _ _) hTPowLeFiltration s
    _ ≤ _ := sup_le hTCube le_sup_right

end Power

theorem constructLeadingCoefficientRelation : NormalizationToElimination := by
  intro normData hnorm σ φ K _ _ _ _ w f τ U a γ g hRefinement
  classical
  have hg : 0 < g := lt_of_le_of_lt (Nat.zero_le _) hRefinement.lt
  have ha : ∀ v, a v ≠ 0 := fun v h => by have := hRefinement.box v; rw [h, zero_mul] at this; omega
  obtain ⟨f₁, hf₁, h₁, s, hh₁, hs⟩ := exists_pure_power_normalization (K := K)
      (L := ComplementFractionField f K) normData hnorm
    (U.map (localizeComplement f).toLinearMap) (hRefinement.fg.map _) a ha
  obtain ⟨f₀, hf₀, rfl⟩ := Submodule.mem_map.1 hf₁
  choose h hh hHE using fun v => Submodule.mem_map.1 (hh₁ v)
  simp only [AlgHom.toLinearMap_apply] at hs hHE
  have hlift : ∀ Q, localizeNestedCoefficients f (parameterTimesShear τ Q) =
      C Polynomial.X * liftShearCoeffs (localizedSubstitution f τ) (localizeComplement f Q) := by
    intro Q
    rw [lift_shear_coeffs_apply, localized_substitution_commutes f τ hRefinement.shift.base]
    simp only [localizeNestedCoefficients, parameterTimesShear, map_mul, MvPolynomial.map_C, Polynomial.coe_mapRingHom,
        Polynomial.map_X,
      MvPolynomial.map_map]
    rw [show (Polynomial.mapRingHom (localizeComplement f (K := K)).toRingHom).comp Polynomial.C =
        Polynomial.C.comp (localizeComplement f (K := K)).toRingHom from RingHom.ext fun x =>
            Polynomial.map_C _]
  have hlead : ∀ v, HasWeightBound (w ∘ f) (localizedSubstitution f τ (X v) - X v) ((w ∘ f) v - 1) := by
    intro v β hβ
    have h1 : localizedSubstitution f τ (X v) - X v =
        MvPolynomial.map (localizeComplement f (K := K)).toRingHom (τ (X (f v)) - X v) := by
      simp [localizedSubstitution, map_sub]
    rw [h1] at hβ
    have := hRefinement.shift.lead v β (MvPolynomial.support_map_subset _ _ hβ)
    simp only [Function.comp_apply]
    omega
  have hMappedSpan : Ideal.span ((U.map (localizeComplement f).toLinearMap :
      Submodule K (MvPolynomial φ (ComplementFractionField f K))) :
      Set (MvPolynomial φ (ComplementFractionField f K))) = ⊤ := by
    obtain ⟨R, hR, hRProp, hRs⟩ := hRefinement.exists_nonzero_supported
    refine Ideal.eq_top_of_isUnit_mem _ ?_ (isUnit_localize_of_supported f hRProp hRs)
    rw [Submodule.map_coe, AlgHom.coe_toLinearMap, ← Ideal.map_span]
    exact Ideal.mem_map_of_mem _ hR
  let G : Set (MvPolynomial φ (Polynomial (MvPolynomial σ K))) :=
    insert (parameterTimesShear τ f₀) (Set.range fun v => X v ^ a v + parameterTimesShear τ (h v))
  have hI0 : C Polynomial.X * liftShearCoeffs (localizedSubstitution f τ) (localizeComplement f f₀) ∈ Ideal.span
      (localizeNestedCoefficients f '' G) := by
    rw [← hlift]
    exact Ideal.subset_span ⟨_, Set.mem_insert _ _, rfl⟩
  have hIndicator : ∀ v, X v ^ a v + C Polynomial.X * liftShearCoeffs (localizedSubstitution f τ) (h₁ v) ∈ Ideal.span
      (localizeNestedCoefficients f '' G) := by
    intro v
    rw [← hHE v, ← hlift]
    have e : localizeNestedCoefficients f (X v ^ a v + parameterTimesShear τ (h v)) =
        X v ^ a v + localizeNestedCoefficients f (parameterTimesShear τ (h v)) := by
      simp [localizeNestedCoefficients]
    rw [← e]
    exact Ideal.subset_span ⟨_, Set.mem_insert_of_mem _ ⟨v, rfl⟩, rfl⟩
  obtain ⟨p, hp, hpI⟩ := exists_monic_of_filtration_reduction (w ∘ f) g _ a s _ hg hRefinement.box
    (parameter_shear_span_fg (localizedSubstitution f τ) (hRefinement.fg.map _))
    (shear_span_pow_reduction (localizedSubstitution f τ) (w ∘ f) g a hg hRefinement.box hlead _ h₁ s hs _ hI0 hIndicator)
    (parameter_mem_filtration_of_span_top (localizedSubstitution f τ) (w ∘ f) g hMappedSpan)
  obtain ⟨M, hMProp, hMs, hMI⟩ := descend_monic_ideal_relation f G p hp hpI
  exact ⟨f₀, hf₀, h, M, hh, hMProp, hMs, hMI⟩

end ArithmeticCore.PolynomialElimination
