import RationalAbc.Elimination.RelationSubspace
import RationalAbc.Elimination.ComplementLocalization
import RationalAbc.Elimination.RelationFiltration
import Mathlib.Tactic.Linarith

/-!
# Leading-coefficient relation

Project 11, P.M79590. Original mathematics: Alpöge–Anonymous–Claude.
Combine the relation-space reduction, complementary localization and
weighted filtration to obtain a monic relation over the localized
coefficient ring, then clear denominators. The resulting leading
coefficient is nonzero and supported on the complementary variables.
The original proof and all assumptions are retained with readable names.
-/

open MvPolynomial Finsupp
noncomputable section
namespace RationalAbcReading.Elimination

-- Project 11 · P.M90124 · lines 7–8
def WeightAtMost {σ R : Type} [CommSemiring R] (w : σ → ℕ) (Q : MvPolynomial σ R) (y : ℕ) : Prop :=
  ∀ a ∈ Q.support, weight w a ≤ y

-- Project 11 · P.M90124 · lines 42–46
structure TriangularShift {σ φ K : Type} [Field K] (w : σ → ℕ) (f : φ ↪ σ)
    (τ : MvPolynomial σ K →ₐ[K] MvPolynomial φ (MvPolynomial σ K)) : Prop where
  base : ∀ v ∉ Set.range f, τ (X v) = C (X v)
  lead : ∀ v, ∀ β ∈ (τ (X (f v)) - X v).support, weight (w ∘ f) β < w (f v)
  total : ∀ Q y, WeightAtMost w Q y → ∀ β, ∀ a ∈ ((τ Q).coeff β).support, weight w a + weight (w ∘ f) β ≤ y

-- Project 11 · P.M90124 · lines 48–50
def liftShiftPolynomial {σ φ K : Type} [Field K] (τ : MvPolynomial σ K →ₐ[K] MvPolynomial φ (MvPolynomial σ K))
    (Q : MvPolynomial σ K) : MvPolynomial φ (Polynomial (MvPolynomial σ K)) :=
  C Polynomial.X * MvPolynomial.map Polynomial.C (τ Q)

-- Project 11 · P.M90124 · lines 52–60
structure RelationHypotheses {σ φ K : Type} [Field K] (w : σ → ℕ) (f : φ ↪ σ)
    (τ : MvPolynomial σ K →ₐ[K] MvPolynomial φ (MvPolynomial σ K)) (U : Submodule K (MvPolynomial σ K))
    (a : φ → ℕ) (γ g : ℕ) : Prop where
  shift : TriangularShift w f τ
  fg : U.FG
  weightBound : ∀ Q ∈ U, WeightAtMost w Q γ
  lt : γ < g
  box : ∀ v, a v * w (f v) = g
  complementWitness : ∃ R ∈ Ideal.span (U : Set (MvPolynomial σ K)), R ≠ 0 ∧ R ∈ supported K (Set.range f)ᶜ

-- Project 11 · P.M90124 · lines 62–68
def LeadingCoefficientRelation : Prop :=
  ∀ (σ φ K : Type) [Fintype σ] [Fintype φ] [Field K] [Infinite K] (w : σ → ℕ) (f : φ ↪ σ)
    (τ : MvPolynomial σ K →ₐ[K] MvPolynomial φ (MvPolynomial σ K)) (U : Submodule K (MvPolynomial σ K))
    (a : φ → ℕ) (γ g : ℕ), RelationHypotheses w f τ U a γ g →
    ∃ f₀ ∈ U, ∃ (h : φ → MvPolynomial σ K) (M : Polynomial (MvPolynomial σ K)),
      (∀ v, h v ∈ U) ∧ M.leadingCoeff ≠ 0 ∧ M.leadingCoeff ∈ supported K (Set.range f)ᶜ ∧
      C M ∈ Ideal.span (insert (liftShiftPolynomial τ f₀) (Set.range fun v => X v ^ a v + liftShiftPolynomial τ (h v)))

-- Project 11 · P.M90124 · lines 97–97
def LeadingCoefficientRelationFromReduction : Prop := PolynomialDependence → SubspaceReduction → LeadingCoefficientRelation

section Weight

variable {φ S : Type} [CommRing S] (u : φ → ℕ)

-- Project 11 · P.M79590 · lines 13–18
private theorem weightAtMost_add {p q : MvPolynomial φ S} {y : ℕ} (hp : WeightAtMost u p y) (hq : WeightAtMost u q y) :
    WeightAtMost u (p + q) y := by
  classical
  intro b hb
  rcases Finset.mem_union.1 (MvPolynomial.support_add hb) with h | h
  exacts [hp b h, hq b h]

-- Project 11 · P.M79590 · lines 20–26
private theorem weightAtMost_mul {p q : MvPolynomial φ S} {y y' : ℕ} (hp : WeightAtMost u p y) (hq : WeightAtMost u q y') :
    WeightAtMost u (p * q) (y + y') := by
  classical
  intro b hb
  obtain ⟨c, hc, d, hd, rfl⟩ := Finset.mem_add.1 (MvPolynomial.support_mul p q hb)
  rw [map_add]
  exact add_le_add (hp c hc) (hq d hd)

-- Project 11 · P.M79590 · lines 28–30
private theorem weightAtMost_mono {p : MvPolynomial φ S} {y y' : ℕ} (hp : WeightAtMost u p y) (h : y ≤ y') :
    WeightAtMost u p y' :=
  fun b hb => (hp b hb).trans h

-- Project 11 · P.M79590 · lines 32–37
private theorem weightAtMost_C (c : S) : WeightAtMost u (C c : MvPolynomial φ S) 0 := by
  classical
  intro b hb
  rw [C_apply] at hb
  rw [Finset.mem_singleton.1 (support_monomial_subset hb)]
  simp

-- Project 11 · P.M79590 · lines 39–43
private theorem weightAtMost_pow {p : MvPolynomial φ S} {y : ℕ} (hp : WeightAtMost u p y) (n : ℕ) :
    WeightAtMost u (p ^ n) (n * y) := by
  induction n with
  | zero => simpa using weightAtMost_C u (1 : S)
  | succ n ih => simpa [pow_succ, add_mul] using weightAtMost_mul u ih hp

-- Project 11 · P.M79590 · lines 45–51
private theorem weightAtMost_X (v : φ) : WeightAtMost u (X v : MvPolynomial φ S) (u v) := by
  classical
  intro b hb
  have hX : (X v : MvPolynomial φ S) = monomial (Finsupp.single v 1) 1 := rfl
  rw [hX] at hb
  rw [Finset.mem_singleton.1 (support_monomial_subset hb)]
  simp [Finsupp.weight_apply, Finsupp.sum_single_index]

-- Project 11 · P.M79590 · lines 53–60
private theorem weightAtMost_sum {ι : Type} (s : Finset ι) (p : ι → MvPolynomial φ S) {y : ℕ}
    (hp : ∀ i ∈ s, WeightAtMost u (p i) y) : WeightAtMost u (∑ i ∈ s, p i) y := by
  classical
  induction s using Finset.induction_on with
  | empty => intro b hb; simp at hb
  | insert i s hi ih =>
    rw [Finset.sum_insert hi]
    exact weightAtMost_add u (hp i (Finset.mem_insert_self _ _)) (ih fun j hj => hp j (Finset.mem_insert_of_mem hj))

-- Project 11 · P.M79590 · lines 62–77
private theorem weightAtMost_pow_sub (v : φ) (hvPos : 0 < u v) {q : MvPolynomial φ S}
    (hq : WeightAtMost u (q - X v) (u v - 1)) (a : ℕ) : WeightAtMost u (q ^ a - X v ^ a) (a * u v - 1) := by
  obtain ⟨w', hw'⟩ : ∃ w', u v = w' + 1 := ⟨u v - 1, by omega⟩
  have hq' : q = (q - X v) + X v := by ring
  rw [hq', add_pow, Finset.sum_range_succ']
  simp only [pow_zero, one_mul, Nat.sub_zero, Nat.choose_zero_right, Nat.cast_one, mul_one, add_sub_cancel_right]
  refine weightAtMost_sum u _ _ fun m hm => ?_
  have hm : m + 1 ≤ a := Finset.mem_range.1 hm
  obtain ⟨k, rfl⟩ : ∃ k, a = m + 1 + k := ⟨a - (m + 1), by omega⟩
  have h1 := weightAtMost_mul u (weightAtMost_mul u (weightAtMost_pow u hq (m + 1)) (weightAtMost_pow u (weightAtMost_X u v) (m + 1 + k - (m + 1))))
    (by simpa using weightAtMost_C u ((m + 1 + k).choose (m + 1) : S))
  refine weightAtMost_mono u (by simpa using h1) ?_
  rw [hw']
  simp only [Nat.add_sub_cancel]
  apply Nat.le_sub_of_add_le
  nlinarith

end Weight

section Abstract

variable {R A : Type} [CommSemiring R] [CommSemiring A] [Algebra R A]

-- Project 11 · P.M79590 · lines 85–108
private theorem sup_pow_le_filtered (T : Submodule R A) (F : ℕ → Submodule R A) (g : ℕ) (hg : 0 < g)
    (hmul : ∀ y y', F y * F y' ≤ F (y + y')) (hmono : ∀ {y y'}, y ≤ y' → F y ≤ F y')
    (hT : ∀ n, T ^ n ≤ F (n * g)) (n : ℕ) :
    (T ⊔ F (g - 1)) ^ (n + 1) ≤ T ^ (n + 1) ⊔ F ((n + 1) * g - 1) := by
  induction n with
  | zero => simp
  | succ n ih =>
    have hn : (n + 1 + 1) * g = (n + 1) * g + g := by rw [add_mul, one_mul]
    have hTg : T ≤ F g := by simpa using hT 1
    have hgn : g ≤ (n + 1) * g := Nat.le_mul_of_pos_left _ (Nat.succ_pos n)
    rw [pow_succ]
    refine (mul_le_mul' ih le_rfl).trans (Submodule.mul_le.2 fun x hx y hy => ?_)
    obtain ⟨p, hp, q, hq, rfl⟩ := Submodule.mem_sup.1 hx
    obtain ⟨t, ht, c, hc, rfl⟩ := Submodule.mem_sup.1 hy
    have e1 : p * t ∈ T ^ (n + 1 + 1) := by rw [pow_succ]; exact Submodule.mul_mem_mul hp ht
    have e2 : p * c ∈ F ((n + 1 + 1) * g - 1) :=
      hmono (by rw [hn]; omega) (hmul _ _ (Submodule.mul_mem_mul (hT _ hp) hc))
    have hqt : q * t ∈ F ((n + 1 + 1) * g - 1) :=
      hmono (by rw [hn]; omega) (hmul _ _ (Submodule.mul_mem_mul hq (hTg ht)))
    have hqc : q * c ∈ F ((n + 1 + 1) * g - 1) :=
      hmono (by rw [hn]; omega) (hmul _ _ (Submodule.mul_mem_mul hq hc))
    rw [mul_add (p + q) t c, add_mul p q t, add_mul p q c]
    exact add_mem (add_mem (Submodule.mem_sup_left e1) (Submodule.mem_sup_right hqt))
      (add_mem (Submodule.mem_sup_right e2) (Submodule.mem_sup_right hqc))

end Abstract

section Ring

variable {K L φ : Type} [Field K] [Field L] [Algebra K L]

-- Project 11 · P.M79590 · lines 116–118
private def shiftWithConstantCoefficients (shift : MvPolynomial φ L →ₐ[L] MvPolynomial φ (MvPolynomial φ L)) :
    MvPolynomial φ L →ₐ[L] MvPolynomial φ (Polynomial (MvPolynomial φ L)) :=
  (MvPolynomial.mapAlgHom Polynomial.CAlgHom).comp shift

-- Project 11 · P.M79590 · lines 120–122
private def evalRelation (shift : MvPolynomial φ L →ₐ[L] MvPolynomial φ (MvPolynomial φ L)) :
    Polynomial (MvPolynomial φ L) →ₐ[L] MvPolynomial φ (Polynomial (MvPolynomial φ L)) :=
  Polynomial.eval₂AlgHom (shiftWithConstantCoefficients shift) (C Polynomial.X) fun _ => Commute.all _ _

-- Project 11 · P.M79590 · lines 124–126
private def liftRelationLinear (shift : MvPolynomial φ L →ₐ[L] MvPolynomial φ (MvPolynomial φ L)) :
    MvPolynomial φ L →ₗ[K] MvPolynomial φ (Polynomial (MvPolynomial φ L)) :=
  (LinearMap.mulLeft K (C Polynomial.X)).comp ((shiftWithConstantCoefficients shift).restrictScalars K).toLinearMap

-- Project 11 · P.M79590 · lines 128–130
private def liftedRelationSubmodule (shift : MvPolynomial φ L →ₐ[L] MvPolynomial φ (MvPolynomial φ L)) (U : Submodule K (MvPolynomial φ L)) :
    Submodule (MvPolynomial φ L) (MvPolynomial φ (Polynomial (MvPolynomial φ L))) :=
  Submodule.span _ (U.map (liftRelationLinear shift) : Set (MvPolynomial φ (Polynomial (MvPolynomial φ L))))

variable (shift : MvPolynomial φ L →ₐ[L] MvPolynomial φ (MvPolynomial φ L))

-- Project 11 · P.M79590 · lines 134–134
private theorem shiftWithConstantCoefficients_apply (q : MvPolynomial φ L) : shiftWithConstantCoefficients shift q = MvPolynomial.map Polynomial.C (shift q) := rfl

-- Project 11 · P.M79590 · lines 136–137
private theorem evalRelation_C (q : MvPolynomial φ L) : evalRelation shift (Polynomial.C q) = shiftWithConstantCoefficients shift q := by
  simp [evalRelation]

-- Project 11 · P.M79590 · lines 139–141
private theorem evalRelation_monomial_one (q : MvPolynomial φ L) :
    evalRelation shift (Polynomial.monomial 1 q) = C Polynomial.X * shiftWithConstantCoefficients shift q := by
  simp [evalRelation, mul_comm]

-- Project 11 · P.M79590 · lines 143–145
private theorem lift_mem_liftedRelationSubmodule {U : Submodule K (MvPolynomial φ L)} {q : MvPolynomial φ L} (hq : q ∈ U) :
    C Polynomial.X * shiftWithConstantCoefficients shift q ∈ liftedRelationSubmodule shift U :=
  Submodule.subset_span ⟨q, hq, rfl⟩

-- Project 11 · P.M79590 · lines 147–150
private theorem liftedRelationSubmodule_fg {U : Submodule K (MvPolynomial φ L)} (hU : U.FG) : (liftedRelationSubmodule shift U).FG := by
  obtain ⟨S, hS⟩ := hU.map (liftRelationLinear shift)
  refine ⟨S, ?_⟩
  rw [liftedRelationSubmodule, ← hS, Submodule.span_span_of_tower K]

variable (w : φ → ℕ) (g : ℕ)

-- Project 11 · P.M79590 · lines 154–181
private theorem distinguishedVariable_mem_filtration {U : Submodule K (MvPolynomial φ L)}
    (hU : Ideal.span (U : Set (MvPolynomial φ L)) = ⊤) :
    ∃ y, (C Polynomial.X : MvPolynomial φ (Polynomial (MvPolynomial φ L))) ∈ RelationFiltration w g (liftedRelationSubmodule shift U) y := by
  classical
  have hbound : ∀ q : MvPolynomial φ (MvPolynomial φ L), ∃ y, WeightAtMost w q y :=
    fun q => ⟨q.support.sup (weight w), fun b hb => Finset.le_sup hb⟩
  let J : Ideal (MvPolynomial φ L) :=
    { carrier := {q | ∃ y, C Polynomial.X * shiftWithConstantCoefficients shift q ∈ RelationFiltration w g (liftedRelationSubmodule shift U) y}
      add_mem' := by
        rintro q q' ⟨y, hy⟩ ⟨y', hy'⟩
        refine ⟨y + y', ?_⟩
        rw [map_add, mul_add]
        exact add_mem (relationFiltration_mono _ _ _ (Nat.le_add_right _ _) hy)
          (relationFiltration_mono _ _ _ (Nat.le_add_left _ _) hy')
      zero_mem' := ⟨0, by simp⟩
      smul_mem' := by
        rintro c q ⟨y, hy⟩
        obtain ⟨y', hy'⟩ := hbound (shift c)
        refine ⟨y' + y, ?_⟩
        have e : C Polynomial.X * shiftWithConstantCoefficients shift (c • q) = shiftWithConstantCoefficients shift c * (C Polynomial.X * shiftWithConstantCoefficients shift q) := by
          rw [smul_eq_mul, map_mul]; ring
        rw [e]
        exact relationFiltration_mul _ _ _ _ _ (Submodule.mul_mem_mul (map_C_mem_filtration _ _ _ hy') hy) }
  have hSpanJ : Ideal.span (U : Set (MvPolynomial φ L)) ≤ J := by
    refine Ideal.span_le.2 fun q hq => ?_
    exact ⟨g, generators_le_filtration _ _ _ (lift_mem_liftedRelationSubmodule shift hq)⟩
  obtain ⟨y, hy⟩ : (1 : MvPolynomial φ L) ∈ J := hSpanJ (hU ▸ Submodule.mem_top)
  exact ⟨y, by simpa using hy⟩

end Ring

section Relation

variable {K L φ : Type} [Field K] [Field L] [Algebra K L]
  (shift : MvPolynomial φ L →ₐ[L] MvPolynomial φ (MvPolynomial φ L)) (w : φ → ℕ) (g : ℕ)
  {U : Submodule K (MvPolynomial φ L)} (a : φ → ℕ)

-- Project 11 · P.M79590 · lines 191–195
private theorem evalRelation_pure_power (v : φ) : evalRelation shift (Polynomial.C (X v ^ a v)) =
    X v ^ a v + MvPolynomial.map Polynomial.C (shift (X v) ^ a v - X v ^ a v) := by
  rw [evalRelation_C, shiftWithConstantCoefficients_apply]
  simp only [map_pow, map_sub, MvPolynomial.map_X]
  ring

-- Project 11 · P.M79590 · lines 197–213
private theorem relationSubspace_le_comap_filtration (hBox : ∀ v, a v * w v = g) (hlead : ∀ v, WeightAtMost w (shift (X v) - X v) (w v - 1)) :
    RelationSubspace U a ≤ ((RelationFiltration w g (liftedRelationSubmodule shift U) g).restrictScalars K).comap ((evalRelation shift).restrictScalars K).toLinearMap := by
  refine sup_le (Submodule.span_le.2 ?_) (Submodule.map_le_iff_le_comap.2 fun x hx => ?_)
  · rintro _ ⟨v, rfl⟩
    simp only [SetLike.mem_coe, Submodule.mem_comap, Submodule.restrictScalars_mem, AlgHom.toLinearMap_apply,
      AlgHom.coe_restrictScalars']
    rw [evalRelation_C, shiftWithConstantCoefficients_apply, map_pow]
    refine map_C_mem_filtration _ _ _ ?_
    have hw : WeightAtMost w (shift (X v)) (w v) := by
      have := weightAtMost_add w (weightAtMost_mono _ (hlead v) (Nat.sub_le _ _)) (weightAtMost_X w v)
      simpa using this
    have := weightAtMost_pow w hw (a v)
    rwa [hBox v] at this
  · simp only [Submodule.mem_comap, Submodule.restrictScalars_mem, AlgHom.toLinearMap_apply,
      AlgHom.coe_restrictScalars', LinearMap.coe_restrictScalars]
    rw [evalRelation_monomial_one]
    exact generators_le_filtration _ _ _ (lift_mem_liftedRelationSubmodule shift hx)

-- Project 11 · P.M79590 · lines 215–235
private theorem span_pow_le_comap_filtration (hBox : ∀ v, a v * w v = g) (hlead : ∀ v, WeightAtMost w (shift (X v) - X v) (w v - 1))
    (n : ℕ) : Submodule.span L (RelationSubspace U a : Set (Polynomial (MvPolynomial φ L))) ^ n ≤
      ((RelationFiltration w g (liftedRelationSubmodule shift U) (n * g)).restrictScalars L).comap (evalRelation shift).toLinearMap := by
  induction n with
  | zero =>
    rw [pow_zero, Submodule.one_le]
    simp only [Submodule.mem_comap, Submodule.restrictScalars_mem, AlgHom.toLinearMap_apply, map_one, zero_mul]
    simpa using map_C_mem_filtration w g (liftedRelationSubmodule shift U) (weightAtMost_C w (1 : MvPolynomial φ L))
  | succ n ih =>
    rw [pow_succ, Submodule.mul_le]
    intro x hx y hy
    have hy' : evalRelation shift y ∈ RelationFiltration w g (liftedRelationSubmodule shift U) g :=
      (Submodule.span_le (p := ((RelationFiltration w g (liftedRelationSubmodule shift U) g).restrictScalars L).comap (evalRelation shift).toLinearMap)).2
        (fun z hz => by
          have := relationSubspace_le_comap_filtration shift w g a hBox hlead hz
          simp only [SetLike.mem_coe, Submodule.mem_comap, Submodule.restrictScalars_mem, AlgHom.toLinearMap_apply,
            AlgHom.coe_restrictScalars'] at this ⊢
          exact this) hy
    simp only [Submodule.mem_comap, Submodule.restrictScalars_mem, AlgHom.toLinearMap_apply, map_mul]
    rw [add_mul, one_mul]
    exact relationFiltration_mul _ _ _ _ _ (Submodule.mul_mem_mul (ih hx) hy')

end Relation

section Power

variable {K L φ : Type} [Field K] [Field L] [Algebra K L]
  (shift : MvPolynomial φ L →ₐ[L] MvPolynomial φ (MvPolynomial φ L)) (w : φ → ℕ) (g : ℕ)
  {U : Submodule K (MvPolynomial φ L)} (a : φ → ℕ)

-- Project 11 · P.M79590 · lines 245–250
private theorem shift_power_error_bound (hg : 0 < g) (hBox : ∀ v, a v * w v = g)
    (hlead : ∀ v, WeightAtMost w (shift (X v) - X v) (w v - 1)) (v : φ) :
    WeightAtMost w (shift (X v) ^ a v - X v ^ a v) (g - 1) := by
  have hw : 0 < w v := Nat.pos_of_ne_zero fun h => by have := hBox v; rw [h, mul_zero] at this; omega
  have := weightAtMost_pow_sub w v hw (hlead v) (a v)
  rwa [hBox v] at this

-- Project 11 · P.M79590 · lines 252–298
private theorem reduced_span_pow_le_ideal_sup (hg : 0 < g) (hBox : ∀ v, a v * w v = g)
    (hlead : ∀ v, WeightAtMost w (shift (X v) - X v) (w v - 1)) (f₀ : MvPolynomial φ L) (h : φ → MvPolynomial φ L) (s : ℕ)
    (hs : Submodule.span L (RelationSubspace U a : Set (Polynomial (MvPolynomial φ L))) ^ (s + 1) ≤
      Submodule.span L (insert (Polynomial.monomial 1 f₀)
          (Set.range fun v => Polynomial.C (X v ^ a v) + Polynomial.monomial 1 (h v))) *
        Submodule.span L (RelationSubspace U a : Set (Polynomial (MvPolynomial φ L))) ^ s ⊔
      ⨆ j ≤ s, Submodule.span L (RelationSubspace U a : Set (Polynomial (MvPolynomial φ L))) ^ j)
    (I : Ideal (MvPolynomial φ (Polynomial (MvPolynomial φ L)))) (hI0 : C Polynomial.X * shiftWithConstantCoefficients shift f₀ ∈ I)
    (hGenerators : ∀ v, X v ^ a v + C Polynomial.X * shiftWithConstantCoefficients shift (h v) ∈ I) :
    Submodule.span L (RelationSubspace U a : Set (Polynomial (MvPolynomial φ L))) ^ (s + 1) ≤
      ((I.restrictScalars (MvPolynomial φ L) ⊔ RelationFiltration w g (liftedRelationSubmodule shift U) ((s + 1) * g - 1)).restrictScalars L).comap
        (evalRelation shift).toLinearMap := by
  have hV : Submodule.span L (insert (Polynomial.monomial 1 f₀)
      (Set.range fun v => Polynomial.C (X v ^ a v) + Polynomial.monomial 1 (h v))) ≤
      ((I.restrictScalars (MvPolynomial φ L) ⊔ RelationFiltration w g (liftedRelationSubmodule shift U) (g - 1)).restrictScalars L).comap (evalRelation shift).toLinearMap := by
    refine Submodule.span_le.2 ?_
    rintro _ (rfl | ⟨v, rfl⟩)
    · simp only [SetLike.mem_coe, Submodule.mem_comap, Submodule.restrictScalars_mem, AlgHom.toLinearMap_apply]
      rw [evalRelation_monomial_one]
      exact Submodule.mem_sup_left hI0
    · simp only [SetLike.mem_coe, Submodule.mem_comap, Submodule.restrictScalars_mem, AlgHom.toLinearMap_apply]
      rw [map_add, evalRelation_pure_power, evalRelation_monomial_one]
      rw [show X v ^ a v + MvPolynomial.map Polynomial.C (shift (X v) ^ a v - X v ^ a v) +
          C Polynomial.X * shiftWithConstantCoefficients shift (h v) = (X v ^ a v + C Polynomial.X * shiftWithConstantCoefficients shift (h v)) +
          MvPolynomial.map Polynomial.C (shift (X v) ^ a v - X v ^ a v) by ring]
      exact Submodule.add_mem_sup (hGenerators v)
        (map_C_mem_filtration _ _ _ (shift_power_error_bound shift w g a hg hBox hlead v))
  refine hs.trans (sup_le ?_ (iSup₂_le fun j hj => ?_))
  · rw [Submodule.mul_le]
    intro x hx y hy
    have hx' := hV hx
    have hy' := span_pow_le_comap_filtration shift w g a hBox hlead s hy
    simp only [Submodule.mem_comap, Submodule.restrictScalars_mem, AlgHom.toLinearMap_apply] at hx' hy' ⊢
    rw [map_mul]
    obtain ⟨i, hi, e, he, hDecomp⟩ := Submodule.mem_sup.1 hx'
    rw [← hDecomp, add_mul i e]
    refine Submodule.add_mem_sup (I.mul_mem_right _ hi) ?_
    refine relationFiltration_mono _ _ _ ?_ (relationFiltration_mul _ _ _ _ _ (Submodule.mul_mem_mul he hy'))
    rw [add_mul s 1 g, one_mul]
    omega
  · intro x hx
    have := span_pow_le_comap_filtration shift w g a hBox hlead j hx
    simp only [Submodule.mem_comap, Submodule.restrictScalars_mem, AlgHom.toLinearMap_apply] at this ⊢
    refine Submodule.mem_sup_right (relationFiltration_mono _ _ _ ?_ this)
    have := Nat.mul_le_mul_right g hj
    rw [add_mul s 1 g, one_mul]
    omega

-- Project 11 · P.M79590 · lines 300–347
private theorem lifted_span_pow_le_ideal_sup (hg : 0 < g) (hBox : ∀ v, a v * w v = g)
    (hlead : ∀ v, WeightAtMost w (shift (X v) - X v) (w v - 1)) (f₀ : MvPolynomial φ L) (h : φ → MvPolynomial φ L) (s : ℕ)
    (hs : Submodule.span L (RelationSubspace U a : Set (Polynomial (MvPolynomial φ L))) ^ (s + 1) ≤
      Submodule.span L (insert (Polynomial.monomial 1 f₀)
          (Set.range fun v => Polynomial.C (X v ^ a v) + Polynomial.monomial 1 (h v))) *
        Submodule.span L (RelationSubspace U a : Set (Polynomial (MvPolynomial φ L))) ^ s ⊔
      ⨆ j ≤ s, Submodule.span L (RelationSubspace U a : Set (Polynomial (MvPolynomial φ L))) ^ j)
    (I : Ideal (MvPolynomial φ (Polynomial (MvPolynomial φ L)))) (hI0 : C Polynomial.X * shiftWithConstantCoefficients shift f₀ ∈ I)
    (hGenerators : ∀ v, X v ^ a v + C Polynomial.X * shiftWithConstantCoefficients shift (h v) ∈ I) :
    (Submodule.span (MvPolynomial φ L) (Set.range fun v => (X v ^ a v : MvPolynomial φ (Polynomial (MvPolynomial φ L)))) ⊔ liftedRelationSubmodule shift U) ^ (s + 1) ≤
      I.restrictScalars (MvPolynomial φ L) ⊔ RelationFiltration w g (liftedRelationSubmodule shift U) ((s + 1) * g - 1) := by
  let T : Submodule (MvPolynomial φ L) (MvPolynomial φ (Polynomial (MvPolynomial φ L))) := Submodule.span _
    ((Submodule.span L (RelationSubspace U a : Set (Polynomial (MvPolynomial φ L)))).map (evalRelation shift).toLinearMap : Set _)
  have hMemT : ∀ y ∈ Submodule.span L (RelationSubspace U a : Set (Polynomial (MvPolynomial φ L))), evalRelation shift y ∈ T :=
    fun y hy => Submodule.subset_span (Submodule.mem_map_of_mem hy)
  have hTPowers : ∀ n, T ^ n ≤ RelationFiltration w g (liftedRelationSubmodule shift U) (n * g) := by
    intro n
    refine (Submodule.span_pow _ _).le.trans ((Submodule.span_mono (Submodule.pow_subset_pow _)).trans ?_)
    rw [← Submodule.map_pow, Submodule.span_le]
    rintro _ ⟨y, hy, rfl⟩
    exact span_pow_le_comap_filtration shift w g a hBox hlead n hy
  have hLiftedBound : Submodule.span (MvPolynomial φ L) (Set.range fun v => (X v ^ a v : MvPolynomial φ (Polynomial (MvPolynomial φ L)))) ⊔ liftedRelationSubmodule shift U ≤
      T ⊔ RelationFiltration w g (liftedRelationSubmodule shift U) (g - 1) := by
    refine sup_le (Submodule.span_le.2 ?_) (Submodule.span_le.2 ?_)
    · rintro _ ⟨v, rfl⟩
      have hY : (X v ^ a v : MvPolynomial φ (Polynomial (MvPolynomial φ L))) = evalRelation shift (Polynomial.C (X v ^ a v)) -
          MvPolynomial.map Polynomial.C (shift (X v) ^ a v - X v ^ a v) := by
        rw [evalRelation_pure_power]; ring
      simp only [SetLike.mem_coe]
      rw [hY]
      exact Submodule.sub_mem_sup (hMemT _ (Submodule.subset_span (Submodule.mem_sup_left
        (Submodule.subset_span ⟨v, rfl⟩))))
        (map_C_mem_filtration _ _ _ (shift_power_error_bound shift w g a hg hBox hlead v))
    · rintro _ ⟨q, hq, rfl⟩
      refine Submodule.mem_sup_left ?_
      have e : liftRelationLinear (K := K) shift q = evalRelation shift (Polynomial.monomial 1 q) := by
        rw [evalRelation_monomial_one]; rfl
      rw [e]
      exact hMemT _ (Submodule.subset_span (Submodule.mem_sup_right (Submodule.mem_map_of_mem hq)))
  have hTBound : T ^ (s + 1) ≤ I.restrictScalars (MvPolynomial φ L) ⊔ RelationFiltration w g (liftedRelationSubmodule shift U) ((s + 1) * g - 1) := by
    refine (Submodule.span_pow _ _).le.trans ((Submodule.span_mono (Submodule.pow_subset_pow _)).trans ?_)
    rw [← Submodule.map_pow, Submodule.span_le]
    rintro _ ⟨y, hy, rfl⟩
    exact reduced_span_pow_le_ideal_sup shift w g a hg hBox hlead f₀ h s hs I hI0 hGenerators hy
  calc _ ≤ (T ⊔ RelationFiltration w g (liftedRelationSubmodule shift U) (g - 1)) ^ (s + 1) := pow_le_pow_left' hLiftedBound _
    _ ≤ T ^ (s + 1) ⊔ RelationFiltration w g (liftedRelationSubmodule shift U) ((s + 1) * g - 1) :=
      sup_pow_le_filtered T _ g hg (relationFiltration_mul _ _ _) (relationFiltration_mono _ _ _) hTPowers s
    _ ≤ _ := sup_le hTBound le_sup_right

end Power

-- Project 11 · P.M79590 · lines 351–399
theorem construct_leading_coefficient_relation : LeadingCoefficientRelationFromReduction := by
  intro hDependence hnorm σ φ K _ _ _ _ w f τ U a γ g hHyp
  classical
  have hg : 0 < g := lt_of_le_of_lt (Nat.zero_le _) hHyp.lt
  have ha : ∀ v, a v ≠ 0 := fun v h => by have := hHyp.box v; rw [h, zero_mul] at this; omega
  obtain ⟨f₁, hf₁, h₁, s, hh₁, hs⟩ := relation_subspace_reduction (K := K) (L := ComplementFractionField f K) hDependence hnorm
    (U.map (localizeVariables f).toLinearMap) (hHyp.fg.map _) a ha
  obtain ⟨f₀, hf₀, rfl⟩ := Submodule.mem_map.1 hf₁
  choose h hh hLiftedEq using fun v => Submodule.mem_map.1 (hh₁ v)
  simp only [AlgHom.toLinearMap_apply] at hs hLiftedEq
  have hlift : ∀ Q, localizeNestedCoefficients f (liftShiftPolynomial τ Q) = C Polynomial.X * shiftWithConstantCoefficients (localizedShift f τ) (localizeVariables f Q) := by
    intro Q
    rw [shiftWithConstantCoefficients_apply, localizedShift_commutes f τ hHyp.shift.base]
    simp only [localizeNestedCoefficients, liftShiftPolynomial, map_mul, MvPolynomial.map_C, Polynomial.coe_mapRingHom, Polynomial.map_X,
      MvPolynomial.map_map]
    rw [show (Polynomial.mapRingHom (localizeVariables f (K := K)).toRingHom).comp Polynomial.C =
        Polynomial.C.comp (localizeVariables f (K := K)).toRingHom from RingHom.ext fun x => Polynomial.map_C _]
  have hlead : ∀ v, WeightAtMost (w ∘ f) (localizedShift f τ (X v) - X v) ((w ∘ f) v - 1) := by
    intro v β hβ
    have h1 : localizedShift f τ (X v) - X v = MvPolynomial.map (localizeVariables f (K := K)).toRingHom (τ (X (f v)) - X v) := by
      simp [localizedShift, map_sub]
    rw [h1] at hβ
    have := hHyp.shift.lead v β (MvPolynomial.support_map_subset _ _ hβ)
    simp only [Function.comp_apply]
    omega
  have hIdealTop : Ideal.span ((U.map (localizeVariables f).toLinearMap : Submodule K (MvPolynomial φ (ComplementFractionField f K))) :
      Set (MvPolynomial φ (ComplementFractionField f K))) = ⊤ := by
    obtain ⟨R, hR, hRne, hRs⟩ := hHyp.complementWitness
    refine Ideal.eq_top_of_isUnit_mem _ ?_ (isUnit_localize_of_supported f hRne hRs)
    rw [Submodule.map_coe, AlgHom.coe_toLinearMap, ← Ideal.map_span]
    exact Ideal.mem_map_of_mem _ hR
  let G : Set (MvPolynomial φ (Polynomial (MvPolynomial σ K))) :=
    insert (liftShiftPolynomial τ f₀) (Set.range fun v => X v ^ a v + liftShiftPolynomial τ (h v))
  have hI0 : C Polynomial.X * shiftWithConstantCoefficients (localizedShift f τ) (localizeVariables f f₀) ∈ Ideal.span (localizeNestedCoefficients f '' G) := by
    rw [← hlift]
    exact Ideal.subset_span ⟨_, Set.mem_insert _ _, rfl⟩
  have hGenerators : ∀ v, X v ^ a v + C Polynomial.X * shiftWithConstantCoefficients (localizedShift f τ) (h₁ v) ∈ Ideal.span (localizeNestedCoefficients f '' G) := by
    intro v
    rw [← hLiftedEq v, ← hlift]
    have e : localizeNestedCoefficients f (X v ^ a v + liftShiftPolynomial τ (h v)) = X v ^ a v + localizeNestedCoefficients f (liftShiftPolynomial τ (h v)) := by
      simp [localizeNestedCoefficients]
    rw [← e]
    exact Ideal.subset_span ⟨_, Set.mem_insert_of_mem _ ⟨v, rfl⟩, rfl⟩
  obtain ⟨p, hp, hpI⟩ := monic_relation_of_filtration (w ∘ f) g _ a s _ hg hHyp.box
    (liftedRelationSubmodule_fg (localizedShift f τ) (hHyp.fg.map _))
    (lifted_span_pow_le_ideal_sup (localizedShift f τ) (w ∘ f) g a hg hHyp.box hlead _ h₁ s hs _ hI0 hGenerators)
    (distinguishedVariable_mem_filtration (localizedShift f τ) (w ∘ f) g hIdealTop)
  obtain ⟨M, hMne, hMs, hMI⟩ := descend_monic_relation f G p hp hpI
  exact ⟨f₀, hf₀, h, M, hh, hMne, hMs, hMI⟩

end RationalAbcReading.Elimination
