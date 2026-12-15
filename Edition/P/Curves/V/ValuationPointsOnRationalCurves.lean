/- Reading edition
Relates valuation subrings over k to curve points, proving vanishing criteria for
products, shifted powers and constant coefficients, and a canonical height comparison from
vanishing of uniformizer shifts.
-/

import P.Curves.W.WeightedCopyIngredientChain
import P.Curves.P.ProjectiveLineGaussNormBounds

noncomputable section
namespace ArithmeticCore.SmoothCurveData.MainAssembly.ProjectiveLineIndex
open Polynomial IntermediateField KaehlerDifferential NumberField Height MilnorWood2

section
variable {k K : Type} [Field k] [Field K] [Algebra k K] {T g : K} {W : ValuationSubring K} {q : k[X]}

theorem valuation_lt_one_of_mul (h : W.valuation (T * g) < 1) : W.valuation T < 1 ∨ W.valuation g < 1 := by
  by_contra! c
  exact h.not_ge (map_mul W.valuation T g ▸ one_le_mul c.1 c.2)

theorem exists_irreducible_factor_lt_one (hW : Over k W) (h : T ∈ W) (hq : q ≠ 0) (l : W.valuation (aeval T q) < 1) :
    ∃ r, Irreducible r ∧ r ∣ q ∧ W.valuation (aeval T r) < 1 := by
  induction q using WfDvdMonoid.induction_on_irreducible with
  | zero => exact (hq rfl).elim
  | unit u hu =>
    obtain ⟨s, hs⟩ := hu.exists_left_inv
    have := valuation_mul_lt_one8 (aeval_mem hW h s) l
    rw [← map_mul, hs, map_one, map_one] at this
    exact this.false.elim
  | mul a i ha hi ih =>
    refine (valuation_lt_one_of_mul (map_mul (aeval T) i a ▸ l)).elim (fun l => ⟨i, hi, dvd_mul_right _ _, l⟩) fun l => ?_
    obtain ⟨r, hr, d, l⟩ := ih ha l
    exact ⟨r, hr, d.mul_left _, l⟩

theorem valuation_mul_pow_sub_lt_one (hW : Over k W) {a c : k} (h : W.valuation (g - algebraMap k K a) < 1)
    (h' : W.valuation (T - algebraMap k K c) < 1) (m : ℕ) :
    W.valuation (g * T ^ m - algebraMap k K (a * c ^ m)) < 1 := by
  induction m with
  | zero => simpa using h
  | succ m ih =>
    convert W.valuation.map_add_lt (valuation_mul_lt_one8 (mem_of_sub_valuation_lt_one hW h') ih) (valuation_mul_lt_one8 (hW (a * c ^ m)) h') using 2
    simp only [map_mul, map_pow]; ring

theorem not_valuation_lt_one_of_derivative_ratio (hg : k⟮T⟯ = ⊤) (hW : Over k W) {m : ℕ} (hm : 0 < m) {c d : K}
    (inj : Function.Injective fun s : K => s • power2 k m (D k K T)) (l : W.valuation g < 1) (hc : c ∈ W) (e : T = g * c)
    (productNorm : D k K g = d • D k K T) : ¬ W.valuation d < 1 := fun ld => by
  obtain ⟨d', hd', hValEqAux⟩ := exists_derivative_coeff hg hW (e ▸ mul_mem ((W.valuation_le_one_iff _).1 l.le) hc) hc
  have h : D k K T = (d' * g + c * d) • D k K T := by
    conv_lhs => rw [e, Derivation.leibniz, productNorm, hValEqAux, smul_smul, smul_smul, ← add_smul, mul_comm g]
  have h2 : (d' * g + c * d) ^ m = 1 := inj (by dsimp only; rw [← pow_smul2, ← h, one_smul])
  have := pow_lt_one' (W.valuation.map_add_lt (valuation_mul_lt_one8 hd' l) (valuation_mul_lt_one8 hc ld)) hm.ne'
  rw [← map_pow, h2, map_one] at this
  exact this.false

theorem coeff_zero_eq_of_valuation_lt_one (hW : Over k W) (l : W.valuation T < 1) {n N : ℕ} {β : Fin n → k} {a : k}
    (e : g * aeval T (den β ^ N) = aeval T q) (h : W.valuation (g - algebraMap k K a) < 1) : q.coeff 0 = a := by
  have := eval_eq_zero_of_valuation_lt_one (a := 0) (q := q - den β ^ N * C a) hW (by simpa using l) (by
    rw [map_sub, map_mul, ← e, aeval_C, mul_comm, ← mul_sub]
    exact valuation_mul_lt_one8 (aeval_mem hW ((W.valuation_le_one_iff _).1 l.le) _) h)
  simpa [den, eval_prod, sub_eq_zero, coeff_zero_eq_eval_zero] using this

theorem eq_top_of_mem (h : k⟮g⟯ = ⊤) {S : IntermediateField k K} (m : g ∈ S) : S = ⊤ :=
  eq_top_iff.2 (h ▸ adjoin_simple_le_iff.2 m)

end

variable (b : WeightedCopyFamily.BaseIngredients) {F : Type} [Field F]
include b

theorem exists_point_valuation_equiv (C : SmoothCurveData F) : ∃ e : C.X ≃ {W : ValuationSubring C.field // Over F W},
    (∀ y f, f ∈ (e y).1 ↔ f ∈ localRing2 y) ∧ (∀ y f, VanishesAt2 y f ↔ (e y).1.valuation f < 1) ∧
    (∀ x : C.RationalPoint2, (e x.centre2).1 ∈ rationalValuationRings F C.field) ∧ Function.Injective (RationalPoint2.centre2 (C := C)) ∧
      ∀ (y : C.X), ∀ u ∉ localRing2 y, Transcendental F u := by
  obtain ⟨-, e, he⟩ := b.hKernelInput F C
  obtain ⟨e', heBound2⟩ := b.hSections7 F C
  have h (x : C.RationalPoint2) : (e x.centre2).1 = e' x := ValuationSubring.toSubring_injective ((he _).1.trans (heBound2 x).symm)
  refine ⟨e, fun y f => (he y).1 ▸ Iff.rfl, fun y => (b.vanishing_of_vanishing_on_generators F C y _ (he y).1).1, fun x => h x ▸ (e' x).2,
    fun x x' c => e'.injective (Subtype.ext (by rw [← h, ← h, c])), fun y u hu a => hu ?_⟩
  obtain ⟨c, rfl⟩ := b.hScalarAux2 F C u a
  exact (he y).1 ▸ (e y).2 c

theorem mem_delta_of_vanishes_polynomial {P : Pair F} {u : P.C.field} {f : F[X]} (h : P.IsPolynomial2 u f) {z : P.C.X}
    (l : VanishesAt2 z (aeval u f)) : z ∈ P.Δ := by
  obtain ⟨e, -, hWitness, -⟩ := exists_point_valuation_equiv b P.C
  obtain ⟨hg, -, m, hf⟩ := h
  simp only [hWitness] at hf l
  have hz := mem_of_monic_valuation_lt_one (e z).2 m l
  obtain ⟨r, hr, ⟨s, hs⟩, hModLoc⟩ := exists_irreducible_factor_lt_one (e z).2 hz m.ne_zero l
  have : ¬ f ∣ s := fun d => hr.not_isUnit (isUnit_of_dvd_one ((mul_dvd_mul_iff_right
    (right_ne_zero_of_mul (hs ▸ m.ne_zero))).1 (by rwa [← hs, one_mul])))
  simp only [hf, not_forall] at this
  obtain ⟨y, hy, ly⟩ := this
  have ignoreExtra := (hf f).1 dvd_rfl y hy
  have hu := mem_of_monic_valuation_lt_one (e y).2 m ignoreExtra
  replace ignoreExtra := (valuation_lt_one_of_mul (by rwa [hs, map_mul] at ignoreExtra)).resolve_right ly
  exact e.injective (Subtype.ext (le_antisymm (val_le_exp_neg_one_of_lt_one hg (e y).2 hu (e z).2 hz hr ignoreExtra hModLoc)
    (val_le_exp_neg_one_of_lt_one hg (e z).2 hz (e y).2 hu hr hModLoc ignoreExtra))) ▸ hy

theorem canonical_le_of_shift_vanishing (M : Approximation3.AreaMeanValueInequalities) [NumberField F] {C : SmoothCurveData F} {x : C.RationalPoint2} {n m : ℕ} {y : Fin n → C.X}
    {U : C.field} {α : Fin n → F} {i j : Fin n} (hα : α j ≠ α i) (hm : 0 < m) (hU : F⟮U⟯ = ⊤)
    (hx : U ∉ localRing2 x.centre2) (hy : ∀ l, VanishesAt2 (y l) (U - algebraMap F _ (α l))) :
    CanonicalLe2 x (Set.range y) m (m * diffHeight2 α) := by
  obtain ⟨e, he, hWitness, hp, -, ht⟩ := exists_point_valuation_equiv b C
  intro t s a s' a' par hs hs' fin
  have hW := (e x.centre2).2
  have h0 : U - algebraMap F _ (α i) ∉ (e x.centre2).1 := fun c => hx ((he _ _).1 (by simpa using add_mem c (hW (α i))))
  have h1 : U - algebraMap F _ (α i) ≠ 0 := fun c => h0 (c ▸ zero_mem _)
  have hBasic2 := valuation_inv_lt_one_of_not_mem3 h0
  have hT : Transcendental F (U - algebraMap F _ (α i))⁻¹ := fun c =>
    ht _ _ (mt (he _ _).2 h0) (IsAlgebraic.inv_iff.1 c)
  have hg : F⟮(U - algebraMap F _ (α i))⁻¹⟯ = ⊤ := eq_top_of_mem hU (by
    simpa using add_mem (inv_mem (mem_adjoin_simple_self F (U - algebraMap F _ (α i))⁻¹))
      (_root_.algebraMap_mem _ (α i)))
  have hβ (l) : aeval (U - algebraMap F _ (α i))⁻¹ (1 - .C (α l - α i) * .X : F[X]) =
      (U - algebraMap F _ (α i))⁻¹ * (U - algebraMap F _ (α l)) := by
    simp only [map_sub, map_one, map_mul, aeval_C, aeval_X]; field_simp; ring
  generalize (U - algebraMap F _ (α i))⁻¹ = T at hBasic2 hT hg hβ
  have hMeas4 := (ValuationSubring.valuation_le_one_iff _ _).1 hBasic2.le
  obtain ⟨inj, mass⟩ := (b.parameter_and_mass_invariance F C m).2 T hT
  have lt := (hWitness _ _).1 ((par t).2 ⟨1, one_mem _, (mul_one t).symm⟩)
  obtain ⟨d, hd, productNorm⟩ := exists_derivative_coeff hg hW hMeas4 ((ValuationSubring.valuation_le_one_iff _ _).1 lt.le)
  obtain ⟨ε, hε⟩ := (hp x).2 d hd
  have ε0 : ε ≠ 0 := by
    rintro rfl
    obtain ⟨c, hc, hCoeffEq7⟩ := (par T).1 ((hWitness _ _).2 hBasic2)
    exact not_valuation_lt_one_of_derivative_ratio hg hW hm inj.1 lt ((he _ _).2 hc) hCoeffEq7 productNorm (by simpa using hε)
  have eq (s : C.field) : s • power2 F m (D F _ t) = (s * d ^ m) • power2 F m (D F _ T) := by
    rw [productNorm, pow_smul2, mul_smul]
  have key {s a} (h : PluriformTangentCondition x (Set.range y) m t s a) : ∃ (p : F[X]) (N : ℕ),
      s * d ^ m * aeval T (den (fun l => α l - α i) ^ N) = aeval T p ∧ p.coeff 0 = a * ε ^ m := by
    obtain ⟨p, N, f670928⟩ := exists_pow_mem (g := s * d ^ m) (q := den fun l => α l - α i) hT hg fun W hW hWMeasurable => by
      obtain ⟨z, hz⟩ := e.surjective ⟨W, hW⟩
      obtain rfl : (e z).1 = W := congrArg _ hz
      by_cases c : z ∈ Set.range y
      · obtain ⟨l, rfl⟩ := c
        rw [den, ← Finset.prod_erase_mul _ _ (Finset.mem_univ l), map_mul, hβ]
        exact .inr (valuation_mul_lt_one8 (aeval_mem hW hWMeasurable _) (valuation_mul_lt_one8 hWMeasurable ((hWitness _ _).1 (hy l))))
      · have := (Submodule.mem_iInf _).1 ((Submodule.mem_iInf _).1 h.1 z) c
        obtain ⟨c, hc, hCoeffEq7⟩ := exists_coeff_pluriform hg hW hWMeasurable
          (by rwa [show ((e z).1 : Set C.field) = localRing2 z from Set.ext (he z)])
        exact .inl (inj.1 ((eq s).symm.trans hCoeffEq7) ▸ hc)
    exact ⟨p, N, f670928, coeff_zero_eq_of_valuation_lt_one hW hBasic2 f670928 (valuation_mul_pow_sub_lt_one hW ((hWitness _ _).1 h.2.1) hε m)⟩
  refine (sum_log_le_logHeight (x := fun p : Fin n × Fin n => ε⁻¹ * (α p.1 - α p.2))
    (fun c => mul_ne_zero (inv_ne_zero ε0) (sub_ne_zero.2 hα) (congrFun c (j, i)))
    (fun v => ⟨(hs v).1.2.2, abs_le_sup_scaled_differences_pow hα ε0 v.1 fun R hR le => ?_⟩)
    (fun v => ⟨(hs' v).1.2.2, abs_le_sup_scaled_differences_pow hα ε0 v.1 fun R hR le => ?_⟩) fin).trans_eq
    (congrArg _ (logHeight_smul_eq_logHeight _ (inv_ne_zero ε0)))
  · obtain ⟨p, N, f670928, e0⟩ := key (hs v).1
    rw [← e0]
    refine (v.norm_embedding_eq _).symm.trans_le (archimedean_bound M hT hg v.embedding hm hR
      (fun l => (v.norm_embedding_eq _).trans_le (le l)) f670928 ?_)
    rw [← b.basicInput, mass _ _ _ _ hm (eq _).symm]
    exact (hs v).2 _ v.mk_embedding
  · obtain ⟨p, N, f670928, e0⟩ := key (hs' v).1
    rw [← e0]
    exact coeff_zero_le_pow hT hg v.add_le hR le f670928 inj.1 (by rw [← eq]; exact (hs' v).2)

end ArithmeticCore.SmoothCurveData.MainAssembly.ProjectiveLineIndex
