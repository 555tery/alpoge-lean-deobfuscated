/- Reading edition
Constructs derivations dual to local parameters and shows that suitably rescaled
derivation pairs with a twist term form a basis, with explicit coordinates for every pair.
-/

import P.Hyperbolicity.T.TwistedDerivationsOnCharts
import P.Hyperbolicity.T.TranscendenceBasisDualDerivations
import P.Hyperbolicity.K.KaehlerRankOfSmoothCharts

noncomputable section

open MvPolynomial ArithmeticCore.V.SchemeSetting2

namespace ArithmeticCore.Hyperbolic2.Log2.LinearEvaluation

variable {k K : Type} [Field k] [Field K] [Algebra k K]

def baseOrOne {n : ℕ} (z : Fin n → K) (a : Fin n → ℕ) (m : Fin n) : K := if 0 < a m then z m else 1

def adaptedFrame {n : ℕ} (ζ : Fin n → K) (D : Fin n → Derivation k K K) (scalar7 : K) :
    Fin (n + 1) → TwistedDerivation k K :=
  Fin.cons (0, 1) fun m => (ζ m • D m, -(ζ m * D m scalar7 / scalar7))

variable [CharZero k] {n s d : ℕ} {Y₀ Y : ImportedModel k K} {g : Fin s → MvPolynomial (Fin (Y₀.M + 1)) k}
  {b₀ : Fin (Y₀.M + 1)} {b : Fin (Y.M + 1)} {q : PrimeSpectrum (Y.chart2 b)} {z : Fin n → K}
  {a : Fin n → ℕ} {l : Fin s}

theorem exists_dual_derivations3 (hK : HasTrdeg2 k K n) (hloc : IsLocalParameterSystem Y₀ Y g d b₀ b q z a l) :
    ∃ D : Fin n → Derivation k K K, (∀ m i, D m (z i) = if i = m then 1 else 0) ∧
      (∀ m, ∀ w ∈ Y.localRing2 b q, D m w ∈ Y.localRing2 b q) ∧
      ∀ (E : Derivation k K K) (w : K), E w = ∑ m, E (z m) * D m w := by
  classical
  obtain ⟨-, hdiff, -⟩ := hloc
  set V := Submodule.span K (Set.range fun i => KaehlerDifferential.D k K (z i))
  have hChartDMem : ∀ w ∈ Y.chart2 b, KaehlerDifferential.D k K w ∈ V := fun w hw => by
    obtain ⟨c, -, hc⟩ := hdiff w (mem_localRing_of_mem_chart Y b q hw)
    rw [hc]
    exact Submodule.sum_mem _ fun i _ => Submodule.smul_mem _ _ (Submodule.subset_span ⟨i, rfl⟩)
  have := JacobianRankCriterion.isFractionRing_chart Y b
  have htop : ⊤ ≤ V := by
    rw [← KaehlerDifferential.span_range_derivation, Submodule.span_le]
    rintro _ ⟨w, rfl⟩
    obtain ⟨x, y, -, rfl⟩ := IsFractionRing.div_surjective (A := Y.chart2 b) w
    rw [div_eq_mul_inv, Derivation.leibniz, Derivation.leibniz_inv]
    exact V.add_mem (V.smul_mem _ (V.smul_mem _ (hChartDMem _ y.2))) (V.smul_mem _ (hChartDMem _ x.2))
  obtain ⟨ξ, hξ⟩ := hK
  obtain ⟨B, -⟩ := exists_kaehler_differential_basis hξ
  have : Module.Finite K (Ω[K⁄k]) := Module.Finite.of_basis B
  have hcard : Fintype.card (Fin n) = Module.finrank K (Ω[K⁄k]) := by
    rw [Module.finrank_eq_card_basis B]
  set kaehlerBasis := basisOfTopLeSpanOfCardEqFinrank _ htop hcard
  have hbz : ∀ i, kaehlerBasis i = KaehlerDifferential.D k K (z i) := fun i => by
    simp [kaehlerBasis, coe_basisOfTopLeSpanOfCardEqFinrank]
  have happ : ∀ m w, (kaehlerBasis.coord m).compDer (KaehlerDifferential.D k K) w =
      kaehlerBasis.repr (KaehlerDifferential.D k K w) m := fun _ _ => rfl
  refine ⟨fun m => (kaehlerBasis.coord m).compDer (KaehlerDifferential.D k K), fun m i => ?_,
    fun m w hw => ?_, fun E w => ?_⟩
  · rw [happ, ← hbz, Module.Basis.repr_self, Finsupp.single_apply]
  · obtain ⟨c, hc, hD⟩ := hdiff w hw
    rw [happ, hD]
    simp_rw [← hbz]
    rw [kaehlerBasis.repr_sum_self]
    exact hc m
  · calc E w = E.liftKaehlerDifferential (KaehlerDifferential.D k K w) :=
          (E.liftKaehlerDifferential_comp_D w).symm
      _ = E.liftKaehlerDifferential (∑ m, kaehlerBasis.repr (KaehlerDifferential.D k K w) m • kaehlerBasis m) := by
          rw [kaehlerBasis.sum_repr]
      _ = _ := by
          rw [map_sum]
          refine Finset.sum_congr rfl fun m _ => ?_
          rw [map_smul, hbz, Derivation.liftKaehlerDifferential_comp_D, smul_eq_mul, mul_comm, happ]

private theorem derivation_sum_apply6 {k K : Type} [Field k] [Field K] [Algebra k K] {n : ℕ}
    (f : Fin n → Derivation k K K) (w : K) : (∑ m, f m) w = ∑ m, f m w := by
  change Derivation.coeFnAddMonoidHom (∑ m, f m) w = _
  rw [map_sum, Finset.sum_apply]
  rfl

omit [CharZero k] in
theorem exists_adapted_basis2 {ζ : Fin n → K} {D : Fin n → Derivation k K K} {scalar7 : K}
    (hζ : ∀ m, ζ m ≠ 0) (hD : ∀ m i, D m (z i) = if i = m then 1 else 0)
    (hsum : ∀ (E : Derivation k K K) (w : K), E w = ∑ m, E (z m) * D m w) :
    ∃ v : Module.Basis (Fin (n + 1)) K (TwistedDerivation k K), ⇑v = adaptedFrame ζ D scalar7 ∧
      ∀ (E : Derivation k K K) (c : K), v.repr (E, c) 0 = c + E scalar7 / scalar7 ∧
        ∀ m : Fin n, v.repr (E, c) m.succ = E (z m) / ζ m := by
  classical
  set F : (Fin (n + 1) → K) → Derivation k K K := fun f => ∑ m, (f m.succ * ζ m) • D m with hF
  have hFzEq : ∀ f i, F f (z i) = f i.succ * ζ i := fun f i => by
    simp only [hF, derivation_sum_apply6, Derivation.smul_apply, hD, smul_eq_mul, mul_ite, mul_one,
      mul_zero, Finset.sum_ite_eq, Finset.mem_univ, ite_true]
  have hFE : ∀ E : Derivation k K K,
      F (Fin.cons (0 : K) fun m => E (z m) / ζ m) = E := fun E => by
    ext w
    rw [hsum E w, hF, derivation_sum_apply6]
    refine Finset.sum_congr rfl fun m _ => ?_
    rw [Derivation.smul_apply, smul_eq_mul, Fin.cons_succ, div_mul_cancel₀ _ (hζ m)]
  let e : TwistedDerivation k K ≃ₗ[K] (Fin (n + 1) → K) :=
    { toFun := fun p => Fin.cons (p.2 + p.1 scalar7 / scalar7) fun m => p.1 (z m) / ζ m
      invFun := fun f => (F f, f 0 - F f scalar7 / scalar7)
      map_add' := fun p p' => by
        ext i
        refine Fin.cases ?_ (fun m => ?_) i
        · simp only [Fin.cons_zero, Prod.fst_add, Prod.snd_add, Derivation.add_apply, Pi.add_apply]
          ring
        · simp only [Fin.cons_succ, Prod.fst_add, Derivation.add_apply, Pi.add_apply]
          ring
      map_smul' := fun r p => by
        ext i
        refine Fin.cases ?_ (fun m => ?_) i
        · simp only [Fin.cons_zero, Prod.smul_fst, Prod.smul_snd, Derivation.smul_apply,
            smul_eq_mul, RingHom.id_apply, Pi.smul_apply]
          ring
        · simp only [Fin.cons_succ, Prod.smul_fst, Derivation.smul_apply, smul_eq_mul,
            RingHom.id_apply, Pi.smul_apply]
          ring
      left_inv := fun p => by
        have h1 : F (Fin.cons (p.2 + p.1 scalar7 / scalar7) fun m => p.1 (z m) / ζ m) = p.1 := by
          conv_rhs => rw [← hFE p.1]
          simp only [hF, Fin.cons_succ]
        ext1
        · exact h1
        · simp only [h1, Fin.cons_zero]
          ring
      right_inv := fun f => by
        ext i
        refine Fin.cases ?_ (fun m => ?_) i
        · simp only [Fin.cons_zero]
          ring
        · simp only [Fin.cons_succ, hFzEq, mul_div_cancel_right₀ _ (hζ m)] }
  have he : ∀ p, e p = Fin.cons (p.2 + p.1 scalar7 / scalar7) fun m => p.1 (z m) / ζ m := fun _ => rfl
  refine ⟨Module.Basis.ofEquivFun e, ?_, fun E c => ?_⟩
  · rw [Module.Basis.coe_ofEquivFun]
    funext i
    rw [LinearEquiv.symm_apply_eq, he]
    funext j
    refine Fin.cases ?_ (fun m => ?_) i <;> refine Fin.cases ?_ (fun m' => ?_) j
    · simp [adaptedFrame]
    · simp [adaptedFrame]
    · simp only [adaptedFrame, Fin.cons_succ, Fin.cons_zero, Derivation.smul_apply, smul_eq_mul]
      rw [Pi.single_eq_of_ne (Fin.succ_ne_zero m).symm]
      ring
    · simp only [adaptedFrame, Fin.cons_succ, Derivation.smul_apply, smul_eq_mul, hD,
        Pi.single_apply, Fin.succ_inj]
      split_ifs with h
      · subst h; rw [mul_one, div_self (hζ _)]
      · rw [mul_zero, zero_div]
  · exact ⟨rfl, fun _ => rfl⟩

end ArithmeticCore.Hyperbolic2.Log2.LinearEvaluation
