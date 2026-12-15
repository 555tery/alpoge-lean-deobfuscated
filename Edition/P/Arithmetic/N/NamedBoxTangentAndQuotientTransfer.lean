/- Reading edition
Uses bounded polynomial substitutions to transfer normalized tangent identities and
determinant invertibility, establishes regularity of lifted equations, and assembles
transfer for quotient symbols.
-/

import P.Arithmetic.N.NamedBoxRatiosAndNonsingularRows
import P.Vojta.M.MultivariatePolynomialSizeBounds

noncomputable section
namespace ArithmeticCore.UniformExplicitBoundsForm.ImportedModel
open MvPolynomial ArithmeticCore.V ArithmeticCore.V.Vojta ArithmeticCore.V.FourPointHypotheses ArithmeticCore.One ArithmeticCore.V.Vojta.PolynomialBoundProperties
open Fintype (card)
open ArithmeticCore.ExtendedVars.PrimeDefects.TransferCertificate
variable {F : Type} [Field F]

namespace TangentSpanTransfer

variable {σ Φ ψ Ξ : Type} {s r r' : ℕ} {𝓛 : RationalPolynomialData σ r} {c₀ : 𝓛.γ → F}
  {𝒩 : EncodesPermutation σ s 𝓛.s r r' Φ ψ} {nm : Ξ → Φ}

abbrev CombinedVars (𝓛 : RationalPolynomialData σ r) (s r' : ℕ) (Ξ : Type) : Type :=
  𝓛.γ ⊕ (Incidence (σ ⊕ Fin r) s 𝓛.s r' ⊕ Ξ)

def evaluationData3 (𝓛 : RationalPolynomialData σ r) {S : Type} (d : 𝓛.γ → S) (w : GaussianRayData (σ ⊕ Fin r) s 𝓛.s r' S)
    (t : Ξ → S) :
    CombinedVars 𝓛 s r' Ξ → S :=
  Sum.elim d (Sum.elim (boxCoord w) t)

open Classical in
def nameVarPoly (𝒩 : EncodesPermutation σ s 𝓛.s r r' Φ ψ) (nm : Ξ → Φ) (k : Incidence (σ ⊕ Fin r) s 𝓛.s r') :
    MvPolynomial (𝓛.γ ⊕ Ξ) ℤ :=
  (boxCoord 𝒩.name k).elim 0 fun φ => if h : φ ∈ Set.range nm then X (.inr h.choose) else 0

def witt_filtration_criterion (𝒩 : EncodesPermutation σ s 𝓛.s r r' Φ ψ) (nm : Ξ → Φ) : CombinedVars 𝓛 s r' Ξ →
    MvPolynomial (𝓛.γ ⊕ Ξ) ℤ :=
  Sum.elim (X ∘ .inl) (Sum.elim (nameVarPoly 𝒩 nm) (X ∘ .inr))

theorem boxCoord_map3 {ι S S' : Type} {s s' r' : ℕ} (f : S → S') (z : GaussianRayData ι s s' r' S)
    (k : Incidence ι s s' r') :
    boxCoord (z.map f) k = f (boxCoord z k) := by
  rcases k with l | ⟨l, a⟩ | ⟨l, a⟩ | ⟨l, a⟩ <;> rfl

theorem bounded_one_nameVarPoly (k : Incidence (σ ⊕ Fin r) s 𝓛.s r') :
    Bounded2 1 (nameVarPoly 𝒩 nm k) := by
  unfold nameVarPoly
  cases boxCoord 𝒩.name k with
  | none => exact bounded_zero 1
  | some φ =>
    dsimp only [Option.elim]
    split_ifs
    exacts [bounded_X _, bounded_zero 1]

theorem aeval_nameVarPoly (hn : ∀ k φ, boxCoord 𝒩.name k = some φ → φ ∈ Set.range nm) {S : Type}
    [CommRing S]
    (d : 𝓛.γ → S) (w : Φ → S) (k : Incidence (σ ⊕ Fin r) s 𝓛.s r') :
    aeval (Sum.elim d (w ∘ nm)) (nameVarPoly 𝒩 nm k) =
        boxCoord (𝒩.name.map fun o => o.elim 0 w) k := by
  rw [boxCoord_map3]
  unfold nameVarPoly
  cases hk : boxCoord 𝒩.name k with
  | none => simp
  | some φ =>
    have hφ := hn k φ hk
    simp only [Option.elim, hφ, ↓reduceDIte, aeval_X, Sum.elim_inr, Function.comp_apply,
        hφ.choose_spec]

theorem aeval_aeval_combinedEval (hn : ∀ k φ, boxCoord 𝒩.name k = some φ → φ ∈ Set.range nm) {S : Type}
    [CommRing S]
    (d : 𝓛.γ → S) (w : Φ → S) (H : MvPolynomial (CombinedVars 𝓛 s r' Ξ) ℤ) :
    aeval (Sum.elim d (w ∘ nm)) (aeval (witt_filtration_criterion 𝒩 nm) H) =
      aeval (evaluationData3 𝓛 d (𝒩.name.map fun o => o.elim 0 w) (w ∘ nm)) H := by
  rw [aeval_eq_bind₁, aeval_bind₁]
  refine congrArg (fun f => aeval f H) (funext fun i => ?_)
  rcases i with k | k | p
  · simp [witt_filtration_criterion, evaluationData3]
  · simp [witt_filtration_criterion, evaluationData3, aeval_nameVarPoly hn]
  · simp [witt_filtration_criterion, evaluationData3]

theorem transferPolynomialSizeBound_bounds (g W D l' : ℕ) {N n : ℕ} (hn : n ≤ N) :
    2 * (2 + 1) ≤ transferPolynomialSizeBound N g W D l' ∧ 2 * (2 * g + (1 + 1) + n + 1) ≤ transferPolynomialSizeBound N g W D l' ∧
      2 * (n * (1 + n) + 1 + 1) ≤ transferPolynomialSizeBound N g W D l' := by
  unfold transferPolynomialSizeBound liftedSizeBound2
  have h1 : n * (1 + n) ≤ N * N + N := by nlinarith
  have h2 : 2 * g + N + 2 ≤ (N + 1) * (2 * g + N + 2) := by nlinarith
  refine ⟨?_, ?_, ?_⟩ <;> omega

variable [Fintype σ] [DecidableEq σ] {δ g W D l' : ℕ} {x : σ ⊕ Fin r → F}
  {V : Matrix σ (σ ⊕ Fin r) F} {A : Matrix (Fin 𝓛.s) (σ ⊕ Fin r) F}
  {ν : Matrix (Fin r') (σ ⊕ Fin r) F} {q : Φ → F} {S : Type} [CommRing S] {c : 𝓛.γ → S} {v : Φ → S}

theorem transfer (h : CoordinateNamingData 𝓛 c₀ 𝒩 δ g W D l' x V A ν q nm)
    (hI : BoundedVanishingTransfer (transferPolynomialSizeBound (card σ + r) g W D l') (Sum.elim c₀ (q ∘ nm)) (Sum.elim c (v ∘ nm)))
    {b : ℕ} {P Q : MvPolynomial (CombinedVars 𝓛 s r' Ξ) ℤ} (hP : Bounded2 b P) (hQ : Bounded2 b Q)
    (hb : 2 * (b + 1) ≤ transferPolynomialSizeBound (card σ + r) g W D l')
    (h0 : aeval (evaluationData3 𝓛 c₀ (normalizedColumnExchange2 𝒩.ε x V A ν) (q ∘ nm)) P =
      aeval (evaluationData3 𝓛 c₀ (normalizedColumnExchange2 𝒩.ε x V A ν) (q ∘ nm)) Q) :
    aeval (evaluationData3 𝓛 c (𝒩.name.map fun o => o.elim 0 v) (v ∘ nm)) P =
      aeval (evaluationData3 𝓛 c (𝒩.name.map fun o => o.elim 0 v) (v ∘ nm)) Q := by
  have hB : Bounded2 (b + 1) (P - Q) := sub_eq_add_neg P Q ▸ bounded_add2 hP (bounded_neg2 hQ)
  have hS := bounded_aeval hB (witt_filtration_criterion 𝒩 nm) fun i => by
    rcases i with k | k | p
    exacts [bounded_X _, bounded_one_nameVarPoly k, bounded_X _]
  have := hI _ (polynomial_bound_mono (by rw [mul_one]; omega) hS) (by
    rw [aeval_aeval_combinedEval h.named, h.names, map_sub, h0, sub_self])
  rw [aeval_aeval_combinedEval h.named, map_sub] at this
  exact sub_eq_zero.mp this

def embedCoordVars2 {κ : Type} (j : κ → σ ⊕ Fin r) : 𝓛.γ ⊕ κ → CombinedVars 𝓛 s r' Ξ :=
  Sum.map id fun l => .inl (.inl (j l))

omit [Fintype σ] [DecidableEq σ] in
theorem aeval_combinedEval_rename {κ T : Type} [CommRing T] (j : κ → σ ⊕ Fin r) (d : 𝓛.γ → T)
    (w : GaussianRayData (σ ⊕ Fin r) s 𝓛.s r' T) (t : Ξ → T) (P : MvPolynomial (𝓛.γ ⊕ κ) ℤ) :
    aeval (evaluationData3 𝓛 d w t) (rename (embedCoordVars2 j) P) = evalParamsVars d (w.x ∘ j) P := by
  rw [aeval_rename, aeval_def, algebraMap_int_eq]
  exact congrArg (fun f => eval₂ (Int.castRingHom T) f P)
      (funext fun i => by rcases i with k | l <;> rfl)

theorem dualValuation (h : CoordinateNamingData 𝓛 c₀ 𝒩 δ g W D l' x V A ν q nm)
    (hI : BoundedVanishingTransfer (transferPolynomialSizeBound (card σ + r) g W D l') (Sum.elim c₀ (q ∘ nm)) (Sum.elim c (v ∘ nm)))
    (a b : Fin s) :
    (𝒩.name.map fun o => o.elim 0 v).x (.inl (𝒩.ε b)) * (𝒩.name.map fun o => o.elim 0 v).V
        (.inl (𝒩.ε b)) a =
      if a = b then 1 else 0 := by
  have hC : Bounded2 2 (if a = b then 1 else 0 : MvPolynomial (CombinedVars 𝓛 s r' Ξ) ℤ) := by
    split_ifs
    exacts [by simpa using bounded_c_of_nat_abs_le2 (σ := CombinedVars 𝓛 s r' Ξ) (g := 2) (m := 1) (by norm_num),
                 bounded_zero 2]
  have h1 := transfer h hI (P := X (.inr (.inl (.inl (.inl (𝒩.ε b))))) * X
      (.inr (.inl (.inr (.inl (.inl (𝒩.ε b), a))))))
    (bounded_mul35 (bounded_X _) (bounded_X _)) hC (transferPolynomialSizeBound_bounds g W D l' (Nat.zero_le _)).1 (by
      have := h.point.ne_zero (.inl (𝒩.ε b))
      split_ifs with hab
      · simp [evaluationData3, boxCoord, normalizedColumnExchange2, h.point.dual, hab, this]
      · simp [evaluationData3, boxCoord, normalizedColumnExchange2, h.point.dual, hab])
  split_ifs at h1 ⊢ <;> simpa [evaluationData3, boxCoord] using h1

theorem tangent_vanishing_transfer (h : CoordinateNamingData 𝓛 c₀ 𝒩 δ g W D l' x V A ν q nm)
    (hI : BoundedVanishingTransfer (transferPolynomialSizeBound (card σ + r) g W D l') (Sum.elim c₀ (q ∘ nm)) (Sum.elim c (v ∘ nm)))
    {κ : Type} [Fintype κ] (j : κ → σ ⊕ Fin r) (hκ : card κ ≤ card σ + r)
    (R : MvPolynomial (𝓛.γ ⊕ κ) ℤ)
    (hR : Bounded2 g R) (col : κ → Incidence (σ ⊕ Fin r) s 𝓛.s r') (u : κ → F)
    (hu : ∑ l, evalParamsVars c₀ (x ∘ j) (pderiv (.inr l) R) * u l = 0)
    (hcol : ∀ l, boxCoord (normalizedColumnExchange2 𝒩.ε x V A ν) (col l) = u l / x (j l)) :
    ∑ l, evalParamsVars c ((𝒩.name.map fun o => o.elim 0 v).x ∘ j) (pderiv (.inr l) R) *
      ((𝒩.name.map fun o => o.elim 0 v).x (j l) * boxCoord (𝒩.name.map fun o => o.elim 0 v)
          (col l)) = 0 := by
  have key : ∀ {T : Type} [CommRing T] (d : 𝓛.γ → T) (w : GaussianRayData (σ ⊕ Fin r) s 𝓛.s r' T)
      (t : Ξ → T),
      aeval (evaluationData3 𝓛 d w t) (∑ l, rename (embedCoordVars2 (s := s) (r' := r') (Ξ := Ξ) j)
          (pderiv (.inr l) R) *
        (X (.inr (.inl (.inl (j l)))) * X (.inr (.inl (col l))))) =
      ∑ l, evalParamsVars d (w.x ∘ j) (pderiv (.inr l) R) * (w.x (j l) * boxCoord w (col l)) := by
    intro T _ d w t
    simp only [map_sum, map_mul, aeval_X, aeval_combinedEval_rename]
    rfl
  have hB := bounded_sum15 Finset.univ _ fun l (_ : l ∈ Finset.univ) =>
    bounded_mul35 (bounded_rename20 (bounded_pderiv hR (.inr l))
        (embedCoordVars2 (s := s) (r' := r') (Ξ := Ξ) j))
      (bounded_mul35 (bounded_X (.inr (.inl (.inl (j l))) : CombinedVars 𝓛 s r' Ξ))
          (bounded_X (.inr (.inl (col l)) : CombinedVars 𝓛 s r' Ξ)))
  rw [Finset.card_univ] at hB
  have h1 := transfer h hI hB (bounded_zero _) (transferPolynomialSizeBound_bounds g W D l' hκ).2.1 (by
    rw [key, map_zero]
    refine (Finset.sum_congr rfl fun l _ => ?_).trans hu
    have := h.point.ne_zero (j l)
    rw [hcol]
    change _ * (x (j l) * (u l / x (j l))) = _
    congr 1
    field_simp)
  rwa [key, map_zero] at h1

theorem span_bounded_elements_eq_top (h : CoordinateNamingData 𝓛 c₀ 𝒩 δ g W D l' x V A ν q nm)
    (hI : BoundedVanishingTransfer (transferPolynomialSizeBound (card σ + r) g W D l') (Sum.elim c₀ (q ∘ nm)) (Sum.elim c (v ∘ nm)))
    (hWitness : ∀ φ, IsUnit (v φ)) :
    IsUnit (Matrix.of fun i j => Sum.elim ((𝒩.name.map fun o => o.elim 0 v).A (.inl i))
      ((𝒩.name.map fun o => o.elim 0 v).ν (.inl i)) (𝒩.span j)).det := by
  obtain ⟨p, hp⟩ := h.span
  let M : Matrix σ σ (MvPolynomial (CombinedVars 𝓛 s r' Ξ) ℤ) := Matrix.of fun i j =>
    X (.inr (.inl ((𝒩.span j).elim (fun a => .inr (.inr (.inl (.inl i, a)))) fun b =>
        .inr (.inr (.inr (.inl i, b))))))
  have key : ∀ {T : Type} [CommRing T] (d : 𝓛.γ → T) (w : GaussianRayData (σ ⊕ Fin r) s 𝓛.s r' T)
      (t : Ξ → T),
      aeval (evaluationData3 𝓛 d w t) M.det = (Matrix.of fun i j =>
          Sum.elim (w.A (.inl i)) (w.ν (.inl i)) (𝒩.span j)).det := by
    intro T _ d w t
    rw [AlgHom.map_det]
    congr 1
    ext i j
    simp only [M, AlgHom.mapMatrix_apply, Matrix.map_apply, Matrix.of_apply, aeval_X]
    cases 𝒩.span j <;> rfl
  have h1 := transfer h hI (P := X (.inr (.inr p))) (b := card σ * (1 + card σ) + 1)
    (polynomial_bound_mono (by omega) (bounded_X _))
        (polynomial_bound_mono (by omega) (bounded_det M fun _ _ => bounded_X _))
    (transferPolynomialSizeBound_bounds g W D l' (Nat.le_add_right _ r)).2.2 (by rw [key, aeval_X]; exact hp)
  rw [key, aeval_X] at h1
  rw [← h1]
  exact hWitness (nm p)

end TangentSpanTransfer

theorem tangent_and_span_transfer : TangentSpanTransfer := by
  intro _ σ Φ ψ Ξ S _ _ _ s r r' δ g W D l' 𝓛 F _ c₀
    𝒩 x V A ν q nm c v h hI hWitness
  refine ⟨fun a b => TangentSpanTransfer.dualValuation h hI a b, fun a i => ?_, fun a i => ?_, fun a i => ?_,
      fun a i hi => ?_,
    TangentSpanTransfer.span_bounded_elements_eq_top h hI hWitness⟩
  · exact TangentSpanTransfer.tangent_vanishing_transfer h hI id (by simp) (𝓛.ρ i) (h.size.2.2 i) (fun l => .inr (.inl (l, a)))
        (V (𝒩.ε a))
      (h.point.tangent _ i) fun _ => rfl
  · exact TangentSpanTransfer.tangent_vanishing_transfer h hI id (by simp) (𝓛.ρ i) (h.size.2.2 i)
        (fun l => .inr (.inr (.inl (l, a)))) (A a)
      ((h.point.hSolutions2 a).1 i) fun _ => rfl
  · exact TangentSpanTransfer.tangent_vanishing_transfer h hI id (by simp) (𝓛.ρ i) (h.size.2.2 i)
        (fun l => .inr (.inr (.inr (l, a)))) (ν a)
      (h.normal a i) fun _ => rfl
  · exact TangentSpanTransfer.tangent_vanishing_transfer h hI Sum.inl (Nat.le_add_right _ r) (𝓛.R i) (h.size.2.1 i)
      (fun l => .inr (.inr (.inl (.inl l, a)))) (fun l => A a (.inl l))
          ((h.point.hSolutions2 a).2 i hi) fun _ => rfl

end ArithmeticCore.UniformExplicitBoundsForm.ImportedModel

end

noncomputable section
namespace ArithmeticCore.UniformExplicitBoundsForm.ImportedModel
open MvPolynomial ArithmeticCore.V ArithmeticCore.V.Vojta ArithmeticCore.V.FourPointHypotheses
open ArithmeticCore.V.HeightBounds3.SubstMap (subst)
open ArithmeticCore.ExtendedVars.PrimeDefects.TransferCertificate
variable {F : Type} [Field F]

private theorem bounded_rename_of_injective24 {σ τ : Type} {f : σ → τ}
    (hf : Function.Injective f) {g : ℕ}
    {P : MvPolynomial σ ℤ} (h : Bounded2 g P) : Bounded2 g (rename f P) := by
  classical
  refine ⟨(totalDegree_rename_le f P).trans h.1, ?_⟩
  rw [support_rename_of_injective hf,
    Finset.sum_image fun a _ b _ hab => Finsupp.mapDomain_injective hf hab]
  simpa only [coeff_rename_mapDomain f hf] using h.2

private theorem subst_rename_inl_eq_rename_subst {σ γ γ' : Type} {r : ℕ} (c : γ → F) (c' : γ' → F)
    (P : MvPolynomial (γ ⊕ σ) ℤ) :
    subst (Sum.elim c c') (rename (Sum.map Sum.inl (Sum.inl : σ → σ ⊕ Fin r)) P) =
      rename Sum.inl (subst c P) := by
  simp only [subst, aeval_rename]
  induction P using MvPolynomial.induction_on with
  | C a => simp
  | add p q hp hq => simp [hp, hq]
  | mul_X p i hp => rcases i with k | l <;> simp [hp]

private theorem subst_sumElim_rename_inl {ι γ γ' : Type} (c : γ → F) (c' : γ' → F)
    (P : MvPolynomial (γ ⊕ ι) ℤ) :
    subst (Sum.elim c c') (rename (Sum.map Sum.inl id) P) = subst c P := by
  have h : (Sum.elim (fun k => C (Sum.elim c c' k)) X ∘ Sum.map Sum.inl id : γ ⊕ ι →
      MvPolynomial ι F) =
      Sum.elim (fun k => C (c k)) X := by
    funext i
    rcases i with k | l <;> rfl
  simp only [subst, aeval_rename, h]

private theorem aeval_subst_eq_eval_params_vars3 {γ ι : Type} (c : γ → F) (x : ι → F) (P : MvPolynomial (γ ⊕ ι) ℤ) :
    aeval x (subst c P) = evalParamsVars c x P := by
  have h : ((aeval x).toRingHom.comp (aeval (Sum.elim (fun k => C (c k)) X)).toRingHom :
      MvPolynomial (γ ⊕ ι) ℤ →+* F) = evalParamsVars c x := by
    apply MvPolynomial.ringHom_ext
    · intro a
      simp [evalParamsVars]
    · rintro (k | l) <;> simp [evalParamsVars]
  exact RingHom.congr_fun h P

private theorem pderiv_inr_rename_inl_eq_zero {σ ν : Type} (Q : MvPolynomial σ F) (j : ν) :
    pderiv (Sum.inr j : σ ⊕ ν) (rename Sum.inl Q) = 0 := by
  classical
  apply pderiv_eq_zero_of_notMem_vars
  intro h
  obtain ⟨k, -, hk⟩ := Finset.mem_image.1 (vars_rename _ _ h)
  exact Sum.inl_ne_inr hk

theorem lifted_equations_bounded_and_regular : LiftedEquationsRegular := by
  intro σ γ' _ _ r g 𝓛 F _ c₀
    c' x V A hS hA
  classical
  have hF : ∀ l, subst (Sum.elim c₀ c') (combinedRelations 𝓛 γ' (.inl l)) =
      rename Sum.inl (subst c₀ (𝓛.R l)) :=
    fun l => subst_rename_inl_eq_rename_subst c₀ c' (𝓛.R l)
  have hG : ∀ i, subst (Sum.elim c₀ c') (combinedRelations 𝓛 γ' (.inr i)) = subst c₀ (𝓛.ρ i) :=
    fun i => subst_sumElim_rename_inl c₀ c' (𝓛.ρ i)
  have hT : ∀ l, Sum.inl l ∈ Finset.univ.map (𝓛.e.trans (Function.Embedding.inl (β := Fin r))) ↔
      l ∈ Finset.univ.map 𝓛.e := by
    intro l; simp [Finset.mem_map]
  have hT' : ∀ i, Sum.inr i ∉ Finset.univ.map
      (𝓛.e.trans (Function.Embedding.inl (β := Fin r))) := by
    intro i; simp [Finset.mem_map]
  refine ⟨?_, ?_, ?_⟩
  · rintro (l | i)
    · exact bounded_rename_of_injective24 (Sum.map_injective.2 ⟨Sum.inl_injective, Sum.inl_injective⟩)
          (hS.2.1 l)
    · exact bounded_rename_of_injective24 (Sum.map_injective.2
          ⟨Sum.inl_injective, Function.injective_id⟩)
        (hS.2.2 i)
  · rintro (l | i) hi <;> dsimp only
    · rw [hF, aeval_rename]
      exact hA.etale.1 l fun h => hi ((hT l).2 h)
    · rw [hG, aeval_subst_eq_eval_params_vars3]
      exact hA.zero i
  · intro v hWitness hsum
    have h1 : v ∘ Sum.inl = 0 := by
      apply hA.etale.2
      · intro l hl
        exact hWitness _ ((hT l).2 hl)
      · intro l hl
        dsimp only
        have := hsum (.inl l) fun h => hl ((hT l).1 h)
        dsimp only at this
        rw [hF, Fintype.sum_sum_type] at this
        simpa [pderiv_rename Sum.inl_injective, aeval_rename, pderiv_inr_rename_inl_eq_zero] using this
    have h2 : v ∘ Sum.inr = 0 := by
      have hDet := hA.hRoots
      rw [jacobianDet9, AlgHom.map_det] at hDet
      by_contra hNonzero
      refine hDet (Matrix.exists_mulVec_eq_zero_iff.1 ⟨_, hNonzero, ?_⟩)
      funext i
      have := hsum (.inr i) (hT' i)
      dsimp only at this
      rw [hG, Fintype.sum_sum_type] at this
      simpa [Matrix.mulVec, dotProduct, mul_comm, show ∀ l, v (.inl l) = 0 from congrFun h1]
          using this
    funext l
    rcases l with l | j
    · exact congrFun h1 l
    · exact congrFun h2 j

end ArithmeticCore.UniformExplicitBoundsForm.ImportedModel

end

noncomputable section
namespace ArithmeticCore.UniformExplicitBoundsForm.ImportedModel
open MvPolynomial ArithmeticCore.V ArithmeticCore.V.Vojta ArithmeticCore.V.FourPointHypotheses ArithmeticCore.One
open Fintype (card)
open ArithmeticCore.ExtendedVars.PrimeDefects.TransferCertificate
variable {F : Type} [Field F]

namespace TransferCertificateReduction

private theorem evalParamsVars_eq_aeval6 {γ ι S : Type} [CommRing S] (c : γ → S) (x : ι → S)
    (P : MvPolynomial (γ ⊕ ι) ℤ) : evalParamsVars c x P = aeval (Sum.elim c x) P := by
  rw [aeval_def]
  rfl

private def reassocSumEmbed {κ γ' ι Ψ : Type} : κ ⊕ (ι ⊕ Ψ) → ((κ ⊕ γ') ⊕ ι) ⊕ Ψ :=
  Sum.elim (fun k => .inl (.inl (.inl k))) (Sum.elim (fun l => .inl (.inr l)) .inr)

private theorem boundedAgreement_of_vanishing_transfer (hB : PolynomialBoundProperties) (hIQ : BoundedVanishingExtension) {κ γ' ι Ψ Φ S : Type}
    [Fintype Ψ]
    [CommRing S] (m e : ℕ) (encode3 : κ → F) (c' : γ' → F) (x : ι → F) (cS : κ ⊕ γ' → S) (q : Φ → F)
        (v : Φ → S)
    (co : ι → Φ) (sym : Ψ → Φ) (num den : Ψ → MvPolynomial ((κ ⊕ γ') ⊕ ι) ℤ) (hCompEq17 : q ∘ co = x)
    (hsym : ∀ f, Bounded2 e (num f) ∧ Bounded2 e (den f) ∧ evalParamsVars (Sum.elim encode3 c') x (den f) ≠ 0 ∧
      evalParamsVars (Sum.elim encode3 c') x (den f) * q (sym f) = evalParamsVars (Sum.elim encode3 c') x (num f))
    (hunit : ∀ f, IsUnit (evalParamsVars cS (v ∘ co) (den f)) ∧
      v (sym f) * evalParamsVars cS (v ∘ co) (den f) = evalParamsVars cS (v ∘ co) (num f))
    (hBound : ∀ h, Bounded2 (2 * (m + 1) * (card Ψ * e + 1)) h → evalParamsVars (Sum.elim encode3 c') x h = 0 →
      evalParamsVars cS (v ∘ co) h = 0) :
    BoundedVanishingTransfer m (Sum.elim encode3 (q ∘ Sum.elim co sym))
        (Sum.elim (cS ∘ Sum.inl) (v ∘ Sum.elim co sym)) := by
  have key := hIQ hB m e ((κ ⊕ γ') ⊕ ι) Ψ F S (Sum.elim (Sum.elim encode3 c') x)
      (Sum.elim cS (v ∘ co)) num den
    (q ∘ sym) (v ∘ sym) (fun f => ⟨(hsym f).1, (hsym f).2.1⟩)
    (fun f => by
      rw [← evalParamsVars_eq_aeval6, ← evalParamsVars_eq_aeval6]
      exact ⟨(hsym f).2.2.1, (hsym f).2.2.2⟩)
    (fun f => by
      rw [← evalParamsVars_eq_aeval6, ← evalParamsVars_eq_aeval6, mul_comm]
      exact hunit f)
    (fun h hb h0 => by
      rw [← evalParamsVars_eq_aeval6] at h0 ⊢
      exact hBound h hb h0)
  have hy : Sum.elim (Sum.elim (Sum.elim encode3 c') x) (q ∘ sym) ∘ reassocSumEmbed =
      Sum.elim encode3 (q ∘ Sum.elim co sym) := by
    funext u
    rcases u with k | l | f
    · rfl
    · exact (congrFun hCompEq17 l).symm
    · rfl
  have hw : Sum.elim (Sum.elim cS (v ∘ co)) (v ∘ sym) ∘ reassocSumEmbed =
      Sum.elim (cS ∘ Sum.inl) (v ∘ Sum.elim co sym) := by
    funext u
    rcases u with k | l | f <;> rfl
  intro h hb h0
  have hb' : Bounded2 m (rename (reassocSumEmbed (γ' := γ')) h) :=
    (hB (κ ⊕ (ι ⊕ Ψ)) (((κ ⊕ γ') ⊕ ι) ⊕ Ψ) m m h 0).2.2.2.2.2.2.2.2.2.1 hb _
  have := key _ hb' (by rw [aeval_rename, hy]; exact h0)
  rwa [aeval_rename, hw] at this

private theorem nameCoord_elim_eq (hB : PolynomialBoundProperties) {σ Φ ψ Ψ S : Type} [Fintype σ] [DecidableEq σ]
    [CommRing S]
    {s r r' δ g W D l' : ℕ} {𝓛 : RationalPolynomialData σ r} {c₀ : 𝓛.γ → F} {𝒩 : EncodesPermutation σ s 𝓛.s r r' Φ ψ}
    {x : σ ⊕ Fin r → F}
    {V : Matrix σ (σ ⊕ Fin r) F} {A : Matrix (Fin 𝓛.s) (σ ⊕ Fin r) F}
    {ν : Matrix (Fin r') (σ ⊕ Fin r) F}
    {q : Φ → F} {co : σ ⊕ Fin r → Φ} {sym : Ψ → Φ} {c : 𝓛.γ → S} {v : Φ → S}
    (hConstantCase2 : CoordinateNamingData 𝓛 c₀ 𝒩 δ g W D l' x V A ν q (Sum.elim co sym)) (hCompEq17 : q ∘ co = x)
    (hBound : BoundedVanishingTransfer (transferPolynomialSizeBound (card σ + r) g W D l') (Sum.elim c₀ (q ∘ Sum.elim co sym))
      (Sum.elim c (v ∘ Sum.elim co sym))) (l : σ ⊕ Fin r) : (𝒩.name.x l).elim 0 v = v (co l) := by
  let m := transferPolynomialSizeBound (card σ + r) g W D l'
  have hF : 2 ≤ m := by simp only [m, transferPolynomialSizeBound]; omega
  have mono : ∀ (P : MvPolynomial (𝓛.γ ⊕ ((σ ⊕ Fin r) ⊕ Ψ)) ℤ) (a b : ℕ), a ≤ b → Bounded2 a P →
      Bounded2 b P :=
    fun P a b => (hB _ Empty a b P 0).1
  have hX : ∀ i : 𝓛.γ ⊕ ((σ ⊕ Fin r) ⊕ Ψ), Bounded2 1 (X i : MvPolynomial _ ℤ) :=
      (hB _ Empty 0 0 0 0).2.2.1
  have hx : (𝒩.name.x l).elim 0 q = x l := congrFun (congrArg GaussianRayData.x hConstantCase2.names) l
  have hQCoEqX : q (co l) = x l := congrFun hCompEq17 l
  cases hn : 𝒩.name.x l with
  | none =>
    rw [hn] at hx
    have h0 : aeval (Sum.elim c₀ (q ∘ Sum.elim co sym))
        (X (.inr (.inl l)) : MvPolynomial (𝓛.γ ⊕ _) ℤ) = 0 := by
      rw [aeval_X]
      exact hQCoEqX.trans hx.symm
    have := hBound _ (mono _ 1 m (by omega) (hX _)) h0
    rw [aeval_X] at this
    exact this.symm
  | some φ =>
    rw [hn] at hx
    obtain ⟨p, hp⟩ := hConstantCase2.named (.inl l) φ hn
    subst hp
    let P : MvPolynomial (𝓛.γ ⊕ ((σ ⊕ Fin r) ⊕ Ψ)) ℤ := X (.inr p) - X (.inr (.inl l))
    have hb : Bounded2 m P := by
      let Y : MvPolynomial (𝓛.γ ⊕ ((σ ⊕ Fin r) ⊕ Ψ)) ℤ := X (.inr (.inl l))
      let Z : MvPolynomial (𝓛.γ ⊕ ((σ ⊕ Fin r) ⊕ Ψ)) ℤ := X (.inr p)
      have hneg : Bounded2 1 (-Y) := (hB (𝓛.γ ⊕ ((σ ⊕ Fin r) ⊕ Ψ)) Empty 1 1 Y 0).2.2.2.2.1 (hX _)
      have hZSubYBound : Bounded2 2 (Z + -Y) :=
        (hB (𝓛.γ ⊕ ((σ ⊕ Fin r) ⊕ Ψ)) Empty 1 1 Z (-Y)).2.2.2.2.2.1 (hX _) hneg
      have hP : P = Z + -Y := sub_eq_add_neg _ _
      rw [hP]
      exact mono _ 2 m hF hZSubYBound
    have h0 : aeval (Sum.elim c₀ (q ∘ Sum.elim co sym)) P = 0 := by
      simp only [P, map_sub, aeval_X]
      exact sub_eq_zero.mpr (hx.trans hQCoEqX.symm)
    have := hBound P hb h0
    simp only [P, map_sub, aeval_X] at this
    exact sub_eq_zero.mp this

end TransferCertificateReduction

open TransferCertificateReduction in
theorem model_transfer_of_quotient_vanishing : TransferCertificateReduction := by
  intro hB hIQ hE hC hAuxEstimate hN σ γ' γ Φ ψ Ψ _ _ _ s r r' δ g e W D l' 𝓛 F _ c₀
    𝒩 𝓜 I c' cVar x V A ν q num den co sym hM
    hCompEq17 hConstantCase2 hsym S _ c T Θ v hI hP hT hunit hBound
  have hCoordBound3 := boundedAgreement_of_vanishing_transfer hB hIQ (transferPolynomialSizeBound (card σ + r) g W D l') e c₀ c' x
      (c ∘ cVar) q v co sym num den
    hCompEq17 hsym hunit hBound
  have hu : ∀ φ, IsUnit (v φ) := fun φ =>
    IsUnit.of_mul_eq_one _ ((hM S c T Θ v hI hP.1 hP.2.1 hP.2.2).2.1 φ)
  have hT' : ∀ i, (𝒩.name.map fun o => o.elim 0 v).x (.inl (𝓛.e i)) = T i := fun i =>
    (nameCoord_elim_eq hB hConstantCase2 hCompEq17 hCoordBound3 (.inl (𝓛.e i))).trans (hT i)
  exact ⟨hE hB σ Φ ψ _ S s r r' δ g W D l' 𝓛 𝒩 x V A ν q _ (c ∘ cVar ∘ Sum.inl) T v hConstantCase2 hCoordBound3 hu hT',
    hC hB σ Φ ψ _ S s r r' δ g W D l' 𝓛 𝒩 x V A ν q _ (c ∘ cVar ∘ Sum.inl) v hConstantCase2 hCoordBound3 hu,
    hAuxEstimate hB hN σ Φ ψ _ S s r r' δ g W D l' 𝓛 𝒩 x V A ν q _ (c ∘ cVar ∘ Sum.inl) v hConstantCase2 hCoordBound3 hu⟩

end ArithmeticCore.UniformExplicitBoundsForm.ImportedModel

end
