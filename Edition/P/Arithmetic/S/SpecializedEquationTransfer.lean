/- Reading edition
Uses bounded polynomial vanishing, variable renaming and compatibility of substitution
with differentiation to transfer specialized equations and Jacobian determinant
identities.
-/

module
public import P.Arithmetic.A.AdmissibleNamedPointTransfer

@[expose] public section

noncomputable section
namespace ArithmeticCore.ExtendedVars.PrimeDefects.TransferCertificate
open MvPolynomial ArithmeticCore.V ArithmeticCore.V.Vojta ArithmeticCore.V.FourPointHypotheses ArithmeticCore.One
open ArithmeticCore.V.Main7.SubstMap (subst)
open Fintype (card)

namespace EquationsAndJacobianTransfer

theorem bounded_mono131 (hB : PolynomialBoundProperties) {ι : Type} {g g' : ℕ} {P : MvPolynomial ι ℤ} (h : g ≤ g')
    (hP : Bounded2 g P) : Bounded2 g' P := (hB ι ι g g' P P).1 h hP

theorem bounded_X (hB : PolynomialBoundProperties) {ι : Type} (i : ι) : Bounded2 1 (X i : MvPolynomial ι ℤ) :=
  (hB ι ι 0 0 0 0).2.2.1 i

theorem bounded_zero (hB : PolynomialBoundProperties) {ι : Type} (g : ℕ) : Bounded2 g (0 : MvPolynomial ι ℤ) :=
  (hB ι ι g g 0 0).2.1

theorem bounded_one (hB : PolynomialBoundProperties) {ι : Type} (g : ℕ) : Bounded2 g (1 : MvPolynomial ι ℤ) := by
  simpa using (hB ι ι g g 0 0).2.2.2.1 1 (by simpa using Nat.one_le_two_pow)

theorem bounded_neg2 (hB : PolynomialBoundProperties) {ι : Type} {g : ℕ} {P : MvPolynomial ι ℤ} (hP : Bounded2 g P) :
    Bounded2 g (-P) := (hB ι ι g g P P).2.2.2.2.1 hP

theorem bounded_add2 (hB : PolynomialBoundProperties) {ι : Type} {g : ℕ} {P Q : MvPolynomial ι ℤ} (hP : Bounded2 g P)
    (hQ : Bounded2 g Q) : Bounded2 (g + 1) (P + Q) := (hB ι ι g g P Q).2.2.2.2.2.1 hP hQ

theorem bounded_pderiv (hB : PolynomialBoundProperties) {ι : Type} [DecidableEq ι] {g : ℕ} {P : MvPolynomial ι ℤ}
    (hP : Bounded2 g P) (i : ι) : Bounded2 (2 * g) (pderiv i P) := by
  convert (hB ι ι g g P P).2.2.2.2.2.2.2.2.1 hP i

theorem bounded_rename29 (hB : PolynomialBoundProperties) {ι τ : Type} {g : ℕ} {P : MvPolynomial ι ℤ} (f : ι → τ)
    (hP : Bounded2 g P) : Bounded2 g (rename f P) := (hB ι τ g g P P).2.2.2.2.2.2.2.2.2.1 hP f

theorem bounded_det (hB : PolynomialBoundProperties) {ι τ : Type} [Fintype τ] [DecidableEq τ] {g : ℕ}
    (M : Matrix τ τ (MvPolynomial ι ℤ)) (h : ∀ i j, Bounded2 g (M i j)) :
    Bounded2 (card τ * (g + card τ)) M.det := (hB ι τ g g 0 0).2.2.2.2.2.2.2.2.2.2.2.2.2.1 M h

theorem bounded_coeff_sum_alg_equiv9 (hB : PolynomialBoundProperties) {ι τ : Type} {g : ℕ} (R : MvPolynomial (ι ⊕ τ) ℤ) (hR : Bounded2 g R)
    (a : ι →₀ ℕ) : Bounded2 g ((sumAlgEquiv ℤ ι τ R).coeff a) := (hB ι τ g g 0 0).2.2.2.2.2.2.2.2.2.2.2.2.2.2.1 R hR a

theorem le_transfer_polynomial_size_bound {N g W D l' : ℕ} : g ≤ transferPolynomialSizeBound N g W D l' := by
  unfold transferPolynomialSizeBound liftedSizeBound2
  have : g ≤ (N + 1) * (2 * g + N + 2) := le_trans (by omega) (Nat.le_mul_of_pos_left _ (by omega))
  omega

theorem jacobian_size_le_transfer_size_bound {N g W D l' a : ℕ} (ha : a ≤ N) : a * (2 * g + a) + 2 ≤ transferPolynomialSizeBound N g W D l' := by
  unfold transferPolynomialSizeBound liftedSizeBound2
  have : a * (2 * g + a) ≤ (N + 1) * (2 * g + N + 2) := Nat.mul_le_mul (by omega) (by omega)
  omega

theorem eval_params_vars_eq_aeval2 {γ ι S : Type} [CommRing S] (c : γ → S) (y : ι → S) (P : MvPolynomial (γ ⊕ ι) ℤ) :
    evaluationHom2 c y P = aeval (Sum.elim c y) P := by
  simp [evaluationHom2, aeval_def, algebraMap_int_eq]

theorem aeval_rename_sum_map_eq_eval_params_vars {γ ι Ξ S : Type} [CommRing S] (pt : ι → Ξ) (a : γ → S) (b : Ξ → S)
    (P : MvPolynomial (γ ⊕ ι) ℤ) : aeval (Sum.elim a b) (rename (Sum.map id pt) P) = evaluationHom2 a (b ∘ pt) P := by
  have h : Sum.elim a b ∘ Sum.map id pt = Sum.elim a (b ∘ pt) := by
    funext k
    cases k <;> rfl
  rw [aeval_rename, eval_params_vars_eq_aeval2, h]

theorem transfer {γ Ξ ι K S : Type} [CommRing K] [CommRing S] (hB : PolynomialBoundProperties) {G : ℕ}
    {c₀ : γ → K} {q : Ξ → K} {c : γ → S} {v : Ξ → S} (hI : BoundedVanishingTransfer G (Sum.elim c₀ q) (Sum.elim c v))
    (pt : ι → Ξ) (P : MvPolynomial (γ ⊕ ι) ℤ) (hP : Bounded2 G P) (h0 : evaluationHom2 c₀ (q ∘ pt) P = 0) :
    evaluationHom2 c (v ∘ pt) P = 0 := by
  rw [← aeval_rename_sum_map_eq_eval_params_vars]
  exact hI _ (bounded_rename29 hB _ hP) (by rw [aeval_rename_sum_map_eq_eval_params_vars]; exact h0)

theorem eval_params_vars_eq_of_vanishing_transfer {γ Ξ ι K S : Type} [CommRing K] [CommRing S] (hB : PolynomialBoundProperties) {G B : ℕ}
    {c₀ : γ → K} {q : Ξ → K} {c : γ → S} {v : Ξ → S} (hI : BoundedVanishingTransfer G (Sum.elim c₀ q) (Sum.elim c v))
    (pt : ι → Ξ) (P : MvPolynomial (γ ⊕ ι) ℤ) (hP : Bounded2 B P) (hBG : B + 2 ≤ G) (p : Ξ)
    (hp : q p = evaluationHom2 c₀ (q ∘ pt) P) : evaluationHom2 c (v ∘ pt) P = v p := by
  have hb : Bounded2 (B + 1) (rename (Sum.map id pt) P) :=
    bounded_rename29 hB _ (bounded_mono131 hB (by omega) hP)
  have hX : Bounded2 (B + 1) (-X (Sum.inr p) : MvPolynomial (γ ⊕ Ξ) ℤ) :=
    bounded_neg2 hB (bounded_mono131 hB (by omega) (bounded_X hB _))
  have h := hI _ (bounded_mono131 hB hBG (bounded_add2 hB hb hX)) (by
    rw [map_add, map_neg, aeval_rename_sum_map_eq_eval_params_vars, aeval_X, Sum.elim_inr, ← hp, add_neg_cancel])
  rw [map_add, map_neg, aeval_rename_sum_map_eq_eval_params_vars, aeval_X, Sum.elim_inr, add_neg_eq_zero] at h
  exact h

theorem subst_eq_map_sum_alg_equiv_swap {γ τ S : Type} [CommRing S] (c : γ → S) (P : MvPolynomial (γ ⊕ τ) ℤ) :
    subst c P = map (aeval c).toRingHom (sumAlgEquiv ℤ τ γ (rename Sum.swap P)) := by
  induction P using MvPolynomial.induction_on with
  | C a => simp [subst]
  | add p q hp hq => simp only [subst, map_add] at *; rw [hp, hq]
  | mul_X p k hp =>
    simp only [subst, map_mul] at *
    rw [hp]
    rcases k with a | b <;> simp [sumAlgEquiv_X_inl, sumAlgEquiv_X_inr]

theorem coeff_subst_eq_aeval_coeff2 {γ τ S : Type} [CommRing S] (c : γ → S) (P : MvPolynomial (γ ⊕ τ) ℤ) (m : τ →₀ ℕ) :
    (subst c P).coeff m = aeval c ((sumAlgEquiv ℤ τ γ (rename Sum.swap P)).coeff m) := by
  rw [subst_eq_map_sum_alg_equiv_swap, coeff_map]
  rfl

theorem eval_subst_eq_eval_params_vars2 {γ τ S : Type} [CommRing S] (c : γ → S) (y : τ → S) (P : MvPolynomial (γ ⊕ τ) ℤ) :
    eval y (subst c P) = evaluationHom2 c y P := by
  rw [eval_params_vars_eq_aeval2]
  induction P using MvPolynomial.induction_on with
  | C a => simp [subst]
  | add p q hp hq => simp only [subst, map_add] at *; rw [hp, hq]
  | mul_X p k hp =>
    simp only [subst, map_mul] at *
    rw [hp]
    rcases k with a | b <;> simp

theorem pderiv_subst {γ τ S : Type} [CommRing S] [DecidableEq γ] [DecidableEq τ] (c : γ → S) (j : τ)
    (P : MvPolynomial (γ ⊕ τ) ℤ) : pderiv j (subst c P) = subst c (pderiv (Sum.inr j) P) := by
  induction P using MvPolynomial.induction_on with
  | C a => simp [subst]
  | add p q hp hq => simp only [subst, map_add] at *; rw [hp, hq]
  | mul_X p k hp =>
    simp only [subst, map_mul, pderiv_mul, map_add] at *
    rw [hp]
    rcases k with a | b
    · simp [pderiv_X]
    · by_cases hb : b = j
      · subst hb; simp [pderiv_X]
      · simp [pderiv_X, hb]

theorem eval_dependent_jacobian_det_subst2 {γ σ S : Type} [CommRing S] [DecidableEq γ] [DecidableEq σ] {r : ℕ} (c : γ → S)
    (ρ : Fin r → MvPolynomial (γ ⊕ σ ⊕ Fin r) ℤ) (y : σ ⊕ Fin r → S) :
    eval y (jacobian5 fun i => subst c (ρ i)) =
      evaluationHom2 c y (Matrix.of fun i j => pderiv (Sum.inr (Sum.inr j)) (ρ i)).det := by
  have h : (jacobian5 fun i => subst c (ρ i)) =
      subst c (Matrix.of fun i j => pderiv (Sum.inr (Sum.inr j)) (ρ i)).det := by
    rw [jacobian5, show subst c (Matrix.of fun i j => pderiv (Sum.inr (Sum.inr j)) (ρ i)).det =
      (aeval (Sum.elim (fun k => C (c k)) X) : MvPolynomial (γ ⊕ σ ⊕ Fin r) ℤ →ₐ[ℤ] MvPolynomial (σ ⊕ Fin r) S).toRingHom
        (Matrix.of fun i j => pderiv (Sum.inr (Sum.inr j)) (ρ i)).det from rfl, RingHom.map_det]
    congr 1
    funext i j
    simp only [Matrix.of_apply, RingHom.mapMatrix_apply, Matrix.map_apply]
    exact pderiv_subst c (Sum.inr j) (ρ i)
  rw [h, eval_subst_eq_eval_params_vars2]

theorem eval_params_vars_det_with_identity_rows {γ σ S : Type} [CommRing S] [Fintype σ] [DecidableEq σ] [DecidableEq γ] (E : Finset σ)
    (R : σ → MvPolynomial (γ ⊕ σ) ℤ) (c : γ → S) (y : σ → S) :
    evaluationHom2 c y (Matrix.of fun i j => if i ∈ E then (if i = j then 1 else 0) else pderiv (Sum.inr j) (R i)).det =
      (Matrix.of fun i j => if i ∈ E then (if i = j then 1 else 0) else evaluationHom2 c y (pderiv (Sum.inr j) (R i))).det := by
  rw [RingHom.map_det]
  congr 1
  ext i j
  simp only [Matrix.of_apply, RingHom.mapMatrix_apply, Matrix.map_apply]
  split_ifs <;> simp

theorem nonempty_pairIndex_of_binary {σ Φ ψ Ξ : Type} [Fintype σ] [DecidableEq σ] {s r r' δ g W D l' : ℕ} {𝓛 : RationalPolynomialData σ r}
    {𝒩 : EncodesPermutation σ s 𝓛.s r r' Φ ψ} {x : σ ⊕ Fin r → ℚ} {V : Matrix σ (σ ⊕ Fin r) ℚ}
    {A : Matrix (Fin 𝓛.s) (σ ⊕ Fin r) ℚ} {ν : Matrix (Fin r') (σ ⊕ Fin r) ℚ} {q : Φ → ℚ} {nm : Ξ → Φ}
    (h : CoordinateTransferData 𝓛 𝒩 δ g W D l' x V A ν q nm) (l : σ ⊕ Fin r) : ∃ p, 𝒩.name.x l = some (nm p) := by
  have hl : (𝒩.name.x l).elim 0 q = x l := congrFun (congrArg GaussianRayData.x h.names) l
  cases hn : 𝒩.name.x l with
  | none =>
    rw [hn] at hl
    exact absurd hl.symm (h.point.ne_zero l)
  | some φ =>
    obtain ⟨p, rfl⟩ := h.named (.inl l) φ hn
    exact ⟨p, rfl⟩

end EquationsAndJacobianTransfer

open EquationsAndJacobianTransfer in
theorem specialized_equation_transfer : EquationsAndJacobianTransfer := by
  intro hB σ Φ ψ Ξ S _ _ _ s r r' δ g W D l' 𝓛 𝒩 x V A ν q nm c T v h hI hSub hT z
  classical
  choose pt hPoint4 using nonempty_pairIndex_of_binary h
  have hx : x = (q ∘ nm) ∘ pt := funext fun l => by
    have hl : (𝒩.name.x l).elim 0 q = x l := congrFun (congrArg GaussianRayData.x h.names) l
    rw [hPoint4 l] at hl
    exact hl.symm
  have hz : z.x = (v ∘ nm) ∘ pt := funext fun l => by
    show (𝒩.name.x l).elim 0 v = _
    rw [hPoint4 l]
    rfl
  have hG : g ≤ transferPolynomialSizeBound (card σ + r) g W D l' := le_transfer_polynomial_size_bound
  refine ⟨fun l => ?_, hT, fun i => ⟨?_, ?_⟩, ?_, fun i hi => ?_, ?_⟩
  · rw [hz]
    exact hSub _
  · rw [hz]
    exact transfer hB hI pt _ (bounded_mono131 hB hG (h.size.2.2 i)) (by rw [← hx]; exact h.point.zero i)
  · apply Finset.sup_le
    intro m hm
    by_contra hlt
    have e₀ := coeff_subst_eq_aeval_coeff2 𝓛.c (𝓛.ρ i) m
    have e₁ := coeff_subst_eq_aeval_coeff2 c (𝓛.ρ i) m
    have h0 : aeval 𝓛.c ((sumAlgEquiv ℤ (σ ⊕ Fin r) 𝓛.γ (rename Sum.swap (𝓛.ρ i))).coeff m) = 0 := by
      rw [← e₀]
      by_contra hNonzero
      exact hlt (le_trans (le_totalDegree (mem_support_iff.2 hNonzero)) (h.degree i))
    have hQ := bounded_coeff_sum_alg_equiv9 hB _ (bounded_rename29 hB Sum.swap (h.size.2.2 i)) m
    have h1 := hI (rename Sum.inl _) (bounded_mono131 hB hG (bounded_rename29 hB Sum.inl hQ))
      (by rw [aeval_rename, Sum.elim_comp_inl]; exact h0)
    rw [aeval_rename, Sum.elim_comp_inl, ← e₁] at h1
    exact mem_support_iff.1 hm h1
  · obtain ⟨p, hp⟩ := h.jacobian
    have hJacobian := bounded_det hB (Matrix.of fun i j => pderiv (Sum.inr (Sum.inr j)) (𝓛.ρ i))
      (fun i _ => bounded_pderiv hB (h.size.2.2 i) _)
    rw [Fintype.card_fin] at hJacobian
    rw [eval_dependent_jacobian_det_subst2, hz, eval_params_vars_eq_of_vanishing_transfer hB hI pt _ hJacobian (jacobian_size_le_transfer_size_bound (by omega)) p
      (by rw [← hx, ← eval_dependent_jacobian_det_subst2, ← coe_aeval_eq_eval]; exact hp)]
    exact hSub _
  · have h0 : eval (x ∘ Sum.inl) (subst 𝓛.c (𝓛.R i)) = 0 := by
      have h0 := h.point.etale.1 i hi
      rw [aeval_def, Subsingleton.elim (algebraMap ℚ ℚ) (RingHom.id ℚ)] at h0
      exact h0
    rw [eval_subst_eq_eval_params_vars2, hx] at h0
    rw [hz]
    exact transfer hB hI (pt ∘ Sum.inl) _ (bounded_mono131 hB hG (h.size.2.1 i)) h0
  · obtain ⟨p, hp⟩ := h.etale
    have hE := bounded_det hB (g := 2 * g) (Matrix.of fun i j => if i ∈ Finset.univ.map 𝓛.e then
        (if i = j then (1 : MvPolynomial (𝓛.γ ⊕ σ) ℤ) else 0) else pderiv (Sum.inr j) (𝓛.R i))
      (fun i j => by
        simp only [Matrix.of_apply]
        split_ifs
        · exact bounded_one hB _
        · exact bounded_zero hB _
        · exact bounded_pderiv hB (h.size.2.1 i) _)
    rw [hx] at hp
    have e := eval_params_vars_eq_of_vanishing_transfer hB hI (pt ∘ Sum.inl) _ hE (jacobian_size_le_transfer_size_bound (by omega)) p
      (by rw [eval_params_vars_det_with_identity_rows]; exact hp)
    rw [hz, ← eval_params_vars_det_with_identity_rows]
    exact (congrArg IsUnit e).mpr (hSub (nm p))

end ArithmeticCore.ExtendedVars.PrimeDefects.TransferCertificate
