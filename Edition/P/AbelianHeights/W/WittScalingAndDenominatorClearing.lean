/- Reading edition
Shows how weighted rescaling acts on weighted homogeneous polynomials and Witt vector
evaluations, and clears atlas denominators by homogenizing in designated variables up to a
unit factor.
-/

module
public import P.AbelianHeights.A.AtlasCoordinatesAndStageEquations

@[expose] public section

noncomputable section

namespace ArithmeticCore.AbelianHeights2.DenominatorClearing5

open MvPolynomial AuxiliaryTheory AuxiliaryTheory.CoordinateModels.WittPolynomials AtlasAssembly

section ImportedGeneralCase

theorem aeval_weight_scaling_of_homogeneous {σ R A : Type*} [CommSemiring R] [CommSemiring A] [Algebra R A]
    {ω : σ → ℕ} {m : ℕ} {Q : MvPolynomial σ R} (hQ : Q.IsWeightedHomogeneous ω m) (c : A)
    (z : σ → A) : aeval (fun v => c ^ ω v * z v) Q = c ^ m * aeval z Q := by
  classical
  conv_lhs => rw [Q.as_sum]
  conv_rhs => rw [Q.as_sum]
  rw [map_sum, map_sum, Finset.mul_sum]
  refine Finset.sum_congr rfl fun d hd => ?_
  have hw : Finsupp.weight ω d = m := hQ (mem_support_iff.mp hd)
  rw [aeval_monomial, aeval_monomial, ← hw, Finsupp.weight_apply]
  simp only [Finsupp.prod, Finsupp.sum, mul_pow, Finset.prod_mul_distrib, ← pow_mul,
    Finset.prod_pow_eq_pow_sum, smul_eq_mul]
  rw [show (∑ i ∈ d.support, ω i * d i) = ∑ i ∈ d.support, d i * ω i from
    Finset.sum_congr rfl fun i _ => Nat.mul_comm _ _]
  ring

theorem teichmuller_mul_coeff_one {p : ℕ} [Fact p.Prime] {k : Type*} [CommRing k]
    [CharP k p] (a : k) (y : WittVector p k) :
    (WittVector.teichmuller p a * y).coeff 1 = a ^ p * y.coeff 1 := by
  obtain ⟨F, hF⟩ := WittVector.nth_mul_coeff p k 0
  have key : ∀ z : WittVector p k, (WittVector.teichmuller p a * z).coeff 1 =
      z.coeff 1 * a ^ p + F (WittVector.truncateFun 1 (WittVector.teichmuller p a))
        (WittVector.truncateFun 1 z) := by
    intro z
    have := hF (WittVector.teichmuller p a) z
    simp only [zero_add, pow_one, WittVector.teichmuller_coeff_zero,
      WittVector.teichmuller_coeff_pos p a 1 one_pos, zero_mul] at this
    exact this
  have hTruncTeich : WittVector.truncateFun 1 y =
      WittVector.truncateFun 1 (WittVector.teichmuller p (y.coeff 0)) := by
    ext i
    fin_cases i
    simp [WittVector.coeff_truncateFun, WittVector.teichmuller_coeff_zero]
  have h0 := key (WittVector.teichmuller p (y.coeff 0))
  rw [← map_mul, WittVector.teichmuller_coeff_pos p _ 1 one_pos,
    WittVector.teichmuller_coeff_pos p _ 1 one_pos, zero_mul, zero_add] at h0
  rw [key y, hTruncTeich, ← h0, add_zero, mul_comm]

theorem map_remainder_coeff2 {R R' : Type*} [CommRing R] [CommRing R'] (f : R →+* R')
    {c : Polynomial R} (hc : c.Monic) (d : ℕ) (h : Polynomial R) :
    f (resultantDet c d h) = resultantDet (c.map f) d (h.map f) := by
  unfold resultantDet quotientMulMatrix remCoeffs
  rw [RingHom.map_det]
  congr 1
  ext i j
  simp only [RingHom.mapMatrix_apply, Matrix.map_apply, Matrix.of_apply]
  rw [← Polynomial.coeff_map, Polynomial.map_modByMonic f hc]
  simp

theorem multiset_eq_of_injective_roots {R : Type*} [CommRing R] [IsDomain R] {d : ℕ}
    (a b : Fin d → R) (hb : Function.Injective b)
    (hRoots18 : ∀ σ, (∏ τ, (Polynomial.X - Polynomial.C (a τ))).eval (b σ) = 0) :
    Multiset.map a Finset.univ.val = Multiset.map b Finset.univ.val := by
  classical
  have hq : (∏ τ, (Polynomial.X - Polynomial.C (a τ))) =
      ((Finset.univ.val.map a).map fun r => Polynomial.X - Polynomial.C r).prod := by
    rw [Finset.prod_eq_multiset_prod, Multiset.map_map]; rfl
  have hroots : (∏ τ, (Polynomial.X - Polynomial.C (a τ))).roots = Finset.univ.val.map a := by
    rw [hq, Polynomial.roots_multiset_prod_X_sub_C]
  have hProdNe : (∏ τ, (Polynomial.X - Polynomial.C (a τ))) ≠ 0 :=
    (Polynomial.monic_prod_of_monic _ _ fun τ _ => Polynomial.monic_X_sub_C (a τ)).ne_zero
  have hle : Finset.univ.val.map b ≤ Finset.univ.val.map a := by
    rw [← hroots]
    refine (Multiset.le_iff_subset (Multiset.Nodup.map hb Finset.univ.nodup)).2 ?_
    intro r hr
    obtain ⟨σ, -, rfl⟩ := Multiset.mem_map.1 hr
    exact (Polynomial.mem_roots hProdNe).2 (hRoots18 σ)
  exact (Multiset.eq_of_le_of_card_le hle (by simp)).symm

end ImportedGeneralCase

section Lemmas7

variable {ι : Type} (T : ι → Prop) [DecidablePred T]

theorem tDegree_add (a b : ι →₀ ℕ) :
    markedDegree T (a + b) = markedDegree T a + markedDegree T b := by
  unfold markedDegree
  exact Finsupp.sum_add_index' (fun _ => by simp) (fun i _ _ => by split_ifs <;> simp)

theorem tDegree_single_of_not_mem {n : ι} (hn : ¬ T n) (k : ℕ) :
    markedDegree T (Finsupp.single n k) = 0 := by
  unfold markedDegree
  rw [Finsupp.sum_single_index (by simp)]
  simp [hn]

theorem homogenize_support_tDegree_eq (T' : ι → Prop) [DecidablePred T'] {n : ι}
    (hn : ¬ T' n) (D : ℕ) (E : MvPolynomial ι ℤ) {m' : ι →₀ ℕ}
    (hm' : m' ∈ (homogenizeTo T n D E).support) :
    ∃ m ∈ E.support, markedDegree T' m' = markedDegree T' m := by
  classical
  unfold homogenizeTo at hm'
  obtain ⟨m, hm, hmSupp⟩ := Finset.mem_biUnion.1 (MvPolynomial.support_sum hm')
  have h := MvPolynomial.support_monomial_subset hmSupp
  rw [Finset.mem_singleton] at h
  exact ⟨m, hm, by rw [h, tDegree_add, tDegree_single_of_not_mem T' hn, add_zero]⟩

theorem aeval_homogenize3 (n : ι) {A : Type*} [CommRing A] (x : ι → A)
    (hx : IsUnit (x n)) (D : ℕ) (E : MvPolynomial ι ℤ)
    (hD : ∀ m ∈ E.support, markedDegree T m ≤ D) :
    aeval x (homogenizeTo T n D E) =
      x n ^ D * aeval (fun i => if T i then x i * Ring.inverse (x n) else x i) E := by
  classical
  set v := Ring.inverse (x n)
  have hInvCancel : x n * v = 1 := Ring.mul_inverse_cancel _ hx
  have hy : (fun i => if T i then x i * v else x i) = fun i => x i * (if T i then v else 1) := by
    funext i; split_ifs <;> simp
  rw [hy]
  conv_rhs => rw [E.as_sum]
  simp only [homogenizeTo, map_sum, aeval_monomial, Finset.mul_sum]
  refine Finset.sum_congr rfl fun m hm => ?_
  have hpd := hD m hm
  rw [Finsupp.prod_add_index' (by simp) (fun _ _ _ => pow_add _ _ _),
    Finsupp.prod_single_index (by simp)]
  have hProdEq : (m.prod fun i k => (x i * (if T i then v else 1)) ^ k) =
      (m.prod fun i k => x i ^ k) * v ^ markedDegree T m := by
    simp only [Finsupp.prod, mul_pow, Finset.prod_mul_distrib, markedDegree, Finsupp.sum]
    congr 1
    rw [← Finset.prod_pow_eq_pow_sum]
    refine Finset.prod_congr rfl fun i _ => ?_
    split_ifs <;> simp
  rw [hProdEq]
  have hD' : x n ^ D * v ^ markedDegree T m = x n ^ (D - markedDegree T m) := by
    conv_lhs => rw [← Nat.sub_add_cancel hpd, pow_add]
    rw [mul_assoc, ← mul_pow, hInvCancel, one_pow, mul_one]
  rw [← hD']
  ring

end Lemmas7

section PrimeDefects

variable {𝒞 : Cone} {d₀ d' : ℕ} {p : ℕ} [Fact p.Prime] {S : Type} [CommRing S]

theorem den_not_labelled :
    (¬ isCopyCoord (𝒞 := 𝒞) (d₀ := d₀) (d' := d') true (den false)) ∧
    (¬ isCopyCoord (𝒞 := 𝒞) (d₀ := d₀) (d' := d') true (den true)) ∧
    (¬ isCopyCoord (𝒞 := 𝒞) (d₀ := d₀) (d' := d') true sharedDen) ∧
    (¬ isCopyCoord (𝒞 := 𝒞) (d₀ := d₀) (d' := d') false (den false)) ∧
    (¬ isCopyCoord (𝒞 := 𝒞) (d₀ := d₀) (d' := d') false (den true)) ∧
    (¬ isCopyCoord (𝒞 := 𝒞) (d₀ := d₀) (d' := d') false sharedDen) ∧
    (¬ isTransitionCoord (𝒞 := 𝒞) (d₀ := d₀) (d' := d') (den false)) ∧
    (¬ isTransitionCoord (𝒞 := 𝒞) (d₀ := d₀) (d' := d') (den true)) ∧
    (¬ isTransitionCoord (𝒞 := 𝒞) (d₀ := d₀) (d' := d') sharedDen) := by
  simp [isCopyCoord, isTransitionCoord, den, sharedDen]

theorem labels_pairwise_disjoint (t : AtlasAssembly 𝒞 d₀ d') :
    (isCopyCoord true t → ¬ isCopyCoord false t) ∧ (isCopyCoord true t → ¬ isTransitionCoord t) ∧
    (isCopyCoord false t → ¬ isTransitionCoord t) := by
  rcases t with ⟨c, _ | _⟩ | ((_ | _) | _) <;> simp [isCopyCoord, isTransitionCoord]

theorem nested_inverse_eq_scaledPoint (x : CoordinateFamily p (AtlasAssembly 𝒞 d₀ d') S) (t : AtlasAssembly 𝒞 d₀ d') :
    ((if isTransitionCoord t then
        (if isCopyCoord false t then
          (if isCopyCoord true t then x t * Ring.inverse (x (den true)) else x t) *
            Ring.inverse (x (den false))
          else (if isCopyCoord true t then x t * Ring.inverse (x (den true)) else x t)) *
            Ring.inverse (x sharedDen)
      else
        (if isCopyCoord false t then
          (if isCopyCoord true t then x t * Ring.inverse (x (den true)) else x t) *
            Ring.inverse (x (den false))
          else (if isCopyCoord true t then x t * Ring.inverse (x (den true)) else x t))) =
      dehomogenizedPoint x t) ∧
    ((if isCopyCoord true t then
        (if isCopyCoord false t then
          (if isTransitionCoord t then x t * Ring.inverse (x sharedDen) else x t) *
            Ring.inverse (x (den false))
          else (if isTransitionCoord t then x t * Ring.inverse (x sharedDen) else x t)) *
            Ring.inverse (x (den true))
      else
        (if isCopyCoord false t then
          (if isTransitionCoord t then x t * Ring.inverse (x sharedDen) else x t) *
            Ring.inverse (x (den false))
          else (if isTransitionCoord t then x t * Ring.inverse (x sharedDen) else x t))) =
      dehomogenizedPoint x t) := by
  obtain ⟨h12, h13, h23⟩ := labels_pairwise_disjoint t
  unfold dehomogenizedPoint
  by_cases h1 : isCopyCoord true t
  · simp [h1, h12 h1, h13 h1]
  · by_cases h2 : isCopyCoord false t
    · simp [h1, h2, h23 h2]
    · by_cases h3 : isTransitionCoord t <;> simp [h1, h2, h3]

theorem evalScaled_eq_aeval (x : CoordinateFamily p (AtlasAssembly 𝒞 d₀ d') S) (E : CoordPoly 𝒞 d₀ d') :
    evalAtPoint3 x E = aeval (dehomogenizedPoint x) E := by
  simp [evalAtPoint3, aeval_def, algebraMap_int_eq]

theorem exists_unit_mul_eval (x : CoordinateFamily p (AtlasAssembly 𝒞 d₀ d') S) (h₁ : IsUnit (x (den true)))
    (h₂ : IsUnit (x (den false))) (h₃ : IsUnit (x sharedDen)) (E : CoordPoly 𝒞 d₀ d') :
    ∃ u : WittVector p S, IsUnit u ∧ aeval x (homogenizeAll E) = u * evalAtPoint3 x E := by
  obtain ⟨denNotLabel, -, hDenFirst, -, -, hDenSecond, -, -, -⟩ := den_not_labelled (𝒞 := 𝒞) (d₀ := d₀) (d' := d')
  have hI : ∀ {T : AtlasAssembly 𝒞 d₀ d' → Prop} [DecidablePred T] (n : AtlasAssembly 𝒞 d₀ d')
      (F : CoordPoly 𝒞 d₀ d'), homogenize14 T n F = homogenizeTo T n (F.support.sup (markedDegree T)) F :=
    fun _ _ => rfl
  unfold homogenizeAll
  rw [hI, aeval_homogenize3 _ _ _ h₁ _ _ (fun m hm => Finset.le_sup hm), hI,
    aeval_homogenize3 _ _ _ (by simpa [denNotLabel] using h₂) _ _ (fun m hm => Finset.le_sup hm), hI,
    aeval_homogenize3 _ _ _ (by simpa [hDenFirst, hDenSecond] using h₃) _ _ (fun m hm => Finset.le_sup hm)]
  simp only [denNotLabel, hDenFirst, hDenSecond, ↓reduceIte]
  rw [← mul_assoc, ← mul_assoc, evalScaled_eq_aeval]
  refine ⟨_, ((h₁.pow _).mul (h₂.pow _)).mul (h₃.pow _), congrArg (fun w => _ * w)
    (congrArg (fun f => aeval f E) (funext fun t => ?_))⟩
  simpa [denNotLabel, hDenFirst, hDenSecond] using (nested_inverse_eq_scaledPoint x t).1

theorem exists_common_unit_clearDenoms_pair (x : CoordinateFamily p (AtlasAssembly 𝒞 d₀ d') S) (h₁ : IsUnit (x (den true)))
    (h₂ : IsUnit (x (den false))) (h₃ : IsUnit (x sharedDen)) (E E' : CoordPoly 𝒞 d₀ d') :
    ∃ u : WittVector p S, IsUnit u ∧ aeval x (homogenizeJointly E E') = u * evalAtPoint3 x E ∧
      aeval x (homogenizeJointly E' E) = u * evalAtPoint3 x E' := by
  obtain ⟨-, -, -, -, hDiffMemSpan, -, hBaseSevenDom, hBaseEightDom, -⟩ := den_not_labelled (𝒞 := 𝒞) (d₀ := d₀) (d' := d')
  have key : ∀ (F F' : CoordPoly 𝒞 d₀ d'), aeval x (homogenizeJointly F F') =
      x sharedDen ^ max (maxMarkedDegree isTransitionCoord F) (maxMarkedDegree isTransitionCoord F') *
      (x (den false) ^ max (maxMarkedDegree (isCopyCoord false) F)
          (maxMarkedDegree (isCopyCoord false) F') *
        (x (den true) ^ max (maxMarkedDegree (isCopyCoord true) F)
          (maxMarkedDegree (isCopyCoord true) F') * evalAtPoint3 x F)) := by
    intro F F'
    unfold homogenizeJointly
    have h1 : ∀ m ∈ F.support, markedDegree (isCopyCoord true) m ≤
        max (maxMarkedDegree (isCopyCoord true) F) (maxMarkedDegree (isCopyCoord true) F') :=
      fun m hm => le_max_of_le_left (Finset.le_sup hm)
    have h2 : ∀ m ∈ (homogenizeTo (isCopyCoord true) (den true)
        (max (maxMarkedDegree (isCopyCoord true) F) (maxMarkedDegree (isCopyCoord true) F'))
          F).support, markedDegree (isCopyCoord false) m ≤
        max (maxMarkedDegree (isCopyCoord false) F)
          (maxMarkedDegree (isCopyCoord false) F') := by
      intro m hm
      obtain ⟨m₀, hm₀, he⟩ := homogenize_support_tDegree_eq _ _ hDiffMemSpan _ _ hm
      rw [he]
      exact le_max_of_le_left (Finset.le_sup hm₀)
    have h3 : ∀ m ∈ (homogenizeTo (isCopyCoord false) (den false)
        (max (maxMarkedDegree (isCopyCoord false) F) (maxMarkedDegree (isCopyCoord false) F'))
        (homogenizeTo (isCopyCoord true) (den true)
          (max (maxMarkedDegree (isCopyCoord true) F) (maxMarkedDegree (isCopyCoord true) F'))
            F)).support, markedDegree isTransitionCoord m ≤
        max (maxMarkedDegree isTransitionCoord F) (maxMarkedDegree isTransitionCoord F') := by
      intro m hm
      obtain ⟨m₁, hm₁, he⟩ := homogenize_support_tDegree_eq _ _ hBaseSevenDom _ _ hm
      obtain ⟨m₀, hm₀, hM0Spec⟩ := homogenize_support_tDegree_eq _ _ hBaseEightDom _ _ hm₁
      rw [he, hM0Spec]
      exact le_max_of_le_left (Finset.le_sup hm₀)
    rw [aeval_homogenize3 _ _ _ h₃ _ _ h3, aeval_homogenize3 _ _ _ (by simpa [hBaseSevenDom] using h₂) _ _ h2,
      aeval_homogenize3 _ _ _ (by simpa [hBaseEightDom, hDiffMemSpan] using h₁) _ _ h1, evalScaled_eq_aeval]
    simp only [hDiffMemSpan, hBaseSevenDom, hBaseEightDom, ↓reduceIte]
    exact congrArg (fun w => _ * (_ * (_ * w)))
      (congrArg (fun f => aeval f F) (funext fun t => by
        simpa [hDiffMemSpan, hBaseSevenDom, hBaseEightDom] using (nested_inverse_eq_scaledPoint x t).2))
  refine ⟨x sharedDen ^ max (maxMarkedDegree isTransitionCoord E) (maxMarkedDegree isTransitionCoord E') *
      (x (den false) ^ max (maxMarkedDegree (isCopyCoord false) E)
        (maxMarkedDegree (isCopyCoord false) E') *
      x (den true) ^ max (maxMarkedDegree (isCopyCoord true) E)
        (maxMarkedDegree (isCopyCoord true) E')),
    (h₃.pow _).mul ((h₂.pow _).mul (h₁.pow _)), ?_, ?_⟩
  · rw [key]; ring
  · rw [key, max_comm (maxMarkedDegree isTransitionCoord E'),
      max_comm (maxMarkedDegree (isCopyCoord false) E'),
      max_comm (maxMarkedDegree (isCopyCoord true) E')]
    ring

theorem defining_polynomial_monic (c : Bool) : (extMinpoly (𝒞 := 𝒞) (d₀ := d₀) (d' := d') c).Monic := by
  unfold extMinpoly
  exact Polynomial.monic_X_pow_add (Polynomial.degree_sum_fin_lt _)

def wittPolynomialEval (x : CoordinateFamily p (AtlasAssembly 𝒞 d₀ d') S) (ρ : WittVector p S) :
    Polynomial (CoordPoly 𝒞 d₀ d') →+* WittVector p S :=
  (Polynomial.evalRingHom ρ).comp (Polynomial.mapRingHom (evalAtPoint3 x))

theorem evalPoly_eq_zero_of_remainder_coeffs (x : CoordinateFamily p (AtlasAssembly 𝒞 d₀ d') S) (c : Bool)
    (h : Polynomial (CoordPoly 𝒞 d₀ d')) (ρ : WittVector p S)
    (hh : ∀ k, evalAtPoint3 x (reducedCoords2 c h k) = 0)
    (hρ : ((extMinpoly c).map (evalAtPoint3 x)).eval ρ = 0) : wittPolynomialEval x ρ h = 0 := by
  have hm := defining_polynomial_monic (𝒞 := 𝒞) (d₀ := d₀) (d' := d') c
  have hExtMinpolyDeg : (extMinpoly (𝒞 := 𝒞) (d₀ := d₀) (d' := d') c).degree = d' := by
    unfold extMinpoly
    rw [Polynomial.degree_add_eq_left_of_degree_lt, Polynomial.degree_X_pow]
    rw [Polynomial.degree_X_pow]
    exact Polynomial.degree_sum_fin_lt _
  have hModMapZero : (h %ₘ extMinpoly c).map (evalAtPoint3 x) = 0 := by
    refine Polynomial.ext fun i => ?_
    rw [Polynomial.coeff_map, Polynomial.coeff_zero]
    by_cases hi : i < d'
    · exact hh ⟨i, hi⟩
    · rw [Polynomial.coeff_eq_zero_of_degree_lt, map_zero]
      calc _ < _ := Polynomial.degree_modByMonic_lt h hm
        _ = d' := hExtMinpolyDeg
        _ ≤ i := by exact_mod_cast not_lt.1 hi
  have hsplit := Polynomial.modByMonic_add_div h (extMinpoly (𝒞 := 𝒞) (d₀ := d₀) (d' := d') c)
  simp only [wittPolynomialEval, RingHom.comp_apply, Polynomial.coe_mapRingHom, Polynomial.coe_evalRingHom]
  rw [← hsplit, Polynomial.map_add, Polynomial.map_mul, hModMapZero, Polynomial.eval_add,
    Polynomial.eval_mul, hρ]
  simp

end PrimeDefects

section Sections

variable {𝒞 : Cone} {p : ℕ} [Fact p.Prime] {g e b : ℕ} {P : 𝒞.Φ → CoordPolynomial (PrimeCoordinates.PrimeFieldClosure p) 𝒞.depth}

theorem aeval_weight_scaling_W {A : Type*} [CommRing A] (μ : A) (y : 𝒞.θ ⊕ 𝒞.η → A) (f : 𝒞.Φ) :
    aeval (fun l => μ ^ 𝒞.lossWeight l * y l) (𝒞.W f) = μ ^ 𝒞.k₁ * aeval y (𝒞.W f) :=
  aeval_weight_scaling_of_homogeneous (𝒞.weightedHomogeneous f) μ y

theorem ev_teichmuller_scaling (hP : 𝒞.IsAdmissibleForms p g e b P) (f : 𝒞.Φ) {S : Type}
    [CommRing S] [CharP S p] [Algebra (PrimeCoordinates.PrimeFieldClosure p) S] (u : S) (z : CoordinateFamily p (𝒞.θ ⊕ 𝒞.η) S) :
    ev (PrimeCoordinates.PrimeFieldClosure p) 𝒞.depth (fun l => WittVector.teichmuller p u ^ 𝒞.lossWeight l * z l) (P f) =
      u ^ (p * e + b) * ev (PrimeCoordinates.PrimeFieldClosure p) 𝒞.depth z (P f) := by
  have hcoeff : ∀ v : AuxiliaryTheory.CoordinateModels.WittPolynomials.CoordIndex 𝒞.depth,
      (WittVector.teichmuller p u ^ 𝒞.lossWeight v.1.1 * z v.1.1).coeff v.1.2 =
        u ^ (𝒞.lossWeight v.1.1 * p ^ v.1.2) * (z v.1.1).coeff v.1.2 := by
    rintro ⟨⟨l, j⟩, hj⟩
    have hj2 : j < 2 := lt_of_lt_of_le hj (by rcases l with l | l <;> simp [Cone.depth])
    simp only
    interval_cases j
    · rw [WittVector.mul_coeff_zero, ← map_pow, WittVector.teichmuller_coeff_zero]
      simp
    · rw [← map_pow, teichmuller_mul_coeff_one, ← pow_mul]
      simp
  have h := aeval_weight_scaling_of_homogeneous (hP.1 f).1 u
    (fun v : AuxiliaryTheory.CoordinateModels.WittPolynomials.CoordIndex 𝒞.depth => (z v.1.1).coeff v.1.2)
  rwa [← funext hcoeff] at h

theorem ev_unit_scaling_of_isPoint (hP : 𝒞.IsAdmissibleForms p g e b P) (f : 𝒞.Φ) {S : Type} [Field S]
    [CharP S p] [Algebra (PrimeCoordinates.PrimeFieldClosure p) S] (y : CoordinateFamily p (𝒞.θ ⊕ 𝒞.η) S) (hy : 𝒞.IsPoint2 y)
    (μ : WittVector p S) (hμ : μ.coeff 0 ≠ 0) :
    ev (PrimeCoordinates.PrimeFieldClosure p) 𝒞.depth (fun l => μ ^ 𝒞.lossWeight l * y l) (P f) =
      μ.coeff 0 ^ (p * e + b) * ev (PrimeCoordinates.PrimeFieldClosure p) 𝒞.depth y (P f) := by
  have ht : (μ * WittVector.teichmuller p (μ.coeff 0)⁻¹).coeff 0 = 1 := by
    rw [WittVector.mul_coeff_zero, WittVector.teichmuller_coeff_zero, mul_inv_cancel₀ hμ]
  have hμt : μ = WittVector.teichmuller p (μ.coeff 0) *
      (μ * WittVector.teichmuller p (μ.coeff 0)⁻¹) := by
    rw [mul_left_comm, ← map_mul, mul_inv_cancel₀ hμ, map_one, mul_one]
  have hScaledFunEq : (fun l => μ ^ 𝒞.lossWeight l * y l) = fun l =>
      WittVector.teichmuller p (μ.coeff 0) ^ 𝒞.lossWeight l *
        ((μ * WittVector.teichmuller p (μ.coeff 0)⁻¹) ^ 𝒞.lossWeight l * y l) := by
    funext l
    conv_lhs => rw [hμt]
    rw [mul_pow, mul_assoc]
  rw [hScaledFunEq, ev_teichmuller_scaling hP f, (hP.2 S y hy).2 f _ ht]

theorem weighted_relation_under_scaling (hP : 𝒞.IsAdmissibleForms p g e b P) {S : Type} [Field S]
    [CharP S p] [Algebra (PrimeCoordinates.PrimeFieldClosure p) S] (y : CoordinateFamily p (𝒞.θ ⊕ 𝒞.η) S) (hy : 𝒞.IsPoint2 y)
    (μ : WittVector p S) (hμ : μ.coeff 0 ≠ 0) (A A' : 𝒞.Φ → WittVector p S)
    (G G' : WittVector p S) (hG : G.coeff 0 ≠ 0)
    (hA : ∑ f, A f * aeval y (𝒞.W f) ^ g = G ^ g)
    (hA' : ∑ f, A' f * aeval (fun l => μ ^ 𝒞.lossWeight l * y l) (𝒞.W f) ^ g = G' ^ g) :
    (∑ f, (A' f).coeff 0 ^ p * ev (PrimeCoordinates.PrimeFieldClosure p) 𝒞.depth (fun l => μ ^ 𝒞.lossWeight l * y l) (P f)) *
        G.coeff 0 ^ (p * g) * μ.coeff 0 ^ (p * g * 𝒞.k₁) =
      (∑ f, (A f).coeff 0 ^ p * ev (PrimeCoordinates.PrimeFieldClosure p) 𝒞.depth y (P f)) * G'.coeff 0 ^ (p * g) *
        μ.coeff 0 ^ (p * e + b) := by
  classical
  have hT : ∀ f f', (aeval y (𝒞.W f')).coeff 0 ^ (p * g) * ev (PrimeCoordinates.PrimeFieldClosure p) 𝒞.depth y (P f) =
      (aeval y (𝒞.W f)).coeff 0 ^ (p * g) * ev (PrimeCoordinates.PrimeFieldClosure p) 𝒞.depth y (P f') :=
    (hP.2 S y hy).1
  have hE : ∀ f, ev (PrimeCoordinates.PrimeFieldClosure p) 𝒞.depth (fun l => μ ^ 𝒞.lossWeight l * y l) (P f) =
      μ.coeff 0 ^ (p * e + b) * ev (PrimeCoordinates.PrimeFieldClosure p) 𝒞.depth y (P f) :=
    fun f => ev_unit_scaling_of_isPoint hP f y hy μ hμ
  have h0 : ∑ f, (A f).coeff 0 * (aeval y (𝒞.W f)).coeff 0 ^ g = G.coeff 0 ^ g := by
    have := congrArg WittVector.constantCoeff hA
    simpa only [map_sum, map_mul, map_pow, WittVector.constantCoeff_apply] using this
  have hCoeffSumEq : ∑ f, (A' f).coeff 0 * (μ.coeff 0 ^ 𝒞.k₁ * (aeval y (𝒞.W f)).coeff 0) ^ g =
      G'.coeff 0 ^ g := by
    have := congrArg WittVector.constantCoeff hA'
    simp only [aeval_weight_scaling_W] at this
    simpa only [map_sum, map_mul, map_pow, WittVector.constantCoeff_apply] using this
  have hp0 : ∑ f, (A f).coeff 0 ^ p * (aeval y (𝒞.W f)).coeff 0 ^ (p * g) =
      G.coeff 0 ^ (p * g) := by
    calc ∑ f, (A f).coeff 0 ^ p * (aeval y (𝒞.W f)).coeff 0 ^ (p * g)
        = ∑ f, ((A f).coeff 0 * (aeval y (𝒞.W f)).coeff 0 ^ g) ^ p :=
          Finset.sum_congr rfl fun f _ => by ring
      _ = (∑ f, (A f).coeff 0 * (aeval y (𝒞.W f)).coeff 0 ^ g) ^ p := (sum_pow_char _ _ _).symm
      _ = G.coeff 0 ^ (p * g) := by rw [h0, ← pow_mul']
  have hCoeffPowSumEq : μ.coeff 0 ^ (p * g * 𝒞.k₁) *
      ∑ f, (A' f).coeff 0 ^ p * (aeval y (𝒞.W f)).coeff 0 ^ (p * g) = G'.coeff 0 ^ (p * g) := by
    calc μ.coeff 0 ^ (p * g * 𝒞.k₁) *
          ∑ f, (A' f).coeff 0 ^ p * (aeval y (𝒞.W f)).coeff 0 ^ (p * g)
        = ∑ f, ((A' f).coeff 0 * (μ.coeff 0 ^ 𝒞.k₁ * (aeval y (𝒞.W f)).coeff 0) ^ g) ^ p := by
          rw [Finset.mul_sum]; exact Finset.sum_congr rfl fun f _ => by ring
      _ = (∑ f, (A' f).coeff 0 * (μ.coeff 0 ^ 𝒞.k₁ * (aeval y (𝒞.W f)).coeff 0) ^ g) ^ p :=
          (sum_pow_char _ _ _).symm
      _ = G'.coeff 0 ^ (p * g) := by rw [hCoeffSumEq, ← pow_mul']
  obtain ⟨f₀, -, hf₀⟩ : ∃ f₀ ∈ (Finset.univ : Finset 𝒞.Φ),
      (aeval y (𝒞.W f₀)).coeff 0 ^ (p * g) ≠ 0 := by
    by_contra hcon
    simp only [not_exists, not_and, ne_eq, not_not] at hcon
    apply pow_ne_zero (p * g) hG
    rw [← hp0]
    exact Finset.sum_eq_zero fun f hf => by rw [hcon f hf, mul_zero]
  have hScaledSumEq : (aeval y (𝒞.W f₀)).coeff 0 ^ (p * g) *
      ∑ f, (A f).coeff 0 ^ p * ev (PrimeCoordinates.PrimeFieldClosure p) 𝒞.depth y (P f) =
      G.coeff 0 ^ (p * g) * ev (PrimeCoordinates.PrimeFieldClosure p) 𝒞.depth y (P f₀) := by
    rw [← hp0, Finset.mul_sum, Finset.sum_mul]
    exact Finset.sum_congr rfl fun f _ => by linear_combination (A f).coeff 0 ^ p * hT f f₀
  have hExpandedSumEq : (aeval y (𝒞.W f₀)).coeff 0 ^ (p * g) *
      (∑ f, (A' f).coeff 0 ^ p * (μ.coeff 0 ^ (p * e + b) *
        ev (PrimeCoordinates.PrimeFieldClosure p) 𝒞.depth y (P f))) * μ.coeff 0 ^ (p * g * 𝒞.k₁) =
      μ.coeff 0 ^ (p * e + b) * G'.coeff 0 ^ (p * g) * ev (PrimeCoordinates.PrimeFieldClosure p) 𝒞.depth y (P f₀) := by
    rw [← hCoeffPowSumEq]
    simp only [Finset.mul_sum, Finset.sum_mul]
    exact Finset.sum_congr rfl fun f _ => by
      linear_combination (A' f).coeff 0 ^ p * μ.coeff 0 ^ (p * e + b) *
        μ.coeff 0 ^ (p * g * 𝒞.k₁) * hT f f₀
  apply mul_left_cancel₀ hf₀
  simp only [hE]
  linear_combination G.coeff 0 ^ (p * g) * hExpandedSumEq -
    G'.coeff 0 ^ (p * g) * μ.coeff 0 ^ (p * e + b) * hScaledSumEq

end Sections

end ArithmeticCore.AbelianHeights2.DenominatorClearing5
