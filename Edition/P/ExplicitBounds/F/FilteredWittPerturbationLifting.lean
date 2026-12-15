/- Reading edition
Develops filtration and ideal estimates for polynomial corrections and uses truncated
correction equations with nilpotence hypotheses to lift perturbed Witt vector solutions.
-/

import P.ExplicitBounds.W.WittPerturbationWeightFiltration
import P.ExplicitBounds.W.WittRootLiftingByVerschiebung

noncomputable section

namespace ArithBounds.WittPerturbations
open AuxiliaryTheory AuxiliaryTheory.CoordinateModels.WittPolynomials MvPolynomial

section PrimeParameter
variable {p : ℕ} [Fact p.Prime]

def wittDegreeFiltration2 {S : Type} [CommRing S] (Φ : WittAuxiliary.Filtration2 S) (m : ℕ) :
    WittAuxiliary.Filtration2 (WittVector p S) where
  F γ := { carrier := {a | WittAuxiliary.HasWittDegreeBound Φ γ m a}
           zero_mem' := WittAuxiliary.HasWittDegreeBound.topPath
           add_mem' := fun ha hb => WittAuxiliary.HasWittDegreeBound.add ha hb
           neg_mem' := fun ha => WittAuxiliary.HasWittDegreeBound.neg2 ha }
  one := WittAuxiliary.HasWittDegreeBound.one2
  mul := fun ha hb => WittAuxiliary.HasWittDegreeBound.mul ha hb

theorem witt_degree_filtration_mono {S : Type} [CommRing S] {Φ : WittAuxiliary.Filtration2 S} (hΦ : Monotone Φ.F) (m : ℕ) :
    Monotone (wittDegreeFiltration2 (p := p) Φ m).F := fun _ _ h _ ha => WittAuxiliary.HasWittDegreeBound.mono hΦ ha h

def negativeWittWeightFiltration (p : ℕ) (S : Type) [CommRing S] (κ : Type) (n : ℕ) : WittAuxiliary.Filtration2
    (CoordPolynomial S fun _ : κ => n) :=
  WittAuxiliary.weightFiltration2 S fun v => -wittCoordWeight3 p v

omit [Fact p.Prime] in
private theorem weight_neg_perturbation_eq_neg {ι : Type} {dep : ι → ℕ} (a : WittMultiIndex dep) :
    Finsupp.weight (fun v : CoordIndex dep => -wittCoordWeight3 p v) a = -Finsupp.weight (wittCoordWeight3 p) a := by
  simp only [Finsupp.weight_apply, Finsupp.sum, smul_neg, Finset.sum_neg_distrib]

omit [Fact p.Prime] in
theorem mem_negative_witt_filtration_zero {S κ : Type} [CommRing S] {n : ℕ} (P : CoordPolynomial S fun _ : κ => n) :
    P ∈ (negativeWittWeightFiltration p S κ n).F 0 := by
  refine WittAuxiliary.mem_weightFiltration_iff.2 fun a _ => ?_
  rw [weight_neg_perturbation_eq_neg, neg_nonpos]
  exact witt_weight_nonneg a

theorem mem_neg_filtration_of_weight_at_least {S κ : Type} [CommRing S] [Finite κ] {m j : ℕ}
    {P : CoordPolynomial S fun _ : κ => m + 1} (h : P ∈ weightAtLeast p (fun _ : κ => m + 1) S 1 ((p : ℝ) ^ j / p ^ m)) :
    P ∈ (negativeWittWeightFiltration p S κ (m + 1)).F (-1 * (p : ℤ) ^ j) := by
  refine WittAuxiliary.mem_weightFiltration_iff.2 fun a ha => ?_
  have hp : (0 : ℝ) < p := Nat.cast_pos.2 (Fact.out : p.Prime).pos
  have h1 : (p : ℝ) ^ j / p ^ m ≤ indexWeight p 1 a :=
    (mem_restrictSupport_iff _).1 h (Finset.mem_coe.2 ha)
  have h2 : (p : ℝ) ^ j * p ≤ p * Finsupp.weight (wittCoordWeight3 p) a := by
    rw [← index_weight_mul_pow_eq]
    calc (p : ℝ) ^ j * p = p ^ j / p ^ m * p ^ (m + 1) := by field_simp; ring
      _ ≤ indexWeight p 1 a * p ^ (m + 1) := by gcongr
  have h3 : (p : ℝ) ^ j ≤ Finsupp.weight (wittCoordWeight3 p) a :=
    le_of_mul_le_mul_left (by linarith) hp
  have h4 : (p : ℤ) ^ j ≤ Finsupp.weight (wittCoordWeight3 p) a := by exact_mod_cast h3
  rw [weight_neg_perturbation_eq_neg]
  linarith

omit [Fact p.Prime] in
theorem witt_variables_coeff_mem_neg_filtration {S κ : Type} [CommRing S] {m j : ℕ} (i : κ) (hj : j ≤ m) :
    (wittVariables p (fun _ : κ => m + 1) S i).coeff j ∈ (negativeWittWeightFiltration p S κ (m + 1)).F (-1 * (p : ℤ) ^ j) := by
  have h : (wittVariables p (fun _ : κ => m + 1) S i).coeff j = X ⟨(i, j), Nat.lt_succ_of_le hj⟩ := by
    simp [wittVariables, hj]
  rw [h]
  simpa [wittCoordWeight3, negativeWittWeightFiltration] using
    WittAuxiliary.X_mem_weightFiltration (R := S) (fun v : CoordIndex (fun _ : κ => m + 1) => -wittCoordWeight3 p v)
      ⟨(i, j), Nat.lt_succ_of_le hj⟩

theorem truncate_map_eval_witt_variables {S A κ : Type} [CommRing S] [CommRing A] {m : ℕ} (g : S →+* A)
    (ε : κ → WittVector p A) (i : κ) :
    WittVector.truncate (m + 1)
        (WittVector.map (eval₂Hom g fun x : CoordIndex (fun _ : κ => m + 1) => (ε x.1.1).coeff x.1.2)
          (wittVariables p (fun _ : κ => m + 1) S i)) = WittVector.truncate (m + 1) (ε i) := by
  refine WittAuxiliary.truncate_eq_iff_coeff.2 fun j hj => ?_
  have h : (wittVariables p (fun _ : κ => m + 1) S i).coeff j = X ⟨(i, j), Nat.lt_succ_of_le hj⟩ := by
    simp [wittVariables, hj]
  rw [WittVector.map_coeff, h]
  exact eval₂Hom_X' _ _ _

theorem is_nilpotent_coeff_of_high_weight_vanish {A κ K : Type} [CommRing A] [Field K] [Algebra K A] [Finite κ]
    {m t : ℕ} (ε : CoordinateFamily p κ A)
    (hε : ∀ J : WittMultiIndex fun _ : κ => m + 1, (t : ℝ) ≤ indexWeight p 1 J → ev K _ ε (monomial J 1) = 0)
    (x : CoordIndex (fun _ : κ => m + 1)) : IsNilpotent ((ε x.1.1).coeff x.1.2) := by
  refine ⟨t * p ^ (m + 1), ?_⟩
  have hp1 : (1 : ℝ) ≤ p := by exact_mod_cast (Fact.out : p.Prime).one_lt.le
  have htLeVal : (t : ℝ) ≤ indexWeight p 1 (Finsupp.single x (t * p ^ (m + 1))) := by
    have h := index_weight_mul_pow_eq (p := p) (m + 1) (Finsupp.single x (t * p ^ (m + 1)))
    rw [Finsupp.weight_apply, Finsupp.sum_single_index (by simp), nsmul_eq_mul, wittCoordWeight3] at h
    push_cast at h
    have hd : indexWeight p 1 (Finsupp.single x (t * p ^ (m + 1))) = t * (p * p ^ x.1.2) := by
      apply mul_right_cancel₀ (pow_pos (by linarith : (0 : ℝ) < p) (m + 1)).ne'
      rw [h]; ring
    rw [hd]
    exact le_mul_of_one_le_right t.cast_nonneg
      (one_le_mul_of_one_le_of_one_le hp1 (one_le_pow₀ hp1))
  have h0 := hε _ htLeVal
  simp only [ev, aeval_monomial, map_one, one_mul] at h0
  rwa [Finsupp.prod_single_index (by simp)] at h0

end PrimeParameter

def combinedTotalDegree {σ : Type} (a : Polynomial (MvPolynomial σ ℤ)) : ℕ :=
  a.support.sup fun k => (a.coeff k).totalDegree + k

def remainderIdeal (ν κ A : Type) [CommRing A] [Fintype ν] : Ideal (MvPolynomial (ν ⊕ κ) A) where
  carrier := {P | ∀ a ∈ P.support, (∃ k, a (.inr k) ≠ 0) ∨ 2 ≤ ∑ l, a (.inl l)}
  zero_mem' := by simp
  add_mem' := fun {P Q} hP hQ a ha => by
    classical
    rcases Finset.mem_union.mp (support_add ha) with h | h
    exacts [hP a h, hQ a h]
  smul_mem' := fun c {P} hP a ha => by
    classical
    rw [smul_eq_mul] at ha
    obtain ⟨d, -, e, he, rfl⟩ := Finset.mem_add.mp (support_mul c P ha)
    rcases hP e he with ⟨k, hk⟩ | h
    · exact .inl ⟨k, by simp only [Finsupp.add_apply]; omega⟩
    · exact .inr (h.trans (Finset.sum_le_sum fun l _ => by simp))

def filtrationIdeal {R : Type} [CommRing R] (𝔉 : WittAuxiliary.Filtration2 R) (htop : ∀ a, a ∈ 𝔉.F 0) (x : ℤ) : Ideal R where
  carrier := 𝔉.F x
  zero_mem' := zero_mem _
  add_mem' := add_mem
  smul_mem' := fun c a ha => by simpa using 𝔉.mul (htop c) ha

section evaluation
variable {γ ι B B' : Type} [CommRing B] [CommRing B']

theorem map_eval_mv_polynomial (g : B →+* B') (c : γ → B) (x : ι → B) (Q : MvPolynomial (γ ⊕ ι) ℤ) :
    g (evalParamsAndVars c x Q) = evalParamsAndVars (g ∘ c) (g ∘ x) Q := by
  change (g.comp (eval₂Hom (Int.castRingHom B) (Sum.elim c x))) Q = _
  rw [comp_eval₂Hom, RingHom.ext_int (g.comp (Int.castRingHom B)) (Int.castRingHom B')]
  have : (fun i => g (Sum.elim c x i)) = Sum.elim (g ∘ c) (g ∘ x) :=
    funext fun i => by cases i <;> rfl
  rw [this]
  rfl

theorem map_eval_poly (g : B →+* B') (c : γ → B) (x : ι → B) (Θ : B)
    (a : Polynomial (MvPolynomial (γ ⊕ ι) ℤ)) :
    g (evalAtRoot c x Θ a) = evalAtRoot (g ∘ c) (g ∘ x) (g Θ) a := by
  rw [evalAtRoot, Polynomial.hom_eval₂, evalAtRoot]
  congr 1
  exact RingHom.ext fun Q => map_eval_mv_polynomial g c x Q

private theorem eval_mv_polynomial_mem_filtration (𝔉 : WittAuxiliary.Filtration2 B) (hMono15 : Monotone 𝔉.F) {c : γ → B} {x : ι → B}
    (hc : ∀ g, c g ∈ 𝔉.F 1) (hx : ∀ i, x i ∈ 𝔉.F 1) (Q : MvPolynomial (γ ⊕ ι) ℤ) :
    evalParamsAndVars c x Q ∈ 𝔉.F Q.totalDegree := by
  rw [evalParamsAndVars, coe_eval₂Hom, eval₂_eq]
  refine sum_mem fun a ha => ?_
  have hWitness : ∀ v, Sum.elim c x v ∈ 𝔉.F 1 := fun v => by cases v <;> simp [hc, hx]
  have h := 𝔉.mul (WittAuxiliary.Filtration2.intCast2 𝔉 (Q.coeff a))
    (WittAuxiliary.Filtration2.abelianProd 𝔉 fun i (_ : i ∈ a.support) => WittAuxiliary.Filtration2.pow 𝔉 (hWitness i) (a i))
  refine hMono15 ?_ (by simpa using h)
  have := le_totalDegree ha
  rw [Finsupp.sum] at this
  exact_mod_cast this

private theorem eval_poly_mem_filtration (𝔉 : WittAuxiliary.Filtration2 B) (hMono15 : Monotone 𝔉.F) {c : γ → B} {x : ι → B} {Θ : B}
    (hc : ∀ g, c g ∈ 𝔉.F 1) (hx : ∀ i, x i ∈ 𝔉.F 1) (hΘ : Θ ∈ 𝔉.F 1)
    (a : Polynomial (MvPolynomial (γ ⊕ ι) ℤ)) :
    evalAtRoot c x Θ a ∈ 𝔉.F (combinedTotalDegree a) := by
  rw [evalAtRoot, Polynomial.eval₂_eq_sum, Polynomial.sum_def]
  refine sum_mem fun k hk => hMono15 ?_ (𝔉.mul (eval_mv_polynomial_mem_filtration 𝔉 hMono15 hc hx (a.coeff k))
    (by simpa using WittAuxiliary.Filtration2.pow 𝔉 hΘ k))
  exact_mod_cast Finset.le_sup (f := fun k => (a.coeff k).totalDegree + k) hk

private theorem eval_mv_polynomial_sub_eval_mem_ideal (I : Ideal B) (c : γ → B) {x x' : ι → B} (hx : ∀ i, x i - x' i ∈ I)
    (Q : MvPolynomial (γ ⊕ ι) ℤ) : evalParamsAndVars c x Q - evalParamsAndVars c x' Q ∈ I := by
  have h : Ideal.Quotient.mk I ∘ x = Ideal.Quotient.mk I ∘ x' :=
    funext fun i => Ideal.Quotient.eq.2 (hx i)
  rw [← Ideal.Quotient.eq, map_eval_mv_polynomial, map_eval_mv_polynomial, h]

private theorem eval_poly_sub_eval_mem_ideal (I : Ideal B) (c : γ → B) {x x' : ι → B} {Θ theta3 : B}
    (hx : ∀ i, x i - x' i ∈ I) (hΘ : Θ - theta3 ∈ I) (a : Polynomial (MvPolynomial (γ ⊕ ι) ℤ)) :
    evalAtRoot c x Θ a - evalAtRoot c x' theta3 a ∈ I := by
  have h : Ideal.Quotient.mk I ∘ x = Ideal.Quotient.mk I ∘ x' :=
    funext fun i => Ideal.Quotient.eq.2 (hx i)
  rw [← Ideal.Quotient.eq, map_eval_poly, map_eval_poly, h, Ideal.Quotient.eq.2 hΘ]

private theorem X_inr_mem_remainder_ideal {ν κ A : Type} [CommRing A] [Fintype ν] (k : κ) :
    (X (.inr k) : MvPolynomial (ν ⊕ κ) A) ∈ remainderIdeal ν κ A := by
  classical
  intro a ha
  rw [mem_support_iff, coeff_X] at ha
  split_ifs at ha with h
  · exact .inl ⟨k, by simp [← h]⟩
  · exact absurd rfl ha

private theorem X_inl_sq_mem_remainder_ideal {ν κ A : Type} [CommRing A] [Fintype ν] (u : ν) :
    (X (.inl u) : MvPolynomial (ν ⊕ κ) A) ^ 2 ∈ remainderIdeal ν κ A := by
  classical
  intro a ha
  rw [X_pow_eq_monomial, mem_support_iff, coeff_monomial] at ha
  split_ifs at ha with h
  · subst h
    refine .inr ?_
    calc 2 = (Finsupp.single (Sum.inl u : ν ⊕ κ) 2) (.inl u) := by simp
      _ ≤ ∑ l, (Finsupp.single (Sum.inl u : ν ⊕ κ) 2) (.inl l) :=
        Finset.single_le_sum (f := fun l => (Finsupp.single (Sum.inl u : ν ⊕ κ) 2) (.inl l))
          (fun _ _ => Nat.zero_le _) (Finset.mem_univ u)
  · exact absurd rfl ha

private theorem taylor_remainder_mem_remainder_ideal {ν κ A : Type} [CommRing A] [Fintype ν] (u : ν)
    (c : γ → MvPolynomial (ν ⊕ κ) A) (x : ι → MvPolynomial (ν ⊕ κ) A)
    (Θ : MvPolynomial (ν ⊕ κ) A) (a : Polynomial (MvPolynomial (γ ⊕ ι) ℤ)) :
    evalAtRoot c x (Θ + X (.inl u)) a - evalAtRoot c x Θ a -
      evalAtRoot c x Θ (Polynomial.derivative a) * X (.inl u) ∈ remainderIdeal ν κ A := by
  rw [← Ideal.Quotient.eq_zero_iff_mem]
  have hy : Ideal.Quotient.mk (remainderIdeal ν κ A) (X (.inl u)) ^ 2 = 0 := by
    rw [← map_pow, Ideal.Quotient.eq_zero_iff_mem]; exact X_inl_sq_mem_remainder_ideal u
  rw [map_sub, map_sub, map_mul, map_eval_poly, map_eval_poly, map_eval_poly, map_add]
  simp only [evalAtRoot, ← Polynomial.eval_map]
  rw [Polynomial.eval_add_of_sq_eq_zero _ _ _ hy, Polynomial.derivative_map]
  ring

end evaluation

section equations
variable {γ Φ B : Type} {s : ℕ} (𝓜 : Construction6.FrameSpecialization γ s Φ B)

def correctionDegreeBound : ℕ :=
  max (1 + max (combinedTotalDegree 𝓜.W) (combinedTotalDegree (Polynomial.derivative 𝓜.W)))
    (2 + 𝓜.dl.totalDegree)

def coordinateDegreeBound [Fintype Φ] : ℕ :=
  Finset.univ.sup (fun f => combinedTotalDegree (𝓜.el f)) + 2 + 2 * correctionDegreeBound 𝓜

variable {S : Type} [CommRing S]

def rootCorrection (c : γ → S) (T : Fin s → S) (Θ thetaPrime3 : S) : MvPolynomial (Unit ⊕ Fin s) S :=
  -C thetaPrime3 * (evalAtRoot (C ∘ c) (fun i => C (T i) + X (.inr i)) (C Θ + X (.inl ())) 𝓜.W -
    evalAtRoot (C ∘ c) (C ∘ T) (C Θ) 𝓜.W -
    evalAtRoot (C ∘ c) (C ∘ T) (C Θ) (Polynomial.derivative 𝓜.W) * X (.inl ()))

def inverseCorrection (c : γ → S) (T : Fin s → S) (vb : S) : MvPolynomial (Unit ⊕ Fin s) S :=
  -C vb * (evalParamsAndVars (C ∘ c)
      (fun i => C (T i) + X (.inr i)) 𝓜.dl - evalParamsAndVars (C ∘ c) (C ∘ T) 𝓜.dl) *
    (C vb + X (.inl ()))

def rho2 (c : γ → S) (T : Fin s → S) (Θ vb : S) (v : Φ → S) (ε : Fin s → S) (η η' : S) (f : Φ) :
    S :=
  v (𝓜.inv f) *
    (evalAtRoot c
        (fun i => T i + ε i) (Θ + η) (𝓜.el f) * (vb + η') - evalAtRoot c T Θ (𝓜.el f) * vb)

theorem root_correction_mem_remainder_ideal (c : γ → S) (T : Fin s → S) (Θ thetaPrime3 : S) :
    rootCorrection 𝓜 c T Θ thetaPrime3 ∈ remainderIdeal Unit (Fin s) S := by
  have h1 := eval_poly_sub_eval_mem_ideal (remainderIdeal Unit (Fin s) S) (C ∘ c)
    (x := fun i => C (T i) + X (.inr i)) (x' := C ∘ T) (Θ := C Θ + X (.inl ()))
    (theta3 := C Θ + X (.inl ()))
    (fun i => by simpa using X_inr_mem_remainder_ideal (ν := Unit) (A := S) i) (by simp) 𝓜.W
  have h2 := taylor_remainder_mem_remainder_ideal (κ := Fin s) () (C ∘ c) (C ∘ T) (C Θ) 𝓜.W
  rw [rootCorrection]
  convert Ideal.mul_mem_left _ (-C thetaPrime3) (add_mem h1 h2) using 2
  ring

theorem inverse_correction_mem_remainder_ideal (c : γ → S) (T : Fin s → S) (vb : S) :
    inverseCorrection 𝓜 c T vb ∈ remainderIdeal Unit (Fin s) S := by
  have h := eval_mv_polynomial_sub_eval_mem_ideal (remainderIdeal Unit (Fin s) S) (C ∘ c)
    (x := fun i => C (T i) + X (.inr i)) (x' := C ∘ T)
    (fun i => by simpa using X_inr_mem_remainder_ideal (ν := Unit) (A := S) i) 𝓜.dl
  exact Ideal.mul_mem_right _ _ (Ideal.mul_mem_left _ _ h)

section ParameterPolynomials
variable (𝔉 : WittAuxiliary.Filtration2 S) (hMono15 : Monotone 𝔉.F) {c : γ → S} {T : Fin s → S}
include hMono15

theorem root_correction_mem_filtration (hc : ∀ g, c g ∈ 𝔉.F 1) (hT : ∀ i, T i ∈ 𝔉.F 1) {Θ thetaPrime3 : S}
    (hΘ : Θ ∈ 𝔉.F 1) (hThetaPrimeMem : thetaPrime3 ∈ 𝔉.F 1) :
    rootCorrection 𝓜 c T Θ thetaPrime3 ∈ (coeffFiltration 𝔉 0).F (correctionDegreeBound 𝓜) := by
  have hm := coeff_filtration_mono hMono15 (σ := Unit ⊕ Fin s) 0
  have hX : ∀ v, (X v : MvPolynomial (Unit ⊕ Fin s) S) ∈ (coeffFiltration 𝔉 0).F 1 :=
    fun v => hm zero_le_one (X_mem_coeff_filtration v (by simp))
  have hC : ∀ {z}, z ∈ 𝔉.F 1 → (C z : MvPolynomial (Unit ⊕ Fin s) S) ∈ (coeffFiltration 𝔉 0).F 1 :=
    const_mem_coeff_filtration 0
  have hc' : ∀ g, (C ∘ c) g ∈ (coeffFiltration 𝔉 0).F 1 := fun g => hC (hc g)
  have h1 := eval_poly_mem_filtration _ hm hc' (fun i => add_mem (hC (hT i)) (hX (.inr i)))
    (add_mem (hC hΘ) (hX (.inl ()))) 𝓜.W
  have h2 := eval_poly_mem_filtration _ hm hc' (fun i => hC (hT i)) (hC hΘ) 𝓜.W
  have h3 := (coeffFiltration 𝔉 0).mul
    (eval_poly_mem_filtration _ hm hc' (fun i => hC (hT i)) (hC hΘ) (Polynomial.derivative 𝓜.W))
    (X_mem_coeff_filtration (Φ := 𝔉) (w := 0) (x := 0) (.inl ()) (by simp))
  have hle := le_max_left (combinedTotalDegree 𝓜.W : ℤ) (combinedTotalDegree (Polynomial.derivative 𝓜.W))
  have h4 := sub_mem (sub_mem (hm hle h1) (hm hle h2)) (hm (by simp) h3)
  refine hm ?_ ((coeffFiltration 𝔉 0).mul (neg_mem (hC hThetaPrimeMem)) h4)
  simp only [correctionDegreeBound]
  push_cast
  omega

theorem inverse_correction_mem_filtration (hc : ∀ g, c g ∈ 𝔉.F 1) (hT : ∀ i, T i ∈ 𝔉.F 1) {vb : S}
    (hvb : vb ∈ 𝔉.F 1) : inverseCorrection 𝓜 c T vb ∈ (coeffFiltration 𝔉 0).F (correctionDegreeBound 𝓜) := by
  have hm := coeff_filtration_mono hMono15 (σ := Unit ⊕ Fin s) 0
  have hX : ∀ v, (X v : MvPolynomial (Unit ⊕ Fin s) S) ∈ (coeffFiltration 𝔉 0).F 1 :=
    fun v => hm zero_le_one (X_mem_coeff_filtration v (by simp))
  have hC : ∀ {z}, z ∈ 𝔉.F 1 → (C z : MvPolynomial (Unit ⊕ Fin s) S) ∈ (coeffFiltration 𝔉 0).F 1 :=
    const_mem_coeff_filtration 0
  have hc' : ∀ g, (C ∘ c) g ∈ (coeffFiltration 𝔉 0).F 1 := fun g => hC (hc g)
  have h1 := eval_mv_polynomial_mem_filtration _ hm hc' (fun i => add_mem (hC (hT i)) (hX (.inr i))) 𝓜.dl
  have h2 := eval_mv_polynomial_mem_filtration _ hm hc' (fun i => hC (hT i)) 𝓜.dl
  refine hm ?_ ((coeffFiltration 𝔉 0).mul ((coeffFiltration 𝔉 0).mul (neg_mem (hC hvb)) (sub_mem h1 h2))
    (add_mem (hC hvb) (hX (.inl ()))))
  simp only [correctionDegreeBound]
  push_cast
  omega

theorem rho_mem_filtration (hc : ∀ g, c g ∈ 𝔉.F 1) (hT : ∀ i, T i ∈ 𝔉.F 1) {Θ vb : S} {v : Φ → S}
    {ε : Fin s → S} {η η' : S} (hΘ : Θ ∈ 𝔉.F 1) (hvb : vb ∈ 𝔉.F 1) (hWitness : ∀ f, v f ∈ 𝔉.F 1)
    (hε : ∀ i, ε i ∈ 𝔉.F 0) (hη : η ∈ 𝔉.F 0) (hEtaPrimeMem : η' ∈ 𝔉.F 0) (f : Φ) :
    rho2 𝓜 c T Θ vb v ε η η' f ∈ 𝔉.F (1 + (combinedTotalDegree (𝓜.el f) + 1)) := by
  have h1 := eval_poly_mem_filtration 𝔉 hMono15 hc (fun i => add_mem (hT i) (hMono15 zero_le_one (hε i)))
    (add_mem hΘ (hMono15 zero_le_one hη)) (𝓜.el f)
  have h2 := 𝔉.mul h1 (add_mem hvb (hMono15 zero_le_one hEtaPrimeMem))
  have h3 := 𝔉.mul (eval_poly_mem_filtration 𝔉 hMono15 hc hT hΘ (𝓜.el f)) hvb
  exact 𝔉.mul (hWitness _) (sub_mem h2 h3)

end ParameterPolynomials

theorem rho_mem_ideal (I : Ideal S) (c : γ → S) (T : Fin s → S) (Θ vb : S) (v : Φ → S)
    {ε : Fin s → S} {η η' : S} (hε : ∀ i, ε i ∈ I) (hη : η ∈ I) (hEtaPrimeMem : η' ∈ I) (f : Φ) :
    rho2 𝓜 c T Θ vb v ε η η' f ∈ I := by
  have h := eval_poly_sub_eval_mem_ideal I c (x := fun i => T i + ε i) (x' := T) (Θ := Θ + η) (theta3 := Θ)
    (fun i => by simpa using hε i) (by simpa using hη) (𝓜.el f)
  have : rho2 𝓜 c T Θ vb v ε η η' f = v (𝓜.inv f) *
      ((evalAtRoot c (fun i => T i + ε i) (Θ + η) (𝓜.el f) -
          evalAtRoot c T Θ (𝓜.el f)) * (vb + η') +
        evalAtRoot c T Θ (𝓜.el f) * η') := by
    rw [rho2]; ring
  rw [this]
  exact I.mul_mem_left _ (add_mem (I.mul_mem_right _ h) (I.mul_mem_left _ hEtaPrimeMem))

variable {S' : Type} [CommRing S']

theorem map_rho (g : S →+* S') (c : γ → S) (T : Fin s → S) (Θ vb : S) (v : Φ → S) (ε : Fin s → S)
    (η η' : S) (f : Φ) : g (rho2 𝓜 c T Θ vb v ε η η' f) =
      rho2 𝓜 (g ∘ c) (g ∘ T) (g Θ) (g vb) (g ∘ v) (g ∘ ε) (g η) (g η') f := by
  simp only [rho2, map_mul, map_sub, map_add, map_eval_poly, Function.comp_def]

theorem eval_root_correction (g : S →+* S') (y : Unit ⊕ Fin s → S') (c : γ → S) (T : Fin s → S)
    (Θ thetaPrime3 : S) :
    eval₂Hom g y (rootCorrection 𝓜 c T Θ thetaPrime3) =
      -g thetaPrime3 * (evalAtRoot (g ∘ c) (fun i => g (T i) + y (.inr i)) (g Θ + y (.inl ())) 𝓜.W -
        evalAtRoot (g ∘ c) (g ∘ T) (g Θ) 𝓜.W -
        evalAtRoot (g ∘ c) (g ∘ T) (g Θ) (Polynomial.derivative 𝓜.W) * y (.inl ())) := by
  simp only [rootCorrection, map_mul, map_neg, map_sub, map_add, map_eval_poly,
    Function.comp_def, eval₂Hom_C, eval₂Hom_X']

theorem eval_inverse_correction (g : S →+* S') (y : Unit ⊕ Fin s → S') (c : γ → S) (T : Fin s → S)
    (vb : S) :
    eval₂Hom g y (inverseCorrection 𝓜 c T vb) =
      -g vb * (evalParamsAndVars (g ∘ c)
          (fun i => g (T i) + y (.inr i)) 𝓜.dl - evalParamsAndVars (g ∘ c) (g ∘ T) 𝓜.dl) *
        (g vb + y (.inl ())) := by
  simp only [inverseCorrection, map_mul, map_neg, map_sub, map_add, map_eval_mv_polynomial, Function.comp_def,
    eval₂Hom_C, eval₂Hom_X']

end equations

section point
variable {p : ℕ} [Fact p.Prime] {γ Φ B : Type} {s : ℕ} (𝓜 : Construction6.FrameSpecialization γ s Φ B)

theorem exists_perturbed_witt_solution {A : Type} [CommRing A] [CharP A p] (m : ℕ)
    {c : γ → WittVector p A} {T ε : Fin s → WittVector p A} {Θ η η' : WittVector p A}
    {v : Φ → WittVector p A} (b e : Φ) (hP : IsFrameSolution 𝓜 c T Θ v)
    (hinv : ∀ f, v f * v (𝓜.inv f) = 1) (hb : v b * evalParamsAndVars c T 𝓜.dl = 1)
    (he : v e * evalAtRoot c T Θ (Polynomial.derivative 𝓜.W) = 1)
    (hEpsNil : ∀ i, IsNilpotent ((ε i).coeff 0)) (hEtaNil : IsNilpotent (η.coeff 0))
    (hη : WittVector.truncate (m + 1) η = WittVector.truncate (m + 1)
      (-v e * (evalAtRoot c
          (fun i => T i + ε i) (Θ + η) 𝓜.W - evalAtRoot c T Θ 𝓜.W -
        evalAtRoot c T Θ (Polynomial.derivative 𝓜.W) * η)))
    (hEtaPrimeMem : WittVector.truncate (m + 1) η' = WittVector.truncate (m + 1)
      (-v b * (evalParamsAndVars c
          (fun i => T i + ε i) 𝓜.dl - evalParamsAndVars c T 𝓜.dl) * (v b + η'))) :
    ∃ (theta3 : WittVector p A) (v' : Φ → WittVector p A), IsFrameSolution 𝓜 c (T + ε) theta3 v' ∧
      ∀ f, Construction6.coeffsAgreeBelow (m + 1) (v' f) (v f * (1 + rho2 𝓜 c T Θ (v b) v ε η η' f)) := by
  set tr : WittVector p A →+* TruncatedWittVector p (m + 1) A := WittVector.truncate (m + 1)
  set x : Fin s → WittVector p A := fun i => T i + ε i with hx
  have cc : ∀ w : WittVector p A, WittVector.constantCoeff w = w.coeff 0 := fun _ => rfl
  have h0 : ∀ i, WittVector.constantCoeff (x i) - WittVector.constantCoeff (T i) ∈
      nilradical A := fun i => by
    rw [hx, map_add, add_sub_cancel_left, cc]; exact mem_nilradical.2 (hEpsNil i)
  have hNilDiff : WittVector.constantCoeff (Θ + η) - WittVector.constantCoeff Θ ∈ nilradical A := by
    rw [map_add, add_sub_cancel_left, cc]; exact mem_nilradical.2 hEtaNil
  have hUnitCoeff : IsUnit (WittVector.constantCoeff (evalParamsAndVars c x 𝓜.dl)) := by
    have h := eval_mv_polynomial_sub_eval_mem_ideal (nilradical A) (WittVector.constantCoeff ∘ c)
      (x := WittVector.constantCoeff ∘ x) (x' := WittVector.constantCoeff ∘ T) h0 𝓜.dl
    rw [← map_eval_mv_polynomial, ← map_eval_mv_polynomial] at h
    have := (mem_nilradical.1 h).isUnit_add_left_of_commute
      (hP.1.map WittVector.constantCoeff) (Commute.all _ _)
    rwa [add_sub_cancel] at this
  have hD : Construction6.coeffsAgreeBelow (m + 1)
      ((Polynomial.C (evalParamsAndVars c x 𝓜.dl) * Polynomial.X - 1).eval (v b + η')) 0 := by
    rw [agree_iff_truncate_eq]
    simp only [Polynomial.eval_sub, Polynomial.eval_mul, Polynomial.eval_C, Polynomial.eval_X,
      Polynomial.eval_one, map_sub, map_mul, map_one, map_zero, map_add]
    have hb' := congrArg tr hb
    simp only [map_mul, map_one] at hb'
    simp only [map_mul, map_neg, map_sub, map_add] at hEtaPrimeMem
    linear_combination (tr (evalParamsAndVars c T 𝓜.dl)) * hEtaPrimeMem +
      (1 - (tr (evalParamsAndVars c x 𝓜.dl) - tr (evalParamsAndVars c T 𝓜.dl)) * (tr (v b) + tr η')) * hb'
  have hUnitDeriv : IsUnit (((Polynomial.derivative
      (Polynomial.C (evalParamsAndVars c x 𝓜.dl) * Polynomial.X - 1)).eval (v b + η')).coeff 0) := by
    simpa using hUnitCoeff
  obtain ⟨d, hd, hdTrunc⟩ := witt_root_lifting p A (m + 1) _ _ (Nat.succ_pos m) hD hUnitDeriv
  have hInvEq : evalParamsAndVars c x 𝓜.dl * d = 1 := by simpa [sub_eq_zero] using hd
  have hW : Construction6.coeffsAgreeBelow (m + 1) ((𝓜.W.map (evalParamsAndVars c x)).eval (Θ + η)) 0 := by
    rw [agree_iff_truncate_eq, Polynomial.eval_map, map_zero]
    change tr (evalAtRoot c x (Θ + η) 𝓜.W) = 0
    have hTrP := congrArg tr hP.2.1
    have hTrE := congrArg tr he
    simp only [map_mul, map_one, map_zero] at hTrP hTrE
    simp only [map_mul, map_neg, map_sub] at hη
    linear_combination (tr (evalAtRoot c T Θ (Polynomial.derivative 𝓜.W))) * hη -
      (tr (evalAtRoot c x (Θ + η) 𝓜.W)) * hTrE +
      (tr (v e) * tr (evalAtRoot c T Θ (Polynomial.derivative 𝓜.W))) * hTrP +
      (tr (evalAtRoot c T Θ (Polynomial.derivative 𝓜.W)) * tr η) * hTrE
  have hUnitDerivW :
      IsUnit (((Polynomial.derivative (𝓜.W.map (evalParamsAndVars c x))).eval (Θ + η)).coeff 0) := by
    rw [Polynomial.derivative_map, Polynomial.eval_map]
    change IsUnit (WittVector.constantCoeff
      (evalAtRoot c x (Θ + η) (Polynomial.derivative 𝓜.W)))
    have h := eval_poly_sub_eval_mem_ideal (nilradical A) (WittVector.constantCoeff ∘ c)
      (x := WittVector.constantCoeff ∘ x) (x' := WittVector.constantCoeff ∘ T) h0 hNilDiff
      (Polynomial.derivative 𝓜.W)
    rw [← map_eval_poly, ← map_eval_poly] at h
    have hu := IsUnit.of_mul_eq_one_right (v e) he
    have := (mem_nilradical.1 h).isUnit_add_left_of_commute (hu.map WittVector.constantCoeff)
      (Commute.all _ _)
    rwa [add_sub_cancel] at this
  obtain ⟨theta3, hThetaAuxSpec, hThetaAuxEq⟩ := witt_root_lifting p A (m + 1) _ _ (Nat.succ_pos m) hW hUnitDerivW
  rw [Polynomial.eval_map] at hThetaAuxSpec
  refine ⟨theta3, fun f => d * evalAtRoot c x theta3 (𝓜.el f),
    ⟨IsUnit.of_mul_eq_one d hInvEq, hThetaAuxSpec, fun f => ?_⟩, fun f => ?_⟩
  · change evalParamsAndVars c x 𝓜.dl * (d * evalAtRoot c x theta3 (𝓜.el f)) =
      evalAtRoot c x theta3 (𝓜.el f)
    rw [← mul_assoc, hInvEq, one_mul]
  · rw [agree_iff_truncate_eq] at hdTrunc hThetaAuxEq ⊢
    have hTrEq : tr (evalAtRoot c x theta3 (𝓜.el f)) =
        tr (evalAtRoot c x (Θ + η) (𝓜.el f)) := by
      rw [map_eval_poly, map_eval_poly, hThetaAuxEq]
    have hinv' := congrArg tr (hinv f)
    have hPf := congrArg tr (hP.2.2 f)
    have hb' := congrArg tr hb
    simp only [map_mul, map_one] at hinv' hPf hb'
    rw [map_mul, hdTrunc, hTrEq]
    simp only [rho2, ← hx, map_mul, map_add, map_sub, map_one]
    linear_combination (-(tr (evalAtRoot c x (Θ + η) (𝓜.el f)) * (tr (v b) + tr η')) +
      tr (evalAtRoot c T Θ (𝓜.el f)) * tr (v b)) * hinv' + (-tr (v b)) * hPf +
      tr (v f) * hb'

end point

end ArithBounds.WittPerturbations
