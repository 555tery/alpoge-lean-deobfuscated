/- Reading edition
Studies generic polynomials with prescribed monomials, their homogeneity and tangent
minors, and shows a vanishing small integer relation can be replaced by one with a
nonvanishing partial derivative.
-/

import P.AdditionalResults.Z.ZilberPinkMathlibWrapperPart2

namespace IteratedDegreeBounds

open MvPolynomial NumberField Height Module Function Set

section
variable {ι σ R F : Type} [CommRing R] [CommRing F] [Algebra R F]

def IsBlockHomogeneous {B : Type} [DecidableEq B] (β : ι → B) (G : MvPolynomial ι R) : Prop :=
  ∃ k : B → ℕ, G.IsWeightedHomogeneous (fun l => Pi.single (β l) 1) k

noncomputable def residueRatio [Fintype ι] (x w : ι → F) (G : MvPolynomial ι R) : F :=
  ∑ l, w l * aeval x (pderiv l G)

structure HasFiniteDegreeSteps [Fintype ι] (f : σ → ι) (ρ : ι → MvPolynomial ι R) (x : ι → F) : Prop where
  zero : ∀ l ∉ range f, aeval x (ρ l) = 0
  unique : ∀ w : ι → F, (∀ s, w (f s) = 0) → (∀ l ∉ range f, residueRatio x w (ρ l) = 0) → w = 0

structure IsPolyBasis [Fintype ι] [DecidableEq σ] (f : σ → ι) (ρ : ι → MvPolynomial ι R) (x : ι →
    F) (v : σ → ι → F) :
    Prop where
  dual : ∀ s t, v s (f t) = if s = t then 1 else 0
  tangent : ∀ s, ∀ l ∉ range f, residueRatio x (v s) (ρ l) = 0

def restrictedTuple [Fintype σ] [DecidableEq σ] (v : σ → ι → F) (I : σ → ι) : F :=
  (Matrix.of fun s t => v s (I t)).det

noncomputable def stableLead {Z : Type} (z : Z → F) (G : MvPolynomial (Z ⊕ ι) ℤ) : MvPolynomial ι F :=
  aeval (Sum.elim (fun i => C (z i)) X) G

def glue2 {Z : Type} {r : ℕ} : Z ⊕ Fin r × ι → Option (Fin r) :=
  Sum.elim (fun _ => none) fun v => some v.1

def HasDenseRange (r k : ℕ) (f : σ → ι) (P : Set (ι → F)) : Prop :=
  ∀ S : Finset (MvPolynomial (Fin r × σ) F), ∑ H ∈ S, H.totalDegree ≤ k →
    (∀ H ∈ S, H ≠ 0 ∧ IsBlockHomogeneous Prod.fst H) →
    ∃ x : Fin r → ι → F, (∀ j, x j ∈ P) ∧ ∀ H ∈ S, eval (fun v => x v.1 (f v.2)) H ≠ 0

noncomputable def equation2 {d : ℕ} [Fintype σ] [DecidableEq σ] (f : σ → ι) (b : ι) (c : (Fin d →
    Option σ) → R) :
    MvPolynomial ι R := ∑ m, C (c m) * ∏ j, X ((m j).elim b f)

noncomputable def Lemmas2 (d : ℕ) [Fintype σ] [DecidableEq σ] (f : σ → ι) (b : ι) :
    MvPolynomial ((ι × (Fin d → Option σ)) ⊕ ι) ℤ :=
      ∑ m, X (.inl (b, m)) * ∏ j, X (.inr ((m j).elim b f))

end

end IteratedDegreeBounds

namespace IteratedDegreeBounds

open HeightFunctions MvPolynomial NumberField Height Module Function Set

variable {ι σ K L : Type} [Fintype σ] [DecidableEq σ] [Field K] [Field L] {d n : ℕ} {f : σ → ι}

private theorem eval_smul_of_isHomogeneous2 {G : MvPolynomial ι K} (hG : G.IsHomogeneous n) (κ : K) (x : ι → K) :
    eval (κ • x) G = κ ^ n * eval x G := by
  rw [eval_eq, eval_eq, Finset.mul_sum]
  refine Finset.sum_congr rfl fun α hα => ?_
  simp only [Pi.smul_apply, smul_eq_mul, mul_pow, Finset.prod_mul_distrib,
    Finset.prod_pow_eq_pow_sum,
    ← hG.degree_eq_sum_deg_support hα]
  ring

private theorem pderiv_genericPoly_eq_zero {b l : ι} (hl : l ≠ b) (hf : l ∉ range f) (c : (Fin d → Option σ) →
    L) :
    pderiv l (equation2 f b c) = 0 := by
  have h : equation2 f b c = rename (fun o : Option σ => o.elim b f) (∑ m, C (c m) * ∏ j,
    X (m j)) := by
    simp [equation2]
  refine pderiv_eq_zero_of_notMem_vars fun hWitness => ?_
  rw [h] at hWitness
  obtain ⟨_ | s, -, ho⟩ := mem_vars_rename _ _ hWitness
  exacts [hl ho.symm, hf ⟨s, ho⟩]

theorem universalPoly_small (hn : d + 1 ≤ n) (b : ι) : Small2 Sum.isLeft n (Lemmas2 d f b) := by
  classical
  refine ⟨⟨Pi.single true 1 + ∑ _j : Fin d, Pi.single false 1,
    IsWeightedHomogeneous.sum _ _ _ fun m _ =>
    (isWeightedHomogeneous_X ℤ _ _).mul (IsWeightedHomogeneous.prod _ _ _ fun j _ =>
      isWeightedHomogeneous_X ℤ _ _)⟩, ?_, fun α => ?_⟩
  · have h : (Lemmas2 d f b).IsHomogeneous (1 + ∑ _j : Fin d, 1) :=
      IsHomogeneous.sum _ _ _ fun m _ =>
        (isHomogeneous_X ℤ _).mul (IsHomogeneous.prod _ _ _ fun j _ => isHomogeneous_X ℤ _)
    refine h.totalDegree_le.trans ?_
    simpa [add_comm] using hn
  · let e : (Fin d → Option σ) → (ι × (Fin d → Option σ)) ⊕ ι →₀ ℕ := fun m =>
      Finsupp.single (.inl (b, m)) 1 + ∑ j, Finsupp.single (.inr ((m j).elim b f)) 1
    have he : Injective e := fun m m' h => by
      by_contra hm
      simpa [e, hm, Finsupp.finsetSum_apply] using DFunLike.congr_fun h (.inl (b, m'))
    have h : Lemmas2 d f b = ∑ m, monomial (e m) 1 := Finset.sum_congr rfl fun m _ => by
      simp only [e, X, ← monomial_sum_one, monomial_mul_monomial, mul_one]
    have h1 : (Finset.univ.filter fun m => e m = α).card ≤ 1 :=
      Finset.card_le_one.2 fun m hm m' hm' =>
      he ((Finset.mem_filter.1 hm).2.trans (Finset.mem_filter.1 hm').2.symm)
    rw [h, coeff_sum]
    simp only [coeff_monomial, Finset.sum_boole, Int.natAbs_natCast]
    omega

theorem specialize_universalPoly (ρ : ι → (Fin d → Option σ) → L) (b : ι) :
    stableLead (fun s : ι × _ => ρ s.1 s.2) (Lemmas2 d f b) = equation2 f b (ρ b) := by
  simp [stableLead, Lemmas2, equation2]

theorem genericPoly_isHomogeneous (b : ι) (c : (Fin d → Option σ) → L) :
    (equation2 f b c).IsHomogeneous d := by
  have h : (equation2 f b c).IsHomogeneous (∑ _j : Fin d, 1) :=
    IsHomogeneous.sum _ _ _ fun m _ => (IsHomogeneous.prod _ _ _ fun j _ =>
      isHomogeneous_X L _).C_mul _
  simpa using h

theorem map_genericPoly (i : L →+* K) (b : ι) (c : (Fin d → Option σ) → L) :
    map i (equation2 f b c) = equation2 f b fun m => i (c m) := by
  simp [equation2]

theorem nondegenerate_of_simple_roots [Fintype ι] {ρ : ι → (Fin d → Option σ) → L} {x : ι → L}
    (h : ∀ b ∉ range f, eval x (equation2 f b (ρ b)) = 0 ∧
      eval x (pderiv b (equation2 f b (ρ b))) ≠ 0) :
    HasFiniteDegreeSteps f (fun b => equation2 f b (ρ b)) x := by
  refine ⟨fun l hl => (h l hl).1, fun w hw hs => funext fun b => ?_⟩
  by_cases hb : b ∈ range f
  · obtain ⟨s, rfl⟩ := hb
    exact hw s
  · have h1 := hs b hb
    rw [residueRatio, Finset.sum_eq_single b (fun l _ hl => ?_) (by simp)] at h1
    · exact (mul_eq_zero.1 h1).resolve_right (h b hb).2
    · by_cases hl' : l ∈ range f
      · obtain ⟨s, rfl⟩ := hl'
        rw [hw, zero_mul]
      · rw [pderiv_genericPoly_eq_zero hl hl', map_zero, mul_zero]

theorem minors_eq_det_smul_tangentMinors [Fintype ι] (i : L →+* K) {ρ : ι → (Fin d → Option σ) → L} {x : ι →
    L} {κ : K}
    (hκ : κ ≠ 0) (h : ∀ b ∉ range f, eval x (equation2 f b (ρ b)) = 0 ∧
      eval x (pderiv b (equation2 f b (ρ b))) ≠ 0)
    {v : σ → ι → L} (hWitness : IsPolyBasis f (fun b => equation2 f b (ρ b)) x v) (T : Matrix ι σ K)
    (hT : ∀ b ∉ range f, ∀ j, ∑ l, eval (κ • (i ∘ x)) (pderiv l (equation2 f b fun m =>
      i (ρ b m))) * T l j = 0) :
    (fun I : σ → ι => (T.submatrix I id).det) = (T.submatrix f id).det • (i ∘ restrictedTuple v) := by
  have key : ∀ {G : MvPolynomial ι L} {k : ℕ}, G.IsHomogeneous k →
      eval (κ • (i ∘ x)) (map i G) = κ ^ k * i (eval x G) := fun {G k} hG => by
    rw [eval_smul_of_isHomogeneous2 (hG.map i), eval_map, eval₂_comp]
  have hd : ∀ b l, eval (κ • (i ∘ x)) (pderiv l (equation2 f b fun m => i (ρ b m))) =
      κ ^ (d - 1) * i (eval x (pderiv l (equation2 f b (ρ b)))) := fun b l => by
    rw [← map_genericPoly, pderiv_map, key (genericPoly_isHomogeneous b (ρ b)).pderiv]
  have hs : HasFiniteDegreeSteps f (fun b => equation2 f b fun m => i (ρ b m)) (κ • (i ∘ x)) :=
    nondegenerate_of_simple_roots (ρ := fun b m => i (ρ b m)) fun b hb => ⟨by
      rw [← map_genericPoly, key (genericPoly_isHomogeneous b (ρ b)), (h b hb).1, map_zero, mul_zero], by
      rw [hd]
      exact mul_ne_zero (pow_ne_zero _ hκ) ((map_ne_zero i).2 (h b hb).2)⟩
  have hT' : ∀ j l, T l j = ∑ s, T (f s) j * i (v s l) := fun j l => by
    refine sub_eq_zero.1 (congrFun (hs.unique (fun l => T l j - ∑ s, T (f s) j * i (v s l))
      (fun t => ?_) fun b hb => ?_) l)
    · simp [hWitness.dual, apply_ite i]
    · have h1 : ∀ s, ∑ l, i (v s l) * i (eval x (pderiv l (equation2 f b (ρ b)))) = 0 := fun s => by
        simpa [residueRatio] using congrArg i (hWitness.tangent s b hb)
      have h2 := hT b hb j
      simp only [residueRatio, aeval_eq_eval, hd] at h2 ⊢
      calc _ = ∑ l, κ ^ (d - 1) * i (eval x (pderiv l (equation2 f b (ρ b)))) * T l j -
            ∑ s, T (f s) j * κ ^ (d - 1) * ∑ l,
              i (v s l) * i (eval x (pderiv l (equation2 f b (ρ b)))) := by
            simp only [sub_mul, Finset.sum_sub_distrib, Finset.sum_mul, Finset.mul_sum]
            rw [Finset.sum_comm]
            congr 1
            · exact Finset.sum_congr rfl fun l _ => mul_comm _ _
            · exact Finset.sum_congr rfl fun s _ => Finset.sum_congr rfl fun l _ => by ring
        _ = 0 := by simp [h1, h2]
  funext I
  have h3 : T.submatrix I id = (i.mapMatrix (Matrix.of fun s t =>
    v s (I t))).transpose * T.submatrix f id := by
    ext a j
    rw [Matrix.submatrix_apply, id, hT', Matrix.mul_apply]
    exact Finset.sum_congr rfl fun s _ => mul_comm _ _
  rw [h3, Matrix.det_mul, Matrix.det_transpose, ← RingHom.map_det, mul_comm]
  rfl

end IteratedDegreeBounds

namespace IteratedDegreeBounds

open HeightFunctions MvPolynomial NumberField Height Module Function Set

variable {ι ι' σ B B' Z R F : Type} [DecidableEq B] [DecidableEq B'] [CommRing R] [CommRing F]
    [Algebra R F]

omit [Algebra R F] in
private theorem eval2_isWeightedHomogeneous {M M' : Type} [AddCommMonoid M] [AddCommMonoid M'] {w : ι →
    M} {w' : ι' → M'}
    (T : M →+ M') (g : R →+* F) {h : ι → MvPolynomial ι' F} (hh : ∀ l,
      (h l).IsWeightedHomogeneous w' (T (w l)))
    {G : MvPolynomial ι R} {k : M} (hG : G.IsWeightedHomogeneous w k) :
    (eval₂ (C.comp g) h G).IsWeightedHomogeneous w' (T k) := by
  refine IsWeightedHomogeneous.sum _ _ _ fun d hd => ?_
  rw [← hG (mem_support_iff.1 hd), Finsupp.weight_apply, Finsupp.sum, map_sum]
  refine IsWeightedHomogeneous.C_mul (IsWeightedHomogeneous.prod _ _ _ fun l _ => ?_) _
  rw [map_nsmul]
  exact (hh l).pow _

theorem structure_constant_bound_mono {β : ι → B} {m n : ℕ} {G : MvPolynomial ι ℤ} (h : Small2 β m G) (hn : m ≤ n) :
    Small2 β n G :=
  ⟨h.1, h.2.1.trans hn, fun α => (h.2.2 α).trans hn⟩

theorem IsBlockHomogeneous.rename [Fintype B] {β : ι → B} {β' : ι' → B'} {φ : ι → ι'} (ψ : B → B') (hφ : ∀ l,
    β' (φ l) = ψ (β l))
    {G : MvPolynomial ι R} (h : IsBlockHomogeneous β G) : IsBlockHomogeneous β' (rename φ G) := by
  obtain ⟨k, hk⟩ := h
  let T : (B → ℕ) →ₗ[ℕ] B' → ℕ := Fintype.linearCombination ℕ fun b => Pi.single (ψ b) 1
  refine ⟨T k, ?_⟩
  rw [rename_eq_aeval, aeval_def, algebraMap_eq]
  refine eval2_isWeightedHomogeneous T.toAddMonoidHom (RingHom.id R) (fun l => ?_) hk
  rw [show T.toAddMonoidHom (Pi.single (β l) 1) = Pi.single (β' (φ l)) 1 by simp [T, hφ]]
  exact isWeightedHomogeneous_X R _ (φ l)

omit [Algebra R F] in
theorem IsBlockHomogeneous.map {β : ι → B} (φ : R →+* F) {G : MvPolynomial ι R} (h : IsBlockHomogeneous β G) :
    IsBlockHomogeneous β (map φ G) := by
  obtain ⟨k, hk⟩ := h
  refine ⟨k, fun d hd => hk fun e => hd ?_⟩
  rw [coeff_map, e, map_zero]

theorem blockHomogeneous_unit_iff {G : MvPolynomial ι R} : IsBlockHomogeneous (fun _ => ()) G ↔ ∃ k, G.IsHomogeneous k := by
  have key (d : ι →₀ ℕ) :
    Finsupp.weight (fun _ => (Pi.single () 1 : Unit → ℕ)) d () = Finsupp.weight 1 d := by
    simp [Finsupp.weight_apply, Finsupp.sum]
  refine ⟨fun ⟨k, hk⟩ => ⟨k (), fun d hd => ?_⟩, fun ⟨k, hk⟩ => ⟨fun _ => k, fun d hd =>
    funext fun _ => ?_⟩⟩
  · rw [← key, hk hd]
  · exact (key d).trans (hk hd)

theorem small_rename_of_injective [Fintype B] {β : ι → B} {β' : ι' → B'} {φ : ι → ι'} (ψ : B → B') (hφ : ∀ l,
    β' (φ l) = ψ (β l))
    (hi : Injective φ) {n : ℕ} {G : MvPolynomial ι ℤ} (h : Small2 β n G) :
      Small2 β' n (rename φ G) := by
  refine ⟨IsBlockHomogeneous.rename ψ hφ h.1, (totalDegree_rename_le φ G).trans h.2.1, fun α => ?_⟩
  by_cases e : ∃ u : ι →₀ ℕ, u.mapDomain φ = α
  · obtain ⟨u, rfl⟩ := e
    rw [coeff_rename_mapDomain φ hi]
    exact h.2.2 u
  · rw [coeff_rename_eq_zero φ G α fun u hu => absurd ⟨u, hu⟩ e]
    exact Nat.zero_le n

private theorem derivAlong_C [Fintype ι] (x w : ι → F) (c : R) : residueRatio x w (C c) = 0 := by
  simp [residueRatio]

private theorem derivAlong_add [Fintype ι] (x w : ι → F) (p q : MvPolynomial ι R) :
    residueRatio x w (p + q) = residueRatio x w p + residueRatio x w q := by
  simp [residueRatio, mul_add, Finset.sum_add_distrib]

private theorem slope_mul_block_matrix [Fintype ι] (x w : ι → F) (p q : MvPolynomial ι R) :
    residueRatio x w (p * q) = aeval x p * residueRatio x w q + aeval x q * residueRatio x w p := by
  simp only [residueRatio, Derivation.leibniz, smul_eq_mul, map_add, map_mul, Finset.mul_sum,
    ← Finset.sum_add_distrib]
  exact Finset.sum_congr rfl fun l _ => by ring

private theorem derivAlong_X [Fintype ι] (x w : ι → F) (l : ι) :
    residueRatio x w (X l : MvPolynomial ι R) = w l := by
  classical
  simp [residueRatio, pderiv_X, Pi.single_apply, apply_ite (aeval x)]

theorem derivAlong_rename [Fintype ι] [Fintype ι'] (φ : ι → ι') (x w : ι' → F) (G : MvPolynomial ι R) :
    residueRatio x w (rename φ G) = residueRatio (x ∘ φ) (w ∘ φ) G := by
  induction G using MvPolynomial.induction_on with
  | C c => rw [rename_C, derivAlong_C, derivAlong_C]
  | add p q hp hq => rw [map_add, derivAlong_add, derivAlong_add, hp, hq]
  | mul_X p l hp => simp [slope_mul_block_matrix, derivAlong_X, hp, aeval_rename]

theorem aeval_specialize3 (z : Z → F) (x : ι → F) (G : MvPolynomial (Z ⊕ ι) ℤ) :
    aeval x (stableLead z G) = aeval (Sum.elim z x) G := by
  induction G using MvPolynomial.induction_on with
  | C c => simp [stableLead]
  | add p q hp hq => simpa [stableLead] using congrArg₂ (· + ·) hp hq
  | mul_X p l hp =>
    unfold stableLead at hp ⊢
    rw [map_mul, map_mul, map_mul, hp]
    cases l <;> simp

theorem derivAlong_specialize [Fintype Z] [Fintype ι] (z : Z → F) (x w : ι → F) (G : MvPolynomial (Z ⊕ ι) ℤ) :
    residueRatio x w (stableLead z G) = residueRatio (Sum.elim z x) (Sum.elim 0 w) G := by
  induction G using MvPolynomial.induction_on with
  | C c => rw [stableLead, aeval_C, MvPolynomial.algebraMap_apply, derivAlong_C, derivAlong_C]
  | add p q hp hq =>
    unfold stableLead at hp hq ⊢
    rw [map_add, derivAlong_add, derivAlong_add, hp, hq]
  | mul_X p l hp =>
    have e := aeval_specialize3 z x p
    unfold stableLead at hp e ⊢
    rw [map_mul, slope_mul_block_matrix, slope_mul_block_matrix, hp, e, derivAlong_X, aeval_X]
    cases l <;> simp [derivAlong_C, derivAlong_X]

theorem totalDegree_specialize_le2 (z : Z → F) (G : MvPolynomial (Z ⊕ ι) ℤ) :
    (stableLead z G).totalDegree ≤ G.totalDegree := by
  rw [stableLead, aeval_def, eval₂_eq]
  refine totalDegree_finsetSum_le fun d hd => (totalDegree_mul _ _).trans ?_
  rw [MvPolynomial.algebraMap_apply, totalDegree_C, zero_add]
  refine (totalDegree_finsetProd _ _).trans (le_trans (Finset.sum_le_sum fun l _ =>
    ?_) (le_totalDegree hd))
  refine (totalDegree_pow _ _).trans (mul_le_of_le_one_right' ?_)
  cases l with
  | inl i => simp
  | inr i => exact (isHomogeneous_X F i).totalDegree_le

theorem IsBlockHomogeneous.stableLead {r : ℕ} (z : Z → F) {G : MvPolynomial (Z ⊕ Fin r × ι) ℤ}
    (h : IsBlockHomogeneous glue2 G) :
    IsBlockHomogeneous Prod.fst (stableLead z G) := by
  obtain ⟨k, hk⟩ := h
  let T : (Option (Fin r) → ℕ) →+ Fin r → ℕ := (LinearMap.funLeft ℕ ℕ some).toAddMonoidHom
  refine ⟨T k, ?_⟩
  rw [IteratedDegreeBounds.stableLead, aeval_def, Subsingleton.elim (algebraMap ℤ _) (C.comp (Int.castRingHom F))]
  refine eval2_isWeightedHomogeneous T (Int.castRingHom F) (fun l => ?_) hk
  cases l with
  | inl i =>
    rw [show T (Pi.single (glue2 (.inl i : Z ⊕ Fin r × ι)) 1) = 0 from
      funext fun j => by simp [T, glue2, LinearMap.funLeft_apply]]
    exact isWeightedHomogeneous_C _ (z i)
  | inr v =>
    rw [show T (Pi.single (glue2 (.inr v : Z ⊕ Fin r × ι)) 1) = Pi.single v.1 1 from
      funext fun j => by simp [T, glue2, LinearMap.funLeft_apply, Pi.single_apply]]
    exact isWeightedHomogeneous_X F _ v

end IteratedDegreeBounds

namespace IteratedDegreeBounds

open HeightFunctions MvPolynomial NumberField Height Module Function Set

variable {α τ F : Type} [Field F] [CharZero F] {a : ℕ}

private theorem coeff_coeff_specialize_X (H : MvPolynomial (α ⊕ τ) ℤ) (β : α →₀ ℕ) (γ : τ →₀ ℕ) :
    ((stableLead (X : α → MvPolynomial α ℤ) H).coeff γ).coeff β = H.coeff (β.sumElim γ) := by
  classical
  induction H using MvPolynomial.induction_on' with
  | add p q hp hq => simp [← hp, ← hq, stableLead]
  | monomial m c =>
    obtain ⟨β', γ', rfl⟩ : ∃ (β' : α →₀ ℕ) (γ' : τ →₀ ℕ), m = β'.sumElim γ' :=
      ⟨_, _, (Finsupp.comapDomain_sumElim_comapDomain m).symm⟩
    have e : stableLead (X : α → MvPolynomial α ℤ) (monomial (β'.sumElim γ') c) = monomial γ'
      (monomial β' c) := by
      rw [stableLead, aeval_monomial, Finsupp.prod_sumElim, monomial_eq, monomial_eq, map_mul,
        map_finsuppProd, mul_assoc]
      simp [comp_def]
    have i : β'.sumElim γ' = β.sumElim γ ↔ β' = β ∧ γ' = γ := by simp [Finsupp.ext_iff]
    simp only [e, coeff_monomial, i]
    by_cases hγ : γ' = γ <;> simp [hγ, coeff_monomial]

omit [CharZero F] in
private theorem coeff_specialize_eq_aeval (z : α → F) (H : MvPolynomial (α ⊕ τ) ℤ) (γ : τ →₀ ℕ) :
    (stableLead z H).coeff γ = aeval z ((stableLead (X : α → MvPolynomial α ℤ) H).coeff γ) := by
  have e : stableLead z H =
      map (aeval z : MvPolynomial α ℤ →ₐ[ℤ] F).toRingHom (stableLead (X : α → MvPolynomial α ℤ) H) := by
    induction H using MvPolynomial.induction_on with
    | C c => simp [stableLead]
    | add p q hp hq => simp only [stableLead, map_add] at hp hq ⊢; rw [hp, hq]
    | mul_X p l hp =>
      simp only [stableLead, map_mul] at hp ⊢
      rw [hp]
      cases l <;> simp
  rw [e, coeff_map]
  rfl

private theorem exists_low_derivative_nonvanishing {z : α → F} (k : ℕ) (hk : k ≤ a) {b : ℕ}
    {G : MvPolynomial α ℤ} (h0 : G ≠ 0)
    (hG : G.IsHomogeneous k) (hb : ∀ m, (G.coeff m).natAbs ≤ b) (hz : aeval z G = 0) :
    ∃ (j : ℕ) (G' : MvPolynomial α ℤ), j ≤ k ∧ G'.IsHomogeneous j ∧
      (∀ m, (G'.coeff m).natAbs ≤ b * a ^ k) ∧
      aeval z G' = 0 ∧ ∃ s, aeval z (pderiv s G') ≠ 0 := by
  classical
  induction k generalizing b G with
  | zero =>
    rw [← totalDegree_zero_iff_isHomogeneous, totalDegree_eq_zero_iff_eq_C] at hG
    rw [hG, aeval_C, eq_intCast, Int.cast_eq_zero] at hz
    exact absurd (by rw [hG, hz, map_zero]) h0
  | succ k ih =>
    by_cases h : ∃ s, aeval z (pderiv s G) ≠ 0
    · exact ⟨_, G, le_rfl, hG, fun m => (hb m).trans (Nat.le_mul_of_pos_right _ (pow_pos (by
        omega) _)), hz, h⟩
    obtain ⟨m, hm⟩ := exists_coeff_ne_zero h0
    have hd : m.degree = k + 1 := by_contra fun n => hm (hG.coeff_eq_zero n)
    obtain ⟨s, hs⟩ : ∃ s, m s ≠ 0 := by
      by_contra! n
      simp [show m = 0 from Finsupp.ext n] at hd
    have e : m - Finsupp.single s 1 + Finsupp.single s 1 = m :=
      tsub_add_cancel_of_le (Finsupp.single_le_iff.2 (Nat.one_le_iff_ne_zero.2 hs))
    have h1 : pderiv s G ≠ 0 := fun n => by
      have := coeff_pderiv (i := s) G (m - Finsupp.single s 1)
      rw [n, e] at this
      exact mul_ne_zero hm (by positivity) this.symm
    have h2 (n) : ((pderiv s G).coeff n).natAbs ≤ b * a := by
      rw [coeff_pderiv, Int.natAbs_mul]
      by_cases hn : G.coeff (n + Finsupp.single s 1) = 0
      · simp [hn]
      · have d : (n + Finsupp.single s 1).degree = k + 1 :=
          by_contra fun d => hn (hG.coeff_eq_zero d)
        have := Finsupp.le_degree s (n + Finsupp.single s 1)
        rw [Finsupp.add_apply, Finsupp.single_eq_same] at this
        exact Nat.mul_le_mul (hb _) (by omega)
    obtain ⟨j, G', hj, r₁, r₂, r₃⟩ := ih (by omega) h1 hG.pderiv h2 (not_not.1 fun n => h ⟨s, n⟩)
    exact ⟨j, G', by omega, r₁, fun n => (r₂ n).trans_eq (by ring), r₃⟩

omit [CharZero F] in
theorem exists_small_relation_of_specialize_zero {z : α → F} {H : MvPolynomial (α ⊕ τ) ℤ} (h0 : H ≠ 0)
    (hs : Small2 (fun _ => ()) a H)
    (hz : stableLead z H = 0) : ∃ G : MvPolynomial α ℤ, G ≠ 0 ∧ Small2 (fun _ => ()) a G ∧
      aeval z G = 0 := by
  obtain ⟨m, hm⟩ := exists_coeff_ne_zero h0
  obtain ⟨β, γ, rfl⟩ : ∃ (β : α →₀ ℕ) (γ : τ →₀ ℕ), m = β.sumElim γ :=
    ⟨_, _, (Finsupp.comapDomain_sumElim_comapDomain m).symm⟩
  obtain ⟨k, hk⟩ := blockHomogeneous_unit_iff.1 hs.1
  have deg (n : α →₀ ℕ) : (n.sumElim γ).degree = n.degree + γ.degree := by
    simp [Finsupp.sumElim_eq_add]
  have hom : ((stableLead (X : α → MvPolynomial α ℤ) H).coeff γ).IsHomogeneous β.degree := fun n hn => by
    rw [coeff_coeff_specialize_X] at hn
    have h₁ : (n.sumElim γ).degree = k := by_contra fun d => hn (hk.coeff_eq_zero d)
    have h₂ : (β.sumElim γ).degree = k := by_contra fun d => hm (hk.coeff_eq_zero d)
    rw [deg] at h₁ h₂
    exact (DFunLike.congr_fun Finsupp.degree_eq_weight_one n).symm.trans (by omega)
  refine ⟨(stableLead X H).coeff γ, fun n => hm (by rw [← coeff_coeff_specialize_X, n]; rfl),
    ⟨blockHomogeneous_unit_iff.2 ⟨_, hom⟩, hom.totalDegree_le.trans ?_, fun n => ?_⟩, by
      rw [← coeff_specialize_eq_aeval, hz]; rfl⟩
  · have h₂ : (β.sumElim γ).degree = k := by_contra fun d => hm (hk.coeff_eq_zero d)
    have := hs.2.1
    rw [hk.totalDegree h0, ← h₂, deg] at this
    omega
  · rw [coeff_coeff_specialize_X]
    exact hs.2.2 _

theorem exists_small_relation_nonsingular {z : α → F} {G : MvPolynomial α ℤ} (h0 : G ≠ 0) (hs : Small2 (fun _ =>
    ()) a G)
    (hz : aeval z G = 0) : ∃ G' : MvPolynomial α ℤ, Small2 (fun _ => ()) (a ^ (a + 1)) G' ∧
      aeval z G' = 0 ∧
      ∃ s, aeval z (pderiv s G') ≠ 0 := by
  obtain ⟨k, hk⟩ := blockHomogeneous_unit_iff.1 hs.1
  have hKLeA : k ≤ a := hk.totalDegree h0 ▸ hs.2.1
  obtain ⟨m, hm⟩ := exists_coeff_ne_zero h0
  have a1 : 0 < a := (Int.natAbs_pos.2 hm).trans_le (hs.2.2 m)
  obtain ⟨j, G', hj, r₁, r₂, r₃⟩ := exists_low_derivative_nonvanishing k hKLeA h0 hk hs.2.2 hz
  refine ⟨G', ⟨blockHomogeneous_unit_iff.2 ⟨j, r₁⟩, r₁.totalDegree_le.trans ((hj.trans hKLeA).trans ?_), fun n =>
    (r₂ n).trans ?_⟩, r₃⟩
  · exact Nat.le_self_pow (Nat.succ_ne_zero a) a
  · rw [← pow_succ']
    exact Nat.pow_le_pow_right a1 (by omega)

end IteratedDegreeBounds
