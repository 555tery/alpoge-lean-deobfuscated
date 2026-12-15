/- Reading edition
Constructs a universal polynomial with variable coefficients, controls its size under
repeated differentiation, and proves compatibility with coefficient substitution and
injective renaming.
-/

import P.Arithmetic.C.CharpolyTangentHeightDescent

noncomputable section
namespace ArithmeticCore.UniformExplicitBoundsForm
open MvPolynomial ArithmeticCore.V ArithmeticCore.V.Vojta
open ArithmeticCore.V.HeightBounds3.SubstMap (subst)
open StatementData (ht)
open Fintype (card)

private def coeffNorm {σ : Type} (P : MvPolynomial σ ℤ) : ℕ := ∑ a ∈ P.support, (P.coeff a).natAbs

private theorem coeff_norm_eq_sum_of_support_subset {σ : Type} (P : MvPolynomial σ ℤ) (s : Finset (σ →₀ ℕ))
    (h : P.support ⊆ s) :
    coeffNorm P = ∑ a ∈ s, (P.coeff a).natAbs :=
  Finset.sum_subset h fun a _ ha => by simp [notMem_support_iff.mp ha]

private theorem coeff_norm_add_le {σ : Type} (P Q : MvPolynomial σ ℤ) : coeffNorm (P + Q) ≤
    coeffNorm P + coeffNorm Q := by
  classical
  rw [coeff_norm_eq_sum_of_support_subset (P + Q) _ support_add, coeff_norm_eq_sum_of_support_subset P (P.support ∪ Q.support)
    Finset.subset_union_left, coeff_norm_eq_sum_of_support_subset Q
        (P.support ∪ Q.support) Finset.subset_union_right,
    ← Finset.sum_add_distrib]
  exact Finset.sum_le_sum fun a _ => by simpa using Int.natAbs_add_le (P.coeff a) (Q.coeff a)

private theorem coeff_norm_sum_le {σ ι : Type} (s : Finset ι) (f : ι → MvPolynomial σ ℤ) :
    coeffNorm (∑ i ∈ s, f i) ≤ ∑ i ∈ s, coeffNorm (f i) := by
  classical
  induction s using Finset.induction_on with
  | empty => simp [coeffNorm]
  | insert i s hi ih =>
    rw [Finset.sum_insert hi, Finset.sum_insert hi]
    exact (coeff_norm_add_le _ _).trans (Nat.add_le_add_left ih _)

private theorem coeff_norm_monomial {σ : Type} (m : σ →₀ ℕ) (c : ℤ) : coeffNorm (monomial m c) =
    c.natAbs := by
  classical
  by_cases hc : c = 0
  · simp [hc, coeffNorm]
  · simp [coeffNorm, support_monomial, hc]

private theorem coeff_norm_rename_le {σ τ : Type} (e : σ → τ) (P : MvPolynomial σ ℤ) :
    coeffNorm (rename e P) ≤ coeffNorm P := by
  conv_lhs => rw [P.as_sum]
  rw [map_sum]
  refine (coeff_norm_sum_le _ _).trans (Finset.sum_le_sum fun a _ => ?_)
  rw [rename_monomial, coeff_norm_monomial]

private theorem total_degree_pderiv_le {σ : Type} (P : MvPolynomial σ ℤ) (i : σ) :
    (pderiv i P).totalDegree ≤ P.totalDegree := by
  classical
  conv_lhs => rw [P.as_sum]
  rw [map_sum]
  refine (totalDegree_finsetSum _ _).trans (Finset.sup_le fun a ha => ?_)
  rw [pderiv_monomial]
  refine (totalDegree_monomial_le _ _).trans (le_trans ?_ (le_totalDegree ha))
  exact Finset.sum_le_sum_of_subset_of_nonneg Finsupp.support_tsub
      (fun _ _ _ => Nat.zero_le _) |>.trans'
    (Finset.sum_le_sum fun j _ => by simp)

private theorem coeff_norm_pderiv_le {σ : Type} (P : MvPolynomial σ ℤ) (i : σ) :
    coeffNorm (pderiv i P) ≤ P.totalDegree * coeffNorm P := by
  classical
  conv_lhs => rw [P.as_sum]
  rw [map_sum]
  refine (coeff_norm_sum_le _ _).trans ?_
  rw [coeffNorm, Finset.mul_sum]
  refine Finset.sum_le_sum fun a ha => ?_
  rw [pderiv_monomial, coeff_norm_monomial, Int.natAbs_mul, Int.natAbs_natCast, mul_comm]
  exact Nat.mul_le_mul_right _ ((monomial_le_degreeOf i ha).trans (degreeOf_le_totalDegree P i))

private theorem bounded_mono134 {σ : Type} {b b' : ℕ} {P : MvPolynomial σ ℤ} (h : b ≤ b')
    (hP : Bounded2 b P) :
    Bounded2 b' P :=
  ⟨hP.1.trans h, hP.2.trans (Nat.pow_le_pow_right (by norm_num) h)⟩

private theorem bounded_rename30 {σ τ : Type} {b : ℕ} (e : σ → τ) {P : MvPolynomial σ ℤ}
    (h : Bounded2 b P) :
    Bounded2 b (rename e P) :=
  ⟨(totalDegree_rename_le e P).trans h.1, (coeff_norm_rename_le e P).trans h.2⟩

private theorem iterated_pderiv_bounds {σ : Type} {b D : ℕ} {P : MvPolynomial σ ℤ} (hP : Bounded2 b P)
    (hD : P.totalDegree ≤ D) (ℓ : List σ) :
    (ℓ.foldr (fun i Q => pderiv i Q) P).totalDegree ≤ D ∧
      Bounded2 (b + ℓ.length * D) (ℓ.foldr (fun i Q => pderiv i Q) P) := by
  induction ℓ with
  | nil => exact ⟨hD, by simpa using hP⟩
  | cons i ℓ ih =>
    obtain ⟨h1, h2, h3⟩ := ih
    simp only [List.foldr_cons, List.length_cons]
    refine ⟨(total_degree_pderiv_le _ i).trans h1, (total_degree_pderiv_le _ i).trans (h2.trans ?_),
      (coeff_norm_pderiv_le _ i).trans ?_⟩
    · exact Nat.add_le_add_left (Nat.mul_le_mul_right _ (Nat.le_succ _)) _
    · calc _ ≤ 2 ^ D * 2 ^ (b + ℓ.length * D) := Nat.mul_le_mul (h1.trans Nat.lt_two_pow_self.le) h3
        _ = 2 ^ (b + (ℓ.length + 1) * D) := by rw [← pow_add]; congr 1; ring

private def stageExponent {s g : ℕ} (E : Fin s → Fin (g + 1)) : Fin s →₀ ℕ :=
  Finsupp.equivFunOnFinite.symm fun i => (E i : ℕ)

private def universalPolynomial (γ : Type) {σ : Type} {s : ℕ} (e : Fin s → σ) (g : ℕ) :
    MvPolynomial ((γ ⊕ (Fin s → Fin (g + 1))) ⊕ σ) ℤ :=
  ∑ E, X (Sum.inl (Sum.inr E)) * rename (Sum.inr ∘ e) (monomial (stageExponent E) 1)

private theorem sum_bounded_monomials_eq {K : Type} [CommRing K] {s g : ℕ} (P : MvPolynomial (Fin s) K)
    (hP : P.totalDegree ≤ g) : ∑ E : Fin s → Fin (g + 1),
        monomial (stageExponent E) (P.coeff (stageExponent E)) = P := by
  classical
  have hinj : Function.Injective (stageExponent (s := s) (g := g)) := fun E E' h =>
    funext fun i => Fin.ext (by simpa [stageExponent] using DFunLike.congr_fun h i)
  rw [← Finset.sum_image (f := fun d => monomial d (P.coeff d)) fun E _ E' _ h => hinj h]
  conv_rhs => rw [P.as_sum]
  refine (Finset.sum_subset (fun d hd => ?_) fun d _ hd => ?_).symm
  · have hd' : ∀ i, d i < g + 1 := fun i =>
      Nat.lt_succ_of_le ((Finsupp.le_degree i d).trans ((le_totalDegree hd).trans hP))
    exact Finset.mem_image.2 ⟨fun i => ⟨d i, hd' i⟩, Finset.mem_univ _, by ext i; simp [stageExponent]⟩
  · simp [notMem_support_iff.1 hd]

private theorem subst_universal_polynomial {K γ σ : Type} [CommRing K] {s g : ℕ} (c : γ → K)
    (e : Fin s → σ)
    (P : MvPolynomial (Fin s) K) (hP : P.totalDegree ≤ g) :
    subst (Sum.elim c fun E => P.coeff (stageExponent E)) (universalPolynomial γ e g) = rename e P := by
  conv_rhs => rw [← sum_bounded_monomials_eq P hP]
  simp only [subst, universalPolynomial, map_sum, map_mul, aeval_X, aeval_rename, Sum.elim_inl,
      Sum.elim_inr]
  refine Finset.sum_congr rfl fun E _ => ?_
  simp [monomial_eq, Function.comp_def]

private theorem universal_polynomial_degree_le {γ σ : Type} {s g : ℕ} (e : Fin s → σ) :
    (universalPolynomial γ e g).totalDegree ≤ s * g + 1 := by
  refine totalDegree_finsetSum_le fun E _ => (totalDegree_mul _ _).trans ?_
  rw [totalDegree_X, add_comm]
  refine Nat.add_le_add_right ((totalDegree_rename_le _ _).trans
      ((totalDegree_monomial_le _ _).trans ?_)) 1
  rw [Finsupp.sum_fintype _ _ (fun _ => rfl)]
  calc ∑ i, id (stageExponent E i) ≤ ∑ _i : Fin s, g :=
        Finset.sum_le_sum fun i _ => by simpa [stageExponent] using Nat.lt_succ_iff.1 (E i).2
    _ = s * g := by simp

private theorem universal_polynomial_bound {γ σ : Type} {s g : ℕ} (e : Fin s → σ) :
    Bounded2 ((g + 1) ^ s + (s * g + 1)) (universalPolynomial γ e g) := by
  refine ⟨(universal_polynomial_degree_le e).trans (Nat.le_add_left _ _), ?_⟩
  have h : coeffNorm (universalPolynomial γ e g) ≤ (g + 1) ^ s :=
    calc _ ≤ ∑ assignment3 : Fin s → Fin (g + 1), 1 :=
          (coeff_norm_sum_le _ _).trans (Finset.sum_le_sum fun E _ => by
            rw [rename_monomial, X, monomial_mul_monomial, one_mul, coeff_norm_monomial]; simp)
      _ = (g + 1) ^ s := by simp
  exact h.trans ((Nat.lt_two_pow_self).le.trans
      (Nat.pow_le_pow_right two_pos (Nat.le_add_right _ _)))

private theorem subst_pderiv {α β F : Type} [CommRing F] (c : α → F) (i : β)
    (P : MvPolynomial (α ⊕ β) ℤ) :
    subst c (pderiv (Sum.inr i) P) = pderiv i (subst c P) := by
  classical
  simp only [subst]
  induction P using MvPolynomial.induction_on with
  | C a => simp
  | add p q hp hq => simp [hp, hq]
  | mul_X p v hp =>
    rcases v with a | b
    · simp [hp]
    · by_cases hb : b = i
      · subst hb; simp [hp]
      · simp [hp, hb]

private theorem subst_iterated_pderiv {α β F : Type} [CommRing F] (c : α → F) (ℓ : List β)
    (P : MvPolynomial (α ⊕ β) ℤ) :
    subst c (ℓ.foldr (fun i Q => pderiv (Sum.inr i) Q) P) =
        ℓ.foldr (fun i Q => pderiv i Q) (subst c P) := by
  induction ℓ with
  | nil => rfl
  | cons i ℓ ih => simp only [List.foldr_cons]; rw [subst_pderiv, ih]

private theorem rename_iterated_pderiv {α β R : Type} [CommRing R] {f : α → β}
    (hf : Function.Injective f)
    (ℓ : List α) (P : MvPolynomial α R) :
    rename f (ℓ.foldr (fun i Q => pderiv i Q) P) =
        (ℓ.map f).foldr (fun i Q => pderiv i Q) (rename f P) := by
  induction ℓ with
  | nil => rfl
  | cons i ℓ ih => simp only [List.foldr_cons, List.map_cons]; rw [← ih, pderiv_rename hf]

private theorem subst_rename_extra_parameters {γ δ ι F : Type} [CommRing F] (c : γ → F) (d : δ → F)
    (P : MvPolynomial (γ ⊕ ι) ℤ) : subst (Sum.elim c d) (rename (Sum.map Sum.inl id) P) =
        subst c P := by
  simp only [subst, aeval_rename]
  congr 2
  funext k
  rcases k with k | k <;> rfl

private theorem power_sum_bounds_of_le {g s d : ℕ} (hs : 1 ≤ s) (hs2 : s ≤ d) :
    g + (g + 1) ^ s ≤ (g + 2) ^ (d + 3) ∧ (g + 1) ^ s + (s * g + 1) * (g + 1) ≤
        (g + 2) ^ (d + 3) := by
  set m := g + 2 with hm
  have hTwoLeM : 2 ≤ m := by omega
  have hM : m ^ (d + 3) = m ^ (d + 2) * m := pow_succ _ _
  have h1 : (g + 1) ^ s ≤ m ^ (d + 2) :=
    (Nat.pow_le_pow_left (by omega) s).trans (Nat.pow_le_pow_right (by omega) (by omega))
  have hsLeMPow : s ≤ m ^ s := Nat.lt_two_pow_self.le.trans (Nat.pow_le_pow_left hTwoLeM s)
  have h2 : (s * g + 1) * (g + 1) ≤ m ^ (d + 2) :=
    calc (s * g + 1) * (g + 1) ≤ (s * m) * m := Nat.mul_le_mul (by nlinarith) (by omega)
      _ ≤ (m ^ s * m) * m := Nat.mul_le_mul_right _ (Nat.mul_le_mul_right _ hsLeMPow)
      _ = m ^ (s + 2) := by ring
      _ ≤ m ^ (d + 2) := Nat.pow_le_pow_right (by omega) (by omega)
  have h3 : g ≤ m ^ (d + 2) := (by omega : g ≤ m).trans (Nat.le_self_pow (by omega) m)
  have h4 : 2 * m ^ (d + 2) ≤ m ^ (d + 3) := by rw [hM, mul_comm]; exact Nat.mul_le_mul_left _ hTwoLeM
  constructor <;> omega

private theorem ht_nonneg2 {k : Type} [Field k] [NumberField k] (x : k) : 0 ≤ ht x :=
  div_nonneg (Height.zero_le_logHeight₁ _) (Nat.cast_nonneg _)

theorem cut_step_of_universal_polynomial : StateReductionOfLift := by
  intro cut k _ _ d g 𝓛 c a h hS hCutCond hExistsH
  classical
  obtain ⟨H, hHCond, hHBound, hHRel, hHSpec⟩ := hExistsH
  set T := Finset.univ.map 𝓛.e with hT
  let toT : Fin 𝓛.s → T := fun i => ⟨𝓛.e i, Finset.mem_map_of_mem _ (Finset.mem_univ i)⟩
  have hToTInj : Function.Injective toT := fun i i' hii => 𝓛.e.injective (congrArg Subtype.val hii)
  obtain ⟨ℓ, j, hℓ, hCutProp⟩ := cut (Fin d) k k T (fun i => subst c (𝓛.R i)) a (rename toT H) hCutCond
    (by
      rw [Algebra.algebraMap_self, map_id]
      exact fun h' => hHCond (rename_injective _ hToTInj (by rw [h', map_zero])))
    (by rw [aeval_rename]; rw [← coe_aeval_eq_eval] at hHSpec; exact hHSpec)
  obtain ⟨j₀, -, hEjEq⟩ := Finset.mem_map.1 j.2
  rw [← hEjEq] at hCutProp
  have hlen : ℓ.length ≤ g := hℓ.trans ((totalDegree_rename_le _ _).trans hHBound)
  have hs1 : 1 ≤ 𝓛.s := Fin.pos j₀
  have hs2 : 𝓛.s ≤ d := by
    have := Fintype.card_le_of_embedding 𝓛.e
    rwa [Fintype.card_fin, Fintype.card_fin] at this
  obtain ⟨hSubCond, hSubBound⟩ := power_sum_bounds_of_le (g := g) hs1 hs2
  set J := (Finset.univ : Finset (Fin 𝓛.s)).erase j₀
  let index : Fin J.card → Fin 𝓛.s := fun m => (J.equivFin.symm m : Fin 𝓛.s)
  have hIndexInj : Function.Injective index :=
      fun m m' hm => J.equivFin.symm.injective (Subtype.ext hm)
  have hIndexNe : ∀ m, index m ≠ j₀ := fun m => (Finset.mem_erase.1 (J.equivFin.symm m).2).1
  have hcover : ∀ m, m ≠ j₀ → ∃ m', index m' = m := fun m hm =>
    ⟨J.equivFin ⟨m, Finset.mem_erase.2 ⟨hm, Finset.mem_univ m⟩⟩, by simp [index]⟩
  let c' : 𝓛.γ ⊕ (Fin 𝓛.s → Fin (g + 1)) → k := Sum.elim c fun E => H.coeff (stageExponent E)
  let D := (ℓ.map Subtype.val).foldr (fun i P => pderiv (Sum.inr i) P) (universalPolynomial 𝓛.γ 𝓛.e g)
  let extendedSystem : V.FourPointHypotheses.RationalPolynomialData (Fin d) 0 :=
    { γ := 𝓛.γ ⊕ (Fin 𝓛.s → Fin (g + 1))
      c := fun _ => 0
      s := J.card
      e := ⟨fun m => 𝓛.e (index m), 𝓛.e.injective.comp hIndexInj⟩
      R := Function.update (fun i => rename (Sum.map Sum.inl id) (𝓛.R i)) (𝓛.e j₀) D
      ρ := fun i => i.elim0 }
  have hMapErase : Finset.univ.map extendedSystem.e = T.erase (𝓛.e j₀) := by
    ext y
    simp only [hT, Finset.mem_map, Finset.mem_univ, true_and, Finset.mem_erase]
    constructor
    · rintro ⟨m, rfl⟩
      exact ⟨fun h' => hIndexNe m (𝓛.e.injective h'), index m, rfl⟩
    · rintro ⟨hy, m, rfl⟩
      obtain ⟨m', hm'⟩ := hcover m fun h' => hy (h' ▸ rfl)
      exact ⟨m', show 𝓛.e (index m') = 𝓛.e m by rw [hm']⟩
  have hR : (fun i => subst c' (extendedSystem.R i)) = Function.update (fun i => subst c (𝓛.R i)) (𝓛.e j₀)
      (rename Subtype.val (List.foldr (fun i P => pderiv i P) (rename toT H) ℓ)) := by
    funext i
    rcases eq_or_ne i (𝓛.e j₀) with rfl | hi
    · rw [Function.update_self]
      show subst c' (Function.update (fun i => rename (Sum.map Sum.inl id) (𝓛.R i)) (𝓛.e j₀) D
          (𝓛.e j₀)) = _
      rw [Function.update_self, subst_iterated_pderiv, subst_universal_polynomial c 𝓛.e H hHBound,
        rename_iterated_pderiv Subtype.val_injective, rename_rename]
      rfl
    · rw [Function.update_of_ne hi]
      show subst c' (Function.update (fun i => rename (Sum.map Sum.inl id) (𝓛.R i))
          (𝓛.e j₀) D i) = _
      rw [Function.update_of_ne hi, subst_rename_extra_parameters]
  have hExtValid : isRegularAtPoint extendedSystem c' a := by
    show IsRegularSystemAt (Finset.univ.map extendedSystem.e) (fun i => subst c' (extendedSystem.R i)) a
    rw [hMapErase, hR]
    exact hCutProp
  have h0 : 0 ≤ h := (ht_nonneg2 _).trans (hHRel 0)
  refine ⟨extendedSystem, c', ⟨?_, fun i => ?_, fun i => i.elim0⟩, hExtValid, ?_, ?_⟩
  · show card (𝓛.γ ⊕ (Fin 𝓛.s → Fin (g + 1))) ≤ _
    rw [Fintype.card_sum, Fintype.card_fun, Fintype.card_fin, Fintype.card_fin]
    exact (Nat.add_le_add_right hS.1 _).trans hSubCond
  · show Bounded2 _ (Function.update (fun i => rename (Sum.map Sum.inl id) (𝓛.R i)) (𝓛.e j₀) D i)
    rcases eq_or_ne i (𝓛.e j₀) with rfl | hi
    · rw [Function.update_self]
      have hD := (iterated_pderiv_bounds (universal_polynomial_bound (γ := 𝓛.γ) (g := g) 𝓛.e)
        (universal_polynomial_degree_le 𝓛.e) ((ℓ.map Subtype.val).map Sum.inr)).2
      rw [List.foldr_map] at hD
      refine bounded_mono134 ?_ hD
      simp only [List.length_map]
      have : (𝓛.s * g + 1) + ℓ.length * (𝓛.s * g + 1) ≤ (𝓛.s * g + 1) * (g + 1) :=
        calc _ = (𝓛.s * g + 1) * (ℓ.length + 1) := by ring
          _ ≤ _ := Nat.mul_le_mul_left _ (by omega)
      omega
    · rw [Function.update_of_ne hi]
      exact bounded_mono134 ((by omega : g ≤ g + (g + 1) ^ 𝓛.s).trans hSubCond)
          (bounded_rename30 _ (hS.2.1 i))
  · show J.card + 1 = 𝓛.s
    rw [Finset.card_erase_of_mem (Finset.mem_univ j₀), Finset.card_univ, Fintype.card_fin]
    omega
  · rw [parameterHeight, parameterHeight, Fintype.sum_sum_type]
    simp only [c', Sum.elim_inl, Sum.elim_inr]
    have h1 : ∑ E : Fin 𝓛.s → Fin (g + 1), ht (H.coeff (stageExponent E)) ≤ ((g + 1 : ℝ)) ^ 𝓛.s * h := by
      refine (Finset.sum_le_sum fun E _ => hHRel _).trans ?_
      simp
    have h2 : ((g + 1 : ℝ)) ^ 𝓛.s * h ≤ ((g : ℝ) + 1) ^ d * h :=
      mul_le_mul_of_nonneg_right (pow_le_pow_right₀
          (by linarith [(Nat.cast_nonneg g : (0 : ℝ) ≤ g)]) hs2) h0
    linarith

end ArithmeticCore.UniformExplicitBoundsForm
