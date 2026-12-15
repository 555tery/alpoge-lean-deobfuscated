/- Reading edition
Develops degree and coefficient bounds for iterated partial derivatives, proves
compatibility with substitution, and gives criteria for updating and extending regular
polynomial systems.
-/

module
public import P.Vojta.E.EffectiveHeightBoundsFromPrimeSelection

@[expose] public section

noncomputable section
namespace ArithmeticCore.V.Vojta.PolynomialDifferentiation2
open MvPolynomial

section PolynomialDifferentiation2
variable {σ R : Type} [CommRing R]

theorem pderiv_comm (i j : σ) (P : MvPolynomial σ R) :
    pderiv i (pderiv j P) = pderiv j (pderiv i P) := by
  classical
  ext m
  simp only [coeff_pderiv, Finsupp.add_apply, Finsupp.single_apply]
  by_cases h : i = j
  · subst h; rfl
  · simp only [h, Ne.symm h, ↓reduceIte, add_zero]
    rw [add_right_comm m]
    ring

def iteratedPderiv3 (ℓ : List σ) (P : MvPolynomial σ R) : MvPolynomial σ R :=
  ℓ.foldr (fun i Q => pderiv i Q) P

@[simp] theorem directional_derivative_nil (P : MvPolynomial σ R) : iteratedPderiv3 [] P = P := rfl

@[simp] theorem directional_derivative_cons (i : σ) (ℓ : List σ) (P : MvPolynomial σ R) :
    iteratedPderiv3 (i :: ℓ) P = pderiv i (iteratedPderiv3 ℓ P) := rfl

theorem directional_derivative_append_singleton (ℓ : List σ) (i : σ) (P : MvPolynomial σ R) :
    iteratedPderiv3 (ℓ ++ [i]) P = iteratedPderiv3 ℓ (pderiv i P) := by
  simp [iteratedPderiv3, List.foldr_append]

theorem directional_derivative_zero (ℓ : List σ) : iteratedPderiv3 ℓ (0 : MvPolynomial σ R) = 0 := by
  induction ℓ with
  | nil => rfl
  | cons i ℓ ih => rw [directional_derivative_cons, ih, map_zero]

theorem pderiv_directional_derivative (i : σ) (ℓ : List σ) (P : MvPolynomial σ R) :
    pderiv i (iteratedPderiv3 ℓ P) = iteratedPderiv3 ℓ (pderiv i P) := by
  induction ℓ with
  | nil => rfl
  | cons j ℓ ih => rw [directional_derivative_cons, directional_derivative_cons, pderiv_comm, ih]

theorem exponent_le_sum_exponents2 (m : σ →₀ ℕ) (s : σ) : m s ≤ m.sum fun _ e => e := by
  classical
  by_cases hs : s ∈ m.support
  · exact Finset.single_le_sum (f := fun i => m i) (fun _ _ => Nat.zero_le _) hs
  · rw [Finsupp.notMem_support_iff.1 hs]
    exact Nat.zero_le _

theorem sum_exponents_add_single_one2 (m : σ →₀ ℕ) (i : σ) :
    ((m + Finsupp.single i 1).sum fun _ e => e) = (m.sum fun _ e => e) + 1 := by
  rw [Finsupp.sum_add_index' (fun _ => rfl) (fun _ _ _ => rfl), Finsupp.sum_single_index rfl]

theorem coeff_ne_zero_of_mem_pderiv_support {i : σ} {P : MvPolynomial σ R}
    {n : σ →₀ ℕ} (hn : n ∈ (pderiv i P).support) : P.coeff (n + Finsupp.single i 1) ≠ 0 := by
  intro h0
  rw [mem_support_iff, coeff_pderiv, h0, zero_mul] at hn
  exact hn rfl

theorem total_degree_pderiv_lt_of_ne_zero5 {i : σ} {P : MvPolynomial σ R} (h : pderiv i P ≠ 0) :
    (pderiv i P).totalDegree < P.totalDegree := by
  have key : ∀ n ∈ (pderiv i P).support, (n.sum fun _ e => e) + 1 ≤ P.totalDegree := by
    intro n hn
    have := le_totalDegree (mem_support_iff.2 (coeff_ne_zero_of_mem_pderiv_support hn))
    rwa [sum_exponents_add_single_one2] at this
  obtain ⟨n, hn⟩ := Finset.nonempty_iff_ne_empty.2 (mt support_eq_empty.1 h)
  have h1 := key n hn
  have : (pderiv i P).totalDegree ≤ P.totalDegree - 1 :=
    Finset.sup_le fun m hm => Nat.le_sub_one_of_lt (key m hm)
  omega

theorem derivative_zero_or_degree_add_le (ℓ : List σ) (P : MvPolynomial σ R) :
    iteratedPderiv3 ℓ P = 0 ∨ (iteratedPderiv3 ℓ P).totalDegree + ℓ.length ≤ P.totalDegree := by
  induction ℓ with
  | nil => exact Or.inr (by simp)
  | cons i ℓ ih =>
    rw [directional_derivative_cons, List.length_cons]
    by_cases h : pderiv i (iteratedPderiv3 ℓ P) = 0
    · exact Or.inl h
    · rcases ih with h0 | ih
      · rw [h0, map_zero] at h
        exact absurd rfl h
      · have := total_degree_pderiv_lt_of_ne_zero5 h
        exact Or.inr (by omega)

theorem length_le_degree_of_derivative_ne_zero {ℓ : List σ} {P : MvPolynomial σ R}
    (h : iteratedPderiv3 ℓ P ≠ 0) : ℓ.length ≤ P.totalDegree := by
  have := (derivative_zero_or_degree_add_le ℓ P).resolve_left h
  omega

theorem directional_derivative_degree_le (ℓ : List σ) (P : MvPolynomial σ R) :
    (iteratedPderiv3 ℓ P).totalDegree ≤ P.totalDegree := by
  rcases derivative_zero_or_degree_add_le ℓ P with h | h
  · rw [h, totalDegree_zero]
    exact Nat.zero_le _
  · omega

theorem pderiv_rename_eq_zero_of_not_mem_range7 {τ : Type} {f : σ → τ} {k : τ} (hk : ∀ s, f s ≠ k)
    (P : MvPolynomial σ R) : pderiv k (rename f P) = 0 := by
  classical
  refine pderiv_eq_zero_of_notMem_vars fun h => ?_
  obtain ⟨s, -, hs⟩ := Finset.mem_image.1 (vars_rename f P h)
  exact hk s hs

theorem exists_maximal_right_derivative {γ : Type} {P : MvPolynomial (γ ⊕ σ) R} (hP : P ≠ 0) :
    ∃ ℓ : List σ, iteratedPderiv3 (ℓ.map Sum.inr) P ≠ 0 ∧
      ∀ s, pderiv (Sum.inr s) (iteratedPderiv3 (ℓ.map Sum.inr) P) = 0 := by
  obtain ⟨n, hn⟩ : ∃ n, P.totalDegree = n := ⟨_, rfl⟩
  induction n using Nat.strong_induction_on generalizing P with
  | _ n ih =>
  by_cases hd : ∃ s, pderiv (Sum.inr s) P ≠ 0
  · obtain ⟨s, hs⟩ := hd
    obtain ⟨ℓ, h1, h2⟩ := ih _ (hn ▸ total_degree_pderiv_lt_of_ne_zero5 hs) hs rfl
    refine ⟨ℓ ++ [s], ?_, ?_⟩ <;>
      simpa only [List.map_append, List.map_cons, List.map_nil, directional_derivative_append_singleton]
  · simp only [not_exists, not_not] at hd
    exact ⟨[], hP, hd⟩

end PolynomialDifferentiation2

section CharZero
variable {σ R : Type} [CommRing R] [IsDomain R] [CharZero R]

theorem pderiv_ne_zero_of_mem_vars {i : σ} {P : MvPolynomial σ R} (h : i ∈ P.vars) :
    pderiv i P ≠ 0 := by
  classical
  obtain ⟨m, hm, hi⟩ := (mem_vars_iff_mem_support i).1 h
  have hmi : 1 ≤ m i := Nat.one_le_iff_ne_zero.2 (Finsupp.mem_support_iff.1 hi)
  intro h0
  have h2 : (pderiv i P).coeff (m - Finsupp.single i 1) = 0 := by simp [h0]
  rw [coeff_pderiv, tsub_add_cancel_of_le (Finsupp.single_le_iff.2 hmi)] at h2
  rcases mul_eq_zero.1 h2 with h1 | h1
  · exact mem_support_iff.1 hm h1
  · exact Nat.cast_add_one_ne_zero _ h1

theorem exists_nonzero_constant_derivative {P : MvPolynomial σ R} (hP : P ≠ 0) :
    ∃ (ℓ : List σ) (a : R), a ≠ 0 ∧ iteratedPderiv3 ℓ P = C a := by
  obtain ⟨n, hn⟩ : ∃ n, P.totalDegree = n := ⟨_, rfl⟩
  induction n using Nat.strong_induction_on generalizing P with
  | _ n ih =>
  by_cases hd : ∃ i, pderiv i P ≠ 0
  · obtain ⟨i, hi⟩ := hd
    obtain ⟨ℓ, a, ha, hℓ⟩ := ih _ (hn ▸ total_degree_pderiv_lt_of_ne_zero5 hi) hi rfl
    exact ⟨ℓ ++ [i], a, ha, by rw [directional_derivative_append_singleton, hℓ]⟩
  · simp only [not_exists, not_not] at hd
    have h0 : P.totalDegree = 0 := (totalDegree_eq_zero_iff (p := P)).2 fun m hm x => by
      by_contra hx
      exact pderiv_ne_zero_of_mem_vars
        ((mem_vars_iff_mem_support x).2 ⟨m, hm, Finsupp.mem_support_iff.2 hx⟩) (hd x)
    rw [totalDegree_eq_zero_iff_eq_C] at h0
    refine ⟨[], P.coeff 0, fun h1 => hP ?_, h0⟩
    rw [h0, h1, map_zero]

end CharZero

section VariableIndex
variable {σ : Type}

def coeffNorm (P : MvPolynomial σ ℤ) : ℕ := ∑ a ∈ P.support, (P.coeff a).natAbs

theorem bounded_iff_degree_and_coeff_norm_le {g : ℕ} {P : MvPolynomial σ ℤ} :
    Bounded2 g P ↔ P.totalDegree ≤ g ∧ coeffNorm P ≤ 2 ^ g := Iff.rfl

theorem bounded_mono109 {g g' : ℕ} {P : MvPolynomial σ ℤ} (h : g ≤ g')
    (hP : Bounded2 g P) : Bounded2 g' P :=
  ⟨hP.1.trans h, hP.2.trans (Nat.pow_le_pow_right two_pos h)⟩

theorem bounded_zero (g : ℕ) : Bounded2 g (0 : MvPolynomial σ ℤ) := by
  simp [Bounded2]

theorem coeff_norm_pderiv_le (i : σ) (P : MvPolynomial σ ℤ) :
    coeffNorm (pderiv i P) ≤ P.totalDegree * coeffNorm P := by
  classical
  have hc := fun n (hn : n ∈ (pderiv i P).support) => coeff_ne_zero_of_mem_pderiv_support hn
  calc coeffNorm (pderiv i P)
      ≤ ∑ n ∈ (pderiv i P).support, P.totalDegree * (P.coeff (n + Finsupp.single i 1)).natAbs := by
        refine Finset.sum_le_sum fun n hn => ?_
        rw [coeff_pderiv, Int.natAbs_mul, mul_comm]
        refine Nat.mul_le_mul_right _ ?_
        have h1 : ((n i : ℤ) + 1).natAbs = n i + 1 := by omega
        have h2 := le_totalDegree (mem_support_iff.2 (hc n hn))
        have h3 := exponent_le_sum_exponents2 n i
        rw [sum_exponents_add_single_one2] at h2
        omega
    _ = P.totalDegree * ∑ n ∈ (pderiv i P).support, (P.coeff (n + Finsupp.single i 1)).natAbs := by
        rw [Finset.mul_sum]
    _ ≤ P.totalDegree * coeffNorm P := by
        refine Nat.mul_le_mul_left _ ?_
        rw [← Finset.sum_image (f := fun m => (P.coeff m).natAbs)
          (g := fun n => n + Finsupp.single i 1) fun x _ y _ h => add_right_cancel h]
        refine Finset.sum_le_sum_of_subset fun m hm => ?_
        obtain ⟨n, hn, rfl⟩ := Finset.mem_image.1 hm
        exact mem_support_iff.2 (hc n hn)

theorem bounded_directional_derivative {g d : ℕ} {P : MvPolynomial σ ℤ} (hP : Bounded2 g P)
    (hd : P.totalDegree ≤ d) (ℓ : List σ) : Bounded2 (g + d * ℓ.length) (iteratedPderiv3 ℓ P) := by
  have key : coeffNorm (iteratedPderiv3 ℓ P) ≤ d ^ ℓ.length * coeffNorm P := by
    induction ℓ with
    | nil => simp
    | cons i ℓ ih =>
      calc coeffNorm (iteratedPderiv3 (i :: ℓ) P)
          ≤ (iteratedPderiv3 ℓ P).totalDegree * coeffNorm (iteratedPderiv3 ℓ P) := coeff_norm_pderiv_le _ _
        _ ≤ d * (d ^ ℓ.length * coeffNorm P) :=
          Nat.mul_le_mul ((directional_derivative_degree_le ℓ P).trans hd) ih
        _ = d ^ (i :: ℓ).length * coeffNorm P := by rw [List.length_cons, pow_succ]; ring
  refine ⟨(directional_derivative_degree_le ℓ P).trans (hP.1.trans (Nat.le_add_right _ _)), ?_⟩
  calc coeffNorm (iteratedPderiv3 ℓ P) ≤ d ^ ℓ.length * 2 ^ g := key.trans (Nat.mul_le_mul_left _ hP.2)
    _ ≤ (2 ^ d) ^ ℓ.length * 2 ^ g :=
      Nat.mul_le_mul_right _ (Nat.pow_le_pow_left (Nat.lt_two_pow_self).le _)
    _ = 2 ^ (g + d * ℓ.length) := by rw [← pow_mul, ← pow_add, add_comm]

theorem coeff_norm_rename_of_injective2 {τ : Type} {f : σ → τ} (hf : Function.Injective f)
    (P : MvPolynomial σ ℤ) : coeffNorm (rename f P) = coeffNorm P := by
  classical
  unfold coeffNorm
  rw [support_rename_of_injective hf,
    Finset.sum_image fun x _ y _ h => Finsupp.mapDomain_injective hf h]
  simp only [coeff_rename_mapDomain f hf]

theorem total_degree_rename_of_injective {τ : Type} {f : σ → τ}
    (hf : Function.Injective f) (P : MvPolynomial σ ℤ) :
    (rename f P).totalDegree = P.totalDegree := by
  classical
  refine le_antisymm (totalDegree_rename_le f P) (Finset.sup_le fun m hm => ?_)
  have hm' : Finsupp.mapDomain f m ∈ (rename f P).support := by
    rw [support_rename_of_injective hf]
    exact Finset.mem_image_of_mem _ hm
  have h := le_totalDegree hm'
  rwa [Finsupp.sum_mapDomain_index (fun _ => rfl) (fun _ _ _ => rfl)] at h

theorem bounded_rename_iff_of_injective {τ : Type} {f : σ → τ} (hf : Function.Injective f) {g : ℕ}
    {P : MvPolynomial σ ℤ} : Bounded2 g (rename f P) ↔ Bounded2 g P := by
  rw [bounded_iff_degree_and_coeff_norm_le, bounded_iff_degree_and_coeff_norm_le, coeff_norm_rename_of_injective2 hf, total_degree_rename_of_injective hf]

theorem coeff_norm_add_le (P Q : MvPolynomial σ ℤ) :
    coeffNorm (P + Q) ≤ coeffNorm P + coeffNorm Q := by
  classical
  unfold coeffNorm
  calc ∑ a ∈ (P + Q).support, ((P + Q).coeff a).natAbs
      ≤ ∑ a ∈ P.support ∪ Q.support, ((P + Q).coeff a).natAbs :=
        Finset.sum_le_sum_of_subset support_add
    _ ≤ ∑ a ∈ P.support ∪ Q.support, ((P.coeff a).natAbs + (Q.coeff a).natAbs) :=
        Finset.sum_le_sum fun a _ => by simpa using Int.natAbs_add_le (P.coeff a) (Q.coeff a)
    _ = ∑ a ∈ P.support, (P.coeff a).natAbs + ∑ a ∈ Q.support, (Q.coeff a).natAbs := by
        rw [Finset.sum_add_distrib,
          ← Finset.sum_subset Finset.subset_union_left fun a _ ha => by
            rw [notMem_support_iff.1 ha, Int.natAbs_zero],
          ← Finset.sum_subset Finset.subset_union_right fun a _ ha => by
            rw [notMem_support_iff.1 ha, Int.natAbs_zero]]

theorem coeff_norm_sum_le {ι : Type} (s : Finset ι) (f : ι → MvPolynomial σ ℤ) :
    coeffNorm (∑ i ∈ s, f i) ≤ ∑ i ∈ s, coeffNorm (f i) :=
  Finset.le_sum_of_subadditive coeffNorm (by simp [coeffNorm]) coeff_norm_add_le s f

theorem coeff_norm_monomial_one (m : σ →₀ ℕ) : coeffNorm (monomial m (1 : ℤ)) = 1 := by
  classical
  simp [coeffNorm, support_monomial, coeff_monomial]

end VariableIndex

section Evaluation
variable {γ σ F : Type} [Field F]

theorem aeval_pderiv_inr2 (c : γ → F) (s : σ) (P : MvPolynomial (γ ⊕ σ) ℤ) :
    aeval (Sum.elim (fun j => C (c j)) X) (pderiv (Sum.inr s) P) =
      pderiv s (aeval (Sum.elim (fun j => C (c j)) X) P : MvPolynomial σ F) := by
  classical
  induction P using MvPolynomial.induction_on with
  | C a => simp
  | add p q hp hq => simp [hp, hq]
  | mul_X p q h =>
    simp only [Derivation.leibniz, pderiv_X, smul_eq_mul, map_add, map_mul, aeval_X, h]
    cases q <;> simp [Pi.single_apply]

theorem aeval_right_directional_derivative (c : γ → F) (ℓ : List σ) (P : MvPolynomial (γ ⊕ σ) ℤ) :
    aeval (Sum.elim (fun j => C (c j)) X) (iteratedPderiv3 (ℓ.map Sum.inr) P) =
      iteratedPderiv3 ℓ (aeval (Sum.elim (fun j => C (c j)) X) P : MvPolynomial σ F) := by
  induction ℓ with
  | nil => rfl
  | cons s ℓ ih => rw [List.map_cons, directional_derivative_cons, aeval_pderiv_inr2, ih, directional_derivative_cons]

theorem aeval_aeval_sum_elim_c_x2 (c : γ → F) (t : σ → F) (P : MvPolynomial (γ ⊕ σ) ℤ) :
    aeval t (aeval (Sum.elim (fun j => C (c j)) X) P : MvPolynomial σ F) =
      aeval (Sum.elim c t) P := by
  induction P using MvPolynomial.induction_on with
  | C a => simp
  | add p q hp hq => rw [map_add, map_add, hp, hq, map_add]
  | mul_X p q h =>
    rw [map_mul, map_mul, h, map_mul, aeval_X, aeval_X]
    cases q <;> simp

end Evaluation

theorem exists_glb_finite_approx {ι R F : Type} [CommRing R] [Field F] [Algebra R F] {T : Finset ι}
    {P : MvPolynomial ι R} {x : ι → F} (hT : ∀ l ∉ T, pderiv l P = 0) (h0 : aeval x P = 0)
    {ℓ : List ι} (hℓ : aeval x (iteratedPderiv3 ℓ P) ≠ 0) :
    ∃ (pointPairs : List ι) (j : ι), j ∈ T ∧ (∀ l ∉ T, pderiv l (iteratedPderiv3 pointPairs P) = 0) ∧
      aeval x (iteratedPderiv3 pointPairs P) = 0 ∧ aeval x (pderiv j (iteratedPderiv3 pointPairs P)) ≠ 0 := by
  induction ℓ with
  | nil => exact absurd h0 hℓ
  | cons a ℓ ih =>
    have hT' : ∀ l ∉ T, pderiv l (iteratedPderiv3 ℓ P) = 0 := fun l hl => by
      rw [pderiv_directional_derivative, hT l hl, directional_derivative_zero]
    by_cases h : aeval x (iteratedPderiv3 ℓ P) = 0
    · refine ⟨ℓ, a, ?_, hT', h, hℓ⟩
      by_contra ha
      rw [directional_derivative_cons, hT' a ha, map_zero] at hℓ
      exact hℓ rfl
    · exact ih h

theorem regular_system_erase_of_pderiv_ne_zero {ι R F : Type} [Fintype ι] [DecidableEq ι] [CommRing R] [Field F]
    [Algebra R F] {T : Finset ι} {ρ : ι → MvPolynomial ι R} {x : ι → F} (h : IsRegularSystemAt T ρ x)
    {j : ι} (hj : j ∈ T) {Q : MvPolynomial ι R} (hT : ∀ l ∉ T, pderiv l Q = 0)
    (h0 : aeval x Q = 0) (h1 : aeval x (pderiv j Q) ≠ 0) :
    IsRegularSystemAt (T.erase j) (Function.update ρ j Q) x := by
  refine ⟨fun i hi => ?_, fun v hWitness hsum => ?_⟩
  · by_cases hij : i = j
    · subst hij
      rwa [Function.update_self]
    · rw [Function.update_of_ne hij]
      exact h.1 i fun hMem => hi (Finset.mem_erase.2 ⟨hij, hMem⟩)
  have hvEqZero : v j = 0 := by
    have := hsum j (Finset.notMem_erase j T)
    rw [Function.update_self, Finset.sum_eq_single j] at this
    · exact (mul_eq_zero.1 this).resolve_right h1
    · intro l _ hl
      by_cases hlT : l ∈ T
      · rw [hWitness l (Finset.mem_erase.2 ⟨hl, hlT⟩), zero_mul]
      · rw [hT l hlT, map_zero, mul_zero]
    · exact fun hj' => absurd (Finset.mem_univ j) hj'
  refine h.2 v (fun l hl => ?_) fun i hi => ?_
  · by_cases hl' : l = j
    · rw [hl', hvEqZero]
    · exact hWitness l (Finset.mem_erase.2 ⟨hl', hl⟩)
  · have hij : i ≠ j := fun e => hi (e ▸ hj)
    have := hsum i fun hi' => hi (Finset.mem_of_mem_erase hi')
    rwa [Function.update_of_ne hij] at this

theorem regular_system_extend_free_variables {γ κ F : Type} [Fintype γ] [Fintype κ] [Field F] {U : Finset γ}
    {H : γ → MvPolynomial γ ℤ} {c : γ → F} (h : IsRegularSystemAt U H c) (d : κ → F) :
    IsRegularSystemAt (U.disjSum Finset.univ) (Sum.elim (fun j => rename Sum.inl (H j)) fun _ => 0)
      (Sum.elim c d) := by
  classical
  have hInrEqZero : ∀ v : γ ⊕ κ → F, (∀ l ∈ U.disjSum Finset.univ, v l = 0) → ∀ k, v (Sum.inr k) = 0 :=
    fun v hWitness k => hWitness _ (Finset.inr_mem_disjSum.2 (Finset.mem_univ k))
  refine ⟨?_, fun v hWitness hsum => ?_⟩
  · rintro (j | k) hj
    · simp only [Sum.elim_inl, aeval_rename, Sum.elim_comp_inl]
      exact h.1 j fun hj' => hj (Finset.inl_mem_disjSum.2 hj')
    · exact absurd (Finset.inr_mem_disjSum.2 (Finset.mem_univ k)) hj
  have hw : (fun j => v (Sum.inl j)) = 0 := by
    refine h.2 _ (fun l hl => hWitness _ (Finset.inl_mem_disjSum.2 hl)) fun i hi => ?_
    have := hsum (Sum.inl i) fun hi' => hi (Finset.inl_mem_disjSum.1 hi')
    simpa only [Fintype.sum_sum_type, Sum.elim_inl, pderiv_rename Sum.inl_injective,
      aeval_rename, Sum.elim_comp_inl, hInrEqZero v hWitness, zero_mul, Finset.sum_const_zero,
      add_zero] using this
  funext l
  rcases l with l | k
  · exact congrFun hw l
  · exact hInrEqZero v hWitness k


end ArithmeticCore.V.Vojta.PolynomialDifferentiation2
