/- Reading edition
Develops local membership at a prime of a subalgebra, shows elements locally in a
submodule everywhere lie in it, and expands Jacobian determinants multilinearly through
derivations of generators.
-/

import P.Arithmetic.A.ArithmeticSearchStatementInterfaces

noncomputable section

namespace ArithmeticCore.SearchHeights2

open MvPolynomial Module V.SchemeSetting2

namespace RegularFormsToModelStep

variable {K : Type} [Field K] [CharZero K]

def IsRegularAt3 (A : Subalgebra ℚ K) (q : PrimeSpectrum A) (y : K) : Prop :=
  ∃ s : A, s ∉ q.asIdeal ∧ (s : K) * y ∈ A

def IsLocalMember (A : Subalgebra ℚ K) (q : PrimeSpectrum A) (L : Submodule A K) (y : K) : Prop :=
  ∃ s : A, s ∉ q.asIdeal ∧ (s : K) * y ∈ L

variable {A : Subalgebra ℚ K} {q : PrimeSpectrum A}

theorem one_not_mem_prime2 (q : PrimeSpectrum A) : (1 : A) ∉ q.asIdeal :=
  (Ideal.ne_top_iff_one _).1 q.2.ne_top

theorem mul_not_mem_prime {s s' : A} (hs : s ∉ q.asIdeal) (hs' : s' ∉ q.asIdeal) :
    s * s' ∉ q.asIdeal := fun h => (q.2.mem_or_mem h).elim hs hs'

theorem isLocalPoint_of_mem {y : K} (h : y ∈ A) : IsRegularAt3 A q y :=
  ⟨1, one_not_mem_prime2 q, by simpa using h⟩

theorem IsRegularAt3.mul {y y' : K} (h : IsRegularAt3 A q y) (h' : IsRegularAt3 A q y') : IsRegularAt3 A q (y * y') := by
  obtain ⟨s, hs, hsy⟩ := h
  obtain ⟨s', hs', hValBound12⟩ := h'
  refine ⟨s * s', mul_not_mem_prime hs hs', ?_⟩
  have := A.mul_mem hsy hValBound12
  push_cast
  convert this using 1
  ring

theorem isLocalPoint_prod {ι : Type} (t : Finset ι) (y : ι → K) (h : ∀ i ∈ t, IsRegularAt3 A q (y i)) :
    IsRegularAt3 A q (∏ i ∈ t, y i) :=
  Finset.prod_induction _ _ (fun _ _ ha hb => ha.mul hb) (isLocalPoint_of_mem A.one_mem) h

theorem isLocalMember_of_mem {L : Submodule A K} {y : K} (h : y ∈ L) : IsLocalMember A q L y :=
  ⟨1, one_not_mem_prime2 q, by simpa using h⟩

theorem IsLocalMember.add {L : Submodule A K} {y y' : K} (h : IsLocalMember A q L y)
    (h' : IsLocalMember A q L y') : IsLocalMember A q L (y + y') := by
  obtain ⟨s, hs, hsy⟩ := h
  obtain ⟨s', hs', hValBound12⟩ := h'
  refine ⟨s * s', mul_not_mem_prime hs hs', ?_⟩
  have := L.add_mem (L.smul_mem s' hsy) (L.smul_mem s hValBound12)
  rw [Subalgebra.smul_def, Subalgebra.smul_def] at this
  convert this using 1
  push_cast
  ring

theorem IsLocalMember.mul {L : Submodule A K} {c y : K} (hc : IsRegularAt3 A q c) (h : IsLocalMember A q L y) :
    IsLocalMember A q L (c * y) := by
  obtain ⟨s, hs, hFourK⟩ := hc
  obtain ⟨s', hs', hsy⟩ := h
  refine ⟨s * s', mul_not_mem_prime hs hs', ?_⟩
  have := L.smul_mem (⟨_, hFourK⟩ : A) hsy
  rw [Subalgebra.smul_def] at this
  convert this using 1
  push_cast
  ring

theorem isLocalMember_sum {L : Submodule A K} {ι : Type} (t : Finset ι) (y : ι → K)
    (h : ∀ i ∈ t, IsLocalMember A q L (y i)) : IsLocalMember A q L (∑ i ∈ t, y i) :=
  Finset.sum_induction _ _ (fun _ _ ha hb => ha.add hb) (isLocalMember_of_mem L.zero_mem) h

theorem mem_of_forall_isLocalMember (L : Submodule A K) (y : K) (h : ∀ q, IsLocalMember A q L y) : y ∈ L := by
  let J : Ideal A := L.comap (LinearMap.toSpanSingleton A K y)
  have hIndexJ : J = ⊤ := by
    by_contra hIndexJ
    obtain ⟨m, hm, hJ4⟩ := Ideal.exists_le_maximal J hIndexJ
    obtain ⟨s, hs, hsy⟩ := h ⟨m, hm.isPrime⟩
    exact hs (hJ4 (Submodule.mem_comap.2 (by simpa [Subalgebra.smul_def] using hsy)))
  have h1 : (1 : A) ∈ J := hIndexJ ▸ Submodule.mem_top
  simpa [J, Submodule.mem_comap] using h1

theorem exists_derivation_expansion {ι : Type} [Fintype ι] [DecidableEq ι] (u : ι → K) {p : K}
    (hp : p ∈ Algebra.adjoin ℚ (Set.range u)) :
    ∃ c : ι → K, (∀ j, c j ∈ Algebra.adjoin ℚ (Set.range u)) ∧
      ∀ D : Derivation ℚ K K, D p = ∑ j, c j * D (u j) := by
  induction hp using Algebra.adjoin_induction with
  | mem x hx =>
    obtain ⟨j, rfl⟩ := hx
    refine ⟨Pi.single j 1, fun i => ?_, fun D => by simp [Pi.single_apply]⟩
    by_cases h : i = j
    · simp [h]
    · simp [h]
  | algebraMap r =>
    exact ⟨0, fun _ => Subalgebra.zero_mem _, fun D => by rw [D.map_algebraMap]; simp⟩
  | add x y _ _ hx hy =>
    obtain ⟨c, hc, hD⟩ := hx
    obtain ⟨c', hc', hD'⟩ := hy
    exact ⟨c + c', fun j => Subalgebra.add_mem _ (hc j) (hc' j),
      fun D => by simp [hD, hD', add_mul, Finset.sum_add_distrib]⟩
  | mul x y hxm hMean hx hy =>
    obtain ⟨c, hc, hD⟩ := hx
    obtain ⟨c', hc', hD'⟩ := hy
    refine ⟨fun j => x * c' j + y * c j, fun j => Subalgebra.add_mem _
      (Subalgebra.mul_mem _ hxm (hc' j)) (Subalgebra.mul_mem _ hMean (hc j)), fun D => ?_⟩
    rw [Derivation.leibniz, hD, hD', smul_eq_mul, smul_eq_mul, Finset.mul_sum, Finset.mul_sum,
      ← Finset.sum_add_distrib]
    exact Finset.sum_congr rfl fun j _ => by ring

theorem exists_local_derivation_expansion {ι : Type} [Fintype ι] [DecidableEq ι] (u : ι → K)
    {q : PrimeSpectrum (Algebra.adjoin ℚ (Set.range u))} {z : K} (hz : IsRegularAt3 _ q z) :
    ∃ c : ι → K, (∀ j, IsRegularAt3 _ q (c j)) ∧ ∀ D : Derivation ℚ K K, D z = ∑ j, c j * D (u j) := by
  obtain ⟨s, hs, hAtomCount2⟩ := hz
  obtain ⟨c, hc, hD⟩ := exists_derivation_expansion u hAtomCount2
  obtain ⟨c', hc', hD'⟩ := exists_derivation_expansion u s.2
  have hs0 : (s : K) ≠ 0 := fun h => hs (by rw [show s = 0 from Subtype.ext h]; exact zero_mem _)
  refine ⟨fun j => (c j * s - s * z * c' j) / s ^ 2, fun j => ⟨s * s, mul_not_mem_prime hs hs, ?_⟩,
    fun D => ?_⟩
  · have : ((s * s : Algebra.adjoin ℚ (Set.range u)) : K) * ((c j * s - s * z * c' j) / s ^ 2) =
        c j * s - (s * z) * c' j := by
      push_cast
      field_simp
    rw [this]
    exact Subalgebra.sub_mem _ (Subalgebra.mul_mem _ (hc j) s.2) (Subalgebra.mul_mem _ hAtomCount2 (hc' j))
  · have h1 := hD D
    rw [Derivation.leibniz, hD' D, smul_eq_mul, smul_eq_mul] at h1
    have h2 : D z = (∑ j, c j * D (u j) - z * ∑ j, c' j * D (u j)) / s := by
      rw [eq_div_iff hs0]
      linear_combination h1
    rw [h2, Finset.mul_sum, ← Finset.sum_sub_distrib, Finset.sum_div]
    refine Finset.sum_congr rfl fun j _ => ?_
    field_simp

theorem jacobianDet_expand {n : ℕ} {ι : Type} [Fintype ι] [DecidableEq ι]
    (δ : Fin n → Derivation ℚ K K) (u : ι → K) (z : Fin n → K) (c : Fin n → ι → K)
    (h : ∀ a l, δ l (z a) = ∑ j, c a j * δ l (u j)) :
    jacobianDet8 δ z = ∑ J : Fin n → ι, (∏ a, c a (J a)) * jacobianDet8 δ fun a => u (J a) := by
  unfold jacobianDet8
  have hM : (Matrix.of fun i j => δ j (z i)) = fun i => ∑ k, c i k • fun j => δ j (u k) := by
    ext i j
    simp [h]
  rw [hM]
  refine ((Matrix.detRowAlternating (R := K) (n := Fin n)).toMultilinearMap.map_sum
    (fun i k => c i k • fun j => δ j (u k))).trans (Finset.sum_congr rfl fun J _ => ?_)
  rw [MultilinearMap.map_smul_univ, smul_eq_mul]
  rfl

theorem isLocalMember_sum_det_products {n m : ℕ} {ι : Type} [Fintype ι] [DecidableEq ι]
    (δ : Fin n → Derivation ℚ K K) (u : ι → K) (q : PrimeSpectrum (Algebra.adjoin ℚ (Set.range u)))
    {t : ℕ} (c : Fin t → K) (z : Fin t → Fin m → Fin n → K) (hc : ∀ a, IsRegularAt3 _ q (c a))
    (hz : ∀ a e i, IsRegularAt3 _ q (z a e i)) :
    IsLocalMember _ q (Submodule.span (Algebra.adjoin ℚ (Set.range u))
      (Set.range fun I : Fin m → Fin n → ι => ∏ e, jacobianDet8 δ fun a => u (I e a)))
      (∑ a, c a * ∏ e, jacobianDet8 δ (z a e)) := by
  refine isLocalMember_sum _ _ fun a _ => IsLocalMember.mul (hc a) ?_
  choose C hC hCD using fun e i => exists_local_derivation_expansion u (hz a e i)
  have hExp : ∀ e, jacobianDet8 δ (z a e) =
      ∑ J : Fin n → ι, (∏ i, C e i (J i)) * jacobianDet8 δ fun i => u (J i) :=
    fun e => jacobianDet_expand δ u (z a e) (C e) fun i l => hCD e i (δ l)
  simp_rw [hExp]
  rw [Finset.prod_univ_sum]
  refine isLocalMember_sum _ _ fun I _ => ?_
  rw [Finset.prod_mul_distrib]
  exact IsLocalMember.mul (isLocalPoint_prod _ _ fun e _ => isLocalPoint_prod _ _ fun i _ => hC e i (I e i))
    (isLocalMember_of_mem (Submodule.subset_span ⟨I, rfl⟩))

end RegularFormsToModelStep

end ArithmeticCore.SearchHeights2
