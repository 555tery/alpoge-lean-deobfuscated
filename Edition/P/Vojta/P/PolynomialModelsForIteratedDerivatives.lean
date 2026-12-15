/- Reading edition
Constructs finitely many generators supporting polynomial representations of iterated
monomial derivatives with total degree bounded linearly in the exponent bound and
derivative order.
-/

module
public import P.Vojta.F.FirstIntegralsFromBoundedRowsAssembly

@[expose] public section

noncomputable section

namespace ArithmeticCore.V.AbcCriteria.Main9.DegreeTheory

open MvPolynomial

variable {κ K : Type} [Field κ] [Field K] [CharZero K] [Algebra κ K]

theorem aeval_mk_derivation {σ : Type} (G : σ → K) (v : Derivation ℚ K K) (hWitness : ∀ c, v (algebraMap κ K c) = 0)
    (Q : σ → MvPolynomial σ κ) (hQ : ∀ i, aeval G (Q i) = v (G i)) (P : MvPolynomial σ κ) :
    aeval G (mkDerivation κ Q P) = v (aeval G P) := by
  induction P using MvPolynomial.induction_on with
  | C c => rw [← MvPolynomial.algebraMap_eq, Derivation.map_algebraMap, map_zero, AlgHom.commutes, hWitness]
  | add p q hp hq => rw [map_add, map_add, hp, hq, map_add, map_add]
  | mul_X p i hp =>
    rw [Derivation.leibniz, map_mul, Derivation.leibniz, mkDerivation_X, smul_eq_mul, smul_eq_mul, map_add,
      map_mul, map_mul, hQ, aeval_X, hp, smul_eq_mul, smul_eq_mul]

theorem total_degree_mk_derivation_le {σ : Type} (Q : σ → MvPolynomial σ κ) (d : ℕ)
    (hQ : ∀ i, (Q i).totalDegree ≤ d) (P : MvPolynomial σ κ) :
    (mkDerivation κ Q P).totalDegree ≤ P.totalDegree + d := by
  classical
  conv_lhs => rw [P.as_sum]
  rw [map_sum]
  refine totalDegree_finsetSum_le fun s hs => ?_
  rw [mkDerivation_monomial]
  refine (totalDegree_smul_le _ _).trans ?_
  rw [Finsupp.sum]
  refine totalDegree_finsetSum_le fun i _ => ?_
  rw [smul_eq_mul]
  refine (totalDegree_mul _ _).trans (add_le_add ?_ (hQ i))
  have hs' : (s.sum fun _ e => e) ≤ P.totalDegree := le_totalDegree hs
  have hle : ((s - Finsupp.single i 1).sum fun _ e => e) ≤ s.sum fun _ e => e := by
    have := Finsupp.degree_mono (tsub_le_self : s - Finsupp.single i 1 ≤ s)
    simpa [Finsupp.degree_apply, Finsupp.sum] using this
  exact (totalDegree_monomial_le _ _).trans (hle.trans hs')

theorem derivation_mem_of_mem_adjoin2 {s : Set K} (B : Subalgebra κ K) (hs : Algebra.adjoin κ s ≤ B) (v : Derivation ℚ K K)
    (hWitness : ∀ c, v (algebraMap κ K c) = 0) (hg : ∀ g ∈ s, v g ∈ B) {x : K} (hx : x ∈ Algebra.adjoin κ s) :
    v x ∈ B := by
  induction hx using Algebra.adjoin_induction with
  | mem g hg' => exact hg g hg'
  | algebraMap c => rw [hWitness]; exact B.zero_mem
  | add x y _ _ hx hy => rw [map_add]; exact B.add_mem hx hy
  | mul x y hx' hy' hx hy =>
    rw [Derivation.leibniz, smul_eq_mul, smul_eq_mul]
    exact B.add_mem (B.mul_mem (hs hx') hy) (B.mul_mem (hs hy') hx)

theorem exists_denominator_mem_adjoin {S : Set K} (hS : IntermediateField.adjoin κ S = ⊤) (y : K) :
    ∃ q ∈ Algebra.adjoin κ S, q ≠ 0 ∧ y * q ∈ Algebra.adjoin κ S := by
  have hy : y ∈ IntermediateField.adjoin κ S := by rw [hS]; trivial
  obtain ⟨p, hp, q, hq, rfl⟩ := IntermediateField.mem_adjoin_iff_div.1 hy
  by_cases h : q = 0
  · exact ⟨1, Subalgebra.one_mem _, one_ne_zero, by simp [h]⟩
  · exact ⟨q, hq, h, by rwa [div_mul_cancel₀ _ h]⟩

theorem exists_common_denominator_mem_adjoin {S : Set K} (hS : IntermediateField.adjoin κ S = ⊤) {ι : Type} [Fintype ι]
    (y : ι → K) : ∃ Q ∈ Algebra.adjoin κ S, Q ≠ 0 ∧ ∀ i, y i * Q ∈ Algebra.adjoin κ S := by
  classical
  choose q hq hqPos2 hBnd using fun i => exists_denominator_mem_adjoin hS (y i)
  refine ⟨∏ i, q i, Subalgebra.prod_mem _ fun i _ => hq i, Finset.prod_ne_zero_iff.2 fun i _ => hqPos2 i,
    fun i => ?_⟩
  rw [← Finset.mul_prod_erase _ _ (Finset.mem_univ i), ← mul_assoc]
  exact Subalgebra.mul_mem _ (hBnd i) (Subalgebra.prod_mem _ fun j _ => hq j)

theorem exists_finite_derivation_stable_generators (hfg : (⊤ : IntermediateField κ K).FG) {r n : ℕ} (v : Fin r → Derivation ℚ K K)
    (hWitness : ∀ a c, v a (algebraMap κ K c) = 0) (t : Fin n → K) :
    ∃ (σ : Type) (_ : Fintype σ) (G : σ → K) (j : Fin n → σ), (∀ l, G (j l) = t l) ∧
      ∀ a i, ∃ P : MvPolynomial σ κ, aeval G P = v a (G i) := by
  classical
  obtain ⟨S, hS⟩ := hfg
  obtain ⟨Q, hQ, hQNonneg, hQAux24⟩ :=
    exists_common_denominator_mem_adjoin (κ := κ) hS (Sum.elim (fun p : Fin r × S => v p.1 p.2) t)
  let G : Option (S ⊕ Fin n) → K := fun o => o.elim Q⁻¹ (Sum.elim (fun g => (g : K)) t)
  let B := Algebra.adjoin κ (insert Q⁻¹ (S : Set K))
  have hSB : Algebra.adjoin κ (S : Set K) ≤ B := Algebra.adjoin_mono (Set.subset_insert _ _)
  have hLeG : B ≤ Algebra.adjoin κ (Set.range G) := by
    refine Algebra.adjoin_mono ?_
    rintro x (rfl | hx)
    · exact ⟨none, rfl⟩
    · exact ⟨some (Sum.inl ⟨x, hx⟩), rfl⟩
  have hInv12 : Q⁻¹ ∈ B := Algebra.subset_adjoin (Set.mem_insert _ _)
  have hDivEq2 : ∀ y, y * Q ∈ Algebra.adjoin κ (S : Set K) → y ∈ B := fun y hy => by
    have := B.mul_mem (hSB hy) hInv12
    rwa [mul_inv_cancel_right₀ hQNonneg] at this
  have hMem : ∀ a, ∀ g ∈ (S : Set K), v a g ∈ B := fun a g hg => hDivEq2 _ (hQAux24 (Sum.inl (a, ⟨g, hg⟩)))
  have hvAux7 : ∀ a, ∀ x ∈ Algebra.adjoin κ (S : Set K), v a x ∈ B := fun a x hx =>
    derivation_mem_of_mem_adjoin2 B hSB (v a) (hWitness a) (hMem a) hx
  have hQEval2 : ∀ a, v a Q⁻¹ ∈ B := fun a => by
    rw [Derivation.leibniz_inv, smul_eq_mul, neg_mul]
    exact B.neg_mem (B.mul_mem (B.pow_mem hInv12 2) (hvAux7 a Q hQ))
  have hBMem : ∀ a, ∀ x ∈ B, v a x ∈ B := fun a x hx => by
    refine derivation_mem_of_mem_adjoin2 B le_rfl (v a) (hWitness a) (fun g hg => ?_) hx
    rcases hg with rfl | hg
    · exact hQEval2 a
    · exact hMem a g hg
  have ht : ∀ l, t l ∈ B := fun l => hDivEq2 _ (hQAux24 (Sum.inr l))
  refine ⟨Option (S ⊕ Fin n), inferInstance, G, fun l => some (Sum.inr l), fun l => rfl, fun a i => ?_⟩
  have hmem : v a (G i) ∈ B := by
    rcases i with _ | g | l
    · exact hQEval2 a
    · exact hMem a g g.2
    · exact hBMem a _ (ht l)
  have := hLeG hmem
  rw [Algebra.adjoin_range_eq_range_aeval] at this
  exact (AlgHom.mem_range _).1 this

theorem generated_app_succ_apply {m : ℕ} (u : Fin (m + 1) → Derivation ℚ K K) (x : K) :
    generated_app u x = u 0 (generated_app (fun j => u j.succ) x) := by
  simp [generated_app, List.ofFn_succ, List.prod_cons, Module.End.mul_apply]

theorem exists_iterated_derivative_polynomial {σ : Type} (G : σ → K) {r : ℕ} (v : Fin r → Derivation ℚ K K)
    (hWitness : ∀ a c, v a (algebraMap κ K c) = 0) (Q : Fin r → σ → MvPolynomial σ κ)
    (hQ : ∀ a i, aeval G (Q a i) = v a (G i)) (d : ℕ) (hd : ∀ a i, (Q a i).totalDegree ≤ d) :
    ∀ (m : ℕ) (a : Fin m → Fin r) (P : MvPolynomial σ κ), ∃ P' : MvPolynomial σ κ,
      P'.totalDegree ≤ P.totalDegree + m * d ∧ aeval G P' = generated_app (v ∘ a) (aeval G P) := by
  intro m
  induction m with
  | zero => intro a P; exact ⟨P, by simp, by simp [generated_app]⟩
  | succ m ih =>
    intro a P
    obtain ⟨P', hIndexWeightEq, heq⟩ := ih (a ∘ Fin.succ) P
    refine ⟨mkDerivation κ (Q (a 0)) P', ?_, ?_⟩
    · have := total_degree_mk_derivation_le (Q (a 0)) d (hd (a 0)) P'
      rw [add_mul, one_mul, ← add_assoc]
      omega
    · rw [aeval_mk_derivation G (v (a 0)) (hWitness (a 0)) (Q (a 0)) (hQ (a 0)), heq, generated_app_succ_apply]
      rfl

theorem monomial_derivative_model_of_fg (hfg : (⊤ : IntermediateField κ K).FG) {r n : ℕ} (v : Fin r → Derivation ℚ K K)
    (hWitness : ∀ a c, v a (algebraMap κ K c) = 0) (t : Fin n → K) :
    ∃ (N C : ℕ) (G : Fin N → K), ∀ (k m : ℕ) (a : Fin m → Fin r) (b : Fin n → Fin k),
      ∃ P : MvPolynomial (Fin N) κ, P.totalDegree ≤ C * (k + m) ∧ aeval G P = generated_app (v ∘ a) (power2 t b) := by
  classical
  obtain ⟨σ, _, G, j, hj, hG⟩ := exists_finite_derivation_stable_generators hfg v hWitness t
  choose Q hQ using hG
  let d := Finset.univ.sup fun p : Fin r × σ => (Q p.1 p.2).totalDegree
  have hd : ∀ a i, (Q a i).totalDegree ≤ d := fun a i =>
    Finset.le_sup (f := fun p : Fin r × σ => (Q p.1 p.2).totalDegree) (Finset.mem_univ (a, i))
  let e := Fintype.equivFin σ
  refine ⟨Fintype.card σ, n + d, G ∘ e.symm, fun k m a b => ?_⟩
  let P₀ : MvPolynomial σ κ := ∏ l, X (j l) ^ (b l : ℕ)
  have hP₀ : aeval G P₀ = power2 t b := by
    simp only [P₀, power2, map_prod, map_pow, aeval_X, hj]
  have hDegreeBound5 : P₀.totalDegree ≤ n * k := by
    refine (totalDegree_finsetProd _ _).trans ?_
    calc ∑ l, (X (j l) ^ (b l : ℕ) : MvPolynomial σ κ).totalDegree
        ≤ ∑ _l : Fin n, k := Finset.sum_le_sum fun l _ => by
          rw [totalDegree_X_pow]; exact (b l).2.le
      _ = n * k := by simp
  obtain ⟨P', hIndexWeightEq, heq⟩ := exists_iterated_derivative_polynomial G v hWitness Q hQ d hd m a P₀
  refine ⟨rename e P', ?_, ?_⟩
  · have h1 := totalDegree_rename_le e P'
    have h2 : (n + d) * (k + m) = n * k + m * d + (n * m + d * k) := by ring
    rw [h2]
    omega
  · rw [aeval_rename, ← hP₀, ← heq]
    congr 1
    ext i
    simp

end ArithmeticCore.V.AbcCriteria.Main9.DegreeTheory

namespace ArithmeticCore.V.AbcCriteria.Main9

theorem derivative_monomial_polynomial_model : DerivativeMonomialPolynomialModel := by
  intro 𝒮 X r n v t hWitness
  exact DegreeTheory.monomial_derivative_model_of_fg X.fg v (fun a c => hWitness.1 a c c.2) t

end ArithmeticCore.V.AbcCriteria.Main9
