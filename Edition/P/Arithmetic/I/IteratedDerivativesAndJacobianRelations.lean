/- Reading edition
Bounds iterated partial derivatives and uses the derivation chain rule with two
nonsingular Jacobians to obtain a small relation with two nonvanishing partial
derivatives.
-/

module
public import P.Arithmetic.A.AlgebraicModelAndDescentReductions

@[expose] public section

noncomputable section
namespace ArithmeticCore.UniformSelection.PolyNorms
open MvPolynomial IntermediateField

namespace JacobianRelations

section Poly
variable {σ : Type}

theorem exponent_le_exponent_sum (m : σ →₀ ℕ) (o : σ) : m o ≤ m.sum fun _ e => e := by
  classical
  by_cases h : m o = 0
  · rw [h]
    exact Nat.zero_le _
  · exact Finset.single_le_sum (f := fun i => m i) (fun _ _ => Nat.zero_le _) (Finsupp.mem_support_iff.2 h)

theorem sum_exponents_add_single_one5 (m : σ →₀ ℕ) (o : σ) :
    ((m + Finsupp.single o 1).sum fun _ e => e) = (m.sum fun _ e => e) + 1 := by
  rw [Finsupp.sum_add_index' (fun _ => rfl) (fun _ _ _ => rfl), Finsupp.sum_single_index rfl]

theorem coeff_add_single_ne_zero_of_pderiv_support {o : σ} {p : MvPolynomial σ ℤ} {m : σ →₀ ℕ} (hm : m ∈ (pderiv o p).support) :
    p.coeff (m + Finsupp.single o 1) ≠ 0 := by
  intro h0
  apply mem_support_iff.1 hm
  rw [coeff_pderiv, h0, zero_mul]

theorem pderiv_eq_zero_iff_support (o : σ) (p : MvPolynomial σ ℤ) : pderiv o p = 0 ↔ ∀ m ∈ p.support, m o = 0 := by
  classical
  constructor
  · intro h m hm
    by_contra hmo
    have hle : Finsupp.single o 1 ≤ m := Finsupp.single_le_iff.2 (Nat.one_le_iff_ne_zero.2 hmo)
    have hc : (pderiv o p).coeff (m - Finsupp.single o 1) = (0 : MvPolynomial σ ℤ).coeff (m - Finsupp.single o 1) := by
      rw [h]
    rw [coeff_pderiv, tsub_add_cancel_of_le hle] at hc
    have hpos : (((m - Finsupp.single o 1 : σ →₀ ℕ) o : ℕ) : ℤ) + 1 ≠ 0 := by positivity
    exact (mem_support_iff.1 hm) ((mul_eq_zero.1 (hc.trans (by simp))).resolve_right hpos)
  · intro h
    ext m
    have hz : p.coeff (m + Finsupp.single o 1) = 0 := by
      by_contra hc
      have h' := h _ (mem_support_iff.2 hc)
      rw [Finsupp.add_apply, Finsupp.single_eq_same] at h'
      omega
    rw [coeff_pderiv, hz, zero_mul]
    simp

theorem total_degree_pderiv_add_one_le (o : σ) (p : MvPolynomial σ ℤ) (h : pderiv o p ≠ 0) :
    (pderiv o p).totalDegree + 1 ≤ p.totalDegree := by
  classical
  obtain ⟨m, hm, hmax⟩ := Finset.exists_mem_eq_sup (pderiv o p).support
    (Finset.nonempty_iff_ne_empty.2 (mt support_eq_empty.1 h)) (fun s => s.sum fun _ e => e)
  have hle := le_totalDegree (mem_support_iff.2 (coeff_add_single_ne_zero_of_pderiv_support hm))
  rw [sum_exponents_add_single_one5] at hle
  rw [totalDegree, hmax]
  exact hle

theorem total_degree_pderiv_le (o : σ) (p : MvPolynomial σ ℤ) : (pderiv o p).totalDegree ≤ p.totalDegree := by
  by_cases h : pderiv o p = 0
  · rw [h, totalDegree_zero]
    exact Nat.zero_le _
  · have := total_degree_pderiv_add_one_le o p h
    omega

theorem coeff_l1_norm_pderiv_le5 (o : σ) (p : MvPolynomial σ ℤ) : coeffNatAbsSum5 (pderiv o p) ≤ p.totalDegree * coeffNatAbsSum5 p := by
  classical
  unfold coeffNatAbsSum5
  calc ∑ m ∈ (pderiv o p).support, ((pderiv o p).coeff m).natAbs
      ≤ ∑ m ∈ (pderiv o p).support, p.totalDegree * (p.coeff (m + Finsupp.single o 1)).natAbs := by
        refine Finset.sum_le_sum fun m hm => ?_
        have hle := le_totalDegree (mem_support_iff.2 (coeff_add_single_ne_zero_of_pderiv_support hm))
        rw [sum_exponents_add_single_one5] at hle
        have hmo := exponent_le_exponent_sum m o
        rw [coeff_pderiv, Int.natAbs_mul, mul_comm]
        have habs : (((m o : ℕ) : ℤ) + 1).natAbs = m o + 1 := by
          have := Int.natAbs_of_nonneg (show (0 : ℤ) ≤ ((m o : ℕ) : ℤ) + 1 by positivity)
          omega
        rw [habs]
        exact Nat.mul_le_mul_right _ (by omega)
    _ = p.totalDegree * ∑ m ∈ (pderiv o p).support, (p.coeff (m + Finsupp.single o 1)).natAbs := by
        rw [Finset.mul_sum]
    _ ≤ p.totalDegree * ∑ m ∈ p.support, (p.coeff m).natAbs := by
        refine Nat.mul_le_mul_left _ ?_
        have hSumShiftSupport := Finset.sum_map (pderiv o p).support (addRightEmbedding (Finsupp.single o 1))
          (fun m => (p.coeff m).natAbs)
        simp only [addRightEmbedding_apply] at hSumShiftSupport
        rw [← hSumShiftSupport]
        refine Finset.sum_le_sum_of_subset_of_nonneg ?_ fun _ _ _ => Nat.zero_le _
        intro m' hm'
        obtain ⟨m, hm, rfl⟩ := Finset.mem_map.1 hm'
        exact mem_support_iff.2 (coeff_add_single_ne_zero_of_pderiv_support hm)

theorem succ_le_pow_of_two_le2 {X : ℕ} (hX : 2 ≤ X) (c : ℕ) : c + 1 ≤ X ^ c := by
  induction c with
  | zero => simp
  | succ c ih =>
    rw [pow_succ]
    nlinarith

def iteratedPderiv (l : List σ) (p : MvPolynomial σ ℤ) : MvPolynomial σ ℤ := l.foldr (fun o q => pderiv o q) p

theorem iterated_pderiv_bounds2 (l : List σ) (p : MvPolynomial σ ℤ) (h : iteratedPderiv l p ≠ 0) :
    (iteratedPderiv l p).totalDegree + l.length ≤ p.totalDegree ∧
      coeffNatAbsSum5 (iteratedPderiv l p) ≤ p.totalDegree ^ l.length * coeffNatAbsSum5 p := by
  induction l with
  | nil => simp [iteratedPderiv]
  | cons o l ih =>
    have h' : pderiv o (iteratedPderiv l p) ≠ 0 := h
    have hq : iteratedPderiv l p ≠ 0 := by
      intro h0
      apply h'
      rw [h0, map_zero]
    obtain ⟨h1, h2⟩ := ih hq
    have h3 := total_degree_pderiv_add_one_le o _ h'
    have h4 := coeff_l1_norm_pderiv_le5 o (iteratedPderiv l p)
    refine ⟨?_, ?_⟩
    · show (pderiv o (iteratedPderiv l p)).totalDegree + (l.length + 1) ≤ _
      omega
    · show coeffNatAbsSum5 (pderiv o (iteratedPderiv l p)) ≤ p.totalDegree ^ (l.length + 1) * coeffNatAbsSum5 p
      calc coeffNatAbsSum5 (pderiv o (iteratedPderiv l p)) ≤ (iteratedPderiv l p).totalDegree * coeffNatAbsSum5 (iteratedPderiv l p) := h4
        _ ≤ p.totalDegree * (p.totalDegree ^ l.length * coeffNatAbsSum5 p) := Nat.mul_le_mul (by omega) h2
        _ = p.totalDegree ^ (l.length + 1) * coeffNatAbsSum5 p := by ring

theorem small_iterated_pderiv2 {X c : ℕ} (hX : 2 ≤ X) {p : MvPolynomial σ ℤ} (hp : Small2 X c p) (l : List σ)
    (h : iteratedPderiv l p ≠ 0) : Small2 X (c * c + c) (iteratedPderiv l p) := by
  obtain ⟨h1, h2⟩ := iterated_pderiv_bounds2 l p h
  obtain ⟨hd, hn⟩ := hp
  have hlen : l.length ≤ c := by omega
  refine ⟨by nlinarith, ?_⟩
  have hBoundAtC := succ_le_pow_of_two_le2 hX c
  calc coeffNatAbsSum5 (iteratedPderiv l p) ≤ p.totalDegree ^ l.length * coeffNatAbsSum5 p := h2
    _ ≤ (c + 1) ^ c * X ^ c := by
        refine Nat.mul_le_mul ?_ hn
        calc p.totalDegree ^ l.length ≤ (c + 1) ^ l.length := Nat.pow_le_pow_left (by omega) _
          _ ≤ (c + 1) ^ c := Nat.pow_le_pow_right (Nat.succ_pos c) hlen
    _ ≤ (X ^ c) ^ c * X ^ c := Nat.mul_le_mul_right _ (Nat.pow_le_pow_left hBoundAtC c)
    _ = X ^ (c * c + c) := by rw [← pow_mul, ← pow_add]

theorem iterated_pderiv_preserves_absence (o : σ) (p : MvPolynomial σ ℤ) (hp : ∀ m ∈ p.support, m o = 0)
    (l : List σ) : ∀ m ∈ (iteratedPderiv l p).support, m o = 0 := by
  induction l with
  | nil => exact hp
  | cons o' l ih =>
    intro m hm
    have hm' : m ∈ (pderiv o' (iteratedPderiv l p)).support := hm
    have h := ih _ (mem_support_iff.2 (coeff_add_single_ne_zero_of_pderiv_support hm'))
    rw [Finsupp.add_apply] at h
    omega

theorem exists_maximal_vanishing_pderiv {R : Type} [CommRing R] (u : σ → R) (p : MvPolynomial σ ℤ) (hp : p ≠ 0)
    (hu : aeval u p = 0) : ∃ l : List σ, iteratedPderiv l p ≠ 0 ∧ aeval u (iteratedPderiv l p) = 0 ∧
      ∀ o, aeval u (pderiv o (iteratedPderiv l p)) = 0 → pderiv o (iteratedPderiv l p) = 0 := by
  classical
  have hex : ∃ n, ∃ l : List σ, iteratedPderiv l p ≠ 0 ∧ aeval u (iteratedPderiv l p) = 0 ∧
      (iteratedPderiv l p).totalDegree = n := ⟨_, [], hp, hu, rfl⟩
  obtain ⟨l, hDerivNeZero6, hlu, hln⟩ := Nat.find_spec hex
  refine ⟨l, hDerivNeZero6, hlu, fun o ho => ?_⟩
  by_contra hNonzero
  have hlt := total_degree_pderiv_add_one_le o _ hNonzero
  exact Nat.find_min hex (m := (pderiv o (iteratedPderiv l p)).totalDegree) (by omega) ⟨o :: l, hNonzero, ho, rfl⟩

end Poly

section Jacobian

theorem det_eq_zero_of_polynomial_relation (chainRule : DerivationChainRule) {K : Type} [Field K] [CharZero K] {ι : Type} [Fintype ι]
    {s : ℕ} (D : Fin s → Derivation ℤ K K) (u : ι → K) (e : Fin s → ι) (he : Function.Injective e)
    (Q : MvPolynomial ι ℤ) (hQ : Q ≠ 0) (hAevalZero16 : aeval u Q = 0)
    (hout : ∀ o, o ∉ Set.range e → pderiv o Q = 0) :
    (Matrix.of fun a i => D i (u (e a))).det = 0 := by
  classical
  obtain ⟨l, hDerivNeZero6, hlu, hBelowFind⟩ := exists_maximal_vanishing_pderiv u Q hQ hAevalZero16
  have hPderivZeroOutsideRange : ∀ o, o ∉ Set.range e → pderiv o (iteratedPderiv l Q) = 0 := fun o ho =>
    (pderiv_eq_zero_iff_support o _).2 (iterated_pderiv_preserves_absence o Q ((pderiv_eq_zero_iff_support o Q).1 (hout o ho)) l)
  have hExistsNonzeroPderivEval : ∃ a, aeval u (pderiv (e a) (iteratedPderiv l Q)) ≠ 0 := by
    by_contra hno
    push_neg at hno
    have hz : ∀ o, pderiv o (iteratedPderiv l Q) = 0 := by
      intro o
      by_cases ho : o ∈ Set.range e
      · obtain ⟨a, rfl⟩ := ho
        exact hBelowFind _ (hno a)
      · exact hPderivZeroOutsideRange o ho
    have hsupp : ∀ m ∈ (iteratedPderiv l Q).support, m = 0 := fun m hm =>
      Finsupp.ext fun o => (pderiv_eq_zero_iff_support o _).1 (hz o) m hm
    have hR : iteratedPderiv l Q = C ((iteratedPderiv l Q).coeff 0) := by
      rw [← totalDegree_eq_zero_iff_eq_C]
      apply Nat.eq_zero_of_le_zero
      rw [totalDegree]
      apply Finset.sup_le
      intro m hm
      rw [hsupp m hm]
      simp
    have hc0 : (iteratedPderiv l Q).coeff 0 ≠ 0 := fun h0 => hDerivNeZero6 (by rw [hR, h0, map_zero])
    apply hc0
    have h := hlu
    rw [hR, aeval_C, eq_intCast] at h
    exact_mod_cast h
  obtain ⟨a₀, ha₀⟩ := hExistsNonzeroPderivEval
  apply Matrix.exists_vecMul_eq_zero_iff.1
  refine ⟨fun a => aeval u (pderiv (e a) (iteratedPderiv l Q)), fun h => ha₀ (congrFun h a₀), ?_⟩
  funext i
  have hDerivEval := chainRule K ι (D i) u (iteratedPderiv l Q)
  rw [hlu, map_zero] at hDerivEval
  simp only [Matrix.vecMul, dotProduct, Matrix.of_apply, Pi.zero_apply]
  calc ∑ a, aeval u (pderiv (e a) (iteratedPderiv l Q)) * D i (u (e a))
      = ∑ o ∈ Finset.univ.image e, aeval u (pderiv o (iteratedPderiv l Q)) * D i (u o) :=
        by rw [Finset.sum_image fun a _ b _ h => he h]
    _ = ∑ o, aeval u (pderiv o (iteratedPderiv l Q)) * D i (u o) := by
        refine Finset.sum_subset (Finset.subset_univ _) fun o _ ho => ?_
        have hno : o ∉ Set.range e := fun ⟨a, ha⟩ => ho (Finset.mem_image.2 ⟨a, Finset.mem_univ _, ha⟩)
        rw [hPderivZeroOutsideRange o hno, map_zero, zero_mul]
    _ = 0 := hDerivEval.symm

theorem exists_small_relation_two_pderivs (chainRule : DerivationChainRule) {K : Type} [Field K] [CharZero K] {s : ℕ}
    (D : Fin s → Derivation ℤ K K) (v : Option (Fin s) → K) (j : Fin s)
    (h1 : (Matrix.of fun a i => D i (v (some a))).det ≠ 0)
    (h2 : (Matrix.of fun a i => D i (Function.update (fun i => v (some i)) j (v none) a)).det ≠ 0)
    {X c : ℕ} (hX : 2 ≤ X) (P₀ : MvPolynomial (Option (Fin s)) ℤ) (hP₀ : P₀ ≠ 0) (hs : Small2 X c P₀)
    (hWitness : aeval v P₀ = 0) :
    ∃ P, Small2 X (c * c + c) P ∧ aeval v P = 0 ∧ aeval v (pderiv none P) ≠ 0 ∧
      aeval v (pderiv (some j) P) ≠ 0 := by
  classical
  obtain ⟨l, hDerivNeZero6, hlv, hBelowFind⟩ := exists_maximal_vanishing_pderiv v P₀ hP₀ hWitness
  refine ⟨_, small_iterated_pderiv2 hX hs l hDerivNeZero6, hlv, fun h => h1 ?_, fun h => h2 ?_⟩
  · refine det_eq_zero_of_polynomial_relation chainRule D v some (Option.some_injective _) _ hDerivNeZero6 hlv fun o ho => ?_
    cases o with
    | none => exact hBelowFind none h
    | some k => exact absurd ⟨k, rfl⟩ ho
  · let e : Fin s → Option (Fin s) := fun k => if k = j then none else some k
    have he : Function.Injective e := by
      intro k k' hk
      simp only [e] at hk
      split_ifs at hk with h₁ h₂ <;> simp_all
    have hDerivAtV := det_eq_zero_of_polynomial_relation chainRule D v e he _ hDerivNeZero6 hlv fun o ho => by
      cases o with
      | none => exact absurd ⟨j, by simp [e]⟩ ho
      | some k =>
        by_cases hk : k = j
        · subst hk
          exact hBelowFind _ h
        · exact absurd ⟨k, by simp [e, hk]⟩ ho
    convert hDerivAtV using 3
    ext a i
    simp only [Matrix.of_apply, Function.update_apply, e]
    split_ifs <;> rfl

end Jacobian

end JacobianRelations

end ArithmeticCore.UniformSelection.PolyNorms
