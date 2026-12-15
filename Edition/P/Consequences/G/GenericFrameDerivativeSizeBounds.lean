/- Reading edition
Uses a normalized matrix of logarithmic form values and coordinate size bounds over a
transcendence basis to bound frame derivatives by ten growth iterations.
-/

module
public import P.Consequences.E.EffectiveFrameAndLocalHeightStatements
public import P.Consequences.D.DerivationsAndTranscendenceBases
import P.Vojta.P.PolynomialCoefficientNormEstimates
import P.Consequences.E.EvaluationAfterParameterSpecialization

@[expose] public section

noncomputable section
namespace ArithmeticResults.LogCotangent2
namespace DeriveBoundedFrameExistence
open MvPolynomial ArithmeticCore.V.Vojta

theorem self_le_of_isGrowthFunction {G : ℕ → ℕ} (hG : Good G) (b : ℕ) : b ≤ G b :=
  le_trans (by omega) (le_trans (Nat.le_self_pow (by omega) (b + 2)) (hG.2 b))

theorem iterate_mono_of_isGrowthFunction {G : ℕ → ℕ} (hG : Good G) {i j : ℕ} (hij : i ≤ j) (b : ℕ) : G^[i] b ≤ G^[j] b := by
  obtain ⟨d, rfl⟩ := Nat.exists_eq_add_of_le hij
  rw [add_comm, Function.iterate_add_apply]
  exact Function.id_le_iterate_of_id_le (self_le_of_isGrowthFunction hG) d _

theorem two_mul_add_two_le_of_isGrowthFunction {G : ℕ → ℕ} (hG : Good G) (b : ℕ) : 2 * b + 2 ≤ G b := by
  have h1 : 2 * b + 2 ≤ (b + 2) ^ 2 := by nlinarith
  exact h1.trans ((Nat.pow_le_pow_right (by omega) (by omega : 2 ≤ b + 2)).trans (hG.2 b))

private theorem derivation_finset_sum_apply4 {R K κ : Type} [CommRing R] [Field K] [Algebra R K] (s : Finset κ)
    (f : κ → Derivation R K K) (x : K) : (∑ j ∈ s, f j) x = ∑ j ∈ s, f j x :=
  map_sum (AddMonoidHom.mk' (fun D : Derivation R K K => D x) fun _ _ => rfl) f s

private theorem value_eq_sum_repr_mul {k : Type} [Field k] {r : ℕ} {ι : Type} {ρ : ι → MvPolynomial (Fin (r + 1)) k}
    {ω : importedLogForms ρ} {K : Type} [Field K] [Algebra k K] {o : Fin (r + 1)} {ξ : Fin (r + 1) → K}
    (Φ : ω.GenericFrame o ξ) (D : Derivation k K K) (a : Fin ω.g) :
    ω.value2 a o ξ D = ∑ j, Φ.D.repr D j * algebraMap k K (Φ.e j a) := by
  have hD : ∀ y, D y = ∑ j, Φ.D.repr D j * Φ.D j y := fun y => by
    conv_lhs => rw [← Φ.D.sum_repr D]
    simp only [derivation_finset_sum_apply4, Derivation.smul_apply, smul_eq_mul]
  simp only [← Φ.coeffEq, importedLogForms.value2, hD, Finset.mul_sum]
  rw [Finset.sum_comm]
  exact Finset.sum_congr rfl fun j _ => Finset.sum_congr rfl fun l _ => by ring

private theorem algOfSize_two_one {τ K : Type} [CommRing K] (y : τ → K) : AlgOfSize2 2 y 1 := by
  refine ⟨X none - 1, fun h => ?_, (bounded_X _).sub2 (bounded_one 1), by simp⟩
  have := congrArg (eval fun _ => (0 : ℤ)) h
  simp at this

private theorem algOfSize_one_zero {τ K : Type} [CommRing K] (y : τ → K) : AlgOfSize2 1 y 0 :=
  ⟨X none, X_ne_zero _, bounded_X _, by simp⟩

theorem algOfSize_derivation_apply {G : ℕ → ℕ} (hG : Good G) (hL : Size2.BoxEstimates G) {g m : ℕ} {k : Type} [Field k] [NumberField k]
    {θ : k} {r : ℕ} {ι : Type} [Fintype ι] {ρ : ι → MvPolynomial (Fin (r + 1)) k} {ω : importedLogForms ρ}
    (hD : DataOfSize2 g θ ρ ω) {K : Type} [Field K] [CharZero K] [Algebra k K] {o : Fin (r + 1)}
    {ξ : Fin (r + 1) → K} (Φ : ω.GenericFrame o ξ) {a : Fin Φ.n → Fin ω.g}
    (ha : ∀ i j, Φ.e i (a j) = if i = j then 1 else 0) {T : Finset (Fin (r + 1))}
    (hT : IsTranscendenceBasis ℚ (fun t : T => ξ t)) (hm : g ≤ m) (hξ : ∀ l, AlgOfSize2 m (fun t : T => ξ t) (ξ l))
    (i : Fin Φ.n) (l : Fin (r + 1)) : AlgOfSize2 (G^[10] m) (fun t : T => ξ t) (Φ.D i (ξ l)) := by
  classical
  obtain ⟨hMAux8, hResult2, -, -, -, -, -, hDerivationAux, -⟩ := hL
  set y : T → K := fun t => ξ t with hy
  let E : IndependentParameterField := { K := K, τ := T, y := y, indep := hT.1 }
  have hInd2 : ∀ {i j : ℕ} {x : K}, i ≤ j → AlgOfSize2 (G^[i] m) y x → AlgOfSize2 (G^[j] m) y x :=
    fun hij h => h.mono (iterate_mono_of_isGrowthFunction hG hij m)
  have hStep17 : ∀ {i : ℕ} {x : K}, AlgOfSize2 (G (G^[i] m)) y x → AlgOfSize2 (G^[i + 1] m) y x := fun h => by
    rwa [Function.iterate_succ_apply']
  have hLogEq : r + 1 ≤ g := hD.2.2.2.1
  have hCardLeT : Fintype.card T ≤ m := by
    have := Finset.card_le_univ T
    simp only [Fintype.card_fin] at this
    rw [Fintype.card_coe]
    omega
  have hMG : ∀ i, m ≤ G^[i] m := fun i => Function.id_le_iterate_of_id_le (self_le_of_isGrowthFunction hG) i m
  have h2 : 2 ≤ G m := le_trans (by omega) (two_mul_add_two_le_of_isGrowthFunction hG m)
  have hθ : AlgOfSize2 g y (algebraMap k K θ) := by
    obtain ⟨μ, hμ0, hSpan5, hRelBound4⟩ := hD.2.1
    refine ⟨rename (fun _ => none) μ, fun h0 => hμ0 ?_, hSpan5.rename _, ?_⟩
    · exact rename_injective _ (fun _ _ _ => rfl) (h0.trans (map_zero _).symm)
    · rw [aeval_rename]
      have h := comp_aeval_apply (f := fun _ : Unit => θ) (algebraMap k K).toIntAlgHom μ
      rw [hRelBound4, map_zero] at h
      exact h.symm
  obtain ⟨b, hb⟩ := FieldDerivations.exists_dual_derivation_basis2 (E := ℚ) (C := K) (K := K) hT
  have hExp : ∀ (D : Derivation ℚ K K) x, D x = ∑ t, D (y t) * b t x := by
    intro D x
    have hr : ∀ s, b.repr D s = D (y s) := by
      intro s
      have h := congrArg (fun D' : Derivation ℚ K K => D' (y s)) (b.sum_repr D)
      simp only [derivation_finset_sum_apply4, Derivation.smul_apply, smul_eq_mul, hb, mul_ite, mul_one, mul_zero,
        Finset.sum_ite_eq', Finset.mem_univ, if_true] at h
      exact h
    conv_lhs => rw [← b.sum_repr D]
    simp only [derivation_finset_sum_apply4, Derivation.smul_apply, smul_eq_mul, hr]
  have hbSize : ∀ t l, AlgOfSize2 (G^[2] m) y (b t (ξ l)) := by
    intro t l
    refine hStep17 (hDerivationAux E (G m) (b t) (ξ l) ⟨(hCardLeT.trans (hMG 1)), (hCardLeT.trans (hMG 1)), fun s => ?_⟩
      ((hξ l).mono (hMG 1)))
    change AlgOfSize2 (G m) y (b t (y s))
    rw [hb]
    split_ifs
    · exact (algOfSize_two_one y).mono h2
    · exact (algOfSize_one_zero y).mono (by omega)
  let M : Matrix (Fin Φ.n) T K := fun j t => ω.value2 (a j) o ξ (b t)
  have hM : ∀ j t, AlgOfSize2 (G^[3] m) y (M j t) := by
    intro j t
    choose q hq hqc using fun l => hD.2.2.2.2.2.2.2 (a j) o l
    let extendedXi : Option (Fin (r + 1)) → K := fun o' => o'.elim (algebraMap k K θ) ξ
    have hc : ∀ l, aeval ξ (ω.c (a j) o l) = aeval extendedXi (q l) := fun l => by
      rw [GeneratedCotangent2.aeval_eq_aeval_specialise θ (q l) extendedXi rfl, hqc l]
      rfl
    let w : Option (Fin (r + 1)) ⊕ Fin (r + 1) → K := Sum.elim extendedXi fun l => b t (ξ l)
    let P : MvPolynomial (Option (Fin (r + 1)) ⊕ Fin (r + 1)) ℤ := ∑ l, rename Sum.inl (q l) * X (Sum.inr l)
    have hP : Bounded2 (G^[2] m) P := by
      have h := Bounded2.sum2 Finset.univ (fun l => rename Sum.inl (q l) *
        (X (Sum.inr l) : MvPolynomial (Option (Fin (r + 1)) ⊕ Fin (r + 1)) ℤ))
        (fun l _ => ((hq l).rename Sum.inl).mul (bounded_X _))
      refine h.mono ?_
      rw [Finset.card_univ, Fintype.card_fin]
      have hGOne : G m ≤ G^[2] m := by simpa using iterate_mono_of_isGrowthFunction hG (by omega : 1 ≤ 2) m
      have := two_mul_add_two_le_of_isGrowthFunction hG m
      omega
    have hx : M j t = aeval w P := by
      simp only [M, P, importedLogForms.value2, map_sum, map_mul, aeval_rename, aeval_X, Sum.elim_inr]
      refine Finset.sum_congr rfl fun l _ => ?_
      rw [hc l]
      rfl
    refine hStep17 ((hResult2 E (G^[2] m) _).1 w (M j t) (fun v => ?_)
      ⟨P, 1, hP, bounded_one _, by simp, by rw [map_one, one_mul, hx]⟩)
    rcases v with (_ | l) | l
    · exact hθ.mono (hm.trans (hMG 2))
    · exact (hξ l).mono (hMG 2)
    · exact hbSize t l
  let N : Matrix T (Fin Φ.n) K := fun t i => Φ.D i (ξ t)
  have hVal2 : ∀ (D : Derivation k K K) j, ω.value2 (a j) o ξ D = ∑ t, M j t * D (y t) := by
    intro D j
    have hx : ∀ x, D x = ∑ t, D (y t) * b t x := fun x => hExp (D.restrictScalars ℚ) x
    calc ω.value2 (a j) o ξ D = ∑ l', aeval ξ (ω.c (a j) o l') * ∑ t, D (y t) * b t (ξ l') :=
          Finset.sum_congr rfl fun l' _ => by rw [hx (ξ l')]
      _ = ∑ t, M j t * D (y t) := by
          simp only [M, importedLogForms.value2, Finset.mul_sum, Finset.sum_mul]
          rw [Finset.sum_comm]
          exact Finset.sum_congr rfl fun t _ => Finset.sum_congr rfl fun l' _ => by ring
  have hMN : M * N = 1 := by
    ext j i'
    rw [Matrix.mul_apply, Matrix.one_apply]
    have h := hVal2 (Φ.D i') j
    rw [Φ.coeffEq, ha] at h
    rw [← h]
    by_cases hij : i' = j
    · subst hij
      simp
    · simp [hij, Ne.symm hij]
  have hNM : N * M = 1 := by
    ext s t
    rw [Matrix.mul_apply, Matrix.one_apply]
    obtain ⟨v, hWitness⟩ := FieldDerivations.exists_derivation_over_of_vanishes (E := ℚ) (C := k) (K := K) (b t) fun f =>
      FieldDerivations.derivation_eq_zero_of_isAlgebraic (b t) (Algebra.IsAlgebraic.isAlgebraic (R := ℚ) f).algebraMap
    have hvb : (⇑v : K → K) = ⇑(b t) := funext hWitness
    have hrep : ∀ j, Φ.D.repr v j = M j t := by
      intro j
      have h := value_eq_sum_repr_mul Φ v (a j)
      simp only [ha, apply_ite, map_one, map_zero, mul_ite, mul_one, mul_zero, Finset.sum_ite_eq',
        Finset.mem_univ, if_true] at h
      rw [← h]
      change ω.value2 (a j) o ξ v = ω.value2 (a j) o ξ (b t)
      rw [hvb]
    have hvx : v (ξ s) = ∑ j, M j t * Φ.D j (ξ s) := by
      conv_lhs => rw [← Φ.D.sum_repr v]
      simp only [derivation_finset_sum_apply4, Derivation.smul_apply, smul_eq_mul, hrep]
    rw [hWitness] at hvx
    change b t (y s) = _ at hvx
    rw [hb] at hvx
    simp only [N]
    rw [show (∑ j, Φ.D j (ξ s) * M j t) = ∑ j, M j t * Φ.D j (ξ s) from
      Finset.sum_congr rfl fun j _ => mul_comm _ _, ← hvx]
    by_cases hst : s = t
    · subst hst
      simp
    · simp [hst, Ne.symm hst]
  have hcard : Fintype.card T = Φ.n := by
    let f : (T → K) ≃ₗ[K] (Fin Φ.n → K) := LinearEquiv.ofLinear (Matrix.mulVecLin M) (Matrix.mulVecLin N)
      (by rw [← Matrix.mulVecLin_mul, hMN, Matrix.mulVecLin_one]) (by rw [← Matrix.mulVecLin_mul, hNM, Matrix.mulVecLin_one])
    simpa using f.finrank_eq
  let e : Fin Φ.n ≃ T := (Fintype.equivFinOfCardEq hcard).symm
  let M' : Matrix (Fin Φ.n) (Fin Φ.n) K := M.submatrix id e
  have hMNAux : M' * N.submatrix e id = 1 := by
    rw [Matrix.submatrix_mul_equiv, hMN, Matrix.submatrix_id_id]
  have hDetAux4 : M'.det ≠ 0 := Matrix.det_ne_zero_of_right_inverse hMNAux
  have hN : ∀ t, N t i = (M'.det)⁻¹ * (M'.updateRow i (Pi.single (e.symm t) 1)).det := by
    intro t
    have h1 : N t i = (N.submatrix e id) (e.symm t) i := by simp
    rw [h1, ← Matrix.inv_eq_right_inv hMNAux, Matrix.inv_def, Matrix.smul_apply, Matrix.adjugate_apply,
      Ring.inverse_eq_inv, smul_eq_mul]
  have hCardLe44 : Fintype.card (Fin Φ.n) ≤ G^[3] m := by
    rw [Fintype.card_fin, ← hcard]
    exact hCardLeT.trans (hMG 3)
  have h3 : 2 ≤ G^[3] m := h2.trans (by simpa using iterate_mono_of_isGrowthFunction hG (by omega : 1 ≤ 3) m)
  have hM' : ∀ (A : Matrix (Fin Φ.n) (Fin Φ.n) K), (∀ j j', A j j' = M' j j' ∨ A j j' = 0 ∨ A j j' = 1) →
      AlgOfSize2 (G^[4] m) y A.det := by
    intro A hA
    refine hStep17 ((hResult2 E (G^[3] m) (Fin Φ.n)).2 A hCardLe44 fun j j' => ?_)
    rcases hA j j' with h | h | h <;> rw [h]
    · exact hM j (e j')
    · exact (algOfSize_one_zero y).mono (by omega)
    · exact (algOfSize_two_one y).mono h3
  have hAlgSize4 : ∀ t, AlgOfSize2 (G^[6] m) y (N t i) := by
    intro t
    rw [hN t]
    have hd := hM' M' fun j j' => Or.inl rfl
    have hu := hM' (M'.updateRow i (Pi.single (e.symm t) 1)) fun j j' => by
      rw [Matrix.updateRow_apply]
      split_ifs
      · rw [Pi.single_apply]
        split_ifs
        · exact Or.inr (Or.inr rfl)
        · exact Or.inr (Or.inl rfl)
      · exact Or.inl rfl
    have hinv := hStep17 (hMAux8 E (G^[4] m) _ _ hd hd).2.2.2.1
    exact hStep17 (hMAux8 E (G^[5] m) _ _ hinv (hInd2 (by omega) hu)).2.1
  refine hInd2 (by omega : 7 ≤ 10) (hStep17 (hDerivationAux E (G^[6] m) ((Φ.D i).restrictScalars ℚ) (ξ l)
    ⟨hCardLeT.trans (hMG 6), hCardLeT.trans (hMG 6), fun s => hAlgSize4 s⟩ ((hξ l).mono (hMG 6))))

end DeriveBoundedFrameExistence
end ArithmeticResults.LogCotangent2
