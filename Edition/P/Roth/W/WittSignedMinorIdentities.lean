/- Reading edition
Establishes weighted degree bounds and Frobenius identities for signed Witt minors and
constructs bounded row combinations that isolate a chosen column outside an omitted
column.
-/

module
public import P.Roth.W.WittTwoSlotCoefficientExtraction

@[expose] public section

noncomputable section
namespace ArithmeticCore.Roth2.Subspace2
open AuxiliaryTheory AuxiliaryTheory.CoordinateModels.WittPolynomials MvPolynomial

section Weight
variable {p : ℕ} [Fact p.Prime] {S : Type*} [CommRing S] {Φ : WittAuxiliary.Filtration2 S} {m : ℕ}

private theorem hasWittDegreeBound_prod {α : Type*} (t : Finset α) {γ : ℤ} {c : α → WittVector p S}
    (h : ∀ i ∈ t, WittAuxiliary.HasWittDegreeBound Φ γ m (c i)) : WittAuxiliary.HasWittDegreeBound Φ (t.card * γ) m (∏ i ∈ t, c i) := by
  classical
  induction t using Finset.induction_on with
  | empty => rw [Finset.prod_empty, Finset.card_empty, Nat.cast_zero, zero_mul]; exact WittAuxiliary.HasWittDegreeBound.one2
  | insert i t hi ih =>
    rw [Finset.prod_insert hi, Finset.card_insert_of_notMem hi]
    exact ((h i (Finset.mem_insert_self _ _)).mul (ih fun l hl => h l (Finset.mem_insert_of_mem hl))).of_eq2
      (by push_cast; ring)

private theorem hasWittDegreeBound_det {n : Type*} [Fintype n] [DecidableEq n] {γ : ℤ} (M : Matrix n n (WittVector p S))
    (h : ∀ i j, WittAuxiliary.HasWittDegreeBound Φ γ m (M i j)) : WittAuxiliary.HasWittDegreeBound Φ (Fintype.card n * γ) m M.det := by
  rw [Matrix.det_apply]
  refine WittAuxiliary.HasWittDegreeBound.sum2 fun σ _ => ?_
  have hp := hasWittDegreeBound_prod (Φ := Φ) (m := m) Finset.univ fun i _ => h (σ i) i
  rw [Finset.card_univ] at hp
  rcases Int.units_eq_one_or (Equiv.Perm.sign σ) with hs | hs
  · rw [hs, one_smul]; exact hp
  · rw [hs, Units.neg_smul, one_smul]; exact hp.neg2

private theorem hasWittDegreeBound_neg_one_pow (k : ℕ) : WittAuxiliary.HasWittDegreeBound Φ 0 m ((-1 : WittVector p S) ^ k) :=
  ((WittAuxiliary.HasWittDegreeBound.one2 (p := p) (Φ := Φ) (m := m)).neg2.pow k).of_eq2 (by simp)
end Weight

section FixedDimension
variable {N : ℕ}

private theorem skipColumn_injective (j : Fin N) : Function.Injective (skipIndex j) := by
  intro a b h
  have h' := congrArg Fin.val h
  simp only [skipIndex] at h'
  ext
  split_ifs at h' <;> omega

private theorem exists_skipColumn_eq {j i : Fin N} (h : i ≠ j) : ∃ i' : Fin (N - 1), skipIndex j i' = i := by
  have h1 : i.1 ≠ j.1 := fun e => h (Fin.ext e)
  have := i.2
  have := j.2
  by_cases hl : i.1 < j.1
  · refine ⟨⟨i.1, by omega⟩, Fin.ext ?_⟩
    simp only [skipIndex]
    split_ifs <;> omega
  · refine ⟨⟨i.1 - 1, by omega⟩, Fin.ext ?_⟩
    simp only [skipIndex]
    split_ifs <;> omega

private theorem skipColumn_eq_succAbove {n : ℕ} (j : Fin (n + 1)) (i : Fin (n + 1 - 1)) : skipIndex j i = j.succAbove i := by
  have hi : i.1 < n := i.2
  ext
  simp only [skipIndex, Fin.succAbove, Fin.lt_def, Fin.coe_castSucc]
  split_ifs <;> simp_all
end FixedDimension

private theorem sum_mul_signed_minor_eq_zero {R : Type*} [CommRing R] {n : ℕ} (Y : Fin n → Fin (n + 1) → R)
    (b : Fin n) :
    ∑ i, Y b i * ((-1) ^ (i : ℕ) * Matrix.det (Matrix.of fun b' i' => Y b' (i.succAbove i'))) = 0 := by
  have h0 : Matrix.det (Matrix.of (Fin.cons (Y b) Y : Fin (n + 1) → Fin (n + 1) → R)) = 0 :=
    Matrix.det_zero_of_row_eq (Fin.succ_ne_zero b).symm
      (funext fun k => by simp only [Matrix.of_apply, Fin.cons_zero, Fin.cons_succ])
  rw [Matrix.det_succ_row_zero] at h0
  rw [← h0]
  refine Finset.sum_congr rfl fun i _ => ?_
  have hs : (Matrix.of (Fin.cons (Y b) Y : Fin (n + 1) → Fin (n + 1) → R)).submatrix Fin.succ i.succAbove =
      Matrix.of fun b' i' => Y b' (i.succAbove i') := by
    ext b' i'
    simp
  rw [hs]
  simp only [Matrix.of_apply, Fin.cons_zero]
  ring

section JetIndex
variable (p : ℕ) [Fact p.Prime] (K : Type) [Field K] {ι : Type} [Fintype ι] [DecidableEq ι] (m : ℕ)

private theorem hasWittDegreeBound_wittVariables3 (l : ι) :
    WittAuxiliary.HasWittDegreeBound (weightFiltration p (fun _ : ι => m + 1) K (m + 1) Finset.univ) 1 m
        (wittVariables p (fun _ : ι => m + 1) K l) :=
  (genericWitt_degreeBound (p := p) (dep := fun _ : ι => m + 1) (K := K) (n := m + 1) Finset.univ l m).of_eq2 (by simp)

private theorem weightFiltration_monotone2 : Monotone (weightFiltration p (fun _ : ι => m + 1) K (m + 1) Finset.univ).F :=
  WittAuxiliary.weightFiltration_monotone _

private theorem wittVariables_coeff_zero (l : ι) :
    (wittVariables p (fun _ : ι => m + 1) K l).coeff 0 = X (⟨(l, 0), Nat.succ_pos m⟩ : CoordIndex fun _ : ι => m + 1) := by
  simp [wittVariables]
  rfl

private theorem hasWittDegreeBound_cofactor {N : ℕ} (y : Fin (N - 1) → Fin N → ι) (j : Fin N) :
    WittAuxiliary.HasWittDegreeBound (weightFiltration p (fun _ : ι => m + 1) K (m + 1) Finset.univ) ((N - 1 :
        ℕ) : ℤ) m (wittCofactor p K m y j) :=
  ((hasWittDegreeBound_neg_one_pow (j : ℕ)).mul (hasWittDegreeBound_det _ fun _ _ =>
      hasWittDegreeBound_wittVariables3 p K m _)).of_eq2 (by simp)

private theorem cofactor_coeff_zero_eq_det {N : ℕ} (y : Fin (N - 1) → Fin N → ι) (j : Fin N) :
    (wittCofactor p K m y j).coeff 0 = (-1) ^ (j : ℕ) *
      Matrix.det (Matrix.of fun b i => (wittVariables p (fun _ : ι => m + 1) K (y b (skipIndex j i))).coeff 0) := by
  simp only [← WittVector.constantCoeff_apply, wittCofactor, map_mul, map_pow, map_neg, map_one, RingHom.map_det]
  rfl

private theorem frobeniusLift_eq_coeff_zero_pow [CharP K p] {N : ℕ} (y : Fin (N - 1) → Fin N → ι) (j : Fin N) :
    wittFrobeniusSubstitution p (fun _ : ι => m + 1) K (signedMaximalMinor4 K y j) = (wittCofactor p K m y j).coeff 0 ^ p ^ m := by
  rw [cofactor_coeff_zero_eq_det, ← iterateFrobenius_def (p := p)]
  simp only [signedMaximalMinor4, map_mul, map_pow, map_neg, map_one, AlgHom.map_det, RingHom.map_det]
  congr 2
  ext b i
  simp [wittFrobeniusSubstitution, iterateFrobenius_def]

private theorem sum_mul_cofactor_coeff_eq_zero {N : ℕ} (y : Fin (N - 1) → Fin N → ι) (j₀ : Fin N) (b : Fin (N - 1)) :
    ∑ i, (wittVariables p (fun _ : ι => m + 1) K (y b i)).coeff 0 * (wittCofactor p K m y i).coeff 0 = 0 := by
  obtain ⟨n, rfl⟩ : ∃ n, N = n + 1 := ⟨N - 1, by have := j₀.pos; omega⟩
  refine Eq.trans (Finset.sum_congr rfl fun i _ => ?_)
    (sum_mul_signed_minor_eq_zero (fun b i => (wittVariables p (fun _ : ι => m + 1) K (y b i)).coeff 0) b)
  rw [cofactor_coeff_zero_eq_det]
  simp only [skipColumn_eq_succAbove]

private theorem cofactor_coeff_zero_ne_zero {N : ℕ} (y : Fin (N - 1) → Fin N → ι)
    (hy : Function.Injective (fun x : Fin (N - 1) × Fin N => y x.1 x.2)) (j : Fin N) :
    (wittCofactor p K m y j).coeff 0 ≠ 0 := by
  rw [cofactor_coeff_zero_eq_det]
  refine mul_ne_zero (pow_ne_zero _ (neg_ne_zero.2 one_ne_zero)) ?_
  let f : Fin (N - 1) × Fin (N - 1) → CoordIndex fun _ : ι => m + 1 := fun x => ⟨(y x.1 (skipIndex j x.2), 0), Nat.succ_pos m⟩
  have hf : Function.Injective f := by
    rintro ⟨b, i⟩ ⟨b', i'⟩ h
    have h1 : y b (skipIndex j i) = y b' (skipIndex j i') := congrArg (fun v : CoordIndex fun _ : ι => m + 1 => v.1.1) h
    have h2 : ((b, skipIndex j i) : Fin (N - 1) × Fin N) = (b', skipIndex j i') := hy h1
    simp only [Prod.mk.injEq] at h2 ⊢
    exact ⟨h2.1, skipColumn_injective j h2.2⟩
  have hd : Matrix.det (Matrix.of fun b i => (wittVariables p (fun _ : ι => m + 1) K (y b (skipIndex j i))).coeff 0) =
      rename f (Matrix.det (Matrix.mvPolynomialX (Fin (N - 1)) (Fin (N - 1)) K)) := by
    rw [AlgHom.map_det]
    congr 1
    refine Matrix.ext fun b i => ?_
    rw [Matrix.of_apply, AlgHom.mapMatrix_apply, Matrix.map_apply, Matrix.mvPolynomialX_apply, rename_X,
      wittVariables_coeff_zero] <;> rfl
  rw [hd]
  exact fun h => Matrix.det_mvPolynomialX_ne_zero (Fin (N - 1)) K ((map_eq_zero_iff _ (rename_injective f hf)).1 h)

private theorem exists_cofactor_combination {N : ℕ} (y : Fin (N - 1) → Fin N → ι)
    (hy : Function.Injective (fun x : Fin (N - 1) × Fin N => y x.1 x.2)) {j₁ j : Fin N} (hj : j ≠ j₁) :
    ∃ c : Fin (N - 1) → WittVector p (CoordPolynomial K fun _ : ι => m + 1),
      (∀ b, WittAuxiliary.HasWittDegreeBound (weightFiltration p (fun _ : ι => m + 1) K (m + 1) Finset.univ) ((N - 1 : ℕ) : ℤ) m (c b)) ∧
      (∀ i, i ≠ j₁ → ∑ b, c b * wittVariables p (fun _ : ι => m + 1) K (y b i) = if i = j then wittCofactor p K m y j₁ else 0) ∧
      (∑ b, c b * wittVariables p (fun _ : ι => m + 1) K (y b j₁)).coeff 0 = -(wittCofactor p K m y j).coeff 0 := by
  obtain ⟨j', hj'⟩ := exists_skipColumn_eq hj
  let A : Matrix (Fin (N - 1)) (Fin (N - 1)) (WittVector p (CoordPolynomial K fun _ : ι => m + 1)) :=
    Matrix.of fun b i => wittVariables p (fun _ : ι => m + 1) K (y b (skipIndex j₁ i))
  have hSignedDetEq : wittCofactor p K m y j₁ = (-1) ^ (j₁ : ℕ) * A.det := rfl
  have hAdjugateSumOffDiag : ∀ i, i ≠ j₁ → ∑ b, (-1) ^ (j₁ : ℕ) * A.adjugate j' b * wittVariables p (fun _ : ι => m + 1) K (y b i) =
      if i = j then wittCofactor p K m y j₁ else 0 := by
    intro i hi
    obtain ⟨i', rfl⟩ := exists_skipColumn_eq hi
    have h := congrFun (congrFun (Matrix.adjugate_mul A) j') i'
    rw [Matrix.mul_apply] at h
    simp only [mul_assoc, ← Finset.mul_sum]
    change (-1) ^ (j₁ : ℕ) * ∑ b, A.adjugate j' b * A b i' = _
    rw [h, hSignedDetEq, Matrix.smul_apply, Matrix.one_apply, ← hj']
    by_cases e : i' = j'
    · subst e
      simp
    · rw [if_neg (Ne.symm e), if_neg fun h' => e (skipColumn_injective j₁ h')]
      simp
  refine ⟨fun b => (-1) ^ (j₁ : ℕ) * A.adjugate j' b, fun b => ?_, hAdjugateSumOffDiag, ?_⟩
  · refine ((hasWittDegreeBound_neg_one_pow (j₁ : ℕ)).mul ?_).of_eq2 (zero_add _)
    rw [Matrix.adjugate_apply]
    refine (hasWittDegreeBound_det (γ := 1) _ fun r s => ?_).of_eq2 (by simp)
    rw [Matrix.updateRow_apply]
    split_ifs
    · rw [Pi.single_apply]
      split_ifs
      · exact WittAuxiliary.HasWittDegreeBound.one2.mono (weightFiltration_monotone2 p K m) zero_le_one
      · exact WittAuxiliary.HasWittDegreeBound.topPath
    · exact hasWittDegreeBound_wittVariables3 p K m _
  · have hCoeffSumOffDiag : ∀ i, i ≠ j₁ → ∑ b, ((-1) ^ (j₁ : ℕ) * A.adjugate j' b).coeff 0 *
        (wittVariables p (fun _ : ι => m + 1) K (y b i)).coeff 0 = if i = j then (wittCofactor p K m y j₁).coeff 0 else 0 := by
      intro i hi
      have h := congrArg WittVector.constantCoeff (hAdjugateSumOffDiag i hi)
      simp only [map_sum, map_mul, apply_ite WittVector.constantCoeff, map_zero] at h
      simp only [← WittVector.constantCoeff_apply, map_sum, map_mul]
      exact h
    have hz : (∑ b, (-1) ^ (j₁ : ℕ) * A.adjugate j' b * wittVariables p (fun _ : ι => m + 1) K (y b j₁)).coeff 0 =
        ∑ b, ((-1) ^ (j₁ : ℕ) * A.adjugate j' b).coeff 0 * (wittVariables p (fun _ : ι => m + 1) K (y b j₁)).coeff 0 := by
      simp only [← WittVector.constantCoeff_apply, map_sum, map_mul]
    have key : ∑ i, (∑ b, ((-1) ^ (j₁ : ℕ) * A.adjugate j' b).coeff 0 *
        (wittVariables p (fun _ : ι => m + 1) K (y b i)).coeff 0) * (wittCofactor p K m y i).coeff 0 = 0 := by
      simp_rw [Finset.sum_mul, mul_assoc]
      rw [Finset.sum_comm]
      refine Finset.sum_eq_zero fun b _ => ?_
      rw [← Finset.mul_sum, sum_mul_cofactor_coeff_eq_zero p K m y j b, mul_zero]
    rw [Finset.sum_eq_add j₁ j hj.symm (fun i _ hi => by rw [hCoeffSumOffDiag i hi.1, if_neg hi.2, zero_mul])
      (fun h => absurd (Finset.mem_univ _) h) (fun h => absurd (Finset.mem_univ _) h), ← hz, hCoeffSumOffDiag j hj,
      if_pos rfl] at key
    have e : (wittCofactor p K m y j₁).coeff 0 *
        ((∑ b, (-1) ^ (j₁ : ℕ) * A.adjugate j' b * wittVariables p (fun _ : ι => m + 1) K (y b j₁)).coeff 0 +
          (wittCofactor p K m y j).coeff 0) = 0 := by
      rw [← key]
      ring
    rcases mul_eq_zero.1 e with h | h
    · exact absurd h (cofactor_coeff_zero_ne_zero p K m y hy j₁)
    · exact eq_neg_of_add_eq_zero_left h
end JetIndex

theorem witt_signed_minor_properties2 : WittMinorCofactorSpec := by
  intro p _ K _ _ ι _ _ N m y _ hy
  exact ⟨hasWittDegreeBound_wittVariables3 p K m, hasWittDegreeBound_cofactor p K m y, frobeniusLift_eq_coeff_zero_pow p K m y,
    fun _ _ hj => exists_cofactor_combination p K m y hy hj⟩

end ArithmeticCore.Roth2.Subspace2
