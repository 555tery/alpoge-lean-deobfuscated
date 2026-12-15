/- Reading edition
Counts bounded integer polynomials and uses partial evaluation to select tuples from a
sufficiently dense set that remain nonexceptional together with prescribed coordinates.
-/

module
public import P.AdditionalResults.P.PublicDependencyExport
public import P.Vojta.I.IntegerPolynomialBoundProperties

@[expose] public section

noncomputable section
namespace ArithmeticResults.RelativeHeightBounds
open MvPolynomial ArithmeticCore.V.Vojta

private theorem not_exceptional_comp_injective {α β F : Type} [CommRing F] {e : ℕ} {f : α → β} (hf : Function.Injective f)
    {t : β → F} (h : ¬ Exceptional2 e t) : ¬ Exceptional2 e (t ∘ f) := by
  rintro ⟨H, hH, hb, hz⟩
  refine h ⟨rename f H, fun h0 => hH (rename_injective f hf (by rw [h0, map_zero])),
    PolynomialBoundProperties.bounded_rename25 hb f, ?_⟩
  rw [aeval_rename]
  exact hz

private theorem total_degree_map_le4 {γ R S : Type} [CommSemiring R] [CommSemiring S] (f : R →+* S)
    (P : MvPolynomial γ R) : (map f P).totalDegree ≤ P.totalDegree :=
  Finset.sup_mono (support_map_subset f P)

private def partialEvalLeft {α σ F : Type} [Field F] (y : α → F) (H : MvPolynomial (α ⊕ σ) ℤ) : MvPolynomial σ F :=
  map (aeval y).toRingHom (sumAlgEquiv ℤ σ α (rename Sum.swap H))

private theorem eval_partial_eval_left {α σ F : Type} [Field F] (y : α → F) (x : σ → F) (H : MvPolynomial (α ⊕ σ) ℤ) :
    eval x (partialEvalLeft y H) = aeval (Sum.elim y x) H := by
  induction H using MvPolynomial.induction_on with
  | C a => simp [partialEvalLeft]
  | add p q hp hq => simp only [partialEvalLeft, map_add] at hp hq ⊢; rw [hp, hq]
  | mul_X p i hp =>
    simp only [partialEvalLeft, map_mul] at hp ⊢
    rw [hp]
    rcases i with a | s <;> simp

private theorem partial_eval_left_ne_zero {α σ F : Type} [Field F] {e : ℕ} {y : α → F} (hy : ¬ Exceptional2 e y)
    {H : MvPolynomial (α ⊕ σ) ℤ} (hH : H ≠ 0) (hb : Bounded2 e H) : partialEvalLeft y H ≠ 0 := by
  intro h0
  have hG : sumAlgEquiv ℤ σ α (rename Sum.swap H) ≠ 0 := by
    intro h
    apply hH
    apply rename_injective _ Sum.swap_leftInverse.injective
    apply (sumAlgEquiv ℤ σ α).injective
    rw [h, map_zero, map_zero]
  obtain ⟨n, hn⟩ := ne_zero_iff.1 hG
  refine hy ⟨_, hn, PolynomialBoundProperties.bounded_coeff_sum_alg_equiv7 (PolynomialBoundProperties.bounded_rename25 hb _) n, ?_⟩
  have := congrArg (fun P : MvPolynomial σ F => P.coeff n) h0
  rw [partialEvalLeft, coeff_map] at this
  simpa using this

private theorem total_degree_partial_eval_left_le {α σ F : Type} [Fintype α] [Fintype σ] [Field F] (y : α → F)
    (H : MvPolynomial (α ⊕ σ) ℤ) : (partialEvalLeft y H).totalDegree ≤ H.totalDegree := by
  refine (total_degree_map_le4 _ _).trans ?_
  refine Finset.sup_le fun n hn => ?_
  obtain ⟨b, hb⟩ := ne_zero_iff.1 (mem_support_iff.1 hn)
  rw [PolynomialBoundProperties.coeff_coeff_sum_alg_equiv8] at hb
  have hle := le_totalDegree (mem_support_iff.2 hb)
  have hRename := totalDegree_rename_le Sum.swap H
  rw [Finsupp.sum_fintype _ _ (fun _ => rfl), Fintype.sum_sum_type] at hle
  rw [Finsupp.sum_fintype _ _ (fun _ => rfl)]
  simp only [Finsupp.sumElim_apply, Sum.elim_inl, Sum.elim_inr] at hle
  omega

private def polynomialOfBoundedCoefficients {V : Type} [Fintype V] [DecidableEq V] (e : ℕ)
    (c : (V → Fin (e + 1)) → Finset.Icc (-(2 ^ e : ℤ)) (2 ^ e)) : MvPolynomial V ℤ :=
  ∑ a, monomial (Finsupp.equivFunOnFinite.symm fun v => (a v : ℕ)) (c a : ℤ)

private theorem exists_coeff_table_of_bounded {V : Type} [Fintype V] [DecidableEq V] {e : ℕ} {H : MvPolynomial V ℤ}
    (hb : Bounded2 e H) : ∃ c, polynomialOfBoundedCoefficients e c = H := by
  have hc : ∀ m, H.coeff m ∈ Finset.Icc (-(2 ^ e : ℤ)) (2 ^ e) := by
    intro m
    by_cases hm : m ∈ H.support
    · have h1 : (H.coeff m).natAbs ≤ 2 ^ e :=
        (Finset.single_le_sum (f := fun a => (H.coeff a).natAbs) (fun _ _ => Nat.zero_le _) hm).trans hb.2
      have h2 : |H.coeff m| ≤ 2 ^ e := by
        rw [Int.abs_eq_natAbs]
        exact_mod_cast h1
      exact Finset.mem_Icc.2 (abs_le.1 h2)
    · rw [notMem_support_iff.1 hm]
      exact Finset.mem_Icc.2 ⟨by simp, by positivity⟩
  refine ⟨fun a => ⟨H.coeff (Finsupp.equivFunOnFinite.symm fun v => (a v : ℕ)), hc _⟩, ?_⟩
  ext m
  simp only [polynomialOfBoundedCoefficients, coeff_sum, coeff_monomial]
  by_cases hm : H.coeff m = 0
  · rw [hm]
    refine Finset.sum_eq_zero fun a _ => ?_
    split_ifs with h
    · rw [h, hm]
    · rfl
  · have hIndexWeightEq : ∀ v, m v < e + 1 := by
      intro v
      have h1 := le_totalDegree (mem_support_iff.2 hm)
      rw [Finsupp.sum_fintype _ _ (fun _ => rfl)] at h1
      have h2 := Finset.single_le_sum (f := fun i => m i) (fun _ _ => Nat.zero_le _) (Finset.mem_univ v)
      have := hb.1
      omega
    rw [Finset.sum_eq_single (fun v => ⟨m v, hIndexWeightEq v⟩)]
    · have hm' : (Finsupp.equivFunOnFinite.symm fun v => ((⟨m v, hIndexWeightEq v⟩ : Fin (e + 1)) : ℕ)) = m := by
        ext v
        simp
      simp only [hm', ite_true]
    · intro a _ ha
      split_ifs with h
      · refine absurd ?_ ha
        funext v
        apply Fin.ext
        simpa using DFunLike.congr_fun h v
      · rfl
    · intro h
      exact absurd (Finset.mem_univ _) h

private theorem card_coeff_tables (V : Type) [Fintype V] [DecidableEq V] (e : ℕ) :
    Fintype.card ((V → Fin (e + 1)) → Finset.Icc (-(2 ^ e : ℤ)) (2 ^ e)) =
      (2 ^ (e + 1) + 1) ^ (e + 1) ^ Fintype.card V := by
  rw [Fintype.card_fun, Fintype.card_fun, Fintype.card_fin, Fintype.card_coe, Int.card_Icc]
  congr 1
  have : (2 ^ e + 1 - -(2 ^ e) : ℤ) = ((2 ^ (e + 1) + 1 : ℕ) : ℤ) := by push_cast; ring
  rw [this, Int.toNat_natCast]

private theorem has_dense_range_antitone {σ ν F : Type} [Fintype σ] [Field F] {M N : ℕ} (h : M ≤ N)
    {T : Set ((σ ⊕ ν → F) × (σ → σ ⊕ ν → F))} (hT : HasDenseRange N T) : HasDenseRange M T :=
  fun H hH hd => hT H hH (hd.trans h)

private theorem exists_nonexceptional_extension_of_dense {α σ ν F : Type} [Fintype α] [Fintype σ] [Field F] {e : ℕ} {y : α → F}
    (hy : ¬ Exceptional2 e y) {T : Set ((σ ⊕ ν → F) × (σ → σ ⊕ ν → F))}
    (hT : HasDenseRange (e * (2 ^ (e + 1) + 1) ^ (e + 1) ^ (Fintype.card α + Fintype.card σ)) T) :
    ∃ p ∈ T, ¬ Exceptional2 e (Sum.elim y fun s => p.1 (.inl s)) := by
  classical
  let Q : MvPolynomial σ F := ∏ c : (α ⊕ σ → Fin (e + 1)) → Finset.Icc (-(2 ^ e : ℤ)) (2 ^ e),
    if polynomialOfBoundedCoefficients e c ≠ 0 ∧ Bounded2 e (polynomialOfBoundedCoefficients e c) then partialEvalLeft y
        (polynomialOfBoundedCoefficients e c) else 1
  have hQ : Q ≠ 0 := Finset.prod_ne_zero_iff.2 fun c _ => by
    split_ifs with h
    exacts [partial_eval_left_ne_zero hy h.1 h.2, one_ne_zero]
  have hIndexWeightEq : Q.totalDegree ≤ e * (2 ^ (e + 1) + 1) ^ (e + 1) ^ (Fintype.card α + Fintype.card σ) := by
    refine (totalDegree_finsetProd _ _).trans ((Finset.sum_le_card_nsmul _ _ e fun c _ => ?_).trans ?_)
    · split_ifs with h
      exacts [(total_degree_partial_eval_left_le y _).trans h.2.1, by simp]
    · rw [Finset.card_univ, card_coeff_tables, smul_eq_mul, mul_comm, Fintype.card_sum]
  obtain ⟨p, hp, hNonzero⟩ := hT Q hQ hIndexWeightEq
  refine ⟨p, hp, ?_⟩
  rintro ⟨H, hH, hb, hz⟩
  obtain ⟨c, rfl⟩ := exists_coeff_table_of_bounded hb
  apply hNonzero
  rw [map_prod]
  refine Finset.prod_eq_zero (Finset.mem_univ c) ?_
  simp only [ne_eq, hH, not_false_eq_true, hb, and_self, ite_true, eval_partial_eval_left]
  exact hz

private def splitLastBlock (U σ : Type) (r : ℕ) : U ⊕ Fin (r + 1) × σ → (U ⊕ Fin r × σ) ⊕ σ
  | .inl u => .inl (.inl u)
  | .inr (i, s) => Fin.lastCases (.inr s) (fun j => .inl (.inr (j, s))) i

private theorem split_last_block_injective (U σ : Type) (r : ℕ) : Function.Injective (splitLastBlock U σ r) := by
  intro a b h
  rcases a with u | ⟨i, s⟩ <;> rcases b with u' | ⟨i', s'⟩
  · simpa [splitLastBlock] using h
  · induction i' using Fin.lastCases <;> simp [splitLastBlock] at h
  · induction i using Fin.lastCases <;> simp [splitLastBlock] at h
  · induction i using Fin.lastCases <;> induction i' using Fin.lastCases <;> simp_all [splitLastBlock]

theorem exists_nonexceptional_tuple_of_dense : NonexceptionalTupleSelection := by
  intro e r U σ ν F _ _ _ z T hz hT
  induction r with
  | zero =>
    refine ⟨Fin.elim0, fun i => i.elim0, ?_⟩
    have := not_exceptional_comp_injective (f := Sum.elim id fun q : Fin 0 × σ => q.1.elim0) (fun a b _ => by
      rcases a with u | ⟨i, _⟩
      · rcases b with u' | ⟨i', _⟩
        · simpa using ‹_›
        · exact i'.elim0
      · exact i.elim0) hz
    refine cast (congrArg (fun t => ¬ Exceptional2 e t) ?_) this
    funext x
    rcases x with u | ⟨i, _⟩
    · rfl
    · exact i.elim0
  | succ r ih =>
    have hle : e * (2 ^ (e + 1) + 1) ^ (e + 1) ^ (Fintype.card U + r * Fintype.card σ) ≤
        e * (2 ^ (e + 1) + 1) ^ (e + 1) ^ (Fintype.card U + (r + 1) * Fintype.card σ) := by
      gcongr
      all_goals omega
    obtain ⟨p, hp, hex⟩ := ih (has_dense_range_antitone hle hT)
    obtain ⟨q, hq, hqSpec9⟩ := exists_nonexceptional_extension_of_dense hex (T := T) (by
      convert hT using 4
      simp only [Fintype.card_sum, Fintype.card_prod, Fintype.card_fin]
      ring)
    refine ⟨Fin.snoc (α := fun _ => (σ ⊕ ν → F) × (σ → σ ⊕ ν → F)) p q, fun i => ?_, ?_⟩
    · induction i using Fin.lastCases <;> simp [hp, hq]
    · have := not_exceptional_comp_injective (split_last_block_injective U σ r) hqSpec9
      refine cast (congrArg (fun t => ¬ Exceptional2 e t) ?_) this
      funext x
      rcases x with u | ⟨i, s⟩
      · rfl
      · induction i using Fin.lastCases <;> simp [splitLastBlock]

end ArithmeticResults.RelativeHeightBounds
