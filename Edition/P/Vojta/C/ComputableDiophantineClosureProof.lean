/- Reading edition
Proves computable closure of encoded polynomial vanishing systems under negation,
conjunction over blocks and existential projection, using interleaving and slot encodings,
plus encoding size and coefficient sum bounds.
-/

import P.Vojta.C.ComplexDefinabilityInterfaceStatements
noncomputable section
namespace ArithmeticCore.Vojta
namespace DefinabilityClosureProof
open MvPolynomial V.SchemeSetting2 SearchHeights2 Encodable

theorem mix_rows_even2 (x z : ℕ → ℂ) (k : ℕ) : interleave6 x z (2 * k) = x k := by
  have h : 2 * k % 2 = 0 := by omega
  unfold interleave6; simp only [h, ite_true]; congr 1; omega

theorem mix_rows_odd (x z : ℕ → ℂ) (k : ℕ) : interleave6 x z (2 * k + 1) = z k := by
  have h : ¬(2 * k + 1) % 2 = 0 := by omega
  unfold interleave6; simp only [h, ite_false]; congr 1; omega

theorem interleave_evens_odds (w : ℕ → ℂ) (j : ℕ) : interleave6 (fun i => w (2 * i)) (fun i => w (2 * i + 1)) j = w j := by
  by_cases h : j % 2 = 0
  · unfold interleave6; simp only [h, ite_true]; congr 1; omega
  · unfold interleave6; simp only [h, ite_false]; congr 1; omega

theorem definability_congr {α : Type} [Primcodable α] {R S : α → (ℕ → ℂ) → Prop} (h : IsDiophantineRel R)
    (e : ∀ a x, S a x ↔ R a x) : IsDiophantineRel S := by
  obtain ⟨E, hE, h⟩ := h
  exact ⟨E, hE, fun a x => (e a x).trans (h a x)⟩

theorem isDiophantine_solves : IsDiophantineRel fun (E : List SearchProcedure2) x => HasAuxiliarySolution E x :=
  ⟨fun E => E, Computable.id, fun _ _ => Iff.rfl⟩

theorem exists_computable_negation (C : DefinableClosedUnderNot) :
    ∃ N : List SearchProcedure2 → List SearchProcedure2, Computable N ∧ ∀ E x, ¬HasAuxiliarySolution E x ↔
        HasAuxiliarySolution (N E) x := by
  obtain ⟨N, hN, h⟩ := C (List SearchProcedure2) (fun E x => HasAuxiliarySolution E x) isDiophantine_solves
  exact ⟨N, hN, h⟩

theorem exists_computable_zeroSet (T : AuxiliaryInputs) : ∃ Z : SearchProcedure2 → List SearchProcedure2, Computable Z ∧
    ∀ c x, aeval x (SearchProcedure2.val (X : ℕ → MvPolynomial ℕ ℤ) c) = 0 ↔ HasAuxiliarySolution (Z c) x := by
  obtain ⟨Z, hDataZ, h⟩ := (T.exElim.zero (p := fun c : SearchProcedure2 => SearchProcedure2.val (X : ℕ → MvPolynomial ℕ ℤ) c)
    ⟨fun c => c, Computable.id, fun _ => rfl⟩).1
  exact ⟨Z, hDataZ, h⟩

def solvesAllBlocks (L : List (List SearchProcedure2)) (x : ℕ → ℂ) : Prop :=
  ∀ k ∈ List.range L.length, HasAuxiliarySolution (L.getD k []) fun i => x (Nat.pair k i)

theorem exists_computable_conjunction (T : AuxiliaryInputs) :
    ∃ A : List (List SearchProcedure2) → List SearchProcedure2, Computable A ∧ ∀ L x, solvesAllBlocks L x ↔
        HasAuxiliarySolution (A L) x := by
  have h1 := T.exElim.comp (α := List (List SearchProcedure2) × ℕ) (β := List SearchProcedure2) (R := fun E x => HasAuxiliarySolution E x)
    (f := fun p => p.1.getD p.2 []) (v := fun q => Nat.pair q.1.2 q.2) isDiophantine_solves
    ((Primrec.list_getD []).to_comp.comp Computable.fst Computable.snd)
    (Primrec₂.natPair.to_comp.comp (Computable.snd.comp Computable.fst) Computable.snd)
  obtain ⟨A, hA, h⟩ := T.exElim.all (l := fun L : List (List SearchProcedure2) => List.range L.length) h1
    (Primrec.list_range.comp Primrec.list_length).to_comp
  exact ⟨A, hA, fun L x => h L x⟩

abbrev ProjectionCode : Type := List SearchProcedure2 × List (Option (Bool × ℕ))

def slotIndex2 (s : List (Option (Bool × ℕ))) (i : ℕ) : ℕ :=
  (s.getD i none).elim 1 fun t => bif t.1 then 2 * t.2 + 3 else 2 * t.2

def slotValue (s : List (Option (Bool × ℕ))) (x z : ℕ → ℂ) (i : ℕ) : ℂ :=
  (s.getD i none).elim 0 fun t => bif t.1 then z t.2 else x t.2

def HasWitnessExtension (a : ProjectionCode) (x : ℕ → ℂ) : Prop := ∃ z, HasAuxiliarySolution a.1 fun i => slotValue a.2 x z i

theorem primrec_slotIndex : Primrec fun q : ProjectionCode × ℕ => slotIndex2 q.1.2 q.2 := by
  have hg : Primrec₂ fun (_ : ProjectionCode × ℕ) (t : Bool × ℕ) => bif t.1 then 2 * t.2 + 3 else 2 * t.2 :=
    Primrec.cond (Primrec.fst.comp Primrec.snd)
      (Primrec.nat_add.comp (Primrec.nat_mul.comp (Primrec.const 2) (Primrec.snd.comp Primrec.snd))
        (Primrec.const 3))
      (Primrec.nat_mul.comp (Primrec.const 2) (Primrec.snd.comp Primrec.snd))
  refine (Primrec.option_casesOn ((Primrec.list_getD none).comp (Primrec.snd.comp Primrec.fst) Primrec.snd)
    (Primrec.const 1) hg).of_eq fun q => ?_
  unfold slotIndex2
  cases q.1.2.getD q.2 none <;> rfl

theorem interleave_slotIndex (s : List (Option (Bool × ℕ))) (x z : ℕ → ℂ) (h0 : z 0 = 0) (i : ℕ) :
    interleave6 x z (slotIndex2 s i) = slotValue s x (fun k => z (k + 1)) i := by
  unfold slotIndex2 slotValue
  cases s.getD i none with
  | none => simpa using (mix_rows_odd x z 0).trans h0
  | some t =>
    obtain ⟨c, k⟩ := t
    cases c
    · exact mix_rows_even2 x z k
    · simp only [Option.elim, Bool.cond_true]
      rw [show 2 * k + 3 = 2 * (k + 1) + 1 by omega]
      exact mix_rows_odd x z (k + 1)

theorem projects_iff_interleave (a : ProjectionCode) (x : ℕ → ℂ) :
    HasWitnessExtension a x ↔ ∃ z, (HasAuxiliarySolution a.1 fun i => interleave6 x z (slotIndex2 a.2 i)) ∧ z 0 = 0 := by
  constructor
  · rintro ⟨z, hz⟩
    exact ⟨prepend 0 z, (congrArg (HasAuxiliarySolution a.1) (funext (interleave_slotIndex a.2 x (prepend 0 z) rfl))).mpr hz, rfl⟩
  · rintro ⟨z, hz, h0⟩
    exact ⟨fun k => z (k + 1), (congrArg (HasAuxiliarySolution a.1) (funext (interleave_slotIndex a.2 x z h0))).mp hz⟩

theorem exists_computable_projection (T : AuxiliaryInputs) : ∃ U : ProjectionCode → List SearchProcedure2,
    Computable U ∧ ∀ a x, HasWitnessExtension a x ↔ HasAuxiliarySolution (U a) x := by
  have h1 : IsDiophantineRel fun (a : ProjectionCode) (w : ℕ → ℂ) => HasAuxiliarySolution a.1 fun i => w (slotIndex2 a.2 i) :=
    T.exElim.comp (R := fun E x => HasAuxiliarySolution E x) (f := fun a : ProjectionCode => a.1)
      (v := fun q : ProjectionCode × ℕ => slotIndex2 q.1.2 q.2) isDiophantine_solves Computable.fst primrec_slotIndex.to_comp
  have h2 : IsDiophantineRel fun (a : ProjectionCode) (w : ℕ → ℂ) => w 1 = 0 :=
    definability_congr (T.exElim.zero (p := fun _ : ProjectionCode => (X 1 : MvPolynomial ℕ ℤ))
      (T.computable2.var (Computable.const 1))).1 fun a w => by simp
  have h3 := T.exElim.ex (R := fun (a : ProjectionCode) (x z : ℕ → ℂ) => (HasAuxiliarySolution a.1 fun i =>
      interleave6 x z (slotIndex2 a.2 i)) ∧ z 0 = 0)
    (definability_congr (T.exElim.and h1 h2) fun a w => by simp [interleave_evens_odds])
  obtain ⟨U, hU, h⟩ := definability_congr h3 (S := HasWitnessExtension) fun a x => projects_iff_interleave a x
  exact ⟨U, hU, h⟩

theorem satisfaction_iff_of_eq_below_encode (S : CodeSizeBounds) {E : List SearchProcedure2} {x x' : ℕ →
    ℂ} (h : ∀ i < encode E, x i = x' i) :
    HasAuxiliarySolution E x ↔ HasAuxiliarySolution E x' :=
  ⟨S.controlled_approx_of_same_point E x x' h, S.controlled_approx_of_same_point E x' x fun i hi => (h i hi).symm⟩

theorem getD_ofFn {β : Type} {n : ℕ} (f : Fin n → β) (d : β) {k : ℕ} (hk : k < n) :
    (List.ofFn f).getD k d = f ⟨k, hk⟩ := by
  simp [List.getD_eq_getElem?_getD, hk]

theorem encode_pair_le {α β : Type} [Encodable α] [Encodable β] (a : α) (b : β) :
    encode (a, b) ≤ (encode a + encode b + 1) ^ 2 := by
  rw [encode_prod_val]
  have h := Nat.pair_lt_max_add_one_sq (encode a) (encode b)
  have : max (encode a) (encode b) + 1 ≤ encode a + encode b + 1 := by
    have := max_le (Nat.le_add_right (encode a) (encode b)) (Nat.le_add_left (encode b) (encode a))
    omega
  exact h.le.trans (Nat.pow_le_pow_left this 2)

theorem encode_bool_le_one (c : Bool) : encode c ≤ 1 := by
  cases c <;> simp [encode_true, encode_false]

theorem encode_option_le (q : Option (Bool × ℕ)) (b : ℕ) (h : ∀ t ∈ q, t.2 ≤ b) : encode q ≤ (b + 2) ^ 2 + 1 := by
  cases q with
  | none => simp
  | some t =>
    rw [encode_some]
    have h1 := encode_pair_le t.1 t.2
    have h2 := encode_bool_le_one t.1
    have h3 : encode t.2 ≤ b := by rw [encode_nat]; exact h t (by simp)
    have h4 : (encode t.1 + encode t.2 + 1) ^ 2 ≤ (b + 2) ^ 2 := Nat.pow_le_pow_left (by omega) 2
    have e : encode t = encode (t.1, t.2) := rfl
    omega

def coeffNorm12 {V : Type} (p : MvPolynomial V ℤ) : ℕ := ∑ m ∈ p.support, (p.coeff m).natAbs

theorem coeff_norm_eq_sum_of_support_subset13 {V : Type} (r : MvPolynomial V ℤ) {s : Finset (V →₀ ℕ)} (hs : r.support ⊆ s) :
    coeffNorm12 r = ∑ m ∈ s, (r.coeff m).natAbs :=
  Finset.sum_subset hs fun m _ hm => by simp [notMem_support_iff.1 hm]

theorem coeff_norm_add_le14 {V : Type} (p q : MvPolynomial V ℤ) : coeffNorm12 (p + q) ≤ coeffNorm12 p + coeffNorm12 q := by
  classical
  rw [coeff_norm_eq_sum_of_support_subset13 _ support_add, coeff_norm_eq_sum_of_support_subset13 p Finset.subset_union_left,
      coeff_norm_eq_sum_of_support_subset13 q Finset.subset_union_right,
    ← Finset.sum_add_distrib]
  exact Finset.sum_le_sum fun m _ => Int.natAbs_add_le (p.coeff m) (q.coeff m)

theorem coeff_norm_monomial_le5 {V : Type} (d : V →₀ ℕ) (k : ℤ) : coeffNorm12 (monomial d k) ≤ k.natAbs := by
  classical
  rw [coeff_norm_eq_sum_of_support_subset13 _ support_monomial_subset, Finset.sum_singleton, coeff_monomial]
  simp

theorem coeff_norm_rename_le6 {V W : Type} (φ : V → W) (p : MvPolynomial V ℤ) : coeffNorm12 (rename φ p) ≤ coeffNorm12 p := by
  classical
  conv_lhs => rw [p.as_sum, map_sum]
  refine (Finset.le_sum_of_subadditive coeffNorm12 (by simp [coeffNorm12]) coeff_norm_add_le14 _ _).trans
      (Finset.sum_le_sum fun d _ => ?_)
  rw [rename_monomial]
  exact coeff_norm_monomial_le5 _ _

theorem card_support_le_sum_exponents {V : Type} (d : V →₀ ℕ) : d.support.card ≤ d.sum fun _ e => e := by
  rw [Finset.card_eq_sum_ones, Finsupp.sum]
  exact Finset.sum_le_sum fun i hi => Nat.one_le_iff_ne_zero.2 (Finsupp.mem_support_iff.1 hi)

theorem support_card_le_coeffAbsSum {V : Type} (p : MvPolynomial V ℤ) : p.support.card ≤ coeffNorm12 p := by
  rw [Finset.card_eq_sum_ones, coeffNorm12]
  exact Finset.sum_le_sum fun m hm => Int.natAbs_pos.2 (mem_support_iff.1 hm)

theorem vars_card_le_coeffAbsSum_mul_degree {V : Type} (p : MvPolynomial V ℤ) : p.vars.card ≤ coeffNorm12 p * p.totalDegree := by
  classical
  rw [vars_eq_support_biUnion_support]
  refine Finset.card_biUnion_le.trans ?_
  calc ∑ d ∈ p.support, d.support.card ≤ ∑ _d ∈ p.support, p.totalDegree :=
        Finset.sum_le_sum fun d hd => (card_support_le_sum_exponents d).trans (le_totalDegree hd)
    _ = p.support.card * p.totalDegree := by rw [Finset.sum_const, smul_eq_mul]
    _ ≤ coeffNorm12 p * p.totalDegree := Nat.mul_le_mul_right _ (support_card_le_coeffAbsSum p)

end DefinabilityClosureProof
end ArithmeticCore.Vojta
