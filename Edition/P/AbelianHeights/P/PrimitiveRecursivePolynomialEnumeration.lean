/- Reading edition
Defines primitive recursive enumerations of bounded integer polynomial systems through
lists of exponent vectors and coefficients, and shows every suitably bounded polynomial
system appears in them.
-/

module
public import P.AbelianHeights.C.CheckableSeparatingCoverCertificates

@[expose] public section

noncomputable section

namespace ArithmeticCore.AbelianHeights2

namespace PolyEnumeration

open MvPolynomial

def listPower {β : Type} (L : List β) (k : ℕ) : List (List β) :=
  Nat.rec (motive := fun _ => List (List β)) [[]]
    (fun _ acc => L.flatMap fun a => acc.map (List.cons a)) k

theorem mem_listPower_of_mem {β : Type} (L : List β) :
    ∀ l : List β, (∀ x ∈ l, x ∈ L) → l ∈ listPower L l.length
  | [], _ => by simp [listPower]
  | a :: l, h => by
    change a :: l ∈ L.flatMap fun b => (listPower L l.length).map (List.cons b)
    exact List.mem_flatMap.2 ⟨a, h a (by simp), List.mem_map.2
      ⟨l, mem_listPower_of_mem L l (fun x hx => h x (by simp [hx])), rfl⟩⟩

theorem primrec_listPower {β : Type} [Primcodable β] :
    Primrec₂ (listPower : List β → ℕ → List (List β)) :=
  Primrec.nat_rec' (f := fun p : List β × ℕ => p.2) (g := fun _ => ([[]] : List (List β)))
    (h := fun p q => p.1.flatMap fun a => q.2.map (List.cons a)) Primrec.snd (Primrec.const _)
    (Primrec.list_flatMap (Primrec.fst.comp Primrec.fst)
      (Primrec.list_map (Primrec.snd.comp (Primrec.snd.comp Primrec.fst))
        (Primrec.list_cons.comp (Primrec.snd.comp Primrec.fst) Primrec.snd).to₂).to₂)

def integerEnumeration (s : ℕ) : List ℤ := (List.range (2 * s + 1)).map (Denumerable.ofNat ℤ)

theorem primrec_integerRange : Primrec integerEnumeration :=
  Primrec.list_map (Primrec.list_range.comp
      (Primrec.succ.comp (Primrec.nat_mul.comp (Primrec.const 2) Primrec.id)))
    ((Primrec.ofNat ℤ).comp Primrec.snd).to₂

theorem encode_lt_of_abs_le {s : ℕ} {a : ℤ} (h : |a| ≤ s) : Encodable.encode a < 2 * s + 1 := by
  have he : ∀ b : ℤ, Encodable.encode b = Equiv.natSumNatEquivNat (Equiv.intEquivNatSumNat b) :=
    fun _ => rfl
  rw [he]
  rcases a with n | n
  · simp only [Equiv.intEquivNatSumNat, Equiv.coe_fn_mk, Equiv.natSumNatEquivNat_apply,
      Sum.elim_inl]
    have : (n : ℤ) ≤ s := by simpa using h
    omega
  · simp only [Equiv.intEquivNatSumNat, Equiv.coe_fn_mk, Equiv.natSumNatEquivNat_apply,
      Sum.elim_inr]
    have h2 : |Int.negSucc n| = (n : ℤ) + 1 := by
      rw [Int.negSucc_eq, abs_neg, abs_of_nonneg (by positivity)]
    have : (n : ℤ) + 1 ≤ s := h2 ▸ h
    omega

theorem mem_integerRange_of_abs_le {s : ℕ} {a : ℤ} (h : |a| ≤ s) : a ∈ integerEnumeration s :=
  List.mem_map.2
    ⟨Encodable.encode a, List.mem_range.2 (encode_lt_of_abs_le h), Denumerable.ofNat_encode a⟩

def exponentLists (n s : ℕ) : List (List ℕ) := listPower (List.range (s + 1)) n

def termCandidates (n s : ℕ) : List (List ℕ × ℤ) :=
  (exponentLists n s).flatMap fun e => (integerEnumeration s).map fun a => (e, a)

def polyCandidates (n s : ℕ) : List SparsePoly :=
  (List.range ((exponentLists n s).length + 1)).flatMap (listPower (termCandidates n s))

def systemCandidates (s : ℕ) : List (ℕ × List SparsePoly) :=
  (List.range (s + 1)).flatMap fun n =>
    ((List.range (s + 1)).flatMap (listPower (polyCandidates n s))).map fun l => (n, l)

theorem primrec_exponentLists : Primrec₂ exponentLists :=
  primrec_listPower.comp (Primrec.list_range.comp (Primrec.succ.comp Primrec.snd)) Primrec.fst

theorem primrec_termCandidates : Primrec₂ termCandidates :=
  Primrec.list_flatMap primrec_exponentLists
    (Primrec.list_map (primrec_integerRange.comp (Primrec.snd.comp Primrec.fst))
      (Primrec.pair (Primrec.snd.comp Primrec.fst) Primrec.snd).to₂).to₂

theorem primrec_polyCandidates : Primrec₂ polyCandidates :=
  Primrec.list_flatMap
    (Primrec.list_range.comp (Primrec.succ.comp (Primrec.list_length.comp primrec_exponentLists)))
    (primrec_listPower.comp (primrec_termCandidates.comp (Primrec.fst.comp Primrec.fst)
      (Primrec.snd.comp Primrec.fst)) Primrec.snd).to₂

theorem primrec_systemCandidates : Primrec systemCandidates :=
  Primrec.list_flatMap (Primrec.list_range.comp Primrec.succ)
    (Primrec.list_map
      (Primrec.list_flatMap (Primrec.list_range.comp (Primrec.succ.comp Primrec.fst))
        (primrec_listPower.comp
          (primrec_polyCandidates.comp (Primrec.snd.comp Primrec.fst) (Primrec.fst.comp Primrec.fst))
          Primrec.snd).to₂)
      (Primrec.pair (Primrec.snd.comp Primrec.fst) Primrec.snd).to₂).to₂

def encodePoly2 {n : ℕ} (p : MvPolynomial (Fin n) ℤ) : SparsePoly :=
  p.support.toList.map fun d : Fin n →₀ ℕ => (List.ofFn (d : Fin n → ℕ), p.coeff d)

theorem decode_encodePoly {n : ℕ} (p : MvPolynomial (Fin n) ℤ) :
    (encodePoly2 p).toMvPolynomial2 n = p := by
  have hPointwise : ∀ d : Fin n →₀ ℕ, C (p.coeff d) * ∏ i : Fin n, X i ^ (List.ofFn d).getD i 0 =
      monomial d (p.coeff d) := by
    intro d
    rw [monomial_eq, Finsupp.prod_fintype _ _ (fun _ => pow_zero _)]
    congr 1
    refine Finset.prod_congr rfl fun i _ => ?_
    simp [List.getD_eq_getElem?_getD]
  unfold SparsePoly.toMvPolynomial2 encodePoly2
  rw [List.map_map]
  simp only [Function.comp_def, hPointwise]
  rw [Finset.sum_map_toList, support_sum_monomial_coeff]

theorem encodePoly_mem_candidates {n s : ℕ} (p : MvPolynomial (Fin n) ℤ)
    (h : ∀ d ∈ p.support, (∀ i, d i ≤ s) ∧ |p.coeff d| ≤ s) : encodePoly2 p ∈ polyCandidates n s := by
  classical
  have hExp : ∀ d ∈ p.support, List.ofFn (d : Fin n → ℕ) ∈ exponentLists n s := by
    intro d hd
    have := mem_listPower_of_mem (List.range (s + 1)) (List.ofFn (d : Fin n → ℕ)) (by
      intro x hx
      obtain ⟨i, rfl⟩ := List.mem_ofFn.1 hx
      exact List.mem_range.2 (Nat.lt_succ_of_le ((h d hd).1 i)))
    simpa [exponentLists] using this
  have hcard : p.support.card ≤ (exponentLists n s).length := by
    calc p.support.card = (p.support.image fun d : Fin n →₀ ℕ => List.ofFn (d : Fin n → ℕ)).card :=
          (Finset.card_image_of_injective _ fun a b hab =>
            DFunLike.coe_injective (List.ofFn_injective hab)).symm
      _ ≤ (exponentLists n s).toFinset.card :=
          Finset.card_le_card fun x hx => by
            obtain ⟨d, hd, rfl⟩ := Finset.mem_image.1 hx
            exact List.mem_toFinset.2 (hExp d hd)
      _ ≤ _ := List.toFinset_card_le _
  refine List.mem_flatMap.2 ⟨(encodePoly2 p).length, ?_, mem_listPower_of_mem _ _ ?_⟩
  · simpa [encodePoly2, Nat.lt_succ_iff] using hcard
  · intro x hx
    obtain ⟨d, hd, rfl⟩ := List.mem_map.1 hx
    have hd' := Finset.mem_toList.1 hd
    exact List.mem_flatMap.2 ⟨_, hExp d hd', List.mem_map.2 ⟨_, mem_integerRange_of_abs_le (h d hd').2, rfl⟩⟩

theorem mem_systemCandidates {s n : ℕ} {l : List SparsePoly} (hn : n ≤ s) (hl : l.length ≤ s)
    (h : ∀ c ∈ l, c ∈ polyCandidates n s) : (n, l) ∈ systemCandidates s :=
  List.mem_flatMap.2 ⟨n, List.mem_range.2 (Nat.lt_succ_of_le hn), List.mem_map.2
    ⟨l, List.mem_flatMap.2 ⟨l.length, List.mem_range.2 (Nat.lt_succ_of_le hl),
      mem_listPower_of_mem _ l h⟩, rfl⟩⟩

end PolyEnumeration

end ArithmeticCore.AbelianHeights2
