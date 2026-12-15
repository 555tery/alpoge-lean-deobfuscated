/- Reading edition
Assuming computable recurrence data, period and cutoff B, lists all zeros through B.
Testing the next full period gives the starting indices and step size of the infinite
progressions.
-/

module
public import P.Roth.S.SkolemProblemSpecifications

@[expose] public section

namespace ArithmeticCore.Roth2.Subspace2

private theorem nat_abs_le_encode (x : ℤ) : x.natAbs ≤ Encodable.encode x := by
  rcases x with n | n
  · change n ≤ 2 * n
    omega
  · change n + 1 ≤ 2 * n + 1
    omega

private def maxIntegerEncoding (l : List ℤ) : ℕ :=
  l.foldr (fun x m => max (Encodable.encode x) m) 0

private theorem nat_abs_le_max_encoding {l : List ℤ} {x : ℤ} (hx : x ∈ l) :
    x.natAbs ≤ maxIntegerEncoding l := by
  induction l with
  | nil => simp at hx
  | cons y l ih =>
    change x.natAbs ≤ max (Encodable.encode y) (maxIntegerEncoding l)
    rcases List.mem_cons.1 hx with rfl | h
    · exact (nat_abs_le_encode x).trans (le_max_left _ _)
    · exact (ih h).trans (le_max_right _ _)

private theorem max_integer_encoding_primrec : Primrec maxIntegerEncoding :=
  (Primrec.list_foldr Primrec.id (Primrec.const 0)
    (Primrec.nat_max.comp (Primrec.encode.comp (Primrec.fst.comp Primrec.snd))
      (Primrec.snd.comp Primrec.snd)).to₂).of_eq fun _ => rfl

private theorem computable_range_filter_map {α β : Type*} [Primcodable α] [Primcodable β]
    {n : α → ℕ} {q : α → ℕ → Bool} {g : α → ℕ → β} (hn : Computable n) (hq : Computable₂ q)
    (hg : Computable₂ g) :
    Computable fun a => ((List.range (n a)).filter (q a)).map (g a) := by
  have key : ∀ a m, ((List.range m).filter (q a)).map (g a) =
      Nat.rec (motive := fun _ => List β) [] (fun y l => cond (q a y) (l ++ [g a y]) l) m := by
    intro a m
    induction m with
    | zero => rfl
    | succ m ih =>
      rw [List.range_succ, List.filter_append, List.map_append, ih]
      cases h : q a m <;> simp [h]
  refine (Computable.nat_rec (h := fun a p => cond (q a p.1) (p.2 ++ [g a p.1]) p.2) hn
    (Computable.const []) ?_).of_eq fun a => (key a (n a)).symm
  exact (Computable.cond (hq.comp Computable.fst (Computable.fst.comp Computable.snd))
    (Computable.list_concat.comp (Computable.snd.comp Computable.snd)
      (hg.comp Computable.fst (Computable.fst.comp Computable.snd)))
    (Computable.snd.comp Computable.snd)).to₂

private def finiteAndPeriodicZeroLists (P : ℕ → ℕ) (B : ℕ → ℕ → ℕ) (p : List ℤ × List ℤ) :
    List ℕ × List (ℕ × ℕ) :=
  ((List.range (B p.1.length (maxIntegerEncoding (p.1 ++ p.2)) + 1)).filter
      fun k => decide (paddedSkolemSequence p.1 p.2 k = 0),
    ((List.range (P p.1.length)).filter fun t =>
        decide (paddedSkolemSequence p.1 p.2 (B p.1.length (maxIntegerEncoding (p.1 ++ p.2)) + 1 + t) = 0)).map
      fun t => (B p.1.length (maxIntegerEncoding (p.1 ++ p.2)) + 1 + t, P p.1.length))

private theorem recurrence_zero_description_computable {P : ℕ → ℕ} {B : ℕ → ℕ → ℕ}
    (hR : RecSeqListComputableSpec) (hP : Computable P) (hB : Computable₂ B) :
    Computable (finiteAndPeriodicZeroLists P B) := by
  have hR' : Computable fun q : (List ℤ × List ℤ) × ℕ => paddedSkolemSequence q.1.1 q.1.2 q.2 := hR
  have hN : Computable fun p : List ℤ × List ℤ => p.1.length :=
    Computable.list_length.comp Computable.fst
  have hb : Computable fun p : List ℤ × List ℤ => B p.1.length (maxIntegerEncoding (p.1 ++ p.2)) :=
    hB.comp hN (max_integer_encoding_primrec.to_comp.comp
      (Computable.list_append.comp Computable.fst Computable.snd))
  have hq : Computable₂ fun (p : List ℤ × List ℤ) (k : ℕ) => decide (paddedSkolemSequence p.1 p.2 k = 0) :=
    (Primrec.eq.decide.comp Primrec.id (Primrec.const (0 : ℤ))).to_comp.comp hR'
  have hs : Computable₂ fun (p : List ℤ × List ℤ) (t : ℕ) =>
      B p.1.length (maxIntegerEncoding (p.1 ++ p.2)) + 1 + t :=
    Primrec.nat_add.to_comp.comp
      (Primrec.nat_add.to_comp.comp (hb.comp Computable.fst) (Computable.const 1)) Computable.snd
  have h1 := computable_range_filter_map
    (n := fun p : List ℤ × List ℤ => B p.1.length (maxIntegerEncoding (p.1 ++ p.2)) + 1)
    (q := fun p k => decide (paddedSkolemSequence p.1 p.2 k = 0)) (g := fun _ k => k)
    (Primrec.nat_add.to_comp.comp hb (Computable.const 1)) hq Computable.snd
  have h2 := computable_range_filter_map (n := fun p : List ℤ × List ℤ => P p.1.length)
    (q := fun p t =>
      decide (paddedSkolemSequence p.1 p.2 (B p.1.length (maxIntegerEncoding (p.1 ++ p.2)) + 1 + t) = 0))
    (g := fun p t => (B p.1.length (maxIntegerEncoding (p.1 ++ p.2)) + 1 + t, P p.1.length))
    (hP.comp hN) (hq.comp Computable.fst hs) (Computable.pair hs ((hP.comp hN).comp Computable.fst))
  exact (h1.pair h2).of_eq fun p => by simp [finiteAndPeriodicZeroLists]

private theorem recurrence_zero_iff_mem_description {P : ℕ → ℕ} {B : ℕ → ℕ → ℕ}
    (hper : UniformZeroPeriodicity P B) (p : List ℤ × List ℤ) (k : ℕ) :
    paddedSkolemSequence p.1 p.2 k = 0 ↔ k ∈ (finiteAndPeriodicZeroLists P B p).1 ∨
      ∃ progression2 ∈ (finiteAndPeriodicZeroLists P B p).2, progression2.1 ≤ k ∧ k % progression2.2 = progression2.1 % progression2.2 := by
  obtain ⟨c, u0⟩ := p
  have hc : ∀ i : Fin c.length, |c.get i| ≤ ((maxIntegerEncoding (c ++ u0) : ℕ) : ℤ) := by
    intro i
    have h := nat_abs_le_max_encoding (l := c ++ u0)
      (List.mem_append.2 (Or.inl (by simp : c.get i ∈ c)))
    rw [Int.abs_eq_natAbs]
    exact_mod_cast h
  have hu : ∀ i : Fin c.length, |u0.getD i 0| ≤ ((maxIntegerEncoding (c ++ u0) : ℕ) : ℤ) := by
    intro i
    rw [Int.abs_eq_natAbs]
    by_cases h : (i : ℕ) < u0.length
    · rw [List.getD_eq_getElem _ _ h]
      exact_mod_cast nat_abs_le_max_encoding (List.mem_append.2 (Or.inr (List.getElem_mem h)))
    · rw [List.getD_eq_default _ _ (by omega)]
      simp
  obtain ⟨hP, hDataZ⟩ := hper c.length (maxIntegerEncoding (c ++ u0)) (fun i => c.get i)
    (fun i => u0.getD i 0) hc hu
  have hZ' : ∀ k k', B c.length (maxIntegerEncoding (c ++ u0)) < k →
      B c.length (maxIntegerEncoding (c ++ u0)) < k' → k % P c.length = k' % P c.length →
      (paddedSkolemSequence c u0 k = 0 ↔ paddedSkolemSequence c u0 k' = 0) := hDataZ
  dsimp only [finiteAndPeriodicZeroLists]
  generalize B c.length (maxIntegerEncoding (c ++ u0)) = b at hZ' ⊢
  generalize P c.length = L at hP hZ' ⊢
  constructor
  · intro hk
    by_cases hKindsBound : k ≤ b
    · exact Or.inl (List.mem_filter.2 ⟨List.mem_range.2 (by omega), decide_eq_true hk⟩)
    · right
      have ht : (k - (b + 1)) % L < L := Nat.mod_lt _ hP
      have hle : b + 1 + (k - (b + 1)) % L ≤ k := by
        have := Nat.mod_le (k - (b + 1)) L
        omega
      have hCongr3 : k % L = (b + 1 + (k - (b + 1)) % L) % L := by
        have e : b + 1 + (k - (b + 1)) = k := by omega
        have h := Nat.ModEq.add_left (b + 1) (Nat.mod_modEq (k - (b + 1)) L)
        rw [e] at h
        exact h.symm
      have hz := (hZ' k _ (by omega) (by omega) hCongr3).1 hk
      exact ⟨(b + 1 + (k - (b + 1)) % L, L),
        List.mem_map.2 ⟨_, List.mem_filter.2 ⟨List.mem_range.2 ht, decide_eq_true hz⟩, rfl⟩,
        hle, hCongr3⟩
  · rintro (h | ⟨progression2, hrAux, hle, hCongr3⟩)
    · exact of_decide_eq_true (List.mem_filter.1 h).2
    · obtain ⟨t, ht, rfl⟩ := List.mem_map.1 hrAux
      obtain ⟨-, hz⟩ := List.mem_filter.1 ht
      exact (hZ' k _ (by dsimp only at hle; omega) (by omega) hCongr3).2 (of_decide_eq_true hz)

theorem computable_zeros_of_periodicity : SkolemZeroSetOfPeriodicSpec := by
  intro hR P B hP hB hper
  exact ⟨finiteAndPeriodicZeroLists P B, recurrence_zero_description_computable hR hP hB, recurrence_zero_iff_mem_description hper⟩

end ArithmeticCore.Roth2.Subspace2
