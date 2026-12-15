/- Reading edition
Establishes decodability bounds for weighted sums, offsets and bad-locus indicators,
counts active extended slots, defines shift consistency, and combines these to perform one
shift-gadget step on states.
-/

module

public import P.Auxiliary.O.OneHotPermutationFactorExpansion

@[expose] public section

namespace AuxiliaryTheory.SignedSumProduct.DecodeBudget
open Finset FiniteConstructions Classical
open TensorRestrictions (BinaryVector)
open W (F)
open Fintype (card)
set_option linter.unusedSectionVars false
set_option linter.unusedVariables false
noncomputable section

namespace OneHotPermutationExpansion

section of_power_of_two_bounds
variable {z : ℕ} [hz : Fact (2 ≤ z)] {Γ : ValueContext (Fin z) z} {R N ι H G Λ : Type} [Fintype ι] [Fintype H] [Fintype G]
  {c c' L β ld : ℕ} {𝓦 : LocalFunctionFamily}

lemma decodable_sum {ν : (R → F) → N} (h : IsCheapDecodable Γ c ν) (r : ι → R) (f : ι → N → F → ℕ) (hι : Condition z c' ι)
    (hf : ∀ j n t, f j n t ≤ L) : IsCheapDecodable Γ (2 * c + 2 * (c' + L) + 410) fun ω => ∑ j, f j (ν ω) (ω (r j)) :=
  (h.sum' (fun j => some (r j)) f (hι.mono (Nat.le_add_right _ L)) le_rfl
    (fun n b => (sum_le_card_nsmul _ _ _ fun j _ => hf j n _).trans (mul_le_pow_add hι (self_le_pow_self L)))
    (pow_mono_exponent (c := 0) zero_le)).mono ((mul_le_pow_add (self_le_pow_self 2) le_rfl).trans (pow_mono_exponent (by omega))) le_rfl

lemma block_slots : Condition z (card H + 4) (UniformBounds2 z H) :=
  (Condition.abelianProd (Condition.abelianProd Condition.fin (Condition.constantLift H)) (Condition.constantLift
      (Bool ⊕ Unit))).mono (by simp; omega)

lemma weight_le (h β ld : ℕ) (s : TriState) : translationEdgeArity h β ld s ≤ ld + 1 + 2 * β * h := by
  cases s <;> simp [translationEdgeArity]

variable {r : (R → F) → ℕ} (hr : IsCheapDecodable Γ c r) (slotMap : UniformBounds2 z H → R)
include hr

lemma decodable_total_weight : IsCheapDecodable Γ (2 * c + 2 * (card H + 4 + (ld + 1 + 2 * β * card H)) + 410)
    fun ω => ∑ i, activeChoiceLoad β ld (r ω) (fun i => ω (slotMap i)) i :=
  decodable_sum hr slotMap (fun i n t => if i.1.1 < n ∧ t = 1 then translationEdgeArity (card H) β ld
      (decodeChoice i.2) else 0) block_slots
    fun i n t => by split_ifs; exacts [weight_le .., zero_le]

lemma decodable_offset (i : UniformBounds2 z H) : IsCheapDecodable Γ (2 * c + 2 * (card H + 4 + (ld + 1 + 2 * β * card H)) + 410)
    fun ω => agreeOff (activeChoiceLoad β ld (r ω) fun i => ω (slotMap i)) i :=
  decodable_sum hr slotMap (fun i' n t => if Fintype.equivFin _ i' < Fintype.equivFin _ i then
    (if i'.1.1 < n ∧ t = 1 then translationEdgeArity (card H) β ld (decodeChoice i'.2) else 0) else 0) block_slots
    fun i n t => by split_ifs; exacts [weight_le .., zero_le, zero_le]

lemma decodable_badLocus (i : Option (Fin z × H)) : IsCheapDecodable Γ (2 * c + 2 * card H + 2000) fun ω =>
    badLocus (r ω) (fun i => ω (slotMap i)) i := by
  rcases i with _ | j
  · have h := (hr.left_independent_input_proof slotMap (fun i n t => ¬ i.1.1 < n ∧ t = 1) block_slots).map (· ≠ 0)
    exact (h.mono (by omega)).congr fun ω => by simp [badLocus]
  · exact ((hr.pair2 (IsCheapDecodable.pi_family fun t => IsCheapDecodable.eval_coord (slotMap (j, t)))).map fun s =>
      j.1 < s.1 ∧ ¬ IsOneHot s.2).mono
      (by simp; omega)

lemma decodable_operator (fl : G → Equiv.Perm H) (A : H → TranslationFactorFamily 𝓦.W H G β ld) (slotLabel : H →
    Fin z × H → Bool × Fin β → Λ)
    (v : H) (i : UniformBounds2 z H ⊕ Option (Fin z × H)) : IsCheapDecodable Γ (3 * c + 2 * (card H + (ld + 1 + 2 * β * card H)) + 2000)
    fun ω => choiceLocalFactor fl A slotLabel (r ω) (fun i => ω (slotMap i)) v i := by
  rcases i with i | i
  · exact (((hr.pair2 (IsCheapDecodable.eval_coord (slotMap i))).pair2 (decodable_offset (β := β) (ld := ld) hr slotMap i)).map fun s =>
      shiftedBlockOp (z := z) (incidentEdge fl) (fun v w => A i.1.2 (decodeChoice i.2) v fun l => w (l.map (slotLabel v i.1) id))
        (i.1.1 < s.1.1 ∧ s.1.2 = 1) s.2 v).mono (by omega)
  · exact ((decodable_badLocus hr slotMap i).map fun (s : Prop) (_ : Λ ⊕ (H × G) × Fin z → 𝓦.W) =>
      (indicator2 (¬ s) : LaurentPoly)).mono (by omega)
end of_power_of_two_bounds

section FiniteIndexMaps
variable {R U X' H : Type} [Fintype R] [Fintype U] [Fintype X'] [Fintype H] {component2 : R → Option (ℕ × Bool)}
  {σ i z : ℕ}

abbrev extendedSlots (component2 : R → Option (ℕ × Bool)) (U : Type) (i : ℕ) : R ⊕ U × (Bool ⊕ Unit) → Option (ℕ × Bool) :=
  Sum.elim component2 fun r => r.2.elim (fun c => some (i, c)) fun _ => none

lemma growth_of_extended {ω} (h : Good σ (extendedSlots component2 U i) ω) : Good σ component2 fun r => ω (.inl r) := fun j =>
  le_trans (card_le_card_of_injOn Sum.inl (fun r hr => by simpa using hr) Sum.inl_injective.injOn) (h j)

lemma count_active_le {ω} (h : Good σ (extendedSlots component2 U i) ω) (c : Bool) : o097893 (fun u : U =>
    ω (.inr (u, .inl c)) = 1) ≤ σ :=
  le_trans (card_le_card_of_injOn (fun u => .inr (u, .inl c)) (fun r hr => by simpa using hr)
    fun _ _ _ _ e => by simpa using e) (h (i, c))

lemma sum_count_le {ω} (h : Good σ (extendedSlots component2 (X' × Fin z × H) i) ω) (r : X' → ℕ) :
    ∑ o, activeBoolBitCount (r o) (fun i : UniformBounds2 z H => ω (.inr ((o, i.1), i.2))) ≤ 2 * σ := by
  have k : ∀ o, activeBoolBitCount (r o) (fun i : UniformBounds2 z H => ω (.inr ((o, i.1), i.2))) ≤
      ∑ c : Bool, o097893 fun j : Fin z × H => ω (.inr ((o, j), .inl c)) = 1 := fun o =>
    (count_mono2 fun _ h => h.2).trans_eq (by simp only [count_eq_sum_indicator]; exact Fintype.sum_prod_type_right _)
  refine (sum_le_sum fun o _ => k o).trans ?_
  rw [sum_comm]
  refine (sum_le_card_nsmul _ _ σ fun c _ => ?_).trans_eq (by simp)
  exact (count_prod2 fun u : X' × Fin z × H => ω (.inr (u, .inl c)) = 1).ge.trans (count_active_le h c)

lemma sum_sq_load_le {β ld : ℕ} {ω} (h : Good σ (extendedSlots component2 (X' × Fin z × H) i) ω) (r : X' → ℕ) (hr : ∀ o, r o ≤ z) :
    ∑ o, (∑ j, activeChoiceLoad β ld (r o) (fun i : UniformBounds2 z H => ω (.inr ((o, i.1), i.2))) j) ^ 2 ≤
      2 * ∑ o, (r o * card H * (ld + 1)) ^ 2 + 8 * card H * (2 * β * card H) ^ 2 * (z * σ) := by
  have k := sum_count_le h r
  calc _ ≤ ∑ o, (2 * (r o * card H * (ld + 1)) ^ 2 + 4 * card H * (2 * β * card H) ^ 2 * z *
        activeBoolBitCount (r o) fun i : UniformBounds2 z H => ω (.inr ((o, i.1), i.2))) := sum_le_sum fun o _ => by
        refine ((Nat.pow_le_pow_left (sum_load_le_of_active_bit_count _) 2).trans add_sq_le).trans ?_
        have := (active_bool_bit_count_le (r := r o) fun i : UniformBounds2 z H => ω (.inr ((o, i.1), i.2))).trans
          (Nat.mul_le_mul_right 2 (Nat.mul_le_mul_right _ (hr o)))
        generalize activeBoolBitCount (r o) (fun i : UniformBounds2 z H => ω (.inr ((o, i.1), i.2))) = f at this ⊢
        rw [mul_add, mul_pow _ f]
        have := Nat.mul_le_mul_left (2 * (2 * β * card H) ^ 2 * f) this
        nlinarith
    _ ≤ _ := by
        rw [sum_add_distrib, ← mul_sum, ← mul_sum]
        exact Nat.add_le_add_left ((Nat.mul_le_mul_left _ k).trans_eq (by ring)) _
end FiniteIndexMaps

variable {H G : Type} [Fintype H] [Fintype G] [AddCommGroup H]

def shiftConsistent {W Λ : Type} {z β : ℕ} (slotLabel : H → Fin z × H → Bool × Fin β → Λ) (r : ℕ) (x : H → Λ → W) : Prop :=
  ∀ u : Fin z × H, u.1 < r → ∀ v t, x v (slotLabel v u (true, t)) = x (v + u.2) (slotLabel (v + u.2) u (false, t))

theorem shift_step (fl : G → Equiv.Perm H) (β ld c : ℕ) : ∃ c', c ≤ c' ∧ ∀ (𝒜 : ExpansionContext) (X X' R Λ : Type) [Fintype X]
    [Fintype X'] [Fintype R] [Fintype Λ] (ε : X' × H ≃ X) (component2 : R → Option (ℕ × Bool))
    (V : (R → F) → (𝒜.ExtraInput → 𝒜.W) → LaurentPoly) (q : (R → F) → (X → Λ → 𝒜.W) → Prop) (r : X' → (R → F) → ℕ)
    (slotLabel : H → Fin 𝒜.z × H → Bool × Fin β → Λ) (N N' : ℕ), 𝒜.withinBounds → 𝒜.k < 𝒜.km →
    HasTranslationFactorizations 𝒜.𝓕 𝒜.p (𝒜.P.i₀ + 𝒜.k) fl β ld → boundedProductExpansion 𝒜.P 𝒜.k 𝒜.f component2 V →
        (∀ o, IsCheapDecodable 𝒜.Γ c (r o)) →
    (∀ o κ, c' * r o κ ≤ 𝒜.z) → card R ≤ 𝒜.nb → card X * 𝒜.Γ.budget c' ≤ 𝒜.nb →
    (∀ κ, Good 𝒜.σ₁ component2 κ → ∑ o, (r o κ + 1) ≤ N') →
    HasLocalProductExpansion 𝒜 c N (Good 𝒜.σ₁ component2) V (fun κ a => indicator2 (q κ a ∧
        ∀ o, shiftConsistent slotLabel (r o κ) fun v => a (ε (o, v)))) →
    ∃ (R' Λ' : Type) (_ : Fintype R') (_ : Fintype Λ') (extendedStep : R' → Option (ℕ × Bool))
      (V' : (R' → F) → (𝒜.ExtraInput → 𝒜.W) → LaurentPoly) (ι : R → R') (μ : Λ → Λ') (M : X' → (R' → F) → ℕ)
      (cm : H → (H × G) × Fin 𝒜.z → Λ'), card R' ≤ card R + 3 * card X * 𝒜.z ∧ boundedProductExpansion 𝒜.P (𝒜.k + 1) 𝒜.f extendedStep V' ∧
      (∀ ω, Good 𝒜.σ₁ extendedStep ω → Good 𝒜.σ₁ component2 fun i => ω (ι i)) ∧ (∀ o, IsCheapDecodable 𝒜.Γ c' (M o)) ∧
      (∀ o ω, M o ω ≤ c' * r o fun i => ω (ι i)) ∧
      (∀ ω, Good 𝒜.σ₁ extendedStep ω → ∑ o, M o ω ^ 2 ≤
        2 * ∑ o, ((r o fun i => ω (ι i)) * card H * (ld + 1)) ^ 2 + c' * (𝒜.z * 𝒜.σ₁)) ∧
      HasLocalProductExpansion (𝒜.next 1) c' (N + c' * N') (Good 𝒜.σ₁ extendedStep) V' fun ω (a : X → Λ' → 𝒜.W) =>
        indicator2 (q (fun i => ω (ι i)) (fun x l => a x (μ l)) ∧
          ∀ o, GroundRelation (permutationEdgeEndpoint fl) (fun _ => M o ω) fun v s => a (ε (o, v)) (cm v s)) := by
  obtain ⟨L, hL⟩ : ∃ L, L = card H * (ld + 1 + 4 * β * card H) := ⟨_, rfl⟩
  obtain ⟨n₁, hn₁⟩ : ∃ n₁, n₁ = card H * (card H * card G * L + 4 * card H + 1) := ⟨_, rfl⟩
  obtain ⟨c₁, hc₁⟩ : ∃ c₁, c₁ = 3 * c + 2 * (card H + (ld + 1 + 2 * β * card H)) + 2000 := ⟨_, rfl⟩
  obtain ⟨c', hc'⟩ : ∃ c', c' = c + c₁ + 4 * card H + card (H × G) + 20 + L + n₁ +
    8 * card H * (2 * β * card H) ^ 2 := ⟨_, rfl⟩
  refine ⟨c', by omega, fun 𝒜 X X' R Λ _ _ _ _ ε component2 V q r slotLabel N N' ok hk hH hR hr hz h1 h2 hN h => ?_⟩
  choose A hA hA' using hH
  have hX : card X = card X' * card H := by rw [← Fintype.card_congr ε, Fintype.card_prod]
  have hU : card (X' × Fin 𝒜.z × H) = card X * 𝒜.z := by simp [hX]; ring
  have hZLe : 𝒜.z ≤ 𝒜.Γ.budget c' := ((pow_one _).ge.trans pow_le_budget).trans (budget_mono (by omega))
  obtain ⟨V', hR', s1⟩ := HasLocalProductExpansion.exists_power_series_correction (U := X' × Fin 𝒜.z × H) (B := Unit) ok hk hR q
    (fun κ a u => u.2.1 < r u.1 κ → ∀ v t, a (ε (u.1, v)) (slotLabel v u.2 (true, t)) =
      a (ε (u.1, v + u.2.2)) (slotLabel (v + u.2.2) u.2 (false, t)))
    (fun κ a u s => if u.2.1 < r u.1 κ then
      permutationContraction (𝓦 := (𝒜.next 1).currentFamily) fl (A u.2.2) (fun v t => a (ε (u.1,
          v)) (slotLabel v u.2 t)) s else indicator2 (s = none))
    (fun κ a u => centeredMatrixOfCode (u.2.1 < r u.1 κ)
      (permutationContraction (𝓦 := (𝒜.next 1).currentFamily) fl (A u.2.2) fun v t => a (ε (u.1, v)) (slotLabel v u.2 t)))
    (fun κ a u => by
      by_cases hu : u.2.1 < r u.1 κ
      · simp only [hu, ite_true, forall_const]
        exact ok.1 ▸ hA u.2.2 fun v t => a (ε (u.1, v)) (slotLabel v u.2 t)
      · simpa only [hu, ite_false, false_imp_iff] using IsSplitGadget.trivial_extension 𝒜.p)
    (fun κ a u s => by convert conditional_eq_sum_encoded_factors _ _ s) (fun κ a u b => encoded_factor_zero_of_both_bits _ _) h1
    ((Nat.mul_le_mul_left _ (budget_mono (by omega))).trans h2) (hU ▸ (Nat.mul_le_mul_left _ hZLe).trans h2)
    (h.congr fun κ a => by simp only [prod_boolIndicator, indicator_mul, shiftConsistent, Prod.forall])
  let slotMap : X' → UniformBounds2 𝒜.z H → R ⊕ (X' × Fin 𝒜.z × H) × (Bool ⊕ Unit) := fun o i => .inr ((o, i.1), i.2)
  let M : X' → (R ⊕ (X' × Fin 𝒜.z × H) × (Bool ⊕ Unit) → F) → ℕ := fun o ω =>
    ∑ i, activeChoiceLoad β ld (r o fun i => ω (.inl i)) (fun i => ω (slotMap o i)) i
  have hM : ∀ o ω, M o ω ≤ c' * r o fun i => ω (.inl i) := fun o ω =>
    (sum_active_choice_load_le _).trans (Nat.mul_le_mul_right _ (by omega))
  have hMatrixBound : ∀ o, IsCheapDecodable 𝒜.Γ c₁ (M o) := fun o => (decodable_total_weight ((hr o).comp Sum.inl)
      (slotMap o)).mono (by omega)
  have s2 := HasLocalProductExpansion.expand_linked_factors (𝒜 := 𝒜.next 1) (Q := Unit) (en :=
      permutationEdgeEndpoint fl) (c₂ := 2 * card H + card (H × G) + 10)
    (U := (H × G) × Fin 𝒜.z) (C' := UniformBounds2 𝒜.z H ⊕ Option (Fin 𝒜.z × H)) (N' := n₁ * N')
    (shareChannel := fun ω a => indicator2 (q (fun i => ω (.inl i)) a)) ((Condition.abelianProd
        (Condition.constantLift _) Condition.fin).mono (by omega))
    ((Condition.sum2 block_slots (show Condition 𝒜.z (1 + card H + 0 + 1) (Option (Fin 𝒜.z × H)) by
      rw [Condition, Fintype.card_option]
      exact add_le_pow_add_succ (c := 1 + card H) (c' := 0) (Condition.abelianProd Condition.fin
          (Condition.constantLift H)) (pow_zero _).ge)).mono (by omega))
    (fun _ v o => ε (o, v)) (fun _ _ _ _ h => congrArg Prod.fst (ε.injective h)) id
    (fun _ o v s => (hMatrixBound o).map fun m => (∃ c, permutationEdgeEndpoint fl s.1 c = v) ∧ s.2 < m)
    (fun _ o v i => hc₁ ▸ decodable_operator (𝓦 := (𝒜.next 1).currentFamily) ((hr o).comp Sum.inl) (slotMap o) fl A slotLabel v i)
    (fun _ o ω => encoded_product_linked_expansion (𝓦 := (𝒜.next 1).currentFamily) fl A hA' slotLabel (fun i =>
        ω (slotMap o i)) ((hM o ω).trans (hz ..)))
    (fun ω hω => by
      rw [Fintype.sum_unique, ← hL, ← hn₁, ← mul_sum]
      exact Nat.mul_le_mul_left _ (hN _ (growth_of_extended hω)))
    (s1.congr fun ω a => by simp only [Fintype.prod_unique, Fintype.prod_prod_type (α₁ := X')]; rfl)
  refine ⟨_, _, _, _, _, V', Sum.inl, Sum.inl, M, fun v s => .inr (((), v), s), ?_, hR', fun ω => growth_of_extended,
    fun o => (hMatrixBound o).mono (by omega), hM, fun ω hω => ?_,
    (s2.mono ?_ (Nat.add_le_add_left (Nat.mul_le_mul_right _ (by omega)) _)).congr fun ω a => ?_⟩
  · rw [Fintype.card_sum, Fintype.card_prod _ (Bool ⊕ Unit), hU]; simp; ring_nf; rfl
  · exact (sum_sq_load_le hω _ fun o => (Nat.le_mul_of_pos_left _ (by omega)).trans (hz o _)).trans
      (Nat.add_le_add_left (Nat.mul_le_mul_right _ (by omega)) _)
  · rw [Fintype.card_prod Unit, Fintype.card_unit]; omega
  · simp only [indicator_mul, Unique.forall_iff, id]; rfl

end OneHotPermutationExpansion

end
end AuxiliaryTheory.SignedSumProduct.DecodeBudget
