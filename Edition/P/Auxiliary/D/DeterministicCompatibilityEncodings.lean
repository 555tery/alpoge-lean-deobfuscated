/- Reading edition
Defines compatibility tensors supported on a single configuration per input and constructs
explicit encodings for extensions, matrix blocks, weighted products, and pairings.
-/

module

public import P.Auxiliary.W.WeightedConfigurationRepresentations
public import P.Auxiliary.C.ConfigurationAttachmentRefinements

@[expose] public section

open Finset
noncomputable section
namespace AuxiliaryTheory.PlanarValuation.GaussianLimit

variable {A B ι κ : Type}

def IsDeterministic2 (e : Compatibility A) (ψ : A → ∀ l, e.X l) : Prop :=
  ∀ ω z, e.T ω z = haveI := Classical.propDecidable (z = ψ ω); if z = ψ ω then 1 else 0

theorem deterministic_of_one_and_support {e : Compatibility A} {ψ : A → ∀ l, e.X l} (h1 : ∀ ω, e.T ω (ψ ω) =
    1) (h0 : ∀ ω z, e.T ω z ≠ 0 → z = ψ ω) :
    IsDeterministic2 e ψ := fun ω z => by
  split_ifs with h
  · rw [h, h1]
  · exact not_not.1 fun hNonzero => h (h0 ω z hNonzero)

theorem IsDeterministic2.one2 {e : Compatibility A} {ψ : A → ∀ l, e.X l} (h : IsDeterministic2 e ψ) (ω : A) : e.T ω (ψ ω) = 1 :=
  (h ω _).trans (ite_eq_left rfl)

theorem IsDeterministic2.eq {e : Compatibility A} {ψ : A → ∀ l, e.X l} (h : IsDeterministic2 e ψ) {ω : A} {z}
    (hz : e.T ω z ≠ 0) : z = ψ ω :=
  not_not.1 fun hNonzero => hz ((h ω z).trans (ite_eq_right hNonzero))

section tell
variable {e : Compatibility A} {ψ : A → ∀ l, e.X l} {Q : Type} [Fintype Q] (M : Q → Type) [∀ p, Fintype (M p)]
  (component2 : ∀ p, A → M p) (q : Q → EuclideanPlane)

def extendedEncoding (ψ : A → ∀ l, e.X l) (ω : A) : ∀ l, (e.attach2 M component2 q).X l := Sum.rec (ψ ω) fun p => component2 p ω

theorem IsDeterministic2.attach2 (h : IsDeterministic2 e ψ) : IsDeterministic2 (e.attach2 M component2 q)
    (extendedEncoding M component2 q ψ) := by
  refine deterministic_of_one_and_support (fun ω => (ite_eq_left fun _ => rfl).trans (h.one2 ω)) fun ω z hz => ?_
  have h1 : ∀ p, z (.inr p) = component2 p ω := not_not.1 fun hNonzero => hz (ite_eq_right hNonzero)
  have h2 := h.eq fun h0 => hz ((ite_eq_left h1).trans h0)
  funext l
  rcases l with l | p
  exacts [congrFun h2 l, h1 p]

theorem upper_stack_extended_encoding (ω : A) : (e.attach2 M component2 q).UpperStack (extendedEncoding M component2 q ψ ω) =
    e.UpperStack (ψ ω) :=
  congrArg (· + e.w0) <| (Fintype.sum_sum_type _).trans <| (congrArg (_ + ·) sum_const_zero).trans (add_zero _)
end tell

section matrixBlock
variable [Fintype ι] {a : ι → Compatibility A} {ψ : ∀ i, A → ∀ l, (a i).X l}

open Classical in
def blockEncoding (a : ι → Compatibility A) (ψ : ∀ i, A → ∀ l, (a i).X l) (s : ι × A) : ∀ l, (Compatibility.matrixBlock a).X l :=
  Option.rec s.1 fun p => if p.1 = s.1 then some (ψ p.1 s.2 p.2) else none

theorem block_encoding_same (i : ι) (ω : A) (l : (a i).L) : blockEncoding a ψ (i, ω) (some ⟨i, l⟩) = some (ψ i ω l) :=
  ite_eq_left rfl

theorem block_encoding_other {i j : ι} (h : j ≠ i) (ω : A) (l : (a j).L) : blockEncoding a ψ (i, ω) (some ⟨j, l⟩) = none :=
  ite_eq_right h

theorem deterministic_matrix_block (h : ∀ i, IsDeterministic2 (a i) (ψ i)) : IsDeterministic2
    (Compatibility.matrixBlock a) (blockEncoding a ψ) := by
  classical
  refine deterministic_of_one_and_support (fun ⟨i, ω⟩ => ?_) fun ⟨i, ω⟩ z hz => ?_
  · refine (ite_eq_left rfl).trans ((ite_eq_left fun j l hj => block_encoding_other hj ω l).trans ?_)
    refine (sum_eq_single (ψ i ω) (fun x _ hNonzero => ?_) (by simp)).trans
      ((ite_eq_left fun l => block_encoding_same i ω l).trans ((h i).one2 ω))
    exact ite_eq_right fun hx => hNonzero (funext fun l => Option.some.inj ((hx l).symm.trans (block_encoding_same i ω l)))
  · have h1 : z none = i := not_not.1 fun hNonzero => hz (ite_eq_right hNonzero)
    have hIteNe := fun h0 => hz ((ite_eq_left h1).trans h0)
    have h2 : ∀ j l, j ≠ i → z (some ⟨j, l⟩) = none := not_not.1 fun hNonzero => hIteNe (ite_eq_right hNonzero)
    obtain ⟨x, -, hx⟩ := exists_ne_zero_of_sum_ne_zero fun h0 => hIteNe ((ite_eq_left h2).trans h0)
    have h3 : ∀ l, z (some ⟨i, l⟩) = some (x l) := not_not.1 fun hNonzero => hx (ite_eq_right hNonzero)
    obtain rfl := (h i).eq fun h0 => hx ((ite_eq_left h3).trans h0)
    funext l
    rcases l with _ | ⟨j, l⟩
    · exact h1
    · by_cases hj : j = i
      · subst hj
        exact (h3 l).trans (block_encoding_same j ω l).symm
      · exact (h2 j l hj).trans (block_encoding_other hj ω l).symm

theorem upper_stack_block_encoding (i : ι) (ω : A) : (Compatibility.matrixBlock a).UpperStack (blockEncoding a ψ (i,
    ω)) = (a i).UpperStack (ψ i ω) := by
  classical
  refine (add_zero _).trans ((Fintype.sum_option _).trans ((add_comm _ _).trans (congrArg (· + (a i).w0) ?_)))
  rw [Fintype.sum_sigma, sum_eq_single i (fun j _ hj => sum_eq_zero fun l _ => ?_) (by simp)]
  · exact sum_congr rfl fun l _ => congrArg (fun o : Option _ => o.elim 0 ((a i).wt l)) (block_encoding_same i ω l)
  · exact congrArg (fun o : Option _ => o.elim 0 ((a j).wt l)) (block_encoding_other hj ω l)

theorem block_encoding_eq_imp_index_and_value {i : ι} {ω : A} {s' : ι × A} {l : (a i).L}
    (h : blockEncoding a ψ (i, ω) (some ⟨i, l⟩) = blockEncoding a ψ s' (some ⟨i, l⟩)) : i = s'.1 ∧ ψ i ω l = ψ i s'.2 l := by
  obtain ⟨j, ω'⟩ := s'
  obtain rfl : i = j := not_not.1 fun hNonzero => by
    cases ((block_encoding_same i ω l).symm.trans h).trans (block_encoding_other hNonzero ω' l)
  exact ⟨rfl, Option.some.inj (((block_encoding_same i ω l).symm.trans h).trans (block_encoding_same i ω' l))⟩

theorem block_encoding_eq_of_fiber_imp {a' : ι → Compatibility A} {ψ' : ∀ i, A → ∀ l, (a' i).X l} {j : ι} {l : (a j).L} {l' : (a' j).L}
    (hl : ∀ ω ω', ψ' j ω l' = ψ' j ω' l' → ψ j ω l = ψ j ω' l) {s s' : ι × A}
    (h : blockEncoding a' ψ' s (some ⟨j, l'⟩) = blockEncoding a' ψ' s' (some ⟨j, l'⟩)) :
    blockEncoding a ψ s (some ⟨j, l⟩) = blockEncoding a ψ s' (some ⟨j, l⟩) := by
  obtain ⟨i, ω⟩ := s
  obtain ⟨i', ω'⟩ := s'
  by_cases hi : j = i
  · subst hi
    obtain ⟨rfl, h2⟩ : j = i' ∧ _ := block_encoding_eq_imp_index_and_value h
    exact (block_encoding_same j ω l).trans ((congrArg some (hl _ _ h2)).trans (block_encoding_same j ω' l).symm)
  · have hi' : j ≠ i' := by
      rintro rfl
      exact hi (block_encoding_eq_imp_index_and_value h.symm).1
    exact (block_encoding_other hi ω l).trans (block_encoding_other hi' ω' l).symm
end matrixBlock

section link
variable [Fintype A] [Fintype B] (s : ℝ) {t : Compatibility B} {u : Compatibility A} {χ : B → ∀ l, t.X l} {ψ : A → ∀ l, u.X l}

def weightedProductEncoding (k : B → A → ℚ) (χ : B → ∀ l, t.X l) (ψ : A → ∀ l, u.X l) (σ : B × A) : ∀ v, (contract2 s t u k).X v :=
  Sum.rec (χ σ.1) (ψ σ.2)

theorem weighted_product_representation (k : B → A → ℚ) (ht : IsDeterministic2 t χ) (hu : IsDeterministic2 u ψ) :
    HasWeightedRepresentation (contract2 s t u k) (fun σ => k σ.1 σ.2) (weightedProductEncoding s k χ ψ) := fun z => by
  rw [Fintype.sum_prod_type]
  refine sum_congr rfl fun β _ => sum_congr rfl fun α _ => ?_
  split_ifs with h
  · subst h
    exact (congrArg₂ (k β α * · * ·) (ht.one2 β) (hu.one2 α)).trans (by ring)
  · by_contra hNonzero
    obtain ⟨h1, h2⟩ := mul_ne_zero_iff.1 hNonzero
    refine h (funext ?_)
    rintro (v | v)
    exacts [congrFun (ht.eq (right_ne_zero_of_mul h1)) v, congrFun (hu.eq h2) v]

theorem kernel_pair_upper_stack (k : B → A → ℚ) (σ : B × A) :
    (contract2 s t u k).UpperStack (weightedProductEncoding s k χ ψ σ) = t.UpperStack (χ σ.1) + u.UpperStack (ψ σ.2) :=
  (congrArg (· + (t.w0 + u.w0)) (Fintype.sum_sum_type _)).trans (add_add_add_comm _ _ _ _)
end link

section pair
variable [Fintype A] (s : ℝ) {t u : Compatibility A} {χ : A → ∀ l, t.X l} {ψ : A → ∀ l, u.X l}

def pairEncoding (χ : A → ∀ l, t.X l) (ψ : A → ∀ l, u.X l) (ω : A) : ∀ v, (pair2 s t u).X v := Sum.rec (χ ω) (ψ ω)

theorem pair_representation (ht : IsDeterministic2 t χ) (hu : IsDeterministic2 u ψ) : HasWeightedRepresentation
    (pair2 s t u) (fun _ => 1) (pairEncoding s χ ψ) := by
  classical
  have h := (weighted_product_representation s (fun β α => if β = α then 1 else 0) ht hu).restrict2 (f := fun ω : A => (ω, ω))
    (fun _ _ h => congrArg Prod.fst h) fun σ hσ => ite_eq_right fun h => hσ ⟨σ.1, Prod.ext rfl h⟩
  have hμ : ((fun σ : A × A => if σ.1 = σ.2 then (1 : ℚ) else 0) ∘ fun ω : A => (ω, ω)) = fun _ => 1 :=
    funext fun _ => ite_eq_left rfl
  rw [hμ] at h
  exact h

theorem upper_stack_pair_encoding (ω : A) :
    (pair2 s t u).UpperStack (pairEncoding s χ ψ ω) = t.UpperStack (χ ω) + u.UpperStack (ψ ω) - s * Real.log (Fintype.card A) :=
  (upper_stack_up _ _ _).trans (congrArg (· + _) (kernel_pair_upper_stack s _ (ω, ω)))
end pair

section matrixPair
variable [Fintype A] [Fintype ι] [Fintype κ] (s : ℝ) {b : κ → Compatibility A} {a : ι → Compatibility A} (m : Matrix κ ι ℚ)
  {χ : ∀ k, A → ∀ l, (b k).X l} {ψ : ∀ i, A → ∀ l, (a i).X l}

def matrixPairEncoding (χ : ∀ k, A → ∀ l, (b k).X l) (ψ : ∀ i, A → ∀ l, (a i).X l) (σ : (κ × ι) × A) :
    ∀ v, (matrixPair s b a m).X v := Sum.rec (blockEncoding b χ (σ.1.1, σ.2)) (blockEncoding a ψ (σ.1.2, σ.2))

theorem matrix_pair_representation (hb : ∀ k, IsDeterministic2 (b k) (χ k)) (ha : ∀ i, IsDeterministic2 (a i) (ψ i)) :
    HasWeightedRepresentation (matrixPair s b a m) (fun σ => m σ.1.1 σ.1.2) (matrixPairEncoding s m χ ψ) := by
  classical
  have h := (weighted_product_representation s (fun β α => if β.2 = α.2 then m β.1 α.1 else 0)
      (deterministic_matrix_block hb) (deterministic_matrix_block ha)).restrict2
    (f := fun σ : (κ × ι) × A => ((σ.1.1, σ.2), (σ.1.2, σ.2)))
    (fun _ _ h => by simp only [Prod.ext_iff] at h ⊢; exact ⟨⟨h.1.1, h.2.1⟩, h.1.2⟩)
    fun σ hσ => ite_eq_right fun h => hσ ⟨((σ.1.1, σ.2.1), σ.1.2), Prod.ext rfl (Prod.ext rfl h)⟩
  have hμ : ((fun σ : (κ × A) × ι × A => if σ.1.2 = σ.2.2 then m σ.1.1 σ.2.1 else 0) ∘
      fun σ : (κ × ι) × A => ((σ.1.1, σ.2), (σ.1.2, σ.2))) = fun σ => m σ.1.1 σ.1.2 :=
    funext fun _ => ite_eq_left rfl
  rw [hμ] at h
  exact h

theorem matrix_pair_upper_stack (σ : (κ × ι) × A) : (matrixPair s b a m).UpperStack (matrixPairEncoding s m χ ψ σ) =
    (b σ.1.1).UpperStack (χ _ σ.2) + (a σ.1.2).UpperStack (ψ _ σ.2) - s * Real.log (Fintype.card A) := by
  rw [← upper_stack_block_encoding (ψ := χ), ← upper_stack_block_encoding (ψ := ψ)]
  exact (upper_stack_up _ _ _).trans (congrArg (· + _) (kernel_pair_upper_stack s _ ((σ.1.1, σ.2), (σ.1.2, σ.2))))

theorem matrix_pair_determines_right {M : Type} {component2 : A → M} {p : EuclideanPlane}
    (h : ∀ i, ∃ l, (a i).d l = p ∧ ∀ ω ω', ψ i ω l = ψ i ω' l → component2 ω = component2 ω') :
    DeterminesAt (matrixPair s b a m) (matrixPairEncoding s m χ ψ) p fun σ => (σ.1.2, component2 σ.2) := fun σ σ' hσ => by
  obtain ⟨l, hl, hEncoding⟩ := h σ.1.2
  obtain ⟨h1, h2⟩ := block_encoding_eq_imp_index_and_value (hσ (.inr (some ⟨σ.1.2, l⟩)) hl)
  exact Prod.ext h1 (hEncoding _ _ h2)

theorem matrix_pair_determines_shifted_left {M : Type} {component2 : A → M} {p : EuclideanPlane}
    (h : ∀ k, ∃ l, (b k).d l = p ∧ ∀ ω ω', χ k ω l = χ k ω' l → component2 ω = component2 ω') :
    DeterminesAt (matrixPair s b a m) (matrixPairEncoding s m χ ψ) (p + !₂[0, s]) fun σ => (σ.1.1, component2 σ.2) := fun σ σ' hσ => by
  obtain ⟨l, hl, hEncoding⟩ := h σ.1.1
  obtain ⟨h1, h2⟩ := block_encoding_eq_imp_index_and_value (hσ (.inl (some ⟨σ.1.1, l⟩)) (congrArg (· + _) hl))
  exact Prod.ext h1 (hEncoding _ _ h2)
end matrixPair

end AuxiliaryTheory.PlanarValuation.GaussianLimit
