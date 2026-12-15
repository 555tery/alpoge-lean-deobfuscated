/- Reading edition
Defines a preorder on rational vector and matrix pairs and constructs a graded rank
function by subtracting the constraint rank from an augmented matrix rank.
-/

module

public import P.Auxiliary.O.OrderedMatrixRankComparisons

@[expose] public section

open Matrix
open scoped NNReal
noncomputable section
namespace AuxiliaryTheory.PlanarValuation.OrderedRankRealization

structure RankPresentation (C R : Type) where
  v : C → ℚ
  p : Matrix R C ℚ

variable {C R : Type} [Preorder C] [Preorder R] [Fintype C] [Fintype R]

structure RankPresentation.Morphism (τ τ' : RankPresentation C R) (f : Matrix C C ℚ) (g : Matrix R R ℚ) : Prop where
  col : ∀ c' c, f c' c ≠ 0 → c ≤ c'
  row : ∀ r' r, g r' r ≠ 0 → r ≤ r'
  out : τ'.v ᵥ* f = τ.v
  con : τ'.p * f = g * τ.p

theorem ordered_support_mul {s t : Matrix C C ℚ} (hs : ∀ c' c, s c' c ≠ 0 → c ≤ c') (ht : ∀ c' c, t c' c ≠ 0 → c ≤ c')
    (c' c : C) (h : (s * t) c' c ≠ 0) : c ≤ c' := by
  obtain ⟨x, -, hx⟩ := Finset.exists_ne_zero_of_sum_ne_zero h
  exact (ht _ _ (right_ne_zero_of_mul hx)).trans (hs _ _ (left_ne_zero_of_mul hx))

omit [Fintype C] in
theorem ordered_support_one [DecidableEq C] (c' c : C) (h : (1 : Matrix C C ℚ) c' c ≠ 0) : c ≤ c' := by
  obtain rfl : c' = c := by simpa [one_apply] using h
  exact le_rfl

theorem RankPresentation.exists_morphism_refl (τ : RankPresentation C R) : ∃ f g, τ.Morphism τ f g := by
  classical
  exact ⟨1, 1, ordered_support_one, ordered_support_one, vecMul_one _, by simp⟩

theorem RankPresentation.exists_morphism_trans (τ τ' τ'' : RankPresentation C R) (h : ∃ f g, τ.Morphism τ' f g)
    (h' : ∃ f g, τ'.Morphism τ'' f g) :
    ∃ f g, τ.Morphism τ'' f g := by
  obtain ⟨f, g, h⟩ := h
  obtain ⟨f', g', h'⟩ := h'
  refine ⟨f' * f, g' * g, ordered_support_mul h'.col h.col, ordered_support_mul h'.row h.row, ?_, ?_⟩
  · rw [← vecMul_vecMul, h'.out, h.out]
  · rw [← Matrix.mul_assoc, h'.con, Matrix.mul_assoc, h.con, Matrix.mul_assoc]

instance : Preorder (RankPresentation C R) where
  le τ τ' := ∃ f g, τ.Morphism τ' f g
  le_refl := RankPresentation.exists_morphism_refl
  le_trans := RankPresentation.exists_morphism_trans

theorem RankPresentation.exists_morphism_top (τ : RankPresentation C R) : ∃ f g, τ.Morphism ⟨fun _ => 1, 0⟩ f g := by
  classical
  refine ⟨diagonal τ.v, 0, fun c' c h => ?_, by simp, ?_, by simp⟩
  · exact (of_not_not fun e => h (diagonal_apply_ne _ e) : c' = c).ge
  · ext c
    simp [vecMul_diagonal]

instance : OrderTop (RankPresentation C R) where
  top := ⟨fun _ => 1, 0⟩
  le_top := RankPresentation.exists_morphism_top

variable (r : OrderedMatrixRank C R) {ι ι' κ κ' μ : Type} [Fintype ι] [Fintype ι'] [Fintype κ] [Fintype κ'] [Fintype μ]

open Classical in
def localPairing (τ : ι → RankPresentation C R) : Matrix (ι × R) (ι × C) ℚ :=
  of fun x y => if x.1 = y.1 then (τ x.1).p x.2 y.2 else 0
def outputMatrix (τ : ι → RankPresentation C R) (t : Matrix κ ι ℚ) : Matrix (κ × R) (ι × C) ℚ :=
  of fun x y => t x.1 y.1 * (τ y.1).v y.2
def base_proof (τ : ι → RankPresentation C R) : ℝ≥0 := r.N Prod.snd Prod.snd (localPairing τ)
def presentationRank (τ : ι → RankPresentation C R) (t : Matrix κ ι ℚ) : ℝ≥0 :=
  r.N (Sum.elim Prod.snd Prod.snd) Prod.snd (fromRows (localPairing τ) (outputMatrix τ t))

theorem base_rank_le_augmented_rank (τ : ι → RankPresentation C R) (t : Matrix κ ι ℚ) : base_proof r τ ≤
    presentationRank r τ t := rank_le_from_rows r _ _ _ _ _

theorem augmented_rank_zero_le_base (τ : ι → RankPresentation C R) : presentationRank r τ (0 : Matrix κ ι ℚ) ≤ base_proof r τ := by
  classical
  refine val_prod_le_add r (fromRows 1 0) 1 ?_ ?_ ?_
  · rintro (k | k) l h
    · obtain rfl : k = l := by simpa [one_apply] using h
      exact le_rfl
    · simp at h
  · intro i j h
    obtain rfl : i = j := by simpa [one_apply] using h
    exact le_rfl
  · rw [Matrix.mul_one, fromRows_mul, Matrix.one_mul, Matrix.zero_mul]
    ext (k | k) l <;> simp [outputMatrix]

theorem augmented_rank_mul_le_right (τ : ι → RankPresentation C R) (s : Matrix μ κ ℚ) (t : Matrix κ ι ℚ) :
    presentationRank r τ (s * t) ≤ presentationRank r τ t := by
  classical
  refine val_prod_le_add r (fromBlocks 1 0 0 (of fun x y => if x.2 = y.2 then s x.1 y.1 else 0)) 1 ?_ ?_ ?_
  · rintro (k | k) (l | l) h
    · obtain rfl : k = l := by simpa [one_apply] using h
      exact le_rfl
    · simp at h
    · simp at h
    · exact (of_not_not fun e => h (by simp [e]) : k.2 = l.2).ge
  · intro i j h
    obtain rfl : i = j := by simpa [one_apply] using h
    exact le_rfl
  · rw [Matrix.mul_one, fromBlocks_mul_fromRows, Matrix.one_mul, Matrix.zero_mul, Matrix.zero_mul, add_zero,
      zero_add]
    congr 1
    ext k l
    simp [outputMatrix, mul_apply, Fintype.sum_prod_type, Finset.sum_mul, mul_assoc]

theorem augmented_rank_mul_add_base_le (σ : κ → RankPresentation C R) (τ : ι → RankPresentation C R) (s : Matrix μ κ ℚ) (t : Matrix κ ι ℚ)
    (h : ∀ k i, t k i ≠ 0 → τ i ≤ σ k) : presentationRank r τ (s * t) + base_proof r σ ≤ base_proof r τ + presentationRank r σ s := by
  classical
  have h' : ∀ k i, ∃ f g, t k i ≠ 0 → (τ i).Morphism (σ k) f g := fun k i => by
    by_cases e : t k i = 0
    · exact ⟨0, 0, fun e' => absurd e e'⟩
    · obtain ⟨f, g, hfg⟩ := h k i e
      exact ⟨f, g, fun _ => hfg⟩
  choose f g hfg using h'
  have hout : outputMatrix σ s * (of fun (x : κ × C) (y : ι × C) => t x.1 y.1 * f x.1 y.1 x.2 y.2) = outputMatrix τ (s * t) := by
    ext ⟨m, b⟩ ⟨i, c⟩
    simp only [outputMatrix, of_apply, mul_apply, Fintype.sum_prod_type, Finset.sum_mul]
    refine Finset.sum_congr rfl fun k _ => ?_
    by_cases e : t k i = 0
    · simp [e]
    · rw [← (hfg k i e).out, vecMul, dotProduct, Finset.mul_sum]
      exact Finset.sum_congr rfl fun _ _ => by ring
  unfold presentationRank base_proof
  rw [← hout]
  refine stacked_rank_le_of_commuting_square r _ _ _ (of fun x y => t x.1 y.1 * g x.1 y.1 x.2 y.2) ?_ ?_ ?_
  · exact fun x y e => (hfg _ _ (left_ne_zero_of_mul e)).col _ _ (right_ne_zero_of_mul e)
  · exact fun x y e => (hfg _ _ (left_ne_zero_of_mul e)).row _ _ (right_ne_zero_of_mul e)
  · ext ⟨k, b⟩ ⟨i, c⟩
    by_cases e : t k i = 0
    · simp [localPairing, mul_apply, Fintype.sum_prod_type, e]
    · have := congrFun (congrFun (hfg k i e).con b) c
      simp only [mul_apply] at this
      simp [localPairing, mul_apply, Fintype.sum_prod_type, mul_left_comm _ (t k i), mul_assoc,
        ← Finset.mul_sum, this]

omit [Preorder C] [Preorder R] [Fintype C] [Fintype R] [Fintype ι] [Fintype ι'] in
theorem constraint_matrix_sum_apply (τ : ι → RankPresentation C R) (τ' : ι' → RankPresentation C R) (x :
    (ι ⊕ ι') × R) (y : (ι ⊕ ι') × C) :
    localPairing (Sum.elim τ τ') x y =
      fromBlocks (localPairing τ) 0 0 (localPairing τ') (Equiv.sumProdDistrib _ _ _ x) (Equiv.sumProdDistrib _ _ _ y) := by
  obtain ⟨k | k, b⟩ := x <;> obtain ⟨i | i, c⟩ := y
  · by_cases h : k = i <;> simp [localPairing, h]
  · simp [localPairing]
  · simp [localPairing]
  · by_cases h : k = i <;> simp [localPairing, h]

theorem base_rank_sum (τ : ι → RankPresentation C R) (τ' : ι' → RankPresentation C R) : base_proof r (Sum.elim τ τ') =
    base_proof r τ + base_proof r τ' := by
  refine Eq.trans ?_ (r.block _ _ _ _ _ _ 0).1
  refine rank_congr_equiv r (Equiv.sumProdDistrib _ _ _) (Equiv.sumProdDistrib _ _ _) ?_ ?_ ?_
  · rintro ⟨k | k, b⟩ <;> rfl
  · rintro ⟨k | k, b⟩ <;> rfl
  · exact constraint_matrix_sum_apply τ τ'

theorem augmented_rank_upper_block_eq (τ : ι → RankPresentation C R) (τ' : ι' → RankPresentation C R) (t :
    Matrix κ ι ℚ) (t' : Matrix κ' ι' ℚ)
    (w : Matrix κ ι' ℚ) : presentationRank r (Sum.elim τ τ') (fromBlocks t w 0 t') =
      r.N (Sum.elim (Sum.elim Prod.snd Prod.snd) (Sum.elim Prod.snd Prod.snd)) (Sum.elim Prod.snd Prod.snd)
        (fromBlocks (fromRows (localPairing τ) (outputMatrix τ t)) (fromRows 0 (outputMatrix τ' w)) 0 (fromRows
            (localPairing τ') (outputMatrix τ' t'))) := by
  refine rank_congr_equiv r (((Equiv.sumProdDistrib _ _ _).sumCongr (Equiv.sumProdDistrib _ _ _)).trans
    (Equiv.sumSumSumComm _ _ _ _)) (Equiv.sumProdDistrib _ _ _) ?_ ?_ ?_
  · rintro (⟨k | k, b⟩ | ⟨k | k, b⟩) <;> rfl
  · rintro ⟨k | k, b⟩ <;> rfl
  · rintro (⟨k | k, b⟩ | ⟨k | k, b⟩) ⟨i | i, c⟩ <;> simp [constraint_matrix_sum_apply, outputMatrix]

theorem augmented_rank_block_bounds (τ : ι → RankPresentation C R) (τ' : ι' → RankPresentation C R) (t :
    Matrix κ ι ℚ) (t' : Matrix κ' ι' ℚ)
    (w : Matrix κ ι' ℚ) : presentationRank r (Sum.elim τ τ') (fromBlocks t 0 0 t') = presentationRank r τ t + presentationRank r τ' t' ∧
      presentationRank r τ t + presentationRank r τ' t' ≤ presentationRank r (Sum.elim τ τ') (fromBlocks t w 0 t') := by
  have h0 : (fromRows 0 (outputMatrix τ' (0 : Matrix κ ι' ℚ)) : Matrix (ι × R ⊕ κ × R) (ι' × C) ℚ) = 0 := by
    ext (k | k) l <;> simp [outputMatrix]
  rw [augmented_rank_upper_block_eq, augmented_rank_upper_block_eq, h0]
  exact r.block _ _ _ _ _ _ _

def residueCount (τ : ι → RankPresentation C R) (t : Matrix κ ι ℚ) : ℝ≥0 := presentationRank r τ t - base_proof r τ

theorem coe_rank_increment (τ : ι → RankPresentation C R) (t : Matrix κ ι ℚ) : (residueCount r τ t : ℝ) =
    presentationRank r τ t - base_proof r τ :=
  NNReal.coe_sub (base_rank_le_augmented_rank r τ t)

theorem rank_increment_zero (τ : ι → RankPresentation C R) : residueCount r τ (0 : Matrix κ ι ℚ) = 0 :=
    tsub_eq_zero_of_le (augmented_rank_zero_le_base r τ)

theorem rank_mul_le_both2 (σ : κ → RankPresentation C R) (τ : ι → RankPresentation C R) (s : Matrix μ κ ℚ) (t : Matrix κ ι ℚ)
    (h : ∀ k i, t k i ≠ 0 → τ i ≤ σ k) : residueCount r τ (s * t) ≤ residueCount r σ s ∧
        residueCount r τ (s * t) ≤ residueCount r τ t := by
  refine ⟨?_, tsub_le_tsub_right (augmented_rank_mul_le_right r τ s t) _⟩
  have := NNReal.coe_le_coe.2 (augmented_rank_mul_add_base_le r σ τ s t h)
  rw [← NNReal.coe_le_coe, coe_rank_increment, coe_rank_increment]
  push_cast at this
  linarith

theorem rank_increment_block_bounds (τ : ι → RankPresentation C R) (τ' : ι' → RankPresentation C R) (t :
    Matrix κ ι ℚ) (t' : Matrix κ' ι' ℚ)
    (w : Matrix κ ι' ℚ) : residueCount r (Sum.elim τ τ') (fromBlocks t 0 0 t') = residueCount r τ t + residueCount r τ' t' ∧
      residueCount r τ t + residueCount r τ' t' ≤ residueCount r (Sum.elim τ τ') (fromBlocks t w 0 t') := by
  obtain ⟨h₁, h₂⟩ := augmented_rank_block_bounds r τ τ' t t' w
  have h₃ := NNReal.coe_le_coe.2 h₂
  rw [← NNReal.coe_inj, ← NNReal.coe_le_coe]
  simp only [NNReal.coe_add, coe_rank_increment, base_rank_sum, h₁] at h₃ ⊢
  constructor <;> linarith

def presentationGradedRank : GradedRankFunction ℚ (RankPresentation C R) where
  rk _ τ t := residueCount r τ t
  rank_zero3 _ τ := rank_increment_zero r τ
  rank_comp _ σ τ s t _ h := rank_mul_le_both2 r σ τ s t h
  rank_add _ _ τ τ' t t' w _ _ _ := rank_increment_block_bounds r τ τ' t t' w

end AuxiliaryTheory.PlanarValuation.OrderedRankRealization
