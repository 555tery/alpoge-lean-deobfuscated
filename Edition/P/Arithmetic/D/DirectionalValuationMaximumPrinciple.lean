/- Reading edition
Transfers valuation bounds between directions and base points, then proves a maximum
principle for functions satisfying edge compatibility and local approximation conditions.
-/

import P.Arithmetic.Q.QuadrilateralProofDependencies
import P.Arithmetic.D.DirectionalOrderBoundsAndRadiusAttainment

noncomputable section
namespace ArithmeticCore.QuadrilateralBound
open Classical ArithmeticCore.ValuationComplexes ArithmeticCore.PadicCubicGrowth ArithmeticCore.DiophantineExamples

variable {K F : Type} [Field K] [Field F] [Algebra K F] {D : Derivation K F F}
theorem valuation_order_zero3 : secondaryOrder (0 : Γ) = 0 := by simp [secondaryOrder]
section
variable (S : DirectionalValuationSystem 2 K F D) (d : S.Dir) {g : F} {Y : Γ}
theorem base_le_of_direction_le (hY : secondaryOrder Y = 0) (h : S.w d g ≤ Y) : S.projectedUnitValuation g ≤ Y := by
  rcases eq_or_ne g 0 with rfl | n
  · simp
  have approxPoint : Y ≠ 0 := fun z => n (by simpa [z] using h)
  rw [le_iff_dim_lt_or_eq_and_order_ge2 (by simpa) approxPoint] at h ⊢
  rw [S.size] at h
  exact h.imp_right fun c => ⟨c.1, by rw [hY, S.real2]⟩
theorem le_base_of_le_direction (hY : secondaryOrder Y = 0) (h : Y ≤ S.w d g) : Y ≤ S.projectedUnitValuation g := by
  rcases eq_or_ne Y 0 with rfl | approxPoint
  · exact zero_le'
  have n : g ≠ 0 := fun z => approxPoint (by simpa [z] using h)
  rw [le_iff_dim_lt_or_eq_and_order_ge2 approxPoint (by simpa)] at h ⊢
  rw [S.size] at h
  exact h.imp_right fun c => ⟨c.1, by rw [hY, S.real2]⟩
theorem direction_lt_of_base_lt (hY : secondaryOrder Y = 0) (h : S.projectedUnitValuation g < Y) : S.w d g < Y :=
    lt_of_not_ge fun z => h.not_ge (le_base_of_le_direction S d hY z)
theorem direction_le_of_base_le_nonneg_order (hY : secondaryOrder Y = 0) (h : S.projectedUnitValuation g ≤ Y)
    (h' : 0 ≤ secondaryOrder (S.w d g)) : S.w d g ≤ Y := by
  rcases h.lt_or_eq with c | rfl
  · exact (direction_lt_of_base_lt S d hY c).le
  rcases eq_or_ne g 0 with rfl | n
  · simp
  exact (le_iff_dim_lt_or_eq_and_order_ge2 (by simpa) (by simpa)).2 (.inr ⟨S.size _ _, by rwa [S.real2]⟩)
theorem valuation_eq_base_of_order_eq_zero (h : secondaryOrder (S.w d g) = 0) : S.w d g = S.projectedUnitValuation g :=
    le_antisymm (le_base_of_le_direction S d h le_rfl) (base_le_of_direction_le S d h le_rfl)
theorem direction_eq_base_on_constants (c : K) : S.w d (algebraMap K F c) = S.projectedUnitValuation (algebraMap K F c) :=
    valuation_eq_base_of_order_eq_zero S d (S.const d c)
theorem valuation_eq_of_base_sub_lt {h : F} (a : S.projectedUnitValuation (h - g) < S.projectedUnitValuation g) : S.w d h = S.w d g :=
  (S.w d).map_eq_of_sub_lt (DirectionalValuationSystem.direction_lt_of_base_lt9 S d a)
theorem order_eq_zero_of_forall_nonneg (h : ∀ d, 0 ≤ secondaryOrder (S.w d g)) : secondaryOrder (S.w d g) = 0 :=
    eq_zero_of_nonneg_of_finsum_nonpos (S.fin g) h (S.sum g).le d
theorem flat (f : S.Dir → F) (hY : secondaryOrder Y = 0) (h1 : ∀ d', S.projectedUnitValuation (f d' - f d) <
    S.projectedUnitValuation (f d)) (h2 : ∀ d', S.w d' (f d') ≤ Y)
    (h3 : S.w d (f d) = Y) (d' : S.Dir) : S.w d' (f d') = Y := by
  have e : S.projectedUnitValuation (f d) = Y := (valuation_eq_base_of_order_eq_zero S d (h3 ▸ hY)).symm.trans h3
  have n : f d ≠ 0 := fun z => by simpa [z] using h1 d
  rw [valuation_eq_of_base_sub_lt S d' (h1 d'), valuation_eq_base_of_order_eq_zero S d'
      (order_eq_zero_of_forall_nonneg S d' fun c => ?_), e]
  have := h2 c
  rw [valuation_eq_of_base_sub_lt S c (h1 c), ← e, le_iff_dim_lt_or_eq_and_order_ge2 (by simpa) (by simpa), S.size, S.real2] at this
  exact (this.resolve_left (lt_irrefl _)).2
theorem base_derivation_approximation : IsApproximateDerivation2 2 S.projectedUnitValuation (S.δ d) where
  add g h := by
    rcases max_choice (S.w d g) (S.w d h) with c | c <;> have := (S.ap d).add g h <;> rw [c, ← map_mul] at this <;>
      refine (DirectionalValuationSystem.base_indicator_le_of_direction_le S d this).trans ?_ <;> rw [map_mul]
    exacts [mul_le_mul' le_rfl (le_max_left _ _), mul_le_mul' le_rfl (le_max_right _ _)]
  mul g h := by simpa only [map_mul] using DirectionalValuationSystem.base_indicator_le_of_direction_le S d (h :=
      (2 : ℕ) * (g * h)) (by simpa only [map_mul] using (S.ap d).mul g h)
  prime := by simpa only [map_mul] using DirectionalValuationSystem.base_indicator_le_of_direction_le S d (h :=
      (2 : ℕ) * (2 : ℕ)) (by simpa only [map_mul] using (S.ap d).prime)
theorem base_quadratic_approximation {q : F → F} (h : QuadraticCorrectionBounds (S.w d) (S.δ d) q) :
    QuadraticCorrectionBounds S.projectedUnitValuation (S.δ d) q where
  bound g := (DirectionalValuationSystem.base_indicator_le_of_direction_le S d ((h.bound g).trans_eq
      (map_pow _ _ _).symm)).trans_eq (map_pow _ _ _)
  add x y := by
    rcases max_choice (S.w d x) (S.w d y) with c | c <;> have := h.add x y <;> rw [c, ← map_pow, ← map_mul] at this <;>
      refine (DirectionalValuationSystem.base_indicator_le_of_direction_le S d this).trans ?_ <;> rw [map_mul, map_pow]
    exacts [mul_le_mul' le_rfl (pow_le_pow_left' (le_max_left _ _) 2),
      mul_le_mul' le_rfl (pow_le_pow_left' (le_max_right _ _) 2)]
  mul x y := by
    have := h.mul x y
    rw [← map_mul, ← map_pow, ← map_mul] at this ⊢
    exact DirectionalValuationSystem.base_indicator_le_of_direction_le S d this
theorem exists_derivation_shift_between_dirs (d' : S.Dir) : ∃ φ, ∀ g, S.projectedUnitValuation (S.δ d' g -
    S.δ d g - φ * D g) ≤ S.projectedUnitValuation 2 * S.projectedUnitValuation g := by
  obtain ⟨φ, h⟩ := S.compat d
  obtain ⟨φ', h'⟩ := S.compat d'
  refine ⟨φ' - φ, fun g => ?_⟩
  have := S.projectedUnitValuation.map_sub_le (h' g) (h g)
  rw [Nat.cast_ofNat] at this
  exact (congrArg S.projectedUnitValuation (by ring)).trans_le this
end
theorem scaled_pow_sub_lt_of_sub_pow_lt (w : Valuation F Γ) {a x y : F} {n : ℕ} (h : w (a * (y - x) ^ n) < w (a * x ^ n)) :
    w (a * y ^ n - a * x ^ n) < w (a * x ^ n) := by
  rw [map_mul, map_mul, map_pow, map_pow] at h
  have a0 : 0 < w a := zero_lt_iff.2 fun z => by simp [z] at h
  have b := lt_of_pow_lt_pow_left₀ n zero_le' (lt_of_mul_lt_mul_left h zero_le')
  have x0 : 0 < w x := zero_le'.trans_lt b
  rw [← mul_sub, map_mul, map_mul]
  refine mul_lt_mul_of_pos_left ?_ a0
  clear h
  induction n with
  | zero => simp
  | succ n ih =>
    rw [show y ^ (n + 1) - x ^ (n + 1) = y * (y ^ n - x ^ n) + x ^ n * (y - x) by ring]
    refine w.map_add_lt ?_ ?_
    · rw [pow_succ', map_mul, map_mul, w.map_eq_of_sub_lt b]; exact mul_lt_mul_of_pos_left ih x0
    · rw [pow_succ, map_mul, map_mul]; exact mul_lt_mul_of_pos_left b (by rw [map_pow]; exact pow_pos x0 n)

variable {B : Set F} {T : (F → F) → (F → F) → Set F} (C : SquareStepGraph D B T)
abbrev VertexDirection : Type := Σ x, (C.S x).Dir
abbrev W (e : VertexDirection C) : Valuation F Γ := (C.S e.1).w e.2
abbrev directionDelta (e : VertexDirection C) : F → F := (C.S e.1).δ e.2
abbrev directionTestSet (e : VertexDirection C) : Set F := T (directionDelta C e) (C.q e.1 e.2)
theorem valuation_eq_along_edge_of_order_eq_zero {e e' : VertexDirection C} (he : C.Edge e e') {g : F} (hg :
    g ∈ directionTestSet C e) (h : secondaryOrder (W C e g) = 0) :
    W C e' g = W C e g := by
  rcases eq_or_ne g 0 with rfl | n
  · simp
  obtain ⟨-, -, l, -, b⟩ := C.edge e e' he
  exact eq_of_dim_eq_of_valuation_order_eq4 (by simpa) (by simpa) (by rw [(b g hg).2.1, h]; simp) (by rw [(b g hg).1, h]; simp)
theorem valuation_le_iff_across_edge {e e' : VertexDirection C} (he : C.Edge e e') {x y : F} (hy : y ≠ 0) (h :
    x / y ∈ directionTestSet C e) :
    W C e x ≤ W C e y ↔ W C e' x ≤ W C e' y := by
  obtain ⟨-, -, _, -, b⟩ := C.edge _ _ he
  have := (b _ h).2.2
  rwa [map_div₀, map_div₀, div_le_one₀ (zero_lt_iff.2 ((Valuation.ne_zero_iff _).2 hy)),
    div_le_one₀ (zero_lt_iff.2 ((Valuation.ne_zero_iff _).2 hy))] at this
theorem base_valuation_algebra_map_eq (c : K) (h : ∀ e, algebraMap K F c ∈ directionTestSet C e) (x y : C.V) :
    (C.S y).projectedUnitValuation (algebraMap K F c) = (C.S x).projectedUnitValuation (algebraMap K F c) :=
  C.forall_of_edge_closed (fun y => (C.S y).projectedUnitValuation (algebraMap K F c) =
      (C.S x).projectedUnitValuation (algebraMap K F c)) (fun e e' he b => by
    rw [← b, ← direction_eq_base_on_constants _ e.2,
        ← direction_eq_base_on_constants _ e'.2]; exact valuation_eq_along_edge_of_order_eq_zero C he (h e)
        ((C.S e.1).const _ _)) rfl y
theorem directional_maximum_dichotomy (f : VertexDirection C → F) {Y : Γ} (approxPoint : Y ≠ 0) (hY : secondaryOrder Y =
    0) (hT : ∀ e, f e = 0 ∨ f e ∈ directionTestSet C e)
    (hE : ∀ e e', C.Edge e e' → f e' = f e)
    (hC : ∀ x d d', Y < (C.S x).projectedUnitValuation (f ⟨x, d⟩) → (C.S x).projectedUnitValuation (f ⟨x,
        d'⟩ - f ⟨x, d⟩) < (C.S x).projectedUnitValuation (f ⟨x, d⟩))
    (hN : ∀ e, (∃ e', C.Edge e e') ∨ 0 ≤ secondaryOrder (W C e (f e))) :
    (∀ e, W C e (f e) ≤ Y) ∨ ∀ e, Y < W C e (f e) ∧ secondaryOrder (W C e (f e)) = 0 := by
  have key : ∀ e : VertexDirection C, f e ≠ 0 → (Y < (C.S e.1).projectedUnitValuation (f e) ↔
      size2 Y < size2 (W C e (f e))) := fun e n => by
    rw [lt_iff_dim_lt_or_eq_and_order_gt approxPoint (by simpa), (C.S e.1).size, hY, (C.S e.1).real2]; simp
  have ev : ∀ e e', C.Edge e e' → W C e (f e) ≠ 0 → W C e' (f e') ≠ 0 ∧ ∃ l : ℝ, 0 < l ∧
      size2 (W C e' (f e')) = size2 (W C e (f e)) - l * secondaryOrder (W C e (f e)) := fun e e' he n => by
    rw [hE e e' he]; exact C.dim_sub_order_of_edge he ((hT e).resolve_left (by simpa using n)) n
  by_cases h : ∃ e : VertexDirection C, Y < (C.S e.1).projectedUnitValuation (f e)
  · obtain ⟨e0, h⟩ := h
    have n0 : f e0 ≠ 0 := fun z => by simp [z] at h
    obtain ⟨Z, -, TraceOrthogonalAndProjectionBounds, hDataZ⟩ := C.max (fun e => W C e (f e)) (fun r =>
        size2 Y < r) (fun _ _ => lt_of_lt_of_le)
      (fun x d n b => by
        have n' : f ⟨x, d⟩ ≠ 0 := by simpa using n
        have c := fun d' => valuation_eq_of_base_sub_lt (C.S x) d' (hC x d d' ((key ⟨x, d⟩ n').2 b))
        refine ⟨fun d' => ⟨(c d').trans_ne (by simpa), ?_⟩, fun z d' => ?_⟩
        · exact (congrArg size2 (c d')).trans (((C.S x).size _ _).trans ((C.S x).size _ _).symm)
        · exact (congrArg secondaryOrder (c d')).trans (order_eq_zero_of_forall_nonneg _ _ fun d'' =>
            (z d'').trans_eq (congrArg secondaryOrder (c d''))))
      ev hN (e0 := e0) (by simpa using n0) ((key e0 n0).1 h)
    refine Or.inr fun e => ⟨?_, (congrArg secondaryOrder (hDataZ e)).trans TraceOrthogonalAndProjectionBounds⟩
    exact (lt_of_not_ge fun z => h.not_ge (base_le_of_direction_le _ _ hY z)).trans_eq ((hDataZ e0).trans (hDataZ e).symm)
  · refine Or.inl fun e => le_of_not_gt fun z => ?_
    have n : W C e (f e) ≠ 0 := (zero_le'.trans_lt z).ne'
    have b : ¬ 0 ≤ secondaryOrder (W C e (f e)) := fun c => z.not_ge (direction_le_of_base_le_nonneg_order _ _ hY
        (le_of_not_gt fun c' => h ⟨e, c'⟩) c)
    obtain ⟨e', he⟩ := (hN e).resolve_right b
    obtain ⟨n', l, relativeMass, hl⟩ := ev e e' he n
    refine h ⟨e', (key e' (by simpa using n')).2 ?_⟩
    have b1 : size2 Y ≤ size2 (W C e (f e)) := ((lt_iff_dim_lt_or_eq_and_order_gt approxPoint n).1 z).elim le_of_lt fun c => c.1.le
    have b2 : ((secondaryOrder (W C e (f e)) : ℤ) : ℝ) < 0 := by exact_mod_cast not_le.1 b
    nlinarith
structure BoundaryPropagation (rowSchedule : C.V → Prop) (A : VertexDirection C → Prop) : Prop where
  edge : ∀ e e', C.Edge e e' → A e → A e'
  inner : ∀ x, ¬ rowSchedule x → ∀ d d', A ⟨x, d⟩ → A ⟨x, d'⟩
  ex : ∃ e : VertexDirection C, rowSchedule e.1
variable {C} {rowSchedule : C.V → Prop} {A : VertexDirection C → Prop} (R : BoundaryPropagation C rowSchedule A) (f : (F →
    F) → F) {Y : Γ} (approxPoint : Y ≠ 0)
  (hY : secondaryOrder Y = 0) (hT : ∀ e, f (directionDelta C e) ∈ directionTestSet C e)
include R hY hT
include approxPoint in
theorem BoundaryPropagation.le (hC : ∀ x, ¬ rowSchedule x → ∀ d d', A ⟨x, d⟩ → Y < (C.S x).projectedUnitValuation (f ((C.S x).δ d)) →
      (C.S x).projectedUnitValuation (f ((C.S x).δ d') - f ((C.S x).δ d)) < (C.S x).projectedUnitValuation (f ((C.S x).δ d)))
    (hB : ∀ e : VertexDirection C, rowSchedule e.1 → A e → (C.S e.1).projectedUnitValuation (f (directionDelta C e)) ≤ Y)
    (hN : ∀ e, A e → (∃ e', C.Edge e e') ∨ 0 ≤ secondaryOrder (W C e (f (directionDelta C e)))) (e : VertexDirection C) (h : A e) :
    W C e (f (directionDelta C e)) ≤ Y := by
  have b : ∀ e : VertexDirection C, rowSchedule e.1 → (C.S e.1).projectedUnitValuation (if A e then f
      (directionDelta C e) else 0) ≤ Y := fun e c => by
    split_ifs with z
    exacts [hB e c z, by simp]
  rcases directional_maximum_dichotomy C (fun e => if A e then f (directionDelta C e) else 0) approxPoint hY
    (fun e => (Classical.em (A e)).elim (fun z => Or.inr (by rw [if_pos z]; exact hT e)) fun z => Or.inl (if_neg z))
    (fun e e' he => if_congr ⟨R.edge _ _ (C.symm _ _ he), R.edge _ _ he⟩ (congrArg f (C.edge _ _ he).1.symm) rfl)
    (fun x d d' c => by
      have nb : ¬ rowSchedule x := fun z => c.not_ge (b ⟨x, d⟩ z)
      have a : A ⟨x, d⟩ := by_contra fun z => by simp [z] at c
      simp only [if_pos a, if_pos (R.inner x nb d d' a)] at c ⊢
      exact hC x nb d d' a c)
    (fun e => (Classical.em (A e)).elim (fun z => by simp only [if_pos z]; exact hN e z) fun z =>
        Or.inr (by simp [z, valuation_order_zero3]))
    with c | c
  · simpa only [if_pos h] using c e
  · obtain ⟨e0, h0⟩ := R.ex
    exact ((c e0).1.not_ge ((valuation_eq_base_of_order_eq_zero _ _ (c e0).2).trans_le (b e0 h0))).elim
theorem BoundaryPropagation.top (hC : ∀ x, ¬ rowSchedule x → ∀ d d', A ⟨x, d⟩ → Y ≤ (C.S x).projectedUnitValuation (f ((C.S x).δ d)) →
      (C.S x).projectedUnitValuation (f ((C.S x).δ d') - f ((C.S x).δ d)) < (C.S x).projectedUnitValuation (f ((C.S x).δ d)))
    (h : ∀ e, A e → W C e (f (directionDelta C e)) ≤ Y) : BoundaryPropagation C rowSchedule fun e => A e ∧
        W C e (f (directionDelta C e)) = Y where
  edge e e' he a := ⟨R.edge _ _ he a.1, (congrArg (fun δ => W C e' (f δ)) (C.edge _ _ he).1.symm).trans
    ((valuation_eq_along_edge_of_order_eq_zero C he (hT e) ((congrArg secondaryOrder a.2).trans hY)).trans a.2)⟩
  inner x nb d d' a := ⟨R.inner x nb d d' a.1, flat (C.S x) d (fun d => f ((C.S x).δ d)) hY
    (fun d' => hC x nb d d' a.1 (le_base_of_le_direction _ d hY a.2.ge)) (fun d' => h ⟨x, d'⟩ (R.inner x nb d d' a.1)) a.2 d'⟩
  ex := R.ex
omit hY hT in
theorem BoundaryPropagation.exists_vertex_satisfying_both {e : VertexDirection C} (h : A e) : ∃ e', rowSchedule e'.1 ∧ A e' := by
  by_contra c
  have nb : ∀ e', A e' → ¬ rowSchedule e'.1 := fun e' a z => c ⟨e', z, a⟩
  obtain ⟨e0, h0⟩ := R.ex
  obtain ⟨d, a⟩ := C.forall_of_edge_closed (fun x => ∃ d, A ⟨x, d⟩) (fun e e' he ⟨d, a⟩ =>
    ⟨e'.2, R.edge _ _ he (R.inner _ (nb _ a) d e.2 a)⟩) (x := e.1) ⟨e.2, h⟩ e0.1
  exact nb _ a h0

end ArithmeticCore.QuadrilateralBound
