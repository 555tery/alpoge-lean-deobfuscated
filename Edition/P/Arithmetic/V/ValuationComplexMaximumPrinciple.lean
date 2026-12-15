/- Reading edition
Proves a maximum principle forcing constant nonzero values of order zero across a
connected valuation complex under local order and edge slope conditions.
-/

import P.Arithmetic.L.LexicographicValuationAndConeProducts

namespace ArithmeticCore.DiophantineExamples
open ArithmeticCore.ValuationComplexes Classical

variable {K F : Type} [Field K] [Field F] [Algebra K F] {D : Derivation K F F}

theorem DirectionalValuationSystem.direction_lt_of_base_lt9 {p : ℕ} (S : DirectionalValuationSystem p K F D)
    (d : S.Dir) {g h : F} (H : S.projectedUnitValuation g < S.projectedUnitValuation h) : S.w d g < S.w d h := by
  have hh : h ≠ 0 := by rintro rfl; simp at H
  rcases eq_or_ne g 0 with rfl | hg
  · simpa [zero_lt_iff] using hh
  rw [lt_iff_dim_lt_or_eq_and_order_gt (by simpa using hg) (by simpa using hh)] at H ⊢
  rw [S.size, S.size]
  exact H.imp_right fun c => absurd c.2 (by rw [S.real2, S.real2]; exact lt_irrefl _)

theorem eq_zero_of_nonneg_of_finsum_nonpos {ι : Type} {f : ι → ℤ} (hf : f.support.Finite) (h0 : ∀ i, 0 ≤ f i) (hs : ∑ᶠ i, f i ≤ 0)
    (i : ι) : f i = 0 :=
  le_antisymm ((single_le_finsum i hf h0).trans hs) (h0 i)

variable {B : Set F} {T : (F → F) → (F → F) → Set F} (C : SquareStepGraph D B T)

theorem SquareStepGraph.forall_of_edge_closed (P : C.V → Prop) (h : ∀ e e', C.Edge e e' → P e.1 → P e'.1) {x : C.V} (hx : P x) (y : C.V) :
    P y := by
  have key : ∀ z, P C.root ↔ P z := fun z => by
    induction C.conn z with
    | refl => rfl
    | tail _ e ih => obtain ⟨d, d', e⟩ := e; exact ih.trans ⟨h _ _ e, h _ _ (C.symm _ _ e)⟩
  exact (key y).1 ((key x).2 hx)

theorem SquareStepGraph.max (val : (Σ x, (C.S x).Dir) → Γ) (b : ℝ → Prop) (hb : ∀ r s, b r → r ≤ s → b s)
    (h1 : ∀ x d, val ⟨x, d⟩ ≠ 0 → b (size2 (val ⟨x, d⟩)) → (∀ d', val ⟨x, d'⟩ ≠ 0 ∧ size2 (val ⟨x, d'⟩) = size2 (val ⟨x, d⟩)) ∧
      ((∀ d', 0 ≤ secondaryOrder (val ⟨x, d'⟩)) → ∀ d', secondaryOrder (val ⟨x, d'⟩) = 0))
    (h2 : ∀ e e', C.Edge e e' → val e ≠ 0 → val e' ≠ 0 ∧ ∃ l : ℝ, 0 < l ∧ size2 (val e') = size2 (val e) - l * secondaryOrder (val e))
    (h3 : ∀ e, (∃ e', C.Edge e e') ∨ 0 ≤ secondaryOrder (val e)) {e0} (n0 : val e0 ≠ 0) (prodB : b (size2 (val e0))) :
    ∃ Y, Y ≠ 0 ∧ secondaryOrder Y = 0 ∧ ∀ e, val e = Y := by
  have := C.finite
  let A : Set C.V := {x | ∃ d, val ⟨x, d⟩ ≠ 0 ∧ b (size2 (val ⟨x, d⟩))}
  let m : C.V → ℝ := fun x => if h : x ∈ A then size2 (val ⟨x, h.choose⟩) else 0
  have hm : ∀ x d, val ⟨x, d⟩ ≠ 0 → b (size2 (val ⟨x, d⟩)) → m x = size2 (val ⟨x, d⟩) := fun x d n c => by
    have h : x ∈ A := ⟨d, n, c⟩
    simp only [m, dif_pos h]
    exact ((h1 x d n c).1 _).2
  obtain ⟨x0, ⟨d0, n1, b1⟩, hx⟩ := Set.exists_max_image A m (Set.toFinite _) ⟨e0.1, e0.2, n0, prodB⟩
  rw [hm x0 d0 n1 b1] at hx
  set M := size2 (val ⟨x0, d0⟩)
  have top : ∀ x, (∃ d, val ⟨x, d⟩ ≠ 0 ∧ size2 (val ⟨x, d⟩) = M) →
      ∀ d, val ⟨x, d⟩ ≠ 0 ∧ size2 (val ⟨x, d⟩) = M ∧ secondaryOrder (val ⟨x, d⟩) = 0 := by
    rintro x ⟨d, n, c⟩
    obtain ⟨p, q⟩ := h1 x d n (c ▸ b1)
    refine fun d' => ⟨(p d').1, (p d').2.trans c, q (fun d' => ?_) d'⟩
    rcases h3 ⟨x, d'⟩ with ⟨e', he⟩ | h
    · obtain ⟨n', l, hl, el⟩ := h2 _ _ he (p d').1
      by_contra hn
      have : (secondaryOrder (val ⟨x, d'⟩) : ℝ) < 0 := by exact_mod_cast not_le.1 hn
      have lt : M < size2 (val e') := by rw [el, (p d').2, c]; nlinarith
      have scaleK := hb _ _ b1 lt.le
      exact absurd (hm e'.1 e'.2 n' scaleK ▸ hx e'.1 ⟨e'.2, n', scaleK⟩) (not_le.2 lt)
    · exact h
  have all := C.forall_of_edge_closed (fun x => ∃ d, val ⟨x, d⟩ ≠ 0 ∧ size2 (val ⟨x, d⟩) = M) (fun e e' he h => by
    obtain ⟨n, c, o⟩ := top _ h e.2
    obtain ⟨n', l, -, el⟩ := h2 _ _ he n
    exact ⟨e'.2, n', by rw [el, show secondaryOrder (val e) = 0 from o, show size2 (val e) = M from c]; simp⟩) ⟨d0, n1, rfl⟩
  have hUnitPoint := (top _ (all x0) d0).2.2
  exact ⟨_, n1, hUnitPoint, fun e => have ⟨n, c, o⟩ := top _ (all e.1) e.2; eq_of_dim_eq_of_valuation_order_eq4 n n1 c
      (o.trans hUnitPoint.symm)⟩

theorem SquareStepGraph.dim_sub_order_of_edge {e e'} (he : C.Edge e e') {g : F} (hg : g ∈ T ((C.S e.1).δ e.2) (C.q e.1 e.2))
    (n : (C.S e.1).w e.2 g ≠ 0) : (C.S e'.1).w e'.2 g ≠ 0 ∧ ∃ l : ℝ, 0 < l ∧
      size2 ((C.S e'.1).w e'.2 g) = size2 ((C.S e.1).w e.2 g) - l * secondaryOrder ((C.S e.1).w e.2 g) :=
  have ⟨_, _, l, hl, h⟩ := C.edge e e' he
  ⟨by simpa using n, l, hl, (h g hg).2.1⟩

theorem NondegenerateSolution.comp_perm {u : Fin 4 → F} (s : NondegenerateSolution D u) (σ : Equiv.Perm (Fin 4)) :
    NondegenerateSolution D (u ∘ σ) where
  eq := (Equiv.sum_comp σ u).trans s.eq
  ne _ := s.ne _
  off _ _ h := s.off _ _ (σ.injective.ne h)
  exists_nondegenerate_index := have ⟨i, j, h⟩ := s.exists_nondegenerate_index; ⟨σ.symm i, σ.symm j, by simpa using h⟩

theorem SquareStepGraph.nonempty_dir {u : Fin 4 → F} (s : NondegenerateSolution D u) (hB : base_proof u ⊆ B)
    (x : C.V) : Nonempty (C.S x).Dir :=
  have ⟨i, j, h⟩ := s.exists_nondegenerate_index
  have ⟨_, d, _⟩ := C.full _ (hB (.inl ⟨i, rfl⟩)) _ (hB (.inl ⟨j, rfl⟩)) h
  C.forall_of_edge_closed (fun x => Nonempty (C.S x).Dir) (fun _ e' _ _ => ⟨e'.2⟩) ⟨d⟩ x

theorem nu_comp_perm_eq (w : Valuation F Γ) (u : Fin 4 → F) (σ : Equiv.Perm (Fin 4)) (E : F) :
    nu2 w (u ∘ σ) E = (w ((∏ i, u i) ^ 2 / u (σ 0)) * w E ^ 7) ^ 7 := by
  unfold nu2
  rw [show ∏ i, (u ∘ σ) i = ∏ i, u i from Equiv.prod_comp σ u, ← map_pow w E, ← map_mul]
  congr 2
  simp only [Function.comp]; ring

end ArithmeticCore.DiophantineExamples
