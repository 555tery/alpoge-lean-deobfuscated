/- Reading edition
Defines a computable increasing staged bound sequence driven by a list, proves its
monotonicity, computability and prefix stability, then combines the component hypotheses
to derive the effective height bound statement.
-/

import P.Arithmetic.A.ArithmeticSearchStatementInterfaces

noncomputable section

namespace ArithmeticCore.SearchHeights2

open MvPolynomial NumberField V.SchemeSetting2 V.Vojta Computable

namespace HeightSearchAssemblyStep

def nextSearchBound (G : ℕ → ℕ) (a t : ℕ) : ℕ := a * a + a + 1 + (G t + t)

def level2 (G : ℕ → ℕ) (L : List ℕ) : ℕ → ℕ
  | 0 => 2
  | k + 1 => nextSearchBound G (level2 G L k) (L.getD k 0)

lemma next_search_bound_lower_bounds (G : ℕ → ℕ) (a t : ℕ) : a ≤ nextSearchBound G a t ∧ a * a + a + 1 ≤ nextSearchBound G a t ∧ G t + t ≤ nextSearchBound G a t := by
  unfold nextSearchBound; generalize a * a = p; generalize G t = q; omega

lemma search_bound_monotone (G : ℕ → ℕ) (L : List ℕ) : Monotone (level2 G L) :=
  monotone_nat_of_le_succ fun _ => (next_search_bound_lower_bounds G _ _).1

lemma getD_le_stage_succ (G : ℕ → ℕ) (L : List ℕ) (k : ℕ) : L.getD k 0 ≤ level2 G L (k + 1) := by
  have := (next_search_bound_lower_bounds G (level2 G L k) (L.getD k 0)).2.2
  simp only [level2]; omega

lemma stages_append_eq_of_le_length (G : ℕ → ℕ) (L M : List ℕ) : ∀ k ≤ L.length, level2 G (L ++ M) k = level2 G L k
  | 0, _ => rfl
  | k + 1, h => by
    simp only [level2]
    rw [stages_append_eq_of_le_length G L M k (by omega), List.getD_eq_getElem?_getD, List.getElem?_append_left (by omega),
      ← List.getD_eq_getElem?_getD]

lemma computable_list_getD {α : Type} [Primcodable α] {f : α → List ℕ} {g : α → ℕ} (hf : Computable f)
    (hg : Computable g) : Computable fun a => (f a).getD (g a) 0 :=
  (option_getD (list_getElem?.comp hf hg) (const 0)).of_eq fun a => by simp [List.getD_eq_getElem?_getD]

lemma computable_nat_add6 : Computable₂ (· + · : ℕ → ℕ → ℕ) := Primrec.nat_add.to_comp

lemma computable_nat_mul6 : Computable₂ (· * · : ℕ → ℕ → ℕ) := Primrec.nat_mul.to_comp

lemma computable_stage_step {G : ℕ → ℕ} (hG : Computable G) : Computable₂ (nextSearchBound G) :=
  computable_nat_add6.comp (computable_nat_add6.comp (computable_nat_add6.comp (computable_nat_mul6.comp fst fst) fst) (const 1))
    (computable_nat_add6.comp (hG.comp snd) snd)

lemma computable_stages {G : ℕ → ℕ} (hG : Computable G) : Computable₂ (level2 G) := by
  refine (nat_rec snd (const 2) (h := fun p q => nextSearchBound G q.2 (p.1.getD q.1 0))
    ((computable_stage_step hG).comp (snd.comp snd) (computable_list_getD (fst.comp fst) (fst.comp snd)))).of_eq fun p => ?_
  obtain ⟨L, k⟩ := p
  induction k with
  | zero => rfl
  | succ k ih => exact congrArg (fun a => nextSearchBound G a (L.getD k 0)) ih

lemma exceptional_mono4 (hB : PolynomialBoundProperties) {s s' : ℕ} {T : List ℕ} {x : ℕ → ℂ} (h : s ≤ s') (hr : IsExceptionalOn s T x) :
    IsExceptionalOn s' T x := by
  obtain ⟨H, h0, hb, hz⟩ := hr
  exact ⟨H, h0, (hB _ Unit s s' H 0).1 h hb, hz⟩

lemma discriminant_height_bound_mono {c c' : ℕ → ℕ} (h : ∀ d, c d ≤ c' d) {N : ℕ} {x : ℕ → ℂ} (hl : HasDiscriminantHeightBound c N x) : HasDiscriminantHeightBound c' N x := by
  intro F _ _ i y hy
  refine (hl F i y hy).trans (mul_le_mul_of_nonneg_right (by exact_mod_cast h _) ?_)
  have h1 : (1 : ℝ) ≤ |(discr F : ℝ)| := by
    rw [← Int.cast_abs]; exact_mod_cast Int.one_le_abs (discr_ne_zero F)
  have := Real.log_nonneg h1
  linarith

lemma exceptional_two_of_length_succ (hB : PolynomialBoundProperties) (N : ℕ) (x : ℕ → ℂ) : AllSubtuplesDependent 2 N (N + 1) x := by
  intro T hT hlt
  obtain ⟨i, j, hij, he⟩ := Fintype.exists_ne_map_eq_of_card_lt
    (fun l : Fin T.length => (⟨T.get l, hlt _ (List.get_mem _ _)⟩ : Fin N)) (by simp [hT])
  have heBound2 : T.get i = T.get j := congrArg Fin.val he
  have hX := (hB (Fin T.length) Unit 1 1 0 0).2.2.1
  refine ⟨X i - X j, sub_ne_zero.mpr ((X_injective (R := ℤ)).ne hij), ?_, ?_⟩
  · rw [sub_eq_add_neg]
    exact (hB (Fin T.length) Unit 1 1 (X i) (-X j)).2.2.2.2.2.1 (hX i) ((hB _ Unit 1 1 (X j) 0).2.2.2.2.1 (hX j))
  · simp only [map_sub, aeval_X, heBound2, sub_self]

lemma exists_uniform_eventual_threshold {γ : Type} (S : List γ) (R : γ → ℕ → Prop) (h : ∀ g ∈ S, ∃ s₀, ∀ s, s₀ ≤ s → R g s) :
    ∃ s₀, ∀ s, s₀ ≤ s → ∀ g ∈ S, R g s := by
  induction S with
  | nil => exact ⟨0, fun _ _ g hg => by simp at hg⟩
  | cons a S ih =>
    obtain ⟨s₁, h₁⟩ := h a (List.mem_cons_self ..)
    obtain ⟨s₂, h₂⟩ := ih fun g hg => h g (List.mem_cons_of_mem _ hg)
    refine ⟨max s₁ s₂, fun s hs g hg => ?_⟩
    rcases List.mem_cons.1 hg with rfl | hg
    · exact h₁ s (le_of_max_le_left hs)
    · exact h₂ s (le_of_max_le_right hs) g hg

end HeightSearchAssemblyStep

open HeightSearchAssemblyStep in
theorem search_height_bound_assembly : HeightSearchAssemblyStep := by
  rintro ⟨G, hGAux, hGAux2, hG⟩ hB hE ⟨l, hl, hsep⟩ hAL ⟨weightAt, hPp, hHas2⟩
  obtain ⟨exists_bounded_related_representative, hEnum2, hBases⟩ := hE.enumeration (β := ℕ)
  have hsub : Computable₂ (· - · : ℕ → ℕ → ℕ) := Primrec.nat_sub.to_comp
  have hComp2 := computable_stages hGAux
  refine ⟨fun s d => d * G (s + d) + d * (s * (s + 1)), ?_, fun z => ∃ L : List ℕ,
    z.1.1 + level2 G L z.1.1 ≤ z.2 ∧ ∀ k < z.1.1, ∀ T ∈ exists_bounded_related_representative (List.range z.1.1, z.1.1 - k),
      ∀ Q ∈ l ((z.1.1, z.1.1 - k), level2 G L k), weightAt (((z.1.1, z.1.2), T, Q), L.getD k 0), ?_, ?_⟩
  · exact computable_nat_add6.comp (computable_nat_mul6.comp snd (hGAux.comp (computable_nat_add6.comp fst snd)))
      (computable_nat_mul6.comp snd (computable_nat_mul6.comp fst (computable_nat_add6.comp fst (const 1))))
  · have h5 := hE.comp hPp (f := fun y : ((((((ℕ × List SearchProcedure2) × ℕ) × List ℕ) × ℕ) × List ℕ) × List SearchProcedure2) =>
        (((y.1.1.1.1.1.1, y.1.1.1.1.1.2), y.1.2, y.2), y.1.1.1.2.getD y.1.1.2 0))
      (pair (pair (pair (fst.comp (fst.comp (fst.comp (fst.comp (fst.comp fst)))))
        (snd.comp (fst.comp (fst.comp (fst.comp (fst.comp fst))))))
        (pair (snd.comp fst) snd)) (computable_list_getD (snd.comp (fst.comp (fst.comp fst))) (snd.comp (fst.comp fst))))
    have h4 := hE.all h5 (l := fun u : ((((ℕ × List SearchProcedure2) × ℕ) × List ℕ) × ℕ) × List ℕ =>
        l ((u.1.1.1.1.1, u.1.1.1.1.1 - u.1.2), level2 G u.1.1.2 u.1.2))
      (hl.comp (pair (pair (fst.comp (fst.comp (fst.comp (fst.comp fst))))
        (hsub.comp (fst.comp (fst.comp (fst.comp (fst.comp fst)))) (snd.comp fst)))
        (hComp2.comp (snd.comp (fst.comp fst)) (snd.comp fst))))
    have h3 := hE.all h4 (l := fun v : (((ℕ × List SearchProcedure2) × ℕ) × List ℕ) × ℕ =>
        exists_bounded_related_representative (List.range v.1.1.1.1, v.1.1.1.1 - v.2))
      (hEnum2.comp (pair (Primrec.list_range.to_comp.comp (fst.comp (fst.comp (fst.comp fst))))
        (hsub.comp (fst.comp (fst.comp (fst.comp fst))) snd)))
    have h2 := hE.boundedSearch h3 (n := fun w : ((ℕ × List SearchProcedure2) × ℕ) × List ℕ => w.1.1.1) (fst.comp (fst.comp fst))
    obtain ⟨_, hle⟩ := Primrec.nat_le
    have hA : Computable fun w : ((ℕ × List SearchProcedure2) × ℕ) × List ℕ => w.1.1.1 + level2 G w.2 w.1.1.1 :=
      computable_nat_add6.comp (fst.comp (fst.comp fst)) (hComp2.comp snd (fst.comp (fst.comp fst)))
    have hDecomp : Computable fun w : ((ℕ × List SearchProcedure2) × ℕ) × List ℕ => decide (w.1.1.1 + level2 G w.2 w.1.1.1 ≤ w.1.2) :=
      (hle.to_comp.comp (hA.pair (snd.comp fst))).of_eq fun _ => decide_eq_decide.2 Iff.rfl
    have h1 := hE.and (ComputablePred.to_re (p := fun w : ((ℕ × List SearchProcedure2) × ℕ) × List ℕ =>
        w.1.1.1 + level2 G w.2 w.1.1.1 ≤ w.1.2) ⟨inferInstance, hDecomp⟩) h2
    exact hE.ex h1
  intro N E
  constructor
  · rintro s ⟨L, hBounded3, hGood⟩ x hx
    dsimp only at hBounded3 hGood
    by_contra hLow4
    have hDegreeLe9 : ∀ k ≤ N, level2 G L k ≤ s := fun k hk => (search_bound_monotone G L hk).trans (by omega)
    have key : ∀ k ≤ N, AllSubtuplesDependent (level2 G L k) N (N - k + 1) x := by
      intro k
      induction k with
      | zero => intro _; simpa [level2] using exceptional_two_of_length_succ hB N x
      | succ k ih =>
        intro hk T hT hTAux
        have hT2 : T.length = N - k := by omega
        have hOneLe := ih (by omega)
        rw [show N - k + 1 = T.length + 1 by omega] at hOneLe
        have hStep17 := next_search_bound_lower_bounds G (level2 G L k) (L.getD k 0)
        rcases hsep _ N T x hTAux hOneLe with hr | ⟨hnd, Q, hQ, hroots⟩
        · exact exceptional_mono4 hB hStep17.2.1 hr
        · rw [hT2] at hQ
          have hp := hGood k (by omega) T ((hBases _ _ _).2 ⟨hT2, fun i hi => List.mem_range.2 (hTAux i hi)⟩) Q hQ
          rcases (hHas2 N E T Q hTAux).1 _ hp G hG hnd x hx hroots with hr | hl'
          · exact exceptional_mono4 hB hStep17.2.2 hr
          · refine absurd (discriminant_height_bound_mono (fun d => ?_) hl') hLow4
            have ht : L.getD k 0 ≤ s := (getD_le_stage_succ G L k).trans (hDegreeLe9 _ hk)
            exact Nat.le_add_right_of_le (Nat.mul_le_mul_left d (hGAux2 (by omega)))
    have haLe4 := hAL _ N x (by simpa using key N le_rfl)
    refine hLow4 (discriminant_height_bound_mono (fun d => ?_) haLe4)
    have h1 := hDegreeLe9 N le_rfl
    exact Nat.le_add_left_of_le (Nat.mul_le_mul_left d (Nat.mul_le_mul (by omega) (by omega)))
  · intro hgen
    have build : ∀ m ≤ N, ∃ L : List ℕ, L.length = m ∧ ∀ k < m, ∀ T ∈ exists_bounded_related_representative (List.range N, N - k),
        ∀ Q ∈ l ((N, N - k), level2 G L k), weightAt (((N, E), T, Q), L.getD k 0) := by
      intro m
      induction m with
      | zero => exact fun _ => ⟨[], rfl, fun k hk => absurd hk (Nat.not_lt_zero _)⟩
      | succ m ih =>
        intro hm
        obtain ⟨L, hLen, hL⟩ := ih (by omega)
        obtain ⟨t, ht⟩ := exists_uniform_eventual_threshold (exists_bounded_related_representative (List.range N, N - m))
          (fun T s => ∀ Q ∈ l ((N, N - m), level2 G L m), weightAt (((N, E), T, Q), s)) fun T hT =>
            exists_uniform_eventual_threshold _ (fun Q s => weightAt (((N, E), T, Q), s)) fun Q _ =>
              (hHas2 N E T Q fun i hi => List.mem_range.1 (((hBases _ _ _).1 hT).2 i hi)).2
                (List.ne_nil_of_length_pos (by rw [((hBases _ _ _).1 hT).1]; omega)) hgen
        refine ⟨L ++ [t], by simp [hLen], fun k hk => ?_⟩
        rw [stages_append_eq_of_le_length G L [t] k (by omega)]
        rcases Nat.lt_succ_iff_lt_or_eq.1 hk with hk | hk
        · rw [List.getD_eq_getElem?_getD, List.getElem?_append_left (by omega), ← List.getD_eq_getElem?_getD]
          exact hL k hk
        · subst hk
          have : (L ++ [t]).getD k 0 = t := by rw [← hLen]; simp
          rw [this]; exact ht t le_rfl
    obtain ⟨L, -, hL⟩ := build N le_rfl
    exact ⟨N + level2 G L N, L, le_rfl, hL⟩

end ArithmeticCore.SearchHeights2
