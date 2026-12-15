/- Reading edition
Combines weight bounds for products and denominator lifts with preservation of chart
vanishing under products and powers to derive a conditional lifting result.
-/

module
public import P.Vojta.I.IndependentSectionsFromPeriodBounds

@[expose] public section

noncomputable section
namespace ArithmeticCore.V.QuotientClosure
open AuxiliaryTheory AuxiliaryTheory.CoordinateModels.WittPolynomials MvPolynomial ArithmeticCore.UniformSelection.SplitGadget

namespace WeightedChartLifting
variable {p : ℕ} [Fact p.Prime] {K : Type} [Field K] {n : ℕ}

theorem mem_weight_at_most_of_le15 {ι : Type} {ω : ι → ℝ} {x y : ℝ} {A : JetCoeffIndex K n ι} (h : A ∈ weightAtMost p _ K ω x) (hxy : x ≤ y) :
    A ∈ weightAtMost p _ K ω y := mem_weightAtMost_iff.2 fun a ha => (mem_weightAtMost_iff.1 h a ha).trans hxy

theorem prod_mem_weight_at_most_sum8 {ι α : Type} {ω : ι → ℝ} (s : Finset α) (A : α → JetCoeffIndex K n ι) (d : α → ℝ)
    (h : ∀ i ∈ s, A i ∈ weightAtMost p _ K ω (d i)) : ∏ i ∈ s, A i ∈ weightAtMost p _ K ω (∑ i ∈ s, d i) := by
  classical
  induction s using Finset.induction_on with
  | empty => simpa using pow_mem_weight_le (Submodule.zero_mem (weightAtMost p (fun _ : ι => n) K ω 0)) 0
  | insert a s ha ih =>
    rw [Finset.prod_insert ha, Finset.sum_insert ha]
    exact mul_mem_weightAtMost (h a (Finset.mem_insert_self _ _)) (ih fun b hb => h b (Finset.mem_insert_of_mem hb))

theorem prod_mem_weight_at_most_card_mul2 {ι : Type} {ω : ι → ℝ} {a : ℕ} {γ : ℝ} (A : Fin a → JetCoeffIndex K n ι)
    (h : ∀ j, A j ∈ weightAtMost p _ K ω γ) : ∏ j, A j ∈ weightAtMost p _ K ω (a * γ) := by
  have := prod_mem_weight_at_most_sum8 Finset.univ A (fun _ => γ) fun j _ => h j
  rwa [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul] at this

theorem mul_mem_submodule_mul_weight_at_most6 {ι : Type} {M : Submodule K (JetCoeffIndex K n ι)} {c c' : ℝ} {x y : JetCoeffIndex K n ι}
    (hx : x ∈ M * weightAtMost p _ K 1 c) (hy : y ∈ weightAtMost p _ K 1 c') : x * y ∈ M * weightAtMost p _ K 1 (c + c') := by
  induction hx using Submodule.mul_induction_on' with
  | mem_mul_mem m hm d hd =>
    rw [mul_assoc]
    exact Submodule.mul_mem_mul hm (mul_mem_weightAtMost hd hy)
  | add x _ z _ hx hz =>
    rw [add_mul]
    exact add_mem hx hz

theorem relation_space_mul_weight_at_most_mono {ι κ : Type} (r : CoordinateFamily p κ (JetCoeffIndex K n ι)) {b k : ℕ} {c c' : ℝ} (hb : b ≤ k) (hc : c ≤ c') :
    relationSpace p K n b r * weightAtMost p _ K 1 c ≤ relationSpace p K n k r * weightAtMost p _ K 1 c' :=
  mul_le_mul' (Submodule.map_mono (inf_le_inf_left _ fun _ h => mem_weight_at_most_of_le15 h (by exact_mod_cast hb)))
    fun _ h => mem_weight_at_most_of_le15 h hc

def coordinate8 {ι : Type} (l : ι) (j : ℕ) (h : j < n) : CoordIndex fun _ : ι => n := ⟨(l, j), h⟩

def coordVar (p : ℕ) [Fact p.Prime] (K : Type) [Field K] (n : ℕ) {ι : Type} (l : ι) : JetCoeffIndex K n ι :=
  (wittVariables p (fun _ : ι => n) K l).coeff 0 ^ p ^ (n - 1)

def frobeniusConstantCoeff (p : ℕ) [Fact p.Prime] (n : ℕ) (S : Type) [CommRing S] [CharP S p] : WittVector p S →+* S :=
  (iterateFrobenius S p (n - 1)).comp WittVector.constantCoeff

theorem frobeniusConstantCoeff_apply {S : Type} [CommRing S] [CharP S p] (y : WittVector p S) :
    frobeniusConstantCoeff p n S y = y.coeff 0 ^ p ^ (n - 1) := rfl

theorem coord_var_mem_weight_at_most_one {ι : Type} (hn : 0 < n) (l : ι) : coordVar p K n l ∈ weightAtMost p _ K 1 1 := by
  have hp : (p : ℝ) ≠ 0 := Nat.cast_ne_zero.2 (Fact.out : p.Prime).ne_zero
  have hu : (wittVariables p (fun _ : ι => n) K l).coeff 0 = (X (coordinate8 l 0 hn) : JetCoeffIndex K n ι) := dif_pos hn
  rw [coordVar, hu, X_pow_eq_monomial]
  refine mem_weightAtMost_iff.2 fun a ha => ?_
  rw [Finset.mem_singleton.1 (support_monomial_subset ha), indexWeight, Finsupp.weight_apply, Finsupp.sum_single_index (by simp)]
  obtain ⟨m, rfl⟩ := Nat.exists_eq_succ_of_ne_zero hn.ne'
  simp only [coordWeight, coordinate8, Pi.one_apply, nsmul_eq_mul, Nat.succ_sub_one]
  push_cast
  rw [pow_succ (p : ℝ) m]
  field_simp
  simp

omit [Fact p.Prime] in
theorem pull_inl_witt_variables_coeff {α β : Type} (a : α) (j : ℕ) :
    pull p K n (Sum.inl : α → α ⊕ β) ((wittVariables p (fun _ : α => n) K a).coeff j) =
      (wittVariables p (fun _ : α ⊕ β => n) K (.inl a)).coeff j := by
  by_cases h : j < n
  · have e : (wittVariables p (fun _ : α => n) K a).coeff j = X (coordinate8 a j h) := dif_pos h
    rw [e, pull, ev, aeval_X]
    rfl
  · have e : (wittVariables p (fun _ : α => n) K a).coeff j = 0 := dif_neg h
    have e' : (wittVariables p (fun _ : α ⊕ β => n) K (.inl a)).coeff j = 0 := dif_neg h
    rw [e, e', map_zero]

theorem jet_relation_prod_sub_pow_mul_prod {α β : Type} {den : MvPolynomial α (WittVector p K)} {num : β → MvPolynomial α (WittVector p K)}
    {a : ℕ} (P R : Fin a → JetCoeffIndex K n (α ⊕ β)) (g : JetCoeffIndex K n (α ⊕ β))
    (h : ∀ j, VanishesOnGraph p K n den num (P j - g * R j)) :
    VanishesOnGraph p K n den num (∏ j, P j - g ^ a * ∏ j, R j) := by
  intro S _ _ x h0 hrel
  have hj : ∀ j ∈ Finset.univ, ev K _ x (P j) = ev K _ x g * ev K _ x (R j) := fun j _ => by
    have := h j S x h0 hrel
    rwa [map_sub, map_mul, sub_eq_zero] at this
  rw [map_sub, map_mul, map_pow, map_prod, map_prod, Finset.prod_congr rfl hj, Finset.prod_mul_distrib, Fin.prod_const,
    sub_self]

theorem jet_relation_pow_sub_pow {α β : Type} {den : MvPolynomial α (WittVector p K)} {num : β → MvPolynomial α (WittVector p K)}
    {Y Z : JetCoeffIndex K n (α ⊕ β)} (a : ℕ) (h : VanishesOnGraph p K n den num (Y - Z)) :
    VanishesOnGraph p K n den num (Y ^ a - Z ^ a) := by
  intro S _ _ x h0 hrel
  have := h S x h0 hrel
  rw [map_sub, sub_eq_zero] at this
  rw [map_sub, map_pow, map_pow, this, sub_self]

theorem left_variable_frobenius_power_eq_pull {α β : Type} (u : α) :
    leftVariableFrobeniusPower p K n (β := β) u = pull p K n Sum.inl (coordVar p K n u) := by
  rw [coordVar, map_pow, pull_inl_witt_variables_coeff]
  rfl

theorem denominator_frobenius_power_eq_pull {α β : Type} (den : MvPolynomial α (WittVector p K)) :
    denominatorFrobeniusPower p K n (β := β) den =
      pull p K n Sum.inl ((evalWittPolynomial p K (wittVariables p (fun _ : α => n) K) den).coeff 0 ^ p ^ (n - 1)) := by
  rw [map_pow, denominatorFrobeniusPower]
  congr 1
  have hMapComp : (WittVector.map (pull p K n (Sum.inl : α → α ⊕ β)).toRingHom).comp
      (evalWittPolynomial p K (wittVariables p (fun _ : α => n) K)) = evalWittPolynomial p K fun a => wittVariables p (fun _ : α ⊕ β => n) K (.inl a) := by
    rw [evalWittPolynomial, comp_eval₂Hom, evalWittPolynomial]
    congr 1
    · ext c j
      simp [WittVector.map_coeff]
    · funext a
      refine WittVector.ext fun j => ?_
      rw [WittVector.map_coeff]
      exact pull_inl_witt_variables_coeff a j
  rw [← hMapComp, RingHom.comp_apply, WittVector.map_coeff]
  rfl

variable [CharP K p]

theorem denominator_frobenius_power_weight_bound {α β : Type} (hn : 0 < n) {den : MvPolynomial α (WittVector p K)} {N : ℕ}
    (hden : den.totalDegree ≤ N) : denominatorFrobeniusPower p K n (β := β) den ∈ weightAtMost p (fun _ : α ⊕ β => n) K 1 N := by
  have key : denominatorFrobeniusPower p K n (β := β) den =
      ((frobeniusConstantCoeff p n (JetCoeffIndex K n (α ⊕ β))).comp (evalWittPolynomial p K fun a => wittVariables p (fun _ : α ⊕ β => n) K (.inl a))) den := rfl
  rw [key, evalWittPolynomial, comp_eval₂Hom, coe_eval₂Hom, eval₂_eq]
  refine Submodule.sum_mem _ fun m hm => ?_
  have hc : ((frobeniusConstantCoeff p n (JetCoeffIndex K n (α ⊕ β))).comp (WittVector.map (algebraMap K (JetCoeffIndex K n (α ⊕ β))))) (den.coeff m) =
      algebraMap K (JetCoeffIndex K n (α ⊕ β)) ((den.coeff m).coeff 0 ^ p ^ (n - 1)) := by
    rw [RingHom.comp_apply, frobeniusConstantCoeff_apply, WittVector.map_coeff, map_pow]
  rw [hc, ← Algebra.smul_def]
  refine Submodule.smul_mem _ _ (mem_weight_at_most_of_le15 (prod_mem_weight_at_most_sum8 _ _ (fun i => (m i : ℝ) * 1)
    fun i _ => pow_mem_weight_le (coord_var_mem_weight_at_most_one (K := K) hn (Sum.inl i : α ⊕ β)) _) ?_)
  have := (le_totalDegree hm).trans hden
  simp only [mul_one]
  exact_mod_cast this

end WeightedChartLifting

open WeightedChartLifting in
theorem lifting_of_chart_regularity : weightedCopyAmplificationReduction := by
  intro base n N hn
  refine ⟨(n * N + N + 1) * 1, fun k κ a => ?_⟩
  obtain ⟨b, hb⟩ : ∃ b : ℕ, b = a * (N + κ + 2 * k + 1) + 1 := ⟨_, rfl⟩
  have hb1 : 1 ≤ b := by omega
  have hab : ∀ x : ℕ, x ≤ N + κ + 2 * k + 1 → a * x ≤ b := fun x hx =>
    hb ▸ (Nat.mul_le_mul_left a hx).trans (Nat.le_succ _)
  refine ⟨n * (b - 1) + n + a, b + n * N * b + (a + n) * N + a * k + (n * N + N + 1) * 1, ?_⟩
  intro p _ K α β σ _ _ _ _ den num e u τ γ t₀ hden hnum hFrob hτ hFrameCond
  classical
  obtain ⟨m, P, R, A, h, hPR, hARel, hhom, hY⟩ := hFrameCond
  obtain ⟨hRegular, -, -, hIterRegular, -⟩ := base p K n
  obtain ⟨T, hTAdd, hFirst, hHomogeneous, hTSpec⟩ := hRegular α β den num N 1 hn one_pos hden hnum hFrob
  set k' : ℕ := b + n * N * b + (a + n) * N + a * k + (n * N + N + 1) * 1 with hk'
  set D := denominatorFrobeniusPower p K n (β := β) den with hDDef
  set H : JetCoeffIndex K n (α ⊕ β) := wittFrobeniusSubstitution p _ K (rename (fun s => Sum.inl (e s)) h) with hHDef
  set jetCoeff : JetCoeffIndex K n (α ⊕ β) := leftVariableFrobeniusPower p K n (β := β) u with hxb
  have ht₀ : 0 ≤ t₀ := (hτ (.inl u)).1.trans (hτ (.inl u)).2
  have hUnitBounds : ∀ l : α ⊕ β, 0 ≤ (1 : α ⊕ β → ℝ) l ∧ (1 : α ⊕ β → ℝ) l ≤ 1 := fun _ => ⟨zero_le_one, le_rfl⟩
  have hD : D ∈ weightAtMost p (fun _ : α ⊕ β => n) K 1 N := denominator_frobenius_power_weight_bound hn hden
  have hH : H ∈ weightAtMost p (fun _ : α ⊕ β => n) K 1 κ := by
    have h1 := homogeneous_lift_exactWeight (p := p) (K := K) (dep := fun _ : α ⊕ β => n) (fun _ => hn) (hhom.rename_isHomogeneous
      (f := fun s => (Sum.inl (e s) : α ⊕ β)))
    exact mem_weightAtMost_iff.2 fun c hc => le_of_eq (mem_exactWeight_iff.1 h1 c hc)
  have hLeftCoordWeight : jetCoeff ∈ weightAtMost p (fun _ : α ⊕ β => n) K 1 1 := coord_var_mem_weight_at_most_one hn (Sum.inl u : α ⊕ β)
  have hWeightMap : ∀ x : JetCoeffIndex K n α, x ∈ weightAtMost p _ K 1 (a * k) →
      pull p K n Sum.inl x ∈ weightAtMost p (fun _ : α ⊕ β => n) K 1 (a * k) :=
    fun x hx => (hIterRegular Sum.inl Sum.inl_injective).1 1 _ x hx
  have hTWeight : ∀ x : JetCoeffIndex K n (α ⊕ β), x ∈ weightAtMost p _ K 1 (a * k) → T x ∈ weightAtMost p _ K 1 k' := fun x hx =>
    mem_weight_at_most_of_le15 (hHomogeneous 1 1 _ x zero_le_one hUnitBounds hx) (by
      have h1 : a * k + (n * N + N + 1) * 1 ≤ k' := by rw [hk']; omega
      have h2 := (Nat.cast_le (α := ℝ)).2 h1
      push_cast at h2 ⊢
      linarith)
  let 𝒳 : Submodule K (JetCoeffIndex K n (α ⊕ β)) := Submodule.span K (Set.range fun f : Fin a → Fin m => T (∏ j, P (f j)))
  have hgen : ∀ f : Fin a → Fin m, T (∏ j, P (f j)) ∈ 𝒳 := fun f => Submodule.subset_span ⟨f, rfl⟩
  have hRelEq : ∀ c : ℕ, squareThickening p K n ((1 : ℕ) : ℝ) c (rel p K n den num) = relationSpace p K n c (rel p K n den num) :=
    fun c => by simp only [squareThickening, relationSpace, Nat.cast_one]
  refine ⟨𝒳, ?_, ?_, ?_, h, hARel, hhom, ?_⟩
  · refine Submodule.span_le.2 ?_
    rintro _ ⟨f, rfl⟩
    exact hTWeight _ (prod_mem_weight_at_most_card_mul2 _ fun j => (hPR (f j)).2.1)
  · refine Submodule.span_le.2 ?_
    rintro _ ⟨f, rfl⟩
    exact hHomogeneous τ t₀ _ _ ht₀ hτ (prod_mem_weight_at_most_card_mul2 _ fun j => (hPR (f j)).1)
  · have gen : ∀ f : Fin a → Fin m, ∃ B ∈ weightAtMost p (fun _ : α ⊕ β => n) K 1 k',
        D ^ (n * (b - 1) + n + a) * (T (∏ j, P (f j)) - jetCoeff ^ a * B) ∈
          relationSpace p K n k' (rel p K n den num) * weightAtMost p _ K 1 k' := by
      intro f
      refine ⟨T (∏ j, R (f j)), hTWeight _ (prod_mem_weight_at_most_card_mul2 _ fun j => (hPR (f j)).2.2.1), ?_⟩
      have hDiffMem12 := jet_relation_prod_sub_pow_mul_prod (den := den) (num := num) (fun j => P (f j)) (fun j => R (f j)) jetCoeff
        fun j => (hPR (f j)).2.2.2.2
      have hIndexWeightEq : ∏ j, P (f j) - jetCoeff ^ a * ∏ j, R (f j) ∈ weightAtMost p (fun _ : α ⊕ β => n) K 1 b := by
        refine sub_mem (mem_weight_at_most_of_le15 (prod_mem_weight_at_most_card_mul2 _ fun j => (hPR (f j)).2.1) ?_)
          (mem_weight_at_most_of_le15 (mul_mem_weightAtMost (pow_mem_weight_le hLeftCoordWeight a) (prod_mem_weight_at_most_card_mul2 _ fun j => (hPR (f j)).2.2.1)) ?_)
        · exact_mod_cast hab k (by omega)
        · have := hab (1 + k) (by omega)
          have h' : ((a * (1 + k) : ℕ) : ℝ) ≤ (b : ℝ) := by exact_mod_cast this
          push_cast at h' ⊢
          linarith [h']
      have hT := hTSpec b _ hb1 hIndexWeightEq hDiffMem12
      rw [hRelEq] at hT
      have hTSub : T (∏ j, P (f j) - jetCoeff ^ a * ∏ j, R (f j)) = T (∏ j, P (f j)) - jetCoeff ^ a * T (∏ j, R (f j)) := by
        rw [map_sub, hxb, left_variable_frobenius_power_eq_pull, ← map_pow, hTAdd]
      rw [hTSub] at hT
      have hmul := mul_mem_submodule_mul_weight_at_most6 hT (pow_mem_weight_le hD (n + a))
      have heq : D ^ (n * (b - 1)) * (T (∏ j, P (f j)) - jetCoeff ^ a * T (∏ j, R (f j))) * D ^ (n + a) =
          D ^ (n * (b - 1) + n + a) * (T (∏ j, P (f j)) - jetCoeff ^ a * T (∏ j, R (f j))) := by ring
      rw [heq] at hmul
      refine relation_space_mul_weight_at_most_mono _ (by rw [hk']; omega) ?_ hmul
      have h1 : b + n * N * b + (a + n) * N ≤ k' := by rw [hk']; omega
      have h2 := (Nat.cast_le (α := ℝ)).2 h1
      push_cast at h2 ⊢
      linarith
    intro Q hQ
    induction hQ using Submodule.span_induction with
    | mem x hx =>
      obtain ⟨f, rfl⟩ := hx
      exact gen f
    | zero => exact ⟨0, zero_mem _, by simp⟩
    | add x y _ _ hx hy =>
      obtain ⟨B₁, hB₁, h₁⟩ := hx
      obtain ⟨B₂, hB₂, h₂⟩ := hy
      refine ⟨B₁ + B₂, add_mem hB₁ hB₂, ?_⟩
      have e : D ^ (n * (b - 1) + n + a) * (x + y - jetCoeff ^ a * (B₁ + B₂)) =
          D ^ (n * (b - 1) + n + a) * (x - jetCoeff ^ a * B₁) + D ^ (n * (b - 1) + n + a) * (y - jetCoeff ^ a * B₂) := by ring
      rw [e]
      exact add_mem h₁ h₂
    | smul c x _ hx =>
      obtain ⟨B, hB, h₁⟩ := hx
      refine ⟨c • B, Submodule.smul_mem _ c hB, ?_⟩
      have e : D ^ (n * (b - 1) + n + a) * (c • x - jetCoeff ^ a * (c • B)) =
          c • (D ^ (n * (b - 1) + n + a) * (x - jetCoeff ^ a * B)) := by
        simp only [Algebra.smul_def]
        ring
      rw [e]
      exact Submodule.smul_mem _ c h₁
  · set Y : JetCoeffIndex K n (α ⊕ β) := ∑ i, pull p K n Sum.inl (A i) * P i with hYDef
    have hYPow : Y ^ a = ∑ f : Fin a → Fin m, pull p K n Sum.inl (∏ j, A (f j)) * ∏ j, P (f j) := by
      rw [hYDef, ← Fin.prod_const, Finset.prod_univ_sum (fun _ => Finset.univ)
        (fun _ i => pull p K n Sum.inl (A i) * P i), Fintype.piFinset_univ]
      refine Finset.sum_congr rfl fun f _ => ?_
      rw [Finset.prod_mul_distrib, map_prod]
    have hDiffMem12 : VanishesOnGraph p K n den num ((D * H) ^ a - Y ^ a) := jet_relation_pow_sub_pow a hY
    have hYWeight : Y ∈ weightAtMost p (fun _ : α ⊕ β => n) K 1 (k + k) :=
      Submodule.sum_mem _ fun i _ => mul_mem_weightAtMost ((hIterRegular Sum.inl Sum.inl_injective).1 1 _ _ (hPR i).2.2.2.1) (hPR i).2.1
    have hIndexWeightEq : (D * H) ^ a - Y ^ a ∈ weightAtMost p (fun _ : α ⊕ β => n) K 1 b := by
      refine sub_mem (mem_weight_at_most_of_le15 (pow_mem_weight_le (mul_mem_weightAtMost hD hH) a) ?_) (mem_weight_at_most_of_le15 (pow_mem_weight_le hYWeight a) ?_)
      · exact_mod_cast hab (N + κ) (by omega)
      · exact_mod_cast hab (k + k) (by omega)
    have hT := hTSpec b _ hb1 hIndexWeightEq hDiffMem12
    rw [hRelEq] at hT
    have hDHPow : (D * H) ^ a = pull p K n Sum.inl
        (((evalWittPolynomial p K (wittVariables p (fun _ : α => n) K) den).coeff 0 ^ p ^ (n - 1) * wittFrobeniusSubstitution p _ K (rename e h)) ^ a) := by
      rw [map_pow, map_mul, (hIterRegular Sum.inl Sum.inl_injective).2.2.2.1, rename_rename, ← denominator_frobenius_power_eq_pull]
      rfl
    have hTProdPow : T ((D * H) ^ a) = (D * H) ^ a * D ^ (n * 1) := by
      conv_lhs => rw [← mul_one ((D * H) ^ a), hDHPow, hTAdd, hFirst, ← hDHPow]
    have hTY : T (Y ^ a) = ∑ f : Fin a → Fin m, pull p K n Sum.inl (∏ j, A (f j)) * T (∏ j, P (f j)) := by
      rw [hYPow, map_sum]
      exact Finset.sum_congr rfl fun f _ => hTAdd _ _
    have heq : D ^ (n * (b - 1) + n + a) * H ^ a =
        D ^ (n * (b - 1)) * T ((D * H) ^ a - Y ^ a) +
          ∑ f : Fin a → Fin m, T (∏ j, P (f j)) * (D ^ (n * (b - 1)) * pull p K n Sum.inl (∏ j, A (f j))) := by
      rw [map_sub, hTProdPow, hTY, mul_sub, Finset.mul_sum]
      have : ∑ f : Fin a → Fin m, D ^ (n * (b - 1)) * (pull p K n Sum.inl (∏ j, A (f j)) * T (∏ j, P (f j))) =
          ∑ f : Fin a → Fin m, T (∏ j, P (f j)) * (D ^ (n * (b - 1)) * pull p K n Sum.inl (∏ j, A (f j))) :=
        Finset.sum_congr rfl fun f _ => by ring
      rw [this]
      ring
    rw [heq]
    refine add_mem ?_ (Submodule.sum_mem _ fun f _ => ?_)
    · refine (mul_le_mul' le_sup_right le_rfl :
        relationSpace p K n k' (rel p K n den num) * weightAtMost p _ K 1 k' ≤ (𝒳 ⊔ relationSpace p K n k' (rel p K n den num)) * _) ?_
      refine relation_space_mul_weight_at_most_mono _ (by rw [hk']; omega) ?_ hT
      have h1 : b + n * N * b ≤ k' := by rw [hk']; omega
      exact_mod_cast h1
    · refine Submodule.mul_mem_mul (le_sup_left (a := 𝒳) (hgen f)) ?_
      refine mem_weight_at_most_of_le15 (mul_mem_weightAtMost (pow_mem_weight_le hD _) (hWeightMap _ (prod_mem_weight_at_most_card_mul2 _ fun j => (hPR (f j)).2.2.2.1))) ?_
      have h1 : n * (b - 1) * N ≤ n * N * b := by
        rw [show n * (b - 1) * N = n * N * (b - 1) by ring]
        exact Nat.mul_le_mul_left _ (Nat.sub_le _ _)
      have h3 : n * (b - 1) * N + a * k ≤ k' := by rw [hk']; omega
      have h2 := (Nat.cast_le (α := ℝ)).2 h3
      push_cast at h2 ⊢
      linarith

end ArithmeticCore.V.QuotientClosure
