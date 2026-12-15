/- Reading edition
Constructs enlarged Witt frames and averages their block weights to extend compatibility
between levels from special two-coordinate rows to arbitrary single rows.
-/

import P.NumberFields.W.WittFrameAuxiliaryEstimateAssembly

open scoped NNReal BigOperators
noncomputable section
namespace ArithmeticCore.NumberFields
open AuxiliaryTheory AuxiliaryTheory.EffectiveMixedShimuraModelForm MetricCone AuxiliaryTheory.CoordinateModels
open AuxiliaryTheory.PrimeCoordinates (PrimeFieldClosure)

variable {p : ℕ} [Fact p.Prime]

private theorem isFrame_of_almost_diagonal {A σ : Type} [Fintype σ] [DecidableEq σ]
    (w : Matrix σ A (ResidueClosureWittVectors p)) (f : σ → A)
    (α₀ : σ) (hd : ∀ α, (w α (f α)).coeff 0 ≠ 0)
    (ho : ∀ α, α ≠ α₀ → ∀ β, β ≠ α → (w α (f β)).coeff 0 = 0) : IsFrame2 w := by
  unfold IsFrame2
  rw [Fintype.linearIndependent_iff]
  intro g hg
  have ev : ∀ β, ∑ α, g α * (w α (f β)).coeff 0 = 0 := fun β => by
    simpa [Finset.sum_apply] using congrFun hg (f β)
  have h0 : g α₀ = 0 := by
    have := ev α₀
    rw [Finset.sum_eq_single α₀ (fun α _ hα => by rw [ho α hα α₀ (Ne.symm hα), mul_zero])
        (by simp)] at this
    exact (mul_eq_zero.1 this).resolve_right (hd α₀)
  intro β
  by_cases hβ : β = α₀
  · exact hβ ▸ h0
  have := ev β
  rw [Finset.sum_eq_single β (fun α _ hα => by
      by_cases h : α = α₀
      · rw [h, h0, zero_mul]
      · rw [ho α h β (Ne.symm hα), mul_zero]) (by simp)] at this
  exact (mul_eq_zero.1 this).resolve_right (hd β)

private theorem isFrame_single_of_coeff_zero_ne {A : Type} (v : A → ResidueClosureWittVectors p) (a : A) (ha : (v a).coeff 0 ≠ 0) :
    IsFrame2 (Matrix.of fun (_ : Unit) => v) :=
  isFrame_of_almost_diagonal _ (fun _ => a) () (fun _ => ha) (fun _ h => absurd rfl h)

private theorem p_dvd_of_coeff_zero_eq_zero (x : ResidueClosureWittVectors p) (h : x.coeff 0 = 0) : (p : ResidueClosureWittVectors p) ∣ x := by
  by_cases hx : x = 0
  · exact hx ▸ dvd_zero _
  obtain ⟨k, b, hb, rfl⟩ := WittVector.exists_eq_pow_p_mul x hx
  cases k with
  | zero => simp at h; exact absurd h hb
  | succ k => exact ⟨(p : ResidueClosureWittVectors p) ^ k * b, by ring⟩

private theorem exists_teichmuller_sum_mod_pow (n : ℕ) (x : ResidueClosureWittVectors p) : ∃ t : ℕ → PrimeFieldClosure p,
    (p : ResidueClosureWittVectors p) ^ n ∣ x - ∑ c ∈ Finset.range n,
        (p : ResidueClosureWittVectors p) ^ c * WittVector.teichmuller p (t c) := by
  induction n with
  | zero => exact ⟨0, by simp⟩
  | succ n ih =>
    obtain ⟨t, y, hy⟩ := ih
    obtain ⟨z, hz⟩ := p_dvd_of_coeff_zero_eq_zero (y - WittVector.teichmuller p (y.coeff 0)) (by
      have := (WittVector.constantCoeff (p := p) (R := PrimeFieldClosure p)).map_sub y
          (WittVector.teichmuller p (y.coeff 0))
      simp only [WittVector.constantCoeff_apply, WittVector.teichmuller_coeff_zero,
          sub_self] at this
      exact this)
    refine ⟨fun c => if c < n then t c else y.coeff 0, z, ?_⟩
    have e : ∑ c ∈ Finset.range n, (p : ResidueClosureWittVectors p) ^ c * WittVector.teichmuller p
        (if c < n then t c else y.coeff 0) =
        ∑ c ∈ Finset.range n, (p : ResidueClosureWittVectors p) ^ c * WittVector.teichmuller p (t c) :=
      Finset.sum_congr rfl fun c hc => by rw [ite_eq_left (Finset.mem_range.1 hc)]
    simp only [Finset.sum_range_succ, e, lt_irrefl, ite_false]
    calc x - (∑ c ∈ Finset.range n, (p : ResidueClosureWittVectors p) ^ c * WittVector.teichmuller p (t c) +
          (p : ResidueClosureWittVectors p) ^ n * WittVector.teichmuller p (y.coeff 0))
        = (p : ResidueClosureWittVectors p) ^ n * (y - WittVector.teichmuller p (y.coeff 0)) := by
          rw [← sub_sub, hy]; ring
      _ = (p : ResidueClosureWittVectors p) ^ (n + 1) * z := by rw [hz]; ring

section JetIndex
variable {A J : Type} [DecidableEq A] [Fintype J] [DecidableEq J] {N : ℕ}

private def normalizedWittRow (a : A) (k : J → A) (s : J → ResidueClosureWittVectors p) (l : A) : ResidueClosureWittVectors p :=
  (if l = a then 1 else 0) + ∑ j, if k j = l then s j else 0

private def auxiliaryWittRow (k : J → A) (s : J → ResidueClosureWittVectors p) (b : Fin N × J) : A ⊕ (Fin N × J) → ResidueClosureWittVectors p :=
  Sum.elim (fun l => if k b.2 = l then s b.2 else 0) fun b' => if b' = b then 1 else 0

private def expandedWittFrame (a : A) (k : J → A) (s : J → ResidueClosureWittVectors p) :
    Matrix (Option (Fin N × J)) (A ⊕ (Fin N × J)) (ResidueClosureWittVectors p) :=
  Matrix.of fun α => α.elim (Sum.elim (normalizedWittRow a k s) 0) (auxiliaryWittRow k s)

private def reducedBlockFrame (a : A) (k : J → A) (s : J → ResidueClosureWittVectors p) (i : Fin N) (t : Finset J) :
    Matrix (Option J) (A ⊕ (Fin N × J)) (ResidueClosureWittVectors p) :=
  Matrix.of fun α => α.elim (Sum.elim (normalizedWittRow a k s) 0 - ∑ j ∈ t, auxiliaryWittRow k s (i, j)) fun j =>
      auxiliaryWittRow k s (i, j)

private def integralBlockRow (a : A) (i : Fin N) : A ⊕ (Fin N × J) → ℤ :=
  Sum.elim (fun l => if l = a then 1 else 0) fun b => if b.1 = i then -1 else 0

variable {a : A} {k : J → A} {s : J → ResidueClosureWittVectors p}

omit [Fintype J] in
private theorem auxiliaryRow_coeff_zero_at_pivot (hka : ∀ j, k j = a → s j = 0) (b : Fin N × J) :
    (auxiliaryWittRow k s b (.inl a)).coeff 0 = 0 := by
  by_cases h : k b.2 = a
  · simp [auxiliaryWittRow, h, hka _ h]
  · simp [auxiliaryWittRow, h]

omit [DecidableEq J] in
private theorem normalizedWittRow_pivot (hka : ∀ j, k j = a → s j = 0) : normalizedWittRow a k s a = 1 := by
  simp only [normalizedWittRow, ite_true]
  rw [Finset.sum_eq_zero fun j _ => by by_cases h : k j = a <;> simp [h, hka], add_zero]

private theorem expandedWittFrame_isFrame (hka : ∀ j, k j = a → s j = 0) :
    IsFrame2 (expandedWittFrame (N := N) a k s) := by
  refine isFrame_of_almost_diagonal _ (fun α => α.elim (.inl a) .inr) none
      (fun α => ?_) fun α hα β hβ => ?_
  · cases α with
    | none => simp [expandedWittFrame, normalizedWittRow_pivot hka]
    | some b => simp [expandedWittFrame, auxiliaryWittRow]
  · cases α with
    | none => exact absurd rfl hα
    | some b =>
      cases β with
      | none => simpa [expandedWittFrame] using auxiliaryRow_coeff_zero_at_pivot hka b
      | some b' =>
        have hb : b' ≠ b := fun h => hβ (congrArg some h)
        simp [expandedWittFrame, auxiliaryWittRow, hb]

private theorem reducedBlockFrame_isFrame (hka : ∀ j, k j = a → s j = 0) (i : Fin N) (t : Finset J) :
    IsFrame2 (reducedBlockFrame a k s i t) := by
  refine isFrame_of_almost_diagonal _ (fun α => α.elim (.inl a) fun j => .inr (i, j)) none (fun α => ?_)
    fun α hα β hβ => ?_
  · cases α with
    | none =>
      have : ∑ j ∈ t, auxiliaryWittRow k s (i, j) (.inl a) = 0 := Finset.sum_eq_zero fun j _ => by
        by_cases h : k j = a
        · simp [auxiliaryWittRow, h, hka _ h]
        · simp [auxiliaryWittRow, h]
      simp [reducedBlockFrame, normalizedWittRow_pivot hka, Finset.sum_apply, this]
    | some j => simp [reducedBlockFrame, auxiliaryWittRow]
  · cases α with
    | none => exact absurd rfl hα
    | some j =>
      cases β with
      | none => simpa [reducedBlockFrame] using auxiliaryRow_coeff_zero_at_pivot hka (i, j)
      | some j' =>
        have hj : j' ≠ j := fun h => hβ (congrArg some h)
        simp [reducedBlockFrame, auxiliaryWittRow, hj]

private theorem reducedBlockFrame_update_insert (i : Fin N) {t : Finset J} {j : J} (hj : j ∉ t) :
    (reducedBlockFrame a k s i t).updateRow none
        (reducedBlockFrame a k s i t none + ((p : ResidueClosureWittVectors p) ^ 0 * -1) • reducedBlockFrame a k s i t (some j)) =
      reducedBlockFrame a k s i (insert j t) := by
  refine Matrix.ext fun α β => ?_
  cases α with
  | none =>
    simp only [Matrix.updateRow_self, reducedBlockFrame, Matrix.of_apply, Option.elim, Finset.sum_insert hj,
        Pi.add_apply,
      Pi.sub_apply, Pi.smul_apply, Finset.sum_apply, pow_zero, one_mul, smul_eq_mul]
    ring
  | some j' => simp [reducedBlockFrame, Matrix.updateRow_ne]

private theorem reducedBlockFrame_univ_pivot_row (i : Fin N) :
    reducedBlockFrame a k s i Finset.univ none = fun β => ((integralBlockRow (J := J) a i β : ℤ) : ResidueClosureWittVectors p) := by
  funext β
  cases β with
  | inl l =>
    simp only [reducedBlockFrame, Matrix.of_apply, Option.elim, Pi.sub_apply, Sum.elim_inl,
        Finset.sum_apply, auxiliaryWittRow,
      normalizedWittRow, integralBlockRow]
    split_ifs <;> simp
  | inr b =>
    simp only [reducedBlockFrame, Matrix.of_apply, Option.elim, Pi.sub_apply, Sum.elim_inr,
        Finset.sum_apply, auxiliaryWittRow,
      integralBlockRow, Pi.zero_apply, zero_sub]
    by_cases h : b.1 = i
    · rw [ite_eq_left h, Finset.sum_eq_single b.2
          (fun j _ hj => ite_eq_right fun e => hj (by rw [e])) (by simp)]
      simp [Prod.ext_iff, h]
    · rw [ite_eq_right h, Finset.sum_eq_zero fun j _ => ite_eq_right fun e => h (by rw [e])]
      simp
end JetIndex

section Rule
variable [NeZero p] {W : PrimeCoordinates.ResidueClosureModel p} {n : ℕ} {ζ : PrimePowerCombination W n} {ρ : WittFrameCombination W n} {κ : ℝ}

private def weightsAtLevel {σ : Type} (j₀ : Fin n) (e : σ → ℝ≥0) : σ × Fin n → ℝ≥0 :=
  fun q => if q.2 = j₀ then e q.1 else 0

private theorem weightsAtLevel_sum {σ ι : Type} (j₀ : Fin n) (e : ι → σ → ℝ≥0) (t : Finset ι) :
    weightsAtLevel j₀ (∑ i ∈ t, e i) = ∑ i ∈ t, weightsAtLevel j₀ (e i) := by
  funext q
  simp only [weightsAtLevel, Finset.sum_apply]
  split_ifs <;> simp

private theorem weightsAtLevel_smul {σ : Type} (j₀ : Fin n) (c : ℝ≥0) (e : σ → ℝ≥0) :
    weightsAtLevel j₀ (c • e) = c • weightsAtLevel j₀ e := by
  funext q
  simp only [weightsAtLevel, Pi.smul_apply]
  split_ifs <;> simp

private theorem weightsAtLevel_one_eq_sum_single {σ : Type} [Fintype σ] [DecidableEq σ] (j₀ : Fin n) :
    weightsAtLevel j₀ (fun _ : σ => (1 : ℝ≥0)) = ∑ α, weightsAtLevel j₀ (Pi.single α 1) := by
  rw [← weightsAtLevel_sum]
  congr 1
  funext β
  simp [Finset.sum_apply, Pi.single_apply]

private theorem blockMinGram_weightsAtLevel {σ : Type} [Fintype σ] [DecidableEq σ] (j₀ : Fin n)
    (e e' : σ → ℝ≥0) :
    ∑ x, ∑ y, (weightsAtLevel j₀ e x : ℝ) * EffectiveMixedShimuraModelForm.blockMinGram σ n κ x y * (weightsAtLevel j₀ e' y : ℝ) =
      ((j₀ : ℕ) + 1) * κ * ∑ α, (e α : ℝ) * e' α := by
  simp only [weightsAtLevel, EffectiveMixedShimuraModelForm.blockMinGram, Fintype.sum_prod_type]
  simp [apply_ite, ite_mul, Finset.sum_ite_eq', Finset.sum_ite_eq, Finset.mul_sum]
  refine Finset.sum_congr rfl fun α _ => by ring

private theorem frameCombination_zero (hρ : WittFrameCombinationLaws ζ ρ κ) {A σ : Type} [Fintype A] [DecidableEq A]
    [Fintype σ]
    (E : A → SampleDomain → ZMod (p ^ n)) (w : Matrix σ A (ResidueClosureWittVectors p)) (hE : Uniform2 fun ω α => E α ω)
    (hw : IsFrame2 w) :
    ρ E w 0 = 0 := by
  simpa [MetricCone.zero_smul'] using hρ.smul E w 0 0 hE hw

omit [NeZero p] in
private theorem map_sum_eq_of_add_of_eq_on_terms {X X' ι : Type} (Φ : (X → ℝ≥0) → W.M.F) (Φ' : (X' → ℝ≥0) → W.M.F)
    (add : ∀ a b, Φ (a + b) = Φ a ⊞₂ Φ b) (add' : ∀ a b, Φ' (a + b) = Φ' a ⊞₂ Φ' b)
    (zero : Φ 0 = Φ' 0)
    (c : ι → X → ℝ≥0) (c' : ι → X' → ℝ≥0) (hc : ∀ i, Φ (c i) = Φ' (c' i)) (t : Finset ι) :
    Φ (∑ i ∈ t, c i) = Φ' (∑ i ∈ t, c' i) := by
  classical
  induction t using Finset.induction_on with
  | empty => simpa using zero
  | insert i t hi ih => rw [Finset.sum_insert hi, Finset.sum_insert hi, add, add', hc, ih]

private theorem frameCombination_single_row (hρ : WittFrameCombinationLaws ζ ρ κ) {A σ : Type} [Fintype A] [DecidableEq A]
    [Fintype σ] [DecidableEq σ]
    (E : A → SampleDomain → ZMod (p ^ n)) (w : Matrix σ A (ResidueClosureWittVectors p)) (hE : Uniform2 fun ω α => E α ω)
    (hw : IsFrame2 w) (α : σ)
    (j₀ : Fin n) :
    ρ E w (weightsAtLevel j₀ (Pi.single α 1)) =
        ρ E (Matrix.of fun _ : Unit => w α) (Pi.single ((), j₀) 1) := by
  let i : Unit ↪ σ := ⟨fun _ => α, fun _ _ _ => rfl⟩
  have hi : ∀ u, i u = α := fun _ => rfl
  rw [hρ.sub E w i _ hE hw fun q hq => ?_]
  · congr 1
    funext q
    simp [weightsAtLevel, Pi.single_apply, Prod.ext_iff, hi]
  · have : q.1 ≠ α := fun h => hq ⟨(), h.symm⟩
    simp [weightsAtLevel, this]

private theorem frameCombination_level_dist_sq (hρ : WittFrameCombinationLaws ζ ρ κ) {A σ : Type} [Fintype A] [DecidableEq A]
    [Fintype σ]
    [DecidableEq σ] (E : A → SampleDomain → ZMod (p ^ n)) (w : Matrix σ A (ResidueClosureWittVectors p))
        (hE : Uniform2 fun ω α => E α ω)
    (hw : IsFrame2 w) (j₀ : Fin n) (e e' : σ → ℝ≥0) :
    dist (ρ E w (weightsAtLevel j₀ e)) (ρ E w (weightsAtLevel j₀ e')) ^ 2 =
      ((j₀ : ℕ) + 1) * κ * ∑ α, ((e α : ℝ) - e' α) ^ 2 := by
  rw [cone_dist_sq_eq_gram, hρ.gram E w _ _ hE hw, hρ.gram E w _ _ hE hw, hρ.gram E w _ _ hE hw,
      blockMinGram_weightsAtLevel,
    blockMinGram_weightsAtLevel, blockMinGram_weightsAtLevel]
  have e : ∑ α, ((e α : ℝ) - e' α) ^ 2 = ∑ α, (e α : ℝ) * e α + ∑ α, (e' α : ℝ) * e' α -
      2 * ∑ α, (e α : ℝ) * e' α := by
    rw [Finset.mul_sum, ← Finset.sum_add_distrib, ← Finset.sum_sub_distrib]
    exact Finset.sum_congr rfl fun _ _ => by ring
  rw [e]
  ring

private theorem single_row_combination_extend_zero (hρ : WittFrameCombinationLaws ζ ρ κ) {A B : Type} [Fintype A] [DecidableEq A]
    [Fintype B]
    [DecidableEq B] (Z : A → SampleDomain → ZMod (p ^ n)) (E : A ⊕ B → SampleDomain → ZMod (p ^ n))
        (hEZ : ∀ l, E (.inl l) = Z l)
    (hDataZ : Uniform2 fun ω α => Z α ω) (hE : Uniform2 fun ω α => E α ω) (v : A → ResidueClosureWittVectors p)
    (hWitness : IsFrame2 (Matrix.of fun _ : Unit => v)) (q : Unit × Fin n → ℝ≥0) :
    ρ Z (Matrix.of fun _ : Unit => v) q = ρ E (Matrix.of fun _ : Unit => Sum.elim v 0) q := by
  let L : Matrix A (A ⊕ B) ℤ := Matrix.of fun α β => if β = .inl α then 1 else 0
  have hLinComb : ∀ α ω, ∑ β, (L α β : ZMod (p ^ n)) * E β ω = Z α ω := fun α ω => by
    simp [L, hEZ]
  have hZ' : Uniform2 fun ω α => ∑ β, (L α β : ZMod (p ^ n)) * E β ω := by simpa only [hLinComb] using hDataZ
  have h := hρ.pull E L (Matrix.of fun _ : Unit => v) q hE hZ' hWitness
  simp only [hLinComb] at h
  rw [h]
  congr 1
  funext u β
  cases β with
  | inl l => simp [L, Matrix.mul_apply]
  | inr b => simp [L, Matrix.mul_apply]

private theorem integral_row_combination_eq_zeta (hρ : WittFrameCombinationLaws ζ ρ κ) {A : Type} [Fintype A] [DecidableEq A]
    (E : A → SampleDomain → ZMod (p ^ n)) (hE : Uniform2 fun ω α => E α ω) (L : A → ℤ) (a : A) (ha : L a = 1)
    (q : Unit × Fin n → ℝ≥0) :
    (Uniform2 fun ω (_ : Unit) => ∑ β, (L β : ZMod (p ^ n)) * E β ω) ∧
      ρ E (Matrix.of fun _ : Unit => fun β => ((L β : ℤ) : ResidueClosureWittVectors p)) q =
        ζ (fun _ : Unit => fun ω => ∑ β, (L β : ZMod (p ^ n)) * E β ω) q := by
  let f : (A → ZMod (p ^ n)) →+ (Unit → ZMod (p ^ n)) :=
    AddMonoidHom.mk' (fun v _ => ∑ β, (L β : ZMod (p ^ n)) * v β) fun v v' => by
      funext _
      simp [mul_add, Finset.sum_add_distrib]
  have hu : Uniform2 fun ω (_ : Unit) => ∑ β, (L β : ZMod (p ^ n)) * E β ω :=
    hE.comp (PrimeCoordinates.uniform_fibers_surjective_add_hom f fun c => ⟨Pi.single a (c ()), funext fun _ => by
      simp [f, Pi.single_apply, ha]⟩)
  refine ⟨hu, ?_⟩
  have one : IsFrame2 (1 : Matrix Unit Unit (ResidueClosureWittVectors p)) :=
    isFrame_of_almost_diagonal _ id () (fun _ => by simp) fun _ h => absurd rfl h
  have h := hρ.pull E (Matrix.of fun (_ : Unit) β => L β)
      (1 : Matrix Unit Unit (ResidueClosureWittVectors p)) q hE hu one
  simp only [Matrix.one_mul, Matrix.of_apply] at h
  rw [← hρ.base _ q hu, h]
  rfl
end Rule

section ResidualRepresentation
variable [NeZero p] {W : PrimeCoordinates.ResidueClosureModel p} {n : ℕ} {ζ : PrimePowerCombination W n} {ρ : WittFrameCombination W n} {κ : ℝ}
  {A J : Type} [Fintype A] [DecidableEq A] [Fintype J] [DecidableEq J] {N : ℕ} {a : A} {k : J → A}
  {s : J → ResidueClosureWittVectors p}

private def blockWeights (i : Fin N) : Option (Fin N × J) → ℝ≥0 :=
  fun α => α.elim 1 fun b => if b.1 = i then 1 else 0

private def averagedBlockWeights (N : ℕ) : Option (Fin N × J) → ℝ≥0 := fun α => α.elim 1 fun _ => (N : ℝ≥0)⁻¹

private theorem reducedBlockFrame_combination_eq (hρ : WittFrameCombinationLaws ζ ρ κ) (E : A ⊕ (Fin N × J) → SampleDomain → ZMod (p ^ n))
    (hE : Uniform2 fun ω α => E α ω) (hka : ∀ j, k j = a → s j = 0) (j₀ : Fin n) (i : Fin N)
    (t : Finset J) :
    ρ E (reducedBlockFrame a k s i t) (weightsAtLevel j₀ fun _ => 1) =
        ρ E (reducedBlockFrame a k s i ∅) (weightsAtLevel j₀ fun _ => 1) := by
  induction t using Finset.induction_on with
  | empty => rfl
  | insert j t hj ih =>
    rw [← ih, ← reducedBlockFrame_update_insert i hj]
    exact hρ.shearMatrix E _ _ none (some j) 0 (-1) (by simp) hE
        (reducedBlockFrame_isFrame hka i t) fun _ => le_rfl

private theorem blockWeights_eq_reduced_combination (hρ : WittFrameCombinationLaws ζ ρ κ) (E : A ⊕ (Fin N × J) → SampleDomain → ZMod (p ^ n))
    (hE : Uniform2 fun ω α => E α ω) (hka : ∀ j, k j = a → s j = 0) (j₀ : Fin n) (i : Fin N) :
    ρ E (expandedWittFrame a k s) (weightsAtLevel j₀ (blockWeights i)) =
      ρ E (reducedBlockFrame a k s i Finset.univ) (weightsAtLevel j₀ fun _ => 1) := by
  rw [reducedBlockFrame_combination_eq hρ E hE hka j₀ i]
  let e : Option J ↪ Option (Fin N × J) :=
    ⟨Option.map fun j => (i, j), Option.map_injective fun _ _ h => (Prod.ext_iff.1 h).2⟩
  have he : ∀ α, e α = Option.map (fun j => (i, j)) α := fun _ => rfl
  rw [hρ.sub E _ e _ hE (expandedWittFrame_isFrame hka) fun q hq => ?_]
  · congr 1
    · funext α β
      cases α <;> simp [he, expandedWittFrame, reducedBlockFrame]
    · funext q
      rcases q with ⟨α, j⟩
      cases α <;> simp [he, weightsAtLevel, blockWeights]
  · rcases q with ⟨α, j⟩
    cases α with
    | none => exact absurd ⟨none, rfl⟩ hq
    | some b =>
      have : b.1 ≠ i := fun h => hq ⟨some b.2, by simp [he, ← h]⟩
      simp [weightsAtLevel, blockWeights, this]

private theorem rho_averaged_block_weights (hρ : WittFrameCombinationLaws ζ ρ κ) (E : A ⊕ (Fin (N + 1) × J) → SampleDomain → ZMod (p ^ n))
    (hE : Uniform2 fun ω α => E α ω) (hka : ∀ j, k j = a → s j = 0) (j₀ : Fin n) :
    ρ E (expandedWittFrame a k s) (weightsAtLevel j₀ (averagedBlockWeights (N + 1))) =
      ((N : ℝ≥0) + 1)⁻¹ • ρ E (expandedWittFrame a k s) (∑ i, weightsAtLevel j₀ (blockWeights i)) := by
  rw [← hρ.smul _ _ _ _ hE (expandedWittFrame_isFrame hka), ← weightsAtLevel_sum, ← weightsAtLevel_smul]
  congr 2
  funext α
  cases α with
  | none =>
    simp only [averagedBlockWeights, blockWeights, Option.elim, Pi.smul_apply, Finset.sum_apply,
        Finset.sum_const,
      Finset.card_univ, Fintype.card_fin, smul_eq_mul, nsmul_eq_mul, mul_one]
    push_cast
    rw [inv_mul_cancel₀ (by positivity)]
  | some b =>
    simp [averagedBlockWeights, blockWeights, Finset.sum_apply]

private theorem averaged_frame_dist_sq (hρ : WittFrameCombinationLaws ζ ρ κ) (Z : A → SampleDomain → ZMod (p ^ n))
    (E : A ⊕ (Fin (N + 1) × J) → SampleDomain → ZMod (p ^ n)) (hEZ : ∀ l, E (.inl l) = Z l)
    (hDataZ : Uniform2 fun ω α => Z α ω)
    (hE : Uniform2 fun ω α => E α ω) (hka : ∀ j, k j = a → s j = 0) (j₀ : Fin n) :
    dist (ρ Z (Matrix.of fun _ : Unit => normalizedWittRow a k s) (Pi.single ((), j₀) 1))
        (ρ E (expandedWittFrame a k s) (weightsAtLevel j₀ (averagedBlockWeights (N + 1)))) ^ 2 =
      ((j₀ : ℕ) + 1) * κ * (Fintype.card J / (N + 1)) := by
  have hWitness : IsFrame2 (Matrix.of fun _ : Unit => normalizedWittRow a k s) :=
      isFrame_single_of_coeff_zero_ne _ a (by simp [normalizedWittRow_pivot hka])
  rw [single_row_combination_extend_zero hρ Z E hEZ hDataZ hE _ hWitness,
    show (Matrix.of fun _ : Unit => Sum.elim (normalizedWittRow a k s) (0 : Fin (N + 1) × J → ResidueClosureWittVectors p)) =
      Matrix.of fun _ : Unit => expandedWittFrame a k s none from rfl,
    ← frameCombination_single_row hρ E _ hE (expandedWittFrame_isFrame hka) none j₀,
        frameCombination_level_dist_sq hρ E _ hE (expandedWittFrame_isFrame hka)]
  congr 1
  rw [Fintype.sum_option]
  simp [averagedBlockWeights]
  field_simp
end ResidualRepresentation

theorem row_compatibility_of_two_coord : RowCompatibilityOfTwoCoordinate := by
  intro p _ _ W _ D S U lam m hU hI ok hOk o ho ξ hCombined hξ hXiAux A _ _ Z w hDataZ hw _
  have hZ' : Uniform2 fun ω α => PrimeCoordinates.reduce2 p (o + 1) (Z α ω) := nondegenerate_coord_reduction hDataZ fun _ => by omega
  obtain ⟨a, ha⟩ : ∃ a, (w () a).coeff 0 ≠ 0 := by
    by_contra h
    simp only [not_exists, not_not] at h
    exact (show LinearIndependent _ _ from hw).ne_zero () (funext h)
  obtain ⟨u, hu⟩ := WittVector.isUnit_of_coeff_zero_ne_zero _ ha
  let w₀ : A → ResidueClosureWittVectors p := fun l => ((u⁻¹ : (ResidueClosureWittVectors p)ˣ) : ResidueClosureWittVectors p) * w () l
  have hw₀ : w₀ a = 1 := by simp [w₀, ← hu]
  have hUnitScaled : IsFrame2 (Matrix.of fun (α : Unit) l => ((u⁻¹ : (ResidueClosureWittVectors p)ˣ) : ResidueClosureWittVectors p) * w α l) :=
    isFrame_single_of_coeff_zero_ne w₀ a (by rw [hw₀]; simp)
  choose t ht using fun l => exists_teichmuller_sum_mod_pow (m + 1) (w₀ l)
  let t' : A → ℕ → PrimeFieldClosure p := fun l c => if l = a then 0 else t l c
  let k : A × Fin (m + 1) → A := Prod.fst
  let s : A × Fin (m + 1) → ResidueClosureWittVectors p := fun j =>
      (p : ResidueClosureWittVectors p) ^ (j.2 : ℕ) * WittVector.teichmuller p (t' j.1 j.2)
  have hka : ∀ j, k j = a → s j = 0 := fun j h => by simp [k, s, t', h]
  have hDvd : ∀ l, (p : ResidueClosureWittVectors p) ^ (m + 1) ∣ w₀ l - normalizedWittRow a k s l := fun l => by
    by_cases hl : l = a
    · rw [hl, hw₀, normalizedWittRow_pivot hka, sub_self]
      exact dvd_zero _
    · have e : normalizedWittRow a k s l = ∑ c ∈ Finset.range (m + 1),
          (p : ResidueClosureWittVectors p) ^ c * WittVector.teichmuller p (t l c) := by
        rw [← Fin.sum_univ_eq_sum_range (fun c =>
            (p : ResidueClosureWittVectors p) ^ c * WittVector.teichmuller p (t l c))]
        simp [normalizedWittRow, hl, k, s, t', Fintype.sum_prod_type]
      rw [e]
      exact ht l
  have hXiEq : ξ Z w (Pi.single ((), ⟨o, ho⟩) 1) =
      ξ Z (Matrix.of fun _ : Unit => normalizedWittRow a k s) (Pi.single ((), ⟨o, ho⟩) 1) := by
    exact (hξ.2.unit Z w _ (fun _ => ((u⁻¹ : (ResidueClosureWittVectors p)ˣ) : ResidueClosureWittVectors p)) hDataZ hw fun _ =>
        Units.isUnit _).symm.trans
      (hξ.1.1.congr Z _ _ _ hDataZ hUnitScaled fun _ l => hDvd l)
  have hCombinedEq : hCombined (fun α ω => PrimeCoordinates.reduce2 p (o + 1) (Z α ω)) w (Pi.single ((), Fin.last o) 1) =
      hCombined (fun α ω => PrimeCoordinates.reduce2 p (o + 1) (Z α ω)) (Matrix.of fun _ : Unit => normalizedWittRow a k s)
        (Pi.single ((), Fin.last o) 1) := by
    exact (hXiAux.2.unit _ w _ (fun _ => ((u⁻¹ : (ResidueClosureWittVectors p)ˣ) : ResidueClosureWittVectors p)) hZ' hw fun _ =>
        Units.isUnit _).symm.trans
      (hXiAux.1.1.congr _ _ _ _ hZ' hUnitScaled fun _ l => (pow_dvd_pow _ (by omega)).trans (hDvd l))
  rw [hXiEq, hCombinedEq]

  have key : ∀ N : ℕ, dist (hCombined (fun α ω => PrimeCoordinates.reduce2 p (o + 1) (Z α ω))
      (Matrix.of fun _ : Unit => normalizedWittRow a k s)
      (Pi.single ((), Fin.last o) 1)) (ξ Z (Matrix.of fun _ : Unit => normalizedWittRow a k s)
          (Pi.single ((), ⟨o, ho⟩) 1)) ^ 2 ≤
      4 * (((o : ℝ) + 1) * logInner p (indicatorWeight U) (indicatorWeight U) * (Fintype.card (A × Fin (m + 1)) / (N + 1))) :=
          fun N => by
    obtain ⟨V, hY, -, -⟩ := hξ.1.1.remove_basic_tensor (B := Fin (N + 1) × (A × Fin (m + 1))) Z Z hDataZ hDataZ
    have hY' : Uniform2 fun ω α => PrimeCoordinates.reduce2 p (o + 1) (Sum.elim Z V α ω) :=
        nondegenerate_coord_reduction hY fun _ => by omega
    have hKa := expandedWittFrame_isFrame (N := N + 1) hka
    have d₁ := averaged_frame_dist_sq hξ.2 Z (Sum.elim Z V) (fun _ => rfl) hDataZ hY hka ⟨o, ho⟩
    have d₂ := averaged_frame_dist_sq hXiAux.2 (fun α ω => PrimeCoordinates.reduce2 p (o + 1) (Z α ω))
      (fun α ω => PrimeCoordinates.reduce2 p (o + 1) (Sum.elim Z V α ω)) (fun _ => rfl) hZ' hY' hka
          (Fin.last o)
    beta_reduce at d₁ d₂
    simp only [Fin.val_last] at d₁ d₂
    have m₁ := rho_averaged_block_weights hξ.2 _ hY hka ⟨o, ho⟩
    have m₂ := rho_averaged_block_weights hXiAux.2 _ hY' hka (Fin.last o)
    beta_reduce at m₁ m₂
    have hXiSumElim : ξ (Sum.elim Z V) (expandedWittFrame a k s) (weightsAtLevel ⟨o, ho⟩ (averagedBlockWeights (N + 1))) =
        hCombined (fun α ω => PrimeCoordinates.reduce2 p (o + 1) (Sum.elim Z V α ω)) (expandedWittFrame a k s)
          (weightsAtLevel (Fin.last o) (averagedBlockWeights (N + 1))) := by
      rw [m₁, m₂]
      congr 1
      have z₁ := frameCombination_zero hξ.2 _ _ hY hKa
      have z₂ := frameCombination_zero hXiAux.2 _ _ hY' hKa
      beta_reduce at z₁ z₂
      refine map_sum_eq_of_add_of_eq_on_terms (fun b => ξ (Sum.elim Z V) (expandedWittFrame a k s) b)
        (fun b => hCombined (fun α ω => PrimeCoordinates.reduce2 p (o + 1) (Sum.elim Z V α ω)) (expandedWittFrame a k s) b)
        (fun b b' => hξ.2.add _ _ b b' hY hKa) (fun b b' => hXiAux.2.add _ _ b b' hY' hKa)
            (z₁.trans z₂.symm) _ _
        (fun i => ?_) Finset.univ
      have c₁ := blockWeights_eq_reduced_combination hξ.2 _ hY hka ⟨o, ho⟩ i
      have c₂ := blockWeights_eq_reduced_combination hXiAux.2 _ hY' hka (Fin.last o) i
      beta_reduce at c₁ c₂
      rw [c₁, c₂, weightsAtLevel_one_eq_sum_single, weightsAtLevel_one_eq_sum_single]
      have cf := reducedBlockFrame_isFrame hka i (Finset.univ : Finset (A × Fin (m + 1)))
      have y₁ := frameCombination_zero hξ.2 _ _ hY cf
      have y₂ := frameCombination_zero hXiAux.2 _ _ hY' cf
      beta_reduce at y₁ y₂
      refine map_sum_eq_of_add_of_eq_on_terms (fun b => ξ (Sum.elim Z V) (reducedBlockFrame a k s i Finset.univ) b)
        (fun b => hCombined (fun α ω => PrimeCoordinates.reduce2 p (o + 1) (Sum.elim Z V α ω))
            (reducedBlockFrame a k s i Finset.univ) b)
        (fun b b' => hξ.2.add _ _ b b' hY cf) (fun b b' => hXiAux.2.add _ _ b b' hY' cf)
            (y₁.trans y₂.symm) _ _
        (fun α => ?_) Finset.univ
      have r₁ := frameCombination_single_row hξ.2 _ _ hY cf α ⟨o, ho⟩
      have r₂ := frameCombination_single_row hXiAux.2 _ _ hY' cf α (Fin.last o)
      beta_reduce at r₁ r₂
      rw [r₁, r₂]
      cases α with
      | none =>
        rw [reducedBlockFrame_univ_pivot_row]
        have i₁ := integral_row_combination_eq_zeta hξ.2 (Sum.elim Z V) hY (integralBlockRow a i) (.inl a) (by simp [integralBlockRow])
          (Pi.single ((), ⟨o, ho⟩) 1)
        have i₂ := integral_row_combination_eq_zeta hXiAux.2 _ hY' (integralBlockRow a i) (.inl a) (by simp [integralBlockRow])
            (Pi.single ((), Fin.last o) 1)
        beta_reduce at i₁ i₂
        rw [i₁.2, i₂.2, S.weightedGeneratorSum_single ok.pf i₁.1 () ⟨o, ho⟩,
            S.weightedGeneratorSum_single ok.pf i₂.1 () (Fin.last o),
          Fin.val_last, ← S.generator_up (le_refl (o + 1)) (by omega : o + 1 ≤ m + 1)]
        exact congrArg (S.G (indicatorWeight U) (o + 1) (o + 1)) (funext fun ω => by
          simp only [Function.comp_apply, PrimeCoordinates.reduce_eq_castHom (by omega : o + 1 ≤ m + 1), map_sum,
              map_mul,
            map_intCast])
      | some j =>
        have leaf : IsTwoCoordinateTeichmullerRow (auxiliaryWittRow k s (i, j)) := by
          refine ⟨.inr (i, j), .inl j.1, j.2, t' j.1 j.2,
              Sum.inr_ne_inl, by simp [auxiliaryWittRow], by simp [auxiliaryWittRow, k, s],
            fun β h₁ h₂ => ?_⟩
          cases β with
          | inl l =>
            have : j.1 ≠ l := fun e => h₂ (by rw [e])
            simp [auxiliaryWittRow, k, this]
          | inr b =>
            have : b ≠ (i, j) := fun e => h₁ (by rw [e])
            simp [auxiliaryWittRow, this]
        exact (hOk o ho ξ hCombined hξ hXiAux (Sum.elim Z V)
            (Matrix.of fun _ : Unit => auxiliaryWittRow k s (i, j)) hY
          (isFrame_single_of_coeff_zero_ne _ (.inr (i, j)) (by simp [auxiliaryWittRow])) leaf).symm
    rw [hXiSumElim] at d₁
    set x := ξ Z (Matrix.of fun _ : Unit => normalizedWittRow a k s) (Pi.single ((), ⟨o, ho⟩) 1)
    set x' := hCombined (fun α ω => PrimeCoordinates.reduce2 p (o + 1) (Z α ω))
        (Matrix.of fun _ : Unit => normalizedWittRow a k s)
      (Pi.single ((), Fin.last o) 1)
    set M := hCombined (fun α ω => PrimeCoordinates.reduce2 p (o + 1) (Sum.elim Z V α ω)) (expandedWittFrame a k s)
      (weightsAtLevel (Fin.last o) (averagedBlockWeights (N + 1)))
    have hDistTriangle : dist x' x ≤ dist x' M + dist x M :=
        (dist_triangle x' M x).trans_eq (by rw [dist_comm M x])
    have two : ∀ d d₁ d₂ C : ℝ, 0 ≤ d → 0 ≤ d₁ → 0 ≤ d₂ → d ≤ d₁ + d₂ → d₁ ^ 2 = C → d₂ ^ 2 = C →
        d ^ 2 ≤ 4 * C :=
      fun d d₁ d₂ C h h₁ h₂ h₃ e₁ e₂ => by nlinarith [sq_nonneg (d₁ - d₂)]
    exact two _ _ _ _ dist_nonneg dist_nonneg dist_nonneg hDistTriangle d₂ d₁
  by_contra hNonzero
  have hd : 0 < dist (hCombined (fun α ω => PrimeCoordinates.reduce2 p (o + 1) (Z α ω))
      (Matrix.of fun _ : Unit => normalizedWittRow a k s)
      (Pi.single ((), Fin.last o) 1)) (ξ Z (Matrix.of fun _ : Unit => normalizedWittRow a k s)
          (Pi.single ((), ⟨o, ho⟩) 1)) ^ 2 :=
    pow_pos (dist_pos.2 hNonzero) 2
  obtain ⟨N, hN⟩ := exists_nat_gt
    (4 * (((o : ℝ) + 1) * logInner p (indicatorWeight U) (indicatorWeight U) * Fintype.card (A × Fin (m + 1))) /
      dist (hCombined (fun α ω => PrimeCoordinates.reduce2 p (o + 1) (Z α ω))
          (Matrix.of fun _ : Unit => normalizedWittRow a k s)
        (Pi.single ((), Fin.last o) 1)) (ξ Z (Matrix.of fun _ : Unit => normalizedWittRow a k s)
            (Pi.single ((), ⟨o, ho⟩) 1)) ^ 2)
  rw [div_lt_iff₀ hd] at hN
  have e := key N
  rw [show ∀ c : ℝ, 4 * (((o : ℝ) + 1) * logInner p (indicatorWeight U) (indicatorWeight U) * (c / (N + 1))) =
      4 * (((o : ℝ) + 1) * logInner p (indicatorWeight U) (indicatorWeight U) * c) / (N + 1) from fun c => by ring,
    le_div_iff₀ (by positivity)] at e
  nlinarith

end ArithmeticCore.NumberFields
