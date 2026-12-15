/- Reading edition
Combines transitivity from spanning generators, arithmetic budget inequalities, and
template constructions to realize a signed expansion as bounded cube-size vertex
assignments over a binary Cayley group.
-/

module

public import P.Auxiliary.R.RootStageCubeAssignments
public import P.Auxiliary.S.SignedMonomialTemplateEntries

@[expose] public section

namespace AuxiliaryTheory.SignedSumProduct.GroupTensor
open Finset FiniteConstructions Classical
open TensorRestrictions (BinaryVector)
open W (F)
open Comp (DependsOnOneCoord binaryEncode binaryDecode binaryEncode_binaryDecode binaryEncode_lt_two_pow
    binaryEncode_injective binaryEncode_eq_sum)
open Fintype (card)
set_option linter.unusedSectionVars false
set_option linter.unusedVariables false
noncomputable section

section
variable [V : Val] {H G StepIndex IsPlaneNorm N X : Type} [Fintype H] [Fintype G] [Fintype StepIndex] [Fintype IsPlaneNorm] [Fintype N]
  {κ σ R l β ld J z lo hi acc D j : ℕ} {T : ControlTemplate H G IsPlaneNorm ((Bool × Fin β) × N) (Fin ld × N)}

lemma use (hV : V.withinBounds D j (j + 1)) (hd : hasSizeBound 1 T.checkPoly) (hWitness : ∀ v, hasSizeBound 1 (T.stepPoly v))
    (hF : SizeParams H G StepIndex IsPlaneNorm ((Bool × Fin β) × N) (Fin ld × N) κ σ R) (ε :
        StepIndex × N ≃ BinaryVector l) (v₀ : H) (i₀ : G)
    (e : LayeredLayout κ H StepIndex IsPlaneNorm ((Bool × Fin β) × N) (BinaryVector l)) {fl : G →
        Equiv.Perm H} (hc : IsTransitive fl) (hβ : 0 < β)
    {B : SignedDigitExpansion X J z} {I : X → Prop} (hB : B.Spec lo hi acc I) {toX : (H × (Bool × Fin β) × N → F) → X}
    (hT : ∀ s (x : StepIndex → _), T.combinedTensor fl κ s x = B.evaluate lo hi j κ I (fun b => toX (x b)) s) {π : H → H}
    (hI : ∀ y, I (toX y) ↔ ∀ v t i, y (v, (true, t), i) = y (π v, (false, t), i)) {p : GadgetParams}
    (h1 : p.e + 2 * card StepIndex ≤ acc * κ) (h2 : lo * card StepIndex ≤ p.b) (h3 : p.ζ + lo * card StepIndex ≤ hi * κ)
    (h4 : 804 * scaleParameter (card StepIndex) R σ ≤ p.m) : ∃ A : DecodeBudget.TranslationFactorFamily
        (LatticeExpression l) H G β ld, DecodeBudget.IsPermutationFactorization D j p fl π A ∧
      ∀ s v, hasCubeInputSize ((2 * card G * (2 * β * card H + 1) + 2 * β + 1) * 2 ^ l + 400404 *
          scaleParameter (card StepIndex) R σ) (A s v) := by
  obtain ⟨A, hA, hS⟩ := exists_cube_assignment ε v₀ i₀ e hd hWitness hF hc hβ
  refine ⟨A, fun x => ?_, hS⟩
  have : Nonempty (H × (Bool × Fin β) × BinaryVector l) := ⟨(v₀, (false, ⟨0, hβ⟩), 0)⟩
  have hn : ∀ s, norm2 D (B.evaluate lo hi j κ I (fun b => toX (blockInput ε x b)) s) ≤ 2 ^ p.m := fun s => by
    have := (combined_tensor_cost hd hWitness hF fl s (X := fun (a : H × (Bool × Fin β) × BinaryVector l →
        F) => blockInput ε fun u t k => a (u, t, k))
      fun _ _ => DependsOnOneCoord.coord3 _).norm_from_zero_le hV fun q => x q.1 q.2.1 q.2.2
    rw [← hT]
    exact this.trans (pow_le_pow_right₀ one_le_two (by omega))
  have key : (∀ v t, x v (true, t) = x (π v) (false, t)) ↔ ∀ b, I (toX (blockInput ε x b)) := by
    simp only [hI, blockInput, funext_iff, ε.surjective.forall, Prod.forall]
    exact ⟨fun h b v t i => h v t b i, fun h v t b i => h b v t i⟩
  rw [propext key]
  convert conjunction_expansion_of_spec hB h1 h2 h3 (fun b => toX (blockInput ε x b)) hn using 2 with s
  exact (hA x s).trans (hT s _)
end

lemma is_transitive_of_span_top {k d : ℕ} {g : Fin d → BinaryVector k} (h : Submodule.span BinaryField (Set.range g) = ⊤) :
    IsTransitive fun i => Equiv.addRight (g i) := by
  intro Q hQ v v' hWitness
  have key : ∀ a ∈ Submodule.span BinaryField (Set.range g), ∀ v, Q (v + a) ↔ Q v := fun a ha => by
    induction ha using Submodule.span_induction with
    | mem a ha => obtain ⟨i, rfl⟩ := ha; exact fun v => hQ v i
    | zero => simp
    | add a b _ _ ha hb => exact fun v => by rw [← add_assoc, hb, ha]
    | smul c a _ ha => rcases (by decide : ∀ c : BinaryField, c = 0 ∨ c = 1) c with rfl | rfl <;> simp [ha]
  simpa [hWitness] using key (v' - v) (h ▸ Submodule.mem_top) v

@[reducible] def of_single (j : ℕ) {a : ℕ} (φ : (Fin a → F) → SignType × ℤ) : Val := ⟨a, Unit, fun _ => j, fun _ => φ⟩
lemma single_val_has (j : ℕ) {a : ℕ} (φ : (Fin a → F) → SignType × ℤ) : (of_single j φ).Has2 j φ :=
  ⟨(), .refl _, rfl, fun _ => rfl⟩

def baseWidth (h d β ld : ℕ) : ℕ := 7 + 2 * β * h + 2 * β + h * d * ld + h
def totalWidth (h d β ld : ℕ) : ℕ := h * (h + 1) + 12 + 2 * β * h + 2 * β + 2 * d * ld + 24 * β * h +
  (2 * d * (2 * β * h + 1) + 2 * β + 1) + 400404 * (4 * (baseWidth h d β ld + 2))

lemma scale_parameter_le {m n l c : ℕ} (hn : 0 < n) (h : m * n = 2 ^ l) :
    scaleParameter m (c * n) (l + 1) ≤ 4 * (c + 2) * (2 ^ l * size2 (2 ^ l)) := by
  rw [size2, Nat.log_pow one_lt_two, ← h, scaleParameter]
  have h1 : c * n + (l + 1) + 1 ≤ n * ((c + 2) * (l + 1)) := by
    have := Nat.le_mul_of_pos_left (2 * (l + 1)) hn
    nlinarith [Nat.zero_le (n * c * l)]
  calc _ ≤ m * (n * ((c + 2) * (l + 1))) * (2 * (l + 1)) ^ 2 := by gcongr; omega
    _ = _ := by ring

lemma two_mul_le_mul_div {m c K : ℕ} (hc : 0 < c) (h1 : 3 * c ≤ K) (h2 : K ≤ m) : 2 * m ≤ K * (m / c) := by
  have h3 := Nat.lt_mul_div_succ m hc
  have h4 : 3 ≤ m / c := (Nat.le_div_iff_mul_le hc).2 (h1.trans h2)
  nlinarith [Nat.mul_le_mul_right (m / c) h1, Nat.mul_le_mul_left c h4]

lemma scaled_budget_le {m n κ K C : ℕ} (hK : 0 < K) (hC : 1 ≤ C) (h1 : 2 * m ≤ K * κ) (h2 : 2 * K ≤ n) :
    C * (m * n) / K + 2 * m ≤ C * n * κ := by
  refine Nat.le_of_mul_le_mul_left ?_ hK
  have a := Nat.mul_div_le (C * (m * n)) K
  have b := Nat.mul_le_mul_left (C * n) h1
  have c := Nat.mul_le_mul (Nat.mul_le_mul_left m h2) hC
  nlinarith
lemma div_mul_add_le_mul {m n κ K C' E : ℕ} (hK : 0 < K) (hC : K * E ≤ C') (h1 : 2 * m ≤ K * κ) :
    C' * (m * n) / K + E * n * m ≤ C' * n * κ := by
  refine Nat.le_of_mul_le_mul_left ?_ hK
  have a := Nat.mul_div_le (C' * (m * n)) K
  have b := Nat.mul_le_mul_left (C' * n) h1
  have c := Nat.mul_le_mul_right (m * n) hC
  nlinarith

lemma slot_budget_le {m n c : ℕ} (hn : 20 ≤ n) : m * (5 + n / 4) + 2 * (m / (4 * c)) * (c * n) ≤ m * n := by
  have a := Nat.mul_le_mul_right n (Nat.mul_div_le m (4 * c))
  have b := Nat.mul_le_mul_left m (show 2 * (5 + n / 4) ≤ n by omega)
  nlinarith

lemma exists_threshold_exp_bound (b : ℕ) : ∃ n₀, ∀ S n, 1 ≤ S → n₀ * S ^ 3 ≤ n → (S + b) * n + (3 * (b * n + 1) + 1) ≤ 2 ^ (n / 4) := by
  obtain ⟨b₀, h⟩ := @exists_pow_le_two_pow Val.empty2 5 3
  refine ⟨4 * b₀ + 4 * b + 4, fun S n hS hn => le_trans ?_ (h _ ?_)⟩
  all_goals
    have h1 : S ≤ n := (Nat.le_self_pow (by omega) S).trans ((Nat.le_mul_of_pos_left _ (by omega)).trans hn)
    have h2 : 4 * b₀ + 4 * b + 4 ≤ n := (Nat.le_mul_of_pos_right _ (by positivity)).trans hn
  · have h3 : n ≤ 5 * (n / 4) + 2 := by omega
    calc _ ≤ n * n * 2 := by nlinarith [Nat.mul_le_mul_right n h1, Nat.mul_le_mul_right n h2]
      _ ≤ (5 * (n / 4) + 2) * (5 * (n / 4) + 2) * (5 * (n / 4) + 2) := by gcongr; omega
      _ = _ := by ring
  · omega

lemma exists_tensor_realizing_digit_expansion {Q H G IsPlaneNorm L Y X : Type} [Fintype Q] [Fintype H] [Fintype G]
    [Fintype IsPlaneNorm] [Fintype L] [Fintype Y]
    [Nonempty Q] {J z lo hi acc D a : ℕ} (v₀ : H) {fl : G → Equiv.Perm H} {B : Q → SignedDigitExpansion X J z} {I : Q → X → Prop}
    (hB : ∀ q, (B q).Spec lo hi acc (I q)) {toX : (H × L → F) → X} (hW : ∀ q j, HasSignTensorRepresentation Y fl toX ((B q).t j))
    (nm : ExpansionTermIndex J z ↪ (IsPlaneNorm → F)) (h1 : lo ≤ D) (h2 : hi + z ≤ D)
    (ha : card Q * (card H + 1) + (2 * (5 + card IsPlaneNorm) + (card H + 1) * card L + 2 * card G * card Y) ≤ a) :
    ∃ φ : (Fin a → F) → SignType × ℤ, (∀ v, |(φ v).2| ≤ D) ∧ ∀ (V : Val) (j : ℕ), V.Has2 j φ → ∀ q,
      ∃ T : ControlTemplate H G IsPlaneNorm L Y, hasSizeBound 1 T.checkPoly ∧ (∀ v, hasSizeBound 1 (T.stepPoly v)) ∧
          ∀ (StepIndex : Type) [Fintype StepIndex] (κ : ℕ) s (x : StepIndex → _),
        T.combinedTensor fl κ s x = (B q).evaluate lo hi j κ (I q) (fun b => toX (x b)) s := by
  choose A hA using hW
  obtain ⟨φ, hPhi11, hSelect2⟩ := exists_universal_selector (T := Q × Option H) (A :=
      ((TriBits ⊕ IsPlaneNorm) ⊕ H × L) ⊕ (TriBits ⊕ IsPlaneNorm) ⊕ L ⊕ (Bool × G) × Y) (a := a)
    (fun t u => t.2.elim (decoderEntry lo hi (B t.1) (I t.1) toX nm fun i => u (.inl i))
      fun v => vertexEntry (B t.1) nm v₀ (A t.1) v fun i => u (.inr i)) (by simp; linarith)
  refine ⟨φ, fun v => ?_, fun V j hV q => ⟨block2 lo hi (B q) (I q) toX nm v₀ (A q) j,
    congr_fun2 ((hSelect2 V j hV (q, none)).comp (g := fun u => Sum.elim u 0) ?_) fun u => ?_,
    fun v => congr_fun2 ((hSelect2 V j hV (q, some v)).comp (g := fun u => Sum.elim 0 u) ?_) fun u => ?_,
    fun StepIndex _ κ s x => combined_tensor_eq_expansion lo hi (B q) (I q) toX nm v₀ (A q) fl (hA q) j s x⟩⟩
  · obtain ⟨⟨q, _ | w⟩, u, e⟩ := hPhi11 v <;> simp only [e, Option.elim]
    · exact decoder_entry_abs_le lo hi (B q) (I q) toX nm h1 h2 _
    · refine vertex_entry_abs_le (B q) nm v₀ (A q) (fun j => ?_) w _
      have := (hB q).1 j
      rw [abs_le]; omega
  · rintro (i | i); exacts [DependsOnOneCoord.coord3 _, DependsOnOneCoord.const _]
  · simp only [block2, Option.elim, Sum.elim_inl]
  · rintro (i | i); exacts [DependsOnOneCoord.const _, DependsOnOneCoord.coord3 _]
  · simp only [block2, Option.elim, Sum.elim_inr]

lemma exists_realizing_assignment [V : Val] {H G X : Type} [Fintype H] [Fintype G] {l β ld J b K C C' n D j : ℕ}
    (hV : V.withinBounds D j (j + 1)) {T : ControlTemplate H G (Fin (n / 4)) ((Bool × Fin β) × Fin n) (Fin ld × Fin n)}
    (hd : hasSizeBound 1 T.checkPoly) (hWitness : ∀ v, hasSizeBound 1 (T.stepPoly v)) (v₀ : H) (i₀ : G) {fl : G →
        Equiv.Perm H} (hc : IsTransitive fl) (hβ : 0 < β)
    {B : SignedDigitExpansion X J (b * n)} {I : X → Prop} (hB : B.Spec ((C + b) * n) (C' * n) (C * n) I)
    {toX : (H × (Bool × Fin β) × Fin n → F) → X} (hT : ∀ (StepIndex : Type) [Fintype StepIndex] (κ : ℕ) s (x : StepIndex → _),
      T.combinedTensor fl κ s x = B.evaluate ((C + b) * n) (C' * n) j κ I (fun b => toX (x b)) s) {π : H → H}
    (hI : ∀ y, I (toX y) ↔ ∀ v t i, y (v, (true, t), i) = y (π v, (false, t), i))
    (hK : totalWidth (card H) (card G) β ld ≤ K) (hC : 1 ≤ C) (hC' : K * (C + b) ≤ C') (hn : 2 * K ≤ n) (hm : n ∣ 2 ^ l)
    (hl : K * n ≤ 2 ^ l) : ∃ A : SignedSumProduct.DecodeBudget.TranslationFactorFamily (LatticeExpression l) H G β ld,
      SignedSumProduct.DecodeBudget.IsPermutationFactorization D j ⟨C * 2 ^ l / K, (C + b) * 2 ^ l, C' * 2 ^ l / K,
          K * 2 ^ l * size2 (2 ^ l)⟩ fl π A ∧
        ∀ s v, hasCubeInputSize (K * 2 ^ l * size2 (2 ^ l)) (A s v) := by
  unfold totalWidth at hK
  obtain ⟨m, hm⟩ := hm
  have hnNonneg : 0 < n := by omega
  have hK0 : 0 < K := by omega
  have hH : 0 < card H := Fintype.card_pos_iff.2 ⟨v₀⟩
  replace hm : m * n = 2 ^ l := by rw [hm, mul_comm]
  have hKLeM : K ≤ m := Nat.le_of_mul_le_mul_right (hm ▸ hl) hnNonneg
  have hc' : 0 < 4 * (card H * (2 * β)) := by positivity
  have hκ := two_mul_le_mul_div hc' (K := K) (by rw [show 3 * (4 * (card H * (2 * β))) = 24 * β * card H by ring]; omega) hKLeM
  have hu := scale_parameter_le (c := baseWidth (card H) (card G) β ld) hnNonneg hm
  have hlg : 2 ^ l ≤ 2 ^ l * size2 (2 ^ l) := Nat.le_mul_of_pos_right _ (by unfold size2; positivity)
  let ε : Fin m × Fin n ≃ BinaryVector l := Fintype.equivOfCardEq (by simpa using hm)
  obtain ⟨e⟩ : Nonempty (LayeredLayout (m / (4 * (card H * (2 * β)))) H (Fin m) (Fin (n / 4)) ((Bool × Fin β) × Fin n)
      (BinaryVector l)) := Function.Embedding.nonempty_of_card_le (by
    simpa [hm, mul_assoc] using slot_budget_le (m := m) (n := n) (c := card H * (2 * β)) (by omega))
  have hGraphAux : SizeParams H G (Fin m) (Fin (n / 4)) ((Bool × Fin β) × Fin n) (Fin ld × Fin n)
      (m / (4 * (card H * (2 * β)))) (l + 1) (baseWidth (card H) (card G) β ld * n) := by
    refine ⟨by simp; omega, ?_, ?_, ?_⟩
    · rw [Fintype.card_fin]
      exact (Nat.mul_le_mul_right _ (by omega)).trans (Nat.mul_div_le m _)
    · rw [Fintype.card_fin, pow_succ', ← hm]
      exact Nat.mul_le_mul_left _ (Nat.le_mul_of_pos_right _ hnNonneg)
    · have := Nat.le_mul_of_pos_right (card H) hnNonneg
      have := Nat.div_le_self n 4
      simp [baseWidth]
      nlinarith
  have hs := Nat.mul_le_mul_right (2 ^ l * size2 (2 ^ l)) ((Nat.add_le_add_right (Nat.le_add_left _ _) _).trans hK)
  have hs' := Nat.mul_le_mul_left (2 * card G * (2 * β * card H + 1) + 2 * β + 1) hlg
  rw [add_mul, mul_assoc 400404, ← mul_assoc K] at hs
  obtain ⟨R, r1, r2⟩ := use hV hd hWitness hGraphAux ε v₀ i₀ e hc hβ hB (hT _ _) hI
    (p := ⟨C * 2 ^ l / K, (C + b) * 2 ^ l, C' * 2 ^ l / K, K * 2 ^ l * size2 (2 ^ l)⟩)
    (by simpa [← hm] using scaled_budget_le hK0 hC hκ hn) (le_of_eq (by simp only [← hm, Fintype.card_fin]; ring))
    (by simpa [← hm] using div_mul_add_le_mul (n := n) hK0 hC' hκ) (by simp only [Fintype.card_fin]; omega)
  exact ⟨R, r1, fun s v => of_size_le (r2 s v) (by rw [Fintype.card_fin]; omega)⟩

theorem cayley_graph_tensor_realization {k d β ld b K C C' n J : ℕ} {g : Fin d → BinaryVector k} (hd : 0 < d) (hβ : 0 < β)
    (hg : Submodule.span BinaryField (Set.range g) = ⊤) {dec : ∀ (π : Equiv.Perm (BinaryVector k)), DecidablePred
      fun x : BinaryVector k → Fin (2 ^ (β * n)) × Fin (2 ^ (β * n)) => ∀ v, (x v).2 = (x (π v)).1}
    {alpha_add_three_le_two_pow_I_two : DecidableEq (BinaryVector k)} {one_le_second_constant :
        Fintype (BinaryVector k × Fin d)} {scaled_second_constant_le_aux : DecidableEq (BinaryVector k × Fin d)}
    (h : ∀ π : Equiv.Perm (BinaryVector k), HasDyadicApproximation (fun x => @ite _ (∀ v, (x v).2 = (x (π v)).1) (dec π x) 1 0)
      (@IsSignNetwork _ (BinaryVector k × Fin d) Pi.instFintype alpha_add_three_le_two_pow_I_two one_le_second_constant
          scaled_second_constant_le_aux _ (fun p c => cond c (p.1 + g p.2) p.1) fun _ => ld * n)
      J ((C + b) * n) (C' * n) (C * n) (b * n))
    (hK : totalWidth (2 ^ k) d β ld ≤ K) (hC : 1 ≤ C) (hC' : K * (C + b) ≤ C') (hn : 2 * K ≤ n)
    (hIndexJ : J + (3 * (b * n + 1) + 1) ≤ 2 ^ (n / 4)) :
    ∃ φ : (Fin (K * n) → F) → SignType × ℤ, (∀ v, |(φ v).2| ≤ ((C + C' + b) * n : ℕ)) ∧
      ∀ (V : Val) (D j l : ℕ), V.Has2 j φ → (C + C' + b) * n ≤ D → n ∣ 2 ^ l → K * n ≤ 2 ^ l → ∀ q : BinaryVector k,
        ∃ A : SignedSumProduct.DecodeBudget.TranslationFactorFamily (LatticeExpression l) (BinaryVector k) (Fin d) β ld,
          SignedSumProduct.DecodeBudget.IsPermutationFactorization D j ⟨C * 2 ^ l / K, (C + b) * 2 ^ l,
              C' * 2 ^ l / K, K * 2 ^ l * size2 (2 ^ l)⟩
            (fun i => Equiv.addRight (g i)) (· + q) A ∧ ∀ s v, hasCubeInputSize (K * 2 ^ l * size2 (2 ^ l)) (A s v) ∧
          ∀ a, VarsInRange j (j + 1) (A s v a) ∧ norm2 D (A s v a) ≤ 2 ^ (2 * (K * 2 ^ l * size2 (2 ^ l))) := by
  rw [show (Pi.instFintype : Fintype (BinaryVector k)) = piFintype from Subsingleton.elim _ _] at h
  choose B hG hB using fun q : BinaryVector k => exists_signed_digit_expansion (h (.addRight q)) (le_of_eq (add_mul ..))
  let eβ : (Fin β × Fin n → F) ≃ Fin (2 ^ (β * n)) := Fintype.equivFinOfCardEq (by simp)
  obtain ⟨indexMap, hI⟩ : ∃ indexMap : ((Bool × Fin β) × Fin n → F) → Fin (2 ^ (β * n)) × Fin (2 ^ (β * n)),
      ∀ y y', (indexMap y).2 = (indexMap y').1 ↔ ∀ t i, y ((true, t), i) = y' ((false, t), i) :=
    ⟨fun y => (eβ fun p => y ((false, p.1), p.2), eβ fun p => y ((true, p.1), p.2)), fun y y' => by
      simp only [eβ.apply_eq_iff_eq, funext_iff, Prod.forall]⟩
  obtain ⟨nm⟩ : Nonempty (ExpansionTermIndex J (b * n) ↪ (Fin (n / 4) → F)) :=
    Function.Embedding.nonempty_of_card_le (by simpa [add_assoc] using hIndexJ)
  obtain ⟨φ, hPhi11, hSelect2⟩ := exists_tensor_realizing_digit_expansion (D := (C + C' + b) * n) (a := K * n) 0 hB
    (fun q j => edge_dimension_bound_of_factorization (Y := Fin ld × Fin n) (fl := fun i =>
        Equiv.addRight (g i)) (hG q j) (by simp) indexMap) nm
    (by gcongr; omega) (by rw [← add_mul]; gcongr; omega) (by
      unfold totalWidth at hK
      have hnNonneg : 0 < n := by omega
      have h1 := Nat.mul_le_mul_right n
        (show 2 ^ k * (2 ^ k + 1) + 12 + 2 * β * 2 ^ k + 2 * β + 2 * d * ld ≤ K by omega)
      have h2 := Nat.le_mul_of_pos_right (2 ^ k * (2 ^ k + 1)) hnNonneg
      have h3 := Nat.div_le_self n 4
      simp only [Fintype.card_prod, Fintype.card_fin, Fintype.card_bool, Fintype.card_fun, ZMod.card]
      linarith)
  refine ⟨φ, hPhi11, fun V D j l hV hD hm hl q => ?_⟩
  have ok : (of_single j φ).withinBounds D j (j + 1) := fun _ =>
    ⟨le_rfl, j.lt_succ_self, fun v => (hPhi11 v).trans (by exact_mod_cast hD)⟩
  obtain ⟨T, t1, t2, hTSpec⟩ := hSelect2 _ j (single_val_has j φ) q
  obtain ⟨R, r1, r2⟩ := exists_realizing_assignment (V := of_single j φ) ok t1 t2 0 ⟨0, hd⟩ (is_transitive_of_span_top hg) hβ (hB q)
    (toX := fun y v => indexMap fun l => y (v, l)) hTSpec (π := (· + q))
    (fun y => forall_congr' fun v => hI _ _) (by simpa using hK) hC hC' hn hm hl
  exact ⟨R, r1, fun s v => ⟨hasSizeBound.lift' (V := of_single j φ) (fun _ => hV) (r2 s v), fun a =>
    ⟨hasSizeBound.f670928 (V := of_single j φ) (r2 s v) ok fun p => a p.1 p.2,
      hasSizeBound.norm_from_zero_le (V := of_single j φ) (r2 s v) ok fun p => a p.1 p.2⟩⟩⟩

end
end AuxiliaryTheory.SignedSumProduct.GroupTensor
