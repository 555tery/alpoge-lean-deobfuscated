/- Reading edition
Constructs a coloring from permutation cycle labels that flips under either of two
fixed-point-free involutions and bounds the size of its verification under pairing
hypotheses.
-/

module

public import P.Auxiliary.C.ConditionalGraphBoundsForPairedValues
public import P.Auxiliary.P.PermutationHittingAndTaggedPairs

@[expose] public section

namespace AuxiliaryTheory.SignedSumProduct.Coloring
open Finset FiniteConstructions Classical
open W (F)
open Comp (DependsOnOneCoord binaryEncode binaryDecode binaryEncode_binaryDecode binaryEncode_lt_two_pow
    binaryEncode_injective binaryEncode_eq_sum)
open Fintype (card)
noncomputable section
attribute [local instance] Val.empty2

variable {ι X CodeBit setFamily : Type} [Fintype X]

def finiteIndex (z : X) : ℕ := Fintype.equivFin X z
lemma finiteIndex_injective : (finiteIndex : X → ℕ).Injective := fun _ _ h => Equiv.injective _ (Fin.ext h)
lemma finiteIndex_lt_card (z : X) : finiteIndex z < card X := Fin.is_lt _

def cycleLabels (ρ : X → X) : X → Fin 3 → ℕ := Classical.epsilon fun a => ∀ y, CycleLabelStep (finiteIndex y) (a (ρ y)) (a y)

lemma cycleLabels_spec (ρ : Equiv.Perm X) : (∀ y i, cycleLabels ρ y i < card X) ∧
    (∀ b : X → Fin 3 → ℕ, (∀ y, CycleLabelStep (finiteIndex y) (b (ρ y)) (b y)) ↔ b = cycleLabels ρ) ∧
    ∀ y z, cycleLabels ρ y 0 = cycleLabels ρ z 0 → ρ.SameCycle y z := by
  obtain ⟨a, -, a1, a2, a3, -⟩ := exists_cycle_labels_and_involutions ρ⁻¹ finiteIndex finiteIndex_injective finiteIndex_lt_card
  have hCycleIffEq : ∀ b : X → Fin 3 → ℕ, (∀ y, CycleLabelStep (finiteIndex y) (b (ρ y)) (b y)) ↔ b = a := fun b => by
    rw [← a2, ρ.surjective.forall (p := fun y => CycleLabelStep (finiteIndex (ρ⁻¹ y)) (b y) (b (ρ⁻¹ y)))]
    simp
  have ok := (hCycleIffEq a).2 rfl
  obtain rfl : cycleLabels ρ = a := (hCycleIffEq _).1
    (Classical.epsilon_spec (p := fun a : X → Fin 3 → ℕ => ∀ y, CycleLabelStep (finiteIndex y) (a (ρ y)) (a y)) ⟨a, ok⟩)
  have start : ∀ n y, cycleLabels ρ y 1 = n → ∃ u, cycleLabels ρ u 1 = 0 ∧ cycleLabels ρ u 0 = cycleLabels ρ y 0 ∧
      ρ.SameCycle u y := fun n => by
    induction n with
    | zero => exact fun y h => ⟨y, h, rfl, .refl ..⟩
    | succ n ih =>
      intro y h
      have := ok y
      unfold CycleLabelStep at this
      obtain ⟨u, u1, hTransBound, twoCoordinateWittTriple⟩ := ih (ρ y) (by omega)
      exact ⟨u, u1, by omega, twoCoordinateWittTriple.of_apply_right⟩
  refine ⟨a1, hCycleIffEq, fun y z h => ?_⟩
  obtain ⟨u, u1, hTransBound, twoCoordinateWittTriple⟩ := start _ y rfl
  obtain ⟨v, v1, v2, v3⟩ := start _ z rfl
  obtain rfl := a3 u v (by omega) (by omega)
  exact twoCoordinateWittTriple.symm.trans v3

omit [Fintype X] in
lemma iterate_comp_ne_first_involution {μ σ : X → X} (hμ : μ.Involutive) (hMuNoFixed : ∀ z, μ z ≠ z) (hSigmaNoFixed : ∀ z,
    σ z ≠ z) (hσ : σ.Involutive)
    (n : ℕ) : ∀ z, (μ ∘ σ)^[n] z ≠ μ z := by
  induction n using Nat.twoStepInduction with
  | zero => exact fun z h => hMuNoFixed z h.symm
  | one => exact fun z h => hSigmaNoFixed z (hμ.injective h)
  | more n ih _ =>
    intro z h
    rw [Function.iterate_succ_apply', Function.iterate_succ_apply] at h
    refine ih ((μ ∘ σ) z) (hσ.injective ?_)
    rw [hμ.injective h, Function.comp_apply, hμ, hσ]

def homogeneous_vanish_of_generic (μ σ : X → X) (z : X) : F := indicator2 (cycleLabels (μ ∘ σ) z 0 < cycleLabels (μ ∘ σ) (μ z) 0)

lemma color_flips_under_both_involutions {μ σ : X → X} (hμ : μ.Involutive) (hMuNoFixed : ∀ z, μ z ≠ z) (hσ :
    σ.Involutive) (hSigmaNoFixed : ∀ z, σ z ≠ z)
    (z : X) : homogeneous_vanish_of_generic μ σ (μ z) = homogeneous_vanish_of_generic μ σ z + 1 ∧
        homogeneous_vanish_of_generic μ σ (σ z) = homogeneous_vanish_of_generic μ σ z + 1 := by
  obtain ⟨-, a2, a3⟩ := cycleLabels_spec (hμ.toPerm * hσ.toPerm)
  have pre : ∀ y, cycleLabels (μ ∘ σ) (μ (σ y)) 0 = cycleLabels (μ ∘ σ) y 0 := fun y => ((a2 _).2 rfl y).1.symm
  have ne : cycleLabels (μ ∘ σ) z 0 ≠ cycleLabels (μ ∘ σ) (μ z) 0 := fun h => by
    obtain ⟨n, -, e⟩ := (a3 _ _ h).exists_pow_eq'
    exact iterate_comp_ne_first_involution hμ hMuNoFixed hSigmaNoFixed hσ n z e
  have := pre (σ z)
  rw [hσ] at this
  simp only [homogeneous_vanish_of_generic, hμ z, pre, ← this]
  rcases ne.lt_or_gt with l | l <;> simp [l, l.not_gt, CharTwo.add_self_eq_zero]

lemma label_step_plain_size_bound [Nonempty ι] {w e : ℕ} (he : e < 2 ^ w) {a b : (ι → F) → Fin 3 × Fin w →
    F} (ha : ∀ i, DependsOnOneCoord (a · i))
    (hb : ∀ i, DependsOnOneCoord (b · i)) : hasPlainSizeBound (400 * (w + 1)) fun x =>
      indicator2 (CycleLabelStep e (fun i => binaryEncode fun t => b x (i, t)) fun i => binaryEncode fun t => a x (i, t)) := by
  have v : DependsOnOneCoord fun z : ι ⊕ Unit → F => z (.inr ()) := .coord3 _
  have z : ∀ i : Fin w, DependsOnOneCoord fun _ : ι ⊕ Unit → F => (0 : Fin w → F) i := fun _ => .const _
  have c : ∀ i : Fin w, DependsOnOneCoord fun _ : ι ⊕ Unit → F => binaryDecode w e i := fun _ => .const _
  have A := fun i t => (ha (i, t)).reindex2 (κ := ι ⊕ Unit) Sum.inl
  have B := fun i t => (hb (i, t)).reindex2 (κ := ι ⊕ Unit) Sum.inl
  have test := circuit_ite v (indicator_and (binary_add_circuit w (B 1) z (A 1) (.const 1)) (binary_add_circuit w
      (A 2) z (B 2) (.const 1)))
    (indicator_and (binary_add_circuit w c z (A 0) (.const 0)) (indicator_and (binary_add_circuit w z z (A 1)
        (.const 0)) (binary_add_circuit w z z (B 2) (.const 0))))
  simp only [ite_indicator_eq] at test
  refine of_size_le (elim_unique_witness (indicator_and (indicator_and (binary_add_circuit w (B 0) z (A 0)
      (.const 0)) (SignedSumProduct.Carry2.binary_lt_with_carry w (A 0) c (.const 0) v)) test)
    (fun x _ => indicator2 (binaryEncode (fun t => a x (0, t)) < e)) fun x u => ?_) (by simp; omega)
  have z0 : binaryEncode (0 : Fin w → F) = 0 := by simp [binaryEncode_eq_sum]
  simp only [Sum.elim_inl, Sum.elim_inr, z0, binaryEncode_binaryDecode he, ZMod.val_zero, ZMod.val_one, add_zero, zero_ne_one, and_false,
    or_false, funext_iff, Unique.forall_iff, eq_indicator_iff_one_iff, CycleLabelStep]
  eta_reduce
  generalize (binaryEncode fun t => a x (0, t)) = a0, (binaryEncode fun t => a x (1, t)) = a1, (binaryEncode fun t => a x (2, t)) = a2,
    (binaryEncode fun t => b x (0, t)) = base_specialization, (binaryEncode fun t => b x (1, t)) = b1,
        (binaryEncode fun t => b x (2, t)) = b2, (u () = 1) = g
  clear test
  grind

lemma color_verification_size_bound [Fintype CodeBit] [Fintype setFamily] {w : ℕ} (hX : card X < 2 ^ w) {T : (ι → F) → X → CodeBit → F}
    {S : (ι → F) → X → setFamily → F} {r r' o : (ι → F) → X → F} (hT : ∀ z k, DependsOnOneCoord (T · z k)) (hS : ∀ z k,
        DependsOnOneCoord (S · z k))
    (hr : ∀ z, DependsOnOneCoord (r · z)) (hr' : ∀ z, DependsOnOneCoord (r' · z)) (ho : ∀ z,
        DependsOnOneCoord (o · z)) (μ σ : (ι → F) → X → X) :
    SubmoduleModel (fun x => SquareMatrix (T x) (r x) (μ x) ∧ SquareMatrix (S x) (r' x) (σ x))
      (20000 * card X * (card CodeBit + card setFamily + w + 1) * (w + 2) ^ 2) fun x => ∀ z, o x z =
          homogeneous_vanish_of_generic (μ x) (σ x) z := by
  rcases isEmpty_or_nonempty X with _ | ⟨⟨z₀⟩⟩
  · exact ⟨_, representable_one, fun x _ => by simp⟩
  have : Nonempty ι := ⟨(ho z₀).choose⟩
  let U := fun (n : Fin 3) (x : ι ⊕ Fin 3 × X × Fin 3 × Fin w → F) z i => x (.inr (n, z, i))
  have u : ∀ n z i, DependsOnOneCoord (U n · z i) := fun _ _ _ => .coord3 _
  have f1 := paired_values_conditional_size hX.le (fun z k => (hT z k).reindex2 Sum.inl) (fun z => (hr z).reindex2 Sum.inl) (u 0) (u 1)
    fun x => μ fun i => x (.inl i)
  have f2 := paired_values_conditional_size hX.le (fun z k => (hS z k).reindex2 Sum.inl) (fun z => (hr' z).reindex2 Sum.inl) (u 1) (u 2)
    fun x => σ fun i => x (.inl i)
  have hEndpointAux := indicator_forall fun z => indicator_and (label_step_plain_size_bound
      ((finiteIndex_lt_card z).trans hX) (u 0 z) (u 2 z))
    (SignedSumProduct.Carry2.binary_lt_with_carry w (fun t => u 0 z (0, t)) (fun t => u 1 z (0, t)) (.const 0) ((ho z).reindex2 Sum.inl))
  refine (SubmoduleModel.elim ((f1.mono le_rfl (fun _ h => h.1) fun _ _ => .rfl).and_intro ((f2.mono le_rfl (fun _ h => h.1.2)
    fun _ _ => .rfl).and_intro (SubmoduleModel.of_dist_le2 hEndpointAux fun _ _ => .rfl))) (fun x t =>
        binaryDecode w (cycleLabels (μ x ∘ σ x)
      (![t.2.1, μ x t.2.1, μ x (σ x t.2.1)] t.1) t.2.2.1) t.2.2.2) fun x b h => ?_).mono ?_ (fun _ h => h)
    fun _ _ => .rfl
  swap
  · simp only [Fintype.card_prod, Fintype.card_fin]
    generalize card X = n, card CodeBit = k, card setFamily = k'
    have a : n * (w + 1) * 1 ≤ n * (w + 1) * (w + 2) ^ 2 := Nat.mul_le_mul_left _ (Nat.pow_pos (by omega))
    nlinarith [Nat.zero_le (n * w), Nat.zero_le (n * k * (w + 2) ^ 2), Nat.zero_le (n * k' * (w + 2) ^ 2),
      Nat.zero_le (n * w * (w + 2) ^ 2), Nat.zero_le (n * (w + 2) ^ 2)]
  obtain ⟨a1, a2, -⟩ := cycleLabels_spec (Function.Involutive.toPerm _ h.1.pairing_involutive *
      Function.Involutive.toPerm _ h.2.pairing_involutive)
  have hRecovery2 : ∀ y i, binaryEncode (binaryDecode w (cycleLabels (μ x ∘ σ x) y i)) = cycleLabels (μ x ∘ σ x) y i :=
      fun y i => binaryEncode_binaryDecode ((a1 y i).trans hX)
  simp only [U, Sum.elim_inl, Sum.elim_inr, zero_ne_one, and_false, or_false, homogeneous_vanish_of_generic, eq_indicator_iff_one_iff]
  refine ⟨fun ⟨h1, h2, h3⟩ => ?_, fun ⟨h1, h2⟩ => ?_⟩
  · have e1 : ∀ z i, b (1, z, i) = b (0, μ x z, i) := fun z => congrFun (h1 z)
    have e2 : ∀ z i, b (2, z, i) = b (0, μ x (σ x z), i) := fun z i => (congrFun (h2 z) i).trans (e1 _ i)
    have e0 : ∀ z i, binaryEncode (fun t => b (0, z, i, t)) = cycleLabels (μ x ∘ σ x) z i := congrFun₂
      ((a2 fun z i => binaryEncode fun t => b (0, z, i, t)).1 fun z => by
        have := (h3 z).1
        simp only [e2] at this
        exact this)
    refine ⟨funext fun ⟨n, z, i, t⟩ => ?_, fun z => by simpa only [e1, e0] using (h3 z).2⟩
    fin_cases n
    exacts [congrFun (eq_binaryDecode_of_encode_eq (e0 z i)) t, (e1 ..).trans (congrFun (eq_binaryDecode_of_encode_eq (e0 _ i)) t),
      (e2 ..).trans (congrFun (eq_binaryDecode_of_encode_eq (e0 _ i)) t)]
  · subst h1
    refine ⟨fun _ => rfl, fun _ => rfl, fun z => ?_⟩
    simp only [Matrix.cons_val, hRecovery2]
    exact ⟨(a2 _).2 rfl z, h2 z⟩

end
end AuxiliaryTheory.SignedSumProduct.Coloring
