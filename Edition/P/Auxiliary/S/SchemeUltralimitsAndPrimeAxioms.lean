/- Reading edition
Defines bounded valuation families, their ultralimit functionals and the local scheme
axioms governing transformations, additivity, normalization and entropy bounds for prime
defects.
-/

module

public import P.Auxiliary.S.SchemeTypeClassEstimates

@[expose] public section

open Finset Filter Topology
noncomputable section
namespace AuxiliaryTheory.PlanarValuation

instance : slope_one_ingredients.NeBot := ⟨fun h => by
  have h0 : ∀ᶠ _p in slope_one_ingredients, False := h ▸ eventually_bot
  obtain ⟨_, h1⟩ := (eventually_curry_iff.1 h0).exists
  exact h1.exists.elim fun _ h2 => h2⟩

def ingredientsUltrafilter : Ultrafilter (ℕ × ℕ) := Ultrafilter.of slope_one_ingredients

structure BoundedValuationFamily (F : Flat) (I : Finset BinaryIndex) (E : Finset ℝ) where
  Φ : ℕ × ℕ → WeightedValuationBounds (SchemeVertex E)
  flatOfPos : ∀ p, 0 < p.1 → (Φ p).G = Flat.halfSupportIntegral (schemeLabels E p.2 p.1)
  labelRestriction : ∀ p S, (Φ p).g S = F.g fun v : S => schemeLabels E p.2 p.1 v
  le : ∀ p {X : SchemeVertex E → Type} [∀ v, Fintype (X v)] (T : (∀ v, X v) → ℚ), Integral T → T ≠ 0 →
    (Φ p).val T ≤ F.val (mkLabeled T (schemeLabels E p.2 p.1))
  bdd : ∀ {ρ κ : Type} [Fintype ρ] [DecidableEq ρ] [Fintype κ] (s : Scheme2 BinaryIndex ρ κ), s.IsStandard (Local2 I E) →
    ∃ K : ℝ, ∀ᶠ p in slope_one_ingredients, |normalizedSchemeValue (Φ p) s I p.2 p.1| ≤ K

open Classical in
def BoundedValuationFamily.q {F : Flat} {I : Finset BinaryIndex} {E : Finset ℝ} (Φ : BoundedValuationFamily F I E) :
    Functional BinaryIndex := fun {ρ κ} s =>
  if h : Finite ρ ∧ Finite κ then
    haveI := @Fintype.ofFinite ρ h.1
    haveI := @Fintype.ofFinite κ h.2
    limUnder (ingredientsUltrafilter : Filter (ℕ × ℕ)) fun p => normalizedSchemeValue (Φ.Φ p) s I p.2 p.1
  else 0

theorem BoundedValuationFamily.tendsto_score_q {F : Flat} {I : Finset BinaryIndex} {E : Finset ℝ} (Φ :
    BoundedValuationFamily F I E) {ρ κ : Type} [Fintype ρ]
    [DecidableEq ρ] [Fintype κ] {s : Scheme2 BinaryIndex ρ κ} (hs : s.IsStandard (Local2 I E)) :
    Tendsto (fun p => normalizedSchemeValue (Φ.Φ p) s I p.2 p.1) ingredientsUltrafilter (𝓝 (Φ.q s)) := by
  obtain ⟨K, hK⟩ := Φ.bdd s hs
  have hmem : ∀ᶠ p in (ingredientsUltrafilter : Filter (ℕ × ℕ)), normalizedSchemeValue (Φ.Φ p) s I p.2 p.1 ∈ Set.Icc (-K) K :=
    (hK.mono fun _ h => abs_le.1 h).filter_mono (Ultrafilter.of_le _)
  obtain ⟨a, -, ha⟩ := isCompact_Icc.ultrafilter_le_nhds (ingredientsUltrafilter.map _) (le_principal_iff.2 hmem)
  have hfin : Finite ρ ∧ Finite κ := ⟨inferInstance, inferInstance⟩
  rw [BoundedValuationFamily.q, dite_eq_left hfin, Subsingleton.elim (@Fintype.ofFinite ρ hfin.1) ‹_›,
    Subsingleton.elim (@Fintype.ofFinite κ hfin.2) ‹_›]
  exact tendsto_nhds_limUnder ⟨a, ha⟩

section additionLawsExistIff
variable (I : Finset BinaryIndex) (E : Finset ℝ) (f : Functional BinaryIndex)

def IsSchemeMonotone : Prop := ∀ {ρ κ ρ' κ' : Type} [Fintype ρ] [DecidableEq ρ] [Fintype κ] [Fintype ρ'] [DecidableEq ρ']
  [Fintype κ'] (s : Scheme2 BinaryIndex ρ κ) (s' : Scheme2 BinaryIndex ρ' κ') (p : Matrix ρ' ρ ℤ) (p' : Matrix ρ ρ' ℤ)
  (q : Matrix κ κ' ℤ), s.IsStandard (Local2 I E) → s'.IsStandard (Local2 I E) → p * p' = 1 → p' * p = 1 → s'.v = p * s.v * q →
  (∀ i i', q i i' ≠ 0 → s.x i = s'.x i' ∧ s'.β i' ≤ s.β i) → f s' ≤ f s

def IsGlueMonotone : Prop := ∀ {ρ κ ρ' κ' : Type} [Fintype ρ] [DecidableEq ρ] [Fintype κ] [Fintype ρ'] [DecidableEq ρ']
  [Fintype κ'] (s : Scheme2 BinaryIndex ρ κ) (u : Matrix ρ κ' ℤ) (s' : Scheme2 BinaryIndex ρ' κ'), s.IsStandard (Local2 I E) →
  s'.IsStandard (Local2 I E) → (s.glue2 u s').IsStandard (Local2 I E) → f (s.sum2 s') ≤ f (s.glue2 u s')

def IsColumnScaleInvariant (ℓ : ℕ) : Prop := ∀ {ρ κ : Type} [Fintype ρ] [DecidableEq ρ] [Fintype κ] [DecidableEq κ]
  (s : Scheme2 BinaryIndex ρ κ) (i : κ), s.IsStandard (Local2 I E) → (s.scaleColumn i ℓ 1).IsStandard (Local2 I E) →
      f (s.scaleColumn i ℓ 1) = f s

def IsRenamingInvariant : Prop := ∀ {ρ κ ρ' κ' : Type} [Fintype ρ] [DecidableEq ρ] [Fintype κ] [Fintype ρ'] [DecidableEq ρ']
  [Fintype κ'] (s : Scheme2 BinaryIndex ρ κ) (s' : Scheme2 BinaryIndex ρ' κ') (g : Equiv.Perm (Config BinaryIndex)),
      s.IsStandard (Local2 I E) →
  s'.IsStandard (Local2 I E) → Renaming g I → f ((s.mapPaths (PartitionPath.move g)).sum2 s') = f (s.sum2 s')

def IsContextInvariant : Prop := ∀ {ρ κ ρ' κ' : Type} [Fintype ρ] [DecidableEq ρ] [Fintype κ] [Fintype ρ'] [DecidableEq ρ']
  [Fintype κ'] (s : Scheme2 BinaryIndex ρ κ) (s' : Scheme2 BinaryIndex ρ' κ') (I₁ I₂ : Finset BinaryIndex) (x' :
      PartitionPath BinaryIndex),
  s.IsStandard (Local2 I E) → s'.IsStandard (Local2 I E) → s.On2 I₁ → Local2 I E x' → x'.Adapted2 I₂ → Disjoint I₁ I₂ →
  I₁ ⊆ I → I₂ ⊆ I → f ((s.mapPaths fun x => x.add x').sum2 s') = f (s.sum2 s')

def IsShiftCovariant : Prop := ∀ {ρ κ ρ' κ' : Type} [Fintype ρ] [DecidableEq ρ] [Fintype κ] [Fintype ρ'] [DecidableEq ρ']
  [Fintype κ'] (s : Scheme2 BinaryIndex ρ κ) (s' : Scheme2 BinaryIndex ρ' κ') (c : ℝ), s.IsStandard (Local2 I E) →
      s'.IsStandard (Local2 I E) →
  f ((s.withShifts fun i => s.β i + c).sum2 s') = f (s.sum2 s') + Fintype.card ρ * c

def IsSumSubadditive : Prop := ∀ {ρ κ ρ' κ' : Type} [Fintype ρ] [DecidableEq ρ] [Fintype κ] [Fintype ρ'] [DecidableEq ρ']
  [Fintype κ'] (s : Scheme2 BinaryIndex ρ κ) (s' : Scheme2 BinaryIndex ρ' κ'), s.IsStandard (Local2 I E) → s'.IsStandard (Local2 I E) →
  f (s.sum2 s') ≤ f s + f s'

def IsDoubling : Prop := ∀ {ρ κ : Type} [Fintype ρ] [DecidableEq ρ] [Fintype κ] (s : Scheme2 BinaryIndex ρ κ),
  s.IsStandard (Local2 I E) → f (s.sum2 s) = 2 * f s

def IsSumAdditive : Prop := ∀ {ρ κ ρ' κ' : Type} [Fintype ρ] [DecidableEq ρ] [Fintype κ] [Fintype ρ'] [DecidableEq ρ']
  [Fintype κ'] (s : Scheme2 BinaryIndex ρ κ) (s' : Scheme2 BinaryIndex ρ' κ'), s.IsStandard (Local2 I E) → s'.IsStandard (Local2 I E) →
  f (s.sum2 s') = f s + f s'

def IsDiagonalNormalized : Prop := ∀ {ρ : Type} [Fintype ρ] [DecidableEq ρ] (x : ρ → PartitionPath BinaryIndex) (β : ρ → ℝ),
  (∀ j, Local2 I E (x j)) → f (Scheme2.diagonal2 x β) = ∑ j, β j

def IsBoundedAboveBy (J : Functional BinaryIndex) : Prop := ∀ {ρ κ : Type} [Fintype ρ] [DecidableEq ρ] [Fintype κ]
    (s : Scheme2 BinaryIndex ρ κ),
  s.IsStandard (Local2 I E) → f s ≤ J s

def HasDefectEntropyBound (J : Functional BinaryIndex) (P : Finset ℕ) (Δ : ℕ → Functional BinaryIndex) : Prop :=
  ∀ {ρ κ : Type} [Fintype ρ] [DecidableEq ρ] [Fintype κ] (s : Scheme2 BinaryIndex ρ κ), s.IsStandard (Local2 I E) →
    ∀ ε > 0, ∃ sh w, IsSubgradient J s sh ∧ IsTransport s.v sh w ∧
      ∑ ℓ ∈ P, Real.log ℓ * (J s - Δ ℓ s) ≤ transportEntropy s.v w + ε

structure LocalPrimeAxioms (J : Functional BinaryIndex) (ℓ : ℕ) : Prop where
  mono : IsSchemeMonotone I E f
  degree_blockSum_ge : IsGlueMonotone I E f
  prime : IsColumnScaleInvariant I E f ℓ
  move : IsRenamingInvariant I E f
  context : IsContextInvariant I E f
  raise : IsShiftCovariant I E f
  le : IsBoundedAboveBy I E f J
end additionLawsExistIff

end AuxiliaryTheory.PlanarValuation
