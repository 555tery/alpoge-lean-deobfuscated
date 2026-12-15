/- Reading edition
Bounds the effect of adding locally determined labels on the exponential functional and
derives a reverse bound under a transitive group action preserving weights and coordinate
fibers.
-/

module

public import P.Auxiliary.W.WeightedConfigurationRepresentations

@[expose] public section

open Finset
noncomputable section
namespace AuxiliaryTheory.PlanarValuation.GaussianLimit
open Flat (halfSupportIntegral)

variable {S M Q : Type} [Fintype S] [Fintype M] [Fintype Q] [DecidableEq Q] {μ : S → ℚ} {a : WeightedTensor}
  {φ : S → ∀ v, a.X v} (F : Flat) {G : ℝ}

theorem HasWeightedRepresentation.ex_extension_le [Nonempty M] (ha : HasWeightedRepresentation a μ φ) (component2 : S →
    M) {U : Type} [Fintype U] [DecidableEq U]
    [Nonempty U] (y₀ : U → EuclideanPlane) (hk : ∀ u, DeterminesAt a φ (y₀ u) component2) (q : Q → EuclideanPlane) (hG : 0 < G) :
    (ext a μ φ component2 q).ex F G ≤
      a.ex F G * Real.exp ((halfSupportIntegral (Sum.elim y₀ q) - halfSupportIntegral y₀) * Real.log (Fintype.card M) / G) := by
  classical
  obtain ⟨u₀⟩ := ‹Nonempty U›
  let a₁ := ext a μ φ component2 y₀
  have h₁ : HasWeightedRepresentation a₁ μ (extensionEncoding a μ φ component2 y₀) := extension_representation component2 y₀
  have hle : a₁.ex F G ≤ a.ex F G := by
    refine (h₁.commutant_bound_of_pow_sub ha ?_ fun s => (upper_stack_extension_encoding component2 y₀ s).le).ex_le F hG
    rintro (v | u)
    exacts [determines_coordinate v, hk u]
  let T : Finset a₁.V := univ.map ⟨Sum.inr, Sum.inr_injective⟩
  let c : ∀ v, a₁.X v → M := Sum.rec (fun _ _ => Classical.arbitrary M) fun _ m => m
  have hT : ∀ v ∈ T, ∃ u, v = .inr u := fun v hWitness => by
    obtain ⟨u, -, rfl⟩ := mem_map.1 hWitness
    exact ⟨u, rfl⟩
  have hmem : ∀ u, (.inr u : a₁.V) ∈ T := fun u => mem_map.2 ⟨u, mem_univ u, rfl⟩
  have hNext : a₁.LabelsAgreeOnSupport T c := fun x hx u hu v hWitness => by
    obtain ⟨s, rfl⟩ := h₁.exists_preimage_of_ne_zero hx
    obtain ⟨u, rfl⟩ := hT u hu
    obtain ⟨v, rfl⟩ := hT v hWitness
    rfl
  have hrange : Set.range (fun v : T => a₁.y v) = Set.range y₀ := by
    ext p
    refine ⟨?_, fun ⟨u, hu⟩ => ⟨⟨.inr u, hmem u⟩, hu⟩⟩
    rintro ⟨⟨v, hWitness⟩, rfl⟩
    obtain ⟨u, rfl⟩ := hT v hWitness
    exact ⟨u, rfl⟩
  have hSpec3 := WeightedTensor.ex_copy_label_le F a₁ T c hNext (hmem u₀) q hG
  rw [halfSupport_congr_range _ y₀ hrange, halfSupport_congr_range _ (Sum.elim y₀ q)
    (by rw [Set.Sum.elim_range, Set.Sum.elim_range, hrange])] at hSpec3
  have hExtensionRelation : (ext a μ φ component2 q).Reaches (a₁.diagonalColorTensor (.inr u₀) (c (.inr u₀)) q) := by
    refine (extension_representation component2 q).commutant_bound_of_pow_sub (h₁.diagonalColorTensor _ _ q) ?_ fun s =>
      ((upper_stack_extension_encoding component2 q s).trans ((upper_stack_attach_copies _ _ q s).trans
          (upper_stack_extension_encoding component2 y₀ s)).symm).le
    rintro (v | p) s s' h
    exacts [h (.inl (.inl v)) rfl, h (.inr p) rfl]
  exact (hExtensionRelation.ex_le F hG).trans (hSpec3.trans (mul_le_mul_of_nonneg_right hle (Real.exp_nonneg _)))

section action
variable {Γ I : Type} [Group Γ] [MulAction Γ M]

omit [Fintype M] in
theorem exists_perm_action_of_stable_fibers {X : Type} (f : I × M → X)
    (hf : ∀ (g : Γ) s s', f s = f s' → f (s.1, g • s.2) = f (s'.1, g • s'.2)) :
    ∃ ρ : Γ →* Equiv.Perm X, (∀ g s, ρ g (f s) = f (s.1, g • s.2)) ∧ ∀ g x, (∀ s, x ≠ f s) → ρ g x = x := by
  classical
  let act : Γ → X → X := fun g x => if h : ∃ s, x = f s then f (h.choose.1, g • h.choose.2) else x
  have h1 : ∀ g s, act g (f s) = f (s.1, g • s.2) := fun g s => by
    have h : ∃ s', f s = f s' := ⟨s, rfl⟩
    exact (dite_eq_left h).trans (hf g _ _ h.choose_spec.symm)
  have h0 : ∀ g x, (∀ s, x ≠ f s) → act g x = x := fun g x hx => dite_eq_right (not_exists.2 hx)
  let : MulAction Γ X :=
    { smul := act
      one_smul := fun x => by
        by_cases hx : ∃ s, x = f s
        · obtain ⟨s, rfl⟩ := hx
          exact (h1 1 s).trans (by rw [one_smul])
        · exact h0 1 x (not_exists.1 hx)
      mul_smul := fun g g' x => by
        change act (g * g') x = act g (act g' x)
        by_cases hx : ∃ s, x = f s
        · obtain ⟨s, rfl⟩ := hx
          rw [h1, h1, h1, mul_smul]
        · rw [h0 g' x (not_exists.1 hx), h0 g x (not_exists.1 hx), h0 _ x (not_exists.1 hx)] }
  exact ⟨MulAction.toPermHom Γ X, h1, h0⟩

theorem HasWeightedRepresentation.le_ex_extension_of_transitive_action [MulAction.IsPretransitive Γ M] [Fintype I]
    {μ : I → ℚ} {φ : I × M → ∀ v, a.X v}
    (ha : HasWeightedRepresentation a (fun s => μ s.1) φ)
    (hφ : ∀ v (g : Γ) s s', φ s v = φ s' v → φ (s.1, g • s.2) v = φ (s'.1, g • s'.2) v)
    (hw : ∀ v (g : Γ) s, a.wt v (φ (s.1, g • s.2) v) = a.wt v (φ s v)) (v₀ : a.V)
    (hk : DeterminesAt a φ (a.y v₀) Prod.snd) (q : Q → EuclideanPlane) (hG : 0 < G) :
    a.ex F G * Real.exp ((halfSupportIntegral (Sum.elim a.y q) - halfSupportIntegral a.y) * Real.log (Fintype.card M) / G) ≤
      (ext a (fun s => μ s.1) φ Prod.snd q).ex F G := by
  classical
  rcases isEmpty_or_nonempty I with hI | ⟨⟨i₀⟩⟩
  · rw [ha.ex_eq_zero_of_empty, zero_mul]
    exact WeightedTensor.ex_nonneg F G _
  let y₀ : Unit → EuclideanPlane := fun _ => a.y v₀
  let a₁ := ext a (fun s => μ s.1) φ Prod.snd y₀
  let φ₁ := extensionEncoding a (fun s => μ s.1) φ Prod.snd y₀
  have h₁ : HasWeightedRepresentation a₁ (fun s => μ s.1) φ₁ := extension_representation _ y₀
  have hle : a.ex F G ≤ a₁.ex F G :=
    (ha.commutant_bound_of_pow_sub h₁ (fun v => (determines_coordinate v).ext _ _) fun s =>
        (upper_stack_extension_encoding _ y₀ s).ge).ex_le F hG
  have hφ₁ : ∀ v (g : Γ) s s', φ₁ s v = φ₁ s' v → φ₁ (s.1, g • s.2) v = φ₁ (s'.1, g • s'.2) v := by
    rintro (v | u) g s s' h
    exacts [hφ v g s s' h, congrArg (g • · : M → M) h]
  choose ρ hρ hRhoLeLam using fun v => exists_perm_action_of_stable_fibers (fun s => φ₁ s v) (hφ₁ v)
  have hT : ∀ g x, a₁.T (fun v => ρ v g (x v)) = a₁.T x := fun g x => by
    rw [h₁, h₁, ← ((Equiv.refl I).prodCongr (MulAction.toPerm g)).sum_comp]
    refine sum_congr rfl fun s _ => congrArg (fun p => @ite ℚ p (Classical.propDecidable p) (μ s.1) 0) (propext ?_)
    exact ⟨fun h => funext fun v => (ρ v g).injective ((congrFun h v).trans (hρ v g s).symm),
      fun h => funext fun v => h ▸ hρ v g s⟩
  have hwt : ∀ v g x, a₁.wt v (ρ v g x) = a₁.wt v x := fun v g x => by
    by_cases hx : ∃ s, x = φ₁ s v
    · obtain ⟨s, rfl⟩ := hx
      rw [hρ]
      rcases v with v | u
      exacts [hw v g s, rfl]
    · rw [hRhoLeLam v g x (not_exists.1 hx)]
  have hC := WeightedTensor.le_ex_copy_label_of_transitive F a₁ ρ hT hwt (.inr ()) (fun m : M => m) (fun g m =>
      hρ (.inr ()) g (i₀, m)) q hG
  have hrange : Set.range a₁.y = Set.range a.y := by
    refine (Set.Sum.elim_range _ _).trans (Set.union_eq_left.2 ?_)
    rintro _ ⟨u, rfl⟩
    exact ⟨v₀, rfl⟩
  rw [halfSupport_congr_range a₁.y a.y hrange, halfSupport_congr_range (Sum.elim a₁.y q) (Sum.elim a.y q)
    (by rw [Set.Sum.elim_range, Set.Sum.elim_range, hrange])] at hC
  have hExtensionRelation : (a₁.diagonalColorTensor (.inr ()) (fun m : M => m) q).Reaches (ext a (fun s => μ s.1) φ Prod.snd q) := by
    refine (h₁.diagonalColorTensor _ _ q).commutant_bound_of_pow_sub (extension_representation _ q) ?_ fun s =>
      (((upper_stack_attach_copies _ _ q s).trans (upper_stack_extension_encoding _ y₀ s)).trans
          (upper_stack_extension_encoding _ q s).symm).le
    rintro ((v | u) | p)
    exacts [(determines_coordinate v).ext _ _, hk.ext _ _, extension_determines_label _ q p]
  exact (mul_le_mul_of_nonneg_right hle (Real.exp_nonneg _)).trans (hC.trans (hExtensionRelation.ex_le F hG))

end action
end AuxiliaryTheory.PlanarValuation.GaussianLimit
