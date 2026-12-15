/- Reading edition
Defines a commutation condition relative to grading families and uses cancellation across
distinct families to construct products of units with componentwise inverses.
-/

module

public import P.CoordinateModels.A.AffineLineGradingsAndWittExpansions

@[expose] public section

noncomputable section
namespace AuxiliaryTheory.CoordinateModels.AuxiliaryEstimate
open AuxiliaryTheory.PrimeCoordinates
variable {K : Type} [Field K] {M : FiniteRankModel.{0} K}

section Over
variable {Z Z' : Type} {L : Z → GradingRep M} {L' : Z' → GradingRep M} {φ φ' : Compatibility M}

def Over (L : Z → GradingRep M) (φ : Compatibility M) : Prop := ∀ ψ, (∀ z, (L z).commutesWithCalc ψ) → Commute ψ φ

theorem Over.subst_computed_inputs (z : Z) (f : ℝ → K) : Over L ((L z).subst_computed_inputs f) := fun _ h => (h z f).symm
theorem Over.mul (h : Over L φ) (h' : Over L φ') : Over L (φ * φ') := fun ψ hψ => (h ψ hψ).mul_right (h' ψ hψ)
theorem Over.inv2 {u : (Compatibility M)ˣ} (h : Over L u.1) : Over L u⁻¹.1 := fun ψ hψ => (h ψ hψ).units_inv_right

theorem Over.commute_of_cross_cancellation (keep : ∀ z z', (L z).CancelsOnSteps (L' z').up ∧
    (L z).CancelsOnSteps (L' z').down2) (h : Over L φ)
    (h' : Over L' φ') : Commute φ φ' :=
  h' φ fun z' f => h _ fun z => GradingRep.commutesWithCalc_of_cancels (keep z z').1 (keep z z').2 f
end Over

section GroupAction2
variable {p n D : ℕ} [Fact p.Prime] {L : ZMod (p ^ n) → GradingRep M} {c c' : ℝ}

theorem _root_.AuxiliaryTheory.CoordinateModels.WittOperatorExpansion.over (u : WittOperatorExpansion L D c)
    (ξ : WittVector p K) : Over L (u.U ξ).1 :=
  fun ψ h => (u.stabilizer_proj_eq_of_cond_indep ψ h).1 ξ

theorem _root_.AuxiliaryTheory.CoordinateModels.WittOperatorExpansion.stab_of_cellSplit (u :
    WittOperatorExpansion L D c) (ξ : WittVector p K) {T : M.Sub Unit}
    (h : ∀ z, (L z).IsCellSplit T) : Stab (u.U ξ).1 T := ((u.diagonal_equalizer_stable T h).1 ξ).1

theorem _root_.AuxiliaryTheory.CoordinateModels.WittOperatorExpansion.related_inv (u : WittOperatorExpansion L D c)
    (ξ : WittVector p K) {T : M.Sub Unit}
    (h : ∀ z, (L z).IsCellSplit T) : Stab (u.U ξ)⁻¹.1 T := ((u.diagonal_equalizer_stable T h).1 ξ).2

def _root_.AuxiliaryTheory.CoordinateModels.WittOperatorExpansion.mono (u : WittOperatorExpansion L D c) (h :
    c ≤ c') : WittOperatorExpansion L D c' :=
  { u with
    valBound2 := fun ξ ε => (u.valBound2 ξ ε).mono (by gcongr)
    pt := fun z => (u.pt z).mono (by gcongr) }
end GroupAction2

theorem commute_of_stab_compl_ranges {φ e : Compatibility M} (he : e * e = e) (h : Stab φ (endoRange e)) (h' :
    Stab φ (endoRange (1 - e))) :
    Commute φ e := by
  have h₁ : e * (φ * e) = φ * e := (endoRange_le_iff_mul_eq he).1 ((endoRange_mul φ e).trans_le h)
  have h₂ : (1 - e) * (φ * (1 - e)) = φ * (1 - e) :=
    (endoRange_le_iff_mul_eq (IsIdempotentElem.one_sub he)).1 ((endoRange_mul φ _).trans_le h')
  rw [sub_mul, one_mul, sub_eq_self, mul_sub, mul_one, mul_sub, h₁, sub_eq_zero] at h₂
  exact h₂.symm

section Prod
variable {σ : Type}

theorem list_prod_mul_of_cross_commute {A : Type} [Monoid A] {f g : σ → A} (h : ∀ β β', β ≠ β' → Commute (g β) (f β'))
    {l : List σ} (hl : l.Nodup) : (l.map fun β => f β * g β).prod = (l.map f).prod * (l.map g).prod := by
  induction l with
  | nil => simp
  | cons β l ih =>
    obtain ⟨hβ, hl⟩ := List.nodup_cons.1 hl
    have stabilizer_proj_eq_of_cond_indep : Commute (g β) (l.map f).prod := Commute.list_prod_right _ _ fun x hx => by
      obtain ⟨β', hβ', rfl⟩ := List.mem_map.1 hx
      exact h β β' fun e => hβ (e ▸ hβ')
    simp only [List.map_cons, List.prod_cons, ih hl]
    rw [mul_assoc, ← mul_assoc (g β), stabilizer_proj_eq_of_cond_indep.eq, mul_assoc, mul_assoc]

theorem stab_list_prod {f : σ → Compatibility M} {S : M.Sub Unit} (h : ∀ β, Stab (f β) S) (l : List σ) :
    Stab (l.map f).prod S := by
  induction l with
  | nil => exact .one2 S
  | cons β l ih => exact (h β).mul ih

theorem isEigen_list_prod {f : σ → Compatibility M} {x : M.F} {c : ℝ} (h : ∀ β, IsEigen (f β) x x c) (l : List σ) :
    IsEigen (l.map f).prod x x (l.length * c) := by
  induction l with
  | nil => simpa using IsEigen.of_stab fun a => Stab.one2 (x.step a)
  | cons β l ih => simpa [add_mul, add_comm] using (h β).mul ih

variable [Fintype σ]

def orderedProd {A : Type} [Monoid A] (f : σ → A) : A := (Finset.univ.toList.map f).prod

theorem orderedProd_one {A : Type} [Monoid A] : orderedProd (fun _ : σ => (1 : A)) = 1 := by simp [orderedProd]

variable {Z : σ → Type} {L : ∀ β, Z β → GradingRep M}
  (keep : ∀ β β', β ≠ β' → ∀ z z', (L β z).CancelsOnSteps (L β' z').up ∧ (L β z).CancelsOnSteps (L β' z').down2)
include keep

theorem orderedProd_mul_orderedProd {f g : σ → Compatibility M} (hf : ∀ β, Over (L β) (f β)) (hg : ∀ β, Over (L β) (g β)) :
    orderedProd f * orderedProd g = orderedProd fun β => f β * g β :=
  (list_prod_mul_of_cross_commute (fun β β' h => (hg β).commute_of_cross_cancellation (keep β β' h) (hf β')) (Finset.nodup_toList _)).symm

def orderedUnitProd (u : σ → (Compatibility M)ˣ) (hu : ∀ β, Over (L β) (u β).1) : (Compatibility M)ˣ where
  val := orderedProd fun β => (u β).1
  inv := orderedProd fun β => (u β)⁻¹.1
  val_inv := by simp only [orderedProd_mul_orderedProd keep hu fun β => (hu β).inv2, Units.mul_inv, orderedProd_one]
  inv_val := by simp only [orderedProd_mul_orderedProd keep (fun β => (hu β).inv2) hu, Units.inv_mul, orderedProd_one]
end Prod

end AuxiliaryTheory.CoordinateModels.AuxiliaryEstimate
