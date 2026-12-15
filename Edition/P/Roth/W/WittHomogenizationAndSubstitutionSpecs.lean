/- Reading edition
Defines homogenized Witt variables and specifies monomial support, slot degrees,
homogeneity under Teichmüller scaling, and cancellation of inverse matrix substitutions.
-/

module
public import P.Roth.W.WittRelationIdealDefinitions

@[expose] public section

noncomputable section
namespace ArithmeticCore.Roth2.Subspace2
open AuxiliaryTheory AuxiliaryTheory.CoordinateModels.WittPolynomials MvPolynomial

def cofactorFamily (p : ℕ) [Fact p.Prime] (K : Type) [Field K] (m N : ℕ) :
    CoordinateFamily p (Fin N) (CoordPolynomial K fun _ : Fin (N + 1) => m + 1) :=
  fun i => teichmullerCofactor p (m + 1) (wittVariables p (fun _ : Fin (N + 1) => m + 1) K 0) *
    wittVariables p (fun _ : Fin (N + 1) => m + 1) K i.succ

def WittLinearCombinationSupportWeight : Prop :=
  ∀ (p : ℕ) [Fact p.Prime] (K : Type) [Field K] (ι : Type) (n : ℕ) (β : Type) [Fintype β]
    (c : β → WittVector p K) (l : β → ι), ∀ j < n,
    ∀ a ∈ ((∑ b, WittVector.map (C : K →+* CoordPolynomial K fun _ : ι => n) (c b) *
        wittVariables p (fun _ : ι => n) K (l b)).coeff j).support,
      (∀ v ∈ a.support, v.1.1 ∈ Set.range l) ∧ indexWeight p 1 a = (p : ℝ) ^ (j + 1) / (p : ℝ) ^ n

def CofactorFamilySlotDegrees : Prop :=
  ∀ (p : ℕ) [Fact p.Prime] (K : Type) [Field K] [CharP K p] (m N : ℕ) (i : Fin N), ∀ j < m + 1,
    ∀ a ∈ ((cofactorFamily p K m N i).coeff j).support,
      slotDegree p a 0 = m * p ^ j ∧ slotDegree p a i.succ = p ^ j ∧ ∀ k : Fin N, k ≠ i → slotDegree p a k.succ = 0

def WittLinearRelationSupportDegrees : Prop :=
  ∀ (p : ℕ) [Fact p.Prime] (K : Type) [Field K] (ι : Type) [DecidableEq ι] (n N : ℕ) (c : Fin N → WittVector p K)
    (u e : ι) (y : Fin N → ι), u ≠ e → (∀ k, y k ≠ u ∧ y k ≠ e) → Function.Injective y → ∀ j < n,
    ∀ a ∈ ((wittVariables p (fun _ : ι => n) K u - wittVariables p (fun _ : ι => n) K e *
        ∑ k, WittVector.map (C : K →+* CoordPolynomial K fun _ : ι => n) (c k) * wittVariables p (fun _ : ι =>
            n) K (y k)).coeff j).support,
      (∀ v ∈ a.support, v.1.1 = u ∨ v.1.1 = e ∨ v.1.1 ∈ Set.range y) ∧
      slotDegree p a u + slotDegree p a e = p ^ j ∧ slotDegree p a u + ∑ k, slotDegree p a (y k) = p ^ j

def ExactWeightTeichmullerScaling : Prop :=
  ∀ (p : ℕ) [Fact p.Prime] (K : Type) [Field K] (N m : ℕ) (P : CoordPolynomial K fun _ : Fin N => m + 1) (γ : ℝ),
    P ∈ exactWeight p (fun _ : Fin N => m + 1) K 1 γ → ∃ W : ℕ, (P ≠ 0 → (W : ℝ) = γ * (p : ℝ) ^ m) ∧
      ∀ (S : Type) [CommRing S] [Algebra K S] (z : CoordinateFamily p (Fin N) S) (x : S),
        ev K (fun _ : Fin N => m + 1) (fun i => WittVector.teichmuller p x * z i) P =
          x ^ W * ev K (fun _ : Fin N => m + 1) z P

def InverseMatrixActionCancellation : Prop :=
  ∀ (p : ℕ) [Fact p.Prime] (K : Type) [Field K] [CharP K p] (m N : ℕ) (CompatibleReduction : Matrix (Fin N) (Fin N) (WittVector p K)),
    CompatibleReduction.det.coeff 0 ≠ 0 → ∀ (S : Type) [CommRing S] [Algebra K S] (z : CoordinateFamily p (Fin N) S)
      (P : CoordPolynomial K fun _ : Fin N => m + 1),
      ev K (fun _ : Fin N => m + 1) (fun i => ∑ j, WittVector.map (algebraMap K S) (CompatibleReduction i j) * z j)
          (ev K (fun _ : Fin N => m + 1) (matrixWittFamily p K m N CompatibleReduction⁻¹) P) = ev K (fun _ : Fin N => m + 1) z P

end ArithmeticCore.Roth2.Subspace2
