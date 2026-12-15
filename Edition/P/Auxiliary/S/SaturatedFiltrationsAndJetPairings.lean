/- Reading edition
Defines filtrations of saturated families with finite degree, constructs their evaluations
and jet filtrations, and defines local pairings, integrated degree, generic inner product,
and distance.
-/

module

public import P.Auxiliary.S.SaturatedFamilyJetsAndFunctoriality
public import P.Auxiliary.C.CellSplittingClosureOperators

@[expose] public section

open MeasureTheory Filter Topology Polynomial
open scoped NNReal ENNReal BigOperators
noncomputable section
namespace AuxiliaryTheory
open MetricCone CompleteCATZeroSpace
namespace LocalModels
variable {K : Type} [Field K] {M : FiniteRankModel.{0} K}

def shiftedJetFiltration (z : M.F) (q : ℕ) : Filtration2 (M.Sub (Fin q)) := coordinateFiltration fun i : Fin q => z.translate2 (i : ℕ)
def jetStepSpace (z : M.F) (R : ℕ) : M.Sub (Fin (2 * R)) := productSub fun i : Fin (2 * R) => z.step (R - i)

namespace SaturatedFamily
variable (𝔟 : SaturatedFamily M)
def truncatedLocalPairing (g : Matrix (Fin 2) (Fin 2) K) (z : M.F) (R : ℕ) : ℝ :=
  FiniteRankModel.size2 (M := M) (𝔟.jets g (2 * R) ⊓ jetStepSpace z R) - R * 𝔟.growthRate
def localPairing (g : Matrix (Fin 2) (Fin 2) K) (z : M.F) : ℝ := limUnder atTop fun q : ℕ =>
  (pairing2 (shiftedJetFiltration z q) (Filtration2.indicator2 (𝔟.jets g q)) - pairing2 (shiftedJetFiltration (0 :
      M.F) q) (Filtration2.indicator2 (𝔟.jets g q))) / q
def leadingCoefficientSpace (g : Matrix (Fin 2) (Fin 2) K) (z : M.F) (R j : ℕ) : M.Sub Unit :=
  (𝔟.jets g (2 * R + 1) ⊓ productSub fun i : Fin (2 * R + 1) =>
    z.step (R - i + if (i : ℕ) < j then 1 else 0)).map (coord2 K _ j) ⊔ z.step (R - j + 1)
end SaturatedFamily

def SaturatedFamily.gradedJetSpace (𝔟 : SaturatedFamily M) (g : Matrix (Fin 2) (Fin 2) K) (c : CellDecomposition M) : M.Sub Unit :=
  ⨆ j : Fin (2 * c.R + 1), 𝔟.leadingCoefficientSpace g c.z c.R j ⊓ c.z'.step (j - c.R)

structure SaturatedFiltration (M : FiniteRankModel.{0} K) where
  step : ℝ → SaturatedFamily M
  fin : (Set.range step).Finite
  deg : ∀ a, (step a).HasFiniteDegree
  anti : Antitone step
  left : ∀ a, ∃ ε > 0, ∀ s ∈ Set.Ioc (a - ε) a, step s = step a
  low : ∃ a, step a = SaturatedFamily.const ⊤
  high : ∃ a, step a = SaturatedFamily.const ⊥

namespace SaturatedFiltration
variable (c c' : SaturatedFiltration M)
theorem map_steps_form_filtration {L : Type*} [CompleteValuedLattice L] (f : SaturatedFamily M →
    L) (hf : Monotone f) (ht : f (SaturatedFamily.const ⊤) = ⊤)
    (hb : f (SaturatedFamily.const ⊥) = ⊥) : IsFiltration fun a => f (c.step a) := by
  refine IsFiltration.of_abs_le (fun a b h => hf (c.anti h)) (fun a => ?_) ?_ ?_
  · obtain ⟨ε, hε, h⟩ := c.left a
    exact ⟨ε, hε, fun s hs => by rw [h s hs]⟩
  · obtain ⟨a, h⟩ := c.low; exact ⟨a, by rw [h, ht]⟩
  · obtain ⟨a, h⟩ := c.high; exact ⟨a, by rw [h, hb]⟩
theorem eval_steps_form_filtration (p : K × K) : IsFiltration fun a => (c.step a).eval2 p :=
  c.map_steps_form_filtration (·.eval2 p) (fun _ _ h => SaturatedFamily.eval_mono h p) (SaturatedFamily.eval_const2 _ p)
      (SaturatedFamily.eval_const2 _ p)
def eval2 (p : K × K) : M.F := (c.eval_steps_form_filtration p).toFiltration3
theorem jet_steps_form_filtration (g : Matrix (Fin 2) (Fin 2) K) (hg : g.det ≠ 0) (q : ℕ) : IsFiltration fun a => (c.step a).jets g q :=
  c.map_steps_form_filtration (·.jets g q) (fun _ _ h => SaturatedFamily.jets_mono h g q)
      ((SaturatedFamily.jet_const _ hg q).trans sigmaTensor_top)
    ((SaturatedFamily.jet_const _ hg q).trans sigmaTensor_bot)
def jets (g : Matrix (Fin 2) (Fin 2) K) (hg : g.det ≠ 0) (q : ℕ) : Filtration2 (M.Sub (Fin q)) :=
    (c.jet_steps_form_filtration g hg q).toFiltration3
def degree4 : ℝ := ∫ a, (c.step a).degree4
def genericInner : ℝ := limUnder cofinite fun s : K => pairing2 (c.eval2 (s, 1)) (c'.eval2 (s, 1))
def genericDist : ℝ := √(c.genericInner c + c'.genericInner c' - 2 * c.genericInner c')
def truncatedLocalPairing (g : Matrix (Fin 2) (Fin 2) K) (z : M.F) (R : ℕ) : ℝ :=
  ∫ a, ((c.step a).truncatedLocalPairing g z R - if a < 0 then z.mean2 else 0)
def localPairing (g : Matrix (Fin 2) (Fin 2) K) (z : M.F) : ℝ :=
  ∫ a, ((c.step a).localPairing g z - if a < 0 then z.mean2 else 0)
end SaturatedFiltration

end LocalModels
end AuxiliaryTheory
