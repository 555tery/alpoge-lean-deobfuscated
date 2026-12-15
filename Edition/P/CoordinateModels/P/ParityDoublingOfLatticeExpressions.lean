/- Reading edition
Doubles blocks using odd and even coordinate embeddings, proves compatibility with parity
and lifted weights, and derives closure under a shifted difference construction.
-/

module

public import P.CoordinateModels.R.ReindexingAndWeightedLatticeExpressions
public import P.CoordinateModels.T.TorusConjugatedTransvections

@[expose] public section

open Filter Finsupp
noncomputable section
namespace AuxiliaryTheory.CoordinateModels
open MetricCone AuxiliaryTheory.PrimeCoordinates
variable {p m : ℕ}

def doubleBlock (G : Condition p m) : Condition p m :=
  G.map (reindex2 p m (2 * · + 1) - reindex2 p m (2 * ·)) ⊔ G.map ((p : ZMod (p ^ (m + 1))) • reindex2 p m (2 * ·))

theorem double_block_bot : doubleBlock (⊥ : Condition p m) = ⊥ := by simp [doubleBlock]

theorem double_block_sup (G G' : Condition p m) : doubleBlock (G ⊔ G') = doubleBlock G ⊔ doubleBlock G' := by
  simp only [doubleBlock, Submodule.map_sup]
  exact sup_sup_sup_comm _ _ _ _

def doublingHom (y : LevelVector p m) : LevelVector p m →ₗ[ZMod (p ^ (m + 1))] LevelVector p m :=
  (Finsupp.lapply 0).smulRight (reindex2 p m (2 * · + 1) y) + (Finsupp.lapply 1).smulRight (reindex2 p m (2 * ·) y)

theorem doubling_hom_apply (y v : LevelVector p m) : doublingHom y v = v 0 • reindex2 p m (2 * · + 1) y + v 1 •
    reindex2 p m (2 * ·) y := rfl

theorem map_doubling_hom_eq_double_line (y : LevelVector p m) : (twistedBlock 0 0 1 (-1)).map (doublingHom y) =
    doubleBlock (toFamily2 y) := by
  simp only [twistedBlock, doubleBlock, Submodule.map_sup, Submodule.map_span, Set.image_singleton]
  congr 3
  · simp [doubling_hom_apply, sub_eq_add_neg]
  · simp [doubling_hom_apply, Nat.cast_smul_eq_nsmul]

theorem doubling_hom_respects_parity (y : LevelVector p m) : respectsWeights (doublingHom y) (Finsupp.single (0 :
    ℕ) (1 : ℤ)) fun l => (l % 2 : ℕ) := by
  intro l
  rcases l with _ | _ | l
  · simpa [doubling_hom_apply] using
      map_reindex_le_supported (le_supported_univ ⊤) (fun l _ => show ((2 * l + 1 : ℕ) : ℤ) % 2 = 1 by omega) ⟨y, trivial, rfl⟩
  · simpa [doubling_hom_apply] using
      map_reindex_le_supported (le_supported_univ ⊤) (fun l _ => show (2 : ℤ) ∣ (2 * l : ℕ) by omega) ⟨y, trivial, rfl⟩
  · simp [doubling_hom_apply]

variable [Fact p.Prime] {Ω : FiniteRankModel.{0} (PrimeFieldClosure p)} {κ : ℝ} {X : TorusOrbits m Ω κ}

namespace TorusOrbits.LatticeExpr

theorem double_block_parity {G : Condition p m} (hG : G.FG) : X.LatticeExpr (fun l => (l % 2 : ℕ)) (doubleBlock G) := by
  have base : X.LatticeExpr (Finsupp.single (0 : ℕ) (1 : ℤ)) (twistedBlock 0 0 1 (-1)) :=
    of_base ((Submodule.fg_span_singleton _).sup (Submodule.fg_span_singleton _))
      (X.graded_of_isUnit (Nat.zero_le m) zero_ne_one isUnit_one.neg)
  obtain ⟨s, rfl⟩ := hG
  induction s using Finset.induction_on with
  | empty => simpa [double_block_bot] using map_const_bot
  | insert y s _ ih =>
    rw [Finset.coe_insert, Submodule.span_insert, double_block_sup]
    exact (map_doubling_hom_eq_double_line y ▸ base.map (doubling_hom_respects_parity y)).sup2 ih

theorem double_block_lift_weight {w : ℕ → ℤ} {G : Condition p m} (h : X.LatticeExpr w G) : X.LatticeExpr (fun l =>
    w (l / 2)) (doubleBlock G) := by
  have g₀ : respectsWeights (reindex2 p m (2 * ·)) w fun l => w (l / 2) := respectsWeights_reindex fun l => congrArg w (by omega)
  have g₁ : respectsWeights (reindex2 p m (2 * · + 1)) w fun l => w (l / 2) := respectsWeights_reindex fun l => congrArg w (by omega)
  exact (h.map (g₁.sub2 g₀)).sup2 (h.map (g₀.smul _))

theorem exists_power_series_correction {G : Condition p m} (h : X.LatticeExpr Nat.cast G) :
    X.LatticeExpr Nat.cast (G.map (reindex2 p m (· + 1) - LinearMap.id) ⊔ G.map ((p : ZMod (p ^ (m + 1))) • LinearMap.id)) := by
  have key := (h.double_block_lift_weight.add (double_block_parity h.1)).map (w' := Nat.cast)
    (respectsWeights_reindex (r := fun l => l / 2 + l % 2) fun l => by simp)
  have e₀ : reindex2 p m (fun l => l / 2 + l % 2) ∘ₗ reindex2 p m (2 * ·) = LinearMap.id := reindex_comp_of_leftInverse fun l => by omega
  have e₁ : reindex2 p m (fun l => l / 2 + l % 2) ∘ₗ reindex2 p m (2 * · + 1) = reindex2 p m (· + 1) := by
    rw [reindex_comp]
    exact congrArg _ (funext fun l => show (2 * l + 1) / 2 + (2 * l + 1) % 2 = l + 1 by omega)
  rwa [doubleBlock, Submodule.map_sup, ← Submodule.map_comp, ← Submodule.map_comp, LinearMap.comp_sub,
    LinearMap.comp_smul, e₀, e₁] at key
end TorusOrbits.LatticeExpr
end AuxiliaryTheory.CoordinateModels
