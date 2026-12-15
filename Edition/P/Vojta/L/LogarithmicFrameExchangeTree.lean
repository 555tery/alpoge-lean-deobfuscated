/- Reading edition
Computes the logarithmic derivative determinant of a transcendence basis and constructs a
rooted family of frames by replacing successive coordinates with permuted inputs.
-/

module
public import P.Vojta.D.DifferentialModelAssembly

@[expose] public section

noncomputable section
namespace ArithmeticCore.V.Derivations2

theorem coordinate_ne_zero_of_log_jacobian_det {K ι : Type} [Field K] [CharZero K] [Fintype ι] [DecidableEq ι]
    {d : ι → Derivation ℚ K K} {u : ι → K} (h : logJacobianDet d u ≠ 0) (i : ι) : u i ≠ 0 := by
  intro hi
  apply h
  unfold logJacobianDet
  apply Matrix.det_eq_zero_of_column_eq_zero i
  intro a
  simp [hi]

theorem basis_coord_ne_zero (X : DerivationFrame) (i : Fin X.s) : X.T i ≠ 0 := by
  intro h
  have hd := X.dual i i
  rw [h, map_zero] at hd
  simp at hd

theorem logDerivDet_basis_mul_prod_eq_one (X : DerivationFrame) : logJacobianDet X.D X.T * ∏ i, X.T i = 1 := by
  have hdiag : (Matrix.of fun a i => X.D a (X.T i) / X.T i) = Matrix.diagonal fun i => (X.T i)⁻¹ := by
    ext a i
    by_cases h : a = i
    · subst h
      simp [X.dual]
    · simp [X.dual, h]
  unfold logJacobianDet
  rw [hdiag, Matrix.det_diagonal, ← Finset.prod_mul_distrib]
  exact Finset.prod_eq_one fun i _ => inv_mul_cancel₀ (basis_coord_ne_zero X i)

def replaceBasisPrefix (X : DerivationFrame) (u : Fin X.s → X.K) (k : ℕ) : Fin X.s → X.K :=
  fun i => if (i : ℕ) < k then u i else X.T i

theorem logDerivDet_replaceBasisPrefix (X : DerivationFrame) (u : Fin X.s → X.K) (π : Equiv.Perm (Fin X.s)) (k : ℕ) :
    logJacobianDet X.D (replaceBasisPrefix X (u ∘ π) k) = (Matrix.of fun a i : Fin X.s => if (i : ℕ) < k then
      (Matrix.of fun a j => X.D a (u j) / u j) a (π i) else (Matrix.of fun a j => X.D a (X.T j) / X.T j) a i).det := by
  unfold logJacobianDet
  congr 1
  ext a i
  simp only [Matrix.of_apply, replaceBasisPrefix, Function.comp_apply]
  split_ifs <;> rfl

def exchangeTreeFrame (X : DerivationFrame) {B : Type} (ξ : B → Fin X.s → X.K) (π : B → Equiv.Perm (Fin X.s)) :
    Option (B × Fin X.s) → Fin X.s → X.K
  | none => X.T
  | some (b, k) => replaceBasisPrefix X (ξ b ∘ π b) ((k : ℕ) + 1)

def exchangeTreeParent {B : Type} {s : ℕ} : Option (B × Fin s) → Option (B × Fin s)
  | none => none
  | some (b, k) => if (k : ℕ) = 0 then none else some (b, ⟨k - 1, lt_of_le_of_lt (Nat.sub_le _ _) k.isLt⟩)

def exchangeTreeDepth {B : Type} {s : ℕ} : Option (B × Fin s) → ℕ
  | none => 0
  | some (_, k) => (k : ℕ) + 1

def exchangeTreeIndex {B : Type} {s : ℕ} (hs : 0 < s) : Option (B × Fin s) → Fin s
  | none => ⟨0, hs⟩
  | some (_, k) => k

theorem exchange_tree_of_permutation_choice : ExchangeTreeOfMixedDeterminants := by
  intro auxiliary X hs B _ ξ hξ
  have hT : logJacobianDet X.D X.T ≠ 0 := by
    intro h
    have h1 := logDerivDet_basis_mul_prod_eq_one X
    rw [h, zero_mul] at h1
    exact zero_ne_one h1
  choose π hπ using fun b => auxiliary X.K X.s (Matrix.of fun a j => X.D a (ξ b j) / ξ b j)
    (Matrix.of fun a j => X.D a (X.T j) / X.T j) (hξ b) hT
  have hη : ∀ o, logJacobianDet X.D (exchangeTreeFrame X ξ π o) ≠ 0 := by
    rintro (_ | ⟨b, k⟩)
    · exact hT
    · show logJacobianDet X.D (replaceBasisPrefix X (ξ b ∘ π b) ((k : ℕ) + 1)) ≠ 0
      rw [logDerivDet_replaceBasisPrefix]
      exact hπ b _
  refine ⟨Option (B × Fin X.s), inferInstance, exchangeTreeFrame X ξ π, none, exchangeTreeParent, exchangeTreeDepth, exchangeTreeIndex hs, rfl,
    logDerivDet_basis_mul_prod_eq_one X, fun o => ⟨hη o, coordinate_ne_zero_of_log_jacobian_det (hη o), ?_⟩, rfl, ?_, ?_⟩
  · rcases o with _ | ⟨b, k⟩
    · exact Nat.zero_le _
    · exact Nat.succ_le_of_lt k.isLt
  · rintro (_ | ⟨b, k⟩) hNonzero
    · exact absurd rfl hNonzero
    · by_cases hk : (k : ℕ) = 0
      · have hp : exchangeTreeParent (some (b, k)) = none := ite_eq_left hk
        rw [hp]
        refine ⟨Nat.succ_pos _, fun i hi => ?_⟩
        have hik : (i : ℕ) ≠ k := fun h => hi (Fin.ext h)
        have hlt : ¬ (i : ℕ) < (k : ℕ) + 1 := by omega
        show X.T i = if (i : ℕ) < (k : ℕ) + 1 then (ξ b ∘ π b) i else X.T i
        rw [ite_eq_right hlt]
      · have hp : exchangeTreeParent (some (b, k)) =
            some (b, ⟨k - 1, lt_of_le_of_lt (Nat.sub_le _ _) k.isLt⟩) := ite_eq_right hk
        rw [hp]
        refine ⟨?_, fun i hi => ?_⟩
        · show (k : ℕ) - 1 + 1 < (k : ℕ) + 1
          omega
        · have hik : (i : ℕ) ≠ k := fun h => hi (Fin.ext h)
          have hiff : ((i : ℕ) < (k : ℕ) - 1 + 1 ↔ (i : ℕ) < (k : ℕ) + 1) := by omega
          show (if (i : ℕ) < (k : ℕ) - 1 + 1 then (ξ b ∘ π b) i else X.T i) =
            if (i : ℕ) < (k : ℕ) + 1 then (ξ b ∘ π b) i else X.T i
          by_cases h : (i : ℕ) < (k : ℕ) + 1
          · rw [ite_eq_left (hiff.mpr h), ite_eq_left h]
          · rw [ite_eq_right (fun h' => h (hiff.mp h')), ite_eq_right h]
  · intro b
    refine ⟨some (b, ⟨X.s - 1, Nat.sub_lt hs Nat.one_pos⟩), π b, funext fun i => ?_⟩
    have hi : (i : ℕ) < X.s - 1 + 1 := by
      have := i.isLt
      omega
    show (if (i : ℕ) < X.s - 1 + 1 then (ξ b ∘ π b) i else X.T i) = (ξ b ∘ π b) i
    rw [ite_eq_left hi]

end ArithmeticCore.V.Derivations2
