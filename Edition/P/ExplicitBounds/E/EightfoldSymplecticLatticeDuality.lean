/- Reading edition
Uses fourfold matrix actions and symplectic duality to establish an eightfold lattice
self-duality criterion and derive a level-eight congruence for compatible torsion actions.
-/

import Mathlib.NumberTheory.SumFourSquares
import P.ExplicitBounds.G.GaloisLiftsOfThetaAndPairingData

section
open ArithBounds.Embedding6 ArithBounds.CoordinateBoundParameters
open Matrix Module
noncomputable section
namespace ArithBounds.AbelianVariety2.Abelian2

variable {K M : AlgebraicIntermediateField} {A B C : AbelianVariety4 K} {e : RationalAlgebraicClosure →+* ℂ} {ε : ℚ →
    RationalAlgebraicClosure} {g : ℕ} {π : RationalCoordinatePair (Fin g) →+ AlgebraicPoints2 A}
variable {n : Type} [Fintype n] [DecidableEq n]

abbrev EightfoldIndex (n : Type) : Type := Σ _ : Fin 8, n

def PairsIntegrallyWith (L : AddSubgroup (RationalCoordinatePair n)) (a : RationalCoordinatePair n) : Prop :=
  ∀ b ∈ L, ∃ z : ℤ, rationalSymplecticPairing a b = z

structure IsEightfoldSymplecticChange (L : AddSubgroup (RationalCoordinatePair n))
    (T : RationalCoordinatePair (EightfoldIndex n) ≃ₗ[ℚ] RationalCoordinatePair (EightfoldIndex n)) (l : ℕ) : Prop where
  sp : ∀ a b, rationalSymplecticPairing (T a) (T b) = rationalSymplecticPairing a b
  ne : l ≠ 0
  low : ∀ a, (∀ i, rationalBlockProjection i (T a) ∈ L) → a ∈ integerLattice2 _
  up : ∀ a ∈ integerLattice2 _, ∀ i, l • rationalBlockProjection i (T a) ∈ L
  keep : ∀ y : RationalCoordinatePair n →ₗ[ℚ] RationalCoordinatePair n, (∀ a ∈ L, y a ∈ L) →
    (∀ a, PairsIntegrallyWith L a → PairsIntegrallyWith L (y a)) →
    ∀ a ∈ integerLattice2 _, T.symm (blockDiagonalMap (fun _ : Fin 8 => y) (T a)) ∈ integerLattice2 _

def integerSubgroup2 : AddSubgroup ℚ where
  carrier := {x | ∃ z : ℤ, x = z}
  zero_mem' := ⟨0, by simp⟩
  add_mem' := fun ⟨a, p⟩ ⟨b, q⟩ => ⟨a + b, by rw [p, q, Int.cast_add]⟩
  neg_mem' := fun ⟨a, p⟩ => ⟨-a, by rw [p, Int.cast_neg]⟩

def symplecticDual (L : AddSubgroup (RationalCoordinatePair n)) : AddSubgroup (RationalCoordinatePair n) where
  carrier := {a | ∀ b ∈ L, ratSymplecticLinearMap n a b ∈ integerSubgroup2}
  zero_mem' := fun _ _ => by rw [map_zero]; exact zero_mem _
  add_mem' := fun p q b m => by rw [map_add]; exact add_mem (p b m) (q b m)
  neg_mem' := fun p b m => by rw [map_neg]; exact neg_mem (p b m)

def fourfoldMatrixAction (A : Matrix (Fin 4) (Fin 4) ℤ) :
    (Fin 4 → RationalCoordinatePair n) →ₗ[ℚ] Fin 4 → RationalCoordinatePair n :=
  LinearMap.pi fun i => ∑ j, A i j • LinearMap.proj j

def fourfoldPairing : (Fin 4 → RationalCoordinatePair n) →ₗ[ℚ] (Fin 4 → RationalCoordinatePair n) →ₗ[ℚ] ℚ :=
  ∑ i, (ratSymplecticLinearMap n).compl₁₂ (LinearMap.proj i) (LinearMap.proj i)

section
variable {G G' : AddSubgroup (RationalCoordinatePair n)} {u v : Fin 4 → RationalCoordinatePair n}

theorem fourfold_matrix_action_apply (A : Matrix (Fin 4) (Fin 4) ℤ) (u : Fin 4 → RationalCoordinatePair n) (i) :
    fourfoldMatrixAction A u i = ∑ j, A i j • u j := by
  simp [fourfoldMatrixAction]

theorem fourfold_pairing_apply (u v : Fin 4 → RationalCoordinatePair n) :
    fourfoldPairing u v = ∑ i, ratSymplecticLinearMap n (u i) (v i) := by
  simp [fourfoldPairing]

theorem fourfold_pairing_skew (u v : Fin 4 → RationalCoordinatePair n) :
    fourfoldPairing u v = -fourfoldPairing v u := by
  rw [fourfold_pairing_apply, fourfold_pairing_apply, ← Finset.sum_neg_distrib]
  exact Finset.sum_congr rfl fun i _ => rat_symplectic_form_skew _ _

theorem fourfold_pairing_transpose (A : Matrix (Fin 4) (Fin 4) ℤ) (u v : Fin 4 →
    RationalCoordinatePair n) :
    fourfoldPairing u (fourfoldMatrixAction A v) = fourfoldPairing (fourfoldMatrixAction Aᵀ u) v := by
  simp only [fourfold_pairing_apply, fourfold_matrix_action_apply, map_sum, map_zsmul, LinearMap.sum_apply,
    LinearMap.smul_apply,
    transpose_apply]
  exact Finset.sum_comm

theorem fourfold_action_comp_of_mul_scalar {A A' : Matrix (Fin 4) (Fin 4) ℤ} {s : ℤ}
    (h : A * A' = s • 1)
    (u : Fin 4 → RationalCoordinatePair n) : fourfoldMatrixAction A (fourfoldMatrixAction A' u) = s • u := by
  funext i
  have : ∀ k, ∑ j, A i j * A' j k = if i = k then s else 0 := fun k => by
    simpa [Matrix.mul_apply, Matrix.one_apply] using congrFun (congrFun h i) k
  simp only [fourfold_matrix_action_apply, Finset.smul_sum, smul_smul]
  rw [Finset.sum_comm]
  simp only [← Finset.sum_smul, this]
  simp

theorem fourfold_action_mem_subgroup (A : Matrix (Fin 4) (Fin 4) ℤ) (h : ∀ i, u i ∈ G) (i) :
    fourfoldMatrixAction A u i ∈ G :=
  fourfold_matrix_action_apply A u i ▸ sum_mem fun j _ => zsmul_mem (h j) _

theorem fourfold_pairing_integral_left (h : ∀ i, u i ∈ symplecticDual G) (h' : ∀ i, v i ∈ G) :
    fourfoldPairing u v ∈ integerSubgroup2 :=
  fourfold_pairing_apply u v ▸ sum_mem fun i _ => h i _ (h' i)

theorem fourfold_pairing_integral_right (h : ∀ i, u i ∈ G) (h' : ∀ i, v i ∈ symplecticDual G) :
    fourfoldPairing u v ∈ integerSubgroup2 :=
  fourfold_pairing_skew u v ▸ neg_mem (fourfold_pairing_integral_left h' h)

theorem mem_dual_of_fourfold_integral (h : ∀ v : Fin 4 → RationalCoordinatePair n, (∀ i, v i ∈ G) →
    fourfoldPairing u v ∈ integerSubgroup2) (i) : u i ∈ symplecticDual G :=
  fun b m => by
    have := h (Pi.single i b) fun j => by
      rw [Pi.single_apply]
      split_ifs
      exacts [m, zero_mem _]
    rwa [fourfold_pairing_apply, Finset.sum_eq_single i (fun j _ c => by
      rw [Pi.single_eq_of_ne c, map_zero])
      (by simp), Pi.single_eq_same] at this

theorem smul_dual_mem_integral_lattice {m : ℕ} (k : ∀ a ∈ integerLattice2 n,
    m • a ∈ G) {a : RationalCoordinatePair n} (h : a ∈ symplecticDual G) : m • a ∈ integerLattice2 n :=
  mem_lattice_of_integral_pairings fun b q => by
    have := h _ (k b q)
    rw [map_nsmul] at this
    rw [rat_symplectic_eq_linear_map, map_nsmul]
    exact this

theorem mem_of_mem_symplectic_double_dual (h : G ≤ integerLattice2 n) {m : ℕ} (m0 : m ≠ 0)
    (k : ∀ a ∈ integerLattice2 n, m • a ∈ G) {x : RationalCoordinatePair n}
    (q : x ∈ symplecticDual (symplecticDual G)) : x ∈ G := by
  have c : ∀ y : RationalCoordinatePair n, m • (m : ℚ)⁻¹ • y = y := fun y => by
    rw [← Nat.cast_smul_eq_nsmul ℚ, smul_inv_smul₀ (Nat.cast_ne_zero.2 m0)]
  have := mem_of_torsion_double_annihilator2 m0 (Q := G.comap (nsmulAddMonoidHom m)) k
    (x := (m : ℚ)⁻¹ • x)
    (by
      rw [c]
      exact mem_lattice_of_integral_pairings fun b p => q b fun a r =>
        integral_pairing_of_mem_lattice p (h r)) fun b _ r => by
      have := q ((m : ℚ)⁻¹ • b) fun a p => by
        have := r ((m : ℚ)⁻¹ • a) (by change m • _ ∈ G; rwa [c]) (by rw [c]; exact h p)
        rw [rat_symplectic_eq_linear_map, map_smul] at this
        rw [map_smul]
        exact this
      rw [map_smul] at this
      rw [rat_symplectic_eq_linear_map, map_smul]
      exact this
  exact c x ▸ this

theorem eightfold_graph_self_dual2 (h : G ≤ integerLattice2 n) {m : ℕ} (m0 : m ≠ 0)
    (k : ∀ a ∈ integerLattice2 n, m • a ∈ G)
    {A : Matrix (Fin 4) (Fin 4) ℤ} {s : ℤ} (a₁ : A * Aᵀ = s • 1) (a₂ : Aᵀ * A = s • 1)
    (e : s + 1 = m * m) (u v : Fin 4 → RationalCoordinatePair n) :
    ((∀ i, u i ∈ symplecticDual G) ∧ ∀ i, (v - fourfoldMatrixAction A u) i ∈ G) ↔ ∀ u' v' : Fin 4 →
      RationalCoordinatePair n,
      (∀ i, u' i ∈ symplecticDual G) → (∀ i, (v' - fourfoldMatrixAction A u') i ∈ G) →
        fourfoldPairing u u' + fourfoldPairing v v' ∈ integerSubgroup2 := by
  have le : G ≤ symplecticDual G :=
    fun a p b q => integral_pairing_of_mem_lattice (h p) (h q)
  have iso : ∀ u v : Fin 4 → RationalCoordinatePair n, (∀ i, u i ∈ symplecticDual G) →
    (∀ i, (v - fourfoldMatrixAction A u) i ∈ G) →
      ∀ u' v' : Fin 4 → RationalCoordinatePair n, (∀ i, u' i ∈ symplecticDual G) →
        (∀ i, (v' - fourfoldMatrixAction A u') i ∈ G) →
        fourfoldPairing u u' + fourfoldPairing v v' ∈ integerSubgroup2 := fun u v p q u' v' p' q' => by
    obtain ⟨w, rfl⟩ : ∃ w, v = fourfoldMatrixAction A u + w := ⟨v - fourfoldMatrixAction A u, by abel⟩
    obtain ⟨w', rfl⟩ : ∃ w', v' = fourfoldMatrixAction A u' + w' := ⟨v' - fourfoldMatrixAction A u', by abel⟩
    rw [add_sub_cancel_left] at q q'
    have b₁ : fourfoldPairing (m • u) (m • u') ∈ integerSubgroup2 :=
      fourfold_pairing_apply (m • u) (m • u') ▸ sum_mem fun i _ =>
        integral_pairing_of_mem_lattice (smul_dual_mem_integral_lattice k
          (p i)) (smul_dual_mem_integral_lattice k (p' i))
    have b₂ := fourfold_pairing_integral_left (fourfold_action_mem_subgroup A p) q'
    have b₃ := fourfold_pairing_integral_right q (fourfold_action_mem_subgroup A p')
    have b₄ := fourfold_pairing_integral_left (fun i => le (q i)) q'
    have hIntermediateBound : fourfoldPairing (fourfoldMatrixAction A u) (fourfoldMatrixAction A u') = s * fourfoldPairing u
      u' := by
      rw [fourfold_pairing_transpose, fourfold_action_comp_of_mul_scalar a₂, map_zsmul,
        LinearMap.smul_apply, zsmul_eq_mul]
    have e' : (s : ℚ) + 1 = m * m := by exact_mod_cast e
    convert add_mem (add_mem b₁ b₂) (add_mem b₃ b₄) using 1
    simp only [map_add, LinearMap.add_apply, map_nsmul, LinearMap.smul_apply, hIntermediateBound]
    simp only [nsmul_eq_mul]
    linear_combination fourfoldPairing u u' * e'
  refine ⟨fun p u' v' => iso u v p.1 p.2 u' v', fun p => ?_⟩
  have pu := mem_dual_of_fourfold_integral (u := u) (G := G) fun x q => by
    simpa using p x 0 (fun i => le (q i)) fun i => by
      rw [zero_sub]
      exact neg_mem (fourfold_action_mem_subgroup A q i)
  have curveParamPoint := mem_dual_of_fourfold_integral (u := v) (G := G) fun x q => by
    simpa using p 0 x (fun i => zero_mem _) (by simpa using q)
  refine ⟨pu, fun i => ?_⟩
  have scale2 : ∀ i, (v - fourfoldMatrixAction A u) i ∈ symplecticDual G :=
    fun i => sub_mem (curveParamPoint i) (fourfold_action_mem_subgroup A pu i)
  have pt := mem_dual_of_fourfold_integral (u := fourfoldMatrixAction Aᵀ (v - fourfoldMatrixAction A u))
    (G := symplecticDual G) fun x q => by
    have z : ∀ y : Fin 4 → RationalCoordinatePair n, ∀ i, (fourfoldMatrixAction A y - fourfoldMatrixAction A y) i ∈ G :=
      fun y i => by
      rw [sub_self]
      exact zero_mem _
    have := sub_mem (p x _ q (z x)) (iso u _ pu (z u) x _ q (z x))
    rwa [add_sub_add_left_eq_sub, ← LinearMap.sub_apply, ← map_sub,
      fourfold_pairing_transpose] at this
  have := fourfold_action_mem_subgroup A (fun i => mem_of_mem_symplectic_double_dual h m0 k (pt i)) i
  rw [fourfold_action_comp_of_mul_scalar a₁] at this
  have := sub_mem (k _ (smul_dual_mem_integral_lattice k (scale2 i))) this
  rwa [Pi.smul_apply, ← mul_smul, ← natCast_zsmul, ← sub_smul, Nat.cast_mul, ← e,
    add_sub_cancel_left,
    one_smul] at this

theorem exists_fourfold_scaled_orthogonal {m : ℕ} (m0 : m ≠ 0) :
    ∃ (A : Matrix (Fin 4) (Fin 4) ℤ) (s : ℤ),
    A * Aᵀ = s • 1 ∧ Aᵀ * A = s • 1 ∧ s + 1 = m * m := by
  obtain ⟨a, b, c, d, e⟩ := Nat.sum_four_squares (m * m - 1)
  have := Nat.mul_pos (Nat.pos_of_ne_zero m0) (Nat.pos_of_ne_zero m0)
  refine ⟨!![a, -b, -c, -d; b, a, -d, c; c, d, a, -b; d, -c, b, a],
    a ^ 2 + b ^ 2 + c ^ 2 + d ^ 2, ?_, ?_, by exact_mod_cast (by omega)⟩
  all_goals
    ext i j
    fin_cases i <;> fin_cases j <;> simp [Matrix.mul_apply, Fin.sum_univ_succ] <;> ring

end

end ArithBounds.AbelianVariety2.Abelian2

end

end

section
open ArithBounds.Embedding6 ArithBounds.CoordinateBoundParameters
open Matrix Module
noncomputable section
namespace ArithBounds.AbelianVariety2.Abelian2

variable {K M : AlgebraicIntermediateField} {A B C : AbelianVariety4 K} {e : RationalAlgebraicClosure →+* ℂ} {ε : ℚ →
    RationalAlgebraicClosure} {g : ℕ} {X : AlgebraicThetaModel M e ε (Fin g)}
  {π : RationalCoordinatePair (Fin g) →+ AlgebraicPoints2 A}
variable {T : RationalCoordinatePair (EightfoldIndex (Fin g)) ≃ₗ[ℚ] RationalCoordinatePair (EightfoldIndex (Fin g))} {l : ℕ}

theorem IsEightfoldSymplecticChange.conjugate_action_level_eight (h : IsCompatibleTorsionModel A X π)
    (z : IsEightfoldSymplecticChange π.ker T l) {γ : absoluteFixingGroup K} (f : FixesEightTorsionAndRoot A ε γ) :
    ∃ c : ℕ, c ≠ 0 ∧ ∀ (N : ℕ) (U : RationalCoordinatePair (Fin g) →ₗ[ℚ] RationalCoordinatePair (Fin g)), c ∣ N →
      (∀ a, π (N • a) = 0 → γ • π a = π (U a) ∧
        ∀ b, π (N • b) = 0 → γ.1 (ε (rationalSymplecticPairing a b)) = ε (rationalSymplecticPairing (U a) (U b))) →
      ∀ a, 8 • a ∈ integerLattice2 _ →
        T.symm (blockDiagonalMap (fun _ : Fin 8 => U) (T a)) - a ∈ integerLattice2 _ := by
  obtain ⟨k₁, m, m0, k₂⟩ := h.ker
  have t := X.thetaData2.hThetaRel2 2 le_rfl
  obtain ⟨c, hc⟩ : ∃ c, c = m * (m * 8) := ⟨_, rfl⟩
  have c0 : c ≠ 0 := by rw [hc]; positivity
  refine ⟨c, c0, fun N U ⟨d, hd⟩ u a ha => ?_⟩
  have lv : ∀ {j : ℕ} {a}, j ∣ c → π (j • a) = 0 → π (N • a) = 0 := fun ⟨i, p⟩ q => by
    rw [hd, p, mul_assoc, mul_comm, mul_smul, map_nsmul, q, smul_zero]
  have l1 : ∀ {a}, π a = 0 → π (N • a) = 0 := fun q => by rw [map_nsmul, q, smul_zero]
  have u1 : ∀ {a}, π a = 0 → π (U a) = 0 := fun q => by rw [← (u _ (l1 q)).1, q, smul_zero]
  have hUnitCoeff : ∀ a, π (8 • a) = 0 → π (U a - a) = 0 := fun a q => by
    rw [map_sub, ← (u _ (lv ⟨m * m, by rw [hc]; ring⟩ q)).1, f.1 _ (map_nsmul π 8 a ▸ q), sub_self]
  obtain ⟨y, hy⟩ : ∃ y : RationalCoordinatePair (Fin g) →ₗ[ℚ] RationalCoordinatePair (Fin g), ∀ a, y (8 • a) = U a - a :=
    ⟨(8 : ℚ)⁻¹ • (U - LinearMap.id), fun a => by
      rw [map_nsmul, LinearMap.smul_apply, ← Nat.cast_smul_eq_nsmul ℚ, smul_smul]
      norm_num⟩
  convert z.keep y (fun x q => ?_) (fun x q b hb => ?_) _ ha using 1
  · refine T.injective (eq_of_block_projections_eq fun i => ?_)
    rw [map_sub, T.apply_symm_apply, T.apply_symm_apply, map_sub, block_projection_diagonal_map,
      block_projection_diagonal_map, map_nsmul T,
      map_nsmul (rationalBlockProjection i), hy]
  · obtain ⟨x, rfl⟩ := exists_nsmul_eq_rational_pair (m := 8) (by decide) x
    exact hy x ▸ hUnitCoeff x q
  obtain ⟨x, rfl⟩ := exists_nsmul_eq_rational_pair (m := 8) (by decide) x
  have x1 : π (c • x) = 0 := by
    rw [hc, mul_smul, mul_smul]
    exact k₂ _ (mem_lattice_of_integral_pairings fun w p => by
      simpa only [rat_symplectic_eq_linear_map, map_nsmul, LinearMap.smul_apply,
        smul_comm m 8] using q _ (k₂ w p))
  obtain ⟨b, rfl⟩ := exists_nsmul_eq_rational_pair c0 b
  have b1 : c • γ⁻¹ • π b = 0 := by rw [← smul_comm, ← map_nsmul, hb, smul_zero]
  obtain ⟨s, hs⟩ := h.hSurj28 _ (isOfFinAddOrder_iff_nsmul_eq_zero.2 ⟨c, Nat.pos_of_ne_zero c0, b1⟩)
  rw [← hs, ← map_nsmul] at b1
  have hWidthBound : π (b - U s) = 0 := by
    rw [map_sub, ← (u _ (lv dvd_rfl b1)).1, hs, smul_inv_smul, sub_self]
  obtain ⟨v, hWitness⟩ := exists_nsmul_eq_rational_pair (m := 8) (by decide) (c • s)
  obtain ⟨z₁, e₁⟩ := symplectic_pairing_integral2 (k₁ (u1 x1)) (k₁ hWidthBound)
  obtain ⟨z₂, e₂⟩ := symplectic_pairing_integral2 (k₁ x1) (k₁ hWidthBound)
  obtain ⟨z₃, e₃⟩ := q _ (hUnitCoeff v (hWitness ▸ b1))
  obtain ⟨hmLeZ, e₄⟩ := q _ b1
  have e₅ := (u x (lv dvd_rfl x1)).2 _ (l1 b1)
  have e₆ : rationalSymplecticPairing x (c • s) = hmLeZ * (1 / 8) := by
    rw [← e₄, rat_symplectic_eq_linear_map (8 • x), map_nsmul (ratSymplecticLinearMap _), LinearMap.smul_apply,
      nsmul_eq_mul, rat_symplectic_eq_linear_map]
    ring
  rw [e₆, (character_int_mul_and_ne_zero2 t _ _).1, map_zpow₀, f.2, ← (character_int_mul_and_ne_zero2 t _ _).1,
    ← e₆] at e₅
  have e₇ : ε (rationalSymplecticPairing (U x) (U (c • s)) - rationalSymplecticPairing x (c • s)) = 1 :=
    mul_right_cancel₀ (character_int_mul_and_ne_zero2 t 0 _).2
    (by rw [← t.add, sub_add_cancel, one_mul, e₅])
  obtain ⟨hSqLeZ, e₈⟩ := (exp_two_pi_i_rat_eq_one_iff _).1 ((X.thetaRelation.ex _).symm.trans (by
    rw [two_mul, t.add, e₇, one_mul, map_one]))
  have hCongr5 := congrArg (fun w => rationalSymplecticPairing x (U w - w)) hWitness
  refine ⟨z₁ - z₂ - z₃ + hSqLeZ, ?_⟩
  simp only [hy]
  simp only [rat_symplectic_eq_linear_map, map_sub, map_nsmul, LinearMap.sub_apply,
    LinearMap.smul_apply] at e₁ e₂ e₃ e₈ hCongr5 ⊢
  simp only [nsmul_eq_mul] at e₁ e₂ e₃ e₈ hCongr5 ⊢
  push_cast at *
  linear_combination e₁ - e₂ - e₃ + e₈ - hCongr5

end ArithBounds.AbelianVariety2.Abelian2

end

end
