/- Reading edition
Bounds the algebraic size of dual derivations of a new coordinate tuple applied to the
base coordinates by the sixth growth iterate, using derivation basis expansion and growth
monotonicity.
-/

module
public import P.Arithmetic.D.DerivationBasisJacobianIdentities
public import P.Vojta.A.AlgebraicSizeEstimateAssembly

@[expose] public section

noncomputable section
namespace ArithmeticCore.Complete2.AtlasLogDerivFrameReduction
open ArithmeticCore.Complete2 ArithmeticCore.V.Vojta

private theorem le_growth21 {G : ℕ → ℕ} (hG : Good G) (b : ℕ) : b ≤ G b :=
  (Nat.le_add_right b 2).trans ((le_self_pow (by omega) (by omega)).trans (hG.2 b))

private theorem growth_iterate_mono15 {G : ℕ → ℕ} (hG : Good G) {i j : ℕ} (h : i ≤ j) (b : ℕ) :
    G^[i] b ≤ G^[j] b :=
  Function.monotone_iterate_of_id_le (le_growth21 hG) h b

private theorem alg_of_size_of_le3 {τ K : Type} [CommRing K] {y : τ → K} {x : K} {g g' : ℕ} (h : g ≤ g')
    (hx : AlgOfSize2 g y x) : AlgOfSize2 g' y x := by
  obtain ⟨H, hH, hb, hz⟩ := hx
  exact ⟨H, hH, ⟨hb.1.trans h, hb.2.trans (Nat.pow_le_pow_right (by norm_num) h)⟩, hz⟩

private theorem derivation_apply_eq_sum_basis {n : ℕ} {K : Type} [Field K] [CharZero K] {τ : Fin n → K}
    {shiftDerivation : Module.Basis (Fin n) K (Derivation ℚ K K)}
    (hShiftDelta : ∀ a b, shiftDerivation b (τ a) = if a = b then 1 else 0)
    (D : Derivation ℚ K K) (x : K) : D x = ∑ j, shiftDerivation j x * D (τ j) := by
  conv_lhs => rw [derivation_eq_sum_basis2 hShiftDelta D]
  rw [← Derivation.coeFn_coe, Derivation.coe_sum_linearMap, LinearMap.sum_apply]
  refine Finset.sum_congr rfl fun j _ => ?_
  rw [Derivation.coeFn_coe, Derivation.smul_apply, smul_eq_mul, mul_comm]

theorem dual_deriv_coord_alg_of_size {G : ℕ → ℕ} (hG : Good G) (hL : Size2.BoxEstimates G) {K : Type} [Field K]
    [CharZero K] {n g : ℕ} {τ : Fin n → K} (hτ : AlgebraicIndependent ℚ τ) (hn : n ≤ g)
    {shiftDerivation : Module.Basis (Fin n) K (Derivation ℚ K K)}
    (hShiftDelta : ∀ a b, shiftDerivation b (τ a) = if a = b then 1 else 0)
    {y : Fin n → K} (hy : ∀ i, AlgOfSize2 g τ (y i)) (d : Fin n → Derivation ℚ K K)
    (hd : ∀ i l, d l (y i) = if i = l then 1 else 0) (l j : Fin n) :
    AlgOfSize2 (G^[6] g) τ (d l (τ j)) := by
  classical
  rcases Nat.eq_zero_or_pos n with rfl | hnNonneg
  · exact l.elim0
  let E : IndependentParameterField := { K := K, τ := Fin n, y := τ, indep := hτ }
  have hGOne : ∀ b, b ≤ G b := le_growth21 hG
  have hng : ∀ i, n ≤ G^[i] g := fun i => hn.trans (growth_iterate_mono15 hG (Nat.zero_le i) g)
  have hconst : ∀ m : ℤ, m.natAbs ≤ 1 → AlgOfSize2 (G g) τ (m : K) := fun m hm =>
    (hL.1 E g _ _ (hy ⟨0, hnNonneg⟩) (hy ⟨0, hnNonneg⟩)).2.2.2.2.2 m (hm.trans Nat.one_le_two_pow)
  have h0 : AlgOfSize2 (G g) τ (0 : K) := by simpa using hconst 0 (by norm_num)
  have h1 : AlgOfSize2 (G g) τ (1 : K) := by simpa using hconst 1 (by norm_num)
  have hEntryBound : ∀ i k, AlgOfSize2 (G (G g)) τ (shiftDerivation k (y i)) := by
    intro i k
    have hFrameCond : E.StructuralData (G g) (fun a => shiftDerivation k (E.y a)) := by
      refine ⟨?_, ?_, fun a => ?_⟩
      · change Fintype.card (Fin n) ≤ G g
        rw [Fintype.card_fin]; exact hng 1
      · rw [Fintype.card_fin]; exact hng 1
      · change AlgOfSize2 (G g) τ (shiftDerivation k (τ a))
        rw [hShiftDelta a k]
        split_ifs
        exacts [h1, h0]
    exact hL.2.2.2.2.2.2.2.1 E (G g) (shiftDerivation k) (y i) hFrameCond (alg_of_size_of_le3 (hGOne g) (hy i))
  set M : Matrix (Fin n) (Fin n) K := Matrix.of fun i k => shiftDerivation k (y i)
  have hMN : M * Matrix.of (fun k l => d l (τ k)) = 1 := by
    ext i l'
    rw [Matrix.mul_apply, Matrix.one_apply, ← hd i l', derivation_apply_eq_sum_basis hShiftDelta (d l') (y i)]
    rfl
  have hVal2 : d l (τ j) = (M.det)⁻¹ * (M.updateRow l (Pi.single j 1)).det := by
    have h := congrFun (congrFun (Matrix.inv_eq_right_inv hMN) j) l
    rw [Matrix.of_apply] at h
    rw [← h, Matrix.inv_def, Ring.inverse_eq_inv, Matrix.smul_apply, smul_eq_mul,
      Matrix.adjugate_apply]
  have hDetAux4 : AlgOfSize2 (G (G (G g))) τ M.det :=
    (hL.2.1 E (G (G g)) (Fin n)).2 M (by rw [Fintype.card_fin]; exact hng 2) fun i k => hEntryBound i k
  have hUpdate : AlgOfSize2 (G (G (G g))) τ (M.updateRow l (Pi.single j 1)).det := by
    refine (hL.2.1 E (G (G g)) (Fin n)).2 _ (by rw [Fintype.card_fin]; exact hng 2) fun i k => ?_
    rw [Matrix.updateRow_apply]
    split_ifs
    · rw [Pi.single_apply]
      split_ifs
      exacts [alg_of_size_of_le3 (hGOne _) h1, alg_of_size_of_le3 (hGOne _) h0]
    · exact hEntryBound i k
  have hinv : AlgOfSize2 (G (G (G (G g)))) τ (M.det)⁻¹ := (hL.1 E _ _ _ hDetAux4 hDetAux4).2.2.2.1
  have hProdBound :
      AlgOfSize2 (G (G (G (G (G g))))) τ ((M.det)⁻¹ * (M.updateRow l (Pi.single j 1)).det) :=
    (hL.1 E _ _ _ hinv (alg_of_size_of_le3 (hGOne _) hUpdate)).2.1
  rw [hVal2]
  exact alg_of_size_of_le3 (growth_iterate_mono15 hG (by norm_num : 5 ≤ 6) g) hProdBound

end ArithmeticCore.Complete2.AtlasLogDerivFrameReduction
