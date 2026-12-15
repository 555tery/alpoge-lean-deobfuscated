/- Reading edition
Uses bounded field degrees and theta coordinate heights to force proportional theta
vectors and bound equivalence classes of compatible principal polarizations.
-/

import P.Periods.F.FourfoldPeriodFieldBound
import P.Periods.P.PolarizedPeriodMatrixNormalForm
import P.Periods.T.ThetaProportionalityAndPeriodMatrices
import P.Periods.C.CountingPeriodLatticesFromThetaHeights

namespace PeriodLatticeRealization

open Transcendence.K Matrix Module Height NumberField

variable {κ : Type} [Fintype κ] [DecidableEq κ] {j : Matrix κ κ ℝ} {E : Matrix κ κ ℤ} {g M H : ℕ}
  {P : Matrix (Fin g) κ ℂ}

omit [DecidableEq κ] in
theorem IsComplexStructure.card_eq_twice_dim (h : IsComplexStructure P j) : Fintype.card κ = Fintype.card (Fin g ⊕ Fin g) := by
  let f : (κ → ℝ) →ₗ[ℝ] Fin g → ℂ := P.mulVecLin.restrictScalars ℝ ∘ₗ Complex.ofRealAm.toLinearMap.compLeft κ
  simpa [finrank_pi_fintype, mul_two] using (LinearEquiv.ofBijective f h.2).finrank_eq

theorem IsComplexStructure.mem_endomorphismRing_of_intertwines (h : IsComplexStructure P j) {U : Matrix κ κ ℤ} {A : Matrix (Fin g) (Fin g) ℂ}
    (k : P * U.map ((↑) : ℤ → ℂ) = A * P) : U ∈ endomorphismRing j := by
  have m (X Y : Matrix κ κ ℝ) : (X * Y).map ((↑) : ℝ → ℂ) = X.map ((↑) : ℝ → ℂ) * Y.map ((↑) : ℝ → ℂ) :=
    Matrix.map_mul (f := Complex.ofRealHom)
  have e : P * (j * U.map ((↑) : ℤ → ℝ)).map ((↑) : ℝ → ℂ) =
      P * (U.map ((↑) : ℤ → ℝ) * j).map ((↑) : ℝ → ℂ) := by
    rw [m, m, show (U.map ((↑) : ℤ → ℝ)).map ((↑) : ℝ → ℂ) = U.map (↑) from rfl, ← Matrix.mul_assoc,
      ← Matrix.mul_assoc, h.1, k, Matrix.smul_mul, k, Matrix.mul_assoc, h.1, Matrix.mul_smul]
  refine Subring.mem_centralizer_iff.2 ?_
  rintro _ rfl
  ext a b
  exact congrFun (h.2.1 (a₁ := fun a => _) (a₂ := fun a => _) (funext fun i => congrFun (congrFun e i) b)) a

omit [DecidableEq κ] in
theorem IsComplexStructure.power2 {Ω : Matrix (Fin g) (Fin g) ℂ} {j} (h : IsComplexStructure (periodMatrix Ω) j) :
    IsComplexStructure (fourfoldPeriodMatrix Ω) (blockDiagonal fun _ : Fin 4 => j) := by
  refine ⟨?_, ?_⟩
  · rw [blockDiagonal_map _ _ Complex.ofReal_zero]
    change ((blockDiagonal fun _ : Fin 4 => periodMatrix Ω) * blockDiagonal fun _ : Fin 4 =>
      j.map ((↑) : ℝ → ℂ)).submatrix finProdFinEquiv.symm id =
        (Complex.I • blockDiagonal fun _ : Fin 4 => periodMatrix Ω).submatrix finProdFinEquiv.symm id
    rw [← blockDiagonal_mul, h.1, ← blockDiagonal_smul]
    rfl
  have e (x : (Fin g ⊕ Fin g) × Fin 4 → ℝ) (i k) : (fourfoldPeriodMatrix Ω *ᵥ fun i => (x i : ℂ)) (finProdFinEquiv (i, k)) =
      (periodMatrix Ω *ᵥ fun a => (x (a, k) : ℂ)) i := by
    simp [fourfoldPeriodMatrix, mulVec, dotProduct, Fintype.sum_prod_type, blockDiagonal_apply, -Fintype.sum_sum_type]
  refine ⟨fun x y q => funext fun ⟨a, k⟩ => congrFun (h.2.1 (a₁ := fun a => x (a, k)) (a₂ := fun a => y (a, k))
    (funext fun i => (e x i k).symm.trans ((congrFun q _).trans (e y i k)))) a, fun z => ?_⟩
  choose x hx using fun k => h.2.2 fun i => z (finProdFinEquiv (i, k))
  refine ⟨fun a => x a.2 a.1, funext fun i => ?_⟩
  obtain ⟨⟨i, k⟩, rfl⟩ := finProdFinEquiv.surjective i
  exact (e _ i k).trans (congrFun (hx k) i)

theorem IsPrincipalPolarization.exists_period_normal_form (h : IsComplexStructure P j) (p : IsPrincipalPolarization j E) :
    ∃ (W N : Matrix (Fin g) (Fin g) ℂ) (C : Matrix (Fin g ⊕ Fin g) κ ℤ) (D : Matrix κ (Fin g ⊕ Fin g) ℤ),
      IsPeriodNormalization P W ∧ N.det ≠ 0 ∧ N * (periodMatrix W * C.map ((↑) : ℤ → ℂ)) = P ∧ Cᵀ * -J (Fin g) ℤ * C = E ∧
        C * D = 1 := by
  obtain ⟨W, N, C, s, d, e, f⟩ := exists_polarized_period_normal_form h p.alternating p.positive
  have inv : C * (E⁻¹ * (Cᵀ * -J (Fin g) ℤ)) = 1 := (mul_eq_one_comm_of_equiv (Fintype.equivOfCardEq h.card_eq_twice_dim)).1 (by
    rw [Matrix.mul_assoc, f, nonsing_inv_mul _ p.detIsUnit])
  have cast (m : κ → ℤ) : (P *ᵥ fun i => (m i : ℂ)) = N *ᵥ periodMatrix W *ᵥ fun i => ((C *ᵥ m) i : ℂ) := by
    rw [← e, ← mulVec_mulVec, ← mulVec_mulVec]
    congr 2
    ext i
    simp [mulVec, dotProduct]
  refine ⟨W, N, C, _, ⟨s, N, d, fun z => ⟨?_, ?_⟩⟩, d, e, f, inv⟩
  · rintro ⟨a, rfl⟩
    exact ⟨_ *ᵥ a, by rw [cast, mulVec_mulVec a, inv, one_mulVec]; rfl⟩
  · rintro ⟨m, q⟩
    exact ⟨C *ᵥ m, (mulVec_injective_iff_isUnit.2 ((isUnit_iff_isUnit_det _).2 d.isUnit) (q.trans (cast m))).symm⟩

def thetaHeightPigeonholeBound (g M H : ℕ) : ℕ := ((boundedIntLists ((H * H) ^ H * 2 ^ H * H ^ H) (H + 1)).map List.length).sum ^
  (M ^ g * M ^ g * (M ^ g * M ^ g))

theorem exists_proportional_theta_vectors (M₀ : M ≠ 0) (hNormOne10 : 8 ∣ M) {n : ℕ} (hn : thetaHeightPigeonholeBound g M H ≤ n) (L : Fin (n + 1) → Type)
    [∀ i, Field (L i)] [∀ i, NumberField (L i)] (z : ∀ i, AlgebraicThetaPoint g M (L i)) (hd : ∀ i, finrank ℚ (L i) ≤ H)
    (hy : ∀ i, mulHeight (z i).y ≤ H) : ∃ a b, a ≠ b ∧ ∃ c : ℂ, thetaNullValue M (z b).Ω = c • thetaNullValue M (z a).Ω := by
  classical
  obtain ⟨Z, c, m⟩ := exists_finset_roots (boundedIntLists ((H * H) ^ H * 2 ^ H * H ^ H) (H + 1))
  obtain ⟨a, -, b, -, ne, q⟩ := Finset.exists_ne_map_eq_of_card_lt_of_maps_to (s := Finset.univ)
    (t := Fintype.piFinset fun _ => Z)
    (f := fun i (b : LayeredIndex (Fin g) M × LayeredIndex (Fin g) M) => thetaNullValue M (z i).Ω b.1 / thetaNullValue M (z i).Ω b.2)
    (by simpa [Nat.lt_succ_iff] using (Nat.pow_le_pow_left c _).trans hn) fun i _ => by
      refine Finset.mem_coe.2 (Fintype.mem_piFinset.2 fun b => ?_)
      obtain ⟨κ, kappa, e⟩ := (z i).hMatchesClass
      obtain ⟨l, a, o, r⟩ := exists_bounded_annihilating_list (z i).i (hd i) ((mul_height_ratio_le (z i).y b.1 b.2).trans (hy i))
      refine m _ l a o ?_
      simpa only [e, map_div₀, Pi.smul_apply, smul_eq_mul, mul_div_mul_left _ _ kappa, Function.comp_apply] using r
  obtain ⟨r, hr⟩ := Function.ne_iff.1 (trivialAbelianVariety_ne_zero (z b).siegelProof (even_iff_two_dvd.2 (.trans (by decide) hNormOne10)) M₀ 0)
  replace hr : thetaNullValue M (z b).Ω r ≠ 0 := fun q => hr (by
    rw [theta_const_eq_translate (z b).siegelProof, translateWitt, zero_add, show thetaChar _ _ = 0 from q, mul_zero, Pi.zero_apply])
  refine ⟨a, b, ne, thetaNullValue M (z b).Ω r / thetaNullValue M (z a).Ω r, funext fun s => ?_⟩
  rw [Pi.smul_apply, smul_eq_mul, div_mul_comm, show _ / _ = _ / _ from congrFun q (s, r), div_mul_cancel₀ _ hr]

theorem IsComplexStructure.polarization_bound_of_theta_heights (h : IsComplexStructure P j) (M₀ : M ≠ 0) (hNormOne10 : 8 ∣ M) (level : twiceFactorialPeriodBound g ∣ M) {n : ℕ}
    (hn : thetaHeightPigeonholeBound g M H ≤ n) (k : ∀ W, IsPeriodNormalization P W → ∃ (L : AbelianVarietyGalois.ComplexSubfield) (_ : NumberField L) (z : AlgebraicThetaPoint g M L),
      z.Ω = W ∧ finrank ℚ L ≤ H ∧ mulHeight z.y ≤ H) : FinitelyManyPolarizations j n := fun F p => by
  choose W N C D form det remaining_condition right_base_of_compatible_forms inv using fun i => (p i).exists_period_normal_form h
  choose L _ z e hd hy using fun i => k _ (form i)
  obtain ⟨a, b, ne, c, q⟩ := exists_proportional_theta_vectors M₀ hNormOne10 hn (fun i => L i) z hd hy
  obtain ⟨T, U, t, u⟩ := exists_symplectic_period_change (z b) M₀ level (z a).siegelProof q
  rw [e, e] at t
  have m {α β γ : Type} [Fintype β] (X : Matrix α β ℤ) (Y : Matrix β γ ℤ) :
      (X * Y).map ((↑) : ℤ → ℂ) = X.map ((↑) : ℤ → ℂ) * Y.map ((↑) : ℤ → ℂ) :=
    Matrix.map_mul (f := Int.castRingHom ℂ)
  obtain ⟨X, cancel⟩ : ∃ X : Matrix κ κ ℤ, C a * X = U * C b :=
    ⟨D a * (U * C b), by rw [← Matrix.mul_assoc, inv, Matrix.one_mul]⟩
  refine ⟨a, b, ne, X, h.mem_endomorphismRing_of_intertwines (A := N a * T * (N b)⁻¹) ?_, ?_⟩
  · conv_lhs => rw [← remaining_condition a, Matrix.mul_assoc, Matrix.mul_assoc, ← m, cancel, m, ← Matrix.mul_assoc _ (U.map _), ← t]
    conv_rhs => rw [← remaining_condition b, Matrix.mul_assoc, nonsing_inv_mul_cancel_left _ _ (det b).isUnit]
    simp only [Matrix.mul_assoc]
  · rw [← right_base_of_compatible_forms a, ← right_base_of_compatible_forms b, Matrix.mul_assoc, Matrix.mul_assoc, cancel, ← Matrix.mul_assoc, ← Matrix.mul_assoc,
      ← Matrix.mul_assoc, ← transpose_mul, cancel, transpose_mul]
    conv_rhs => rw [← u]
    simp only [Matrix.mul_assoc, Matrix.mul_neg, Matrix.neg_mul]

theorem effective_bound_of_theta_height_data {M : ℕ → ℕ} {C : ℕ → ℕ → ℕ} (p : FourfoldPeriodFieldBound) (hM : Computable M) (hC : Computable₂ C)
    (h : UniformThetaHeightBound M C) (level : ∀ g, twiceFactorialPeriodBound g ∣ M g) : UniformPolarizationFiniteness := by
  obtain ⟨D, hD, p⟩ := p
  obtain ⟨E, hE, e⟩ : ∃ E : ℕ × ℕ → ℕ, Computable E ∧ ∀ n g, E (n, g) = D (n + M g) :=
    ⟨_, (by fun_prop : Computable fun x : ℕ × ℕ => D (x.1 + M x.2)), fun _ _ => rfl⟩
  obtain ⟨B, hB, b⟩ : ∃ B : ℕ × ℕ → ℕ, Computable B ∧ ∀ x, ∀ i ≤ E x, C x.2 i ≤ B x :=
    ⟨fun x => ((List.range (E x + 1)).map (C x.2)).sum, AbelianVarietyArithmetic.tailComplementSum.list_nat_sum (AbelianVarietyArithmetic.tailComplementSum.map (by fun_prop)
      (hC.comp (Computable.snd.comp .fst) .snd)), fun x _ => le_sum_map_range _⟩
  obtain ⟨W, hW, w⟩ : ∃ W : ℕ → ℕ, Computable W ∧ ∀ H, W H =
      ((boundedIntLists ((H * H) ^ H * 2 ^ H * H ^ H) (H + 1)).map List.length).sum :=
    ⟨_, AbelianVarietyArithmetic.tailComplementSum.list_nat_sum (AbelianVarietyArithmetic.tailComplementSum.map computable_height_coefficient_lists (AbelianVarietyArithmetic.tailComplementSum.list_length2 .snd)), fun _ => rfl⟩
  obtain ⟨R, hR, r⟩ : ∃ R : ℕ × ℕ → ℕ, Computable R ∧
      ∀ x, R x = thetaHeightPigeonholeBound x.2 (M x.2) (3 ^ ((B x + 1) * (1 + E x))) :=
    ⟨_, (by fun_prop : Computable fun x : ℕ × ℕ => W (3 ^ ((B x + 1) * (1 + E x))) ^
      (M x.2 ^ x.2 * M x.2 ^ x.2 * (M x.2 ^ x.2 * M x.2 ^ x.2))), fun _ => by rw [w, thetaHeightPigeonholeBound]⟩
  refine ⟨fun n => ((List.range (8 * n * 4 + 1)).map fun g => R (n, g)).sum, by fun_prop,
    fun n K _ A σ U t u hK hA good x => ?_⟩
  obtain ⟨M₀, hNormOne10, θ⟩ := h (8 * AbelianVarietyGalois.dim A * 4)
  obtain ⟨Ω, f, k⟩ := p n _ M₀ hNormOne10 K A σ U t u hK hA good x
  refine ⟨Ω, f, fun j q => q.power2.polarization_bound_of_theta_heights M₀ hNormOne10 (level _) ((r (n, _)).ge.trans
    (le_sum_map_range (fun g => R (n, g)) (by gcongr))) fun V s => ?_⟩
  obtain ⟨L, _, z, rfl, deg, additional_joint_input_proof⟩ := k V s
  rw [← e] at deg additional_joint_input_proof
  have : 0 ≤ Real.log |(discr L : ℝ)| := (Real.log_intCast_nonneg _).trans_eq (Real.log_abs _).symm
  refine ⟨L, ‹_›, z, rfl, (deg.trans (by nlinarith)).trans (Nat.lt_pow_self (by decide)).le,
    mul_height_le_three_pow_of_log_height ((θ L z).trans ?_)⟩
  push_cast
  gcongr
  exact_mod_cast (b _ _ deg).trans (Nat.le_succ _)

end PeriodLatticeRealization
