/- Reading edition
Groups lattice sums by their exponent vectors and reduces root of unity powers modulo the
squared level to establish the theta constant Fourier expansion.
-/

import P.Periods.E.EffectiveThetaConstantLocusCriteria
import P.Periods.W.WeightedThetaFourierExpansions
import P.Periods.Q.QuadraticThetaJetsAndFrameDeterminants

namespace PeriodLatticeRealization

open Transcendence.K ArithmeticCore.AbelianHeights2 MvPolynomial HeightConstants

variable {g M : ℕ}

private theorem hasSum_sum_fiberwise {Λ D : Type} {f : Λ → ℂ} {a : ℂ} (h : HasSum f a) (n : Λ → D) (s : D → Finset Λ)
    (h1 : ∀ d, ∀ v ∈ s d, n v = d) (h2 : ∀ v, v ∉ s (n v) → f v = 0) : HasSum (fun d => ∑ v ∈ s d, f v) a := by
  refine ((Equiv.sigmaFiberEquiv n).hasSum_iff.2 h).sigma fun d => ?_
  refine (hasSum_subtype_iff_indicator (s := {v | n v = d}) (f := f)).2 ?_
  rw [← Finset.sum_congr rfl fun v hWitness => Set.indicator_of_mem (s := {v | n v = d}) (h1 d v hWitness) f]
  refine hasSum_sum_of_ne_finset_zero fun v hWitness => Set.indicator_apply_eq_zero.2 fun e => h2 v ?_
  rwa [show n v = d from e]

private theorem ex_pow_mod_level_sq (hM : M ≠ 0) (N : ℤ) :
    ex (2 / M ^ 2) ^ (N % (M : ℤ) ^ 2).toNat = ex (2 * N / M ^ 2) := by
  have hM' : (M : ℂ) ≠ 0 := Nat.cast_ne_zero.2 hM
  have h0 : ((M : ℤ) ^ 2) ≠ 0 := pow_ne_zero _ (Nat.cast_ne_zero.2 hM)
  have h1 : (((N % (M : ℤ) ^ 2).toNat : ℕ) : ℂ) = N - M ^ 2 * (N / (M : ℤ) ^ 2 : ℤ) := by
    rw [← Int.cast_natCast, Int.toNat_of_nonneg (Int.emod_nonneg N h0), Int.emod_def]
    push_cast
    rfl
  rw [ex, ← Complex.exp_nat_mul, h1, ← mul_one (Complex.exp _), ← ex_two_mul_int (N / (M : ℤ) ^ 2), ex, ex,
    ← Complex.exp_add]
  congr 1
  field_simp
  ring

private theorem abs_coord_le_jet_degree (v : Fin g → ℤ) (i : Fin g) : |v i| ≤ (slotWeight3 v).degree := by
  have h : (v i + v i).natAbs ^ 2 ≤ (slotWeight3 v).degree := Finsupp.le_degree s(i, i) (slotWeight3 v)
  have h2 := (Nat.le_self_pow two_ne_zero _).trans h
  rw [Int.abs_eq_natAbs]
  omega

theorem hasFourierExpansion_thetaConstant (hM : M ≠ 0) (b : ThetaCharacteristic g M) : HasFourierExpansion {ξ | CellAssignment (periodMatrixOfCoords M ξ)}
    (formalThetaConstant M (ex (2 / M ^ 2)) b) fun ξ => thetaConstant M (periodMatrixOfCoords M ξ) b := by
  intro ξ hξ
  have hM' : (M : ℂ) ≠ 0 := Nat.cast_ne_zero.2 hM
  let v : (Fin g → ℤ) → Fin g → ℤ := fun l i => M * l i + (b.1 i : ℕ)
  let c : (Fin g → ℤ) → ℂ := fun x => ex (2 / M ^ 2) ^ ((∑ i, x i * (b.2 i : ℕ)) % (M : ℤ) ^ 2).toNat
  let F : (Fin g → ℤ) → ℂ := fun x =>
    if ∀ i, (M : ℤ) ∣ x i - (b.1 i : ℕ) then c x * fourierMonomial (slotWeight3 x) ξ else 0
  have hWitness : ∀ l i, (M : ℂ) * characteristicShift (point2 b) l i = v l i := fun l i => by
    simp only [characteristicShift, point2, v]
    push_cast
    field_simp
  have hinj : Function.Injective v := fun l l' h => funext fun i =>
    mul_left_cancel₀ (Nat.cast_ne_zero.2 hM : (M : ℤ) ≠ 0) (add_right_cancel (congrFun h i))
  have hPointwise : ∀ l, thetaCharacteristicPhase b * term (periodMatrixOfCoords M ξ) (point2 b) l = F (v l) := fun l => by
    have hd : ∀ i, (M : ℤ) ∣ v l i - (b.1 i : ℕ) := fun i => ⟨l i, add_sub_cancel_right _ _⟩
    simp only [F, c, ite_eq_left hd]
    rw [ex_pow_mod_level_sq hM, term, quadratic_form_eq_exponent_sum (hWitness l), ex_add2, mul_left_comm, mul_comm, thetaCharacteristicPhase,
      ← ex_add2]
    congr 2
    simp only [dotProduct, hcLe2, point2, v, Finset.mul_sum, Finset.sum_div, ← Finset.sum_add_distrib, Int.cast_sum]
    refine Finset.sum_congr rfl fun i _ => ?_
    push_cast
    field_simp
    ring
  have h1 : HasSum (F ∘ v) (thetaConstant M (periodMatrixOfCoords M ξ) b) := by
    have h := (summable_jet_term hξ.2 (point2 b) none).of_norm.hasSum.mul_left (thetaCharacteristicPhase b)
    rw [theta_constant_eq_phase_mul_char hξ.1, ← jets_none_eq_theta hξ.1]
    simpa only [Option.elim_none, one_mul, jet_eq_truncatedFamily_split, Function.comp_def, ← hPointwise] using h
  have h2 : HasSum F (thetaConstant M (periodMatrixOfCoords M ξ) b) := (hinj.hasSum_iff fun x hx => ite_eq_right fun hd => by
    choose l hl using hd
    exact hx ⟨l, funext fun i => (sub_eq_iff_eq_add.1 (hl i)).symm⟩).1 h1
  have hExp : ∀ {d : Sym2 (Fin g) →₀ ℕ} {x : Fin g → ℤ}, (∀ i j, d s(i, j) = (x i + x j).natAbs ^ 2) →
      slotWeight3 x = d := fun h => Finsupp.ext fun s => Sym2.ind (fun i j => (h i j).symm) s
  have h3 := hasSum_sum_fiberwise h2 slotWeight3 (fun d => {x ∈ Fintype.piFinset fun _ : Fin g =>
      Finset.Icc (-d.degree : ℤ) d.degree | (∀ i, (M : ℤ) ∣ x i - (b.1 i : ℕ)) ∧
        ∀ i j, d s(i, j) = (x i + x j).natAbs ^ 2})
    (fun d x hx => hExp (Finset.mem_filter.1 hx).2.2) fun x hx => ite_eq_right fun hd => hx
      (Finset.mem_filter.2 ⟨Fintype.mem_piFinset.2 fun i => Finset.mem_Icc.2 (abs_le.1 (abs_coord_le_jet_degree x i)),
        hd, fun _ _ => rfl⟩)
  convert h3 using 2 with d
  rw [MvPowerSeries.coeff_apply, formalThetaConstant, Finset.sum_mul]
  refine Finset.sum_congr rfl fun x hx => ?_
  obtain ⟨-, hd, he⟩ := Finset.mem_filter.1 hx
  simp only [F, c, ite_eq_left hd, hExp he]

end PeriodLatticeRealization
