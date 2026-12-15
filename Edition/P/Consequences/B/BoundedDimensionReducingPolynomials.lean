/- Reading edition
Constructs a nonzero integer polynomial of degree at most 16g³ with exponentially bounded
coefficients that lowers image dimension when evaluated at a positive endomorphism power.
-/

module
public import P.Consequences.D.DimensionDropFromLargeTorsionKernels
public import P.Consequences.D.DegreeBoundForPowerActionPolynomials
public import P.Consequences.P.PowerActionFixedPointsAndAnnihilators

@[expose] public section

noncomputable section
namespace ArithmeticResults.LogCotangent2.PowerActionAnnihilatorStatement
open MvPolynomial nonzeroAnnihilatorOfDegreeBound

private theorem count_mul_pow_lt_two_pow {g q E C parameterProductMaximum l b d J k K e Z D : ℕ} (hK : K = 16 * g ^ 3)
    (he : e = K * J + Z)
    (hEPos13 : 1 ≤ E) (hE : E ≤ 2 ^ g) (hqLower : 1 ≤ q) (hq : q ≤ 2 ^ g) (hd : d ≤ g)
    (hD : D = E ^ (3 * K + 2) * (q ^ J) ^ K * (E ^ 4) ^ e)
    (hDataZ : parameterProductMaximum * l ^ ((b + 1) * g) * C ^ g * 2 ^ ((3 * K + 2) * g ^ 3) < Z)
    (hk : l ^ k ≤ l * (C * D ^ d)) :
    parameterProductMaximum * (l ^ (k + b)) ^ g < 2 ^ (e * (K + 1)) := by
  have hD1 : 1 ≤ D := by
    rw [hD]
    exact Nat.mul_pos (Nat.mul_pos (pow_pos hEPos13 _) (pow_pos (pow_pos hqLower _) _))
      (pow_pos (pow_pos hEPos13 _) _)
  have hDT : D ≤ (2 ^ g) ^ (3 * K + 2 + J * K + 4 * e) := by
    calc D = E ^ (3 * K + 2) * (q ^ J) ^ K * (E ^ 4) ^ e := hD
      _ ≤ (2 ^ g) ^ (3 * K + 2) * ((2 ^ g) ^ J) ^ K * ((2 ^ g) ^ 4) ^ e := by gcongr
      _ = (2 ^ g) ^ (3 * K + 2 + J * K + 4 * e) := by ring
  have hA : (C * D ^ d) ^ g ≤ C ^ g * 2 ^ (g ^ 3 * (3 * K + 2 + J * K + 4 * e)) := by
    calc (C * D ^ d) ^ g = C ^ g * D ^ (d * g) := by ring
      _ ≤ C ^ g * D ^ (g * g) := by gcongr
      _ ≤ C ^ g * ((2 ^ g) ^ (3 * K + 2 + J * K + 4 * e)) ^ (g * g) := by gcongr
      _ = C ^ g * 2 ^ (g ^ 3 * (3 * K + 2 + J * K + 4 * e)) := by ring
  have hJK : J * K ≤ e := by rw [he, mul_comm J]; exact Nat.le_add_right _ _
  have hExp : e + g ^ 3 * (J * K + 4 * e) ≤ e * (K + 1) := by
    have h1 : g ^ 3 * (J * K) ≤ g ^ 3 * e := Nat.mul_le_mul_left _ hJK
    subst hK
    have key : ∀ G e J : ℕ, G * (J * (16 * G)) ≤ G * e →
        e + G * (J * (16 * G) + 4 * e) ≤ e * (16 * G + 1) :=
      fun G e J h => by nlinarith [h, Nat.zero_le (G * e)]
    exact key _ _ _ h1
  have hPowLe30 : parameterProductMaximum * l ^ ((b + 1) * g) * C ^ g * 2 ^ ((3 * K + 2) * g ^ 3) < 2 ^ e :=
    hDataZ.trans_le ((he ▸ Nat.le_add_left Z (K * J)).trans Nat.lt_two_pow_self.le)
  calc parameterProductMaximum * (l ^ (k + b)) ^ g = parameterProductMaximum * l ^ (b * g) * (l ^ k) ^ g := by ring
    _ ≤ parameterProductMaximum * l ^ (b * g) * (l * (C * D ^ d)) ^ g := by gcongr
    _ = parameterProductMaximum * l ^ ((b + 1) * g) * (C * D ^ d) ^ g := by ring
    _ ≤ parameterProductMaximum * l ^ ((b + 1) * g) * (C ^ g * 2 ^ (g ^ 3 * (3 * K + 2 + J      * K + 4 * e))) := by gcongr
    _ = parameterProductMaximum * l ^ ((b + 1) * g) * C ^ g * 2 ^ ((3 * K + 2) * g ^ 3) *
        2 ^ (g ^ 3 * (J * K + 4 * e)) := by ring
    _ < 2 ^ e * 2 ^ (g ^ 3 * (J * K + 4 * e)) := Nat.mul_lt_mul_of_pos_right    hPowLe30 (by positivity)
    _ ≤ 2 ^ (e * (K + 1)) := by rw [← pow_add]; exact Nat.pow_le_pow_right      (by norm_num) hExp

private theorem add_two_le_two_pow {g : ℕ} (hg : 2 ≤ g) : g + 2 ≤ 2 ^ g := by
  have h1 : g - 2 < 2 ^ (g - 2) := Nat.lt_two_pow_self
  have h4 : 2 ^ (g - 2) * 2 ^ 2 = 2 ^ g := by rw [← pow_add, Nat.sub_add_cancel hg]
  omega

variable {κ : Type} [Field κ] {r n : ℕ}
  {law : Fin n → Fin (r + 1) → MvPolynomial (Fin (r + 1) ⊕ Fin (r + 1)) κ} {V : Type} [AddCommGroup V]
  (c : ProjectiveGroupCoords law V)

theorem exists_bounded_dim_drop_polynomial (hIndexWeightEq : rationalSubfieldDegreeBound) {g q : ℕ} (hq : 2 ≤ q) (hrq : r + q ≤ g) (hDistEq : lawDegree law ≤ g)
    (π : Module.End ℤ V) (hπ : ∀ v x, c.Has v x → c.Has (π v) fun l => x l ^ q) {W : Type} [AddCommGroup W]
    (s : Module.End ℤ W) (φ : W →+ V) (hφ : ∀ w, φ (s w) = π (φ w)) (hDivEq2 : isDivisibleSubgroup (⊤ : AddSubgroup W))
    (hTorsion2 : ∀ w : W, IsOfFinAddOrder w) (hfin : ∀ m : ℕ, m ≠ 0 → {w : W | m • w = 0}.Finite) {parameterProductMaximum : ℕ}
    (hCAux5 : ∀ m : ℕ, m ≠ 0 → {w : W | m • w = 0}.ncard ≤ parameterProductMaximum * m ^ g) (hNonzero : ∃ w, φ w ≠ 0) :
    ∃ C₀ : ℕ, ∀ J : ℕ, 0 < J → ∃ ψ : Polynomial ℤ, ψ ≠ 0 ∧ ψ.natDegree ≤ 16 * g ^ 3 ∧
      (∀ i, |ψ.coeff i| < 2 ^ (16 * g ^ 3 * J + C₀)) ∧
      dim c (⇑(Polynomial.aeval (π ^ J) ψ) '' Set.range φ) < dim c (Set.range φ) := by
  classical
  obtain ⟨C, hCNonneg, hC⟩ := dim_image_lt_of_large_kernel_order c hIndexWeightEq φ
  obtain ⟨l, b, w₀, hl, hTorsion6, -, hValEq⟩ := exists_primary_torsion_order_witness φ hTorsion2 hNonzero
  have hg : 2 ≤ g := by omega
  have hdim : dim c (Set.range φ) ≤ g := by
    have : dim c (Set.range φ) ≤ r + 1 := by unfold dim; exact Nat.findGreatest_le _
    omega
  have hE : lawDegree law + 2 ≤ 2 ^ g := (Nat.add_le_add_right hDistEq 2).trans (add_two_le_two_pow hg)
  have hTwoLe7 : q ≤ 2 ^ g := (show q ≤ g by omega).trans Nat.lt_two_pow_self.le
  refine ⟨parameterProductMaximum * l ^ ((b + 1) * g) * C ^ g * 2 ^ ((3 * (16 * g ^ 3) + 2) * g ^ 3) + 1, fun J hIndexJ => ?_⟩
  set Z := parameterProductMaximum * l ^ ((b + 1) * g) * C ^ g * 2 ^ ((3 * (16 * g ^ 3) + 2) * g ^ 3) + 1 with hDataZ
  set K := 16 * g ^ 3 with hK
  set e := K * J + Z with he
  set D := (lawDegree law + 2) ^ (3 * K + 2) * (q ^ J) ^ K * ((lawDegree law + 2) ^ 4) ^ e with hD
  have hD0 : 0 < D := by positivity
  set A := C * D ^ dim c (Set.range φ) with hA
  have hNonneg : 0 < A := by positivity
  set k := Nat.log l A + 1 with hk
  have hPowEstimate : A < l ^ k := Nat.lt_pow_succ_log_self hl.one_lt A
  have hkA : l ^ k ≤ l * A := by
    rw [hk, pow_succ, mul_comm]
    exact Nat.mul_le_mul_left l (Nat.pow_log_le_self l hNonneg.ne')
  obtain ⟨w, -, hw⟩ := hDivEq2 (l ^ k) (pow_ne_zero _ hl.ne_zero) w₀ (AddSubgroup.mem_top _)
  let B : AddSubgroup W :=
    { carrier := {x | l ^ (k + b) • x = 0}
      add_mem' := fun {x y} hx hy => by simp_all [smul_add]
      zero_mem' := by simp
      neg_mem' := fun {x} hx => by simp_all [smul_neg] }
  have : Finite B := (hfin _ (pow_ne_zero _ hl.ne_zero)).to_subtype
  have hB : ∀ x ∈ B, (s ^ J) x ∈ B := fun x hx => by
    change l ^ (k + b) • (s ^ J) x = 0
    rw [← map_nsmul, show l ^ (k + b) • x = 0 from hx, map_zero]
  have hwB : w ∈ B := by
    change l ^ (k + b) • w = 0
    rw [pow_add, mul_comm, ← smul_smul, hw, hTorsion6]
  have hcard : Nat.card B < 2 ^ (e * (K + 1)) := by
    have h1 : Nat.card B ≤ parameterProductMaximum * (l ^ (k + b)) ^ g := hCAux5 _ (pow_ne_zero _ hl.ne_zero)
    exact h1.trans_lt (count_mul_pow_lt_two_pow hK he (by omega) hE (by omega) hTwoLe7 hdim hD (Nat.lt_succ_self _) hkA)
  obtain ⟨ψ, hPsiNonneg, hPsiEq5, hPsiAlg, hPowerIdentity⟩ := exists_small_annihilating_polynomial (s ^ J) B hB hwB K e hcard
  refine ⟨ψ, hPsiNonneg, hPsiEq5, hPsiAlg, ?_⟩
  have hPolyBound4 : polyRepresentable c ⇑(Polynomial.aeval (π ^ J) ψ) D :=
    polynomial_map_aeval_power_action c (Nat.one_le_pow _ _ (by omega)) (π ^ J)
      (fun _ _ h => coprimeAnnihilatorUpgrade.has_pow_iterate c hπ J h) K e ψ hPsiEq5 hPsiAlg
  have hcomm : ∀ x, φ ((s ^ J) x) = (π ^ J) (φ x) := fun x => by
    simpa using (aeval_end_commutes_with_add_hom s π φ hφ (Polynomial.X ^ J) x).symm
  have ht₀ : Polynomial.aeval (π ^ J) ψ (φ w) = 0 := by
    rw [aeval_end_commutes_with_add_hom (s ^ J) (π ^ J) φ hcomm ψ w, hPowerIdentity, map_zero]
  exact hC D (Polynomial.aeval (π ^ J) ψ).toAddMonoidHom hD0 hPolyBound4 (φ w) ⟨w, rfl⟩ ht₀
    (hPowEstimate.trans (hValEq k w hw))

end ArithmeticResults.LogCotangent2.PowerActionAnnihilatorStatement
