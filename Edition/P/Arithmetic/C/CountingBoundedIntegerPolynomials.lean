/- Reading edition
Encodes bounded integer polynomials by finite coefficient tables and bounds their number
using the cardinality of the table space and iterated growth.
-/

module
public import P.Arithmetic.E.EffectiveEliminationStatements

public section

noncomputable section
namespace ArithmeticCore.FrobeniusProjectiveFiltration.Vojta
open MvPolynomial ArithmeticCore.V.Vojta
open Fintype (card)

variable {ι : Type}

private theorem nat_abs_coeff_le_two_pow {g : ℕ} {q : MvPolynomial ι ℤ} (hq : Bounded2 g q)
    (m : ι →₀ ℕ) : (q.coeff m).natAbs ≤ 2 ^ g := by
  refine le_trans ?_ hq.2
  by_cases hm : m ∈ q.support
  · exact Finset.single_le_sum (f := fun a => (q.coeff a).natAbs) (fun _ _ => Nat.zero_le _) hm
  · rw [notMem_support_iff.mp hm, Int.natAbs_zero]
    exact Nat.zero_le _

private theorem exponent_le_of_mem_support4 {g : ℕ} {q : MvPolynomial ι ℤ} (hq : Bounded2 g q)
    {m : ι →₀ ℕ} (hm : m ∈ q.support) (i : ι) : m i ≤ g :=
  (monomial_le_degreeOf i hm).trans ((degreeOf_le_totalDegree q i).trans hq.1)

private def boundedExponentIndex {g : ℕ} [Finite ι] (e : ι → Fin (g + 1)) : ι →₀ ℕ :=
  Finsupp.equivFunOnFinite.symm fun i => e i

private def boundedCoeffTable (g : ℕ) [Finite ι] (q : MvPolynomial ι ℤ) : (ι → Fin (g + 1)) → ℤ :=
  fun e => q.coeff (boundedExponentIndex e)

private theorem inj_on_bounded_coeff_table (g : ℕ) [Finite ι] :
    Set.InjOn (boundedCoeffTable g) {q : MvPolynomial ι ℤ | Bounded2 g q} := by
  intro q hq q' hq' h
  ext m
  by_cases hm : ∀ i, m i ≤ g
  · have key := congrFun h fun i => ⟨m i, Nat.lt_succ_of_le (hm i)⟩
    have hClaim : boundedExponentIndex (fun i => (⟨m i, Nat.lt_succ_of_le (hm i)⟩ : Fin (g + 1))) = m := by
      ext i
      rfl
    dsimp only [boundedCoeffTable] at key
    rwa [hClaim] at key
  · obtain ⟨i, hi⟩ := not_forall.mp hm
    rw [notMem_support_iff.mp fun h' => hi (exponent_le_of_mem_support4 hq h' i),
      notMem_support_iff.mp fun h' => hi (exponent_le_of_mem_support4 hq' h' i)]

private theorem coeff_table_mem_pi_finset {g : ℕ} [Fintype ι] [DecidableEq ι] {q : MvPolynomial ι ℤ}
    (hq : Bounded2 g q) :
    boundedCoeffTable g q ∈ Fintype.piFinset fun _ => Finset.Icc (-2 ^ g : ℤ) (2 ^ g) := by
  refine Fintype.mem_piFinset.mpr fun e => Finset.mem_Icc.mpr (abs_le.mp ?_)
  rw [← Int.natCast_natAbs]
  exact_mod_cast nat_abs_coeff_le_two_pow hq _

private theorem card_coeff_table_space (g : ℕ) [Fintype ι] [DecidableEq ι] :
    (Fintype.piFinset fun _ : ι → Fin (g + 1) => Finset.Icc (-2 ^ g : ℤ) (2 ^ g)).card =
      (2 ^ (g + 1) + 1) ^ ((g + 1) ^ card ι) := by
  rw [Fintype.card_piFinset, Finset.prod_const, Finset.card_univ, Fintype.card_fun,
    Fintype.card_fin, Int.card_Icc]
  have : (2 ^ g + 1 - -2 ^ g : ℤ) = ((2 ^ (g + 1) + 1 : ℕ) : ℤ) := by push_cast; ring
  rw [this, Int.toNat_natCast]

private theorem pow_succ_pow_le_growth_twice {G : ℕ → ℕ} (hG : Good G) {c g : ℕ} (hc : c ≤ g) :
    (2 ^ (g + 1) + 1) ^ ((g + 1) ^ c) ≤ G (G g) := by
  have h1 : 2 ^ (g + 1) ≤ (g + 2) ^ (g + 1) := Nat.pow_le_pow_left (by omega) _
  have h2 : 1 ≤ (g + 2) ^ (g + 1) := Nat.one_le_pow _ _ (by omega)
  have hbase : 2 ^ (g + 1) + 1 ≤ (g + 2) ^ (g + 2) := by
    rw [pow_succ (g + 2) (g + 1)]
    nlinarith
  have hClaim : (g + 1) ^ c ≤ (g + 2) ^ (g + 2) :=
    calc (g + 1) ^ c ≤ (g + 1) ^ g := Nat.pow_le_pow_right (Nat.succ_pos g) hc
      _ ≤ (g + 2) ^ g := Nat.pow_le_pow_left (by omega) g
      _ ≤ (g + 2) ^ (g + 2) := Nat.pow_le_pow_right (by omega) (by omega)
  have hg := hG.2 g
  calc (2 ^ (g + 1) + 1) ^ ((g + 1) ^ c) ≤ (G g + 2) ^ ((g + 1) ^ c) :=
        Nat.pow_le_pow_left (by omega) _
    _ ≤ (G g + 2) ^ (G g + 2) := Nat.pow_le_pow_right (by omega) (by omega)
    _ ≤ G (G g) := hG.2 _

theorem bounded_polynomial_count_of_lift : finiteCountFromLift := by
  intro G G' hGG' ι _ g hc
  classical
  have hmaps : Set.MapsTo (boundedCoeffTable g) {q : MvPolynomial ι ℤ | Bounded2 g q}
      (↑(Fintype.piFinset fun _ : ι → Fin (g + 1) => Finset.Icc (-2 ^ g : ℤ) (2 ^ g)) :
        Set ((ι → Fin (g + 1)) → ℤ)) :=
    fun _ hq => Finset.mem_coe.mpr (coeff_table_mem_pi_finset hq)
  have hfin := Set.Finite.of_injOn hmaps (inj_on_bounded_coeff_table g) (Finset.finite_toSet _)
  refine ⟨hfin.toFinset, ?_, fun q hq => hfin.mem_toFinset.mpr hq⟩
  have auxiliaryBlockCompatibility : id ≤ G := fun b => (Nat.le_self_pow (by omega) b).trans
    ((Nat.pow_le_pow_left (by omega) _).trans (hGG'.1.2 b))
  rw [← Set.ncard_eq_toFinset_card _ hfin]
  calc _ ≤ _ := Set.ncard_le_ncard_of_injOn _ hmaps (inj_on_bounded_coeff_table g)
    _ = _ := by rw [Set.ncard_coe_finset, card_coeff_table_space]
    _ ≤ G (G g) := pow_succ_pow_le_growth_twice hGG'.1 hc
    _ ≤ G' g := (Function.id_le_iterate_of_id_le auxiliaryBlockCompatibility 97 (G (G g))).trans (hGG'.2 g)

end ArithmeticCore.FrobeniusProjectiveFiltration.Vojta
