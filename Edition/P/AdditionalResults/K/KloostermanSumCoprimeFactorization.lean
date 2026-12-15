/- Reading edition
Uses the Chinese remainder equivalence on units and additive characters to factor
Kloosterman sums over coprime moduli with adjusted coefficients.
-/

module

public import P.AdditionalResults.K.KloostermanSumSymmetries
public import P.AdditionalResults.C.CoprimeAdditiveCharacterFactorization


@[expose] public section

namespace ZMod

private noncomputable def chineseRemainderUnits {m n : ℕ} (hmn : m.Coprime n) :
    (ZMod (m * n))ˣ ≃* (ZMod m)ˣ × (ZMod n)ˣ :=
  (Units.mapEquiv (chineseRemainder hmn).toMulEquiv).trans MulEquiv.prodUnits

private lemma chineseRemainderUnits_fst {m n : ℕ} (hmn : m.Coprime n) (x : (ZMod (m * n))ˣ) :
    (((chineseRemainderUnits hmn x).1 : (ZMod m)ˣ) : ZMod m) =
      castHom (dvd_mul_right m n) (ZMod m) (x : ZMod (m * n)) := by
  simp [chineseRemainderUnits, MulEquiv.prodUnits, chineseRemainder, Prod.fst_zmod_cast]

private lemma chineseRemainderUnits_snd {m n : ℕ} (hmn : m.Coprime n) (x : (ZMod (m * n))ˣ) :
    (((chineseRemainderUnits hmn x).2 : (ZMod n)ˣ) : ZMod n) =
      castHom (dvd_mul_left n m) (ZMod n) (x : ZMod (m * n)) := by
  simp [chineseRemainderUnits, MulEquiv.prodUnits, chineseRemainder, Prod.snd_zmod_cast]

private lemma stdAddChar_mul_modulus {m n : ℕ} [NeZero m] [NeZero n] (hmn : m.Coprime n)
    (y : ZMod (m * n)) :
    stdAddChar y =
      stdAddChar (castHom (dvd_mul_right m n) (ZMod m) y * (n : ZMod m)⁻¹) *
        stdAddChar (castHom (dvd_mul_left n m) (ZMod n) y * (m : ZMod n)⁻¹) := by
  have key := stdAddChar_intCast_coprime_mul hmn (y.val : ℤ)
  simp only [Int.cast_natCast, natCast_zmod_val] at key
  rw [key, castHom_apply, castHom_apply, cast_eq_val, cast_eq_val]

theorem kloostermanSum_coprime_mul {m n : ℕ} [NeZero m] [NeZero n] (hmn : m.Coprime n)
    (h k : ℤ) :
    kloostermanSum (m * n) h k =
      kloostermanSum m (h * (n : ZMod m)⁻¹) (k * (n : ZMod m)⁻¹) *
        kloostermanSum n (h * (m : ZMod n)⁻¹) (k * (m : ZMod n)⁻¹) := by
  rw [kloostermanSum, kloostermanSum, kloostermanSum, Finset.sum_mul_sum, ← Fintype.sum_prod_type']
  refine Fintype.sum_equiv (chineseRemainderUnits hmn).toEquiv _ _ fun x => ?_
  simp only [MulEquiv.toEquiv_eq_coe, EquivLike.coe_coe]
  rw [stdAddChar_mul_modulus hmn, ← Prod.fst_inv, ← Prod.snd_inv, ← map_inv,
    chineseRemainderUnits_fst, chineseRemainderUnits_fst, chineseRemainderUnits_snd,
    chineseRemainderUnits_snd]
  simp only [map_add, map_mul, map_intCast]
  congr 2 <;> ring

end ZMod
