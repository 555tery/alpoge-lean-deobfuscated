/- Reading edition
Proves that increasing the base and exponent preserves polynomial size bounds, bounded
relations and descent states with unchanged restricted coordinates.
-/

module
public import P.Arithmetic.H.HeightDescentFramework

@[expose] public section

namespace ArithmeticCore.UniformSelection.PolyNorms

theorem pow_le_pow_of_le_of_le2 {X X' b b' : ℕ} (hX : 1 ≤ X) (hXBound9 : X ≤ X') (hb : b ≤ b') :
    X ^ b ≤ X' ^ b' :=
  (Nat.pow_le_pow_right hX hb).trans (Nat.pow_le_pow_left hXBound9 b')

theorem Small2.mono {X X' b b' : ℕ} {σ : Type} {P : MvPolynomial σ ℤ} (h : Small2 X b P) (hX : 1 ≤ X)
    (hXBound9 : X ≤ X') (hb : b ≤ b') : Small2 X' b' P :=
  ⟨h.1.trans hb, h.2.trans (pow_le_pow_of_le_of_le2 hX hXBound9 hb)⟩

theorem SmallUnivariate.mono {X X' b b' : ℕ} {σ : Type} {q : Polynomial (MvPolynomial σ ℤ)}
    (h : SmallUnivariate X b q) (hX : 1 ≤ X) (hXBound9 : X ≤ X') (hb : b ≤ b') : SmallUnivariate X' b' q :=
  ⟨h.1.trans hb, fun k => (h.2 k).mono hX hXBound9 hb⟩

def SumProductState.mono {X X' b b' s r d : ℕ} {a : Fin d → ℚ} (S : SumProductState X b s r a) (hX : 1 ≤ X) (hXBound9 : X ≤ X')
    (hb : b ≤ b') : SumProductState X' b' s r a where
  left := S.left
  right := S.right
  inv := ⟨S.inv.1, S.inv.2.1, fun i j => (S.inv.2.2.1 i j).trans (pow_le_pow_of_le_of_le2 hX hXBound9 hb),
    fun i j => (S.inv.2.2.2 i j).trans (pow_le_pow_of_le_of_le2 hX hXBound9 hb)⟩
  scale := S.scale
  leadingBound := ⟨S.leadingBound.1, S.leadingBound.2.trans (pow_le_pow_of_le_of_le2 hX hXBound9 hb)⟩
  eqn := S.eqn
  entries2 := fun i => ⟨(S.entries2 i).1, (S.entries2 i).2.1.mono hX hXBound9 hb, (S.entries2 i).2.2⟩

theorem sumProductMonotone : SumProductMonotone :=
  ⟨fun _ _ _ _ _ _ _ _ S hX hXBound9 hb => ⟨S.mono (by omega) hXBound9 hb, rfl⟩,
    fun _ _ _ _ _ _ hX hXBound9 hκ ⟨H, h0, hs, he⟩ => ⟨H, h0, hs.mono (by omega) hXBound9 hκ, he⟩⟩

end ArithmeticCore.UniformSelection.PolyNorms
