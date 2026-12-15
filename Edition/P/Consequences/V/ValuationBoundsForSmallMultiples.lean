/- Reading edition
Defines the size of points near the identity in normalized coordinates and uses a
quadratic addition error to bound the size of natural multiples.
-/

module
public import P.Consequences.P.ProductCompatibilitySetup

@[expose] public section

noncomputable section
namespace ArithmeticResults.LogCotangent2.ReductionTorsionBoundReduction
open MvPolynomial

structure GaussianRayAgreement (S : ProductCompatibility) (O : ValuationSubring S.E) : Type where
  o : Fin (S.r + 1)
  e : Fin (S.r + 1) → S.E
  inChart : S.ω.InChart2 o e
  zeroEval : (0 : S.G.RationalPoint2 S.E).Has2 e
  integral : ∀ l, e l ∈ O
  add : ∀ (p q : S.G.RationalPoint2 S.E) x y (γ γ' : O.ValueGroup), p.Has2 x → q.Has2 y → x o = 1 → y o = 1 → γ < 1 →
    γ' < 1 → (∀ l, O.valuation (x l - e l) ≤ γ) → (∀ l, O.valuation (y l - e l) ≤ γ') →
    ∃ z, (p + q).Has2 z ∧ z o = 1 ∧ ∀ l, O.valuation (z l - x l - y l + e l) ≤ γ * γ'

namespace GaussianRayAgreement
variable {S : ProductCompatibility} {O : ValuationSubring S.E} (C : GaussianRayAgreement S O)

def normalizedRep2 (Y : S.G.RationalPoint2 S.E) : Fin (S.r + 1) → S.E :=
  open Classical in if h : ∃ y, Y.Has2 y ∧ y C.o = 1 then h.choose else C.e

def size (Y : S.G.RationalPoint2 S.E) : O.ValueGroup :=
  Finset.univ.sup' Finset.univ_nonempty fun l => O.valuation (C.normalizedRep2 Y l - C.e l)

def Small2 (Y : S.G.RationalPoint2 S.E) : Prop :=
  ∃ y, Y.Has2 y ∧ y C.o = 1 ∧ ∀ l, O.valuation (y l - C.e l) < 1

theorem restrict_eq_of_normalized_rep {Y : S.G.RationalPoint2 S.E} {y} (hY : Y.Has2 y) (hy : y C.o = 1) : C.normalizedRep2 Y = y := by
  have h : ∃ y, Y.Has2 y ∧ y C.o = 1 := ⟨y, hY, hy⟩
  unfold normalizedRep2
  rw [dif_pos h]
  obtain ⟨hz, hzSpec17⟩ := h.choose_spec
  obtain ⟨u, -, hu⟩ := hz.exists_finite_approx_smul hY
  have hu1 : u = 1 := by simpa [hu, hzSpec17] using hy
  rw [hu1, one_smul] at hu
  exact hu.symm

theorem Small2.has_transfer {Y : S.G.RationalPoint2 S.E} (h : C.Small2 Y) : Y.Has2 (C.normalizedRep2 Y) ∧ C.normalizedRep2 Y C.o = 1 := by
  obtain ⟨y, hY, hy, -⟩ := h
  rw [C.restrict_eq_of_normalized_rep hY hy]
  exact ⟨hY, hy⟩

theorem size_le_iff3 (Y : S.G.RationalPoint2 S.E) (γ : O.ValueGroup) :
    C.size Y ≤ γ ↔ ∀ l, O.valuation (C.normalizedRep2 Y l - C.e l) ≤ γ := by
  simp [size, Finset.sup'_le_iff]

theorem exists_coordinate_attaining_size (Y : S.G.RationalPoint2 S.E) : ∃ l, C.size Y = O.valuation (C.normalizedRep2 Y l - C.e l) := by
  obtain ⟨l, -, hl⟩ := Finset.exists_mem_eq_sup' Finset.univ_nonempty
    fun l => O.valuation (C.normalizedRep2 Y l - C.e l)
  exact ⟨l, hl⟩

theorem Small2.size_lt_one2 {Y : S.G.RationalPoint2 S.E} (h : C.Small2 Y) : C.size Y < 1 := by
  obtain ⟨y, hY, hy, hl⟩ := h
  rw [size, Finset.sup'_lt_iff]
  intro l _
  rw [C.restrict_eq_of_normalized_rep hY hy]
  exact hl l

theorem small_of_normalized_size_lt_one {Y : S.G.RationalPoint2 S.E} {y} (hY : Y.Has2 y) (hy : y C.o = 1) (h : C.size Y < 1) :
    C.Small2 Y := by
  refine ⟨y, hY, hy, fun l => lt_of_le_of_lt ?_ h⟩
  rw [← C.restrict_eq_of_normalized_rep hY hy]
  exact (C.size_le_iff3 Y _).1 le_rfl l

theorem normalizedRep_zero : C.normalizedRep2 0 = C.e := C.restrict_eq_of_normalized_rep C.zeroEval C.inChart.2.1

theorem size_zero2 : C.size 0 = 0 := by
  refine le_antisymm ?_ zero_le'
  rw [size_le_iff3, normalizedRep_zero]
  intro l
  simp

theorem Small2.eq_zero_of_size_eq_zero {Y : S.G.RationalPoint2 S.E} (h : C.Small2 Y) (h0 : C.size Y = 0) : Y = 0 := by
  obtain ⟨hY, -⟩ := h.has_transfer
  have he : C.normalizedRep2 Y = C.e := by
    funext l
    have hl := (C.size_le_iff3 Y 0).1 h0.le l
    exact sub_eq_zero.1 ((Valuation.zero_iff _).1 (le_antisymm hl zero_le'))
  rw [he] at hY
  exact hY.ext C.zeroEval

theorem small_of_reduces_to_zero {u : S.G.RationalPoint2 S.E} (h : S.reducesTo2 O u 0) : C.Small2 u := by
  obtain ⟨x, y, hx, hy, ⟨hXIntegral, o', -, hoPrimeSpec⟩, hxy⟩ := h
  obtain ⟨c, -, rfl⟩ := C.zeroEval.exists_finite_approx_smul hy
  have he : ∀ l, O.valuation (C.e l) ≤ 1 := fun l => (O.valuation_le_one_iff _).2 (C.integral l)
  have hxl : ∀ l, O.valuation (x l) ≤ 1 := fun l => (O.valuation_le_one_iff _).2 (hXIntegral l)
  have heO : C.e C.o = 1 := C.inChart.2.1
  have hdiff : ∀ l, O.valuation (x l - c * C.e l) < 1 := fun l => by simpa using hxy l
  have hc : 1 ≤ O.valuation c := by
    by_contra hc
    push_neg at hc
    have h1 : O.valuation (c * C.e o') < 1 := by
      rw [map_mul]
      exact lt_of_le_of_lt (mul_le_of_le_one_right' (he o')) hc
    have h2 : O.valuation (x o') < 1 :=
      calc O.valuation (x o') = O.valuation ((x o' - c * C.e o') + c * C.e o') := by congr 1; ring
        _ ≤ max _ _ := Valuation.map_add _ _ _
        _ < 1 := max_lt (hdiff o') h1
    exact h2.ne hoPrimeSpec
  have hSelection : O.valuation (x C.o - c) < 1 := by simpa [heO] using hdiff C.o
  have hxo : O.valuation (x C.o) = 1 := by
    have hxc : O.valuation (x C.o) = O.valuation c :=
      calc O.valuation (x C.o) = O.valuation ((x C.o - c) + c) := by congr 1; ring
        _ = O.valuation c := Valuation.map_add_eq_of_lt_right _ (lt_of_lt_of_le hSelection hc)
    exact le_antisymm (hxl _) (hxc ▸ hc)
  have hx0 : x C.o ≠ 0 := fun h0 => by simp [h0] at hxo
  refine ⟨(x C.o)⁻¹ • x, hx.smul (inv_ne_zero hx0), by simp [hx0], fun l => ?_⟩
  have auxiliaryBlockCompatibility : ((x C.o)⁻¹ • x) l - C.e l = (x C.o)⁻¹ * ((x l - c * C.e l) - (x C.o - c) * C.e l) := by
    simp only [Pi.smul_apply, smul_eq_mul]
    field_simp
    ring
  rw [auxiliaryBlockCompatibility, map_mul, map_inv₀, hxo, inv_one, one_mul]
  refine lt_of_le_of_lt (Valuation.map_sub _ _ _) (max_lt (hdiff l) ?_)
  rw [map_mul]
  exact lt_of_le_of_lt (mul_le_of_le_one_right' (he l)) hSelection

theorem Small2.shift_nsmul {Q : S.G.RationalPoint2 S.E} (h : C.Small2 Q) (m : ℕ) : C.Small2 (m • Q) ∧
    ∀ l, O.valuation (C.normalizedRep2 (m • Q) l - C.e l - m * (C.normalizedRep2 Q l - C.e l)) ≤ C.size Q * C.size Q := by
  obtain ⟨hQ, hOpenAux3⟩ := h.has_transfer
  have hs := h.size_lt_one2
  have hRestrictLe2 : ∀ l, O.valuation (C.normalizedRep2 Q l - C.e l) ≤ C.size Q := (C.size_le_iff3 Q _).1 le_rfl
  have hss : C.size Q * C.size Q ≤ C.size Q := mul_le_of_le_one_left' hs.le
  induction m with
  | zero =>
    rw [zero_nsmul, C.normalizedRep_zero]
    refine ⟨⟨C.e, C.zeroEval, C.inChart.2.1, fun l => by simp⟩, fun l => by simp⟩
  | succ m ih =>
    obtain ⟨hm, hml⟩ := ih
    obtain ⟨hM, hZero4⟩ := hm.has_transfer
    have hWitness : O.valuation (m : S.E) ≤ 1 := (O.valuation_le_one_iff _).2 (natCast_mem O m)
    have hx : ∀ l, O.valuation (C.normalizedRep2 (m • Q) l - C.e l) ≤ C.size Q := fun l =>
      calc O.valuation (C.normalizedRep2 (m • Q) l - C.e l)
          = O.valuation ((C.normalizedRep2 (m • Q) l - C.e l - m * (C.normalizedRep2 Q l - C.e l)) +
              m * (C.normalizedRep2 Q l - C.e l)) := by congr 1; ring
        _ ≤ max _ _ := Valuation.map_add _ _ _
        _ ≤ C.size Q := max_le ((hml l).trans hss)
            (by rw [map_mul]; exact (mul_le_of_le_one_left' hWitness).trans (hRestrictLe2 l))
    obtain ⟨z, hz, hzSpec17, hz4⟩ := C.add (m • Q) Q _ _ (C.size Q) (C.size Q) hM hQ hZero4 hOpenAux3 hs hs hx hRestrictLe2
    rw [succ_nsmul, C.restrict_eq_of_normalized_rep hz hzSpec17]
    refine ⟨⟨z, hz, hzSpec17, fun l => ?_⟩, fun l => ?_⟩
    · refine lt_of_le_of_lt ?_ hs
      calc O.valuation (z l - C.e l)
          = O.valuation ((z l - C.normalizedRep2 (m • Q) l - C.normalizedRep2 Q l + C.e l) +
              ((C.normalizedRep2 (m • Q) l - C.e l) + (C.normalizedRep2 Q l - C.e l))) := by congr 1; ring
        _ ≤ max _ _ := Valuation.map_add _ _ _
        _ ≤ C.size Q := max_le ((hz4 l).trans hss)
            ((Valuation.map_add _ _ _).trans (max_le (hx l) (hRestrictLe2 l)))
    · push_cast
      calc O.valuation (z l - C.e l - (m + 1) * (C.normalizedRep2 Q l - C.e l))
          = O.valuation ((z l - C.normalizedRep2 (m • Q) l - C.normalizedRep2 Q l + C.e l) +
              (C.normalizedRep2 (m • Q) l - C.e l - m * (C.normalizedRep2 Q l - C.e l))) := by congr 1; ring
        _ ≤ max _ _ := Valuation.map_add _ _ _
        _ ≤ _ := max_le (hz4 l) (hml l)

theorem Small2.size_nsmul_le {Q : S.G.RationalPoint2 S.E} (h : C.Small2 Q) (m : ℕ) :
    C.size (m • Q) ≤ max (O.valuation (m : S.E)) (C.size Q) * C.size Q := by
  obtain ⟨-, hml⟩ := GaussianRayAgreement.Small2.shift_nsmul C h m
  rw [size_le_iff3]
  intro l
  have hRestrictLe2 := (C.size_le_iff3 Q _).1 le_rfl l
  calc O.valuation (C.normalizedRep2 (m • Q) l - C.e l)
      = O.valuation ((C.normalizedRep2 (m • Q) l - C.e l - m * (C.normalizedRep2 Q l - C.e l)) +
          m * (C.normalizedRep2 Q l - C.e l)) := by congr 1; ring
    _ ≤ max _ _ := Valuation.map_add _ _ _
    _ ≤ _ := max_le ((hml l).trans (mul_le_mul' (le_max_right _ _) le_rfl))
        (by rw [map_mul]; exact mul_le_mul' (le_max_left _ _) hRestrictLe2)

end GaussianRayAgreement
end ArithmeticResults.LogCotangent2.ReductionTorsionBoundReduction
