/- Reading edition
Builds product codes and index-doubling codes encoding equations and nonvanishing
conditions, forms the elementary diagram sequence of a point, and uses compactness to show
failure of satisfaction is locally open.
-/

import P.Vojta.C.ComplexDefinabilityInterfaceStatements
noncomputable section
namespace ArithmeticCore.Vojta
namespace OpenComplementProof
open MvPolynomial V.SchemeSetting2 SearchHeights2 Encodable

theorem val_comp_ring_hom {R S F : Type} [CommRing R] [CommRing S] [FunLike F R S] [RingHomClass F R S] (f : F)
    (v : ℕ → R) (c : SearchProcedure2) : c.val (fun i => f (v i)) = f (c.val v) := by
  unfold SearchProcedure2.val
  rw [map_list_sum, List.map_map]
  congr 1
  apply List.map_congr_left
  intro m _
  simp only [Function.comp_apply, map_mul, map_list_prod, List.map_map]
  split_ifs <;> simp [Function.comp_def]

theorem val_eq_aeval {R : Type} [CommRing R] (v : ℕ → R) (c : SearchProcedure2) :
    c.val v = aeval v (c.val (X : ℕ → MvPolynomial ℕ ℤ)) := by
  rw [← val_comp_ring_hom (aeval (R := ℤ) v)]; simp only [aeval_X]

def doubleVariableIndices (c : SearchProcedure2) : SearchProcedure2 := c.map fun m => (m.1, m.2.map (2 * ·))

def nz (c : SearchProcedure2) : SearchProcedure2 := ((doubleVariableIndices c).map fun m => (m.1, 1 :: m.2)) ++ [(true, [])]

def productCode (l : List SearchProcedure2) : SearchProcedure2 := l.foldr SearchProcedure2.mul [(false, [])]

theorem val_liftIndex {R : Type} [CommRing R] (c : SearchProcedure2) (v : ℕ → R) : (doubleVariableIndices c).val v =
    c.val fun j => v (2 * j) := by
  simp [doubleVariableIndices, SearchProcedure2.val, List.map_map, Function.comp_def]

theorem val_nz {R : Type} [CommRing R] (c : SearchProcedure2) (v : ℕ → R) : (nz c).val v = v 1 * (doubleVariableIndices c).val v - 1 := by
  simp only [nz, SearchProcedure2.val, List.map_append, List.sum_append, List.map_map, Function.comp_def, List.map_cons,
    List.prod_cons, List.map_nil, List.sum_cons, List.sum_nil, List.prod_nil]
  rw [← List.sum_map_mul_left]
  simp only [mul_left_comm (v 1)]
  simp [sub_eq_add_neg]

theorem mix_rows_even (x y : ℕ → ℂ) (j : ℕ) : interleave6 x y (2 * j) = x j := by simp [interleave6]

theorem mix_rows_one2 (x y : ℕ → ℂ) : interleave6 x y 1 = y 0 := by simp [interleave6]

theorem val_productCode (h : SignedPolynomialCorrectness) (l : List SearchProcedure2) (x : ℕ → ℂ) :
    (productCode l).val x = (l.map fun c => c.val x).prod := by
  induction l with
  | nil => simp [productCode, SearchProcedure2.val]
  | cons c l ih =>
    simp only [productCode, List.foldr_cons, List.map_cons, List.prod_cons] at ih ⊢
    rw [val_eq_aeval, (h c _).2.2.1, map_mul, ← val_eq_aeval, ← val_eq_aeval, ih]

open scoped Classical in
def diagramCodes (E : List SearchProcedure2) (x : ℕ → ℂ) : ℕ → List SearchProcedure2
  | 0 => E
  | n + 1 => match (decode n : Option SearchProcedure2) with
    | none => []
    | some c => if c.val x = 0 then [doubleVariableIndices c] else [nz c]

theorem satisfies_liftIndex_iff (c : SearchProcedure2) (x : ℕ → ℂ) : HasAuxiliarySolution [doubleVariableIndices c] x ↔ c.val x = 0 := by
  simp only [HasAuxiliarySolution, List.mem_singleton, forall_eq, val_liftIndex, mix_rows_even, exists_const]

theorem satisfies_nz_iff (c : SearchProcedure2) (x : ℕ → ℂ) : HasAuxiliarySolution [nz c] x ↔ c.val x ≠ 0 := by
  simp only [HasAuxiliarySolution, List.mem_singleton, forall_eq, val_nz, val_liftIndex, mix_rows_even, mix_rows_one2]
  constructor
  · rintro ⟨y, hy⟩ h0
    rw [h0, mul_zero, zero_sub] at hy
    exact one_ne_zero (neg_eq_zero.mp hy)
  · intro h0
    exact ⟨fun _ => (c.val x)⁻¹, by simp [h0]⟩

end OpenComplementProof
open MvPolynomial V.SchemeSetting2 SearchHeights2 Encodable OpenComplementProof
open scoped Classical

theorem open_complement_criterion : OpenComplementStatement := by
  intro jump_iterate_property hTLeL hCompact2 E x hx
  obtain ⟨N, hN⟩ : ∃ N, ¬∃ x', ∀ i ≤ N, HasAuxiliarySolution (diagramCodes E x i) x' := by
    by_contra hc
    obtain ⟨x', hx'⟩ := hCompact2 (diagramCodes E x) fun N => by
      by_contra h
      exact hc ⟨N, h⟩
    refine hx (hTLeL.shadow E x' x (fun p => ?_) (hx' 0))
    obtain ⟨r, hr, -⟩ := (jump_iterate_property.code [] []).2.2.2.2.2.2 p
    have key := hx' (encode r + 1)
    simp only [diagramCodes, encodek] at key
    rw [← hr, ← val_eq_aeval, ← val_eq_aeval]
    split_ifs at key with h0
    · exact ⟨fun _ => h0, fun _ => (satisfies_liftIndex_iff r x').mp key⟩
    · exact ⟨fun h1 => absurd h1 ((satisfies_nz_iff r x').mp key), fun h1 => absurd h1 h0⟩
  let L : List SearchProcedure2 := (List.range N).filterMap fun n => (decode n : Option SearchProcedure2)
  refine ⟨L.filter fun c => c.val x = 0, productCode (L.filter fun c => c.val x ≠ 0), ?_, ?_, ?_⟩
  · intro c hc
    simpa using (List.mem_filter.mp hc).2
  · rw [val_productCode jump_iterate_property.code]
    refine List.prod_ne_zero fun h0 => ?_
    obtain ⟨c, hc, e⟩ := List.mem_map.mp h0
    exact (by simpa using (List.mem_filter.mp hc).2 : c.val x ≠ 0) e
  · intro x' hA hd hE
    refine hN ⟨x', fun i hi => ?_⟩
    cases i with
    | zero => exact hE
    | succ n =>
      simp only [diagramCodes]
      cases hDecomp : (decode n : Option SearchProcedure2) with
      | none => exact ⟨0, by simp⟩
      | some c =>
        have hcLarge : c ∈ L := List.mem_filterMap.mpr ⟨n, List.mem_range.mpr (by omega), hDecomp⟩
        simp only
        split_ifs with h0
        · exact (satisfies_liftIndex_iff c x').mpr (hA c (List.mem_filter.mpr ⟨hcLarge, by simpa using h0⟩))
        · refine (satisfies_nz_iff c x').mpr fun h1 => hd ?_
          rw [val_productCode jump_iterate_property.code]
          exact List.prod_eq_zero (List.mem_map.mpr ⟨c, List.mem_filter.mpr ⟨hcLarge, by simpa using h0⟩, h1⟩)

end ArithmeticCore.Vojta
