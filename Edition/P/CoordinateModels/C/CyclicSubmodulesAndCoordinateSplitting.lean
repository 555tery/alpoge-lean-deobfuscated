/- Reading edition
Classifies submodules of cyclic spans over ℤ/pⁿℤ using powers of p and describes
coordinate erasure by joining with a line and intersecting with its complementary
hyperplane.
-/

module

public import P.CoordinateModels.T.TransvectionsAndIntegerGradings
public import P.CoordinateModels.S.SubmodulesModPowerPrime

@[expose] public section

set_option linter.unusedSectionVars false
noncomputable section
namespace AuxiliaryTheory.CoordinateModels.CoordinateSplitting
open AuxiliaryTheory.PrimeCoordinates

section Lattice
variable {α : Type*} [Lattice α] [BoundedOrder α] [IsModularLattice α] {A A' : α} (c : IsCompl A A') (B : α)
include c

theorem split_sup_eq_sup : ((B ⊔ A) ⊓ A' ⊔ B ⊓ A) ⊔ A = B ⊔ A := by
  rw [sup_assoc, sup_eq_right.2 (inf_le_right : B ⊓ A ≤ A), inf_sup_assoc_of_le _ le_sup_right,
    c.symm.sup_eq_top, inf_top_eq]

theorem split_inf_eq_inf : ((B ⊔ A) ⊓ A' ⊔ B ⊓ A) ⊓ A = B ⊓ A := by
  rw [sup_comm, sup_inf_assoc_of_le _ inf_le_right, inf_assoc, c.symm.inf_eq_bot, inf_bot_eq, sup_bot_eq]
end Lattice

variable {p m : ℕ} [Fact p.Prime] {N N' : Condition p m} {a : ℕ}

theorem ideal_eq_span_prime_pow {n : ℕ} (I : Ideal (ZMod (p ^ n))) : ∃ i ≤ n, I = .span {(p : ZMod (p ^ n)) ^ i} := by
  have hCastSurj : Function.Surjective (Int.castRingHom (ZMod (p ^ n))) := ZMod.ringHom_surjective _
  obtain ⟨d, hd⟩ := (IsPrincipalIdealRing.principal (I.comap (Int.castRingHom (ZMod (p ^ n))))).principal
  have dvd : d ∣ (p : ℤ) ^ n := by
    rw [← Ideal.mem_span_singleton, ← Ideal.submodule_span_eq, ← hd, Ideal.mem_comap, ← Nat.cast_pow, map_natCast,
      ZMod.natCast_self]
    exact I.zero_mem
  obtain ⟨i, hi, assoc⟩ := (dvd_prime_pow (Nat.prime_iff_prime_int.1 Fact.out) n).1 dvd
  refine ⟨i, hi, ?_⟩
  rw [← I.map_comap_of_surjective _ hCastSurj, hd, Ideal.submodule_span_eq, Ideal.span_singleton_eq_span_singleton.2 assoc,
    Ideal.map_span, Set.image_singleton, map_pow, map_natCast]

theorem eq_linePoint_of_le_span {v : LevelVector p m} (h : N ≤ toFamily2 v) : ∃ j ≤ m + 1, N = linearCombo v j := by
  obtain ⟨i, hi, e⟩ := ideal_eq_span_prime_pow (N.comap (LinearMap.toSpanSingleton _ _ v))
  refine ⟨m + 1 - i, Nat.sub_le _ _, ?_⟩
  rw [← Submodule.map_comap_eq_self (h.trans (LinearMap.span_singleton_eq_range _ _ v).le), e, linearCombo,
    Nat.sub_sub_self hi, ← Ideal.submodule_span_eq, Submodule.map_span, Set.image_singleton]
  rfl

theorem linePoint_le_span (v : LevelVector p m) (j : ℕ) : linearCombo v j ≤ toFamily2 v :=
  (Submodule.span_singleton_le_iff_mem _ _).2 (Submodule.smul_mem _ _ (Submodule.mem_span_singleton_self v))

theorem disjoint_linePoint_of_le_hyp {g : LinearGroup p m} {l : ℕ} (h : N ≤ hyp g l) (j : ℕ) :
    Disjoint N (linearCombo (PrimeCoordinates.survives g l) j) :=
  (isCompl_span_hyp g l).disjoint.symm.mono h (linePoint_le_span _ j)

theorem basisLine_le_hyp_of_ne (g : LinearGroup p m) {l l' : ℕ} (h : l' ≠ l) : toFamily2 (PrimeCoordinates.survives g l') ≤ hyp g l :=
  Submodule.span_mono (Set.singleton_subset_iff.2 ⟨l', h, rfl⟩)

theorem isCompl_basisLine_hyp (a : ℕ) : IsCompl (toFamily2 (basisVector a) : Condition p m) (hyp 1 a) := isCompl_span_hyp 1 a

theorem map_erase_eq_sup_inf_hyp (B : Condition p m) (a : ℕ) : B.map (consequence_of_common_and_shared a) =
    (B ⊔ toFamily2 (basisVector a)) ⊓ hyp 1 a := by
  have hSubCoord : ∀ v : LevelVector p m, consequence_of_common_and_shared a v = v - v a • basisVector a :=
      fun v => by simp [consequence_of_common_and_shared]
  have line : ∀ r : ZMod (p ^ (m + 1)), r • basisVector a ∈ (toFamily2 (basisVector a) : Condition p m) :=
    fun r => Submodule.smul_mem _ r (Submodule.mem_span_singleton_self _)
  ext w
  rw [Submodule.mem_map, Submodule.mem_inf, mem_hyp_one_iff]
  constructor
  · rintro ⟨v, hWitness, rfl⟩
    rw [hSubCoord]
    exact ⟨Submodule.sub_mem _ (Submodule.mem_sup_left hWitness) (Submodule.mem_sup_right (line _)), by simp⟩
  · rintro ⟨hw, h0⟩
    obtain ⟨v, hWitness, z, hz, rfl⟩ := Submodule.mem_sup.1 hw
    obtain ⟨r, rfl⟩ := Submodule.mem_span_singleton.1 hz
    have hr : r = -v a := eq_neg_of_add_eq_zero_right (by simpa using h0)
    exact ⟨v, hWitness, by rw [hSubCoord, hr, neg_smul, sub_eq_add_neg]⟩

theorem homogeneous_single_of_split (h : N ≤ hyp 1 a) (h' : N' ≤ toFamily2 (basisVector a)) (c : ℤ) :
    PositivelyHomogeneous (Finsupp.single a c) (N ⊔ N') := by
  refine le_antisymm (sup_le ?_ ?_) (iSup_le fun _ => inf_le_left)
  · refine le_iSup_of_le 0 (le_inf le_sup_left fun v hWitness => ?_)
    refine (Finsupp.mem_supported' _ _).2 fun l hl => ?_
    obtain rfl : l = a := by_contra fun ne => hl (Finsupp.single_eq_of_ne ne)
    exact mem_hyp_one_iff.1 (h hWitness)
  · refine le_iSup_of_le c (le_inf le_sup_right (h'.trans ((Submodule.span_singleton_le_iff_mem _ _).2 ?_)))
    exact Finsupp.single_mem_supported _ _ Finsupp.single_eq_same

theorem other_basisLine_hyp_compatible {l : ℕ} (h : l ≠ a) : compatibleAt 1 a (toFamily2 (basisVector l) :
    Condition p m) ∧ compatibleAt 1 a (hyp 1 l : Condition p m) :=
  ⟨.inl ⟨Submodule.fg_span_singleton _, basisLine_le_hyp_of_ne 1 h⟩, .inr ⟨cofinite_hyp 1 l, Submodule.subset_span ⟨a, h.symm, rfl⟩⟩⟩

end AuxiliaryTheory.CoordinateModels.CoordinateSplitting
