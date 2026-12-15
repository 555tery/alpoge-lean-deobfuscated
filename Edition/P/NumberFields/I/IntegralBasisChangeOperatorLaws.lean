/- Reading edition
Derives operator laws for an arithmetic model with an integral basis change, including
relation monotonicity, vanishing on zero, subadditivity over sums and stability of
scalar-fixed points.
-/

import P.NumberFields.A.ArithmeticModelExistenceInterfaces

section

open scoped ENNReal
noncomputable section
namespace ArithmeticCore.NumberFields
open AuxiliaryTheory NumberField Module

variable {A : ArithmeticModel} {F : Type} [Field F] [NumberField F] {ω : Basis (Fin (finrank ℚ F)) ℤ (𝓞 F)}
  {B : ArithmeticModel2 A F}
namespace IntegralBasisChange2

theorem op_rel_le (h : IntegralBasisChange2 (ω := ω) B) (ℓ : Nat.Primes) {ι κ : Type} [Fintype ι]
    [Fintype κ]
    (t : Matrix κ ι (𝓞 F)) (X Y : (B.pl ℓ).T.toSubmoduleModel.Sub ι) :
    (B.pl ℓ).T.rel (B.op ℓ t X) (B.op ℓ t Y) ≤ (B.pl ℓ).T.rel X Y := by
  set P := h.pow ℓ
  have hd : ((Fintype.card (Fin (finrank ℚ F)) : ℕ) : ℝ≥0∞) ≠ 0 := by
    simpa using (Module.finrank_pos (R := ℚ) (M := F)).ne'
  have key := P.rel (B.op ℓ t X) (B.op ℓ t Y)
  rw [h.e_op, h.e_op] at key
  have base := P.rel X Y
  have hle := (A.pl ℓ).T.rel_map_le (restrictScalarsMatrix ω t) (P.e ι X) (P.e ι Y)
  rw [← key, ← base] at hle
  exact (ENNReal.mul_le_mul_iff_right hd (ENNReal.natCast_ne_top _)).1 hle

theorem op_scaled_rel_le (h : IntegralBasisChange2 (ω := ω) B) (ℓ : Nat.Primes) {ι κ : Type} [Fintype ι] [Fintype κ]
    (t : Matrix κ ι (𝓞 F)) (s : ℝ) {X : (B.pl ℓ).T.toSubmoduleModel.Sub ι} (hX : X ∈ (B.pl ℓ).T.C ι) :
    B.op ℓ t ((B.pl ℓ).T.scale2 s X) = (B.pl ℓ).T.scale2 s (B.op ℓ t X) := by
  set P := h.pow ℓ
  apply (P.e κ).injective
  rw [h.e_op, P.scale2, P.scale2, h.e_op, ← SubmoduleGrowthTheory.shift_map (t := restrictScalarsMatrix ω t) (hX := (P.mem X).1 hX)]

end IntegralBasisChange2

end ArithmeticCore.NumberFields

end

end

section

open scoped ENNReal BigOperators
noncomputable section
namespace ArithmeticCore.NumberFields
open AuxiliaryTheory NumberField Module

variable {A : ArithmeticModel} {F : Type} [Field F] [NumberField F] {ω : Basis (Fin (finrank ℚ F)) ℤ (𝓞 F)}
  {B : ArithmeticModel2 A F}
namespace ArithmeticModel2

private theorem op_mono (B : ArithmeticModel2 A F) (ℓ : Nat.Primes) {ι κ : Type} [Fintype ι] [Fintype κ]
    (t : Matrix κ ι (𝓞 F)) {S S' : (B.pl ℓ).T.toSubmoduleModel.Sub ι} (h : S ≤ S') : B.op ℓ t S ≤
        B.op ℓ t S' := by
  have := B.op_sup ℓ t S S'
  rw [sup_eq_right.2 h] at this
  rw [this]
  exact le_sup_left

private theorem op_zero_eq_bot (B : ArithmeticModel2 A F) (ℓ : Nat.Primes) {ι κ : Type} [Fintype ι] [Fintype κ]
    (S : (B.pl ℓ).T.toSubmoduleModel.Sub ι) : B.op ℓ (0 : Matrix κ ι (𝓞 F)) S = ⊥ := by
  have h := B.op_intMatrix ℓ (0 : Matrix κ ι ℤ) S
  rw [SubmoduleModel.Sub.map_zero2] at h
  simpa [intMatrixCast] using h

private theorem op_sum_le_sup (B : ArithmeticModel2 A F) (ℓ : Nat.Primes) {ι κ α : Type} [Fintype ι]
    [Fintype κ]
    (s : Finset α) (f : α → Matrix κ ι (𝓞 F)) (S : (B.pl ℓ).T.toSubmoduleModel.Sub ι) :
    B.op ℓ (∑ x ∈ s, f x) S ≤ s.sup fun x => B.op ℓ (f x) S := by
  classical
  induction s using Finset.induction_on with
  | empty => simp [op_zero_eq_bot]
  | insert a s ha ih =>
    rw [Finset.sum_insert ha, Finset.sup_insert]
    exact (B.op_add ℓ _ _ S).trans (sup_le_sup_left ih _)

omit [NumberField F] in
private theorem single_eq_coordinate_product {ι κ : Type} [Fintype ι] [Fintype κ] [DecidableEq ι] [DecidableEq κ]
    (k : κ) (i : ι) (a : 𝓞 F) :
    Matrix.single k i a = intMatrixCast (𝓞 F) (coordinateMatrix ℤ fun _ : Unit => k).transpose *
      ((Matrix.of fun _ _ : Unit => a) * intMatrixCast (𝓞 F) (coordinateMatrix ℤ fun _ : Unit => i)) := by
  ext k' i'
  by_cases hk : k' = k <;> by_cases hi : i' = i <;>
    simp [Matrix.mul_apply, coordinateMatrix, intMatrixCast, hk, hi, @eq_comm _ k k', @eq_comm _ i i']

theorem op_stable_pow_le (B : ArithmeticModel2 A F) (ℓ : Nat.Primes) {ι κ : Type} [Fintype ι] [Fintype κ]
    (t : Matrix κ ι (𝓞 F))
    (n : B.X ℓ) (hn : B.IsStableUnderIntegers ℓ n) : B.op ℓ t (n.pt.1.pow ι) ≤ n.pt.1.pow κ := by
  classical
  rw [Matrix.matrix_eq_sum_single t]
  refine (op_sum_le_sup B ℓ _ _ _).trans (Finset.sup_le fun k _ => ?_)
  refine (op_sum_le_sup B ℓ _ _ _).trans (Finset.sup_le fun i _ => ?_)
  rw [single_eq_coordinate_product, B.op_mul, B.op_mul, B.op_intMatrix, B.op_intMatrix]
  have hMapPowLe : (n.pt.1.pow ι).map (coordinateMatrix ℤ fun _ : Unit => i) ≤ n.pt.1 := by
    simpa [SubmoduleModel.Sub.pow_unit] using SubmoduleModel.Sub.map_pow_le (coordinateMatrix ℤ fun _ : Unit => i) n.pt.1
  have hSubBound := (op_mono B ℓ _ hMapPowLe).trans (hn (t k i))
  refine (SubmoduleModel.Sub.map_mono2 _ hSubBound).trans ?_
  simpa [SubmoduleModel.Sub.pow_unit] using SubmoduleModel.Sub.map_pow_le (coordinateMatrix ℤ fun _ : Unit => k).transpose
      (n.pt.1.pow Unit)

end ArithmeticModel2

end ArithmeticCore.NumberFields

end

end

section

open scoped ENNReal
noncomputable section
namespace ArithmeticCore.NumberFields
open AuxiliaryTheory NumberField Module

variable {A : ArithmeticModel} {F : Type} [Field F] [NumberField F] {ω : Basis (Fin (finrank ℚ F)) ℤ (𝓞 F)}
  {B : ArithmeticModel2 A F}
namespace IntegralBasisChange2

theorem isStable_nu (h : IntegralBasisChange2 (ω := ω) B) (ℓ : Nat.Primes) (y : B.M.F) (hy : B.isFiniteBasic y) :
    B.IsStableUnderIntegers ℓ ((B.pl ℓ).nu2 y) := by
  intro a
  set v := B.pl ℓ
  set t : Matrix Unit Unit (𝓞 F) := Matrix.of fun _ _ => a
  set P := h.pow ℓ
  have hOpLe := v.lubMapSpec y.center2 (Filtration2.finite_range_shift hy.1 _)
  change B.op ℓ t (v.lubMap y.center2).pt.1 ≤ (v.lubMap y.center2).pt.1
  set N := (v.lubMap y.center2).pt.1
  have hS : ∀ S, B.op ℓ t (v.placeImage S) ≤ v.placeImage S := fun S => by
    rw [← B.embeddingEq ℓ S]
    refine (B.op_sub ℓ t S).trans (B.placeImage ℓ |>.monotone ?_)
    have ht : toFieldMatrix t = (algebraMap (𝓞 F) F a) • (1 : Matrix Unit Unit F) := by
      ext i j; simp [t, toFieldMatrix]
    rw [ht]
    exact (SubmoduleModel.Sub.map_smul_matrix_le _ _ S).trans_eq (SubmoduleModel.Sub.map_one2 S)
  have hC : ∀ S, B.op ℓ t (v.placeImage S) ∈ v.T.C Unit := fun S => by
    rw [P.mem, h.e_op]
    exact (A.pl ℓ).T.mapMem _ _ ((P.mem _).1 (v.pure S).1)
  have hX : ∀ β : ℝ, B.op ℓ t (v.T.scale2 (-β) (v.placeImage (y.center2.step β))) ≤ N := fun β => by
    rw [h.op_scaled_rel_le ℓ t (-β) (v.pure _).1]
    exact ((v.T.shift_le_shift_iff (-β) (hC _) (v.pure _).1).2 (hS _)).trans (hOpLe.1 ⟨β, rfl⟩)
  rw [← (P.e Unit).le_iff_le, h.e_op]
  have h1 := ((P.e Unit).isLUB_image' (s := Set.range _)).2 hOpLe
  have h2 := (SubmoduleModel.Sub.gc_map_comap2 (restrictScalarsMatrix ω t)).isLUB_l_image h1
  refine h2.2 ?_
  rintro _ ⟨_, ⟨_, ⟨β, rfl⟩, rfl⟩, rfl⟩
  rw [← h.e_op, (P.e Unit).le_iff_le]
  exact hX β

end IntegralBasisChange2

end ArithmeticCore.NumberFields

end

end
