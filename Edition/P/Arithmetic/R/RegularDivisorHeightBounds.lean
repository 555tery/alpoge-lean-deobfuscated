/- Reading edition
Combines local equation regularity, evaluation of integer powers and products, and place
norm identities to derive height bounds for weighted divisors.
-/

module
public import P.Arithmetic.W.WeilFunctionReductionStatements
public import P.Arithmetic.L.LocalRingsAndPointEvaluation

@[expose] public section

noncomputable section
namespace ArithmeticCore.Complete2.RegularDivisorHeightBound
open AlgebraicGeometry NumberField TopologicalSpace ArithmeticCore.V.SchemeSetting2 ArithmeticCore.V.Vojta
    ArithmeticCore.Complete2.Variety2

variable {k : Type} [Field k] {V : Variety2 k}

private theorem is_unit_at_one (x : V.X) : IsUnitAt2 x (1 : V.K) :=
  ⟨one_ne_zero, ⟨1, map_one _⟩, by rw [inv_one]; exact ⟨1, map_one _⟩⟩

private theorem is_unit_at_pow {x : V.X} {u : V.K} (hu : IsUnitAt2 x u) : ∀ m : ℕ, IsUnitAt2 x (u ^ m)
  | 0 => by rw [pow_zero]; exact is_unit_at_one x
  | m + 1 => by rw [pow_succ]; exact (is_unit_at_pow hu m).mul hu

private theorem is_unit_at_zpow {x : V.X} {u : V.K} (hu : IsUnitAt2 x u) : ∀ m : ℤ, IsUnitAt2 x (u ^ m)
  | .ofNat m => by rw [Int.ofNat_eq_natCast, zpow_natCast]; exact is_unit_at_pow hu m
  | .negSucc m => by rw [zpow_negSucc]; exact (is_unit_at_pow hu (m + 1)).inv2

private theorem isUnitAt_prod {x : V.X} {ι : Type} (s : Finset ι) (u : ι → V.K)
    (hu : ∀ a ∈ s, IsUnitAt2 x (u a)) :
    IsUnitAt2 x (∏ a ∈ s, u a) := by
  classical
  induction s using Finset.induction_on with
  | empty => rw [Finset.prod_empty]; exact is_unit_at_one x
  | insert a s ha ih =>
    rw [Finset.prod_insert ha]
    exact (hu a (Finset.mem_insert_self a s)).mul
      (ih fun b hb => hu b (Finset.mem_insert_of_mem hb))

section Values
variable {F : Type} [Field F] [Algebra k F] (P : V.RationalPoint2 F)

private theorem value_one : P.value2 1 = 1 := by
  rw [← map_one (algebraMap k V.K), RationalPoint2.value_algebraMap, map_one]

private theorem value_pow {u : V.K} (hu : IsUnitAt2 P.pt u) :
    ∀ m : ℕ, P.value2 (u ^ m) = P.value2 u ^ m
  | 0 => by rw [pow_zero, pow_zero, value_one]
  | m + 1 => by
    rw [pow_succ, pow_succ, P.value_mul7 (is_unit_at_pow hu m).2.1 hu.2.1, value_pow hu m]

private theorem value_zpow {u : V.K} (hu : IsUnitAt2 P.pt u) :
    ∀ m : ℤ, P.value2 (u ^ m) = P.value2 u ^ m
  | .ofNat m => by rw [Int.ofNat_eq_natCast, zpow_natCast, zpow_natCast, value_pow P hu]
  | .negSucc m => by
    rw [zpow_negSucc, zpow_negSucc, P.value_inv2 (is_unit_at_pow hu (m + 1)), value_pow P hu]

private theorem value_finset_prod {ι : Type} (s : Finset ι) (u : ι → V.K)
    (hu : ∀ a ∈ s, IsUnitAt2 P.pt (u a)) :
    P.value2 (∏ a ∈ s, u a) = ∏ a ∈ s, P.value2 (u a) := by
  classical
  induction s using Finset.induction_on with
  | empty => rw [Finset.prod_empty, Finset.prod_empty, value_one]
  | insert a s ha ih =>
    have hs : ∀ b ∈ s, IsUnitAt2 P.pt (u b) := fun b hb => hu b (Finset.mem_insert_of_mem hb)
    rw [Finset.prod_insert ha, Finset.prod_insert ha,
      P.value_mul7 (hu a (Finset.mem_insert_self a s)).2.1 (isUnitAt_prod s u hs).2.1, ih hs]

private theorem isRegularAt_aeval_and_value_aeval4 {σ : Type} (τ : σ → V.K) (hτ : ∀ j, IsRegularAt2 P.pt (τ j))
    (H : MvPolynomial σ ℤ) :
    IsRegularAt2 P.pt (MvPolynomial.aeval τ H) ∧
      P.value2 (MvPolynomial.aeval τ H) = MvPolynomial.aeval (P.value2 ∘ τ) H := by
  induction H using MvPolynomial.induction_on with
  | C m =>
    have hm : MvPolynomial.aeval τ (MvPolynomial.C m) = algebraMap k V.K (m : k) := by simp
    rw [hm]
    refine ⟨isRegularAt_algebraMap _ _, ?_⟩
    rw [RationalPoint2.value_algebraMap]
    simp
  | add p q hp hq =>
    rw [map_add, map_add]
    exact ⟨(localRing2 P.pt).add_mem hp.1 hq.1, by rw [P.value_add5 hp.1 hq.1, hp.2, hq.2]⟩
  | mul_X p j hp =>
    rw [map_mul, map_mul, MvPolynomial.aeval_X, MvPolynomial.aeval_X]
    exact ⟨(localRing2 P.pt).mul_mem hp.1 (hτ j), by rw [P.value_mul7 hp.1 (hτ j), hp.2]; rfl⟩

end Values

section Norms
variable (hL : ProductFormulaProperties) {F : Type} [Field F] [NumberField F] (w : IndexSet F)
include hL

private theorem norm_pos_of_ne_zero2 {x : F} (hx : x ≠ 0) : 0 < w.norm x :=
  lt_of_le_of_ne ((hL F).1 w x x).2.2.1 (fun h => hx (((hL F).1 w x x).2.2.2.1.1 h.symm))

private theorem log_norm_mul {x y : F} (hx : x ≠ 0) (hy : y ≠ 0) :
    Real.log (w.norm (x * y)) = Real.log (w.norm x) + Real.log (w.norm y) := by
  rw [((hL F).1 w x y).1, Real.log_mul (norm_pos_of_ne_zero2 hL w hx).ne' (norm_pos_of_ne_zero2 hL w hy).ne']

private theorem log_norm_one : Real.log (w.norm 1) = 0 := by
  have h := log_norm_mul hL w (one_ne_zero (α := F)) one_ne_zero
  rw [mul_one] at h
  linarith

private theorem log_norm_pow {x : F} (hx : x ≠ 0) :
    ∀ m : ℕ, Real.log (w.norm (x ^ m)) = m * Real.log (w.norm x)
  | 0 => by rw [pow_zero, log_norm_one hL w]; simp
  | m + 1 => by
    rw [pow_succ, log_norm_mul hL w (pow_ne_zero m hx) hx, log_norm_pow hx m]
    push_cast
    ring

private theorem log_norm_zpow {x : F} (hx : x ≠ 0) :
    ∀ m : ℤ, Real.log (w.norm (x ^ m)) = m * Real.log (w.norm x)
  | .ofNat m => by rw [Int.ofNat_eq_natCast, zpow_natCast, log_norm_pow hL w hx]; simp
  | .negSucc m => by
    rw [zpow_negSucc, ((hL F).1 w (x ^ (m + 1)) 1).2.1, Real.log_inv, log_norm_pow hL w hx,
      Int.cast_negSucc]
    push_cast
    ring

private theorem log_norm_finset_prod {ι : Type} (s : Finset ι) (x : ι → F) (hx : ∀ a ∈ s, x a ≠ 0) :
    Real.log (w.norm (∏ a ∈ s, x a)) = ∑ a ∈ s, Real.log (w.norm (x a)) := by
  classical
  induction s using Finset.induction_on with
  | empty => rw [Finset.prod_empty, Finset.sum_empty, log_norm_one hL w]
  | insert a s ha ih =>
    have hs : ∀ b ∈ s, x b ≠ 0 := fun b hb => hx b (Finset.mem_insert_of_mem hb)
    rw [Finset.prod_insert ha, Finset.sum_insert ha,
      log_norm_mul hL w (hx a (Finset.mem_insert_self a s)) (Finset.prod_ne_zero_iff.2 hs), ih hs]

private theorem log_bound_nonneg2 (N : ℕ+) : 0 ≤ Real.log (w.bound N) :=
  Real.log_nonneg ((hL F).2.1 w N 1).1

private theorem log_bound_mul (N N' : ℕ+) :
    Real.log (w.bound (N * N')) = Real.log (w.bound N) + Real.log (w.bound N') := by
  have h1 := ((hL F).2.1 w N N').1
  have h2 := ((hL F).2.1 w N' N).1
  rw [((hL F).2.1 w N N').2.1, Real.log_mul (by linarith) (by linarith)]

private theorem log_bound_one : Real.log (w.bound 1) = 0 := by
  have h := log_bound_mul hL w 1 1
  rw [mul_one] at h
  linarith

private theorem log_bound_pow2 (N : ℕ+) :
    ∀ m : ℕ, Real.log (w.bound (N ^ m)) = m * Real.log (w.bound N)
  | 0 => by rw [pow_zero, log_bound_one hL w]; simp
  | m + 1 => by
    rw [pow_succ, log_bound_mul hL w, log_bound_pow2 N m]
    push_cast
    ring

private theorem log_bound_finset_prod {ι : Type} (s : Finset ι) (N : ι → ℕ+) :
    Real.log (w.bound (∏ a ∈ s, N a)) = ∑ a ∈ s, Real.log (w.bound (N a)) := by
  classical
  induction s using Finset.induction_on with
  | empty => rw [Finset.prod_empty, Finset.sum_empty, log_bound_one hL w]
  | insert a s ha ih => rw [Finset.prod_insert ha, Finset.sum_insert ha, log_bound_mul hL w, ih]

end Norms

private theorem setOf_bounded_finite5 (e : ℕ) (σ : Type) [Finite σ] :
    {H : MvPolynomial σ ℤ | Bounded2 e H}.Finite := by
  classical
  let φ : MvPolynomial σ ℤ → (σ → Fin (e + 1)) → ℤ := fun H m =>
    H.coeff (Finsupp.equivFunOnFinite.symm fun i => (m i : ℕ))
  have hsupp : ∀ H : MvPolynomial σ ℤ, Bounded2 e H → ∀ m ∈ H.support, ∀ i, m i ≤ e :=
    fun H hH m hm i => (MvPolynomial.monomial_le_degreeOf i hm).trans
      ((MvPolynomial.degreeOf_le_totalDegree H i).trans hH.1)
  have hcoeff : ∀ H : MvPolynomial σ ℤ, Bounded2 e H → ∀ m, (H.coeff m).natAbs ≤ 2 ^ e := by
    intro H hH m
    by_cases hm : m ∈ H.support
    · exact (Finset.single_le_sum (f := fun a => (H.coeff a).natAbs) (fun _ _ => Nat.zero_le _)
        hm).trans hH.2
    · rw [MvPolynomial.notMem_support_iff.1 hm]
      simp
  refine Set.Finite.of_finite_image (f := φ) ?_ ?_
  · refine (Set.Finite.pi (t := fun _ => Set.Icc (-(2 ^ e : ℤ)) (2 ^ e))
      fun _ => Set.finite_Icc _ _).subset ?_
    rintro _ ⟨H, hH, rfl⟩ m _
    have h1 := hcoeff H hH (Finsupp.equivFunOnFinite.symm fun i => (m i : ℕ))
    have h2 : |φ H m| ≤ 2 ^ e := by
      rw [← Int.natCast_natAbs]
      exact_mod_cast h1
    exact abs_le.1 h2
  · intro H hH H' hHReal h
    ext m
    by_cases hm : ∀ i, m i ≤ e
    · have := congrFun h (fun i => ⟨m i, Nat.lt_succ_of_le (hm i)⟩)
      simpa [φ] using this
    · push Not at hm
      obtain ⟨i, hi⟩ := hm
      rw [MvPolynomial.notMem_support_iff.1 (fun h' => absurd (hsupp H hH m h' i) (not_le.2 hi)),
        MvPolynomial.notMem_support_iff.1 (fun h' => absurd (hsupp H' hHReal m h' i) (not_le.2 hi))]

private theorem aeval_ne_zero_of_algebraicIndependent3 [NumberField k] {n : ℕ} {τ : Fin n → V.K}
    (hτ : AlgebraicIndependent ℚ τ)
    {H : MvPolynomial (Fin n) ℤ} (hH : H ≠ 0) : MvPolynomial.aeval τ H ≠ 0 := by
  rw [← MvPolynomial.aeval_map_algebraMap ℚ]
  intro h
  apply hH
  have h2 : MvPolynomial.map (algebraMap ℤ ℚ) H = 0 := hτ (h.trans (map_zero _).symm)
  exact MvPolynomial.map_injective _ (algebraMap ℤ ℚ).injective_int (h2.trans (map_zero _).symm)

private theorem exists_isMaximizingPair3 [NumberField k] {q s : ℕ} (𝒜 : V.Atlas2 q s) {F : Type} [Field F]
    [NumberField F] [Algebra k F] (P : V.RationalPoint2 F) (hP : ∀ i, P.pt ∈ (𝒜.U i).1) (w : IndexSet F) :
    ∃ i, 𝒜.IsMaximizingPair P w i := by
  let M : Fin (q + 1) → ℝ := fun i => Finset.univ.fold max 1 fun j => w.norm (P.value2 (𝒜.t i j))
  obtain ⟨i, -, hi⟩ := Finset.exists_min_image Finset.univ M Finset.univ_nonempty
  refine ⟨i, hP i, fun i' _ B hB hBounded3 j => ?_⟩
  have h1 : M i' ≤ B := (Finset.fold_max_le B).2 ⟨hB, fun j _ => hBounded3 j⟩
  exact ((Finset.le_fold_max _).2 (Or.inr ⟨j, Finset.mem_univ j, le_rfl⟩)).trans
    ((hi i' (Finset.mem_univ _)).trans h1)

private theorem algOfSize_mono36 {g g' : ℕ} {τ K : Type} [CommRing K] {y : τ → K} {x : K} (h : g ≤ g')
    (hx : AlgOfSize2 g y x) : AlgOfSize2 g' y x := by
  obtain ⟨H, hH, hb, hz⟩ := hx
  exact ⟨H, hH, ⟨hb.1.trans h, hb.2.trans (Nat.pow_le_pow_right two_pos h)⟩, hz⟩

private theorem regular_mul_prod_local_equations {ι : Type} [Fintype ι] (D : ι → V.Divisor2) (n : ι → ℤ)
    (f : V.K) (hreg : ∀ x, IsRegularAt2 x (f * ∏ a, (D a).eqn x ^ n a)) (U : V.X.affineOpens)
    (h : ι → V.K)
    (hh : ∀ a, (D a).IsEquationOn2 U (h a)) : ∀ x ∈ U.1, IsRegularAt2 x (f * ∏ a, h a ^ n a) := by
  intro x hx
  have hsplit : f * ∏ a, h a ^ n a =
      (f * ∏ a, (D a).eqn x ^ n a) * ∏ a, (h a / (D a).eqn x) ^ n a := by
    rw [mul_assoc, ← Finset.prod_mul_distrib]
    congr 1
    refine Finset.prod_congr rfl fun a _ => ?_
    rw [← mul_zpow]
    congr 1
    field_simp [(D a).eqn_ne_zero x]
  rw [hsplit]
  exact (localRing2 x).mul_mem (hreg x)
    (isUnitAt_prod _ _ fun a _ => is_unit_at_zpow (hh a x hx) (n a)).2.1

private theorem exists_proper_closed_generic_conditions [NumberField k] (hU : GenericProperClosedFacts) {q s : ℕ} (𝒜 : V.Atlas2 q s)
    (hNonzero : ∀ i, ∃ x, x ∈ (𝒜.U i).1) (e : ℕ) {ι : Type} [Finite ι] (D : ι → V.Divisor2) (f : V.K)
    (hf : f ≠ 0) : ∃ Z : Closeds V.X, Z ≠ ⊤ ∧ ∀ x ∉ Z, (∀ i, x ∈ (𝒜.U i).1) ∧ IsUnitAt2 x f ∧
      (∀ a, x ∉ (D a).support2) ∧ ∀ H : MvPolynomial (Fin V.dim) ℤ, H ≠ 0 → Bounded2 e H →
        IsUnitAt2 x (MvPolynomial.aeval 𝒜.τ H) := by
  obtain ⟨h1, h2, h3⟩ := hU k V
  let Φ : Set V.K := insert f ((fun H => MvPolynomial.aeval 𝒜.τ H) '' {H | H ≠ 0 ∧ Bounded2 e H})
  have hΦ : Φ.Finite := (((setOf_bounded_finite5 e (Fin V.dim)).subset fun H hH => hH.2).image _).insert f
  have h0 : (0 : V.K) ∉ Φ := by
    rintro (h | ⟨H, hH, h⟩)
    · exact hf h.symm
    · exact aeval_ne_zero_of_algebraicIndependent3 𝒜.independent hH.1 h
  obtain ⟨Z₁, hFirst2, hZSub⟩ := h1 Φ hΦ h0
  choose Z₂ hZNondeg3 hZMem5 using fun a => h2 (D a)
  let Z₃ : Closeds V.X := ⟨(⋂ i, ((𝒜.U i).1 : Set V.X))ᶜ,
    (isOpen_iInter_of_finite fun i => (𝒜.U i).1.isOpen).isClosed_compl⟩
  have hNeTop7 : Z₃ ≠ ⊤ := by
    intro h
    have hg : genericPoint V.X ∈ Z₃ := by rw [h]; exact trivial
    exact hg (Set.mem_iInter.2 fun i => genericPoint_mem_of_mem (hNonzero i).choose_spec)
  obtain ⟨Z, hDataZ, hle⟩ := h3 (Option (Option ι)) (fun o => o.elim Z₁ fun o' => o'.elim Z₃ Z₂) (by
    rintro (_ | _ | a)
    exacts [hFirst2, hNeTop7, hZNondeg3 a])
  refine ⟨Z, hDataZ, fun x hx => ⟨?_, ?_, ?_, ?_⟩⟩
  · have hLogBound33 : x ∉ Z₃ := fun h => hx (hle (some none) h)
    exact Set.mem_iInter.1 (not_not.1 hLogBound33)
  · exact hZSub x (fun h => hx (hle none h)) f (Set.mem_insert f _)
  · exact fun a h => hx (hle (some (some a)) (hZMem5 a h))
  · exact fun H hH hb => hZSub x (fun h => hx (hle none h)) _
      (Set.mem_insert_of_mem f ⟨H, ⟨hH, hb⟩, rfl⟩)

end ArithmeticCore.Complete2.RegularDivisorHeightBound

namespace ArithmeticCore.Complete2
open NumberField ArithmeticCore.V.SchemeSetting2 ArithmeticCore.V.Vojta Variety2 RegularDivisorHeightBound

theorem regular_divisor_height_bound : RegularDivisorHeightBound := by
  intro hL hApprox hDual3 hHeight6 hWeil hBase8 G hIteratedEstimate k _ _ V ι _ D l n f hl hf hreg
  obtain ⟨q, s, 𝒜, hNonzero, heq⟩ := hApprox k V ι D
  choose h hh using heq
  obtain ⟨g, hg⟩ : ∃ g, 𝒜.Size2 g := by
    choose equalityExponent hgs using fun i j => (hDual3 k V 𝒜.τ 𝒜.independent).1 (𝒜.t i j)
    refine ⟨q + s + ∑ i, ∑ j, equalityExponent i j, Nat.le_add_right _ _, fun i j => algOfSize_mono36 ?_ (hgs i j)⟩
    have h1 : equalityExponent i j ≤ ∑ j, equalityExponent i j :=
      Finset.single_le_sum (fun _ _ => Nat.zero_le _) (Finset.mem_univ j)
    have h2 : ∑ j, equalityExponent i j ≤ ∑ i, ∑ j, equalityExponent i j :=
      Finset.single_le_sum (f := fun i => ∑ j, equalityExponent i j) (fun _ _ => Nat.zero_le _)
        (Finset.mem_univ i)
    omega
  have hmem : ∀ i, f * ∏ a, h a i ^ n a ∈ Algebra.adjoin k (Set.range (𝒜.t i)) := fun i =>
    ((𝒜.embedCoordVars i) _).1
      (regular_mul_prod_local_equations D n f hreg (𝒜.U i) (fun a => h a i) fun a => hh a i)
  choose N₁ hN₁ using fun i => hHeight6 k V (Fin s) (𝒜.t i) _ (hmem i) (factorialPNat (G g))
  choose N₂ hN₂ using fun a i =>
    hWeil k V (D a) (l a) (𝒜.U i) (h a i) s (𝒜.t i) (hl a) (hh a i) (𝒜.embedCoordVars i)
      (factorialPNat (G g))
  obtain ⟨Z, hDataZ, hZPow⟩ := exists_proper_closed_generic_conditions hBase8 𝒜 hNonzero (G g) D f hf
  refine ⟨Z, ∏ i, (N₁ i * ∏ a, N₂ a i ^ (n a).natAbs), hDataZ, ?_⟩
  intro F _ _ _ P w hP
  obtain ⟨hU4, hPf, hPs, hPointMem2⟩ := hZPow P.pt hP
  have htRegular : ∀ i j, IsRegularAt2 P.pt (𝒜.t i j) := fun i j =>
    ((𝒜.embedCoordVars i) (𝒜.t i j)).2 (Algebra.subset_adjoin ⟨j, rfl⟩) P.pt (hU4 i)
  rcases hIteratedEstimate g k V q s 𝒜 hg F P hU4 with ⟨H, hHNonneg, hErrorBound, hEstimate11⟩ | hb
  · exfalso
    have hWitness := (isRegularAt_aeval_and_value_aeval4 P 𝒜.τ (fun j => htRegular 0 (𝒜.base j)) H).2
    rw [hEstimate11] at hWitness
    exact (P.value_ne_zero_iff_isUnitAt.2 (hPointMem2 H hHNonneg hErrorBound)) hWitness
  obtain ⟨i, hi⟩ := exists_isMaximizingPair3 𝒜 P hU4 w
  have hBounded3 := hb w i hi
  have h1 := (hN₁ i F P w (htRegular i) hBounded3).2
  have h2 : ∀ a, |l a F P w + Real.log (w.norm (P.value2 (h a i)))| ≤ Real.log (w.bound (N₂ a i)) :=
    fun a => hN₂ a i F P w (hU4 i) (hPs a) hBounded3
  have hu : ∀ a, IsUnitAt2 P.pt (h a i) := fun a => by
    have he : IsUnitAt2 P.pt ((D a).eqn P.pt) := not_not.1 (hPs a)
    have := (hh a i P.pt (hU4 i)).mul he
    rwa [div_mul_cancel₀ _ ((D a).eqn_ne_zero P.pt)] at this
  have hne' : ∀ a, P.value2 (h a i) ≠ 0 := fun a => P.value_ne_zero_iff_isUnitAt.2 (hu a)
  have hfNeZero2 : P.value2 f ≠ 0 := P.value_ne_zero_iff_isUnitAt.2 hPf
  have hVal2 : P.value2 (f * ∏ a, h a i ^ n a) = P.value2 f * ∏ a, P.value2 (h a i) ^ n a := by
    rw [P.value_mul7 hPf.2.1 (isUnitAt_prod _ _ fun a _ => is_unit_at_zpow (hu a) (n a)).2.1,
      value_finset_prod P _ _ fun a _ => is_unit_at_zpow (hu a) (n a)]
    exact congrArg _ (Finset.prod_congr rfl fun a _ => value_zpow P (hu a) (n a))
  have hlog : Real.log (w.norm (P.value2 (f * ∏ a, h a i ^ n a))) =
      Real.log (w.norm (P.value2 f)) + ∑ a, (n a : ℝ) * Real.log (w.norm (P.value2 (h a i))) := by
    rw [hVal2, log_norm_mul hL w hfNeZero2 (Finset.prod_ne_zero_iff.2 fun a _ => zpow_ne_zero _ (hne' a)),
      log_norm_finset_prod hL w _ _ fun a _ => zpow_ne_zero _ (hne' a)]
    exact congrArg _ (Finset.sum_congr rfl fun a _ => log_norm_zpow hL w (hne' a) (n a))
  have hF : Real.log (w.norm (P.value2 (f * ∏ a, h a i ^ n a))) ≤ Real.log (w.bound (N₁ i)) := by
    refine Real.log_le_log (norm_pos_of_ne_zero2 hL w ?_) h1
    rw [hVal2]
    exact mul_ne_zero hfNeZero2 (Finset.prod_ne_zero_iff.2 fun a _ => zpow_ne_zero _ (hne' a))
  have hPointwise : ∀ a, -((n a : ℝ) * Real.log (w.norm (P.value2 (h a i)))) ≤
      (n a : ℝ) * l a F P w + ((n a).natAbs : ℝ) * Real.log (w.bound (N₂ a i)) := by
    intro a
    have habs : -((n a : ℝ) * (l a F P w + Real.log (w.norm (P.value2 (h a i))))) ≤
        ((n a).natAbs : ℝ) * Real.log (w.bound (N₂ a i)) := by
      refine (neg_le_abs _).trans ?_
      rw [abs_mul, Nat.cast_natAbs, Int.cast_abs]
      exact mul_le_mul_of_nonneg_left (h2 a) (abs_nonneg _)
    linarith
  have hN : Real.log (w.bound (N₁ i)) + ∑ a, ((n a).natAbs : ℝ) * Real.log (w.bound (N₂ a i)) ≤
      Real.log (w.bound (∏ i, (N₁ i * ∏ a, N₂ a i ^ (n a).natAbs))) := by
    have hi' : Real.log (w.bound (N₁ i)) + ∑ a, ((n a).natAbs : ℝ) * Real.log (w.bound (N₂ a i)) =
        Real.log (w.bound (N₁ i * ∏ a, N₂ a i ^ (n a).natAbs)) := by
      rw [log_bound_mul hL w, log_bound_finset_prod hL w]
      exact congrArg _ (Finset.sum_congr rfl fun a _ => (log_bound_pow2 hL w _ _).symm)
    rw [hi', log_bound_finset_prod hL w]
    exact Finset.single_le_sum
      (f := fun i => Real.log (w.bound (N₁ i * ∏ a, N₂ a i ^ (n a).natAbs)))
      (fun _ _ => log_bound_nonneg2 hL w _) (Finset.mem_univ i)
  have hsum := Finset.sum_le_sum fun a (_ : a ∈ Finset.univ) => hPointwise a
  rw [Finset.sum_add_distrib, Finset.sum_neg_distrib] at hsum
  linarith

end ArithmeticCore.Complete2
