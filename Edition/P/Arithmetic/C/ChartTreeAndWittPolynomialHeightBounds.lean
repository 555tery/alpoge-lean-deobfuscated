/- Reading edition
Establishes chart window and filtration estimates, proves stabilization of iterated chart
substitutions, and constructs Witt coordinate polynomials with controlled weight and
specialized coefficients.
-/

module
public import P.Arithmetic.A.AuxiliaryPolynomialChartRequirements

@[expose] public section

noncomputable section
namespace ArithmeticCore.UniformSelection.AuxVar.HeightEstimates2
open MvPolynomial WittAuxiliary AuxiliaryTheory.CoordinateModels.WittPolynomials ArithmeticCore.UniformSelection.AuxVar

section Weight
variable {p : ℕ}

theorem weight_eq_sum4 {σ : Type} [Fintype σ] (w : σ → ℕ) (b : σ →₀ ℕ) :
    Finsupp.weight w b = ∑ v, b v * w v := by
  rw [Finsupp.weight_apply, Finsupp.sum_fintype _ _ (by simp)]
  simp only [smul_eq_mul]

theorem weight_mono2 {σ : Type} [Fintype σ] {w w' : σ → ℕ} (h : ∀ v, w v ≤ w' v) (b : σ →₀ ℕ) :
    Finsupp.weight w b ≤ Finsupp.weight w' b := by
  rw [weight_eq_sum4, weight_eq_sum4]
  exact Finset.sum_le_sum fun v _ => Nat.mul_le_mul_left _ (h v)

theorem chart_row_weight_le_total {s m : ℕ} (i : Fin s) (v : Fin s × Fin m) : rowPrimePowerWeight p i v ≤ chartVariableWeight p v := by
  unfold rowPrimePowerWeight chartVariableWeight
  split_ifs
  · exact Nat.le_mul_of_pos_left _ (Nat.succ_pos _)
  · exact Nat.zero_le _

theorem weight_chartRowWeight_eq_sum2 {s m : ℕ} (i : Fin s) (a : Fin s × Fin m →₀ ℕ) :
    Finsupp.weight (rowPrimePowerWeight p i) a = ∑ j : Fin m, a (i, j) * p ^ ((j : ℕ) + 1) := by
  rw [weight_eq_sum4, Fintype.sum_prod_type, Finset.sum_comm]
  refine Finset.sum_congr rfl fun j _ => ?_
  simp [rowPrimePowerWeight, mul_ite]

variable [Fact p.Prime]

theorem exponent_le_total_weight {s m : ℕ} (b : Fin s × Fin m →₀ ℕ) (v : Fin s × Fin m) :
    b v ≤ Finsupp.weight (chartVariableWeight p) b := by
  have hWeightPos : 0 < chartVariableWeight p v := by
    unfold chartVariableWeight
    exact Nat.mul_pos (Nat.succ_pos _) (pow_pos (Fact.out : p.Prime).pos _)
  rw [weight_eq_sum4]
  calc b v ≤ b v * chartVariableWeight p v := Nat.le_mul_of_pos_right _ hWeightPos
    _ ≤ ∑ u, b u * chartVariableWeight p u :=
      Finset.single_le_sum (f := fun u => b u * chartVariableWeight p u) (fun _ _ => Nat.zero_le _) (Finset.mem_univ v)

theorem finite_weight_le_of_pos (s m N : ℕ) :
    {b : Fin s × Fin m →₀ ℕ | Finsupp.weight (chartVariableWeight p) b ≤ N}.Finite := by
  refine (Set.finite_range fun f : Fin s × Fin m → Fin (N + 1) =>
    Finsupp.equivFunOnFinite.symm fun v => (f v : ℕ)).subset fun b hb => ?_
  refine ⟨fun v => ⟨b v, Nat.lt_succ_of_le ((exponent_le_total_weight b v).trans hb)⟩, ?_⟩
  ext v
  simp

end Weight

section Shell
variable (p : ℕ) [Fact p.Prime] {s m : ℕ} (l : ℕ)

theorem minimalWeight_mono {y y' w₀ : ℕ} (h : y ≤ y') {b : Fin s × Fin m →₀ ℕ} (hb : InChartWeightWindow p l y w₀ b) :
    InChartWeightWindow p l y' w₀ b := by
  obtain ⟨h1, h2, h3⟩ := hb
  have hT : (0 : ℤ) ≤ (p : ℤ) ^ m := by positivity
  refine ⟨fun i => (h1 i).trans ?_, h2, h3.trans ?_⟩
  · exact mul_le_mul_of_nonneg_right (by exact_mod_cast h) hT
  · exact Nat.add_le_add_left (Nat.mul_le_mul_right _ h) _

theorem minimal_weight_add_bound {w₀ : ℕ} {b : Fin s × Fin m →₀ ℕ} (hb : Finsupp.weight (chartVariableWeight p) b ≤ w₀) :
    InChartWeightWindow p l (w₀ + l) w₀ b := by
  have hT : 1 ≤ p ^ m := Nat.one_le_pow _ _ (Fact.out : p.Prime).pos
  refine ⟨fun i => ?_, hb, ?_⟩
  · have hd : Finsupp.weight (rowPrimePowerWeight p i) b ≤ w₀ := (weight_mono2 (chart_row_weight_le_total i) b).trans hb
    have hT' : (1 : ℤ) ≤ (p : ℤ) ^ m := by exact_mod_cast hT
    have hd' : ((Finsupp.weight (rowPrimePowerWeight p i) b : ℕ) : ℤ) ≤ w₀ := by exact_mod_cast hd
    have hw : (w₀ : ℤ) ≤ w₀ * (p : ℤ) ^ m := le_mul_of_one_le_right (by positivity) hT'
    have hCastWeightNonneg : (0 : ℤ) ≤ ((Finsupp.weight (rowPrimePowerWeight p i) b : ℕ) : ℤ) := by positivity
    have hMulPowNonneg : (0 : ℤ) ≤ l * (p : ℤ) ^ m := by positivity
    rw [abs_le]
    push_cast
    constructor <;> nlinarith
  · calc w₀ ≤ (w₀ + l) * p ^ m := (Nat.le_add_right w₀ l).trans (Nat.le_mul_of_pos_right _ hT)
      _ ≤ _ := Nat.le_add_left _ _

theorem exists_window_entry {c w₀ : ℕ} {b : Fin s × Fin m →₀ ℕ} (hb : Finsupp.weight (chartVariableWeight p) b ≤ w₀)
    (hc : ¬ InChartWeightWindow p l c w₀ b) :
    ∃ y, c < y ∧ y ≤ w₀ + l ∧ InChartWeightWindow p l y w₀ b ∧ ¬ InChartWeightWindow p l (y - 1) w₀ b := by
  classical
  have hex : ∃ y, InChartWeightWindow p l y w₀ b := ⟨_, minimal_weight_add_bound p l hb⟩
  have hpos : c < Nat.find hex := by
    by_contra h
    exact hc (minimalWeight_mono p l (not_lt.1 h) (Nat.find_spec hex))
  exact ⟨Nat.find hex, hpos, Nat.find_min' hex (minimal_weight_add_bound p l hb), Nat.find_spec hex,
    Nat.find_min hex (by omega)⟩

theorem initial_weight_le {c w₀ : ℕ} {b : Fin s × Fin m →₀ ℕ} (hb : InChartWeightWindow p l c w₀ b) :
    w₀ ≤ (m * s * (l + c) + c) * p ^ m := by
  obtain ⟨h1, -, h3⟩ := hb
  have hWeightLe : ∀ i, Finsupp.weight (rowPrimePowerWeight p i) b ≤ (l + c) * p ^ m := fun i => by
    have h := (abs_le.1 (h1 i)).2
    have : ((Finsupp.weight (rowPrimePowerWeight p i) b : ℕ) : ℤ) ≤ (((l + c) * p ^ m : ℕ) : ℤ) := by push_cast; linarith
    exact_mod_cast this
  have hWeightLeMulSum : ∀ v : Fin s × Fin m, chartVariableWeight p v ≤ m * ∑ i, rowPrimePowerWeight p i v := fun v => by
    have hs : ∑ i, rowPrimePowerWeight p i v = p ^ ((v.2 : ℕ) + 1) := by simp [rowPrimePowerWeight]
    rw [hs]
    unfold chartVariableWeight
    exact Nat.mul_le_mul_right _ v.2.isLt
  have heq : Finsupp.weight (fun v => m * ∑ i, rowPrimePowerWeight p i v) b = m * ∑ i, Finsupp.weight (rowPrimePowerWeight p i) b := by
    simp only [weight_eq_sum4, Finset.mul_sum]
    rw [Finset.sum_comm]
    exact Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun v _ => by ring
  have hwt : Finsupp.weight (chartVariableWeight p) b ≤ m * ∑ i, Finsupp.weight (rowPrimePowerWeight p i) b := (weight_mono2 hWeightLeMulSum b).trans heq.le
  have hsum : ∑ i, Finsupp.weight (rowPrimePowerWeight p i) b ≤ s * ((l + c) * p ^ m) :=
    (Finset.sum_le_sum fun i _ => hWeightLe i).trans (by simp)
  calc w₀ ≤ Finsupp.weight (chartVariableWeight p) b + c * p ^ m := h3
    _ ≤ m * (s * ((l + c) * p ^ m)) + c * p ^ m :=
      Nat.add_le_add_right (hwt.trans (Nat.mul_le_mul_left _ hsum)) _
    _ = _ := by ring

end Shell

section Degree
variable {K R : Type} [Field K] [CommRing R] [Algebra K R] {s H : ℕ} (Φ : filtrationScore K R s H)

theorem pow_mem_of_mem_one2 {x : R} (hx : x ∈ Φ.F 1) (k : ℕ) : x ^ k ∈ Φ.F k := by
  induction k with
  | zero => simpa using Φ.one
  | succ k ih => rw [pow_succ]; exact Φ.mul ih hx

theorem prod_mem_space {ι : Type} (t : Finset ι) (y : ι → R) (e : ι → ℕ) (h : ∀ i ∈ t, y i ∈ Φ.F (e i)) :
    ∏ i ∈ t, y i ∈ Φ.F (∑ i ∈ t, e i) := by
  classical
  induction t using Finset.induction_on with
  | empty => simpa using Φ.one
  | insert a t ha ih =>
    rw [Finset.prod_insert ha, Finset.sum_insert ha]
    exact Φ.mul (h a (Finset.mem_insert_self a t)) (ih fun i hi => h i (Finset.mem_insert_of_mem hi))

theorem algebra_map_mem_level_zero (a : K) : algebraMap K R a ∈ Φ.F 0 := by
  rw [Algebra.algebraMap_eq_smul_one]
  exact Submodule.smul_mem _ a Φ.one

theorem eval_sum_monomials_mem_filtration {S σ ι : Type} [CommSemiring S] [Fintype σ] (c : S →+* R)
    (hc : ∀ z, c z ∈ Φ.F 0) (x : σ → R) (hx : ∀ i, x i ∈ Φ.F 1) (t : Finset ι) (a : ι → σ →₀ ℕ) (r : ι → S)
    {d : ℕ} (hd : ∀ j ∈ t, ∑ i, a j i ≤ d) : eval₂ c x (∑ j ∈ t, monomial (a j) (r j)) ∈ Φ.F d := by
  rw [eval₂_sum]
  refine Submodule.sum_mem _ fun j hj => Φ.mono (hd j hj) ?_
  rw [eval₂_monomial, Finsupp.prod_fintype _ _ (by simp)]
  simpa using Φ.mul (hc (r j)) (prod_mem_space Φ _ _ _ fun i _ => pow_mem_of_mem_one2 Φ (hx i) (a j i))

end Degree

section Edge
variable {p : ℕ} [Fact p.Prime] {K : Type} [Field K] [CharP K p] {R : Type} [CommRing R] [Algebra K R]
  {s H : ℕ} (Φ : filtrationScore K R s H)

theorem unit_coord_mem {g : ℕ} {y : R} {ξ : Fin s → R} (E : ImplicitChartRelation p K Φ g y ξ) (o : Option (Fin s)) :
    evalConstantCoeff2 p K (fun o : Option (Fin s) => o.elim y ξ) (pderiv o E.P) ∈ Φ.F (g - 1) := by
  have hP : pderiv o E.P = ∑ a ∈ E.P.support, monomial (a - Finsupp.single o 1) (E.P.coeff a * (a o : _)) := by
    conv_lhs => rw [E.P.as_sum]
    rw [map_sum]
    exact Finset.sum_congr rfl fun a _ => pderiv_monomial
  rw [evalConstantCoeff2, hP]
  refine eval_sum_monomials_mem_filtration Φ ((algebraMap K R).comp (WittVector.constantCoeff (p := p) (R := K)))
    (fun z => ?_) (fun o : Option (Fin s) => o.elim y ξ) (fun o => ?_) E.P.support
    (fun a => a - Finsupp.single o 1) (fun a => E.P.coeff a * (a o : WittVector p K)) fun a ha => ?_
  · rw [RingHom.comp_apply]
    exact algebra_map_mem_level_zero Φ _
  · cases o with
    | none => exact E.mem.1
    | some i => exact E.mem.2.1 i
  · have h1 := le_totalDegree ha
    rw [Finsupp.sum_fintype _ _ fun _ => rfl] at h1
    have h2 := E.deg
    calc ∑ i, (a - Finsupp.single o 1 : Option (Fin s) →₀ ℕ) i ≤ ∑ i, a i :=
          Finset.sum_le_sum fun i _ => by simp only [Finsupp.coe_tsub, Pi.sub_apply]; exact Nat.sub_le _ _
      _ ≤ g - 1 := by omega

theorem exchange_value_mem_space {g : ℕ} {y : R} {ξ : Fin s → R} (E : ImplicitChartRelation p K Φ g y ξ) (hg : 0 < g) : E.M ∈ Φ.F g := by
  refine Submodule.neg_mem _ ?_
  have h := Φ.mul E.mem.2.2.1 (unit_coord_mem Φ E (some E.i₀))
  rwa [show 1 + (g - 1) = g by omega] at h

theorem exchange_coeff_mem_space {g : ℕ} {y : R} {ξ : Fin s → R} (E : ImplicitChartRelation p K Φ g y ξ) (hg : 0 < g) : E.M' ∈ Φ.F g := by
  refine Submodule.neg_mem _ ?_
  have h := Φ.mul E.mem.2.2.2 (unit_coord_mem Φ E none)
  rwa [show 1 + (g - 1) = g by omega] at h

theorem unit_mul_inv {g : ℕ} {y : R} {ξ : Fin s → R} (E : ImplicitChartRelation p K Φ g y ξ) : E.M * E.M' = 1 := by
  have key : ∀ u u' a b : R, u * b = 1 → u' * a = 1 → -(u * a) * -(u' * b) = 1 :=
    fun u u' a b hb ha => by linear_combination (u' * a) * hb + ha
  exact key _ _ _ _ E.hu E.hu'

end Edge

section Frames
variable {p : ℕ} [Fact p.Prime] {K : Type} [Field K] [CharP K p] {R : Type} [CommRing R] [Algebra K R]
  {s H g m : ℕ} {Φ : filtrationScore K R s H} {B : Type} [DecidableEq B] (𝒯 : FilteredChartTree p K Φ g B)
  (η : B → Fin m → ChartPolynomial R s m) (N : ℕ)

theorem rank_zero_iff_root {β : B} : 𝒯.rk β = 0 ↔ β = 𝒯.root :=
  ⟨fun h => by
    by_contra hNonzero
    have := (𝒯.step β hNonzero).1
    omega, fun h => h ▸ 𝒯.base_eq⟩

theorem stage_polynomial_root (Q₀ : ChartPolynomial R s m) (n : ℕ) : iterateChartSubstitution p K 𝒯 η N Q₀ n 𝒯.root = Q₀ := by
  cases n <;> simp [iterateChartSubstitution]

theorem treeCoeff_ne_root (Q₀ : ChartPolynomial R s m) (n : ℕ) {β : B} (h : β ≠ 𝒯.root) :
    iterateChartSubstitution p K 𝒯 η N Q₀ (n + 1) β =
      scaledRowSubstitution (𝒯.pos β) (η β) (𝒯.E β h).M' N (iterateChartSubstitution p K 𝒯 η N Q₀ n (𝒯.par β)) := by
  simp only [iterateChartSubstitution, dif_neg h]

theorem exists_linear_extension (n : ℕ) (β : B) :
    ∃ L : ChartPolynomial R s m →ₗ[R] ChartPolynomial R s m, ∀ Q₀, iterateChartSubstitution p K 𝒯 η N Q₀ n β = L Q₀ := by
  induction n generalizing β with
  | zero => exact ⟨LinearMap.id, fun Q₀ => by simp [iterateChartSubstitution]⟩
  | succ n ih =>
    by_cases h : β = 𝒯.root
    · exact ⟨LinearMap.id, fun Q₀ => by rw [h, stage_polynomial_root]; rfl⟩
    · obtain ⟨L, hL⟩ := ih (𝒯.par β)
      refine ⟨LinearMap.mulLeft R (C ((𝒯.E β h).M' ^ N)) ∘ₗ
        (aeval fun v : Fin s × Fin m => if v.1 = 𝒯.pos β then η β v.2 else X v).toLinearMap ∘ₗ L,
        fun Q₀ => ?_⟩
      rw [treeCoeff_ne_root 𝒯 η N Q₀ n h, hL]
      rfl

theorem iterate_stable_of_rank_le (Q₀ : ChartPolynomial R s m) (n : ℕ) :
    ∀ β : B, 𝒯.rk β ≤ n → iterateChartSubstitution p K 𝒯 η N Q₀ (n + 1) β = iterateChartSubstitution p K 𝒯 η N Q₀ n β := by
  induction n with
  | zero =>
    intro β hβ
    rw [(rank_zero_iff_root 𝒯 (β := β)).1 (by omega), stage_polynomial_root, stage_polynomial_root]
  | succ n ih =>
    intro β hβ
    by_cases h : β = 𝒯.root
    · rw [h, stage_polynomial_root, stage_polynomial_root]
    · have h1 := (𝒯.step β h).1
      rw [treeCoeff_ne_root 𝒯 η N Q₀ _ h, treeCoeff_ne_root 𝒯 η N Q₀ _ h, ih _ (by omega)]

theorem iterate_eq_at_rank (Q₀ : ChartPolynomial R s m) {n : ℕ} {β : B} (hn : 𝒯.rk β ≤ n) :
    iterateChartSubstitution p K 𝒯 η N Q₀ n β = iterateChartSubstitution p K 𝒯 η N Q₀ (𝒯.rk β) β := by
  obtain ⟨k, rfl⟩ := Nat.exists_eq_add_of_le hn
  induction k with
  | zero => rfl
  | succ k ih =>
    rw [← add_assoc, iterate_stable_of_rank_le 𝒯 η N Q₀ _ β (by omega), ih (by omega)]

theorem tree_poly_at_depth (Q₀ : ChartPolynomial R s m) {β : B} (h : β ≠ 𝒯.root) :
    iterateChartSubstitution p K 𝒯 η N Q₀ (𝒯.rk β) β = scaledRowSubstitution (𝒯.pos β) (η β) (𝒯.E β h).M' N
      (iterateChartSubstitution p K 𝒯 η N Q₀ (𝒯.rk (𝒯.par β)) (𝒯.par β)) := by
  have h1 := (𝒯.step β h).1
  obtain ⟨r, hr⟩ : ∃ r, 𝒯.rk β = r + 1 := ⟨𝒯.rk β - 1, by omega⟩
  rw [hr, treeCoeff_ne_root 𝒯 η N Q₀ r h, iterate_eq_at_rank 𝒯 η N Q₀ (by omega)]

end Frames

section Counting4
variable {s m : ℕ}

def extendedIndex (a : Fin s × Fin m →₀ ℕ) (k : Fin s → ℕ) : CoordIndex (fun _ : Fin s => m + 1) →₀ ℕ :=
  Finsupp.equivFunOnFinite.symm fun v =>
    if h : v.1.2 = 0 then k v.1.1 else a (v.1.1, ⟨v.1.2 - 1, by have := v.2; simp only at this; omega⟩)

theorem extended_index_zero_coord (a : Fin s × Fin m →₀ ℕ) (k : Fin s → ℕ) (i : Fin s) :
    extendedIndex a k ⟨(i, 0), Nat.succ_pos m⟩ = k i := by
  simp [extendedIndex]

theorem extended_index_succ_coord (a : Fin s × Fin m →₀ ℕ) (k : Fin s → ℕ) (i : Fin s) (j : Fin m) :
    extendedIndex a k ⟨(i, (j : ℕ) + 1), Nat.succ_lt_succ j.isLt⟩ = a (i, j) := by
  simp [extendedIndex]

theorem extended_index_injective :
    Function.Injective fun x : (Fin s × Fin m →₀ ℕ) × (Fin s → ℕ) => extendedIndex x.1 x.2 := by
  rintro ⟨a, k⟩ ⟨a', k'⟩ h
  simp only at h
  have hk : k = k' := funext fun i => by
    have := DFunLike.congr_fun h ⟨(i, 0), Nat.succ_pos m⟩
    rwa [extended_index_zero_coord, extended_index_zero_coord] at this
  have ha : a = a' := Finsupp.ext fun v => by
    have := DFunLike.congr_fun h ⟨(v.1, (v.2 : ℕ) + 1), Nat.succ_lt_succ v.2.isLt⟩
    rwa [extended_index_succ_coord, extended_index_succ_coord] at this
  rw [hk, ha]

def finProdEquivCoordIdx (s m : ℕ) : Fin s × Fin (m + 1) ≃ CoordIndex (fun _ : Fin s => m + 1) where
  toFun x := ⟨(x.1, x.2), x.2.isLt⟩
  invFun v := (v.1.1, ⟨v.1.2, v.2⟩)
  left_inv _ := rfl
  right_inv _ := rfl

theorem prod_fintype_eq {M : Type} [CommMonoid M] (φ : CoordIndex (fun _ : Fin s => m + 1) → M) :
    ∏ v, φ v = ∏ i : Fin s, (φ ⟨(i, 0), Nat.succ_pos m⟩ *
      ∏ j : Fin m, φ ⟨(i, (j : ℕ) + 1), Nat.succ_lt_succ j.isLt⟩) := by
  rw [← (finProdEquivCoordIdx s m).prod_comp, Fintype.prod_prod_type]
  refine Finset.prod_congr rfl fun i _ => ?_
  rw [Fin.prod_univ_succ]
  rfl

theorem sum_coordIdx_eq_sum_split {M : Type} [AddCommMonoid M] (φ : CoordIndex (fun _ : Fin s => m + 1) → M) :
    ∑ v, φ v = ∑ i : Fin s, (φ ⟨(i, 0), Nat.succ_pos m⟩ +
      ∑ j : Fin m, φ ⟨(i, (j : ℕ) + 1), Nat.succ_lt_succ j.isLt⟩) := by
  rw [← (finProdEquivCoordIdx s m).sum_comp, Fintype.sum_prod_type]
  refine Finset.sum_congr rfl fun i _ => ?_
  rw [Fin.sum_univ_succ]
  rfl

theorem frobenius_weight_le (p : ℕ) [Fact p.Prime] (a : Fin s × Fin m →₀ ℕ) (k : Fin s → ℕ) {d : ℕ}
    (hk : ∀ i, k i ≤ p ^ m) (ha : ∀ i, Finsupp.weight (rowPrimePowerWeight p i) a ≤ d * p ^ m) :
    indexWeight p (1 : Fin s → ℝ) (extendedIndex a k) ≤ ((s * (d + 1) : ℕ) : ℝ) := by
  have hp : (0 : ℝ) < p := by exact_mod_cast (Fact.out : p.Prime).pos
  have key : indexWeight p (1 : Fin s → ℝ) (extendedIndex a k) =
      (∑ v, (extendedIndex a k v : ℝ) * (p : ℝ) ^ (v.1.2 + 1)) / (p : ℝ) ^ (m + 1) := by
    rw [indexWeight, Finsupp.weight_apply, Finsupp.sum_fintype _ _ (by simp), Finset.sum_div]
    refine Finset.sum_congr rfl fun v _ => ?_
    simp only [coordWeight, Pi.one_apply, one_mul, nsmul_eq_mul]
    ring
  have hw : ∀ i, (Finsupp.weight (rowPrimePowerWeight p i) a : ℝ) = ∑ j : Fin m, (a (i, j) : ℝ) * (p : ℝ) ^ ((j : ℕ) + 1) :=
    fun i => by rw [weight_chartRowWeight_eq_sum2]; push_cast; rfl
  rw [key, div_le_iff₀ (pow_pos hp _), sum_coordIdx_eq_sum_split]
  simp only [extended_index_zero_coord, extended_index_succ_coord]
  calc ∑ i : Fin s, ((k i : ℝ) * (p : ℝ) ^ (0 + 1) +
        ∑ j : Fin m, (a (i, j) : ℝ) * (p : ℝ) ^ ((j : ℕ) + 1 + 1))
      ≤ ∑ _i : Fin s, ((p : ℝ) ^ m * p + p * (d * (p : ℝ) ^ m)) := by
        refine Finset.sum_le_sum fun i _ => add_le_add ?_ ?_
        · rw [zero_add, pow_one]
          exact mul_le_mul_of_nonneg_right (by exact_mod_cast hk i) hp.le
        · calc ∑ j : Fin m, (a (i, j) : ℝ) * (p : ℝ) ^ ((j : ℕ) + 1 + 1)
              = p * ∑ j : Fin m, (a (i, j) : ℝ) * (p : ℝ) ^ ((j : ℕ) + 1) := by
                rw [Finset.mul_sum]
                exact Finset.sum_congr rfl fun j _ => by ring
            _ = p * (Finsupp.weight (rowPrimePowerWeight p i) a : ℝ) := by rw [hw]
            _ ≤ p * (d * (p : ℝ) ^ m) := mul_le_mul_of_nonneg_left (by exact_mod_cast ha i) hp.le
    _ = ((s * (d + 1) : ℕ) : ℝ) * (p : ℝ) ^ (m + 1) := by
        simp only [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
        push_cast
        ring

variable (K : Type) [Field K]

def wittMonomialLinearMap (A : Finset (Fin s × Fin m →₀ ℕ)) (n : ℕ) :
    (A × (Fin s → Fin (n + 1)) → K) →ₗ[K] CoordPolynomial K (fun _ : Fin s => m + 1) :=
  Fintype.linearCombination K fun x => monomial (extendedIndex x.1.1 fun i => (x.2 i : ℕ)) 1

def truncWittPolynomial {R : Type} [CommRing R] [Algebra K R] (A : Finset (Fin s × Fin m →₀ ℕ)) (n : ℕ)
    (ξ : Fin s → R) : (A × (Fin s → Fin (n + 1)) → K) →ₗ[K] ChartPolynomial R s m :=
  Fintype.linearCombination K fun x => monomial x.1.1 (∏ i, ξ i ^ (x.2 i : ℕ))

theorem coeff_linear_combination_eq (A : Finset (Fin s × Fin m →₀ ℕ)) (n : ℕ) (u : A × (Fin s → Fin (n + 1)) → K)
    (x : A × (Fin s → Fin (n + 1))) :
    (wittMonomialLinearMap K A n u).coeff (extendedIndex x.1.1 fun i => (x.2 i : ℕ)) = u x := by
  rw [wittMonomialLinearMap, Fintype.linearCombination_apply, coeff_sum]
  simp only [coeff_smul, coeff_monomial]
  rw [Finset.sum_eq_single x (fun y _ hy => by
    rw [if_neg, smul_zero]
    intro h
    have h' := extended_index_injective (a₁ := (y.1.1, fun i => (y.2 i : ℕ))) (a₂ := (x.1.1, fun i => (x.2 i : ℕ))) h
    simp only [Prod.mk.injEq] at h'
    exact hy (Prod.ext (Subtype.ext h'.1) (funext fun i => Fin.ext (congr_fun h'.2 i))))
    (fun h => absurd (Finset.mem_univ x) h)]
  simp

theorem auxiliary_polynomial_ne_zero (A : Finset (Fin s × Fin m →₀ ℕ)) (n : ℕ) {u : A × (Fin s → Fin (n + 1)) → K}
    (hu : u ≠ 0) : wittMonomialLinearMap K A n u ≠ 0 := by
  obtain ⟨x, hx⟩ := Function.ne_iff.1 hu
  intro h
  apply hx
  rw [← coeff_linear_combination_eq K A n u x, h, coeff_zero_poly]
  rfl

theorem frobenius_support_bound (p : ℕ) [Fact p.Prime] {A : Finset (Fin s × Fin m →₀ ℕ)} {d : ℕ}
    (hA : ∀ a ∈ A, ∀ i, Finsupp.weight (rowPrimePowerWeight p i) a ≤ d * p ^ m) (u : A × (Fin s → Fin (p ^ m + 1)) → K) :
    wittMonomialLinearMap K A (p ^ m) u ∈ weightAtMost p (fun _ : Fin s => m + 1) K 1 ((s * (d + 1) : ℕ) : ℝ) := by
  rw [wittMonomialLinearMap, Fintype.linearCombination_apply]
  refine Submodule.sum_mem _ fun x _ => Submodule.smul_mem _ _ ?_
  refine (mem_restrictSupport_iff K).2 fun b hb => ?_
  rw [Set.mem_setOf_eq, Finset.mem_singleton.1 (support_monomial_subset (Finset.mem_coe.1 hb))]
  exact frobenius_weight_le p _ _ (fun i => Nat.lt_succ_iff.1 (x.2 i).isLt) (hA _ x.1.2)

theorem witt_eval_coeff_zero (p : ℕ) [Fact p.Prime] {R A : Type} [CommRing R] [Algebra K R] [CommRing A]
    [Algebra K A] (B : Finset (Fin s × Fin m →₀ ℕ)) (n : ℕ) (ξ : Fin s → R) (f : R →ₐ[K] A)
    (x : Fin s → WittVector p A) (hx : ∀ i, (x i).coeff 0 = f (ξ i)) (u : B × (Fin s → Fin (n + 1)) → K) :
    AuxiliaryTheory.CoordinateModels.WittPolynomials.ev K (fun _ : Fin s => m + 1) x (wittMonomialLinearMap K B n u) =
      eval₂ f.toRingHom (fun v => (x v.1).coeff ((v.2 : ℕ) + 1)) (truncWittPolynomial K B n ξ u) := by
  rw [wittMonomialLinearMap, truncWittPolynomial, Fintype.linearCombination_apply, Fintype.linearCombination_apply, map_sum,
    eval₂_sum]
  refine Finset.sum_congr rfl fun y _ => ?_
  rw [map_smul, smul_monomial, eval₂_monomial, AuxiliaryTheory.CoordinateModels.WittPolynomials.ev, aeval_monomial, map_one, one_mul,
    Finsupp.prod_fintype _ _ (by simp), Finsupp.prod_fintype _ _ (by simp),
    prod_fintype_eq, Fintype.prod_prod_type, Finset.prod_mul_distrib]
  simp only [extended_index_zero_coord, extended_index_succ_coord, AlgHom.toRingHom_eq_coe, RingHom.coe_coe, map_smul, map_prod, map_pow,
    ← hx, smul_mul_assoc]

theorem space_prod_mem {R : Type} [CommRing R] [Algebra K R] {H : ℕ} (Φ : filtrationScore K R s H)
    (A : Finset (Fin s × Fin m →₀ ℕ)) (n : ℕ) {ξ : Fin s → R} (hξ : ∀ i, ξ i ∈ Φ.F 1)
    (u : A × (Fin s → Fin (n + 1)) → K) (b : Fin s × Fin m →₀ ℕ) :
    (truncWittPolynomial K A n ξ u).coeff b ∈ Φ.F (s * n) ∧ (b ∉ A → (truncWittPolynomial K A n ξ u).coeff b = 0) := by
  rw [truncWittPolynomial, Fintype.linearCombination_apply, coeff_sum]
  simp only [coeff_smul, coeff_monomial]
  refine ⟨Submodule.sum_mem _ fun x _ => Submodule.smul_mem _ _ ?_, fun hb => ?_⟩
  · split_ifs
    · refine Φ.mono ?_ (prod_mem_space Φ _ _ _ fun i _ => pow_mem_of_mem_one2 Φ (hξ i) _)
      calc ∑ i, (x.2 i : ℕ) ≤ ∑ _i : Fin s, n := Finset.sum_le_sum fun i _ => Nat.lt_succ_iff.1 (x.2 i).isLt
        _ = s * n := by simp
    · exact zero_mem _
  · refine Finset.sum_eq_zero fun x _ => ?_
    rw [if_neg (fun h : (x.1 : Fin s × Fin m →₀ ℕ) = b => hb (h ▸ x.1.2)), smul_zero]

end Counting4

section Arithmetic

theorem depth_degree_bound {s g T r c y : ℕ} (hr : r + 1 ≤ s) (hcLeY : c ≤ y) :
    s * T + r * (25 * g * s * c * T) + 25 * g * s * y * T ≤ s * T + 25 * g * s ^ 2 * y * T := by
  have h1 : r * (25 * g * s * c * T) ≤ r * (25 * g * s * y * T) := Nat.mul_le_mul_left _ (by gcongr)
  calc s * T + r * (25 * g * s * c * T) + 25 * g * s * y * T
      ≤ s * T + (r + 1) * (25 * g * s * y * T) := by nlinarith
    _ ≤ s * T + s * (25 * g * s * y * T) := by gcongr
    _ = s * T + 25 * g * s ^ 2 * y * T := by ring

theorem positive_parameter_bound {s g T y : ℕ} (hs : 0 < s) (hg : 0 < g) (hT : 0 < T) (hy : 0 < y) :
    s * T + 25 * g * s ^ 2 * y * T + 1 ≤ 52 * g * s ^ 2 * y * T := by
  have hP : 1 ≤ g * s * y := Nat.mul_pos (Nat.mul_pos hg hs) hy
  have hQ : 1 ≤ s * T := Nat.mul_pos hs hT
  have e : g * s ^ 2 * y * T = (g * s * y) * (s * T) := by ring
  have h : 1 * (s * T) ≤ (g * s * y) * (s * T) := Nat.mul_le_mul_right _ hP
  have h' : 1 * 1 ≤ (g * s * y) * (s * T) := Nat.mul_le_mul hP hQ
  rw [show 52 * g * s ^ 2 * y * T = 52 * (g * s ^ 2 * y * T) by ring,
    show 25 * g * s ^ 2 * y * T = 25 * (g * s ^ 2 * y * T) by ring, e]
  omega

theorem depth_bound_mono {s g T r c : ℕ} (hr : r ≤ s) (hs : 0 < s) (hg : 0 < g) (hc : 0 < c) :
    s * T + r * (25 * g * s * c * T) + s * c * T ≤ 27 * g * s ^ 2 * c * T := by
  have h1 : s * T ≤ s * c * T := Nat.mul_le_mul_right _ (Nat.le_mul_of_pos_right _ hc)
  have h2 : r * (25 * g * s * c * T) ≤ s * (25 * g * s * c * T) := Nat.mul_le_mul_right _ hr
  have h3 : s * c * T ≤ g * s ^ 2 * c * T := by
    have : s ≤ g * s ^ 2 := by nlinarith
    exact Nat.mul_le_mul_right _ (Nat.mul_le_mul_right _ this)
  nlinarith

end Arithmetic

end ArithmeticCore.UniformSelection.AuxVar.HeightEstimates2
