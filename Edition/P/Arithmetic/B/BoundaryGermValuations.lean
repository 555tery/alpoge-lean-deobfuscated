/- Reading edition
Constructs boundary germ valuations from eventual affine logarithmic profiles and proves
that their real coordinates come from p-adic norms and their residues admit constant
representatives.
-/

import P.Arithmetic.C.CubicTransferAndDiagonalCurveReductions

noncomputable section

namespace ArithmeticCore.PadicCubicGrowth

open Classical ArithmeticCore.ValuationComplexes Polynomial IntermediateField Module

namespace exists_boundary_germ_valuation

def mk (a : ℝ) (n : ℤ) : Γ :=
  ((Multiplicative.ofAdd (toLex (a, -n)) : Multiplicative (ℝ ×ₗ ℤ)) : Γ)

def E (x : Γ) (s : ℝ) : ℝ := size2 x + secondaryOrder x * s

lemma mk_ne_zero3 (a : ℝ) (n : ℤ) : mk a n ≠ 0 := WithZero.coe_ne_zero

lemma dim_mk (a : ℝ) (n : ℤ) : size2 (mk a n) = a := by
  simp [size2, mk]

lemma valuation_order_mk (a : ℝ) (n : ℤ) : secondaryOrder (mk a n) = n := by
  simp [secondaryOrder, mk]

lemma eq_mk_of_ne_zero {x : Γ} (hx : x ≠ 0) : x = mk (size2 x) (secondaryOrder x) := by
  obtain ⟨y, rfl⟩ := WithZero.ne_zero_iff_exists.mp hx
  simp only [size2, secondaryOrder, mk, WithZero.coe_ne_zero, dite_false, WithZero.unzero_coe, neg_neg]
  congr 1

lemma mk_mul_mk2 (a b : ℝ) (n m : ℤ) : mk a n * mk b m = mk (a + b) (n + m) := by
  simp only [mk, ← WithZero.coe_mul, ← ofAdd_add]
  congr 2
  rw [neg_add]
  rfl

lemma mk_le_mk_iff2 {a b : ℝ} {n m : ℤ} : mk a n ≤ mk b m ↔ a < b ∨ (a = b ∧ m ≤ n) := by
  simp only [mk, WithZero.coe_le_coe, Multiplicative.ofAdd_le, Prod.Lex.toLex_le_toLex,
    neg_le_neg_iff]

lemma mk_lt_mk_iff {a b : ℝ} {n m : ℤ} : mk a n < mk b m ↔ a < b ∨ (a = b ∧ m < n) := by
  simp only [mk, WithZero.coe_lt_coe, Multiplicative.ofAdd_lt, Prod.Lex.toLex_lt_toLex,
    neg_lt_neg_iff]

lemma one_eq_mk2 : (1 : Γ) = mk 0 0 := by
  simp [mk]; rfl


lemma dim_mul15 {x y : Γ} (hx : x ≠ 0) (hy : y ≠ 0) : size2 (x * y) = size2 x + size2 y := by
  rw [eq_mk_of_ne_zero hx, eq_mk_of_ne_zero hy, mk_mul_mk2, dim_mk, dim_mk, dim_mk]

lemma valuation_order_mul20 {x y : Γ} (hx : x ≠ 0) (hy : y ≠ 0) : secondaryOrder (x * y) = secondaryOrder x + secondaryOrder y := by
  rw [eq_mk_of_ne_zero hx, eq_mk_of_ne_zero hy, mk_mul_mk2, valuation_order_mk, valuation_order_mk, valuation_order_mk]

lemma eval_mul2 {x y : Γ} (hx : x ≠ 0) (hy : y ≠ 0) (s : ℝ) : E (x * y) s = E x s + E y s := by
  simp only [E, dim_mul15 hx hy, valuation_order_mul20 hx hy]; push_cast; ring

lemma mk_inv3 (a : ℝ) (n : ℤ) : (mk a n)⁻¹ = mk (-a) (-n) := by
  rw [inv_eq_of_mul_eq_one_right]; rw [mk_mul_mk2, one_eq_mk2]; simp

lemma eval_inv {x : Γ} (hx : x ≠ 0) (s : ℝ) : E x⁻¹ s = - E x s := by
  rw [eq_mk_of_ne_zero hx, mk_inv3]; simp only [E, dim_mk, valuation_order_mk]; push_cast; ring

lemma le_iff_dim_le_of_order_eq {x y : Γ} (hx : x ≠ 0) (hy : y ≠ 0) (h : secondaryOrder x = secondaryOrder y) : x ≤ y ↔
    size2 x ≤ size2 y := by
  rw [eq_mk_of_ne_zero hx, eq_mk_of_ne_zero hy, mk_le_mk_iff2, dim_mk, dim_mk, h]
  constructor
  · rintro (h | ⟨h, -⟩) <;> linarith
  · intro h'; rcases h'.lt_or_eq with h' | h'
    · exact Or.inl h'
    · exact Or.inr ⟨h', le_rfl⟩

lemma lt_iff_dim_lt_of_order_eq {x y : Γ} (hx : x ≠ 0) (hy : y ≠ 0) (h : secondaryOrder x = secondaryOrder y) : x < y ↔
    size2 x < size2 y := by
  rw [← not_le, ← not_le, le_iff_dim_le_of_order_eq hy hx h.symm]

lemma eq_iff_dim_eq_of_order_eq {x y : Γ} (hx : x ≠ 0) (hy : y ≠ 0) (h : secondaryOrder x = secondaryOrder y) : x = y ↔
    size2 x = size2 y := by
  constructor
  · rintro rfl; rfl
  · intro h'; rw [eq_mk_of_ne_zero hx, eq_mk_of_ne_zero hy, h, h']

lemma eventually_eval_lt_of_lt {x y : Γ} (hx : x ≠ 0) (hy : y ≠ 0) (h : x < y) :
    ∀ᶠ s in nhdsWithin (0 : ℝ) (Set.Iio 0), E x s < E y s := by
  rw [eq_mk_of_ne_zero hx, eq_mk_of_ne_zero hy, mk_lt_mk_iff] at h
  rcases h with h | ⟨h1, h2⟩
  · have hc : Filter.Tendsto (fun s : ℝ => (size2 y - size2 x) + ((secondaryOrder y : ℝ) - secondaryOrder x) * s)
        (nhds 0) (nhds ((size2 y - size2 x) + ((secondaryOrder y : ℝ) - secondaryOrder x) * 0)) :=
      ((continuous_const.add (continuous_const.mul continuous_id)).tendsto 0)
    have := hc.eventually_const_lt
      (show (0 : ℝ) < size2 y - size2 x + ((secondaryOrder y : ℝ) - secondaryOrder x) * 0 by simp; linarith)
    filter_upwards [nhdsWithin_le_nhds this] with s hs
    simp only [E]; linarith
  · filter_upwards [self_mem_nhdsWithin] with s (hs : s < 0)
    simp only [E, h1]
    have : ((secondaryOrder x : ℝ) - secondaryOrder y) * s < 0 :=
      mul_neg_of_pos_of_neg (by exact_mod_cast sub_pos.mpr h2) hs
    nlinarith

lemma dim_inv {x : Γ} (hx : x ≠ 0) : size2 x⁻¹ = - size2 x := by
  rw [eq_mk_of_ne_zero hx, mk_inv3, dim_mk, dim_mk]

lemma valuation_order_inv2 {x : Γ} (hx : x ≠ 0) : secondaryOrder x⁻¹ = - secondaryOrder x := by
  rw [eq_mk_of_ne_zero hx, mk_inv3, valuation_order_mk, valuation_order_mk]

lemma valuation_order_pow12 {x : Γ} (hx : x ≠ 0) (n : ℕ) : secondaryOrder (x ^ n) = n * secondaryOrder x := by
  induction n with
  | zero => rw [pow_zero, one_eq_mk2, valuation_order_mk]; simp
  | succ n ih => rw [pow_succ, valuation_order_mul20 (pow_ne_zero _ hx) hx, ih]; push_cast; ring

def Val {p : ℕ} [Fact p.Prime] (γ : Γ) : Prop :=
  ∃ t : PadicAlgCl p, t ≠ 0 ∧ size2 γ = Real.log ‖t‖

section
variable {p : ℕ} [Fact p.Prime]

lemma val_mk_log_norm {t : PadicAlgCl p} (ht : t ≠ 0) : Val (p := p) (mk (Real.log ‖t‖) 0) :=
  ⟨t, ht, dim_mk _ _⟩

lemma val_one2 : Val (p := p) 1 := ⟨1, one_ne_zero, by rw [one_eq_mk2, dim_mk]; simp⟩

lemma val_mul33 {x y : Γ} (hx : x ≠ 0) (hy : y ≠ 0) (h1 : Val (p := p) x) (h2 : Val (p := p) y) :
    Val (p := p) (x * y) := by
  obtain ⟨t, ht, e⟩ := h1
  obtain ⟨t', ht', e'⟩ := h2
  refine ⟨t * t', mul_ne_zero ht ht', ?_⟩
  rw [dim_mul15 hx hy, e, e', norm_mul,
    Real.log_mul (norm_ne_zero_iff.mpr ht) (norm_ne_zero_iff.mpr ht')]

lemma val_inv17 {x : Γ} (hx : x ≠ 0) (h1 : Val (p := p) x) : Val (p := p) x⁻¹ := by
  obtain ⟨t, ht, e⟩ := h1
  exact ⟨t⁻¹, inv_ne_zero ht, by rw [dim_inv hx, e, norm_inv, Real.log_inv]⟩

lemma val_pow2 {x : Γ} (hx : x ≠ 0) (h1 : Val (p := p) x) (n : ℕ) : Val (p := p) (x ^ n) := by
  induction n with
  | zero => rw [pow_zero]; exact val_one2
  | succ n ih => rw [pow_succ]; exact val_mul33 (pow_ne_zero _ hx) hx ih h1

lemma hValSup (s : Finset ℕ) (hs : s.Nonempty) (f : ℕ → Γ) (h : ∀ n ∈ s, Val (p := p) (f n)) :
    Val (p := p) (s.sup f) := by
  obtain ⟨i, hi, e⟩ := Finset.exists_mem_eq_sup s hs f
  rw [e]; exact h i hi

end

section
variable {p : ℕ} [Fact p.Prime]

lemma norm_prime_pos : 0 < ‖(p : PadicAlgCl p)‖ :=
  norm_pos_iff.mpr (Nat.cast_ne_zero.mpr (Fact.out : p.Prime).ne_zero)

lemma norm_prime_lt_one : ‖(p : PadicAlgCl p)‖ < 1 := by
  rw [← PadicAlgCl.valuation_coe, PadicAlgCl.valuation_p]
  have h1 : (1 : ℝ) < p := by exact_mod_cast (Fact.out : p.Prime).one_lt
  simp only [one_div, NNReal.coe_inv, NNReal.coe_natCast]
  exact inv_lt_one_of_one_lt₀ h1

lemma exists_norm_between_of_lt_one (r : ℝ) (hr : r < 1) :
    ∃ σ : PadicAlgCl p, r < ‖σ‖ ∧ ‖σ‖ < 1 := by
  rcases le_or_gt r 0 with h0 | h0
  · exact ⟨p, lt_of_le_of_lt h0 norm_prime_pos, norm_prime_lt_one⟩
  obtain ⟨N, hN⟩ := exists_pow_lt_of_lt_one (norm_prime_pos (p := p)) hr
  have hNBound : N ≠ 0 := by
    rintro rfl; simp at hN; linarith [norm_prime_lt_one (p := p)]
  obtain ⟨σ, hσ⟩ := IsAlgClosed.exists_pow_nat_eq (p : PadicAlgCl p) (Nat.pos_of_ne_zero hNBound)
  have hn : ‖σ‖ ^ N = ‖(p : PadicAlgCl p)‖ := by rw [← norm_pow, hσ]
  refine ⟨σ, ?_, ?_⟩
  · by_contra h
    rw [not_lt] at h
    have := pow_le_pow_left₀ (norm_nonneg σ) h N
    linarith
  · by_contra h
    rw [not_lt] at h
    have := one_le_pow₀ (n := N) h
    linarith [norm_prime_lt_one (p := p)]

variable (p) in
def Filtration2 : Filter (PadicAlgCl p) := Filter.comap (fun σ => ‖σ‖) (nhdsWithin 1 (Set.Iio 1))

instance : (Filtration2 p).NeBot := by
  refine Filter.comap_neBot fun t ht => ?_
  obtain ⟨r, hr, hsub⟩ := mem_nhdsLT_iff_exists_Ioo_subset.mp ht
  obtain ⟨σ, h1, h2⟩ := exists_norm_between_of_lt_one (p := p) r hr
  exact ⟨σ, hsub ⟨h1, h2⟩⟩

lemma eventually_norm_between {c : PadicAlgCl p} (hc : ‖c‖ < 1) : ∀ᶠ σ in Filtration2 p, ‖c‖ < ‖σ‖ ∧ ‖σ‖ < 1 :=
  Filter.Eventually.comap (Ioo_mem_nhdsLT hc) _

lemma tendsto_log_norm_nhds_lt_zero : Filter.Tendsto (fun σ : PadicAlgCl p => Real.log ‖σ‖) (Filtration2 p)
    (nhdsWithin 0 (Set.Iio 0)) := by
  rw [tendsto_nhdsWithin_iff]
  constructor
  · have h := (Real.continuousAt_log one_ne_zero).tendsto
    rw [Real.log_one] at h
    exact h.comp (Filter.tendsto_comap.mono_right nhdsWithin_le_nhds)
  · filter_upwards [eventually_norm_between (c := (0 : PadicAlgCl p)) (by simp)] with σ hσ
    simp only [norm_zero] at hσ
    exact Real.log_neg hσ.1 hσ.2

lemma exists_norm_threshold_of_eventually (P : PadicAlgCl p → Prop) (h : ∀ᶠ σ in Filtration2 p, P σ) :
    ∃ r < 1, ∀ σ, r < ‖σ‖ → ‖σ‖ < 1 → P σ := by
  obtain ⟨t, ht, hsub⟩ := Filter.mem_comap.mp h
  obtain ⟨r, hr, hSubset4⟩ := mem_nhdsLT_iff_exists_Ioo_subset.mp ht
  exact ⟨r, hr, fun σ h1 h2 => hsub (hSubset4 ⟨h1, h2⟩)⟩

end

section
variable {p : ℕ} [Fact p.Prime] {F : Type} [Field F] [Algebra (PadicAlgCl p) F]
  {D : Derivation (PadicAlgCl p) F F} {z : F} {c : PadicAlgCl p}

local notation "ι" => algebraMap (PadicAlgCl p) F

def rayRadius (b : Bool) (c σ : PadicAlgCl p) : PadicAlgCl p := if b then σ else c / σ

def rayValuation (H : Hypotheses2 D z c) (b : Bool) (σ : PadicAlgCl p) : Valuation F Γ := H.v 0 (rayRadius b c σ)

def rayVariableValue (b : Bool) (c : PadicAlgCl p) : Γ := if b then mk 0 1 else mk (Real.log ‖c‖) (-1)

lemma radius_admissible {b : Bool} (hb : b = false → c ≠ 0) {σ : PadicAlgCl p} (h1 : ‖c‖ < ‖σ‖)
    (h2 : ‖σ‖ < 1) : AdmissibleRadius c 0 (rayRadius b c σ) := by
  have hσ : σ ≠ 0 := norm_pos_iff.mp (lt_of_le_of_lt (norm_nonneg c) h1)
  refine ⟨Or.inr rfl, ?_, ?_, ?_⟩
  · cases b
    · exact div_ne_zero (hb rfl) hσ
    · exact hσ
  · cases b
    · simp only [rayRadius, Bool.false_eq_true, ite_false, norm_div]
      exact (div_lt_one (norm_pos_iff.mpr hσ)).mpr h1
    · exact h2
  · cases b
    · have hc : 0 < ‖c‖ := norm_pos_iff.mpr (hb rfl)
      simp only [rayRadius, Bool.false_eq_true, ite_false, norm_div, norm_zero]
      rw [lt_max_iff]; right
      rw [lt_div_iff₀ (norm_pos_iff.mpr hσ)]
      nlinarith
    · simp only [rayRadius, ite_true, norm_zero]
      exact lt_max_of_lt_right h1

lemma log_norm_radius_eq_eval {b : Bool} (hb : b = false → c ≠ 0) {σ : PadicAlgCl p} (h1 : ‖c‖ < ‖σ‖) :
    Real.log ‖rayRadius b c σ‖ = E (rayVariableValue b c) (Real.log ‖σ‖) := by
  have hσ : σ ≠ 0 := norm_pos_iff.mp (lt_of_le_of_lt (norm_nonneg c) h1)
  cases b
  · simp only [rayRadius, rayVariableValue, Bool.false_eq_true, ite_false, norm_div, E, dim_mk, valuation_order_mk]
    rw [Real.log_div (norm_ne_zero_iff.mpr (hb rfl)) (norm_ne_zero_iff.mpr hσ)]
    push_cast; ring
  · simp [rayRadius, rayVariableValue, E, dim_mk, valuation_order_mk]

lemma valuation_z_eq_radius (H : Hypotheses2 D z c) {ρ : PadicAlgCl p} (hA : AdmissibleRadius c 0 ρ) : H.v 0 ρ z = H.v 0 ρ (ι ρ) := by
  have h := H.coneMetricMatrix 0 ρ hA X
  simp only [aeval_X, support_X, Finset.sup_singleton, coeff_X_one, map_one, map_zero,
    sub_zero] at h
  have hρ : H.v 0 ρ (ι ρ) ≠ 0 :=
    (Valuation.ne_zero_iff _).mpr ((_root_.map_ne_zero _).mpr hA.2.1)
  rw [map_div₀, div_eq_one_iff_eq hρ] at h
  exact h

lemma valuation_aeval_eq_sup (H : Hypotheses2 D z c) {ρ : PadicAlgCl p} (hA : AdmissibleRadius c 0 ρ) (P : (PadicAlgCl p)[X]) :
    H.v 0 ρ (aeval z P) = P.support.sup fun n => H.v 0 ρ (ι (P.coeff n) * z ^ n) := by
  have hρ : ρ ≠ 0 := hA.2.1
  have hRhoBound2 : (ι ρ) ≠ 0 := (_root_.map_ne_zero _).mpr hρ
  have h := H.coneMetricMatrix 0 ρ hA (P.comp (C ρ * X))
  have e1 : aeval ((z - ι 0) / ι ρ) (P.comp (C ρ * X)) = aeval z P := by
    rw [aeval_comp]; congr 1
    simp only [map_mul, aeval_C, aeval_X, map_zero, sub_zero]
    field_simp
  have e2 : (P.comp (C ρ * X)).support = P.support := by
    ext n; simp [Polynomial.mem_support_iff, comp_C_mul_X_coeff, hρ]
  rw [e1, e2] at h
  rw [h]
  refine Finset.sup_congr rfl fun n _ => ?_
  rw [comp_C_mul_X_coeff, map_mul, map_mul, map_pow, map_mul, map_pow, map_pow, valuation_z_eq_radius H hA]

end

section
variable {p : ℕ} [Fact p.Prime] {F : Type} [Field F] [Algebra (PadicAlgCl p) F]
  {D : Derivation (PadicAlgCl p) F F} {z : F} {c : PadicAlgCl p} (H : Hypotheses2 D z c) {b : Bool}
  (hb : b = false → c ≠ 0)

local notation "ι" => algebraMap (PadicAlgCl p) F

variable (b) in
def IsEventualRayValue (g : F) (γ : Γ) : Prop :=
  g ≠ 0 ∧ γ ≠ 0 ∧ ∀ᶠ σ in Filtration2 p, size2 (rayValuation H b σ g) = E γ (Real.log ‖σ‖)

include H hb in
lemma eventually_admissible_and_norm_lt : ∀ᶠ σ in Filtration2 p, AdmissibleRadius c 0 (rayRadius b c σ) ∧ ‖c‖ < ‖σ‖ := by
  filter_upwards [eventually_norm_between H.thin] with σ hσ
  exact ⟨radius_admissible hb hσ.1 hσ.2, hσ.1⟩

lemma radial_value_ne_zero {σ : PadicAlgCl p} {g : F} (hg : g ≠ 0) : rayValuation H b σ g ≠ 0 :=
  (Valuation.ne_zero_iff _).mpr hg

lemma radial_value_order_zero (σ : PadicAlgCl p) (g : F) : secondaryOrder (rayValuation H b σ g) = 0 := H.real _ _ g

lemma eventually_lt_of_profile_lt {g h : F} {γ γ' : Γ} (hg : IsEventualRayValue H b g γ) (hh : IsEventualRayValue H b h γ')
    (hlt : γ < γ') : ∀ᶠ σ in Filtration2 p, rayValuation H b σ g < rayValuation H b σ h := by
  filter_upwards [hg.2.2, hh.2.2, tendsto_log_norm_nhds_lt_zero.eventually (eventually_eval_lt_of_lt hg.2.1 hh.2.1 hlt)]
    with σ h1 h2 h3
  rw [lt_iff_dim_lt_of_order_eq (radial_value_ne_zero H hg.1) (radial_value_ne_zero H hh.1)
      (by rw [radial_value_order_zero, radial_value_order_zero]), h1, h2]
  exact h3

lemma eventually_eq_of_same_profile {g h : F} {γ : Γ} (hg : IsEventualRayValue H b g γ) (hh : IsEventualRayValue H b h γ) :
    ∀ᶠ σ in Filtration2 p, rayValuation H b σ g = rayValuation H b σ h := by
  filter_upwards [hg.2.2, hh.2.2] with σ h1 h2
  rw [eq_iff_dim_eq_of_order_eq (radial_value_ne_zero H hg.1) (radial_value_ne_zero H hh.1)
      (by rw [radial_value_order_zero, radial_value_order_zero]), h1, h2]

lemma eventually_le_of_profile_le {g h : F} {γ γ' : Γ} (hg : IsEventualRayValue H b g γ) (hh : IsEventualRayValue H b h γ')
    (hle : γ ≤ γ') : ∀ᶠ σ in Filtration2 p, rayValuation H b σ g ≤ rayValuation H b σ h := by
  rcases hle.lt_or_eq with hlt | rfl
  · exact (eventually_lt_of_profile_lt H hg hh hlt).mono fun _ h => h.le
  · exact (eventually_eq_of_same_profile H hg hh).mono fun _ h => h.le

lemma profile_unique {g : F} {γ γ' : Γ} (h1 : IsEventualRayValue H b g γ) (h2 : IsEventualRayValue H b g γ') :
    γ = γ' := by
  rcases lt_trichotomy γ γ' with h | h | h
  · obtain ⟨σ, hσ⟩ := (eventually_lt_of_profile_lt H h1 h2 h).exists; exact absurd hσ (lt_irrefl _)
  · exact h
  · obtain ⟨σ, hσ⟩ := (eventually_lt_of_profile_lt H h2 h1 h).exists; exact absurd hσ (lt_irrefl _)

lemma profile_constant {t : PadicAlgCl p} (ht : t ≠ 0) :
    IsEventualRayValue H b (ι t) (mk (Real.log ‖t‖) 0) := by
  refine ⟨(_root_.map_ne_zero _).mpr ht, mk_ne_zero3 _ _, Filter.Eventually.of_forall fun σ => ?_⟩
  simp only [rayValuation, H.norm, E, dim_mk, valuation_order_mk]; simp

include hb in
lemma profile_z : IsEventualRayValue H b z (rayVariableValue b c) := by
  have key : ∀ᶠ σ in Filtration2 p, size2 (rayValuation H b σ z) = E (rayVariableValue b c) (Real.log ‖σ‖) := by
    filter_upwards [eventually_admissible_and_norm_lt H hb] with σ hσ
    simp only [rayValuation]; rw [valuation_z_eq_radius H hσ.1, H.norm, log_norm_radius_eq_eval hb hσ.2]
  refine ⟨?_, by unfold rayVariableValue; split <;> exact mk_ne_zero3 _ _, key⟩
  rintro rfl
  obtain ⟨σ, hσ⟩ := (eventually_admissible_and_norm_lt H hb).exists
  have := valuation_z_eq_radius H hσ.1
  rw [map_zero] at this
  exact (Valuation.ne_zero_iff _).mpr ((_root_.map_ne_zero _).mpr hσ.1.2.1) this.symm

lemma profile_mul {g h : F} {γ γ' : Γ} (hg : IsEventualRayValue H b g γ) (hh : IsEventualRayValue H b h γ') :
    IsEventualRayValue H b (g * h) (γ * γ') := by
  refine ⟨mul_ne_zero hg.1 hh.1, mul_ne_zero hg.2.1 hh.2.1, ?_⟩
  filter_upwards [hg.2.2, hh.2.2] with σ h1 h2
  rw [map_mul, dim_mul15 (radial_value_ne_zero H hg.1) (radial_value_ne_zero H hh.1), h1, h2, eval_mul2 hg.2.1 hh.2.1]

lemma profile_inv {g : F} {γ : Γ} (hg : IsEventualRayValue H b g γ) : IsEventualRayValue H b g⁻¹ γ⁻¹ := by
  refine ⟨inv_ne_zero hg.1, inv_ne_zero hg.2.1, ?_⟩
  filter_upwards [hg.2.2] with σ h1
  rw [map_inv₀, dim_inv (radial_value_ne_zero H hg.1), h1, eval_inv hg.2.1]

lemma profile_one : IsEventualRayValue H b 1 1 := by
  refine ⟨one_ne_zero, one_ne_zero, Filter.Eventually.of_forall fun σ => ?_⟩
  rw [map_one, one_eq_mk2]; simp [E, dim_mk, valuation_order_mk]

lemma profile_pow {g : F} {γ : Γ} (hg : IsEventualRayValue H b g γ) (n : ℕ) : IsEventualRayValue H b (g ^ n) (γ ^ n) := by
  induction n with
  | zero => simp only [pow_zero]; exact profile_one H
  | succ n ih => simp only [pow_succ]; exact profile_mul H ih hg

lemma profile_of_eventually_eq_sup {x : F} (s : Finset ℕ) (hs : s.Nonempty) (y : ℕ → F) (γ : ℕ → Γ)
    (hy : ∀ n ∈ s, IsEventualRayValue H b (y n) (γ n))
    (hx : ∀ᶠ σ in Filtration2 p, rayValuation H b σ x = s.sup fun n => rayValuation H b σ (y n)) :
    IsEventualRayValue H b x (s.sup γ) := by
  obtain ⟨m, hm, hmax⟩ := Finset.exists_max_image s γ hs
  have hsup : s.sup γ = γ m := le_antisymm (Finset.sup_le hmax) (Finset.le_sup hm)
  have hRealization : ∀ᶠ σ in Filtration2 p, ∀ n ∈ s, rayValuation H b σ (y n) ≤ rayValuation H b σ (y m) :=
    (Filter.eventually_all_finset s).mpr fun n hn =>
      eventually_le_of_profile_le H (hy n hn) (hy m hm) (hmax n hn)
  have hxm : ∀ᶠ σ in Filtration2 p, rayValuation H b σ x = rayValuation H b σ (y m) := by
    filter_upwards [hx, hRealization] with σ h1 h2
    rw [h1]
    exact le_antisymm (Finset.sup_le h2) (Finset.le_sup (f := fun n => rayValuation H b σ (y n)) hm)
  rw [hsup]
  refine ⟨?_, (hy m hm).2.1, ?_⟩
  · rintro rfl
    obtain ⟨σ, hσ⟩ := hxm.exists
    rw [map_zero] at hσ
    exact radial_value_ne_zero H (hy m hm).1 hσ.symm
  · filter_upwards [hxm, (hy m hm).2.2] with σ h1 h2
    rw [h1, h2]

lemma val_radius_profile (hb : b = false → c ≠ 0) : Val (p := p) (rayVariableValue b c) := by
  cases b
  · exact ⟨c, hb rfl, by simp [rayVariableValue, dim_mk]⟩
  · exact ⟨1, one_ne_zero, by simp [rayVariableValue, dim_mk]⟩

lemma radius_profile_ne_zero : rayVariableValue b c ≠ 0 := by unfold rayVariableValue; split <;> exact mk_ne_zero3 _ _

def rayPolynomialValue (b : Bool) (c : PadicAlgCl p) (P : (PadicAlgCl p)[X]) : Γ :=
  P.support.sup fun n => mk (Real.log ‖P.coeff n‖) 0 * rayVariableValue b c ^ n

include hb in
lemma profile_aeval {P : (PadicAlgCl p)[X]} (hP : P ≠ 0) : IsEventualRayValue H b (aeval z P) (rayPolynomialValue b c P) := by
  refine profile_of_eventually_eq_sup H P.support (nonempty_support_iff.mpr hP) (fun n => ι (P.coeff n) * z ^ n) _
    (fun n hn => profile_mul H (profile_constant H (Polynomial.mem_support_iff.mp hn))
      (profile_pow H (profile_z H hb) n)) ?_
  filter_upwards [eventually_admissible_and_norm_lt H hb] with σ hσ
  exact valuation_aeval_eq_sup H hσ.1 P

include hb in
lemma val_polynomial_profile {P : (PadicAlgCl p)[X]} (hP : P ≠ 0) : Val (p := p) (rayPolynomialValue b c P) :=
  hValSup _ (nonempty_support_iff.mpr hP) _ fun n hn =>
    val_mul33 (mk_ne_zero3 _ _) (pow_ne_zero _ radius_profile_ne_zero)
      (val_mk_log_norm (Polynomial.mem_support_iff.mp hn)) (val_pow2 radius_profile_ne_zero (val_radius_profile hb) n)

include hb in
lemma exists_profile_with_val {g : F} (hg : g ≠ 0) : ∃ γ, IsEventualRayValue H b g γ ∧ Val (p := p) γ := by
  obtain ⟨P, Q, h1, -⟩ := H.split g hg
  obtain ⟨hSigmaNonneg, hSigma⟩ := (eventually_admissible_and_norm_lt H hb).exists
  have hPz : aeval z P ≠ 0 := by
    intro h0
    have := h1 0 _ hSigma.1
    rw [h0, div_zero, zero_sub, Valuation.map_neg, map_one] at this
    exact lt_irrefl _ this
  have hQz : aeval z Q ≠ 0 := by
    intro h0
    have := h1 0 _ hSigma.1
    rw [h0, mul_zero, zero_div, zero_sub, Valuation.map_neg, map_one] at this
    exact lt_irrefl _ this
  have hP : P ≠ 0 := by rintro rfl; simp at hPz
  have hQ : Q ≠ 0 := by rintro rfl; simp at hQz
  set u := g * aeval z Q / aeval z P with huDef
  have hu0 : u ≠ 0 := div_ne_zero (mul_ne_zero hg hQz) hPz
  have hu : IsEventualRayValue H b u 1 := by
    refine ⟨hu0, one_ne_zero, ?_⟩
    filter_upwards [eventually_admissible_and_norm_lt H hb] with σ hσ
    have h := h1 0 _ hσ.1
    have e : u = (u - 1) + 1 := by ring
    have h' : rayValuation H b σ u = 1 := by
      simp only [rayValuation]
      rw [e, Valuation.map_add_eq_of_lt_right _ (by rw [map_one]; exact h), map_one]
    rw [h', one_eq_mk2]; simp [E, dim_mk, valuation_order_mk]
  have hg' : g = u * aeval z P * (aeval z Q)⁻¹ := by
    rw [huDef]; field_simp
  refine ⟨1 * rayPolynomialValue b c P * (rayPolynomialValue b c Q)⁻¹, ?_, ?_⟩
  · rw [hg']
    exact profile_mul H (profile_mul H hu (profile_aeval H hb hP)) (profile_inv H (profile_aeval H hb hQ))
  · have hP0 := (profile_aeval H hb hP).2.1
    have hQNonneg := (profile_aeval H hb hQ).2.1
    exact val_mul33 (mul_ne_zero one_ne_zero hP0) (inv_ne_zero hQNonneg)
      (val_mul33 one_ne_zero hP0 val_one2 (val_polynomial_profile hb hP)) (val_inv17 hQNonneg (val_polynomial_profile hb hQ))

end

section
variable {p : ℕ} [Fact p.Prime] {F : Type} [Field F] [Algebra (PadicAlgCl p) F]
  {D : Derivation (PadicAlgCl p) F F} {z : F} {c : PadicAlgCl p} (H : Hypotheses2 D z c) {b : Bool}
  (hb : b = false → c ≠ 0)

local notation "ι" => algebraMap (PadicAlgCl p) F

variable (b) in
def germValue (g : F) : Γ := if h : ∃ γ, IsEventualRayValue H b g γ then h.choose else 0

include hb in
lemma profile_boundary_value {g : F} (hg : g ≠ 0) : IsEventualRayValue H b g (germValue H b g) := by
  have h : ∃ γ, IsEventualRayValue H b g γ := let ⟨γ, h, _⟩ := exists_profile_with_val H hb hg; ⟨γ, h⟩
  simp only [germValue, h, dite_true]; exact h.choose_spec

lemma germ_value_zero : germValue H b 0 = 0 := by
  have : ¬ ∃ γ, IsEventualRayValue H b 0 γ := fun ⟨_, h⟩ => h.1 rfl
  simp only [germValue, this, dite_false]

include hb in
lemma boundary_value_eq_of_profile {g : F} {γ : Γ} (h : IsEventualRayValue H b g γ) : germValue H b g = γ :=
  profile_unique H (profile_boundary_value H hb h.1) h

include hb in
lemma boundary_value_le_of_eventually_le {x y : F} (h : ∀ᶠ σ in Filtration2 p, rayValuation H b σ x ≤ rayValuation H b σ y) :
    germValue H b x ≤ germValue H b y := by
  by_cases hx : x = 0
  · rw [hx, germ_value_zero]; exact zero_le
  by_cases hy : y = 0
  · subst hy
    obtain ⟨σ, hσ⟩ := h.exists
    rw [map_zero, le_zero_iff] at hσ
    exact absurd hσ (radial_value_ne_zero H hx)
  by_contra hc
  rw [not_le] at hc
  obtain ⟨σ, h1, h2⟩ := (h.and (eventually_lt_of_profile_lt H (profile_boundary_value H hb hy)
      (profile_boundary_value H hb hx) hc)).exists
  exact absurd h1 (not_le.mpr h2)

include hb in
lemma boundary_value_lt_of_eventually_lt {x y : F} (h : ∀ᶠ σ in Filtration2 p, rayValuation H b σ x < rayValuation H b σ y) :
    germValue H b x < germValue H b y := by
  by_cases hy : y = 0
  · subst hy
    obtain ⟨σ, hσ⟩ := h.exists
    rw [map_zero] at hσ
    exact absurd hσ not_lt_zero
  by_cases hx : x = 0
  · rw [hx, germ_value_zero]; exact zero_lt_iff.mpr (profile_boundary_value H hb hy).2.1
  by_contra hc
  rw [not_lt] at hc
  obtain ⟨σ, h1, h2⟩ := (h.and (eventually_le_of_profile_le H (profile_boundary_value H hb hy)
      (profile_boundary_value H hb hx) hc)).exists
  exact absurd h1 (not_lt.mpr h2)

include hb in
lemma eventually_le_of_boundary_value_le {x y : F} (h : germValue H b x ≤ germValue H b y) :
    ∀ᶠ σ in Filtration2 p, rayValuation H b σ x ≤ rayValuation H b σ y := by
  by_cases hx : x = 0
  · subst hx; exact Filter.Eventually.of_forall fun σ => by rw [map_zero]; exact zero_le
  by_cases hy : y = 0
  · subst hy; rw [germ_value_zero, le_zero_iff] at h; exact absurd h (profile_boundary_value H hb hx).2.1
  exact eventually_le_of_profile_le H (profile_boundary_value H hb hx) (profile_boundary_value H hb hy) h

variable (b) in
include hb in
def germValuation : Valuation F Γ where
  toFun := germValue H b
  map_zero' := germ_value_zero H
  map_one' := boundary_value_eq_of_profile H hb (profile_one H)
  map_mul' g h := by
    by_cases hg : g = 0
    · simp [hg, germ_value_zero]
    by_cases hh : h = 0
    · simp [hh, germ_value_zero]
    exact boundary_value_eq_of_profile H hb (profile_mul H (profile_boundary_value H hb hg) (profile_boundary_value H hb hh))
  map_add_le_max' g h := by
    rcases le_total (germValue H b g) (germValue H b h) with hgh | hgh
    · refine le_trans (boundary_value_le_of_eventually_le H hb ?_) (le_max_right _ _)
      filter_upwards [eventually_le_of_boundary_value_le H hb hgh] with σ hσ
      exact le_trans (Valuation.map_add _ _ _) (max_le hσ le_rfl)
    · refine le_trans (boundary_value_le_of_eventually_le H hb ?_) (le_max_left _ _)
      filter_upwards [eventually_le_of_boundary_value_le H hb hgh] with σ hσ
      exact le_trans (Valuation.map_add _ _ _) (max_le le_rfl hσ)

lemma boundary_valuation_apply (g : F) : germValuation H b hb g = germValue H b g := rfl

lemma boundary_valuation_constant {t : PadicAlgCl p} (ht : t ≠ 0) : germValuation H b hb (ι t) = mk (Real.log ‖t‖) 0 :=
  boundary_value_eq_of_profile H hb (profile_constant H ht)

lemma boundary_valuation_z : germValuation H b hb z = rayVariableValue b c := boundary_value_eq_of_profile H hb (profile_z H hb)

lemma boundary_valuation_aeval_eq_sup {P : (PadicAlgCl p)[X]} (hP : P ≠ 0) :
    germValuation H b hb (aeval z P) = P.support.sup fun n => germValuation H b hb (ι (P.coeff n)) * germValuation H b hb z ^ n := by
  rw [boundary_valuation_apply, boundary_value_eq_of_profile H hb (profile_aeval H hb hP), rayPolynomialValue]
  refine Finset.sup_congr rfl fun n hn => ?_
  rw [boundary_valuation_constant H hb (Polynomial.mem_support_iff.mp hn), boundary_valuation_z]

lemma radius_profile_order_ne_zero : secondaryOrder (rayVariableValue b c) ≠ 0 := by
  unfold rayVariableValue; split <;> simp [valuation_order_mk]

lemma exists_constant_lowering_aeval_value {P Q : (PadicAlgCl p)[X]} (hQ : Q ≠ 0)
    (hle : germValuation H b hb (aeval z P) ≤ germValuation H b hb (aeval z Q)) :
    ∃ t, germValuation H b hb (aeval z P - ι t * aeval z Q) < germValuation H b hb (aeval z Q) := by
  set W := germValuation H b hb with hW
  have hEvalPos : W (aeval z Q) ≠ 0 := by
    rw [hW, boundary_valuation_apply, boundary_value_eq_of_profile H hb (profile_aeval H hb hQ)]; exact (profile_aeval H hb hQ).2.1
  rcases hle.lt_or_eq with hlt | heq
  · exact ⟨0, by simpa using hlt⟩
  have hz : W z ≠ 0 := by rw [hW, boundary_valuation_z]; exact radius_profile_ne_zero
  obtain ⟨j, hj, hmax⟩ := Finset.exists_max_image Q.support
    (fun n => W (ι (Q.coeff n)) * W z ^ n) (nonempty_support_iff.mpr hQ)
  have hjAux3 : W (aeval z Q) = W (ι (Q.coeff j)) * W z ^ j := by
    rw [hW, boundary_valuation_aeval_eq_sup H hb hQ]
    exact le_antisymm (Finset.sup_le hmax)
      (Finset.le_sup (f := fun n => W (ι (Q.coeff n)) * W z ^ n) hj)
  have stein_error_single : ∀ R : (PadicAlgCl p)[X], ∀ n,
      W (ι (R.coeff n)) * W z ^ n ≤ W (aeval z R) := by
    intro R n
    by_cases hn : R.coeff n = 0
    · rw [hn, map_zero, map_zero, zero_mul]; exact zero_le
    have hR : R ≠ 0 := by rintro rfl; simp at hn
    rw [hW, boundary_valuation_aeval_eq_sup H hb hR]
    exact Finset.le_sup (f := fun n => W (ι (R.coeff n)) * W z ^ n)
      (Polynomial.mem_support_iff.mpr hn)
  have hCoeffNe10 : Q.coeff j ≠ 0 := Polynomial.mem_support_iff.mp hj
  have hpos : ∀ n : ℕ, 0 < W z ^ n := fun n => zero_lt_iff.mpr (pow_ne_zero _ hz)
  have hDenPos : 0 < W (ι (Q.coeff j)) :=
    zero_lt_iff.mpr ((Valuation.ne_zero_iff _).mpr ((_root_.map_ne_zero _).mpr hCoeffNe10))
  set t := P.coeff j / Q.coeff j with htDef
  have ht : W (ι t) ≤ 1 := by
    have h1 := stein_error_single P j
    rw [heq, hjAux3, mul_le_mul_iff_left₀ (hpos j)] at h1
    have e : ι (P.coeff j) = ι t * ι (Q.coeff j) := by
      rw [← map_mul, htDef, div_mul_cancel₀ _ hCoeffNe10]
    rw [e, map_mul] at h1
    have h2 : W (ι t) * W (ι (Q.coeff j)) ≤ 1 * W (ι (Q.coeff j)) := by rwa [one_mul]
    exact (mul_le_mul_iff_left₀ hDenPos).mp h2
  set R := P - C t * Q with hRDef2
  have hFiltration : aeval z R = aeval z P - ι t * aeval z Q := by
    simp [hRDef2, map_sub, map_mul, aeval_C]
  refine ⟨t, ?_⟩
  rw [← hFiltration]
  by_cases hRBound : R = 0
  · rw [hRBound, map_zero, map_zero]; exact zero_lt_iff.mpr hEvalPos
  have hPointwise : ∀ n ∈ R.support, W (ι (R.coeff n)) * W z ^ n < W (aeval z Q) := by
    intro n hn
    have hn' : R.coeff n ≠ 0 := Polynomial.mem_support_iff.mp hn
    have hCoeffBound : ι (R.coeff n) = ι (P.coeff n) - ι t * ι (Q.coeff n) := by
      rw [hRDef2, coeff_sub, coeff_C_mul, map_sub, map_mul]
    have hnj : n ≠ j := by
      rintro rfl; apply hn'
      rw [hRDef2, coeff_sub, coeff_C_mul, htDef, div_mul_cancel₀ _ hCoeffNe10, sub_self]
    have hA : W (ι (P.coeff n)) * W z ^ n ≤ W (aeval z Q) := heq ▸ stein_error_single P n
    have hB : W (ι t * ι (Q.coeff n)) * W z ^ n ≤ W (aeval z Q) := by
      rw [map_mul, mul_assoc]; exact le_trans (mul_le_of_le_one_left' ht) (stein_error_single Q n)
    have hle' : W (ι (R.coeff n)) * W z ^ n ≤ W (aeval z Q) := by
      rw [hCoeffBound]
      rcases le_total (W (ι (P.coeff n))) (W (ι t * ι (Q.coeff n))) with h | h
      · exact le_trans ((mul_le_mul_iff_left₀ (hpos n)).mpr
          (le_trans (Valuation.map_sub _ _ _) (max_le h le_rfl))) hB
      · exact le_trans ((mul_le_mul_iff_left₀ (hpos n)).mpr
          (le_trans (Valuation.map_sub _ _ _) (max_le le_rfl h))) hA
    refine lt_of_le_of_ne hle' fun h => hnj ?_
    have hc0 : W (ι (R.coeff n)) ≠ 0 :=
      (Valuation.ne_zero_iff _).mpr ((_root_.map_ne_zero _).mpr hn')
    have reduction_main2 := congrArg secondaryOrder h
    rw [hjAux3, valuation_order_mul20 hc0 (pow_ne_zero _ hz), valuation_order_mul20 hDenPos.ne' (pow_ne_zero _ hz),
      valuation_order_pow12 hz, valuation_order_pow12 hz, hW, boundary_valuation_constant H hb hn',
          boundary_valuation_constant H hb hCoeffNe10, valuation_order_mk, valuation_order_mk,
      boundary_valuation_z] at reduction_main2
    have := radius_profile_order_ne_zero (b := b) (c := c)
    simp only [zero_add] at reduction_main2
    exact_mod_cast mul_right_cancel₀ this reduction_main2
  obtain ⟨m, hm, e⟩ := Finset.exists_mem_eq_sup R.support (nonempty_support_iff.mpr hRBound)
    (fun n => W (ι (R.coeff n)) * W z ^ n)
  rw [hW, boundary_valuation_aeval_eq_sup H hb hRBound, ← hW, e]
  exact hPointwise m hm

end

section
variable {p : ℕ} [Fact p.Prime] {F : Type} [Field F] [Algebra (PadicAlgCl p) F]
  {D : Derivation (PadicAlgCl p) F F} {z : F} {c : PadicAlgCl p} (H : Hypotheses2 D z c) {b : Bool}
  (hb : b = false → c ≠ 0)

local notation "ι" => algebraMap (PadicAlgCl p) F

lemma boundary_le_of_eventually_le {x y : F} (h : ∀ᶠ σ in Filtration2 p, rayValuation H b σ x ≤ rayValuation H b σ y) :
    germValuation H b hb x ≤ germValuation H b hb y := boundary_value_le_of_eventually_le H hb h

lemma eventually_le_of_boundary_le {x y : F} (h : germValuation H b hb x ≤ germValuation H b hb y) :
    ∀ᶠ σ in Filtration2 p, rayValuation H b σ x ≤ rayValuation H b σ y := eventually_le_of_boundary_value_le H hb h

lemma exists_constant_sub_lt_one (g : F) (hg1 : germValuation H b hb g ≤ 1) : ∃ t, germValuation H b hb (g - ι t) < 1 := by
  set W := germValuation H b hb with hW
  by_cases hg : g = 0
  · exact ⟨0, by rw [hg, map_zero, sub_zero, map_zero]; exact zero_lt_one' Γ⟩
  obtain ⟨P, Q, h1, -⟩ := H.split g hg
  obtain ⟨hSigmaNonneg, hSigma⟩ := (eventually_admissible_and_norm_lt H hb).exists
  have hPz : aeval z P ≠ 0 := by
    intro h0
    have := h1 0 _ hSigma.1
    rw [h0, div_zero, zero_sub, Valuation.map_neg, map_one] at this
    exact lt_irrefl _ this
  have hQz : aeval z Q ≠ 0 := by
    intro h0
    have := h1 0 _ hSigma.1
    rw [h0, mul_zero, zero_div, zero_sub, Valuation.map_neg, map_one] at this
    exact lt_irrefl _ this
  have hQ : Q ≠ 0 := by rintro rfl; simp at hQz
  set u := g * aeval z Q / aeval z P with huDef
  have hu1 : W (u - 1) < 1 := by
    have := boundary_value_lt_of_eventually_lt H hb (x := u - 1) (y := 1)
      (by filter_upwards [eventually_admissible_and_norm_lt H hb] with σ hσ; rw [map_one]; exact h1 0 _ hσ.1)
    exact lt_of_lt_of_eq this (boundary_value_eq_of_profile H hb (profile_one H))
  have hu : W u = 1 := by
    have e : u = (u - 1) + 1 := by ring
    rw [e, Valuation.map_add_eq_of_lt_right _ (by rwa [map_one]), map_one]
  have hg' : g = u * (aeval z P / aeval z Q) := by rw [huDef]; field_simp
  have hPQ : W (aeval z P / aeval z Q) ≤ 1 := by rwa [hg', map_mul, hu, one_mul] at hg1
  have hEvalPos : 0 < W (aeval z Q) := zero_lt_iff.mpr ((Valuation.ne_zero_iff _).mpr hQz)
  have hle : W (aeval z P) ≤ W (aeval z Q) := by
    rw [map_div₀] at hPQ
    have := (mul_le_mul_iff_left₀ hEvalPos).mpr hPQ
    rwa [div_mul_cancel₀ _ hEvalPos.ne', one_mul] at this
  obtain ⟨t, ht⟩ := exists_constant_lowering_aeval_value H hb hQ hle
  refine ⟨t, ?_⟩
  have e : g - ι t = (u - 1) * (aeval z P / aeval z Q) +
      (aeval z P - ι t * aeval z Q) * (aeval z Q)⁻¹ := by
    rw [hg']; field_simp; ring
  rw [e]
  refine Valuation.map_add_lt _ ?_ ?_
  · rw [map_mul]; exact lt_of_le_of_lt (mul_le_of_le_one_right' hPQ) hu1
  · rw [map_mul, map_inv₀, mul_inv_lt_iff₀ hEvalPos, one_mul]; exact ht

end

end exists_boundary_germ_valuation


theorem exists_boundary_germ_valuation : GaussianGermValuationExistence := by
  intro p _ F _ _ D l z c H b hb
  refine ⟨exists_boundary_germ_valuation.germValuation H.toHypotheses2 b hb, ⟨hb, ?_⟩, ?_, ?_, ?_⟩
  · intro g hg
    obtain ⟨r, hr, hP⟩ := exists_boundary_germ_valuation.exists_norm_threshold_of_eventually _
      ((exists_boundary_germ_valuation.profile_boundary_value H.toHypotheses2 hb hg).2.2.and
          (exists_boundary_germ_valuation.eventually_admissible_and_norm_lt H.toHypotheses2 hb))
    refine ⟨r, hr, fun ρ hA hrRho => ?_⟩
    have hCLe5 : ‖c‖ < ‖ρ‖ := by
      have := hA.2.2.2; rwa [norm_zero, max_eq_right (norm_nonneg ρ)] at this
    have hRhoPos : ρ ≠ 0 := hA.2.1
    have hσ1 : ‖if b then ρ else c / ρ‖ < 1 := by
      cases b
      · simp only [Bool.false_eq_true, ite_false, norm_div]
        exact (div_lt_one (norm_pos_iff.mpr hRhoPos)).mpr hCLe5
      · exact hA.2.2.1
    have e : exists_boundary_germ_valuation.rayRadius b c (if b then ρ else c / ρ) = ρ := by
      cases b
      · simp [exists_boundary_germ_valuation.rayRadius, div_div_cancel₀ (hb rfl)]
      · simp [exists_boundary_germ_valuation.rayRadius]
    have h := (hP _ hrRho hσ1).1
    simp only [exists_boundary_germ_valuation.rayValuation, e] at h
    rw [h]; rfl
  · have hap : ∀ᶠ σ in exists_boundary_germ_valuation.Filtration2 p,
        IsApproximateDerivation2 p (exists_boundary_germ_valuation.rayValuation H.toHypotheses2 b σ) (H.δ 0) := by
      filter_upwards [exists_boundary_germ_valuation.eventually_admissible_and_norm_lt H.toHypotheses2 hb] with σ hσ
      exact H.ap 0 _ hσ.1
    refine ⟨fun g h => ?_, fun g h => ?_, ?_⟩
    · rcases le_total (exists_boundary_germ_valuation.germValuation H.toHypotheses2 b hb g)
        (exists_boundary_germ_valuation.germValuation H.toHypotheses2 b hb h)
        with hgh | hgh
      · rw [max_eq_right hgh, ← map_mul]
        refine exists_boundary_germ_valuation.boundary_le_of_eventually_le H.toHypotheses2 hb ?_
        filter_upwards [hap, exists_boundary_germ_valuation.eventually_le_of_boundary_le H.toHypotheses2 hb hgh] with σ hA hσ
        have := hA.add g h
        rwa [max_eq_right hσ, ← map_mul] at this
      · rw [max_eq_left hgh, ← map_mul]
        refine exists_boundary_germ_valuation.boundary_le_of_eventually_le H.toHypotheses2 hb ?_
        filter_upwards [hap, exists_boundary_germ_valuation.eventually_le_of_boundary_le H.toHypotheses2 hb hgh] with σ hA hσ
        have := hA.add g h
        rwa [max_eq_left hσ, ← map_mul] at this
    · rw [← map_mul, ← map_mul]
      refine exists_boundary_germ_valuation.boundary_le_of_eventually_le H.toHypotheses2 hb ?_
      filter_upwards [hap] with σ hA
      have := hA.mul g h
      rwa [← map_mul, ← map_mul] at this
    · rw [← map_mul]
      refine exists_boundary_germ_valuation.boundary_le_of_eventually_le H.toHypotheses2 hb ?_
      filter_upwards [hap] with σ hA
      have := hA.prime
      rwa [← map_mul] at this
  · intro g
    by_cases hg : g = 0
    · refine ⟨0, ?_, by simp [hg]⟩
      rw [hg, map_zero]; simp [size2]
    · obtain ⟨γ, hγ, t, ht, e⟩ := exists_boundary_germ_valuation.exists_profile_with_val H.toHypotheses2 hb hg
      refine ⟨t, ?_, by simp [ht, hg]⟩
      rw [exists_boundary_germ_valuation.boundary_valuation_apply,
          exists_boundary_germ_valuation.boundary_value_eq_of_profile H.toHypotheses2 hb hγ, e]
  · exact fun g hg => exists_boundary_germ_valuation.exists_constant_sub_lt_one H.toHypotheses2 hb g hg

end ArithmeticCore.PadicCubicGrowth
