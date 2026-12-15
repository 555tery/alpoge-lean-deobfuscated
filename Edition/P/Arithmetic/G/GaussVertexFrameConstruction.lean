/- Reading edition
Establishes existence of Gauss vertices using polynomial valuation estimates and
constructs a connected frame by allowing direction changes at other vertices.
-/

import P.Arithmetic.R.ResidueFieldDirectionValuations

noncomputable section
namespace ArithmeticCore.GaussNorm.AlgebraicOrbits
open Classical ArithmeticCore.ValuationComplexes ArithmeticCore.PadicCubicGrowth ArithmeticCore.GaussNorm

variable {K F : Type} [NormedField K] [Field F] [Algebra K F]
local notation "ι" => algebraMap K F

theorem gauss_mem_of_equiv {t : F} {w v : Valuation F Γ} (hw : w ∈ gaussValuations K t) (h : v.IsEquiv w) : v ∈ gaussValuations K t := by
  refine ⟨fun c c' => (h _ _).trans (hw.1 c c'), fun P => ?_⟩
  have hle : ∀ n ∈ P.support, v (ι (P.coeff n)) ≤ v (Polynomial.aeval t P) := fun n hn =>
    (h _ _).2 ((hw.2 P).symm ▸ Finset.le_sup (f := fun n => w (ι (P.coeff n))) hn)
  refine le_antisymm ?_ (Finset.sup_le hle)
  rcases P.support.eq_empty_or_nonempty with e | ne
  · rw [Polynomial.support_eq_empty.1 e]; simp
  · obtain ⟨n, hn, e⟩ := Finset.exists_mem_eq_sup _ ne fun n => w (ι (P.coeff n))
    have : v (Polynomial.aeval t P) = v (ι (P.coeff n)) := by
      have e' : w (Polynomial.aeval t P) = w (ι (P.coeff n)) := (hw.2 P).trans e
      exact le_antisymm ((h _ _).2 e'.le) ((h _ _).2 e'.ge)
    rw [this]; exact Finset.le_sup (f := fun n => v (ι (P.coeff n))) hn

variable {D : Derivation K F F} {base : Set F} {pairing_radical_bound : (F → F) → Set F}

def isGaussVertex (C : Complex 2 K F D base pairing_radical_bound) (t : F) (x : C.V) : Prop :=
    (C.S x).projectedUnitValuation ∈ gaussValuations K t

inductive DirectionStep (C : Complex 2 K F D base pairing_radical_bound) (t : F) : (Σ x, (C.S x).Dir) → (Σ x, (C.S x).Dir) → Prop
  | edge {e e'} : C.Edge e e' → DirectionStep C t e e'
  | permutePairing {z : C.V} (d d' : (C.S z).Dir) : ¬ isGaussVertex C t z → DirectionStep C t ⟨z, d⟩ ⟨z, d'⟩

variable (C : Complex 2 K F D base pairing_radical_bound) (t : F)

def GaussAdj (e e' : Σ x : {x // isGaussVertex C t x}, (C.S x.1).Dir) : Prop :=
  Relation.TransGen (DirectionStep C t) ⟨e.1.1, e.2⟩ ⟨e'.1.1, e'.2⟩

theorem vertex_path_symm {x y : C.V} (h : Relation.ReflTransGen (fun y z : C.V => ∃ d d', C.Edge ⟨y, d⟩ ⟨z, d'⟩) x y) :
    Relation.ReflTransGen (fun y z : C.V => ∃ d d', C.Edge ⟨y, d⟩ ⟨z, d'⟩) y x := by
  induction h with
  | refl => exact Relation.ReflTransGen.refl
  | tail _ hab ih =>
    obtain ⟨d, d', e⟩ := hab
    exact (Relation.ReflTransGen.single ⟨d', d, C.symm _ _ e⟩).trans ih

theorem vertex_path_connected (x y : C.V) : Relation.ReflTransGen (fun y z : C.V => ∃ d d', C.Edge ⟨y, d⟩ ⟨z, d'⟩) x y :=
  (vertex_path_symm C (C.conn x)).trans (C.conn y)

theorem reachable_gauss_vertex_or_direction_path (x0 : {x // isGaussVertex C t x}) (z : C.V)
    (hz : Relation.ReflTransGen (fun y z : C.V => ∃ d d', C.Edge ⟨y, d⟩ ⟨z, d'⟩) x0.1 z) :
    (∃ h : isGaussVertex C t z, Relation.ReflTransGen (fun y z => ∃ d d', GaussAdj C t ⟨y, d⟩ ⟨z, d'⟩) x0 ⟨z, h⟩) ∨
    (¬ isGaussVertex C t z ∧ ∃ v : {x // isGaussVertex C t x}, Relation.ReflTransGen (fun y z => ∃ d d',
        GaussAdj C t ⟨y, d⟩ ⟨z, d'⟩) x0 v ∧
      ∃ coordWeight, ∀ d, Relation.TransGen (DirectionStep C t) ⟨v.1, coordWeight⟩ ⟨z, d⟩) := by
  induction hz with
  | refl => exact Or.inl ⟨x0.2, Relation.ReflTransGen.refl⟩
  | @tail y z _ hyz ih =>
    obtain ⟨e1, e2, he⟩ := hyz
    rcases ih with ⟨hy, r⟩ | ⟨hy, v, r, coordWeight, p⟩
    · by_cases hz : isGaussVertex C t z
      · exact Or.inl ⟨hz, r.tail ⟨e1, e2, Relation.TransGen.single (DirectionStep.edge he)⟩⟩
      · exact Or.inr ⟨hz, ⟨y, hy⟩, r, e1, fun d =>
          (Relation.TransGen.single (DirectionStep.edge he)).tail (DirectionStep.permutePairing e2 d hz)⟩
    · by_cases hz : isGaussVertex C t z
      · exact Or.inl ⟨hz, r.tail ⟨coordWeight, e2, (p e1).tail (DirectionStep.edge he)⟩⟩
      · exact Or.inr ⟨hz, v, r, coordWeight, fun d => ((p e1).tail (DirectionStep.edge he)).tail (DirectionStep.permutePairing e2 d hz)⟩

variable {C t}
def gaussFrame (hc : ∀ x, DiophantineExamples.HasAdaptedDerivativeParameter (C.S x) ∅) (hcov : ∀ w ∈ gaussValuations K t,
    ∃ x, (C.S x).projectedUnitValuation.IsEquiv w)
    (x0 : {x // isGaussVertex C t x}) : Frame D t where
  V := {x // isGaussVertex C t x}
  finite := by haveI := C.finite; infer_instance
  root := x0
  S x := C.S x.1
  coneMetricMatrix x := x.2
  jet_block_map_eq_top w hw := by
    obtain ⟨x, hx⟩ := hcov w hw
    exact ⟨⟨x, gauss_mem_of_equiv hw hx⟩, hx⟩
  localSpec x := hc x.1
  Adj := GaussAdj C t
  conn x := by
    rcases reachable_gauss_vertex_or_direction_path C t x0 x.1 (vertex_path_connected C _ _) with ⟨h, r⟩ | ⟨h, -⟩
    · exact r
    · exact absurd x.2 h

section coneMetricMatrix
variable [IsUltrametricDist K] [IsAlgClosed K]

theorem to_absolute_value_apply (x : K) : NormedField.toAbsoluteValue K x = ‖x‖ := rfl

theorem gauss_norm_X_sub_C2 (r : K) :
    (Polynomial.X - Polynomial.C r).gaussNorm (NormedField.toAbsoluteValue K) 1 = max 1 ‖r‖ := by
  have c0 : (Polynomial.X - Polynomial.C r).coeff 0 = -r := by
    rw [Polynomial.coeff_sub, Polynomial.coeff_X_zero, Polynomial.coeff_C_zero, zero_sub]
  have c1 : (Polynomial.X - Polynomial.C r).coeff 1 = 1 := by
    rw [Polynomial.coeff_sub, Polynomial.coeff_X_one, Polynomial.coeff_C, if_neg one_ne_zero, sub_zero]
  have c2 : ∀ i, (Polynomial.X - Polynomial.C r).coeff (i + 2) = 0 := fun i => by
    rw [Polynomial.coeff_sub, Polynomial.coeff_X, Polynomial.coeff_C, if_neg (by omega), if_neg (by omega), sub_zero]
  refine le_antisymm ?_ (max_le ?_ ?_)
  · unfold Polynomial.gaussNorm
    split_ifs with h
    · refine Finset.sup'_le _ _ fun i _ => ?_
      match i with
      | 0 => rw [c0, to_absolute_value_apply, norm_neg, pow_zero, mul_one]; exact le_max_right _ _
      | 1 => rw [c1, to_absolute_value_apply, norm_one, one_pow, mul_one]; exact le_max_left _ _
      | i + 2 => rw [c2 i, to_absolute_value_apply, norm_zero, zero_mul]; exact le_trans zero_le_one (le_max_left _ _)
    · exact le_trans zero_le_one (le_max_left _ _)
  · have := Polynomial.le_gaussNorm (v := NormedField.toAbsoluteValue K) (c := 1)
      (p := Polynomial.X - Polynomial.C r) (hc := zero_le_one) (i := 1)
    rwa [c1, to_absolute_value_apply, norm_one, one_pow, mul_one] at this
  · have := Polynomial.le_gaussNorm (v := NormedField.toAbsoluteValue K) (c := 1)
      (p := Polynomial.X - Polynomial.C r) (hc := zero_le_one) (i := 0)
    rwa [c0, to_absolute_value_apply, norm_neg, pow_zero, mul_one] at this

theorem exists_const_matching_linear_valuation (w : Valuation F Γ) (hN : isNormCompatible K w) {t : F} (h1 : w t =
    1) (hs : ∀ c : K, ¬ w (t - ι c) < 1)
    (r : K) : ∃ m : K, ‖m‖ = max 1 ‖r‖ ∧ w (t - ι r) = w (ι m) := by
  by_cases hr : ‖r‖ ≤ 1
  · refine ⟨1, by simp [max_eq_left hr], ?_⟩
    rw [map_one, map_one]
    refine le_antisymm ((w.map_sub _ _).trans (max_le h1.le ?_)) (not_lt.1 (hs r))
    simpa using (hN r 1).2 (by simpa using hr)
  · push_neg at hr
    refine ⟨r, (max_eq_right hr.le).symm, w.map_sub_eq_of_lt_right ?_⟩
    rw [h1]
    have : ¬ w (ι r) ≤ w (ι 1) := fun h => (not_le.2 hr) (by simpa using (hN r 1).1 h)
    simpa using lt_of_not_ge this

theorem exists_const_matching_gauss_norm_and_value (w : Valuation F Γ) (hN : isNormCompatible K w) {t : F} (h1 : w t = 1)
    (hs : ∀ c : K, ¬ w (t - ι c) < 1) (P : Polynomial K) :
    ∃ m : K, ‖m‖ = P.gaussNorm (NormedField.toAbsoluteValue K) 1 ∧ w (Polynomial.aeval t P) = w (ι m) := by
  have hna : IsNonarchimedean (NormedField.toAbsoluteValue K) := IsUltrametricDist.isNonarchimedean_norm
  have hm : ∀ P Q : Polynomial K, (P * Q).gaussNorm (NormedField.toAbsoluteValue K) 1 =
      P.gaussNorm (NormedField.toAbsoluteValue K) 1 * Q.gaussNorm (NormedField.toAbsoluteValue K) 1 :=
    fun P Q => Polynomial.gaussNorm_mul (c := 1) (hna := hna) (hc := one_pos) (p := P) (q := Q)
  have hProdBound : ∀ s : Multiset K, ∃ m : K,
      ‖m‖ = (s.map fun a => Polynomial.X - Polynomial.C a).prod.gaussNorm (NormedField.toAbsoluteValue K) 1 ∧
      w (Polynomial.aeval t (s.map fun a => Polynomial.X - Polynomial.C a).prod) = w (ι m) := by
    intro s
    induction s using Multiset.induction_on with
    | empty =>
      refine ⟨1, ?_, by simp⟩
      rw [Multiset.map_zero, Multiset.prod_zero, ← map_one Polynomial.C, Polynomial.gaussNorm_C, to_absolute_value_apply]
    | cons r s ih =>
      obtain ⟨m, hm1, hHalfBound⟩ := ih
      obtain ⟨m', hOneLeM, hSumBound31⟩ := exists_const_matching_linear_valuation w hN h1 hs r
      refine ⟨m' * m, ?_, ?_⟩
      · rw [Multiset.map_cons, Multiset.prod_cons, hm, gauss_norm_X_sub_C2, norm_mul, hOneLeM, hm1]
      · simp only [Multiset.map_cons, Multiset.prod_cons, map_mul, map_sub, Polynomial.aeval_X,
          Polynomial.aeval_C]
        rw [hHalfBound, hSumBound31]
  obtain ⟨m, hFirst, h2'⟩ := hProdBound P.roots
  have e := Polynomial.C_leadingCoeff_mul_prod_multiset_X_sub_C (p := P) IsAlgClosed.card_roots_eq_natDegree
  refine ⟨P.leadingCoeff * m, ?_, ?_⟩
  · conv_rhs => rw [← e]
    rw [hm, Polynomial.gaussNorm_C, to_absolute_value_apply, norm_mul, hFirst]
  · conv_lhs => rw [← e]
    simp only [map_mul, Polynomial.aeval_C]
    rw [h2']

theorem mem_centered_of_sub_not_lt_one2 (w : Valuation F Γ) (hN : isNormCompatible K w) {t : F} (h1 : w t = 1)
    (hs : ∀ c : K, ¬ w (t - ι c) < 1) : w ∈ gaussValuations K t := by
  refine ⟨hN, fun P => ?_⟩
  obtain ⟨m, hm, e⟩ := exists_const_matching_gauss_norm_and_value w hN h1 hs P
  rw [e]
  refine le_antisymm ?_ (Finset.sup_le fun n _ => (hN _ _).2 ?_)
  · obtain ⟨i, hi⟩ := Polynomial.exists_eq_gaussNorm (v := NormedField.toAbsoluteValue K) (c := 1) (p := P)
    rw [to_absolute_value_apply, one_pow, mul_one] at hi
    by_cases h0 : P.coeff i = 0
    · rw [h0, norm_zero] at hi
      rw [hi, norm_eq_zero] at hm
      simp [hm]
    · refine le_trans (le_of_eq ?_) (Finset.le_sup (f := fun n => w (ι (P.coeff n)))
        (Polynomial.mem_support_iff.2 h0))
      exact le_antisymm ((hN _ _).2 (by rw [hm, hi])) ((hN _ _).2 (by rw [hm, hi]))
  · have := Polynomial.le_gaussNorm (v := NormedField.toAbsoluteValue K) (c := 1) (p := P) (hc := zero_le_one) (i := n)
    rw [to_absolute_value_apply, one_pow, mul_one] at this
    rw [hm]; exact this
end coneMetricMatrix

theorem direction_le_one_of_order_zero {S : DirectionalValuationSystem 2 K F D} (d : S.Dir) {g : F} (h :
    S.projectedUnitValuation g ≤ 1) (ho : secondaryOrder (S.w d g) = 0) :
    S.w d g ≤ 1 := by
  by_cases hStepAux5 : g = 0
  · simp [hStepAux5]
  have hx : S.w d g ≠ 0 := (Valuation.ne_zero_iff _).2 hStepAux5
  have hx0 : S.projectedUnitValuation g ≠ 0 := (Valuation.ne_zero_iff _).2 hStepAux5
  rw [le_iff_dim_lt_or_eq_and_order_ge2 hx0 one_ne_zero] at h
  rw [le_iff_dim_lt_or_eq_and_order_ge2 hx one_ne_zero, S.size d g, ho]
  rcases h with h | ⟨h, h'⟩
  · exact Or.inl h
  · exact Or.inr ⟨h, by rwa [S.real2 g] at h'⟩

theorem directions_le_one_or_gt_one (S : DirectionalValuationSystem 2 K F D) {t : F} (homogeneous_eq_span_variable_pow :
    ¬ (S.projectedUnitValuation t = 1 ∧ ∀ c : K, ¬ S.projectedUnitValuation (t - ι c) < 1)) :
    (∀ d, S.w d t ≤ 1) ∨ ∀ d, 1 < S.w d t := by
  rcases lt_trichotomy (S.projectedUnitValuation t) 1 with h | h | h
  · exact Or.inl fun d => (dir_lt_one_of_base_lt_one (S := S) d h).le
  · push_neg at homogeneous_eq_span_variable_pow
    obtain ⟨c, hc⟩ := homogeneous_eq_span_variable_pow h
    left; intro d
    have hc1 : S.projectedUnitValuation (ι c) ≤ 1 := by
      have := S.projectedUnitValuation.map_sub t (t - ι c)
      rw [sub_sub_cancel, h] at this
      exact this.trans (max_le le_rfl hc.le)
    have := (S.w d).map_add (t - ι c) (ι c)
    rw [sub_add_cancel] at this
    exact this.trans (max_le (dir_lt_one_of_base_lt_one (S := S) d hc).le (direction_le_one_of_order_zero d hc1 (S.const d c)))
  · exact Or.inr fun d => by simpa using dir_lt_of_base_lt2 (S := S) d (show S.projectedUnitValuation 1 <
      S.projectedUnitValuation t by simpa using h)

theorem exists_gauss_vertex3 (C : Complex 2 K F D base pairing_radical_bound) (core : Core C) {t : F} (h1 :
    (1 : F) ∈ base) (htBound5 : t ∈ base)
    (hT : ∀ δ, t ∈ pairing_radical_bound δ) (hD : D t ≠ 0) :
    ∃ x, (C.S x).projectedUnitValuation t = 1 ∧ ∀ c : K, ¬ (C.S x).projectedUnitValuation (t - ι c) < 1 := by
  by_contra hno
  push_neg at hno
  have sg : ∀ x, (∀ d, (C.S x).w d t ≤ 1) ∨ ∀ d, 1 < (C.S x).w d t := fun x =>
    directions_le_one_or_gt_one (C.S x) fun ⟨a, b⟩ => by obtain ⟨c, hc⟩ := hno x a; exact b c hc
  have t0 : t ≠ 0 := fun h => hD (by rw [h, map_zero])
  obtain ⟨x, d, hx⟩ := core.full t htBound5 1 h1 (by rwa [div_one])
  obtain ⟨x', d', hx'⟩ := core.full 1 h1 t htBound5 (by
    intro h
    have := D.leibniz t (1 / t)
    rw [mul_one_div_cancel t0, D.map_one_eq_zero, h, smul_zero, zero_add, smul_eq_mul] at this
    exact hD (by simpa [t0] using this.symm))
  rw [map_one] at hx hx'
  have key : ∀ z, Relation.ReflTransGen (fun y z : C.V => ∃ d d', C.Edge ⟨y, d⟩ ⟨z, d'⟩) x z →
      ∀ d, (C.S z).w d t ≤ 1 := by
    intro z hz
    induction hz with
    | refl => exact (sg x).resolve_right fun h => lt_asymm hx (h d)
    | @tail y z _ hyz ih =>
      obtain ⟨e1, e2, he⟩ := hyz
      obtain ⟨-, len, -, hl⟩ := C.edge _ _ he
      have := (hl t (hT _)).2.2
      exact (sg z).resolve_right fun h => not_le.2 (h e2) (this.1 (ih e1))
  exact not_lt.2 (key x' (vertex_path_connected C _ _) d') hx'

theorem exists_gauss_vertex [IsUltrametricDist K] [IsAlgClosed K] (C : Complex 2 K F D base pairing_radical_bound) (core : Core C)
    (hN : ∀ x, isNormCompatible K (C.S x).projectedUnitValuation) {t : F} (h1 : (1 : F) ∈ base) (htBound5 :
        t ∈ base) (hT : ∀ δ, t ∈ pairing_radical_bound δ)
    (hD : D t ≠ 0) : ∃ x, isGaussVertex C t x := by
  obtain ⟨x, a, b⟩ := exists_gauss_vertex3 C core h1 htBound5 hT hD
  exact ⟨x, mem_centered_of_sub_not_lt_one2 _ (hN x) a b⟩

end ArithmeticCore.GaussNorm.AlgebraicOrbits
