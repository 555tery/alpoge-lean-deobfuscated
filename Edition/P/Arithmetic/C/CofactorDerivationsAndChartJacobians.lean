/- Reading edition
Uses cofactor expansions and the quotient rule to show that constructed derivations
preserve charts and that scaled coordinate Jacobians generate the unit ideal.
-/

module
public import P.Arithmetic.G.GradedPiecesAndChartLocalizations

@[expose] public section

noncomputable section

namespace ArithmeticCore.VarietyChartAndMorphismExistence

open MvPolynomial

variable {B K ι ν : Type} [CommRing B] [Field K] [Algebra B K] {g : ℕ}

theorem sq_mul_deriv_div (D : Derivation B K K) (u : K) {v : K} (hWitness : v ≠ 0) :
    v ^ 2 * D (u / v) = v * D u - u * D v := by
  have h : D u = D (u / v * v) := by rw [div_mul_cancel₀ u hWitness]
  rw [Derivation.leibniz, smul_eq_mul, smul_eq_mul] at h
  rw [h]
  field_simp
  ring

theorem deriv_mem_chart_of_generators {y : ι → K} (D : Derivation B K K) {c : ι}
    (hD : ∀ a, D (y a / y c) ∈ chart2 B y c) {f : K} (hf : f ∈ chart2 B y c) : D f ∈ chart2 B y c := by
  unfold chart2 at *
  induction hf using Algebra.adjoin_induction with
  | mem x hx =>
    obtain ⟨a, rfl⟩ := hx
    exact hD a
  | algebraMap r => simp
  | add x z _ _ hx hz =>
    rw [map_add]
    exact add_mem hx hz
  | mul x z hx' hz' hx hz =>
    rw [Derivation.leibniz, smul_eq_mul, smul_eq_mul]
    exact add_mem (mul_mem hx' hz) (mul_mem hz' hx)

namespace ChartDerivationData

variable {y : ι → K} (P : ChartDerivationData B ν g y)

theorem sum_cofactor_mul_eq_scaled_det (E : Fin g → ν) (i : Fin g) (v : Fin g → K) :
    ∑ j, P.scaledCofactor E i j * v j =
      P.volume * ((Matrix.of fun i j => P.coordinates2 (E i) j).updateRow i v).det := by
  have h : v = ∑ j, v j • (Pi.single j 1 : Fin g → K) := by
    ext k
    simp [Finset.sum_apply, Pi.single_apply]
  conv_rhs => rw [h, ← Matrix.cramer_transpose_apply, map_sum]
  simp only [map_smul, Finset.sum_apply, Pi.smul_apply, smul_eq_mul, Matrix.cramer_transpose_apply,
    scaledCofactor, Finset.mul_sum]
  refine Finset.sum_congr rfl fun j _ => ?_
  ring

theorem field_apply_eq_scaled_det (E : Fin g → ν) (i : Fin g) (f : K) : P.field E i f =
    P.volume * ((Matrix.of fun i j => P.coordinates2 (E i) j).updateRow i fun j => P.deriv j f).det := by
  rw [← P.sum_cofactor_mul_eq_scaled_det]
  simp [field]

theorem sum_cofactor_coord_eq_minor (E : Fin g → ν) (i : Fin g) (e : ν) :
    ∑ j, P.scaledCofactor E i j * P.coordinates2 e j = algebraMap B K (P.minor (Function.update E i e)) := by
  rw [P.sum_cofactor_mul_eq_scaled_det, P.rootSpec]
  congr 2
  ext k l
  by_cases h : k = i
  · subst h; simp
  · simp [Matrix.updateRow_apply, Function.update_apply, h]

theorem minor_smul_eq_sum_cofactor_smul_coords (E : Fin g → ν) (v : Fin g → K) :
    algebraMap B K (P.minor E) • v = ∑ i, (∑ j, P.scaledCofactor E i j * v j) • P.coordinates2 (E i) := by
  simp_rw [P.sum_cofactor_mul_eq_scaled_det, P.rootSpec]
  set A := Matrix.of fun i j => P.coordinates2 (E i) j with hA
  have h := Matrix.mulVec_cramer A.transpose v
  rw [Matrix.det_transpose] at h
  ext k
  have hk := congrFun h k
  simp only [Matrix.mulVec, dotProduct, Matrix.transpose_apply, Matrix.cramer_transpose_apply,
    Pi.smul_apply, smul_eq_mul] at hk
  simp only [Pi.smul_apply, smul_eq_mul, Finset.sum_apply, mul_assoc, ← hk, Finset.mul_sum]
  refine Finset.sum_congr rfl fun j _ => ?_
  simp only [hA, Matrix.of_apply]
  ring

theorem field_wronskian_mem_graded_piece_two (E : Fin g → ν) (i : Fin g) (a b : ι) :
    y b * P.field E i (y a) - y a * P.field E i (y b) ∈ gradedPiece B y 2 := by
  let L : (Fin g → K) →ₗ[B] K :=
    { toFun := fun v => ∑ j, P.scaledCofactor E i j * v j
      map_add' := fun v w => by simp [mul_add, Finset.sum_add_distrib]
      map_smul' := fun r v => by simp [Finset.smul_sum] }
  have hL : y b * P.field E i (y a) - y a * P.field E i (y b) =
      L (fun j => y b * P.deriv j (y a) - y a * P.deriv j (y b)) := by
    simp only [L, LinearMap.coe_mk, AddHom.coe_mk]
    simp [field, Finset.mul_sum, ← Finset.sum_sub_distrib]
    refine Finset.sum_congr rfl fun j _ => ?_
    ring
  rw [hL]
  have hle : Submodule.span B {v | ∃ w ∈ gradedPiece B y 2, ∃ e, v = w • P.coordinates2 e} ≤
      (gradedPiece B y 2).comap L := by
    rw [Submodule.span_le]
    rintro _ ⟨w, hw, e, rfl⟩
    have h : L (w • P.coordinates2 e) = P.minor (Function.update E i e) • w := by
      simp only [L, LinearMap.coe_mk, AddHom.coe_mk]
      rw [Algebra.smul_def (P.minor _) w, ← P.sum_cofactor_coord_eq_minor, Finset.sum_mul]
      refine Finset.sum_congr rfl fun j _ => ?_
      simp only [Pi.smul_apply, smul_eq_mul]
      ring
    simp only [SetLike.mem_coe, Submodule.mem_comap, h]
    exact Submodule.smul_mem _ _ hw
  exact hle (P.wronskian a b)

theorem field_mem_chart2 (hy : ∀ a, y a ≠ 0) (E : Fin g → ν) (i : Fin g) {c : ι} {f : K} (hf : f ∈ chart2 B y c) :
    P.field E i f ∈ chart2 B y c := by
  refine deriv_mem_chart_of_generators _ (fun a => ?_) hf
  have h := sq_mul_deriv_div (P.field E i) (y a) (hy c)
  have e : P.field E i (y a / y c) =
      (y c * P.field E i (y a) - y a * P.field E i (y c)) / y c ^ 2 := by
    rw [← h, mul_div_cancel_left₀ _ (pow_ne_zero 2 (hy c))]
  rw [e]
  exact div_coord_pow_mem_chart_of_mem_graded_piece (P.field_wronskian_mem_graded_piece_two E i a c) c

theorem scaled_field_div_mem_graded_piece (hy : ∀ a, y a ≠ 0) (E : Fin g → ν) (i : Fin g) (c : ι) {m : ℕ} {s : K}
    (hs : s ∈ gradedPiece B y m) : y c ^ (m + 2) * P.field E i (s / y c ^ m) ∈ gradedPiece B y (m + 2) := by
  let φ : ℕ → K →ₗ[B] K := fun n =>
    { toFun := fun s => y c ^ (n + 2) * P.field E i (s / y c ^ n)
      map_add' := fun s t => by simp [add_div, mul_add]
      map_smul' := fun r s => by simp [smul_div_assoc] }
  suffices h : ∀ n, gradedPiece B y n ≤ (gradedPiece B y (n + 2)).comap (φ n) by exact h m hs
  intro n
  induction n with
  | zero =>
    show Submodule.span B (Set.range y) ^ 0 ≤ _
    rw [pow_zero, Submodule.one_le]
    simp [φ]
  | succ k ih =>
    show Submodule.span B (Set.range y) ^ (k + 1) ≤ _
    rw [pow_succ', Submodule.mul_le]
    intro u hu t ht
    have hk : y c ^ (k + 2) * P.field E i (t / y c ^ k) ∈ gradedPiece B y (k + 2) := ih ht
    induction hu using Submodule.span_induction with
    | mem x hx =>
      obtain ⟨a, rfl⟩ := hx
      have hc := hy c
      have e : y a * t / y c ^ (k + 1) = y a / y c * (t / y c ^ k) := by
        field_simp
        ring
      simp only [Submodule.mem_comap, φ, LinearMap.coe_mk, AddHom.coe_mk]
      rw [e, Derivation.leibniz, smul_eq_mul, smul_eq_mul]
      have key : y c ^ (k + 1 + 2) * (y a / y c * P.field E i (t / y c ^ k) +
          t / y c ^ k * P.field E i (y a / y c)) =
          y a * (y c ^ (k + 2) * P.field E i (t / y c ^ k)) +
          t * y c * (y c ^ 2 * P.field E i (y a / y c)) := by
        field_simp
        ring
      rw [key, sq_mul_deriv_div _ _ hc]
      refine add_mem ?_ ?_
      · have h1 := mul_mem_graded_piece (by simpa using coord_pow_mem_graded_piece (B := B) y a 1) hk
        rwa [show 1 + (k + 2) = k + 1 + 2 by omega] at h1
      · have h1 := mul_mem_graded_piece (mul_mem_graded_piece ht (by simpa using coord_pow_mem_graded_piece (B := B) y c 1))
          (P.field_wronskian_mem_graded_piece_two E i a c)
        exact h1
    | zero => simp
    | add x z _ _ hx hz =>
      rw [add_mul]
      exact add_mem hx hz
    | smul r x _ hx =>
      rw [smul_mul_assoc]
      exact Submodule.smul_mem _ r hx

theorem deriv_coord_div_coord {c : ι} (hc : y c ≠ 0) (a : ι) : (fun j => P.deriv j (y a / y c)) =
    (y c ^ 2)⁻¹ • fun j => y c * P.deriv j (y a) - y a * P.deriv j (y c) := by
  ext j
  rw [Pi.smul_apply, smul_eq_mul, ← sq_mul_deriv_div (P.deriv j) (y a) hc,
    inv_mul_cancel_left₀ (pow_ne_zero 2 hc)]

theorem deriv_mem_span_coords_of_mem_chart (hy : ∀ a, y a ≠ 0) {c : ι} {f : K} (hf : f ∈ chart2 B y c) :
    (fun j => P.deriv j f) ∈ Submodule.span (chart2 B y c) (Set.range P.coordinates2) := by
  set S := Submodule.span (chart2 B y c) (Set.range P.coordinates2)
  rw [chart2] at hf
  induction hf using Algebra.adjoin_induction with
  | mem x hx =>
    obtain ⟨a, rfl⟩ := hx
    rw [P.deriv_coord_div_coord (hy c) a]
    suffices h : ∀ W ∈ Submodule.span B {v | ∃ w ∈ gradedPiece B y 2, ∃ e, v = w • P.coordinates2 e},
        (y c ^ 2)⁻¹ • W ∈ S from h _ (P.wronskian a c)
    intro W hW
    induction hW using Submodule.span_induction with
    | mem v hWitness =>
      obtain ⟨w, hw, e, rfl⟩ := hWitness
      rw [smul_smul]
      have h : (y c ^ 2)⁻¹ * w ∈ chart2 B y c := by
        rw [inv_mul_eq_div]
        exact div_coord_pow_mem_chart_of_mem_graded_piece hw c
      exact S.smul_mem (⟨_, h⟩ : chart2 B y c) (Submodule.subset_span ⟨e, rfl⟩)
    | zero => simp
    | add v w _ _ hWitness hw =>
      rw [smul_add]
      exact S.add_mem hWitness hw
    | smul r v _ hWitness =>
      rw [smul_comm]
      exact S.smul_of_tower_mem r hWitness
  | algebraMap r =>
    rw [show (fun j => P.deriv j (algebraMap B K r)) = 0 from funext fun j => by simp]
    exact S.zero_mem
  | add x z _ _ hx hz =>
    rw [show (fun j => P.deriv j (x + z)) = (fun j => P.deriv j x) + fun j => P.deriv j z from
      funext fun j => map_add _ _ _]
    exact S.add_mem hx hz
  | mul x z hx' hz' hx hz =>
    rw [show (fun j => P.deriv j (x * z)) = x • (fun j => P.deriv j z) + z • fun j => P.deriv j x from
      funext fun j => Derivation.leibniz _ _ _]
    exact S.add_mem (S.smul_mem (⟨x, hx'⟩ : chart2 B y c) hz) (S.smul_mem (⟨z, hz'⟩ : chart2 B y c) hx)

theorem coord_mem_span_ratio_gradients (hy : ∀ a, y a ≠ 0) (c : ι) (e : ν) :
    P.coordinates2 e ∈ Submodule.span (chart2 B y c) (Set.range fun a j => P.deriv j (y a / y c)) := by
  set T := Submodule.span (chart2 B y c) (Set.range fun a j => P.deriv j (y a / y c))
  have hc := hy c
  rw [← inv_smul_smul₀ (pow_ne_zero 4 hc) (P.coordinates2 e)]
  suffices h : ∀ W ∈ Submodule.span B {v | ∃ w ∈ gradedPiece B y 2, ∃ a b,
      v = w • fun j => y b * P.deriv j (y a) - y a * P.deriv j (y b)}, (y c ^ 4)⁻¹ • W ∈ T from
    h _ (P.gradient c e)
  intro W hW
  induction hW using Submodule.span_induction with
  | mem v hWitness =>
    obtain ⟨w, hw, a, b, rfl⟩ := hWitness
    have h : (y c ^ 4)⁻¹ • w • (fun j => y b * P.deriv j (y a) - y a * P.deriv j (y b)) =
        (w / y c ^ 2) • ((y b / y c) • (fun j => P.deriv j (y a / y c)) -
          (y a / y c) • fun j => P.deriv j (y b / y c)) := by
      rw [P.deriv_coord_div_coord hc a, P.deriv_coord_div_coord hc b]
      ext j
      simp only [Pi.smul_apply, Pi.sub_apply, smul_eq_mul]
      field_simp
      ring
    rw [h]
    refine T.smul_mem (⟨_, div_coord_pow_mem_chart_of_mem_graded_piece hw c⟩ : chart2 B y c) (T.sub_mem ?_ ?_)
    · exact T.smul_mem (⟨_, coord_div_coord_mem_chart y b c⟩ : chart2 B y c) (Submodule.subset_span ⟨a, rfl⟩)
    · exact T.smul_mem (⟨_, coord_div_coord_mem_chart y a c⟩ : chart2 B y c) (Submodule.subset_span ⟨b, rfl⟩)
  | zero => simp
  | add v w _ _ hWitness hw =>
    rw [smul_add]
    exact T.add_mem hWitness hw
  | smul r v _ hWitness =>
    rw [smul_comm]
    exact T.smul_of_tower_mem r hWitness

theorem scaled_det_mem_of_rows_mem_span {α : Type} (A : Subalgebra B K) (N : Submodule A K)
    (V : α → Fin g → K) (hV : ∀ F : Fin g → α, P.volume * (Matrix.of fun i j => V (F i) j).det ∈ N)
    (M : Matrix (Fin g) (Fin g) K) (hM : ∀ i, M i ∈ Submodule.span A (Set.range V)) :
    P.volume * M.det ∈ N := by
  suffices h : ∀ (s : Finset (Fin g)) (M : Matrix (Fin g) (Fin g) K),
      (∀ i ∈ s, M i ∈ Submodule.span A (Set.range V)) → (∀ i ∉ s, ∃ x, M i = V x) →
        P.volume * M.det ∈ N by
    exact h Finset.univ M (fun i _ => hM i) (fun i hi => absurd (Finset.mem_univ i) hi)
  intro s
  induction s using Finset.induction_on with
  | empty =>
    intro M _ hM
    choose F hF using fun i => hM i (by simp)
    convert hV F using 3
    ext i j
    simp [hF]
  | insert a s ha ih =>
    intro M hs hM'
    have key : ∀ v ∈ Submodule.span A (Set.range V), P.volume * (M.updateRow a v).det ∈ N := by
      intro v hWitness
      induction hWitness using Submodule.span_induction with
      | mem v hWitness =>
        obtain ⟨x, rfl⟩ := hWitness
        refine ih _ (fun i hi => ?_) (fun i hi => ?_)
        · rw [Matrix.updateRow_ne (ne_of_mem_of_not_mem hi ha)]
          exact hs i (Finset.mem_insert_of_mem hi)
        · by_cases h : i = a
          · subst h
            exact ⟨x, Matrix.updateRow_self⟩
          · rw [Matrix.updateRow_ne h]
            exact hM' i (by simp [h, hi])
      | zero =>
        rw [Matrix.det_eq_zero_of_row_eq_zero a fun j => by simp, mul_zero]
        exact N.zero_mem
      | add v w _ _ hWitness hw =>
        rw [Matrix.det_updateRow_add, mul_add]
        exact N.add_mem hWitness hw
      | smul r v _ hWitness =>
        have h := N.smul_mem r hWitness
        rwa [Subalgebra.smul_def, smul_eq_mul, ← mul_assoc, mul_comm (r : K), mul_assoc,
          ← Matrix.det_updateRow_smul, ← Subalgebra.smul_def] at h
    simpa using key (M a) (hs a (Finset.mem_insert_self a s))

theorem scaled_deriv_det_mem_chart (hy : ∀ a, y a ≠ 0) {c : ι} {f : Fin g → K} (hf : ∀ i, f i ∈ chart2 B y c) :
    P.volume * (Matrix.of fun i j => P.deriv j (f i)).det ∈ chart2 B y c := by
  have h := P.scaled_det_mem_of_rows_mem_span (chart2 B y c)
    (Submodule.map (Algebra.linearMap (chart2 B y c) K) (⊤ : Ideal (chart2 B y c))) P.coordinates2 (fun F => ⟨algebraMap B _ (P.minor F), trivial, by
      simp [P.rootSpec]⟩) (Matrix.of fun i j => P.deriv j (f i))
    fun i => P.deriv_mem_span_coords_of_mem_chart hy (hf i)
  obtain ⟨z, _, hz⟩ := h
  rw [← hz]
  exact z.2

theorem jacobian_det_mem_chart (hy : ∀ a, y a ≠ 0) (c : ι) (I : Fin g → ι) : P.jacobianDet6 c I ∈ chart2 B y c :=
  P.scaled_deriv_det_mem_chart hy fun i => coord_div_coord_mem_chart y (I i) c

theorem span_jacobian_dets_eq_top (hy : ∀ a, y a ≠ 0) (c : ι) :
    Ideal.span (Set.range fun I => (⟨P.jacobianDet6 c I, P.jacobian_det_mem_chart hy c I⟩ : chart2 B y c)) = ⊤ := by
  set J := Ideal.span (Set.range fun I => (⟨P.jacobianDet6 c I, P.jacobian_det_mem_chart hy c I⟩ : chart2 B y c))
  have hmem : ∀ E, algebraMap B (chart2 B y c) (P.minor E) ∈ J := by
    intro E
    obtain ⟨z, hz, hzSpec⟩ := P.scaled_det_mem_of_rows_mem_span (chart2 B y c)
      (Submodule.map (Algebra.linearMap (chart2 B y c) K) J) (fun a j => P.deriv j (y a / y c))
      (fun I => ⟨_, Ideal.subset_span ⟨I, rfl⟩, rfl⟩) (Matrix.of fun i j => P.coordinates2 (E i) j)
      fun i => P.coord_mem_span_ratio_gradients hy c (E i)
    have e : z = algebraMap B (chart2 B y c) (P.minor E) := by
      apply Subtype.ext
      simp only [Algebra.linearMap_apply] at hzSpec
      simp only [SubalgebraClass.coe_algebraMap, P.rootSpec]
      exact hzSpec
    rw [← e]
    exact hz
  have h : Ideal.map (algebraMap B (chart2 B y c)) (Ideal.span (Set.range P.minor)) ≤ J := by
    rw [Ideal.map_span, Ideal.span_le]
    rintro _ ⟨_, ⟨E, rfl⟩, rfl⟩
    exact hmem E
  rwa [P.minorsSpanTop, Ideal.map_top, top_le_iff] at h

end ChartDerivationData

end ArithmeticCore.VarietyChartAndMorphismExistence
