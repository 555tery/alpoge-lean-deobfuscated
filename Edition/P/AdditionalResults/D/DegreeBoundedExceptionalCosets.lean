/- Reading edition
Strengthens the abelian height alternative by bounding the degrees of homogeneous
equations defining both the exceptional subgroup and its translate.
-/

import P.AdditionalResults.A.AckermannAbelianHeightAndCosetBounds
import P.Arithmetic.P.PolynomialCutOutDegreeBounds

namespace AbelianSetting2

open CategoryTheory AlgebraicGeometry MonObj NumberField Height Module MvPolynomial ArithmeticResults.LogCotangent2

def AbelianVariety2.importedCharts.IsCutOut2 {F : Ground2} {A : AbelianVariety2 F} {r : ℕ} (c : A.importedCharts (r + 1)) (e : ℕ)
    (S : Set (A.RationalPoint2 (algebraMap F Algebraic2))) : Prop :=
  ∃ (κ : Type) (τ : κ → MvPolynomial (Fin (r + 1)) Algebraic2), Homogeneous2 τ ∧ (∀ i, (τ i).totalDegree ≤ e) ∧
    ∀ y : Fin (r + 1) → Algebraic2, y ≠ 0 → ((∀ i, eval y (τ i) = 0) ↔ ∃ b ∈ S, c.RepresentsPoint b y)

def importedOffCutCosetsWith (a : ℕ → ℕ) (B : ℕ → ℕ → ℕ) (e : ℕ → ℕ) : Prop :=
  ∀ (g : ℕ) (F : Ground2) [NumberField F] (A : AbelianVariety2 F) (r : ℕ) (c : A.importedCharts (r + 1)) (X : Set A.X.left)
    (m n : ℕ) (σ : Fin m → MvPolynomial (Fin (r + 1)) F)
    (law : Fin n → Fin (r + 1) → MvPolynomial (Fin (r + 1) ⊕ Fin (r + 1)) F), Homogeneous2 σ →
    (∀ y : Fin (r + 1) → Algebraic2, y ≠ 0 →
      ((∀ i, aeval y (σ i) = 0) ↔ ∃ P, c.RepresentsPoint P y ∧ Set.range P.left ⊆ X)) → c.IsLawOn2 X law →
    m + n + r ≤ g → (∀ i, (σ i).totalDegree ≤ g) → (∀ j l, (law j l).totalDegree ≤ g) →
    ∀ (P : A.RationalPoint2 (algebraMap F Algebraic2)) (z : Fin (r + 1) → F), c.RepresentsPoint P (fun l => z l) → Set.range P.left ⊆ X →
      (∃ H : Subgroup (A.RationalPoint2 (algebraMap F Algebraic2)), Infinite H ∧ c.IsCutOut2 (e g) H ∧
        c.IsCutOut2 (e g) ((P * ·) '' H) ∧ ∀ b ∈ H, Set.range (P * b).left ⊆ X) ∨
        logHeight z ≤ a g * (∑ i, coeffHeight2 (σ i) + ∑ j, ∑ l, coeffHeight2 (law j l)) +
          B g (finrank ℚ F) * (1 + Real.log |(discr F : ℝ)|)

theorem projective_coordinates_of_charts {k κ L : Type} [Field k] [Field L] [Algebra k L] {r : ℕ}
    {ρ : κ → MvPolynomial (Fin (r + 1)) k} (T : ProjectiveGroupFunctor ρ) (all : ∀ j, T.degreeBound30 j) :
    ArithmeticCore.CutOutDegree.IsCoordinates2 fun (P : T.CoordinateFamily L) x => T.Has2 P x where
  ne_zero := fun ⟨j, hj, _⟩ h => hj (congrFun h j)
  smul := fun {P x t} ⟨j, hj, h⟩ ht => ⟨j, mul_ne_zero ht hj, by
    rwa [Pi.smul_apply, smul_eq_mul, smul_smul, mul_inv, mul_right_comm, inv_mul_cancel₀ ht, _root_.one_mul]⟩
  compatible3 := fun {P x y} ⟨j, _, h⟩ ⟨i, hi, h'⟩ => ⟨y i * (((y i)⁻¹ • y) j * (x j)⁻¹), by
    rw [mul_smul, mul_smul, ← T.compatible3 h' h, smul_smul, mul_inv_cancel₀ hi, one_smul]⟩
  ext := fun {P Q x} ⟨j, hj, h⟩ ⟨i, hi, h'⟩ => by
    have := T.smul (u := (x j)⁻¹ * x i) (all j) h' (by rw [Pi.smul_apply, smul_eq_mul]; field_simp)
    rw [smul_smul, mul_inv_cancel_right₀ hi] at this
    exact T.ext h this
  cover := fun P => by
    obtain ⟨j, x, h⟩ := T.cover P
    have one := (T.pointLift h).1
    exact ⟨x, j, by rw [one]; exact one_ne_zero, by rwa [one, inv_one, one_smul]⟩

theorem degree_bounded_coset_of_height_bound (projModel : ProjectiveGroupModel) {a : ℕ → ℕ} {B : ℕ → ℕ → ℕ} (h : importedOffCosetsWith a B) :
    importedOffCutCosetsWith a B fun g => (g + 2) ^ (2 * (g + 2) ^ 2) := by
  intro g F _ A r c V m n σ law hσ cut hDistEq size hDegX4 hDegLaw P z hz hP
  refine (h g F A r c V m n σ law hσ cut hDistEq size hDegX4 hDegLaw P z hz hP).imp_left fun ⟨H, inf, hH⟩ => ?_
  obtain ⟨n₀, ρ, T, e, -, all, has_transfer⟩ := projModel F A r c
  have t := projective_coordinates_of_charts (L := Algebraic2) T all
  have co : ArithmeticCore.CutOutDegree.IsCoordinates2 fun Q y => c.RepresentsPoint Q y :=
    { ne_zero := fun h => t.ne_zero ((has_transfer _ _).2 h)
      smul := fun h ht => (has_transfer _ _).1 (t.smul ((has_transfer _ _).2 h) ht)
      compatible3 := fun h h' => t.compatible3 ((has_transfer _ _).2 h) ((has_transfer _ _).2 h')
      ext := fun h h' => Additive.ofMul.injective (e.injective (t.ext ((has_transfer _ _).2 h) ((has_transfer _ _).2 h')))
      cover := fun Q => (t.cover _).imp fun _ h => (has_transfer Q _).1 h }
  have comm (Q R : A.RationalPoint2 (algebraMap F Algebraic2)) : Q * R = R * Q :=
    Additive.ofMul.injective (e.injective (by rw [ofMul_mul, ofMul_mul, map_add, map_add, add_comm]))
  have one {τ : Type} (p : MvPolynomial τ F) (hp : p.totalDegree ≤ g) (f : τ → MvPolynomial (Fin (r + 1)) Algebraic2)
      (hf : ∀ i, (f i).totalDegree ≤ 1) : (aeval f p).totalDegree ≤ g :=
    (ArithmeticCore.CutOutDegree.total_degree_aeval_le_mul3 p f hf).trans (by omega)
  obtain ⟨H', le, sub, sep, mem_of_ev_invariant⟩ := @ArithmeticCore.CutOutDegree.exists_subgroup_cut_out Algebraic2 (Fin (r + 1))
    (A.RationalPoint2 (algebraMap F Algebraic2)) _ _ (Fin m) (Fin n) {Q | Set.range Q.left ⊆ V}
    (fun i => aeval X (σ i)) g _ _ _ _ _ _
    { (inferInstance : Group (A.RationalPoint2 (algebraMap F Algebraic2))) with mul_comm := comm } co
    (fun i => one _ (hDegX4 i) _ fun l => (totalDegree_X l).le)
    (fun y hy => by
      simp only [ArithmeticCore.CutOutDegree.eval_aeval6, eval_X]
      exact (cut y hy).trans (exists_congr fun Q => and_comm))
    (fun w hw => by
      obtain ⟨x, hx⟩ := co.cover w
      refine ⟨fun j l => aeval (Sum.elim X fun i => C (x i)) (law j l), fun j l => one _ (hDegLaw j l) _ ?_,
        fun Q hQ y hy => ?_⟩
      · rintro (i | i) <;> simp
      · have : (fun i => eval y (Sum.elim X (fun i => C (x i)) i)) = Sum.elim y x := by
          funext i
          rcases i with i | i <;> simp
        simp only [ArithmeticCore.CutOutDegree.eval_aeval6, this]
        exact hDistEq Q w y x hQ hw hy hx)
    (fun w hw => by
      obtain ⟨x, hx⟩ := co.cover w
      refine ⟨fun j l => aeval (Sum.elim (fun i => C (x i)) X) (law j l), fun j l => one _ (hDegLaw j l) _ ?_,
        fun Q hQ y hy => ?_⟩
      · rintro (i | i) <;> simp
      · have : (fun i => eval y (Sum.elim (fun i => C (x i)) X i)) = Sum.elim x y := by
          funext i
          rcases i with i | i <;> simp
        simp only [ArithmeticCore.CutOutDegree.eval_aeval6, this]
        exact hDistEq w Q x y hw hQ hx hy)
    P H hH
  have bound := ArithmeticCore.CutOutDegree.eliminationDegree_mul_le (show r ≤ g by omega)
  rw [Fintype.card_fin] at sep mem_of_ev_invariant
  exact ⟨H', Infinite.of_injective _ (Subgroup.inclusion_injective le),
    sep.forms2 co ((Nat.le_mul_of_pos_right _ (Nat.succ_pos _)).trans bound),
    mem_of_ev_invariant.forms2 co ((Nat.mul_le_mul_left _ (Nat.le_add_right g 2)).trans bound), sub⟩

theorem importedCutOutInWeightTheorem : importedOffCutCosetsWith (fun g => ack 17 (g + 5)) (fun g d => ack 17 (g + d + 5))
    fun g => (g + 2) ^ (2 * (g + 2) ^ 2) :=
  degree_bounded_coset_of_height_bound projective_group_model_exists importedAckermannOffCosetsBound

end AbelianSetting2
