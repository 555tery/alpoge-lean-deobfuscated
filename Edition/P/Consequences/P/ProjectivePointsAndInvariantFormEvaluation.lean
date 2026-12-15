/- Reading edition
Proves that differential values are independent of normalized representatives, constructs
injective group maps under field extensions, and shows that translation preserves
specialization.
-/

module
public import P.Consequences.L.LogCotangentSystemsAndHeightConjectures

@[expose] public section

noncomputable section
namespace ArithmeticResults.LogCotangent2
open Module MvPolynomial
variable {k : Type} [Field k] {r : ℕ} {ι ι' : Type} {ρ : ι → MvPolynomial (Fin (r + 1)) k} {ω : importedLogForms ρ}
  {E K L L' L'' : Type} [Field E] [Field K] [Field L] [Field L'] [Field L''] [Algebra k E] [Algebra k K]
  [Algebra k L] [Algebra k L'] [Algebra k L'']

private theorem aeval_smul_of_homogeneous {R S σ : Type} [CommSemiring R] [CommSemiring S] [Algebra R S]
    [Fintype σ] {p : MvPolynomial σ R} {e : ℕ} (hp : p.IsHomogeneous e) (u : S) (x : σ → S) :
    aeval (u • x) p = u ^ e * aeval x p := by
  classical
  simp only [aeval_eq_eval₂Hom, coe_eval₂Hom, eval₂_eq', Finset.mul_sum]
  refine Finset.sum_congr rfl fun d hd => ?_
  have hdeg : ∑ i, d i = e := by
    have := hp (mem_support_iff.mp hd)
    simpa [Finsupp.weight_apply, Finsupp.sum_fintype] using this
  simp only [Pi.smul_apply, smul_eq_mul, mul_pow, Finset.prod_mul_distrib, Finset.prod_pow_eq_pow_sum, hdeg]
  ring

private theorem aeval_comp_algHom {σ R A B : Type} [CommSemiring R] [CommSemiring A] [CommSemiring B]
    [Algebra R A] [Algebra R B] (f : A →ₐ[R] B) (x : σ → A) (p : MvPolynomial σ R) :
    aeval (fun l => f (x l)) p = f (aeval x p) := by
  rw [← AlgHom.comp_apply, comp_aeval]

private theorem aeval_sum_elim_comp_algHom {A B : Type} [CommRing A] [CommRing B] [Algebra k A] [Algebra k B]
    (f : A →ₐ[k] B) (x y : Fin (r + 1) → A) (p : MvPolynomial (Fin (r + 1) ⊕ Fin (r + 1)) k) :
    aeval (Sum.elim (fun l => f (x l)) fun l => f (y l)) p = f (aeval (Sum.elim x y) p) := by
  have : (Sum.elim (fun l => f (x l)) fun l => f (y l)) = fun s => f (Sum.elim x y s) := by
    funext s; cases s <;> rfl
  rw [this, aeval_comp_algHom]

private theorem derivation_aeval_eq_sum_pderiv4 (D : Derivation k L L) (x : Fin (r + 1) → L) (p : MvPolynomial (Fin (r + 1)) k) :
    D (aeval x p) = ∑ l, D (x l) * aeval x (pderiv l p) := by
  classical
  induction p using MvPolynomial.induction_on with
  | C a => simp
  | add p q hp hq => simp only [map_add, hp, hq, mul_add, Finset.sum_add_distrib]
  | mul_X p i hp =>
    simp only [map_mul, aeval_X, Derivation.leibniz, smul_eq_mul, hp, Finset.mul_sum, pderiv_X,
      Pi.single_apply, map_add, mul_add, Finset.sum_add_distrib]
    simp [apply_ite, mul_comm, mul_left_comm]

private theorem tangent_of_derivation {x : Fin (r + 1) → L} (hx : x ≠ 0) (h : ∀ i, aeval x (ρ i) = 0)
    (D : Derivation k L L) : ArithmeticCore.Specialization16.IsTangentData ρ x (fun l => D (x l)) :=
  ⟨hx, fun i => ⟨h i, by rw [← derivation_aeval_eq_sum_pderiv4, h i, map_zero]⟩⟩

theorem exists_homogeneous_chart_extension {E : Type} [CommRing E] (q : MvPolynomial (Fin (r + 1)) E) (b : Fin (r + 1)) (N : ℕ)
    (hN : q.totalDegree ≤ N) : ∃ p : MvPolynomial (Fin (r + 1)) E, p.IsHomogeneous N ∧
      ∀ (R : Type) [CommRing R] [Algebra E R] (x : Fin (r + 1) → R), x b = 1 → aeval x p = aeval x q := by
  classical
  refine ⟨∑ j ∈ Finset.range (q.totalDegree + 1), X b ^ (N - j) * homogeneousComponent j q, ?_, ?_⟩
  · apply IsHomogeneous.sum
    intro j hj
    have hJMem : j ≤ N := le_trans (Nat.lt_succ_iff.mp (Finset.mem_range.mp hj)) hN
    have := ((isHomogeneous_X E b).pow (N - j)).mul (homogeneousComponent_isHomogeneous j q)
    rwa [one_mul, Nat.sub_add_cancel hJMem] at this
  · intro R _ _ x hx
    conv_rhs => rw [← sum_homogeneousComponent q]
    simp [map_sum, hx]

namespace importedLogForms

theorem RationalPoint2.has_rep (P : ω.RationalPoint2 L) : P.Has2 P.1.rep := ⟨P.1.rep_nonzero, P.1.mk_rep⟩
theorem RationalPoint2.Has2.ne_zero_of_ne_zero {P : ω.RationalPoint2 L} {x} (h : P.Has2 x) : x ≠ 0 := h.1
theorem RationalPoint2.Has2.smul {P : ω.RationalPoint2 L} {x} (h : P.Has2 x) {u : L} (hu : u ≠ 0) : P.Has2 (u • x) := by
  obtain ⟨hx, hP⟩ := h
  refine ⟨smul_ne_zero hu hx, ?_⟩
  rw [← hP]
  exact (Projectivization.mk_eq_mk_iff' L _ _ _ _).2 ⟨u, rfl⟩
theorem RationalPoint2.Has2.exists_finite_approx_smul {P : ω.RationalPoint2 L} {x y} (h : P.Has2 x) (h' : P.Has2 y) : ∃ u : L, u ≠ 0 ∧ y = u • x := by
  obtain ⟨hx, hP⟩ := h
  obtain ⟨hy, hQ⟩ := h'
  obtain ⟨a, ha⟩ := (Projectivization.mk_eq_mk_iff' L y x hy hx).1 (hQ.trans hP.symm)
  refine ⟨a, ?_, ha.symm⟩
  rintro rfl
  exact hy (by rw [← ha, zero_smul])
theorem RationalPoint2.Has2.ext {P Q : ω.RationalPoint2 L} {x} (h : P.Has2 x) (h' : Q.Has2 x) : P = Q :=
  Subtype.ext (h.2.symm.trans h'.2)
theorem RationalPoint2.Has2.has_open_chart {P : ω.RationalPoint2 L} {x} (h : P.Has2 x) : Interior2 ω.Λ x := by
  obtain ⟨u, hu, hx⟩ := RationalPoint2.Has2.exists_finite_approx_smul (RationalPoint2.has_rep P) h
  obtain ⟨o, ho, h0⟩ := P.2.2
  exact ⟨o, ho, by rw [hx, Pi.smul_apply, smul_eq_mul]; exact mul_ne_zero hu h0⟩
omit [Algebra k E] in
private theorem aeval_rep_eq_zero_iff [Algebra E L] {P : ω.RationalPoint2 L} {x} (h : P.Has2 x)
    {q : MvPolynomial (Fin (r + 1)) E} {e : ℕ} (hq : q.IsHomogeneous e) :
    aeval P.1.rep q = 0 ↔ aeval x q = 0 := by
  obtain ⟨u, hu, hx⟩ := RationalPoint2.Has2.exists_finite_approx_smul h (RationalPoint2.has_rep P)
  rw [hx, aeval_smul_of_homogeneous hq, mul_eq_zero, or_iff_right (pow_ne_zero _ hu)]

theorem RationalPoint2.Has2.satisfies_equations (hρ : Homogeneous2 ρ) {P : ω.RationalPoint2 L} {x} (h : P.Has2 x) (i : ι) :
    aeval x (ρ i) = 0 := by
  obtain ⟨e, he⟩ := hρ i
  exact (aeval_rep_eq_zero_iff h he).1 (P.2.1 i)
theorem RationalPoint2.exists_point_of_equations (hρ : Homogeneous2 ρ) {x : Fin (r + 1) → L} (h : ∀ i, aeval x (ρ i) = 0)
    (hx : Interior2 ω.Λ x) : ∃ P : ω.RationalPoint2 L, P.Has2 x := by
  have hx0 : x ≠ 0 := by
    obtain ⟨o, -, ho⟩ := hx
    exact fun h0 => ho (by simp [h0])
  obtain ⟨a, ha⟩ := (Projectivization.mk_eq_mk_iff' L (Projectivization.mk L x hx0).rep x
    (Projectivization.mk L x hx0).rep_nonzero hx0).1 (Projectivization.mk L x hx0).mk_rep
  have ha0 : a ≠ 0 := by
    rintro rfl
    exact (Projectivization.mk L x hx0).rep_nonzero (by rw [← ha, zero_smul])
  refine ⟨⟨Projectivization.mk L x hx0, fun i => ?_, ?_⟩, hx0, rfl⟩
  · obtain ⟨e, he⟩ := hρ i
    rw [← ha, aeval_smul_of_homogeneous he, h i, mul_zero]
  · obtain ⟨o, ho, h0⟩ := hx
    exact ⟨o, ho, by rw [← ha, Pi.smul_apply, smul_eq_mul]; exact mul_ne_zero ha0 h0⟩
theorem RationalPoint2.exists_normalized_rep (hρ : Homogeneous2 ρ) (P : ω.RationalPoint2 L) : ∃ o x, ω.InChart2 o x ∧ P.Has2 x := by
  obtain ⟨o, ho, h0⟩ := P.2.2
  have h := RationalPoint2.Has2.smul (RationalPoint2.has_rep P) (inv_ne_zero h0)
  exact ⟨o, _, ⟨ho, by simp [h0], RationalPoint2.Has2.satisfies_equations hρ h⟩, h⟩
omit [Algebra k E] in
theorem RationalPoint2.Has2.isOn_iff_of_chart_coordinates [Algebra E L] {σ : ι' → MvPolynomial (Fin (r + 1)) E} (hσ : Homogeneous2 σ)
    {P : ω.RationalPoint2 L} {x} (h : P.Has2 x) : P.On2 σ ↔ ∀ i, aeval x (σ i) = 0 :=
  forall_congr' fun i => aeval_rep_eq_zero_iff h (hσ i).choose_spec

private theorem value_eq_chart_form_of_smul (hρ : Homogeneous2 ρ) {o} {x y : Fin (r + 1) → L} (ho : ω.InChart2 o x)
    {u : L} (hu : u ≠ 0) (hy : y = u • x) {b} (hb : y b ≠ 0) (a : Fin ω.g) (D : Derivation k L L) :
    ω.value2 a o x D = logValue2 ω.M (ω.c a b) (ω.Λ b) b y (fun l => D (y l)) := by
  subst hy
  have hx0 : x ≠ 0 := by
    rintro rfl
    have := ho.2.1
    simp at this
  have hy : ∀ i, aeval (u • x) (ρ i) = 0 := fun i => by
    obtain ⟨e, he⟩ := hρ i
    rw [aeval_smul_of_homogeneous he, ho.2.2 i, mul_zero]
  have hyI : Interior2 ω.Λ (u • x) := ⟨o, ho.1, by simp [ho.2.1, hu]⟩
  have hyo : (u • x) o ≠ 0 := by simp [ho.2.1, hu]
  rw [ω.glue L (u • x) _ (tangent_of_derivation (smul_ne_zero hu hx0) hy D) hyI a b o hb hyo]
  have hMemRadical := ω.linearRelation2 L x ho.2.2 ⟨o, ho.1, by simp [ho.2.1]⟩ a o (by simp [ho.2.1])
  have hc : ∀ l, aeval (u • x) (ω.c a o l) = u ^ ω.M * aeval x (ω.c a o l) := fun l =>
    aeval_smul_of_homogeneous (ω.homogeneous a o l) u x
  simp only [logValue2, ho.1, Finset.notMem_empty, ite_false, mul_one, ho.2.1, one_pow, div_one] at hMemRadical
  simp only [logValue2, importedLogForms.value2, ho.1, Finset.notMem_empty, ite_false, mul_one, hc, Pi.smul_apply, smul_eq_mul,
    Derivation.leibniz, ho.2.1]
  rw [eq_div_iff (pow_ne_zero _ hu)]
  have key : ∀ l, u ^ ω.M * aeval x (ω.c a o l) * (u * D (x l) + x l * D u) =
      u ^ (ω.M + 1) * (aeval x (ω.c a o l) * D (x l)) + u ^ ω.M * D u * (aeval x (ω.c a o l) * x l) :=
    fun l => by ring
  simp only [key, Finset.sum_add_distrib, ← Finset.mul_sum, hMemRadical, mul_zero, add_zero]
  ring

theorem value_eq_of_normalized_reps (hρ : Homogeneous2 ρ) {P : ω.RationalPoint2 L} {x y o o'} (hx : P.Has2 x) (hy : P.Has2 y)
    (ho : ω.InChart2 o x) (ho' : ω.InChart2 o' y) (a : Fin ω.g) (D : Derivation k L L) :
    ω.value2 a o x D = ω.value2 a o' y D := by
  obtain ⟨u, hu, hyx⟩ := RationalPoint2.Has2.exists_finite_approx_smul hx hy
  rw [value_eq_chart_form_of_smul hρ ho hu hyx (by rw [ho'.2.1]; exact one_ne_zero)]
  simp [logValue2, importedLogForms.value2, ho'.1, ho'.2.1]

theorem value_eq_sum_chart_derivatives (hρ : Homogeneous2 ρ) {o} {x : Fin (r + 1) → L} (ho : ω.InChart2 o x) {b} (hb : x b ≠ 0)
    (a : Fin ω.g) (D : Derivation k L L) : ω.value2 a o x D =
      ∑ l, aeval (fun j => x j / x b) (ω.c a b l) *
        (if l ∈ ω.Λ b then D (x l / x b) / (x l / x b) else D (x l / x b)) := by
  rw [value_eq_chart_form_of_smul hρ ho (inv_ne_zero hb) (y := fun j => x j / x b) (b := b)
    (funext fun j => by simp [div_eq_inv_mul]) (by simp [hb])]
  simp only [logValue2, div_self hb, one_pow, div_one]
  refine Finset.sum_congr rfl fun l _ => ?_
  split_ifs <;> ring

def RationalPoint2.Specialises2 (E : Type) [Field E] [Algebra E K] [Algebra E L] (P : ω.RationalPoint2 K) (p : ω.RationalPoint2 L) : Prop :=
  ∀ (q : MvPolynomial (Fin (r + 1)) E) (e : ℕ), q.IsHomogeneous e → aeval P.1.rep q = 0 → aeval p.1.rep q = 0

omit [Algebra k E] in
theorem RationalPoint2.specialises_iff_normalized_aeval [Algebra E K] [Algebra E L] {P : ω.RationalPoint2 K} {p : ω.RationalPoint2 L} {ξ x b} (hP : P.Has2 ξ)
    (hp : p.Has2 x) (hξ : ξ b = 1) (hx : x b = 1) :
    P.Specialises2 E p ↔ ∀ q : MvPolynomial (Fin (r + 1)) E, aeval ξ q = 0 → aeval x q = 0 := by
  constructor
  · intro h q hq
    obtain ⟨q', hq', hRealization⟩ := exists_homogeneous_chart_extension q b _ le_rfl
    rw [← hRealization L x hx]
    refine (aeval_rep_eq_zero_iff hp hq').1 (h q' _ hq' ((aeval_rep_eq_zero_iff hP hq').2 ?_))
    rw [hRealization K ξ hξ, hq]
  · intro h q e hq h0
    exact (aeval_rep_eq_zero_iff hp hq).2 (h q ((aeval_rep_eq_zero_iff hP hq).1 h0))

omit [Algebra k E] in
theorem RationalPoint2.Specialises2.ne_zero_of_ne_zero [Algebra E K] [Algebra E L] {P : ω.RationalPoint2 K} {p : ω.RationalPoint2 L} {ξ x b}
    (h : P.Specialises2 E p) (hP : P.Has2 ξ) (hp : p.Has2 x) (hx : x b ≠ 0) : ξ b ≠ 0 := by
  intro hξ
  have := (aeval_rep_eq_zero_iff hp (isHomogeneous_X E b)).1
    (h (X b) 1 (isHomogeneous_X E b) ((aeval_rep_eq_zero_iff hP (isHomogeneous_X E b)).2 (by simp [hξ])))
  exact hx (by simpa using this)

theorem RationalPoint2.exists_point_of_map_coords (hρ : Homogeneous2 ρ) (f : L →ₐ[k] L') {P : ω.RationalPoint2 L} {x} (h : P.Has2 x) :
    ∃ Q : ω.RationalPoint2 L', Q.Has2 fun l => f (x l) := by
  refine RationalPoint2.exists_point_of_equations hρ (fun i => ?_) ?_
  · rw [aeval_comp_algHom, RationalPoint2.Has2.satisfies_equations hρ h i, map_zero]
  · obtain ⟨o, ho, h0⟩ := RationalPoint2.Has2.has_open_chart h
    exact ⟨o, ho, (map_ne_zero f).2 h0⟩

def RationalPoint2.chart2 (hρ : Homogeneous2 ρ) (P : ω.RationalPoint2 L) : Fin (r + 1) :=
  Classical.choose (RationalPoint2.exists_normalized_rep hρ P)

def RationalPoint2.normalizedRep (hρ : Homogeneous2 ρ) (P : ω.RationalPoint2 L) :
    Fin (r + 1) → L :=
  Classical.choose (Classical.choose_spec (RationalPoint2.exists_normalized_rep hρ P))

theorem RationalPoint2.normalized_rep_spec (hρ : Homogeneous2 ρ) (P : ω.RationalPoint2 L) :
    ω.InChart2 (P.chart2 hρ) (P.normalizedRep hρ) ∧ P.Has2 (P.normalizedRep hρ) :=
  Classical.choose_spec (Classical.choose_spec (RationalPoint2.exists_normalized_rep hρ P))

namespace importedGroupLaw
variable (G : ω.importedGroupLaw) (hρ : Homogeneous2 ρ)

def mapPoint (hρ : Homogeneous2 ρ) (f : L →ₐ[k] L') (P : G.RationalPoint2 L) : G.RationalPoint2 L' :=
  Classical.choose (RationalPoint2.exists_point_of_map_coords hρ f (RationalPoint2.has_rep P))

theorem map_point_has_coords (hρ : Homogeneous2 ρ) (f : L →ₐ[k] L') {P : G.RationalPoint2 L} {x} (h : P.Has2 x) :
    (mapPoint G hρ f P).Has2 fun l => f (x l) := by
  obtain ⟨u, hu, rfl⟩ := RationalPoint2.Has2.exists_finite_approx_smul (RationalPoint2.has_rep P) h
  have := RationalPoint2.Has2.smul (Classical.choose_spec (RationalPoint2.exists_point_of_map_coords hρ f (RationalPoint2.has_rep P)))
    ((map_ne_zero f).2 hu)
  have hFunEq11 : (fun l => f ((u • P.1.rep) l)) = f u • fun l => f (P.1.rep l) := by
    funext l
    simp
  rw [hFunEq11]
  exact this

theorem map_point_sub (hρ : Homogeneous2 ρ) (f : L →ₐ[k] L') (P Q : G.RationalPoint2 L) :
    mapPoint G hρ f (P - Q) = mapPoint G hρ f P - mapPoint G hρ f Q := by
  obtain ⟨j, l, hjl⟩ := G.complete L P Q _ _ (RationalPoint2.has_rep P) (RationalPoint2.has_rep Q)
  have h1 := map_point_has_coords G hρ f (G.sound L P Q _ _ (RationalPoint2.has_rep P) (RationalPoint2.has_rep Q) j l hjl)
  have hNonzero : aeval (Sum.elim (fun l => f (P.1.rep l)) fun l => f (Q.1.rep l)) (G.law j l) ≠ 0 := by
    rw [aeval_sum_elim_comp_algHom]
    exact (map_ne_zero f).2 hjl
  have h2 := G.sound L' (mapPoint G hρ f P) (mapPoint G hρ f Q) _ _ (map_point_has_coords G hρ f (RationalPoint2.has_rep P))
    (map_point_has_coords G hρ f (RationalPoint2.has_rep Q)) j l hNonzero
  simp only [aeval_sum_elim_comp_algHom] at h2
  exact RationalPoint2.Has2.ext h1 h2


def map (hρ : Homogeneous2 ρ) (f : L →ₐ[k] L') : G.RationalPoint2 L →+ G.RationalPoint2 L' :=
  AddMonoidHom.ofMapSub (G.mapPoint hρ f) (G.map_point_sub hρ f)
theorem map_has_coords (f : L →ₐ[k] L') {P : G.RationalPoint2 L} {x} (h : P.Has2 x) : (G.map hρ f P).Has2 fun l => f (x l) :=
  map_point_has_coords G hρ f h
theorem map_map2 (f : L →ₐ[k] L') (f' : L' →ₐ[k] L'') (P : G.RationalPoint2 L) :
    G.map hρ f' (G.map hρ f P) = G.map hρ (f'.comp f) P :=
  RationalPoint2.Has2.ext (map_has_coords G hρ f' (map_has_coords G hρ f (RationalPoint2.has_rep P))) (map_has_coords G hρ (f'.comp f) (RationalPoint2.has_rep P))
theorem map_injective3 (f : L →ₐ[k] L') : Function.Injective (G.map hρ f) := by
  intro P Q hPQ
  have hinj : Function.Injective f := f.toRingHom.injective
  have h1 := map_has_coords G hρ f (RationalPoint2.has_rep P)
  have h2 := map_has_coords G hρ f (RationalPoint2.has_rep Q)
  rw [hPQ] at h1
  obtain ⟨u, hu, hu'⟩ := RationalPoint2.Has2.exists_finite_approx_smul h2 h1
  obtain ⟨o, -, ho⟩ := RationalPoint2.Has2.has_open_chart (RationalPoint2.has_rep Q)
  have hfo : f (Q.1.rep o) ≠ 0 := (map_ne_zero f).2 ho
  have hc : P.1.rep = (P.1.rep o / Q.1.rep o) • Q.1.rep := funext fun l => by
    rw [Pi.smul_apply, smul_eq_mul]
    apply hinj
    have e1 := congrFun hu' l
    have e2 := congrFun hu' o
    simp only [Pi.smul_apply, smul_eq_mul] at e1 e2
    rw [map_mul, map_div₀, e1, e2, mul_div_cancel_right₀ _ hfo]
  have hc0 : P.1.rep o / Q.1.rep o ≠ 0 := fun h0 => P.1.rep_nonzero (by rw [hc, h0, zero_smul])
  exact RationalPoint2.Has2.ext (by rw [← hc]; exact RationalPoint2.has_rep P) (RationalPoint2.Has2.smul (RationalPoint2.has_rep Q) hc0)
theorem mem_range_map_iff_coords_mem (f : L →ₐ[k] L') {P : G.RationalPoint2 L'} {x b} (h : P.Has2 x) (hb : x b = 1) :
    P ∈ (G.map hρ f).range ↔ ∀ l, x l ∈ f.range := by
  have hinj : Function.Injective f := f.toRingHom.injective
  constructor
  · rintro ⟨Q, rfl⟩ l
    obtain ⟨u, hu, hx⟩ := RationalPoint2.Has2.exists_finite_approx_smul (map_has_coords G hρ f (RationalPoint2.has_rep Q)) h
    have e1 := congrFun hx l
    have e2 := congrFun hx b
    simp only [Pi.smul_apply, smul_eq_mul, hb] at e1 e2
    have hfb : f (Q.1.rep b) ≠ 0 := fun h0 => by
      rw [h0, mul_zero] at e2
      exact one_ne_zero e2
    refine ⟨Q.1.rep l / Q.1.rep b, ?_⟩
    change f (Q.1.rep l / Q.1.rep b) = x l
    rw [map_div₀, e1, div_eq_iff hfb]
    linear_combination (f (Q.1.rep l)) * e2
  · intro hr
    choose w hw using hr
    have hxw : (fun l => f (w l)) = x := funext hw
    obtain ⟨Q, hQ⟩ := RationalPoint2.exists_point_of_equations (ω := ω) hρ (x := w)
      (fun i => hinj (by rw [← aeval_comp_algHom, hxw, RationalPoint2.Has2.satisfies_equations hρ h i, map_zero]))
      (by
        obtain ⟨o, ho, h0⟩ := RationalPoint2.Has2.has_open_chart h
        exact ⟨o, ho, fun h1 => h0 (by rw [← hw o, h1, map_zero])⟩)
    exact ⟨Q, RationalPoint2.Has2.ext (map_has_coords G hρ f hQ) (by rw [hxw]; exact h)⟩

def tripleForm (hρ : Homogeneous2 ρ) (a : Fin ω.g) (D : Derivation k L L) : G.RationalPoint2 L →+ L :=
  AddMonoidHom.ofMapSub (fun P => ω.value2 a (P.chart2 hρ) (P.normalizedRep hρ) D) fun P Q =>
    G.invariant L P Q _ _ _ _ _ _ (P.normalized_rep_spec hρ).2 (Q.normalized_rep_spec hρ).2
      ((P - Q).normalized_rep_spec hρ).2 (P.normalized_rep_spec hρ).1 (Q.normalized_rep_spec hρ).1
      ((P - Q).normalized_rep_spec hρ).1 a D
theorem sum_term_eq_triple_form (a : Fin ω.g) (D : Derivation k L L) {P : G.RationalPoint2 L} {o x} (h : P.Has2 x) (ho : ω.InChart2 o x) :
    G.tripleForm hρ a D P = ω.value2 a o x D :=
  value_eq_of_normalized_reps hρ (P.normalized_rep_spec hρ).2 h (P.normalized_rep_spec hρ).1 ho a D
theorem invariant_form_map (f : L →ₐ[k] L') (a : Fin ω.g) (D : Derivation k L L) (D' : Derivation k L' L')
    (h : ∀ t, D' (f t) = f (D t)) (P : G.RationalPoint2 L) : G.tripleForm hρ a D' (G.map hρ f P) = f (G.tripleForm hρ a D P) := by
  obtain ⟨o, x, ho, hx⟩ := RationalPoint2.exists_normalized_rep hρ P
  have hfo : ω.InChart2 o fun l => f (x l) :=
    ⟨ho.1, show f (x o) = 1 by rw [ho.2.1, map_one], fun i => by rw [aeval_comp_algHom, ho.2.2 i, map_zero]⟩
  rw [sum_term_eq_triple_form G hρ a D' (map_has_coords G hρ f hx) hfo, sum_term_eq_triple_form G hρ a D hx ho]
  simp only [importedLogForms.value2, h, aeval_comp_algHom, map_sum, map_mul]

theorem exists_common_sub_coords {A : Type} [CommRing A] [Algebra k A] (i : A →ₐ[k] K) (hi : Function.Injective i)
    (φ : A →ₐ[k] L) {P Q : G.RationalPoint2 K} {p q : G.RationalPoint2 L} (x y : Fin (r + 1) → A) (hP : P.Has2 fun l => i (x l))
    (hQ : Q.Has2 fun l => i (y l)) (hp : p.Has2 fun l => φ (x l)) (hq : q.Has2 fun l => φ (y l)) :
    ∃ z : Fin (r + 1) → A, (P - Q).Has2 (fun l => i (z l)) ∧ (p - q).Has2 fun l => φ (z l) := by
  obtain ⟨j, l, hjl⟩ := G.complete L p q _ _ hp hq
  refine ⟨fun l => aeval (Sum.elim x y) (G.law j l), ?_, ?_⟩
  · have hNonzero : aeval (Sum.elim (fun l => i (x l)) fun l => i (y l)) (G.law j l) ≠ 0 := by
      rw [aeval_sum_elim_comp_algHom]
      intro h0
      apply hjl
      rw [aeval_sum_elim_comp_algHom, (map_eq_zero_iff i hi).1 h0, map_zero]
    have := G.sound K P Q _ _ hP hQ j l hNonzero
    simp only [aeval_sum_elim_comp_algHom] at this
    exact this
  · have := G.sound L p q _ _ hp hq j l hjl
    simp only [aeval_sum_elim_comp_algHom] at this
    exact this

private theorem aeval_substitute_right_constants {T : Type} [CommRing T] [Algebra k T] [Algebra E T] [IsScalarTower k E T]
    (t : Fin (r + 1) → T) (c : Fin (r + 1) → E) (p : MvPolynomial (Fin (r + 1) ⊕ Fin (r + 1)) k) :
    aeval t (aeval (Sum.elim X fun m => C (c m)) p : MvPolynomial (Fin (r + 1)) E) =
      aeval (Sum.elim t fun m => IsScalarTower.toAlgHom k E T (c m)) p := by
  have := aeval_comp_algHom ((aeval t).restrictScalars k : MvPolynomial (Fin (r + 1)) E →ₐ[k] T)
    (Sum.elim X fun m => C (c m)) p
  have hFunEq11 : (fun l => ((aeval t).restrictScalars k : MvPolynomial (Fin (r + 1)) E →ₐ[k] T)
      (Sum.elim X (fun m => C (c m)) l)) = Sum.elim t fun m => IsScalarTower.toAlgHom k E T (c m) := by
    funext s
    cases s <;> simp
  rw [hFunEq11, AlgHom.restrictScalars_apply] at this
  exact this.symm

theorem specialises_sub_constant [Algebra E K] [Algebra E L] [IsScalarTower k E K] [IsScalarTower k E L] {P : G.RationalPoint2 K}
    {p : G.RationalPoint2 L} (h : P.Specialises2 E p) (c : G.RationalPoint2 E) :
    (P - G.map hρ (IsScalarTower.toAlgHom k E K) c).Specialises2 E (p - G.map hρ (IsScalarTower.toAlgHom k E L) c) := by
  have hCastC := map_has_coords G hρ (IsScalarTower.toAlgHom k E K) (RationalPoint2.has_rep c)
  have hcLarge := map_has_coords G hρ (IsScalarTower.toAlgHom k E L) (RationalPoint2.has_rep c)
  obtain ⟨b, x, ⟨-, hxb, -⟩, hpx⟩ := RationalPoint2.exists_normalized_rep hρ p
  have hPb : P.1.rep b ≠ 0 :=
    RationalPoint2.Specialises2.ne_zero_of_ne_zero h (RationalPoint2.has_rep P) hpx (by rw [hxb]; exact one_ne_zero)
  have hHas : P.Has2 ((P.1.rep b)⁻¹ • P.1.rep) := RationalPoint2.Has2.smul (RationalPoint2.has_rep P) (inv_ne_zero hPb)
  have hS := (RationalPoint2.specialises_iff_normalized_aeval hHas hpx (by simp [hPb]) hxb).1 h
  obtain ⟨j, relativeMass, hjl⟩ := G.complete L p _ _ _ hpx hcLarge
  have hNonzero : aeval (Sum.elim ((P.1.rep b)⁻¹ • P.1.rep)
      fun m => IsScalarTower.toAlgHom k E K (c.1.rep m)) (G.law j relativeMass) ≠ 0 := by
    rw [← aeval_substitute_right_constants]
    intro h0
    exact hjl (by rw [← aeval_substitute_right_constants]; exact hS _ h0)
  have hPz := G.sound K P _ _ _ hHas hCastC j relativeMass hNonzero
  have hpz := G.sound L p _ _ _ hpx hcLarge j relativeMass hjl
  intro q e hq h0
  have hAtZero := (aeval_rep_eq_zero_iff hPz hq).1 h0
  refine (aeval_rep_eq_zero_iff hpz hq).2 ?_
  have := hS (bind₁ (fun l => (aeval (Sum.elim X fun m => C (c.1.rep m)) (G.law j l) :
    MvPolynomial (Fin (r + 1)) E)) q) (by rw [aeval_bind₁]; simpa only [aeval_substitute_right_constants] using hAtZero)
  rw [aeval_bind₁] at this
  simpa only [aeval_substitute_right_constants] using this

end importedGroupLaw
end importedLogForms
end ArithmeticResults.LogCotangent2
