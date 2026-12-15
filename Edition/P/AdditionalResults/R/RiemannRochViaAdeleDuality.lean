/- Reading edition
Computes dimensions of annihilators of divisor-bounded adeles plus constants, constructs a
differential with a divisor, and derives the Riemann–Roch formula and canonical degree.
-/

module
public import P.AdditionalResults.F.FunctionFieldGenusAndDivisorSpaces

@[expose] public section

open Module IntermediateField
open scoped WithZero NNReal
noncomputable section
namespace coordinateData.V

variable {k F : Type} [Field k] [IsAlgClosed k] [Field F] [Algebra k F] [hasGraphSizeBound k F]

variable (k F) in
def adeleSpace : Submodule F (Place2 k F → F) where
  carrier := {α | ∃ D, α ∈ boundedAdeleSpace D}
  zero_mem' := ⟨0, zero_mem _⟩
  add_mem' := fun ⟨D, a⟩ ⟨E, b⟩ => ⟨D ⊔ E, fun P => Valuation.map_add_le _
    ((a P).trans (WithZero.exp_le_exp.2 (le_sup_left (a := D) P)))
    ((b P).trans (WithZero.exp_le_exp.2 (le_sup_right (a := D) P)))⟩
  smul_mem' f α := fun ⟨D, a⟩ => by
    rcases eq_or_ne f 0 with rfl | h
    · exact ⟨0, by simp⟩
    · exact ⟨D - principalDivisorOfFunction k f, fun P => by
        simpa [P.v_eq_sum_V h, principal_divisor_apply, sub_eq_neg_add] using mul_le_mul_right (a P) (P.1 f)⟩

omit [IsAlgClosed k] [hasGraphSizeBound k F] in
theorem smul_mem_bounded_adeles_add {D E : Divisor3 k F} {f : F} {α} (hf : f ∈ combinedStageValue D) (h :
    α ∈ boundedAdeleSpace E) : f • α ∈ boundedAdeleSpace (D + E) :=
  fun P => by simpa using mul_le_mul' (hf P) (h P)

omit [IsAlgClosed k] [hasGraphSizeBound k F] in
theorem bounded_adeles_mono {D E : Divisor3 k F} (h : D ≤ E) : boundedAdeleSpace D ≤ boundedAdeleSpace E :=
  fun _ a P => (a P).trans (WithZero.exp_le_exp.2 (h P))

theorem constant_mem_adeles (f : F) : (fun _ => f) ∈ adeleSpace k F := by
  simpa [Pi.smul_def] using (adeleSpace k F).smul_mem f (x := fun _ => 1) ⟨0, fun P => by simp⟩

def boundedAdelesPlusConstants (D : Divisor3 k F) : Submodule k (adeleSpace k F) :=
  (boundedAdeleSpace D ⊔ LinearMap.range (LinearMap.pi fun _ => LinearMap.id)).comap
    ((adeleSpace k F).subtype.restrictScalars k)

theorem mem_bounded_adeles_plus_constants_iff {D : Divisor3 k F} {α : adeleSpace k F} : α ∈ boundedAdelesPlusConstants D ↔
    ∃ f : F, (α.1 - fun _ => f) ∈ boundedAdeleSpace D :=
  Submodule.mem_sup.trans ⟨fun ⟨_, a, _, ⟨f, b⟩, e⟩ => ⟨f, by
    rwa [show α.1 - (fun _ => f) = _ from sub_eq_of_eq_add (b ▸ e.symm)]⟩,
    fun ⟨f, h⟩ => ⟨_, h, _, ⟨f, rfl⟩, sub_add_cancel _ _⟩⟩

open Classical in
theorem add_place_span_and_dimension (D : Divisor3 k F) (P : Place2 k F) : ∃ e, boundedAdelesPlusConstants (D +
    point2 P) = boundedAdelesPlusConstants D ⊔ k ∙ e ∧
    divisorSpaceDimension (D + point2 P) = divisorSpaceDimension D + (if e ∈ boundedAdelesPlusConstants D then 1 else 0) := by
  classical
  have hValPow : P.1 (P.u ^ (-(D P + 1))) = WithZero.exp (D P + 1) := by
    rw [map_zpow₀, P.uniformizer_spec.1, ← WithZero.exp_zsmul]
    simp
  have he : Pi.single P (P.u ^ (-(D P + 1))) ∈ boundedAdeleSpace (D + point2 P) := fun Q => by
    rcases eq_or_ne Q P with rfl | c
    · simp only [Pi.single_eq_same, hValPow]
      simp
    · simp [c]
  have sp : ∀ α ∈ boundedAdeleSpace (D + point2 P), ∃ a : k, α - a • (Pi.single P (P.u ^ (-(D P + 1))) : Place2 k F →
      F) ∈ boundedAdeleSpace D :=
    fun α h => ⟨P.ev (α P / P.u ^ (-(D P + 1))), fun Q => by
      rcases eq_or_ne Q P with rfl | c
      · have n : Q.u ^ (-(D Q + 1)) ≠ 0 := zpow_ne_zero _ Q.uniformizer_spec.2.2
        have := Q.valuation_sub_ev_lt_one (f := α Q / Q.u ^ (-(D Q + 1))) (by
          rw [map_div₀, hValPow, div_le_one₀ WithZero.exp_pos]
          simpa using h Q)
        rw [div_sub' n, map_div₀, hValPow, div_lt_one₀ WithZero.exp_pos, WithZero.exp_add, mul_comm (_ ^ _),
          ← Algebra.smul_def] at this
        simpa using (WithZero.lt_mul_exp_iff_le (by simp)).1 this
      · simpa [c, c.symm] using h Q⟩
  have le : D ≤ D + point2 P := le_add_of_nonneg_right (by simp)
  refine ⟨⟨_, _, he⟩, le_antisymm (fun α h => ?_) (sup_le (Submodule.comap_mono
    (sup_le_sup_right (bounded_adeles_mono le) _)) ((Submodule.span_singleton_le_iff_mem _ _).2
      (mem_bounded_adeles_plus_constants_iff.2 ⟨0, by simpa [← Pi.zero_def] using he⟩))), ?_⟩
  · obtain ⟨f, hf⟩ := mem_bounded_adeles_plus_constants_iff.1 h
    obtain ⟨a, ha⟩ := sp _ hf
    rw [← sub_add_cancel α (a • ⟨_, _, he⟩)]
    exact Submodule.add_mem_sup (mem_bounded_adeles_plus_constants_iff.2 ⟨f, by rwa [sub_right_comm] at ha⟩)
      (Submodule.smul_mem _ _ (Submodule.mem_span_singleton_self _))
  have b := dim_bounds_sub_place (D + point2 P) P
  rw [add_sub_cancel_right] at b
  split_ifs with c
  · obtain ⟨f, hf⟩ := mem_bounded_adeles_plus_constants_iff.1 c
    refine b.2.antisymm (Submodule.finrank_lt_finrank_of_lt (lt_of_le_of_ne (divisor_space_mono le) fun e => ?_))
    have : (fun _ => f) ∈ boundedAdeleSpace D := e.ge (by simpa using sub_mem he (bounded_adeles_mono le hf) : (fun _ =>
        f) ∈ boundedAdeleSpace (D + point2 P))
    have := (by simpa using add_mem hf this : Pi.single P (P.u ^ (-(D P + 1))) ∈ boundedAdeleSpace D) P
    rw [Pi.single_eq_same, hValPow, WithZero.exp_le_exp] at this
    omega
  · refine (Submodule.finrank_mono fun f hf => ?_).antisymm b.1
    obtain ⟨a, ha⟩ := sp (fun _ => f) hf
    rcases eq_or_ne a 0 with rfl | a0
    · exact (by simpa using ha : (fun _ => f) ∈ boundedAdeleSpace D)
    · refine (c ((Submodule.smul_mem_iff _ a0).1 (mem_bounded_adeles_plus_constants_iff.2 ⟨f, ?_⟩))).elim
      simpa using neg_mem ha

theorem bounded_plus_constants_eq_top_of_rr {D : Divisor3 k F} (h : (divisorSpaceDimension D : ℤ) + genus2 k F =
    D.degree + 1) : boundedAdelesPlusConstants D = ⊤ := by
  have a : ∀ (l : Multiset (Place2 k F)), 0 ≤ (l.map point2).sum ∧ boundedAdelesPlusConstants (D + (l.map point2).sum) =
      boundedAdelesPlusConstants D := fun l => by
    induction l using Multiset.induction_on with
    | empty => simp
    | cons P l ih =>
      have p0 : (0 : Divisor3 k F) ≤ point2 P := by simp
      rw [Multiset.map_cons, Multiset.sum_cons, add_comm (point2 P), ← add_assoc]
      refine ⟨add_nonneg ih.1 p0, ?_⟩
      obtain ⟨e, e₁, e₂⟩ := add_place_span_and_dimension (D + (l.map point2).sum) P
      have b := riemann_roch_eq_of_le (le_add_of_nonneg_right ih.1) h
      have c := riemann_roch_eq_of_le ((le_add_of_nonneg_right ih.1).trans (le_add_of_nonneg_right p0)) h
      rw [map_add _ _ (point2 P), Finsupp.degree_single, e₂] at c
      split_ifs at c with m
      · rw [e₁, sup_eq_left.2 ((Submodule.span_singleton_le_iff_mem _ _).2 m), ih.2]
      · omega
  refine eq_top_iff.2 fun α _ => ?_
  obtain ⟨E, hE⟩ := α.2
  have n : 0 ≤ D ⊔ E - D := sub_nonneg.2 le_sup_left
  obtain ⟨y, hy⟩ := effective_eq_sum_single n (Int.toNat_of_nonneg (Finset.sum_nonneg fun P _ => n P)).symm
  rw [← (a (Finset.univ.val.map y)).2, Multiset.map_map]
  refine mem_bounded_adeles_plus_constants_iff.2 ⟨0, ?_⟩
  rw [show D + (Multiset.map (point2 ∘ y) Finset.univ.val).sum = D ⊔ E from
    (congrArg _ hy.symm).trans (add_sub_cancel _ _)]
  simpa [← Pi.zero_def] using bounded_adeles_mono le_sup_right hE

theorem finite_annihilator_and_dimension (D : Divisor3 k F) : FiniteDimensional k (boundedAdelesPlusConstants D).dualAnnihilator ∧
    (divisorSpaceDimension D : ℤ) + genus2 k F = D.degree + 1 + finrank k (boundedAdelesPlusConstants D).dualAnnihilator := by
  suffices h : FiniteDimensional k (adeleSpace k F ⧸ boundedAdelesPlusConstants D) ∧
      (divisorSpaceDimension D : ℤ) + genus2 k F = D.degree + 1 + finrank k (adeleSpace k F ⧸ boundedAdelesPlusConstants D) by
    have := h.1
    have e := (boundedAdelesPlusConstants D).dualQuotEquivDualAnnihilator
    exact ⟨e.finiteDimensional, by rw [← e.finrank_eq, Subspace.dual_finrank_eq, h.2]⟩
  obtain ⟨N, hN⟩ := genus_spec (k := k) (F := F)
  obtain ⟨P⟩ : Nonempty (Place2 k F) := inferInstance
  obtain ⟨n, hn⟩ : ∃ n : ℕ, N ≤ D.degree + n := ⟨(N - D.degree).toNat, by omega⟩
  induction n generalizing D with
  | zero =>
    have := hN D (by simpa using hn)
    rw [bounded_plus_constants_eq_top_of_rr this]
    exact ⟨inferInstance, by simp [this, finrank_zero_of_subsingleton]⟩
  | succ n ih =>
    obtain ⟨a, b⟩ := ih (D + point2 P) (by simp; omega)
    obtain ⟨e, e₁, e₂⟩ := add_place_span_and_dimension D P
    have q := Submodule.quotientQuotientEquivQuotientSup (boundedAdelesPlusConstants D) (k ∙ e)
    rw [e₁] at a b
    rw [Submodule.map_span, Set.image_singleton] at q
    have := q.symm.finiteDimensional
    have f := Module.Finite.of_submodule_quotient (k ∙ (boundedAdelesPlusConstants D).mkQ e)
    refine ⟨f, ?_⟩
    rw [← Submodule.finrank_quotient_add_finrank (k ∙ (boundedAdelesPlusConstants D).mkQ e), q.finrank_eq]
    rw [map_add, Finsupp.degree_single, e₂] at b
    split_ifs at b with m
    · rw [Submodule.mkQ_apply, (Submodule.Quotient.mk_eq_zero _).2 m, Submodule.span_zero_singleton,
        finrank_bot]
      omega
    · rw [Submodule.mkQ_apply, finrank_span_singleton (mt (Submodule.Quotient.mk_eq_zero _).1 m)]
      omega

def dualScalarAction (ω : Dual k (adeleSpace k F)) : F →ₗ[k] Dual k (adeleSpace k F) where
  toFun f := ω ∘ₗ DistribSMul.toLinearMap k _ f
  map_add' a b := by ext; simp [add_smul]
  map_smul' c a := by ext; simp

theorem dualScalarMap_apply (ω : Dual k (adeleSpace k F)) (f : F) (α) : dualScalarAction ω f α = ω (f • α) := rfl

theorem mem_adele_annihilator_iff {ω : Dual k (adeleSpace k F)} {D : Divisor3 k F} : ω ∈ (boundedAdelesPlusConstants D).dualAnnihilator ↔
    (∀ f, ω ⟨_, constant_mem_adeles f⟩ = 0) ∧ ∀ α : adeleSpace k F, α.1 ∈ boundedAdeleSpace D → ω α = 0 := by
  rw [Submodule.mem_dualAnnihilator]
  refine ⟨fun h => ⟨fun f => h _ (mem_bounded_adeles_plus_constants_iff.2 ⟨f, by simp⟩), fun α a =>
    h _ (mem_bounded_adeles_plus_constants_iff.2 ⟨0, by simpa [← Pi.zero_def] using a⟩)⟩, fun h α a => ?_⟩
  obtain ⟨f, hf⟩ := mem_bounded_adeles_plus_constants_iff.1 a
  simpa [h.1] using h.2 (α - ⟨_, constant_mem_adeles f⟩) hf

theorem dualScalarMap_mem_annihilator_sub {ω : Dual k (adeleSpace k F)} {D B : Divisor3 k F} (h :
    ω ∈ (boundedAdelesPlusConstants D).dualAnnihilator) {f : F}
    (hf : f ∈ combinedStageValue B) : dualScalarAction ω f ∈ (boundedAdelesPlusConstants (D - B)).dualAnnihilator :=
  mem_adele_annihilator_iff.2 ⟨fun g => (mem_adele_annihilator_iff.1 h).1 (f * g), fun α a => (mem_adele_annihilator_iff.1 h).2 _
    (by simpa using smul_mem_bounded_adeles_add hf a)⟩

theorem dualScalarMap_injective_of_ne_zero {ω : Dual k (adeleSpace k F)} (h : ω ≠ 0) : Function.Injective (dualScalarAction ω) :=
  (injective_iff_map_eq_zero _).2 fun f e => by_contra fun c => h (LinearMap.ext fun α => by
    simpa [dualScalarMap_apply, c] using LinearMap.congr_fun e (f⁻¹ • α))

theorem exists_scalar_of_mem_annihilator {ω ω' : Dual k (adeleSpace k F)} {D : Divisor3 k F} (h :
    ω ∈ (boundedAdelesPlusConstants D).dualAnnihilator)
    (h' : ω' ∈ (boundedAdelesPlusConstants D).dualAnnihilator) (h₀ : ω ≠ 0) : ∃ f, dualScalarAction ω f = ω' := by
  obtain ⟨P⟩ : Nonempty (Place2 k F) := inferInstance
  obtain ⟨n, hn⟩ : ∃ n : ℤ, n = |D.degree| + 3 * genus2 k F + 1 := ⟨_, rfl⟩
  let B := Finsupp.single P n
  let L := ((dualScalarAction ω ∘ₗ (combinedStageValue B).subtype).coprod (dualScalarAction ω' ∘ₗ
      (combinedStageValue B).subtype)).codRestrict
    (boundedAdelesPlusConstants (D - B)).dualAnnihilator fun x => add_mem (dualScalarMap_mem_annihilator_sub h x.1.2)
        (dualScalarMap_mem_annihilator_sub h' x.2.2)
  obtain ⟨_, a⟩ := finite_annihilator_and_dimension (D - B)
  have b := degree_add_one_le_dimension_add_genus B
  have d := le_abs_self D.degree
  have d' := neg_abs_le D.degree
  rw [divisorSpaceDimension, riemann_roch_eq_bot_of_degree_neg (by simp [B]; omega), finrank_bot] at a
  obtain ⟨x, x₁, x₂⟩ := (Submodule.ne_bot_iff _).1 (L.ker_ne_bot_of_finrank_lt (by
    rw [finrank_prod]
    simp [B, divisorSpaceDimension] at a b ⊢
    omega))
  replace x₁ : dualScalarAction ω x.1 + dualScalarAction ω' x.2 = 0 := congrArg Subtype.val x₁
  have hNeZero : x.2.1 ≠ 0 := fun z => x₂ (Prod.ext (Subtype.ext (dualScalarMap_injective_of_ne_zero h₀ (by simpa [z] using x₁)))
    (Subtype.ext z))
  refine ⟨-(x.1 / x.2), LinearMap.ext fun α => ?_⟩
  have := LinearMap.congr_fun x₁ (x.2.1⁻¹ • α)
  simp only [LinearMap.add_apply, dualScalarMap_apply, smul_inv_smul₀ hNeZero, smul_smul, LinearMap.zero_apply] at this
  rw [dualScalarMap_apply, neg_smul, map_neg, div_eq_mul_inv, neg_eq_of_add_eq_zero_right this]

theorem exists_differential_with_divisor : ∃ (ω : (Place2 k F → F) →ₗ[k] k) (W : Divisor3 k F), IsDifferentialWithDivisor ω W := by
  classical
  obtain ⟨P⟩ : Nonempty (Place2 k F) := inferInstance
  obtain ⟨_, a⟩ := finite_annihilator_and_dimension (Finsupp.single P (-2) : Divisor3 k F)
  rw [divisorSpaceDimension, riemann_roch_eq_bot_of_degree_neg (by simp), finrank_bot, Finsupp.degree_single] at a
  obtain ⟨ω, w₁, w₂⟩ := (Submodule.ne_bot_iff (boundedAdelesPlusConstants (Finsupp.single P (-2))).dualAnnihilator).1
    fun e => by
      rw [e, finrank_bot] at a
      omega
  obtain ⟨N, hN⟩ := genus_spec (k := k) (F := F)
  obtain ⟨_, ⟨W, hW, rfl⟩, hGreatest⟩ := Int.exists_greatest_of_bdd
    (P := fun n => ∃ D : Divisor3 k F, ω ∈ (boundedAdelesPlusConstants D).dualAnnihilator ∧ D.degree = n)
    ⟨N, by
      rintro _ ⟨D, h, rfl⟩
      by_contra c
      rw [bounded_plus_constants_eq_top_of_rr (hN D (by omega)), Submodule.dualAnnihilator_top] at h
      exact w₂ h⟩ ⟨_, _, w₁, rfl⟩
  obtain ⟨ω', e⟩ := LinearMap.exists_extend (p := (adeleSpace k F).restrictScalars k) ω
  have e' : ∀ α : adeleSpace k F, ω' α = ω α := LinearMap.congr_fun e
  refine ⟨ω', W, fun f => (e' ⟨_, constant_mem_adeles f⟩).trans ((mem_adele_annihilator_iff.1 hW).1 f), fun D => ⟨fun h => ?_,
    fun h α a => (e' ⟨α, _, a⟩).trans ((mem_adele_annihilator_iff.1 hW).2 _ (bounded_adeles_mono h a))⟩⟩
  refine le_sup_left.trans (divisor_eq_of_le_of_degree_ge le_sup_right (hGreatest _ ⟨_,
      mem_adele_annihilator_iff.2 ⟨(mem_adele_annihilator_iff.1 hW).1,
    fun α a => ?_⟩, rfl⟩)).ge
  have b : (fun Q => if W Q ≤ D Q then α.1 Q else 0) ∈ boundedAdeleSpace D := fun Q => by
    by_cases c : W Q ≤ D Q
    · simpa [c] using a Q
    · simp [c]
  have := (mem_adele_annihilator_iff.1 hW).2 (α - ⟨_, _, b⟩) fun Q => by
    by_cases c : W Q ≤ D Q
    · simp [c]
    · simpa [c, (not_le.1 c).le] using a Q
  rwa [map_sub, ← e' ⟨_, _, b⟩, h _ b, sub_zero] at this

theorem IsDifferentialWithDivisor.is_canonical_divisor {ω : (Place2 k F → F) →ₗ[k] k} {W : Divisor3 k F} (h :
    IsDifferentialWithDivisor ω W) : IsCanonicalDivisor W := fun D => by
  let ω' : Dual k (adeleSpace k F) := ω ∘ₗ (adeleSpace k F).subtype.restrictScalars k
  have m : ∀ E, ω' ∈ (boundedAdelesPlusConstants E).dualAnnihilator ↔ E ≤ W := fun E => mem_adele_annihilator_iff.trans
    ((and_iff_right h.const).trans (Iff.trans ⟨fun a α b => a ⟨α, _, b⟩ b, fun a α => a α⟩ (h.kill E)))
  obtain ⟨P⟩ : Nonempty (Place2 k F) := inferInstance
  have n : ω' ≠ 0 := fun z => by simpa using (m (W + point2 P)).1 (z ▸ zero_mem _) P
  rw [(finite_annihilator_and_dimension D).2, divisorSpaceDimension, (Submodule.equivMapOfInjective _
      (dualScalarMap_injective_of_ne_zero n) _).finrank_eq]
  refine congrArg (fun U : Submodule k _ => D.degree + 1 + (finrank k U : ℤ))
    (le_antisymm (fun η a => ?_) ?_)
  · obtain ⟨f, rfl⟩ := exists_scalar_of_mem_annihilator ((m _).2 inf_le_right) (Submodule.dualAnnihilator_anti
      (Submodule.comap_mono (sup_le_sup_right (bounded_adeles_mono (inf_le_left (a := D))) _)) a) n
    refine Submodule.mem_map_of_mem ?_
    rcases eq_or_ne f 0 with rfl | hfNeZero3
    · exact zero_mem _
    have := dualScalarMap_mem_annihilator_sub a ((mem_riemann_roch_iff_effective (D :=
        principalDivisorOfFunction k f) (inv_ne_zero hfNeZero3)).2 (by
      rw [← principal_divisor_mul (inv_ne_zero hfNeZero3) hfNeZero3, inv_mul_cancel₀ hfNeZero3,
          principal_divisor_eq_zero_iff.2 ⟨1, map_one _⟩]))
    rw [show dualScalarAction (dualScalarAction ω' f) f⁻¹ = ω' from LinearMap.ext fun α => by simp [dualScalarMap_apply,
        hfNeZero3], m] at this
    rw [mem_riemann_roch_iff_effective hfNeZero3, ← add_sub_assoc, sub_nonneg, add_comm]
    exact sub_le_iff_le_add.1 this
  · rintro _ ⟨f, hf, rfl⟩
    simpa using dualScalarMap_mem_annihilator_sub ((m W).2 le_rfl) hf

theorem IsCanonicalDivisor.indexWeight {W : Divisor3 k F} (h : IsCanonicalDivisor W) :
    W.degree = 2 * (genus2 k F : ℤ) - 2 ∧ divisorSpaceDimension W = genus2 k F := by
  have a := h 0
  have b := h W
  rw [sub_zero, riemann_roch_dim_zero, map_zero] at a
  rw [sub_self, riemann_roch_dim_zero] at b
  omega

end coordinateData.V

end
