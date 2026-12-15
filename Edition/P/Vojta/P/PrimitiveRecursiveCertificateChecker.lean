/- Reading edition
Builds primitive recursive list and polynomial operations, then combines them to establish
primitive recursiveness of the encoded certificate checker.
-/

module

public import P.Vojta.E.EncodedPolynomialAndAtlasCertificates

@[expose] public section

namespace ArithmeticCore.V.SchemeSetting2

open Primrec

variable {α β γ σ : Type} [Primcodable α] [Primcodable β] [Primcodable γ] [Primcodable σ]

private lemma primrec_list_all {f : α → List β} {g : α → β → Bool} (hf : Primrec f) (hg : Primrec₂ g) :
    Primrec fun a => (f a).all (g a) :=
  (list_foldr (h := fun a p => g a p.1 && p.2) hf (const true)
    (Primrec.and.comp (hg.comp fst (fst.comp snd)) (snd.comp snd)).to₂).of_eq fun a => by
      induction f a <;> simp [*]

private lemma primrec_list_any {f : α → List β} {g : α → β → Bool} (hf : Primrec f) (hg : Primrec₂ g) :
    Primrec fun a => (f a).any (g a) :=
  (list_foldr (h := fun a p => g a p.1 || p.2) hf (const false)
    (Primrec.or.comp (hg.comp fst (fst.comp snd)) (snd.comp snd)).to₂).of_eq fun a => by
      induction f a <;> simp [*]

private lemma primrec_list_countP {f : α → List β} {g : α → β → Bool} (hf : Primrec f)
    (hg : Primrec₂ g) : Primrec fun a => (f a).countP (g a) :=
  (list_foldr (h := fun a p => bif g a p.1 then p.2 + 1 else p.2) hf (const 0)
    (Primrec.cond (hg.comp fst (fst.comp snd)) (succ.comp (snd.comp snd))
      (snd.comp snd)).to₂).of_eq fun a => by
      induction f a with
      | nil => simp
      | cons b l ih => cases h : g a b <;> simp [h, ← ih]

private lemma primrec_list_filter {f : α → List β} {g : α → β → Bool} (hf : Primrec f)
    (hg : Primrec₂ g) : Primrec fun a => (f a).filter (g a) :=
  (list_foldr (h := fun a p => bif g a p.1 then p.1 :: p.2 else p.2) hf (const [])
    (Primrec.cond (hg.comp fst (fst.comp snd)) (list_cons.comp (fst.comp snd) (snd.comp snd))
      (snd.comp snd)).to₂).of_eq fun a => by
      induction f a with
      | nil => simp
      | cons b l ih => cases h : g a b <;> simp [h, ← ih]

private lemma primrec_beq [BEq β] [LawfulBEq β] : Primrec₂ fun a b : β => a == b := by
  classical
  exact (Primrec.eq.decide (α := β)).of_eq fun a b => by
    cases h : (a == b) <;> simp_all

private lemma primrec_list_count [BEq β] [LawfulBEq β] :
    Primrec₂ fun (l : List β) b => l.count b :=
  by
  have h : Primrec fun p : List β × β => p.1.countP fun x => x == p.2 :=
    primrec_list_countP fst ((primrec_beq (β := β)).comp₂ Primrec₂.right (snd.comp₂ Primrec₂.left))
  exact Primrec₂.mk (h.of_eq fun p => List.count_eq_countP.symm)

private lemma primrec_list_contains [BEq β] [LawfulBEq β] :
    Primrec₂ fun (l : List β) b => l.contains b :=
  by
  have h : Primrec fun p : List β × β => p.1.any fun x => p.2 == x :=
    primrec_list_any fst ((primrec_beq (β := β)).comp₂ (snd.comp₂ Primrec₂.left) Primrec₂.right)
  refine Primrec₂.mk (h.of_eq fun ⟨l, b⟩ => ?_)
  induction l with
  | nil => simp
  | cons x l ih => cases h : b == x <;> simp_all

private lemma primrec_list_erase [BEq β] [LawfulBEq β] :
    Primrec₂ fun (l : List β) b => l.erase b := by
  have h : Primrec fun p : List β × β => p.1.foldr
      (fun x q => (x :: q.1, bif x == p.2 then q.1 else x :: q.2)) (([] : List β), ([] : List β)) :=
    list_foldr fst (const ([], []))
      (pair (list_cons.comp (fst.comp snd) (fst.comp (snd.comp snd)))
        (Primrec.cond (primrec_beq.comp (fst.comp snd) (snd.comp fst)) (fst.comp (snd.comp snd))
          (list_cons.comp (fst.comp snd) (snd.comp (snd.comp snd))))).to₂
  refine Primrec₂.mk ((snd.comp h).of_eq fun p => ?_)
  obtain ⟨l, b⟩ := p
  suffices l.foldr (fun x q => (x :: q.1, bif x == b then q.1 else x :: q.2)) ([], []) =
      (l, l.erase b) by simp only [this]
  induction l with
  | nil => rfl
  | cons x l ih =>
    simp only [List.foldr_cons, ih, List.erase_cons]
    cases h : x == b <;> simp

private lemma primrec_list_replicate : Primrec₂ fun (n : ℕ) (b : β) => List.replicate n b :=
  Primrec₂.mk <| (list_map (list_range.comp fst) (snd.comp₂ Primrec₂.left)).of_eq fun p => by
    simp [List.map_const']

private lemma primrec_list_zip [Inhabited β] [Inhabited γ] :
    Primrec₂ fun (l : List β) (m : List γ) => l.zip m := by
  have h : Primrec fun p : List β × List γ => (List.range (min p.1.length p.2.length)).map
      fun i => (p.1.getI i, p.2.getI i) :=
    list_map (list_range.comp (nat_min.comp (list_length.comp fst) (list_length.comp snd)))
      (pair (list_getI.comp (fst.comp fst) snd) (list_getI.comp (snd.comp fst) snd)).to₂
  refine Primrec₂.mk (h.of_eq fun p => ?_)
  apply List.ext_getElem
  · simp
  · intro n h1 h2
    simp only [List.length_map, List.length_range] at h1
    simp [List.getI_eq_getElem _ (lt_of_lt_of_le h1 (min_le_left _ _)),
      List.getI_eq_getElem _ (lt_of_lt_of_le h1 (min_le_right _ _))]

private lemma primrec_list_zipIdx [Inhabited β] : Primrec fun l : List β => l.zipIdx :=
  (primrec_list_zip.comp Primrec.id (list_range.comp list_length)).of_eq fun l => by
    simp [List.zipIdx_eq_zip_range', List.range_eq_range']

private lemma primrec_list_zipWith [Inhabited β] [Inhabited γ] {f : α → List β} {g : α → List γ}
    {h : α → β → γ → σ} (hf : Primrec f) (hg : Primrec g)
    (hh : Primrec₂ fun a (p : β × γ) => h a p.1 p.2) :
    Primrec fun a => List.zipWith (h a) (f a) (g a) :=
  (list_map (primrec_list_zip.comp hf hg) hh).of_eq fun a => by
    generalize f a = l
    generalize g a = m
    induction l generalizing m with
    | nil => simp
    | cons x l ih => cases m <;> simp [ih]

private lemma primrec_list_sections : Primrec fun L : List (List β) => L.sections :=
  (list_foldr (h := fun _ p => p.2.flatMap fun s => p.1.map fun b => b :: s) Primrec.id
    (const [[]]) (list_flatMap (snd.comp snd) (list_map (fst.comp (snd.comp fst))
      (list_cons.comp₂ Primrec₂.right (snd.comp₂ Primrec₂.left))).to₂).to₂).of_eq fun L => by
    induction L with
    | nil => rfl
    | cons l L ih => simp only [id] at ih ⊢; simp_all [List.sections]

private lemma primrec_list_isPerm : Primrec₂ fun l m : List ℕ => l.isPerm m := by
  have h : Primrec₂ fun l m : List ℕ => (l ++ m).all fun x => l.count x == m.count x :=
    primrec_list_all (list_append.comp fst snd) (primrec_beq.comp₂
      (primrec_list_count.comp₂ (fst.comp₂ Primrec₂.left) Primrec₂.right)
      (primrec_list_count.comp₂ (snd.comp₂ Primrec₂.left) Primrec₂.right))
  refine h.of_eq fun l m => ?_
  rw [Bool.eq_iff_iff, List.isPerm_iff, List.perm_iff_count]
  simp only [List.all_eq_true, beq_iff_eq]
  constructor
  · intro H a
    by_cases ha : a ∈ l ++ m
    · exact H a ha
    · simp only [List.mem_append, not_or] at ha
      rw [List.count_eq_zero_of_not_mem ha.1, List.count_eq_zero_of_not_mem ha.2]
  · exact fun H a _ => H a


private lemma primrec_monomial_mul :
    Primrec₂ fun m m' : Bool × List ℕ => (xor m.1 m'.1, m.2 ++ m'.2) :=
  Primrec₂.mk <| pair ((dom_bool₂ xor).comp (fst.comp fst) (fst.comp snd))
    (list_append.comp (snd.comp fst) (snd.comp snd))

private lemma primrec_polynomial_sub : Primrec₂ SearchProcedure2.sub2 := by
  have h : Primrec fun p : SearchProcedure2 × SearchProcedure2 => p.1 ++ p.2.map fun m => (!m.1, m.2) :=
    list_append.comp fst (list_map snd (pair (Primrec.not.comp (fst.comp snd))
      (snd.comp snd)).to₂)
  exact Primrec₂.mk (h.of_eq fun _ => rfl)

private lemma primrec_polynomial_mul : Primrec₂ SearchProcedure2.mul := by
  have h : Primrec fun p : SearchProcedure2 × SearchProcedure2 =>
      p.1.flatMap fun m => p.2.map fun m' => (xor m.1 m'.1, m.2 ++ m'.2) :=
    list_flatMap fst (list_map (snd.comp fst) (primrec_monomial_mul.comp (snd.comp fst) snd).to₂).to₂
  exact Primrec₂.mk (h.of_eq fun _ => rfl)

private lemma primrec_polynomial_pderiv : Primrec₂ SearchProcedure2.partialDerivative := by
  have h : Primrec fun x : ℕ × SearchProcedure2 =>
      x.2.flatMap fun m => List.replicate (m.2.count x.1) (m.1, m.2.erase x.1) :=
    list_flatMap snd (primrec_list_replicate.comp (primrec_list_count.comp (snd.comp snd) (fst.comp fst))
      (pair (fst.comp snd) (primrec_list_erase.comp (snd.comp snd) (fst.comp fst)))).to₂
  exact Primrec₂.mk (h.of_eq fun _ => rfl)

private lemma primrec_dot_product : Primrec₂ SearchProcedure2.dotProduct2 := by
  have h : Primrec fun x : List SearchProcedure2 × List SearchProcedure2 => (List.zipWith SearchProcedure2.mul x.1 x.2).flatten :=
    list_flatten.comp (primrec_list_zipWith (h := fun _ => SearchProcedure2.mul) fst snd
      (primrec_polynomial_mul.comp (fst.comp snd) (snd.comp snd)).to₂)
  exact Primrec₂.mk (h.of_eq fun _ => rfl)

private lemma primrec_polynomial_is_zero : Primrec SearchProcedure2.isZero2 := by
  have h : Primrec fun p : SearchProcedure2 => p.all fun m =>
      p.countP (fun m' => m'.1 && m'.2.isPerm m.2) == p.countP fun m' => !m'.1 && m'.2.isPerm m.2 :=
    primrec_list_all .id (primrec_beq.comp
      (primrec_list_countP fst (Primrec.and.comp (fst.comp snd)
        (primrec_list_isPerm.comp (snd.comp snd) (snd.comp (snd.comp fst)))).to₂)
      (primrec_list_countP fst (Primrec.and.comp (Primrec.not.comp (fst.comp snd))
        (primrec_list_isPerm.comp (snd.comp snd) (snd.comp (snd.comp fst)))).to₂)).to₂
  exact h.of_eq fun _ => rfl

private lemma primrec_variables_allowed : Primrec fun x : ℕ × List ℕ × SearchProcedure2 => x.2.2.usesAllowedVariables x.1 x.2.1 := by
  have h : Primrec fun x : ℕ × List ℕ × SearchProcedure2 =>
      x.2.2.all fun m => m.2.all fun i => decide (i < x.1) || x.2.1.contains i :=
    primrec_list_all (snd.comp snd) (primrec_list_all (snd.comp snd) (Primrec.or.comp
      (nat_lt.decide.comp snd (fst.comp (fst.comp fst)))
      (primrec_list_contains.comp (fst.comp (snd.comp (fst.comp fst))) snd)).to₂).to₂
  exact h.of_eq fun _ => rfl

private lemma primrec_nonzero_bounded_polynomial : Primrec₂ SearchProcedure2.isNonzeroBelow := by
  have h : Primrec fun x : ℕ × SearchProcedure2 => x.2.usesAllowedVariables x.1 [] && !x.2.isZero2 :=
    Primrec.and.comp (primrec_variables_allowed.comp (pair fst (pair (const []) snd)))
      (Primrec.not.comp (primrec_polynomial_is_zero.comp snd))
  exact Primrec₂.mk (h.of_eq fun _ => rfl)

private lemma primrec_monic_polynomial : Primrec₂ SearchProcedure2.monicPolynomial := by
  have h : Primrec fun x : ℕ × List SearchProcedure2 => (false, List.replicate x.2.length x.1) ::
      x.2.zipIdx.flatMap fun c => c.1.map fun m =>
        (m.1, m.2.filter (fun i => decide (i < x.1)) ++ List.replicate c.2 x.1) :=
    list_cons.comp (pair (const false) (primrec_list_replicate.comp (list_length.comp snd) fst))
      (list_flatMap (primrec_list_zipIdx.comp snd) (list_map (fst.comp snd) (pair (fst.comp snd)
        (list_append.comp
          (primrec_list_filter (snd.comp snd)
            (nat_lt.decide.comp snd (fst.comp (fst.comp (fst.comp fst)))).to₂)
          (primrec_list_replicate.comp (snd.comp (snd.comp fst)) (fst.comp (fst.comp fst))))).to₂).to₂)
  exact Primrec₂.mk (h.of_eq fun _ => rfl)

private instance instPrimcodableChartCertificate : Primcodable ChartCertificate := inferInstance

private instance instPrimcodableProofCertificate : Primcodable FactorCertificate := inferInstance

private lemma primrec_cone_generators : Primrec ChartCertificate.coneGenerators :=
  (list_append.comp fst (fst.comp snd)).of_eq fun _ => rfl

private lemma primrec_chart_check : Primrec fun x : ChartCertificate × ℕ × ℕ => x.1.bounded_coordinate_chart x.2.1 x.2.2 := by
  have curveParamPoint : Primrec fun x : ChartCertificate × ℕ × ℕ => x.1.2.1 := fst.comp (snd.comp fst)
  have normalize_permutation_endpoints : Primrec fun x : ChartCertificate × ℕ × ℕ => x.1.2.2.1 := fst.comp (snd.comp (snd.comp fst))
  have pj : Primrec fun x : ChartCertificate × ℕ × ℕ => x.1.2.2.2.1 :=
    fst.comp (snd.comp (snd.comp (snd.comp fst)))
  have pt : Primrec fun x : ChartCertificate × ℕ × ℕ => x.1.2.2.2.2 :=
    snd.comp (snd.comp (snd.comp (snd.comp fst)))
  have hgProfile : Primrec fun x : ChartCertificate × ℕ × ℕ => x.1.coneGenerators := primrec_cone_generators.comp fst
  have pa : Primrec fun x : ChartCertificate × ℕ × ℕ => x.2.1 := fst.comp snd
  have shiftedPoint : Primrec fun x : ChartCertificate × ℕ × ℕ => x.2.2 := snd.comp snd
  have c1 : Primrec fun x : ChartCertificate × ℕ × ℕ => x.1.1.length + x.2.1 == x.2.2 :=
    primrec_beq.comp (nat_add.comp (list_length.comp (fst.comp fst)) pa) shiftedPoint
  have c2 : Primrec fun x : ChartCertificate × ℕ × ℕ => x.1.2.2.1.length == x.1.2.1.length :=
    primrec_beq.comp (list_length.comp normalize_permutation_endpoints) (list_length.comp curveParamPoint)
  have finiteness_branch_of_auxiliary_results : Primrec fun x : ChartCertificate × ℕ × ℕ => x.1.2.2.2.1.length == x.1.2.1.length :=
    primrec_beq.comp (list_length.comp pj) (list_length.comp curveParamPoint)
  have slotLabels : Primrec fun x : ChartCertificate × ℕ × ℕ => x.1.2.2.2.2.length == x.2.2 + 1 :=
    primrec_beq.comp (list_length.comp pt) (succ.comp shiftedPoint)
  have widthFactor : Primrec fun x : ChartCertificate × ℕ × ℕ =>
      x.1.coneGenerators.all fun i => decide (x.2.2 < i) && x.1.coneGenerators.count i == 1 :=
    primrec_list_all hgProfile (Primrec.and.comp (nat_lt.decide.comp (shiftedPoint.comp fst) snd)
      (primrec_beq.comp (primrec_list_count.comp (hgProfile.comp fst) snd) (const 1))).to₂
  have hPowerLower2 : Primrec fun x : ChartCertificate × ℕ × ℕ =>
      x.1.2.2.1.all (SearchProcedure2.usesAllowedVariables x.2.1 x.1.coneGenerators) :=
    primrec_list_all normalize_permutation_endpoints (primrec_variables_allowed.comp (pair (pa.comp fst)
        (pair (hgProfile.comp fst) snd))).to₂
  have hLowerBound6 : Primrec fun x : ChartCertificate × ℕ × ℕ =>
      x.1.2.2.2.1.all fun c => c.all (SearchProcedure2.usesAllowedVariables x.2.1 x.1.coneGenerators) :=
    primrec_list_all pj (primrec_list_all snd (primrec_variables_allowed.comp
      (pair (pa.comp (fst.comp fst)) (pair (hgProfile.comp (fst.comp fst)) snd))).to₂).to₂
  have hC8Le : Primrec fun x : ChartCertificate × ℕ × ℕ => x.1.2.2.2.2.all fun t =>
      x.1.coneGenerators.contains t.1 && x.1.coneGenerators.contains t.2.1 && x.1.coneGenerators.contains t.2.2 :=
    primrec_list_all pt (Primrec.and.comp (Primrec.and.comp
      (primrec_list_contains.comp (hgProfile.comp fst) (fst.comp snd))
      (primrec_list_contains.comp (hgProfile.comp fst) (fst.comp (snd.comp snd))))
      (primrec_list_contains.comp (hgProfile.comp fst) (snd.comp (snd.comp snd)))).to₂
  exact (Primrec.and.comp (Primrec.and.comp (Primrec.and.comp (Primrec.and.comp
    (Primrec.and.comp (Primrec.and.comp (Primrec.and.comp c1 c2) finiteness_branch_of_auxiliary_results)
        slotLabels) widthFactor) hPowerLower2) hLowerBound6) hC8Le).of_eq
    fun _ => rfl

private lemma primrec_chart_relations : Primrec ChartCertificate.constraints := by
  have curveParamPoint : Primrec fun C : ChartCertificate => C.2.1 := fst.comp snd
  have normalize_permutation_endpoints : Primrec fun C : ChartCertificate => C.2.2.1 := fst.comp (snd.comp snd)
  have pj : Primrec fun C : ChartCertificate => C.2.2.2.1 := fst.comp (snd.comp (snd.comp snd))
  have pt : Primrec fun C : ChartCertificate => C.2.2.2.2 := snd.comp (snd.comp (snd.comp snd))
  have hA : Primrec fun C : ChartCertificate =>
      C.coneGenerators.map fun i => ([(false, [i, i + 1]), (true, [])] : SearchProcedure2) :=
    list_map primrec_cone_generators (list_cons.comp (pair (const false)
      (list_cons.comp snd (list_cons.comp (succ.comp snd) (const []))))
      (const [(true, [])])).to₂
  have hD : Primrec fun C : ChartCertificate =>
      C.2.2.1.zipIdx.flatMap fun r => C.2.2.2.1.zipIdx.map fun c =>
        (SearchProcedure2.dotProduct2 (C.2.1.map fun l => r.1.partialDerivative l) c.1).sub2
          (if r.2 = c.2 then [(false, [])] else []) :=
    list_flatMap (primrec_list_zipIdx.comp normalize_permutation_endpoints) (list_map (primrec_list_zipIdx.comp (pj.comp fst))
      (primrec_polynomial_sub.comp
        (primrec_dot_product.comp (list_map (curveParamPoint.comp (fst.comp fst))
          (primrec_polynomial_pderiv.comp snd (fst.comp (snd.comp (fst.comp fst)))).to₂) (fst.comp snd))
        (Primrec.ite (Primrec.eq.comp (snd.comp (snd.comp fst)) (snd.comp snd))
          (const [(false, [])]) (const []))).to₂).to₂
  have hE : Primrec fun C : ChartCertificate => C.2.2.2.2.zipIdx.map fun t =>
      ([(false, [t.1.2.1, t.2]), (true, [t.1.1]), (false, [t.1.2.2])] : SearchProcedure2) :=
    list_map (primrec_list_zipIdx.comp pt) (list_cons.comp
      (pair (const false) (list_cons.comp (fst.comp (snd.comp (fst.comp snd)))
        (list_cons.comp (snd.comp snd) (const []))))
      (list_cons.comp (pair (const true) (list_cons.comp (fst.comp (fst.comp snd)) (const [])))
        (list_cons.comp (pair (const false)
          (list_cons.comp (snd.comp (snd.comp (fst.comp snd))) (const []))) (const [])))).to₂
  exact (list_append.comp (list_append.comp (list_append.comp hA normalize_permutation_endpoints) hD) hE).of_eq fun _ => rfl

private lemma primrec_certificate_equations : Primrec fun x : FactorCertificate × ℕ => x.1.equations x.2 := by
  have h : Primrec fun x : FactorCertificate × ℕ => x.1.1 :: x.1.2.1.zipIdx.map fun d =>
      (d.1.1.mul [(false, [x.2 + 1 + d.2])]).sub2 d.1.2 :=
    list_cons.comp (fst.comp fst) (list_map (primrec_list_zipIdx.comp (fst.comp (snd.comp fst)))
      (primrec_polynomial_sub.comp (primrec_polynomial_mul.comp (fst.comp (fst.comp snd))
        (list_cons.comp (pair (const false) (list_cons.comp
          (nat_add.comp (succ.comp (snd.comp fst)) (snd.comp snd)) (const []))) (const [])))
        (snd.comp (fst.comp snd))).to₂)
  exact h.of_eq fun _ => rfl

private lemma primrec_generator_choices : Primrec FactorCertificate.inverseVariableSelections := by
  have h : Primrec fun P : FactorCertificate => (P.2.2.1.map fun C => C.coneGenerators.map (· + 1)).sections :=
    primrec_list_sections.comp (list_map (fst.comp (snd.comp snd))
      (list_map (primrec_cone_generators.comp snd) (succ.comp snd).to₂).to₂)
  exact h.of_eq fun _ => rfl

private lemma primrec_certificate_relations : Primrec FactorCertificate.constraints := by
  have h : Primrec fun P : FactorCertificate => P.2.2.1.flatMap ChartCertificate.constraints ++
      P.2.2.2.1.map fun c => c.1.sub2 c.2 :=
    list_append.comp (list_flatMap (fst.comp (snd.comp snd)) (primrec_chart_relations.comp snd).to₂)
      (list_map (fst.comp (snd.comp (snd.comp snd)))
        (primrec_polynomial_sub.comp (fst.comp snd) (snd.comp snd)).to₂)
  exact h.of_eq fun _ => rfl

private lemma primrec_certificate_check : Primrec fun x : FactorCertificate × ℕ × ℕ => x.1.check x.2.1 x.2.2 := by
  have pa : Primrec fun x : FactorCertificate × ℕ × ℕ => x.2.1 := fst.comp snd
  have shiftedPoint : Primrec fun x : FactorCertificate × ℕ × ℕ => x.2.2 := snd.comp snd
  have pE : Primrec fun x : FactorCertificate × ℕ × ℕ => x.1.2.2.2.1 :=
    fst.comp (snd.comp (snd.comp (snd.comp fst)))
  have hProjection7 : Primrec fun x : FactorCertificate × ℕ × ℕ => x.1.2.2.2.2 :=
    snd.comp (snd.comp (snd.comp (snd.comp fst)))
  have hOrthBox : Primrec fun x : FactorCertificate × ℕ × ℕ => x.1.inverseVariableSelections := primrec_generator_choices.comp fst
  have hPlaceLPos : Primrec fun x : FactorCertificate × ℕ × ℕ => x.1.constraints := primrec_certificate_relations.comp fst
  have d1 : Primrec fun x : FactorCertificate × ℕ × ℕ => x.1.1.usesAllowedVariables (x.2.2 + 1) [] :=
    primrec_variables_allowed.comp (pair (succ.comp shiftedPoint) (pair (const []) (fst.comp fst)))
  have d2 : Primrec fun x : FactorCertificate × ℕ × ℕ =>
      x.1.2.1.all fun d => d.1.isNonzeroBelow x.2.2 && d.2.usesAllowedVariables (x.2.2 + 1) [] :=
    primrec_list_all (fst.comp (snd.comp fst)) (Primrec.and.comp
      (primrec_nonzero_bounded_polynomial.comp (shiftedPoint.comp fst) (fst.comp snd))
      (primrec_variables_allowed.comp (pair (succ.comp (shiftedPoint.comp fst)) (pair (const []) (snd.comp snd))))).to₂
  have d3 : Primrec fun x : FactorCertificate × ℕ × ℕ => x.1.2.2.1.all (·.bounded_coordinate_chart x.2.1 x.2.2) :=
    primrec_list_all (fst.comp (snd.comp (snd.comp fst)))
      (primrec_chart_check.comp (pair snd (pair (pa.comp fst) (shiftedPoint.comp fst)))).to₂
  have twice_combined_width_bound : Primrec fun x : FactorCertificate × ℕ × ℕ =>
      x.1.2.2.2.1.length == x.1.inverseVariableSelections.length :=
    primrec_beq.comp (list_length.comp pE) (list_length.comp hOrthBox)
  have combined_cost_le_second_height : Primrec fun x : FactorCertificate × ℕ × ℕ =>
      (x.1.2.2.2.1.zip x.1.inverseVariableSelections).all fun c =>
      c.1.1.isNonzeroBelow x.2.1 && c.1.2.usesAllowedVariables x.2.1 c.2 && c.1.2.all fun m => m.2.any (x.2.1 ≤ ·) :=
    primrec_list_all (primrec_list_zip.comp pE hOrthBox) (Primrec.and.comp (Primrec.and.comp
      (primrec_nonzero_bounded_polynomial.comp (pa.comp fst) (fst.comp (fst.comp snd)))
      (primrec_variables_allowed.comp (pair (pa.comp fst) (pair (snd.comp snd) (snd.comp (fst.comp snd))))))
      (primrec_list_all (snd.comp (fst.comp snd)) (primrec_list_any (snd.comp snd)
        (nat_le.decide.comp (pa.comp (fst.comp (fst.comp fst))) snd).to₂).to₂)).to₂
  have derivation_six_eq_zero : Primrec fun x : FactorCertificate × ℕ × ℕ => x.1.2.2.2.2.length == x.1.constraints.length :=
    primrec_beq.comp (list_length.comp hProjection7) (list_length.comp hPlaceLPos)
  have hData7 : Primrec fun x : FactorCertificate × ℕ × ℕ => (x.1.2.2.2.2.zip x.1.constraints).all fun q =>
      q.1.1.isNonzeroBelow x.2.2 &&
        ((q.1.1.mul q.2).sub2 (SearchProcedure2.dotProduct2 q.1.2 (x.1.equations x.2.2))).isZero2 :=
    primrec_list_all (primrec_list_zip.comp hProjection7 hPlaceLPos) (Primrec.and.comp
      (primrec_nonzero_bounded_polynomial.comp (shiftedPoint.comp fst) (fst.comp (fst.comp snd)))
      (primrec_polynomial_is_zero.comp (primrec_polynomial_sub.comp (primrec_polynomial_mul.comp (fst.comp (fst.comp snd))
        (snd.comp snd)) (primrec_dot_product.comp (snd.comp (fst.comp snd))
          (primrec_certificate_equations.comp (pair (fst.comp fst) (shiftedPoint.comp fst))))))).to₂
  exact (Primrec.and.comp (Primrec.and.comp (Primrec.and.comp (Primrec.and.comp
    (Primrec.and.comp (Primrec.and.comp d1 d2) d3) twice_combined_width_bound) combined_cost_le_second_height)
        derivation_six_eq_zero) hData7).of_eq fun _ => rfl

private lemma primrec_check_certificate_list : Primrec₂ checkFactorization := by
  have p1 : Primrec fun x : (ℕ × ℕ × List SearchProcedure2) × List FactorCertificate => x.1.1 := fst.comp fst
  have shiftedPoint : Primrec fun x : (ℕ × ℕ × List SearchProcedure2) × List FactorCertificate => x.1.1 + x.1.2.1 :=
    nat_add.comp p1 (fst.comp (snd.comp fst))
  have h : Primrec fun x : (ℕ × ℕ × List SearchProcedure2) × List FactorCertificate =>
      ((SearchProcedure2.monicPolynomial (x.1.1 + x.1.2.1) x.1.2.2).sub2
        (x.2.foldr (fun P q => P.1.mul q) [(false, [])])).isZero2 &&
        x.2.all (·.check x.1.1 (x.1.1 + x.1.2.1)) :=
    Primrec.and.comp (primrec_polynomial_is_zero.comp (primrec_polynomial_sub.comp
      (primrec_monic_polynomial.comp shiftedPoint (snd.comp (snd.comp fst)))
      (list_foldr snd (const [(false, [])])
        (primrec_polynomial_mul.comp (fst.comp (fst.comp snd)) (snd.comp snd)).to₂)))
      (primrec_list_all snd (primrec_certificate_check.comp (pair snd (pair (p1.comp fst) (shiftedPoint.comp fst)))).to₂)
  exact Primrec₂.mk (h.of_eq fun _ => rfl)

theorem primrec_encoded_certificate_check : CertificateCheckPrimrec := by
  have h := option_casesOn (Primrec.decode (α := ℕ × ℕ × List SearchProcedure2) |>.comp fst) (const true)
    (option_casesOn (Primrec.decode₂ (α := List FactorCertificate) |>.comp (snd.comp fst)) (const false)
      (primrec_check_certificate_list.comp (snd.comp fst) snd).to₂).to₂
  refine Primrec₂.mk (h.of_eq fun x => ?_)
  unfold checkEncodedCertificate
  dsimp only
  cases (Encodable.decode x.1 : Option (ℕ × ℕ × List SearchProcedure2)) <;>
    cases Encodable.decode₂ (List FactorCertificate) x.2 <;> rfl

end ArithmeticCore.V.SchemeSetting2
