/- Reading edition
Relates truncated code evaluation to finite-variable integer polynomials and proves
transfer properties for vanishing relations and certificates under coordinate agreement
and complex field endomorphisms.
-/

import P.Arithmetic.A.ArithmeticSearchStatementInterfaces

noncomputable section

namespace ArithmeticCore.SearchHeights2

open MvPolynomial V.SchemeSetting2 V.Vojta

namespace UnimodularSectorStep

lemma map_val6 {R S : Type} [CommRing R] [CommRing S] (φ : R →+* S) (x : ℕ → R) (p : SearchProcedure2) :
    φ (p.val x) = p.val (φ ∘ x) := by
  simp only [SearchProcedure2.val, map_list_sum, List.map_map]
  congr 1
  refine List.map_congr_left fun m _ => ?_
  obtain ⟨b, l⟩ := m
  cases b <;> simp [map_list_prod, List.map_map]

lemma representativeOrZero_range {R : Type} [Zero R] (n : ℕ) (y : ℕ → R) (j : ℕ) :
    selectCoordinates (List.range n) y j = if j < n then y j else 0 := by
  by_cases h : j < n <;> simp [selectCoordinates, List.getD_eq_getElem?_getD, h]

lemma select_coordinates_eq_if {R : Type} [Zero R] (T : List ℕ) (y : ℕ → R) (j : ℕ) :
    selectCoordinates T y j = if h : j < T.length then y (T.get ⟨j, h⟩) else 0 := by
  by_cases h : j < T.length <;> simp [selectCoordinates, List.getD_eq_getElem?_getD, h]

def truncatedPolynomial2 (N : ℕ) (U : SearchProcedure2) : MvPolynomial (Fin N) ℤ := U.val fun j => if h : j < N then X ⟨j, h⟩ else 0

def ev (N : ℕ) (U : SearchProcedure2) (η : ℕ → ℂ) : ℂ := U.val (selectCoordinates (List.range N) η)

lemma aeval_truncated_polynomial {R : Type} [CommRing R] (n : ℕ) (w : Fin n → R) (U : SearchProcedure2) :
    aeval w (truncatedPolynomial2 n U) = U.val fun j => if h : j < n then w ⟨j, h⟩ else 0 := by
  have := map_val6 (aeval w).toRingHom (fun j => if h : j < n then (X ⟨j, h⟩ : MvPolynomial (Fin n) ℤ) else 0) U
  refine this.trans (congrArg (fun y => SearchProcedure2.val y U) (funext fun j => ?_))
  by_cases h : j < n <;> simp [h]

lemma rename_fin_val_box_polynomial (n : ℕ) (U : SearchProcedure2) :
    rename Fin.val (truncatedPolynomial2 n U) = U.val (selectCoordinates (List.range n) (X : ℕ → MvPolynomial ℕ ℤ)) := by
  have := map_val6 (rename (R := ℤ) (Fin.val : Fin n → ℕ)).toRingHom
    (fun j => if h : j < n then (X ⟨j, h⟩ : MvPolynomial (Fin n) ℤ) else 0) U
  refine this.trans (congrArg (fun y => SearchProcedure2.val y U) (funext fun j => ?_))
  by_cases h : j < n <;> simp [h, representativeOrZero_range]

lemma ev_eq_aeval_truncated_polynomial (N : ℕ) (U : SearchProcedure2) (η : ℕ → ℂ) : ev N U η = aeval (fun i : Fin N => η i) (truncatedPolynomial2 N U) := by
  rw [aeval_truncated_polynomial]
  unfold ev
  congr 1
  funext j
  by_cases h : j < N <;> simp [h, representativeOrZero_range]

lemma ev_eq_zero_of_imported_below {N : ℕ} {η x : ℕ → ℂ} (h : PrefixSpecialises N η x) (U : SearchProcedure2) (hU : ev N U η = 0) : ev N U x = 0 := by
  rw [ev_eq_aeval_truncated_polynomial] at hU ⊢; exact h _ hU

lemma imported_below_trans {N : ℕ} {a b c : ℕ → ℂ} (h₁ : PrefixSpecialises N a b) (h₂ : PrefixSpecialises N b c) : PrefixSpecialises N a c :=
  fun f hf => h₂ f (h₁ f hf)

lemma map_aeval_complex (σ : ℂ →+* ℂ) {N : ℕ} (w : Fin N → ℂ) (f : MvPolynomial (Fin N) ℤ) :
    σ (aeval w f) = aeval (σ ∘ w) f := by
  induction f using MvPolynomial.induction_on <;> simp_all

lemma imported_below_of_endomorphism {N : ℕ} {η x : ℕ → ℂ} (σ : ℂ →+* ℂ) (h : ∀ i < N, σ (η i) = x i) : PrefixSpecialises N x η := by
  intro f hf
  have h' : (σ ∘ fun i : Fin N => η i) = fun i : Fin N => x i := funext fun i => h i i.2
  rw [← h', ← map_aeval_complex] at hf
  exact σ.injective (hf.trans (map_zero σ).symm)

lemma representativeOrZero_congr {T : List ℕ} {N : ℕ} (hT : ∀ i ∈ T, i < N) {η η' : ℕ → ℂ} (h : ∀ i < N, η i = η' i) :
    selectCoordinates T η = selectCoordinates T η' := by
  funext l; unfold selectCoordinates; congr 1; exact List.map_congr_left fun i hi => h i (hT i hi)

lemma is_standard_of_prefix_eq (c : Certificate) {N : ℕ} {T : List ℕ} (hT : ∀ i ∈ T, i < N) {η η' : ℕ → ℂ}
    (h : ∀ i < N, η i = η' i) (hWitness : c.IsValidCertificate N T η) : c.IsValidCertificate N T η' := by
  have h1 := representativeOrZero_congr hT h
  have h2 := representativeOrZero_congr (T := List.range N) (fun i hi => List.mem_range.1 hi) h
  have hc : c.coord2 N T η = c.coord2 N T η' := by funext j; unfold Certificate.coord2; rw [h1, h2]
  have hs : c.implicitDerivCoeff N T η = c.implicitDerivCoeff N T η' := by funext l j; unfold Certificate.implicitDerivCoeff; rw [hc, h1]
  have hf : c.tripleForm N T η = c.tripleForm N T η' := by funext i; unfold Certificate.tripleForm; rw [hc]
  have hm : c.columnMinor N T η = c.columnMinor N T η' := by funext b I; unfold Certificate.columnMinor; rw [hs, hc]
  unfold Certificate.IsValidCertificate at hWitness ⊢
  rw [h1, hc, hf, hm] at hWitness
  obtain ⟨a1, a2, a3, hMulLeftLe, hMulRightLe, hGrowth10, a7⟩ := hWitness
  exact ⟨a1, a2, a3, hMulLeftLe, fun i hi => by rw [← h i hi]; exact hMulRightLe i hi, hGrowth10, a7⟩

lemma is_standard_of_endomorphism (hD : DiophantineRelationClosure) (hV : CertificateDefinability) (c : Certificate) {N : ℕ} {T : List ℕ}
    (hT : ∀ i ∈ T, i < N) {η x : ℕ → ℂ} (σ : ℂ →+* ℂ) (h : ∀ i < N, σ (η i) = x i) (hWitness : c.IsValidCertificate N T η) :
    c.IsValidCertificate N T x :=
  is_standard_of_prefix_eq c hT h (hD.map hV.1.1 ((N, T), c) η σ hWitness)

lemma bounded_relation_of_vanishing_code (hC : PolyFamilyClosure) (hB : PolynomialBoundProperties) {s : ℕ} {T : List ℕ} {x : ℕ → ℂ} (D : SearchProcedure2)
    (hs : size D ≤ s) (h0 : D.val (selectCoordinates (List.range T.length) (X : ℕ → MvPolynomial ℕ ℤ)) ≠ 0)
    (hz : D.val (selectCoordinates T x) = 0) : IsExceptionalOn s T x := by
  refine ⟨truncatedPolynomial2 T.length D, fun hp => h0 ?_, (hB _ Unit _ _ _ 0).1 hs (hC.bounded D _ fun i => ?_), ?_⟩
  · rw [← rename_fin_val_box_polynomial, hp, map_zero]
  · by_cases h : i < T.length
    · exact Or.inr ⟨⟨i, h⟩, by simp [h]⟩
    · exact Or.inl (by simp [h])
  · rw [aeval_truncated_polynomial]
    refine (congrArg (fun y => SearchProcedure2.val y D) (funext fun j => ?_)).trans hz
    rw [select_coordinates_eq_if]

lemma exists_list_of_witnesses {α β : Type} (S : List α) (p : α → β → Prop) (h : ∀ a ∈ S, ∃ b, p a b) :
    ∃ B : List β, (∀ b ∈ B, ∃ a ∈ S, p a b) ∧ ∀ a ∈ S, ∃ b ∈ B, p a b := by
  induction S with
  | nil => exact ⟨[], by simp, by simp⟩
  | cons a S ih =>
    obtain ⟨b, hb⟩ := h a (List.mem_cons_self ..)
    obtain ⟨B, h1, h2⟩ := ih fun a' ha' => h a' (List.mem_cons_of_mem _ ha')
    refine ⟨b :: B, fun b' hb' => ?_, fun a' ha' => ?_⟩
    · rcases List.mem_cons.1 hb' with rfl | hb'
      · exact ⟨a, List.mem_cons_self .., hb⟩
      · obtain ⟨a', ha', h'⟩ := h1 b' hb'
        exact ⟨a', List.mem_cons_of_mem _ ha', h'⟩
    · rcases List.mem_cons.1 ha' with rfl | ha'
      · exact ⟨b, List.mem_cons_self .., hb⟩
      · obtain ⟨b', hb', h'⟩ := h2 a' ha'
        exact ⟨b', List.mem_cons_of_mem _ hb', h'⟩

end UnimodularSectorStep

end ArithmeticCore.SearchHeights2
