/- Reading edition
Embeds three-slot signature data into a seven-slot Witt variable system and proves
controlled approximation and degree bounds for the resulting signatures and scaled
differences, expanding evaluations as sums of derivative terms with weight bounds.
-/

module
public import P.CoordinateModels.L.LocalJetsAndAuxiliaryPolynomialSpaces
public import P.CoordinateModels.R.ReindexingAndWeightFiltrations

@[expose] public section

noncomputable section
namespace AuxiliaryTheory.CoordinateModels.WittPolynomials.SevenSlotEmbedding
open MvPolynomial WittAuxiliary

section controlled_approx_of_same_point
variable {p : ℕ} [Fact p.Prime] {S : Type} [CommRing S] {Φ : WittAuxiliary.Filtration2 S} {m : ℕ} {a a' b b' : WittVector p S}

structure ControlledApprox (Φ : WittAuxiliary.Filtration2 S) (m : ℕ) (a b : WittVector p S) : Prop where
  base : HasWittDegreeBound Φ 0 m b
  diff : HasWittDegreeBound Φ (-1) m (a - b)

theorem ControlledApprox.left (hm : Monotone Φ.F) (h : ControlledApprox Φ m a b) : HasWittDegreeBound Φ 0 m a := by
  simpa using (h.diff.mono hm (by norm_num : (-1 : ℤ) ≤ 0)).add h.base

theorem ControlledApprox.sub2 (h : ControlledApprox Φ m a b) (h' : ControlledApprox Φ m a' b') :
    ControlledApprox Φ m (a - a') (b - b') := by
  refine ⟨by simpa [sub_eq_add_neg] using h.base.add h'.base.neg2, ?_⟩
  have : a - a' - (b - b') = a - b + -(a' - b') := by ring
  rw [this]
  exact h.diff.add h'.diff.neg2

theorem ControlledApprox.mul (hm : Monotone Φ.F) (h : ControlledApprox Φ m a b) (h' : ControlledApprox Φ m a' b') :
    ControlledApprox Φ m (a * a') (b * b') := by
  refine ⟨(h.base.mul h'.base).of_eq2 (by simp), ?_⟩
  have : a * a' - b * b' = (a - b) * a' + b * (a' - b') := by ring
  rw [this]
  exact ((h.diff.mul (h'.left hm)).of_eq2 (by simp)).add ((h.base.mul h'.diff).of_eq2 (by simp))

theorem ControlledApprox.pow (hm : Monotone Φ.F) (h : ControlledApprox Φ m a b) (e : ℕ) : ControlledApprox Φ m (a ^ e) (b ^ e) := by
  induction e with
  | zero => exact ⟨by simpa using HasWittDegreeBound.one2, by simpa using HasWittDegreeBound.topPath⟩
  | succ e ih => rw [pow_succ, pow_succ]; exact ih.mul hm h
end controlled_approx_of_same_point

def admissible_of_choice (v : Fin 3) : Fin 3 → Fin 7 := ![![1, 0, 1] v, 4, 5]

def selectedCoordinates : Fin 2 → Fin 7 := ![0, 1]

theorem choice_ne_six (v k : Fin 3) : admissible_of_choice v k ≠ 6 := by revert v k; decide
theorem rootSlot_ne_six (k : Fin 2) : selectedCoordinates k ≠ 6 := by revert k; decide
theorem choice_mem_active (v k : Fin 3) : admissible_of_choice v k ∈ one2 := by revert v k; decide
theorem rootSlot_mem_active (k : Fin 2) : selectedCoordinates k ∈ one2 := by revert k; decide

theorem sevenSlotDepth_of_ne_six {n : ℕ} {l : Fin 7} (h : l ≠ 6) : sevenSlotDepth n l = n := ite_eq_right h
theorem sevenSlotDepth_le (m : ℕ) (l : Fin 7) : sevenSlotDepth (m + 1) l ≤ m + 1 := by unfold sevenSlotDepth; split_ifs <;> omega
theorem constantDepth_eq_choice (n : ℕ) (v k : Fin 3) : constantDepth 3 n k = sevenSlotDepth n (admissible_of_choice v k) :=
    (sevenSlotDepth_of_ne_six (choice_ne_six v k)).symm
theorem constantDepth_eq_rootSlot (n : ℕ) (k : Fin 2) : constantDepth 2 n k = sevenSlotDepth n (selectedCoordinates k) :=
    (sevenSlotDepth_of_ne_six (rootSlot_ne_six k)).symm

section ring
variable {A B : Type} [CommRing A] [CommRing B] (v : Fin 3) (e : ℕ)

def pulledSignature (w : Fin 7 → A) (k : Fin 2) : A := sig v e (fun i => w (admissible_of_choice v i)) (selectedCoordinates k)

theorem map_sig (f : A →+* B) (z : Fin 3 → A) (k : Fin 2) :
    f (sig v e z (selectedCoordinates k)) = sig v e (fun i => f (z i)) (selectedCoordinates k) := by
  fin_cases v <;> fin_cases k <;> simp [sig, selectedCoordinates]

theorem map_pulledSignature (f : A →+* B) (w : Fin 7 → A) (k : Fin 2) : f (pulledSignature v e w k) =
    pulledSignature v e (fun l => f (w l)) k :=
  map_sig v e f _ k

theorem pulledSignature_sig (z : Fin 3 → A) (k : Fin 2) : pulledSignature v e (sig v e z) k = sig v e z (selectedCoordinates k) := by
  have : (fun i => sig v e z (admissible_of_choice v i)) = z := by
    funext i
    fin_cases v <;> fin_cases i <;> rfl
  rw [pulledSignature, this]
end ring

section toFiltration3
variable {p : ℕ} [Fact p.Prime] {S : Type} [CommRing S] {Φ : WittAuxiliary.Filtration2 S} {m : ℕ} (v : Fin 3) (e : ℕ)

theorem sig_rootSlot_degree_bound (hm : Monotone Φ.F) {z : Fin 3 → WittVector p S} (hz : ∀ i,
    HasWittDegreeBound Φ 1 m (z i)) (k : Fin 2) :
    HasWittDegreeBound Φ (e + 1 : ℕ) m (sig v e z (selectedCoordinates k)) := by
  have h0 : HasWittDegreeBound Φ (e + 1 : ℕ) m (z 0) := (hz 0).mono hm (by omega)
  have h1 : HasWittDegreeBound Φ (e + 1 : ℕ) m (z 1 ^ e * z 2) := (((hz 1).pow e).mul (hz 2)).of_eq2 (by simp)
  have h2 : HasWittDegreeBound Φ (e + 1 : ℕ) m (z 1 ^ e * z 2 - z 0) := by rw [sub_eq_add_neg]; exact h1.add h0.neg2
  fin_cases v <;> fin_cases k <;> assumption

theorem sig_rootSlot_controlled (hm : Monotone Φ.F) {z z' : Fin 3 → WittVector p S} (hz : ∀ i,
    ControlledApprox Φ m (z i) (z' i)) (k : Fin 2) :
    ControlledApprox Φ m (sig v e z (selectedCoordinates k)) (sig v e z' (selectedCoordinates k)) := by
  have h0 := hz 0
  have h1 := ((hz 1).pow hm e).mul hm (hz 2)
  have h2 := h1.sub2 h0
  fin_cases v <;> fin_cases k <;> assumption
end toFiltration3

variable {p : ℕ} [Fact p.Prime] {K : Type} [Field K] {m : ℕ} (v : Fin 3) (e : ℕ)

variable (p K m) in
def etaOfScale : CoordinateFamily p (Fin 2) (CoordPolynomial K (sevenSlotDepth (m + 1))) :=
  fun k => wittVariables p (sevenSlotDepth (m + 1)) K (selectedCoordinates k) - pulledSignature v e (wittVariables p
      (sevenSlotDepth (m + 1)) K) k

variable (K m) in
def coordLevel : CoordPolynomial K (constantDepth 3 (m + 1)) →ₐ[K] CoordPolynomial K (sevenSlotDepth (m + 1)) :=
    rename (mapCoordIndex (admissible_of_choice v) (constantDepth_eq_choice (m + 1) v))

theorem embed_ev_localJet (Q : CoordPolynomial K (constantDepth 2 (m + 1))) :
    coordLevel K m v (ev K _ (localJetTuple p K m v e) Q) = ev K _ (pulledSignature v e (wittVariables p
        (sevenSlotDepth (m + 1)) K)) Q := by
  rw [ev_map_eq]
  congr 2
  funext k
  have hx : localJetTuple p K m v e k = sig v e (wittVariables p (constantDepth 3 (m + 1)) K)
      (selectedCoordinates k) := by fin_cases k <;> rfl
  rw [CoordinateFamily.map, hx, map_sig, pulledSignature]
  congr 1
  funext i
  exact wittMap_rename_genericWitt (constantDepth_eq_choice (m + 1) v) i

theorem witt_variable_degree_bound {l : Fin 7} (hl : l ≠ 6) :
    HasWittDegreeBound (weightFiltration p (sevenSlotDepth (m + 1)) K (m + 1) Finset.univ) 1 m (wittVariables p
        (sevenSlotDepth (m + 1)) K l) := by
  simpa [sevenSlotDepth_of_ne_six hl] using genericWitt_degreeBound (p := p) (dep := sevenSlotDepth (m + 1)) (K :=
      K) (n := m + 1) Finset.univ l m

theorem pulledSignature_degree_bound (k : Fin 2) : HasWittDegreeBound (weightFiltration p (sevenSlotDepth (m +
    1)) K (m + 1) Finset.univ) (e + 1 : ℕ) m
    (pulledSignature v e (wittVariables p (sevenSlotDepth (m + 1)) K) k) :=
  sig_rootSlot_degree_bound v e filtration_mono (fun i => witt_variable_degree_bound (choice_ne_six v i)) k

theorem scaleEta_degree_bound (k : Fin 2) :
    HasWittDegreeBound (weightFiltration p (sevenSlotDepth (m + 1)) K (m + 1) Finset.univ) (e + 1 : ℕ) m (etaOfScale p K m v e k) := by
  rw [etaOfScale, sub_eq_add_neg]
  exact ((witt_variable_degree_bound (rootSlot_ne_six k)).mono filtration_mono (by omega)).add (pulledSignature_degree_bound v e k).neg2

theorem variable_controlled_by_constant (y : CoordinateFamily p (Fin 7) K) {l : Fin 7} (hl : l ≠ 6) (hl' : l ∈ one2) :
    ControlledApprox (vanishingFiltration (sevenSlotDepth (m + 1)) K (m + 1) one2 y) m (wittVariables p (sevenSlotDepth (m + 1)) K l)
      (CoordinateFamily.map (C : K →+* CoordPolynomial K (sevenSlotDepth (m + 1))) y l) := by
  refine ⟨HasWittDegreeBound.constantLift (algebraMap_mem_translateFiltration_zero y) (y l), ?_⟩
  simpa [sevenSlotDepth_of_ne_six hl, hl'] using sub_const_vanishing_degree_bound (dep := sevenSlotDepth (m + 1)) (n :=
      m + 1) one2 y l (m := m)
    (by rw [sevenSlotDepth_of_ne_six hl]; omega)

theorem scaleEta_translated_bound (z : Fin 3 → ℤ) (k : Fin 2) :
    HasWittDegreeBound (vanishingFiltration (sevenSlotDepth (m + 1)) K (m + 1) one2 (integerWittPoint p K (sig v e z)))
        (-1) m (etaOfScale p K m v e k) := by
  set y := integerWittPoint p K (sig v e z) with hy
  have h1 := variable_controlled_by_constant (m := m) y (rootSlot_ne_six k) (rootSlot_mem_active k)
  have h2 := sig_rootSlot_controlled v e (translateFiltration_monotone y) (fun i => variable_controlled_by_constant (m :=
      m) y (choice_ne_six v i) (choice_mem_active v i)) k
  have h3 := (h1.sub2 h2).diff
  have h4 : pulledSignature v e (CoordinateFamily.map (C : K →+* CoordPolynomial K (sevenSlotDepth (m + 1))) y) k =
      CoordinateFamily.map (C : K →+* CoordPolynomial K (sevenSlotDepth (m + 1))) y (selectedCoordinates k) := by
    rw [hy, CoordinateFamily.map_integer_family]
    have := map_pulledSignature v e (Int.castRingHom (WittVector p (CoordPolynomial K (sevenSlotDepth (m + 1))))) (sig v e z) k
    rw [pulledSignature_sig] at this
    exact this.symm
  rw [pulledSignature] at h4
  rwa [h4, sub_self, sub_zero] at h3

theorem ev_eq_sum_deriv_mul (P : CoordPolynomial K (constantDepth 2 (m + 1))) :
    ev K _ (fun k => wittVariables p (sevenSlotDepth (m + 1)) K (selectedCoordinates k)) P = ∑ I ∈ (wittAdditionPullback p _ K P).support,
      coordLevel K m v (ev K _ (localJetTuple p K m v e) (D p K I P)) * ev K _ (etaOfScale p K m v e) (monomial I 1) := by
  have : (fun k => wittVariables p (sevenSlotDepth (m + 1)) K (selectedCoordinates k)) =
      pulledSignature v e (wittVariables p (sevenSlotDepth (m + 1)) K) + etaOfScale p K m v e := by
    funext k; simp [etaOfScale]
  rw [this, ev_add_taylor _ _ P subset_rfl]
  simp only [embed_ev_localJet]

theorem deriv_term_mem_weightAtMost {P : CoordPolynomial K (constantDepth 2 (m + 1))} {δ : ℝ} (hδ :
    P ∈ weightAtMost p _ K 1 δ) (I : WittMultiIndex (constantDepth 2 (m + 1))) :
    coordLevel K m v (ev K _ (localJetTuple p K m v e) (D p K I P)) * ev K _ (etaOfScale p K m v e) (monomial I 1) ∈
      weightAtMost p (sevenSlotDepth (m + 1)) K 1 ((e + 1) * δ) := by
  classical
  have h1 := ev_mem_degreeSubmodule (sevenSlotDepth_le m) (pulledSignature_degree_bound v e) (deriv_mem_weightedDegLe I hδ)
  have hI : (monomial I 1 : CoordPolynomial K (constantDepth 2 (m + 1))) ∈ weightAtMost p _ K 1 (indexWeight p 1 I) :=
    mem_weightAtMost_iff.2 fun a ha => by rw [Finset.mem_singleton.1 (support_monomial_subset ha)]
  have h2 := ev_mem_degreeSubmodule (sevenSlotDepth_le m) (scaleEta_degree_bound v e) hI
  rw [embed_ev_localJet]
  convert mul_mem_weightAtMost h1 h2 using 2
  push_cast; ring

theorem scaleEta_monomial_mem_translatedAbove (z : Fin 3 → ℤ) {θ : ℝ} {I : WittMultiIndex (constantDepth 2 (m +
    1))} (hI : θ < indexWeight p 1 I) :
    ev K _ (etaOfScale p K m v e) (monomial I 1) ∈ translatedWeightAbove _ K (integerWittPoint p K (sig v e z))
        (indicatorWeight2 one2) θ :=
  mem_weightAbove_of_atLeast (translate_ev_monomial_mem_weightAtLeast (sevenSlotDepth_le m) (scaleEta_translated_bound v e z) I) hI

end AuxiliaryTheory.CoordinateModels.WittPolynomials.SevenSlotEmbedding
