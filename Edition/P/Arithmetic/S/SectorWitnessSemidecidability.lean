/- Reading edition
Defines witnesses of certificates, exclusion lists and a nonvanishing polynomial, the
constraints they must satisfy, and proves via definability closures that existence of a
valid witness is recursively enumerable.
-/

import P.Arithmetic.F.FiniteCoordinatePolynomialTransfer

noncomputable section

namespace ArithmeticCore.SearchHeights2

open MvPolynomial V.SchemeSetting2 V.Vojta Computable

namespace UnimodularSectorStep

abbrev SearchInput : Type := ((ℕ × List SearchProcedure2) × List ℕ × List SearchProcedure2) × ℕ

abbrev SectorWitness : Type := List Certificate × List (List SearchProcedure2) × SearchProcedure2

def SurvivesExclusions (N : ℕ) (T : List ℕ) (Q : List SearchProcedure2) (cs : List Certificate) (IsUnipotentStable : List (List SearchProcedure2)) (η : ℕ → ℂ) :
    Prop :=
  HasCoordinateRelations N T Q η ∧ (∀ L ∈ IsUnipotentStable, ∃ U ∈ L, ¬ ev N U η = 0) ∧ ∀ c ∈ cs, ¬ c.IsValidCertificate N T η

def IsDegenerateSolution (N : ℕ) (E : List SearchProcedure2) (T : List ℕ) (Q : List SearchProcedure2) (IsUnipotentStable : List (List SearchProcedure2)) (x : ℕ → ℂ) : Prop :=
  HasAuxiliarySolution E x ∧ HasCoordinateRelations N T Q x ∧ ∃ L ∈ IsUnipotentStable, ∀ U ∈ L, ev N U x = 0

def IsValidSearchWitness (σ : List ℕ × Certificate → ℕ) (y : SearchInput × SectorWitness) : Prop :=
  (∀ c ∈ y.2.1, σ (y.1.1.2.1, c) ≤ y.1.2) ∧ size y.2.2.2 ≤ y.1.2 ∧
  ¬ y.2.2.2.val (selectCoordinates (List.range y.1.1.2.1.length) (X : ℕ → MvPolynomial ℕ ℤ)) = 0 ∧
  (∀ η, SurvivesExclusions y.1.1.1.1 y.1.1.2.1 y.1.1.2.2 y.2.1 y.2.2.1 η → ¬ SelectedAlgebraicIndependent y.1.1.2.1 η) ∧
  ∀ x, ¬ (IsDegenerateSolution y.1.1.1.1 y.1.1.1.2 y.1.1.2.1 y.1.1.2.2 y.2.2.1 x ∧ ¬ y.2.2.2.val (selectCoordinates y.1.1.2.1 x) = 0)


instance instPrimcodableCertificate : Primcodable Certificate := inferInstance

instance instPrimcodableWitness : Primcodable SectorWitness := inferInstance

instance instPrimcodableInputWitness : Primcodable (SearchInput × SectorWitness) := inferInstance

variable {α : Type} [Primcodable α]

lemma definable_ev (hT : DefinableFunctionClosure) {n : α → ℕ} {U : α → SearchProcedure2} (hn : Computable n) (hU : Computable U) :
    HasDefinableGraph fun a x => ev (n a) (U a) x :=
  hT.val (c := U) (φ := fun (p : α × ℕ) x => selectCoordinates (List.range (n p.1)) (fun i => x i) p.2) hU
    (hT.pick (T := fun a => List.range (n a)) (ψ := fun (p : α × ℕ) x => x p.2)
      (Primrec.list_range.to_comp.comp hn) (hT.var (f := fun p : α × ℕ => p.2) snd))

lemma definable_val_select (hT : DefinableFunctionClosure) {T : α → List ℕ} {U : α → SearchProcedure2} (hT' : Computable T) (hU : Computable U) :
    HasDefinableGraph fun a x => (U a).val (selectCoordinates (T a) x) :=
  hT.val (c := U) (φ := fun (p : α × ℕ) x => selectCoordinates (T p.1) (fun i => x i) p.2) hU
    (hT.pick (T := T) (ψ := fun (p : α × ℕ) x => x p.2) hT' (hT.var (f := fun p : α × ℕ => p.2) snd))

lemma decidable_eq_zero (hT : DefinableFunctionClosure) {φ : α → (ℕ → ℂ) → ℂ} (h : HasDefinableGraph φ) :
    IsDecidableDiophantine fun a x => φ a x = 0 := by
  simpa using hT.eq h (hT.int (f := fun _ : α => (0 : ℤ)) (const 0))

lemma diophantine_rootSystem (hD : DiophantineRelationClosure) (hV : CertificateDefinability) :
    IsDiophantineRel fun (y : SearchInput × SectorWitness) η => HasCoordinateRelations y.1.1.1.1 y.1.1.2.1 y.1.1.2.2 η :=
  hD.comp hV.2.1 (f := fun y : SearchInput × SectorWitness => ((y.1.1.1.1, y.1.1.2.1), y.1.1.2.2))
    (v := fun p : (SearchInput × SectorWitness) × ℕ => p.2)
    (((fst.comp (fst.comp (fst.comp fst))).pair (fst.comp (snd.comp (fst.comp fst)))).pair
      (snd.comp (snd.comp (fst.comp fst)))) snd

lemma diophantine_survivesExclusions (hD : DiophantineRelationClosure) (hT : DefinableFunctionClosure) (hV : CertificateDefinability) :
    IsDiophantineRel fun (y : SearchInput × SectorWitness) η => SurvivesExclusions y.1.1.1.1 y.1.1.2.1 y.1.1.2.2 y.2.1 y.2.2.1 η := by
  have hN : Computable fun y : SearchInput × SectorWitness => y.1.1.1.1 := fst.comp (fst.comp (fst.comp fst))
  have hTLeSq : Computable fun y : SearchInput × SectorWitness => y.1.1.2.1 := fst.comp (snd.comp (fst.comp fst))
  have hU : IsDiophantineRel fun (y : SearchInput × SectorWitness) η => ∀ L ∈ y.2.2.1, ∃ U ∈ L, ¬ ev y.1.1.1.1 U η = 0 :=
    hD.all (l := fun y : SearchInput × SectorWitness => y.2.2.1) (hD.any (l := fun p : (SearchInput × SectorWitness) × List SearchProcedure2 => p.2)
      (decidable_eq_zero hT (definable_ev hT (n := fun q : ((SearchInput × SectorWitness) × List SearchProcedure2) × SearchProcedure2 => q.1.1.1.1.1.1)
        (U := fun q => q.2) (hN.comp (fst.comp fst)) snd)).2 snd) (fst.comp (snd.comp snd))
  have hc : IsDiophantineRel fun (y : SearchInput × SectorWitness) η => ∀ c ∈ y.2.1, ¬ c.IsValidCertificate y.1.1.1.1 y.1.1.2.1 η :=
    hD.all (l := fun y : SearchInput × SectorWitness => y.2.1) (hD.comp hV.1.2
      (f := fun p : (SearchInput × SectorWitness) × Certificate => ((p.1.1.1.1.1, p.1.1.1.2.1), p.2))
      (v := fun p : ((SearchInput × SectorWitness) × Certificate) × ℕ => p.2) (((hN.comp fst).pair (hTLeSq.comp fst)).pair snd) snd)
      (fst.comp snd)
  exact hD.and (diophantine_rootSystem hD hV) (hD.and hU hc)

lemma diophantine_degenerate (hD : DiophantineRelationClosure) (hT : DefinableFunctionClosure) (hV : CertificateDefinability) :
    IsDiophantineRel fun (y : SearchInput × SectorWitness) x => IsDegenerateSolution y.1.1.1.1 y.1.1.1.2 y.1.1.2.1 y.1.1.2.2 y.2.2.1 x := by
  have hN : Computable fun y : SearchInput × SectorWitness => y.1.1.1.1 := fst.comp (fst.comp (fst.comp fst))
  have hS : IsDiophantineRel fun (y : SearchInput × SectorWitness) x => HasAuxiliarySolution y.1.1.1.2 x :=
    ⟨fun y => y.1.1.1.2, snd.comp (fst.comp (fst.comp fst)), fun _ _ => Iff.rfl⟩
  have hU : IsDiophantineRel fun (y : SearchInput × SectorWitness) x => ∃ L ∈ y.2.2.1, ∀ U ∈ L, ev y.1.1.1.1 U x = 0 :=
    hD.any (l := fun y : SearchInput × SectorWitness => y.2.2.1) (hD.all (l := fun p : (SearchInput × SectorWitness) × List SearchProcedure2 => p.2)
      (decidable_eq_zero hT (definable_ev hT (n := fun q : ((SearchInput × SectorWitness) × List SearchProcedure2) × SearchProcedure2 => q.1.1.1.1.1.1)
        (U := fun q => q.2) (hN.comp (fst.comp fst)) snd)).1 snd) (fst.comp (snd.comp snd))
  exact hD.and hS (hD.and (diophantine_rootSystem hD hV) hU)

lemma rePred_exists_witness (hC : SignedPolynomialCorrectness) (hCProp : PolyFamilyClosure) (hD : DiophantineRelationClosure) (hT : DefinableFunctionClosure) (hE : REPredClosure)
    (hEStep : EmptinessSemidecidable) (hV : CertificateDefinability) {σ : List ℕ × Certificate → ℕ} (hσ : Computable σ) :
    REPred fun z : SearchInput => ∃ w : SectorWitness, IsValidSearchWitness σ (z, w) := by
  have hTLeSq : Computable fun y : SearchInput × SectorWitness => y.1.1.2.1 := fst.comp (snd.comp (fst.comp fst))
  have hs : Computable fun y : SearchInput × SectorWitness => y.1.2 := snd.comp fst
  have hDAux2 : Computable fun y : SearchInput × SectorWitness => y.2.2.2 := snd.comp (snd.comp snd)
  obtain ⟨_, hle⟩ := Primrec.nat_le
  obtain ⟨_, hlt⟩ := Primrec.nat_lt
  have h1 : REPred fun y : SearchInput × SectorWitness => ∀ c ∈ y.2.1, σ (y.1.1.2.1, c) ≤ y.1.2 :=
    hE.all (l := fun y : SearchInput × SectorWitness => y.2.1)
      (P := fun p : (SearchInput × SectorWitness) × Certificate => σ (p.1.1.1.2.1, p.2) ≤ p.1.1.2) (ComputablePred.to_re ⟨inferInstance,
      (hle.to_comp.comp ((hσ.comp ((hTLeSq.comp fst).pair snd)).pair (hs.comp fst))).of_eq
        fun _ => decide_eq_decide.2 Iff.rfl⟩) (fst.comp snd)
  have h2 : REPred fun y : SearchInput × SectorWitness => size y.2.2.2 ≤ y.1.2 :=
    ComputablePred.to_re (p := fun y : SearchInput × SectorWitness => size y.2.2.2 ≤ y.1.2) ⟨inferInstance, (hle.to_comp.comp ((hCProp.size.comp hDAux2).pair hs)).of_eq
      fun _ => decide_eq_decide.2 Iff.rfl⟩
  have hPairMap : IsComputablePolyFamily fun y : SearchInput × SectorWitness =>
      y.2.2.2.val (selectCoordinates (List.range y.1.1.2.1.length) (X : ℕ → MvPolynomial ℕ ℤ)) := by
    have hlt' : ComputablePred fun p : (SearchInput × SectorWitness) × ℕ => p.2 < p.1.1.1.2.1.length :=
      ⟨inferInstance, (hlt.to_comp.comp (snd.pair (list_length.comp (hTLeSq.comp fst)))).of_eq
        fun _ => decide_eq_decide.2 Iff.rfl⟩
    obtain ⟨c, hc, hcSpec⟩ := hCProp.subst (p := fun y : SearchInput × SectorWitness => y.2.2.2.val X) ⟨fun y => y.2.2.2, hDAux2, fun _ => rfl⟩
      (hCProp.ite hlt' (hCProp.var (f := fun p : (SearchInput × SectorWitness) × ℕ => p.2) snd) (hCProp.int (f := fun _ => (0 : ℤ)) (const 0)))
    refine ⟨c, hc, fun y => (hcSpec y).trans ?_⟩
    have key := (hC y.2.2.2 []).2.2.2.2.2.1 (MvPolynomial ℕ ℤ) (selectCoordinates (List.range y.1.1.2.1.length) X)
    dsimp only
    rw [key]
    congr 2
    funext i
    rw [representativeOrZero_range]
    simp
  have h3 : REPred fun y : SearchInput × SectorWitness =>
      ¬ y.2.2.2.val (selectCoordinates (List.range y.1.1.2.1.length) (X : ℕ → MvPolynomial ℕ ℤ)) = 0 :=
    ComputablePred.to_re (hCProp.isZero hPairMap).not
  have h4 := (hEStep _ _ (diophantine_survivesExclusions hD hT hV)).2 _ hTLeSq
  have h5 := (hEStep _ _ (hD.and (diophantine_degenerate hD hT hV) (decidable_eq_zero hT (definable_val_select hT hTLeSq hDAux2)).2)).1
  exact hE.ex (hE.and h1 (hE.and h2 (hE.and h3 (hE.and h4 h5))))

end UnimodularSectorStep

end ArithmeticCore.SearchHeights2
