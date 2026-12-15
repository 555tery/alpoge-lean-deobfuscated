/- Reading edition
Defines a primitive recursive size bound for certificate instances and establishes
estimates for list entries, polynomial products, and products of variable powers.
-/

import P.Arithmetic.C.CertificateJacobianFormExpansions

noncomputable section

namespace ArithmeticCore.SearchHeights2.CertificateHeightBoundStep

open MvPolynomial V.SchemeSetting2 V.Vojta

theorem primrec_list_map_sum {α β : Type} [Primcodable α] [Primcodable β] {f : α → List β} {g : α → β → ℕ}
    (hf : Primrec f) (hg : Primrec₂ g) : Primrec fun a => ((f a).map (g a)).sum := by
  have hh : Primrec₂ fun (a : α) (p : β × ℕ) => g a p.1 + p.2 :=
    Primrec.nat_add.comp (hg.comp Primrec.fst (Primrec.fst.comp Primrec.snd)) (Primrec.snd.comp Primrec.snd)
  have h := Primrec.list_foldr hf (Primrec.const 0) hh
  refine h.of_eq fun a => ?_
  induction f a with
  | nil => rfl
  | cons b l ih => simp [ih]

theorem primrec_size : Primrec size :=
  primrec_list_map_sum Primrec.id
    (Primrec.succ.comp (Primrec.list_length.comp (Primrec.snd.comp Primrec.snd)))

def certificateSize (a : List ℕ × Certificate) : ℕ :=
  a.2.2.1.length + a.2.2.2.2.1 + a.1.length + 1 + size a.2.1 + (a.2.2.2.1.map size).sum +
    (a.2.2.2.2.2.1.map fun u => size u.1 + size u.2).sum + a.1.length * a.2.2.2.2.1

theorem primrec_instance_size_bound : Primrec certificateSize := by
  have c1 : Primrec fun a : List ℕ × Certificate => a.2.2.1 := Primrec.fst.comp (Primrec.snd.comp Primrec.snd)
  have c2 : Primrec fun a : List ℕ × Certificate => a.2.2.2 := Primrec.snd.comp (Primrec.snd.comp Primrec.snd)
  have cutBoxAtSix : Primrec fun a : List ℕ × Certificate => a.2.2.2.1 := Primrec.fst.comp c2
  have cm : Primrec fun a : List ℕ × Certificate => a.2.2.2.2.1 := Primrec.fst.comp (Primrec.snd.comp c2)
  have cf : Primrec fun a : List ℕ × Certificate => a.2.2.2.2.2.1 :=
    Primrec.fst.comp (Primrec.snd.comp (Primrec.snd.comp c2))
  have hCard7 : Primrec fun a : List ℕ × Certificate => a.1.length := Primrec.list_length.comp Primrec.fst
  have hQ : Primrec fun a : List ℕ × Certificate => (a.2.2.2.1.map size).sum :=
    primrec_list_map_sum cutBoxAtSix (primrec_size.comp Primrec.snd)
  have hF : Primrec fun a : List ℕ × Certificate => (a.2.2.2.2.2.1.map fun u => size u.1 + size u.2).sum :=
    primrec_list_map_sum cf (Primrec.nat_add.comp (primrec_size.comp (Primrec.fst.comp Primrec.snd))
      (primrec_size.comp (Primrec.snd.comp Primrec.snd)))
  have hD : Primrec fun a : List ℕ × Certificate => size a.2.1 := primrec_size.comp (Primrec.fst.comp Primrec.snd)
  unfold certificateSize
  exact Primrec.nat_add.comp (Primrec.nat_add.comp (Primrec.nat_add.comp (Primrec.nat_add.comp
    (Primrec.nat_add.comp (Primrec.nat_add.comp (Primrec.nat_add.comp (Primrec.list_length.comp c1) cm) hCard7)
      (Primrec.const 1)) hD) hQ) hF) (Primrec.nat_mul.comp hCard7 cm)

theorem map_getD_le_sum {α : Type} (l : List α) (d : α) (f : α → ℕ) (hd : f d = 0) (j : ℕ) :
    f (l.getD j d) ≤ (l.map f).sum := by
  by_cases h : j < l.length
  · rw [List.getD_eq_getElem _ _ h]
    exact List.le_sum_of_mem (List.mem_map.2 ⟨_, List.getElem_mem h, rfl⟩)
  · rw [List.getD_eq_default _ _ (not_lt.1 h), hd]
    exact Nat.zero_le _

section Bounds

variable (hB : PolynomialBoundProperties) {σ : Type}
include hB

theorem bounded_mono224 {g g' : ℕ} {P : MvPolynomial σ ℤ} (h : g ≤ g') (hP : Bounded2 g P) : Bounded2 g' P :=
  (hB σ σ g g' P 0).1 h hP

theorem bounded_one (g : ℕ) : Bounded2 g (1 : MvPolynomial σ ℤ) := by
  have := (hB σ σ g g 0 0).2.2.2.1 1 (by simpa using Nat.one_le_two_pow)
  simpa using this

theorem bounded_mul66 {g g' : ℕ} {P Q : MvPolynomial σ ℤ} (hP : Bounded2 g P) (hQ : Bounded2 g' Q) :
    Bounded2 (g + g') (P * Q) :=
  (hB σ σ g g' P Q).2.2.2.2.2.2.1 hP hQ

theorem bounded_prod_X_pow {ι : Type} (s : Finset ι) (v : ι → σ) (m : ℕ) :
    Bounded2 (s.card * m) (∏ i ∈ s, (X (v i) : MvPolynomial σ ℤ) ^ m) := by
  have hX : ∀ i, Bounded2 m ((X (v i) : MvPolynomial σ ℤ) ^ m) := fun i => by
    simpa using (hB σ σ 1 1 (X (v i)) 0).2.2.2.2.2.2.2.1 ((hB σ σ 1 1 0 0).2.2.1 (v i)) m
  exact ((hB σ ι m m 0 0).2.2.2.2.2.2.2.2.2.2.2.2.1 s _ fun i _ => hX i).2

end Bounds

end ArithmeticCore.SearchHeights2.CertificateHeightBoundStep
