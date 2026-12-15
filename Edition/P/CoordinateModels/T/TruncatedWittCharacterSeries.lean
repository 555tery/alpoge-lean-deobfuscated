/- Reading edition
Constructs normalized coefficients making a truncated series product convert Witt addition
into multiplication for nilpotent parameters in characteristic p, and proves compatibility
with ring maps.
-/

module
public import P.CoordinateModels.W.WeightedWittCoordinatePolynomials
import P.CoordinateModels.T.TruncatedWittExponentialAdditivity

@[expose] public section

noncomputable section
namespace AuxiliaryTheory.CoordinateModels.WittPolynomials
open MvPolynomial

variable {p : ℕ} [Fact p.Prime]

def wittCharacterSeries (c : ℕ → ℕ) (n : ℕ) {S : Type} [CommRing S] (ξ : WittVector p S) (ν : S) : S :=
  ∏ k ∈ Finset.range n, ∑ i ∈ Finset.range (p ^ n), (c i : S) * (ξ.coeff k * ν ^ p ^ k) ^ i

variable (p) in
structure IsWittCharacterSequence (c : ℕ → ℕ) : Prop where
  zero : c 0 = 1
  one : c 1 = 1
  add : ∀ (S : Type) [CommRing S], (p : S) = 0 → ∀ (n : ℕ) (ν : S), ν ^ p ^ n = 0 → ∀ ξ η : WittVector p S,
    wittCharacterSeries c n (ξ + η) ν = wittCharacterSeries c n ξ ν * wittCharacterSeries c n η ν

theorem map_witt_character_series (c : ℕ → ℕ) (n : ℕ) {S S' : Type} [CommRing S] [CommRing S'] (f : S →+* S')
    (ξ : WittVector p S) (ν : S) : f (wittCharacterSeries c n ξ ν) = wittCharacterSeries c n (WittVector.map f ξ) (f ν) := by
  simp [wittCharacterSeries, WittVector.map_coeff]

theorem exists_witt_character_sequence : ∃ c, IsWittCharacterSequence p c := by
  obtain ⟨b, hBZero, hb1, hb⟩ := LogDerivSeries.exists_integral_artinHasse_coeffs p
  refine ⟨fun i => (PadicInt.toZMod (b i)).val, by simp [hBZero, ZMod.val_one], by simp [hb1, ZMod.val_one], ?_⟩
  intro S _ hS n ν hν ξ η
  let f : ℤ_[p] →+* S := (ZMod.castHom (ringChar.dvd hS) S).comp PadicInt.toZMod
  have hf (i : ℕ) : ((PadicInt.toZMod (b i)).val : S) = f (b i) := ZMod.natCast_val _
  simpa only [wittCharacterSeries, LogDerivSeries.truncWittExp,
      hf] using LogDerivSeries.truncWittExp_add_of_nilpotent hBZero (hb n) f hν ξ η

end AuxiliaryTheory.CoordinateModels.WittPolynomials
