/- Reading edition
Combines auxiliary set and height estimates with monotonicity of polynomial and algebraic
size bounds to obtain coordinate bounds for a lifted growth function.
-/

module
public import P.Vojta.A.AlgebraicSizeEstimateAssembly

@[expose] public section

namespace ArithmeticCore.V.Vojta
open MvPolynomial

private theorem bounded_mono61 {σ : Type} {g g' : ℕ} {P : MvPolynomial σ ℤ} (h : g ≤ g')
    (hP : Bounded2 g P) : Bounded2 g' P :=
  ⟨hP.1.trans h, hP.2.trans (Nat.pow_le_pow_right two_pos h)⟩

private theorem bounded_X {σ : Type} {g : ℕ} (hg : 1 ≤ g) (i : σ) :
    Bounded2 g (X i : MvPolynomial σ ℤ) := by
  refine ⟨(totalDegree_X i).le.trans hg, ?_⟩
  classical
  simp only [support_X, Finset.sum_singleton, coeff_X]
  exact Nat.one_le_two_pow

private theorem algOfSize_mono17 {τ K : Type} [CommRing K] {g g' : ℕ} {y : τ → K} {x : K}
    (h : g ≤ g') (hx : AlgOfSize2 g y x) : AlgOfSize2 g' y x := by
  obtain ⟨H, hH, hb, hz⟩ := hx
  exact ⟨H, hH, bounded_mono61 h hb, hz⟩

namespace Size2

private theorem growth_le_of_lift {G G' : ℕ → ℕ} (h : Lift G G') (b : ℕ) : G b ≤ G' b := by
  have hle : ∀ c, c ≤ G c := fun c =>
    (Nat.le_add_right c 2).trans ((Nat.le_self_pow (by omega) _).trans (h.1.2 c))
  exact (h.1.1.monotone_iterate_of_le_map (hle b) (by norm_num : 1 ≤ 99)).trans (h.2 b)

theorem coordinate_size_bounds_of_lift : RegularSystemBoundOfDependence := by
  classical
  intro G G' hG hGNe hHeightEstimates g ι F _ _ _ T ρ x hcard hρ hx l
  have hg : 1 ≤ g := (Fintype.card_pos_iff.2 ⟨l⟩).trans_le hcard
  have hf : ∀ o : Option ι,
      Bounded2 g ((fun o : Option ι => o.elim (X l) fun i => if i ∈ T then X i else ρ i) o) := by
    rintro (_ | i)
    · exact bounded_X hg l
    · dsimp only [Option.elim]
      split_ifs with hi
      · exact bounded_X hg i
      · exact hρ i hi
  have h := hGNe ι F T ρ x (X l) (G g) hx (hHeightEstimates g ι _ hcard hf)
  rw [aeval_X] at h
  exact algOfSize_mono17 (growth_le_of_lift hG g) h

end Size2
end ArithmeticCore.V.Vojta
