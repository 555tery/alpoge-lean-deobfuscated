/- Reading edition
Establishes the local package of properties for nonarchimedean maximal-minor norms of
matrices, including multiplicativity under right multiplication and positivity on linearly
independent columns.
-/

import P.Varieties.A.AdelicSlopesAndInvariants
import P.Varieties.U.UnimodularTensorNormInvariance

open Matrix

namespace ProjectiveVarieties2.K

theorem local_minor_norm_properties : Local2 := by
  intro L ι σ Λ _ _ _ _ _ v hAtom
  refine ⟨fun k S h => ⟨fun u => ⟨(iSup_congr fun I => congrArg v (ValMinor.det_mul_submatrix k S I)).trans (ValMinor.iSup_tensor_unimodular_eq hAtom u.1 u.2 fun J : σ → ι => (S.submatrix J id).det), ValMinor.inv_unimodular hAtom u.1 u.2,
    fun m x => ValMinor.iSup_tensor_unimodular_eq hAtom u.1 u.2 x⟩, ?_, fun l => ?_, fun f z => ?_⟩, fun F κ n g b m => ?_⟩
  · refine Eq.trans (iSup_congr fun I => ?_) (Real.iSup_mul_of_nonneg (v.nonneg h.det) fun I : σ → ι => v (S.submatrix I id).det).symm
    rw [← map_mul, ← det_mul]
    rfl
  · obtain ⟨I, e⟩ := ValMinor.exists_nonzero_minor8 l
    exact (v.pos e).trans_le (le_ciSup (f := fun I : σ → ι => v (S.submatrix I id).det) (Finite.bddAbove_range _) I)
  · exact (Real.iSup_le (ValMinor.only z) (v.nonneg _)).antisymm (le_ciSup (f := fun I : σ → ι => v (S.submatrix I id).det) (Finite.bddAbove_range _) f)
  · obtain ⟨c, ⟨o, k, e, k1_2, k2⟩, z⟩ := ValMinor.exists_triangular_reduction (F := F) (κ := κ) hAtom n Finset.univ (fun i _ _ _ => Finset.mem_univ i) g (fun i j => ⟨m i j, b i j⟩)
      fun _ j u => (u (Finset.mem_univ j)).elim
    exact ⟨k, c, e, k2, fun i j => (k1_2 i j).2, fun i j => (o i j).2, fun i j => ⟨(k1_2 i j).1, (o i j).1, z i j⟩⟩

end ProjectiveVarieties2.K
