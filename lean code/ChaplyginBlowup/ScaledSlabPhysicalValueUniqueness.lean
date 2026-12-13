import ChaplyginBlowup.ScaledSlabSobolevGraph
import ChaplyginBlowup.ScaledSpatialJetBaseUniqueness
import ChaplyginBlowup.ScaledSlabTimeJetFirstUniqueness

/-! The physical time slices determine the whole scaled Sobolev graph. -/

noncomputable section

open Set
namespace ChaplyginBlowup.Acoustic

open Sobolev TimeSobolev

theorem scaledSlabSobolevValue_injective
    {K : Type*} [NormedAddCommGroup K] [InnerProductSpace ℝ K] [CompleteSpace K]
    {T freq : ℝ} (hT : 0 < T) (hf : 0 < freq) (q j : ℕ)
    (U V : scaledSlabSobolevGraph K hT.le hf q j)
    (h : ∀ t : Icc (0:ℝ) T,
      scaledSlabSobolevValue (K := K) hT.le hf q j t U =
        scaledSlabSobolevValue (K := K) hT.le hf q j t V) : U = V := by
  let H (i : Fin (q+1)) : Type _ := scaledSpatialJetGraph (K := K) freq (j-i.val)
  let L : ∀ i : Fin q, H i.castSucc →L[ℝ] H i.succ := slabSobolevSpatialStep K hf j q
  have h₀ : U.1 (0 : Fin (q+1)) = V.1 (0 : Fin (q+1)) := by
    apply ContinuousMap.ext
    intro t
    let u : scaledSpatialJetGraph (K := K) freq j := U.1 0 t
    let v : scaledSpatialJetGraph (K := K) freq j := V.1 0 t
    have hval : spatialJetRead freq j ⟨0,Fin.elim0⟩ u.1 =
        spatialJetRead freq j ⟨0,Fin.elim0⟩ v.1 := h t
    exact scaledSpatialJetGraph_eq_of_base hf j u v hval
  exact scaledSlabTimeJetGraph_eq_of_first (q := q) (H := H) hT hf.ne' L U V h₀

end ChaplyginBlowup.Acoustic
