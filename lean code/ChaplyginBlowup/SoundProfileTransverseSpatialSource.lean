import ChaplyginBlowup.SoundProfileLongitudinalityAfterTransverse

/-! In the transverse force the time rate of the longitudinal scalar
cancels, and the slow equation for the actual mean removes its linear term. -/

noncomputable section

open Set ContinuousLinearMap
open scoped ContDiff
namespace ChaplyginBlowup.Acoustic

open Angle

set_option maxHeartbeats 5100000 in
theorem profile_transverseRemainder_eq_spatialSource {p : ℝ}
    {O : Set SpaceTime} (hO : IsOpen O) (v m : SpaceTime → Space) (c : SpaceTime → ℝ)
    (M : SpaceTime → SoundState) (ell sigma : SpaceTime × ℝ → ℝ) (G R : SoundProfile) :
    let Ω := O ×ˢ (univ : Set ℝ)
    let Z (z : SpaceTime) : SoundState := (v z,c z)
    let mean (w : SpaceTime × ℝ) := M w.1
    let P (w : SpaceTime × ℝ) : SoundState := (ell w • m w.1,sigma w)
    DifferentiableOn ℝ v O → DifferentiableOn ℝ c O → DifferentiableOn ℝ M O →
    DifferentiableOn ℝ m O → DifferentiableOn ℝ ell Ω → DifferentiableOn ℝ sigma Ω →
    (∀ z ∈ O, m z ≠ 0) →
    (∀ z ∈ O, materialDerivative v m z = -(velocityJacobian v z).adjoint (m z)) →
    EqOn R (fun w => profileLinearized Z (fun a => mean a+P a) w+G w) Ω →
    (∀ w ∈ Ω, profileLinearized Z mean w = -averageOf p (fun θ => G (w.1,θ))) →
    ∀ w ∈ Ω, let z := w.1
      let A := velocityJacobian v z
      phaseTransverse (m z) (R w).fst = phaseTransverse (m z)
        (ell w • (A-A.adjoint) (m z)-spatialGradient (fun y => c y*sigma (y,w.2)) z +
          (G w).fst - (averageOf p (fun θ => G (z,θ))).fst) := by
  intro Ω Z mean P hv hc hM hm hell hs hNz hMove hR hMean w hw z A
  let Ωopen := hO.prod (isOpen_univ : IsOpen (univ : Set ℝ))
  have hbase : MapsTo (Prod.fst : SpaceTime × ℝ → SpaceTime) Ω O := fun _ h => h.1
  have hMeanDiff : DifferentiableOn ℝ mean Ω := hM.comp differentiable_fst.differentiableOn hbase
  have hPDiff : DifferentiableOn ℝ P Ω :=
    (hell.smul (hm.comp differentiable_fst.differentiableOn hbase)).prodMk hs
  have hOrder : (fun a => P a+mean a) = fun a => mean a+P a := by
    funext a
    exact add_comm _ _
  have hRead : EqOn R (fun w => profileLinearized Z (fun a => P a+mean a) w+G w) Ω := by
    rw [hOrder]
    exact hR
  have hSplit := eqOn_profileRemainder_increment_of_readouts hO Z P mean G
    (fun w => profileLinearized Z P w+G w) R hPDiff hMeanDiff (fun _ _ => rfl) hRead hw
  have hzN := hO.mem_nhds hw.1
  have hwN := Ωopen.mem_nhds hw
  have hEll : DifferentiableAt ℝ (fun y : SpaceTime => ell (y,w.2)) z :=
    ((hell w hw).differentiableAt hwN).comp z (differentiableAt_id.prodMk (differentiableAt_const _))
  have hP := profileLinearized_eq_slice (V := P) ((hv z hw.1).differentiableAt hzN)
    ((hc z hw.1).differentiableAt hzN) ((hPDiff w hw).differentiableAt hwN)
  have hProj := phaseTransverse_longitudinal_profile (v := v) (c := c) (z := z)
    (l := fun y => ell (y,w.2)) (s := fun y => sigma (y,w.2))
    (hNz z hw.1) ((hm z hw.1).differentiableAt hzN) hEll (hMove z hw.1)
  have hPC : phaseTransverse (m z) (profileLinearized Z P w).fst = phaseTransverse (m z)
      (ell w • (A-A.adjoint) (m z)-spatialGradient (fun y => c y*sigma (y,w.2)) z) := by
    change phaseTransverse (m z) (profileLinearized (fun y => (v y,c y)) P (z,w.2)).fst = _
    rw [hP]
    exact hProj
  have hRSplit : R w = profileLinearized Z P w+G w-averageOf p (fun θ => G (z,θ)) := by
    refine hSplit.trans ?_
    change profileLinearized Z P w+G w+profileLinearized Z mean w = _
    rw [hMean w hw,sub_eq_add_neg]
  simp only [hRSplit,Prod.fst_sub,Prod.fst_add,map_sub,map_add,hPC]

end ChaplyginBlowup.Acoustic
