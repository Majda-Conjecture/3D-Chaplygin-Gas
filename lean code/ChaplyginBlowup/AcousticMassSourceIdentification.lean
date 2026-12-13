import ChaplyginBlowup.AcousticMassSourceSplits
import ChaplyginBlowup.SymmetricPhysicalTesting
import ChaplyginBlowup.AcousticEnergyProjection
import ChaplyginBlowup.AcousticSymmetricCoefficient

/-! The potential from the acoustic evolution is the same canonical pressure
potential as the one used to split the actual vector force. -/

noncomputable section

open Set Filter MeasureTheory
open scoped ENNReal

namespace ChaplyginBlowup.Acoustic

open TimeSobolev Helmholtz

set_option maxHeartbeats 3100000 in
theorem IsMassSource.of_acousticEnergyForce {T : ℝ} {ρ : ℝ → Space → ℝ} {J : SpaceTime → Space}
    (F : TimeL2 T EnergySpace) (G : ℝ → SpatialL2) (S : Variables ℝ)
    (hS : S.Sobolev (timeMeasure T))
    (hQ : S.q = (fun z =>
      ((productL2Slices (E := AcousticFibre) (μ := timeMeasure T) (ν := (volume : Measure Space))).symm F z).snd))
    (hJ : ∀ᵐ t ∂timeMeasure T, (fun x => J (t,x)) =ᵐ[volume] G t)
    (hM : ∀ᵐ t ∂timeMeasure T, ∃ g : gradientSpace (volume : Measure Space),
      acousticVectorL2 (F t) = g.val ∧ SolvesMassEquation (ρ t) (G t) (potentialOf g,g.val)) :
    IsMassSource (timeMeasure T) ρ J S := by
  rw [IsMassSource]
  filter_upwards [hS.slices,hJ,hM,joint_representative_ae F] with t hSt hJt hMt hFt
  obtain ⟨k,hkQ,hkP⟩ := hSt
  obtain ⟨g,hg,hEq⟩ := hMt
  have hgQ : (fun x => S.q (t,x)) =ᵐ[volume] g.val := by
    filter_upwards [hFt,acousticVectorL2_ae (F t)] with x hFx hx
    have hxs : acousticVectorL2 (F t) x = ((F t) x).snd := by
      simpa only [WithLp.ofLp_snd] using hx
    exact (congrFun hQ (t,x)).trans
      ((congrArg (fun a : AcousticFibre => a.snd) hFx.symm).trans
        (hxs.symm.trans (congrArg (fun a : SpatialL2 => a x) hg)))
  have hk : k = g := Subtype.ext (Lp.ext (hkQ.symm.trans hgQ))
  refine ⟨G t,g,hEq,hJt,hgQ,?_⟩
  simpa only [hk] using hkP

end ChaplyginBlowup.Acoustic
