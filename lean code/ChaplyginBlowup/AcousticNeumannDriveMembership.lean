import ChaplyginBlowup.JacobiOrdinarySolution
import ChaplyginBlowup.AcousticDriveLinearTrace

/-! The two drives of the particular acoustic solution selected by the
Neumann inverse belong to the original ordinary forcing spaces. -/

noncomputable section

open Filter MeasureTheory ContinuousLinearMap
open scoped ENNReal

namespace ChaplyginBlowup.Acoustic

open TimeSobolev

private theorem ordinaryMemLp_of_massSlabL2 {T κ : ℝ} (hκ : 0 < κ) {ρ : SpaceTime → ℝ}
    (hρ : ∀ᵐ z ∂slabVolume T, κ ≤ ρ z) (F : MassSlabL2 T ρ) :
    MemLp (F : SpaceTime → Space) 2 (slabVolume T) := by
  have hMeasure : ENNReal.ofReal κ • slabVolume T ≤ slabMassMeasure T ρ := by
    rw [slabMassMeasure]
    conv_lhs => rw [← withDensity_one (μ := slabVolume T),← withDensity_smul' _ _ ENNReal.ofReal_ne_top]
    apply withDensity_mono
    exact hρ.mono fun z hz => by simpa only [Function.comp_apply,Pi.smul_apply,Pi.one_apply,
      smul_eq_mul,mul_one] using ENNReal.ofReal_le_ofReal hz
  have hW := (Lp.memLp F).mono_measure hMeasure
  have hW' := hW.smul_measure (c := (ENNReal.ofReal κ)⁻¹) (by simp [hκ])
  rwa [smul_smul,ENNReal.inv_mul_cancel (by simp [hκ]) ENNReal.ofReal_ne_top,one_smul] at hW'

set_option maxHeartbeats 8500000 in
theorem neumannAcousticDrive_memLp
    {T κ : ℝ} (hκ : 0 < κ) {c ρ : SpaceTime → ℝ} {v : SpaceTime → Space}
    (hρ : ∀ᵐ z ∂slabVolume T, κ ≤ ρ z)
    (hc : MemLp (fun z => c z^2) ∞ (slabVolume T))
    (hv : MemLp (velocityJacobian v) ∞ (slabVolume T))
    (hγ : MemLp (relativeMassResidual ρ v) ∞ (slabVolume T))
    (D : JointL2 AcousticFibre (timeMeasure T) (volume : Measure Space))
    (H u : MassSlabL2 T ρ) :
    MemLp (fun z => c z^2*(D z).fst) 2 ((timeMeasure T).prod (volume : Measure Space)) ∧
      MemLp (ordinaryJacobiPressureForcing v ρ 0 H u) 2 ((timeMeasure T).prod (volume : Measure Space)) := by
  let fst := WithLp.fstL 2 ℝ ℝ Space
  have hD : MemLp (fun z => (D z).fst) 2 ((timeMeasure T).prod (volume : Measure Space)) :=
    fst.lipschitz.comp_memLp fst.map_zero (Lp.memLp D)
  have hc' := (slabVolume_eq_prod T) ▸ hc
  refine ⟨hD.mul' hc',?_⟩
  rw [← slabVolume_eq_prod]
  let u₀ : SpaceTime → Space := u
  let H₀ : SpaceTime → Space := H
  let γ := relativeMassResidual ρ v
  let A (z : SpaceTime) := velocityJacobian v z (u₀ z)
  have hu : MemLp u₀ 2 (slabVolume T) := ordinaryMemLp_of_massSlabL2 hκ hρ u
  have hH : MemLp H₀ 2 (slabVolume T) := ordinaryMemLp_of_massSlabL2 hκ hρ H
  have hEval : Continuous (fun e : (Space →L[ℝ] Space) × Space => e.1 e.2) :=
    continuous_fst.clm_apply continuous_snd
  have hM : AEStronglyMeasurable A (slabVolume T) :=
    hEval.comp_aestronglyMeasurable (hv.1.prodMk hu.1)
  have hA : MemLp A 2 (slabVolume T) :=
    MemLp.of_bilin (p := ∞) (q := 2) (r := 2) (fun M y => M y) 1 hv hu
      hM (Eventually.of_forall fun z => by rw [one_mul]; exact (velocityJacobian v z).le_opNNNorm (u₀ z))
  have hγu : MemLp (γ • u₀) 2 (slabVolume T) := hu.smul hγ
  have he : H₀-((A+A)-γ • u₀) = ordinaryJacobiPressureForcing v ρ 0 H u := by
    funext z
    change H₀ z-(A z+A z-γ z • u₀ z) = _
    simp only [A,γ,u₀,H₀,ordinaryJacobiPressureForcing,
      Pi.zero_apply,zero_smul,add_zero,sub_apply,add_apply,smul_apply]
    rw [← add_smul,add_halves]
    rfl
  rw [← he]
  exact hH.sub ((hA.add hA).sub hγu)

end ChaplyginBlowup.Acoustic
