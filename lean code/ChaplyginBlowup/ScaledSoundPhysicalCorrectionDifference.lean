import ChaplyginBlowup.ScaledSlabSobolevBaseTrace
import ChaplyginBlowup.ConjugatingWeight

/-! The representative controlled by the correction norm is the difference
of the exact and approximate physical fields on each closed time slice. -/

noncomputable section

open Set Filter MeasureTheory
namespace ChaplyginBlowup.Acoustic

open TimeSobolev

set_option maxHeartbeats 8500000 in
theorem physicalSoundCorrection_eq_sub_of_baseTrace {T freq a R : ℝ}
    (hT : 0 ≤ T) (hf : 0 < freq) (b : ℕ)
    (base w : ScaledSoundCorrectionSpace hT hf b)
    (uExact uBase uCorrection : Icc (0:ℝ) T → Space → AcousticFibre)
    (hExact : ∀ t, Continuous (uExact t)) (hBase : ∀ t, Continuous (uBase t))
    (hCorrection : ∀ t, Continuous (uCorrection t)) :
    let Z := scaledSlabSobolevBaseTrace (E := AcousticFibre) hT hf 2 b
    let χ := conjugatingWeight a R
    (∀ t, (Z (base+w) t : Space → AcousticFibre) =ᵐ[volume] fun x => χ x • uExact t x) →
    (∀ t, (Z base t : Space → AcousticFibre) =ᵐ[volume] fun x => χ x • uBase t x) →
    (∀ t, (Z w t : Space → AcousticFibre) =ᵐ[volume] fun x => χ x • uCorrection t x) →
    ∀ t x, uCorrection t x = uExact t x-uBase t x := by
  intro Z χ hExactRep hBaseRep hCorrRep t
  have hAdd : Z (base+w) t = Z base t+Z w t :=
    congrArg (fun U : Trace T EnergySpace => U t) (Z.map_add base w)
  have hSum : ∀ᵐ x ∂(volume : Measure Space), uExact t x = uBase t x+uCorrection t x := by
    have hExactAt := hExactRep t
    rw [hAdd] at hExactAt
    filter_upwards [hExactAt,hBaseRep t,hCorrRep t,Lp.coeFn_add (Z base t) (Z w t)] with x hE hB hC hA
    have h : χ x • uExact t x = χ x • uBase t x+χ x • uCorrection t x := hE.symm.trans (hA.trans (congrArg₂ (·+·) hB hC))
    rw [← smul_add] at h
    have hInv := congrArg (fun y : AcousticFibre => (χ x)⁻¹ • y) h
    have hχ : χ x ≠ 0 := (conjugatingWeight_pos a R x).ne'
    simpa only [smul_smul,inv_mul_cancel₀ hχ,one_smul] using hInv
  have h := Measure.eq_of_ae_eq hSum (hExact t) ((hBase t).add (hCorrection t))
  intro x
  have hx : uExact t x = uBase t x+uCorrection t x := congrFun h x
  rw [hx,add_sub_cancel_left]

end ChaplyginBlowup.Acoustic
