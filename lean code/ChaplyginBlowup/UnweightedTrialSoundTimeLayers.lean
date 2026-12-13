import ChaplyginBlowup.ScaledSoundCorrectionPhysicalTimeJets
import ChaplyginBlowup.LagrangianFlow
import ChaplyginBlowup.SoundSymmetricEvolution
import ChaplyginBlowup.ScaledSoundCorrectionLowPhysical

/-! Identify the first unweighted time layer with the derivative of the
actual physical trial on the whole closed slab. -/

noncomputable section

open Set Filter MeasureTheory
open scoped ContDiff
namespace ChaplyginBlowup.Acoustic
open TimeSobolev

set_option maxHeartbeats 15500000 in
theorem exists_unweightedTrialSoundTimeLayers_of_weightedState
    {T a R : ℝ} (hT : 0 < T) (ha : 0 ≤ a) (hUpper : a ≤ (3:ℝ)/2) (hR : 1 ≤ R)
    (c : SpaceTime → ℝ) (v : SpaceTime → Space)
    (hc : ContDiff ℝ 1 c) (hv : ContDiff ℝ 1 v)
    (U : Fin 3 → List Space → Trace T EnergySpace)
    (hU : ∀ i k t, HasSpatialWeakDerivativesTo k (fun l => U i l t))
    (hUt : ∀ (i : Fin 2) l (t : Icc (0:ℝ) T), HasDerivWithinAt
      (traceExtension hT.le (U i.castSucc l)) (U i.succ l t) (Icc 0 T) t)
    (hRep : ∀ (t : Icc (0:ℝ) T), (U 0 [] t : Space → AcousticFibre) =ᵐ[volume]
      fun x => conjugatingWeight a R x • soundPerturbation v c (t,x)) :
    ∃ V : Fin 3 → List Space → Trace T EnergySpace,
      (∀ i k t, HasSpatialWeakDerivativesTo k (fun l => V i l t)) ∧
      (∀ (i : Fin 2) l (t : Icc (0:ℝ) T), HasDerivWithinAt
        (traceExtension hT.le (V i.castSucc l)) (V i.succ l t) (Icc 0 T) t) ∧
      (∀ (t : Icc (0:ℝ) T), (V 0 [] t : Space → AcousticFibre) =ᵐ[volume]
        fun x => soundPerturbation v c (t,x)) ∧
      (∀ (t : Icc (0:ℝ) T), (V 1 [] t : Space → AcousticFibre) =ᵐ[volume]
        fun x => fderiv ℝ (soundPerturbation v c) (t,x) (1,0)) ∧
      ∀ i n, ‖spatialSobolevTraceSize (V i) n‖ ≤
        (2:ℝ)^(2*n)*(2:ℝ)^(4*(n+1)^3)*‖spatialSobolevTraceSize (U i) n‖ := by
  let F := soundPerturbation v c
  let χ := conjugatingWeight a R
  obtain ⟨V,hV,hVRep,hVt,hLoss⟩ := exists_unweightedSoundTimeLayers hT.le ha hUpper hR 2 U hU hUt
  obtain ⟨u,_,huC,huT,huRep⟩ := exists_physicalTimeJets_of_weightedCorrectionLayers hT ha hUpper hR U hU hUt
  have hCanonical (i : Fin 3) (t : Icc (0:ℝ) T) :
      (V i [] t : Space → AcousticFibre) =ᵐ[volume] u i t := by
    filter_upwards [hVRep i t,huRep i t] with x h₁ h₂
    rw [h₁,h₂,smul_smul,inv_mul_cancel₀ (conjugatingWeight_pos a R x).ne',one_smul]
  have hF : ContDiff ℝ 1 F := energyPairMap.contDiff.comp ((hc.sub contDiff_const).prodMk hv)
  have hEq (t : Icc (0:ℝ) T) : u 0 t = fun x => F (t,x) := by
    have hAE : u 0 t =ᵐ[(volume : Measure Space)] fun x => F (t,x) := by
      filter_upwards [huRep 0 t,hRep t] with x h₁ h₂
      have h := congrArg (fun y : AcousticFibre => (χ x)⁻¹ • y) (h₁.symm.trans h₂)
      simpa only [χ,smul_smul,inv_mul_cancel₀ (conjugatingWeight_pos a R x).ne',one_smul] using h
    exact Measure.eq_of_ae_eq hAE (huC 0 t) (hF.continuous.comp (continuous_const.prodMk continuous_id))
  refine ⟨V,hV,hVt,?_,?_,hLoss⟩
  · intro t
    simpa only [hEq t] using hCanonical 0 t
  · intro t
    filter_upwards [hCanonical 1 t] with x hx
    have hf := hasDerivAt_timeSlice (z := ((t:ℝ),x)) (hF.differentiable (by simp) _)
    have hEqT (s : ℝ) (hs : s ∈ Icc 0 T) : F (s,x) = u 0 s x :=
      (congrFun (hEq ⟨s,hs⟩) x).symm
    have hu : HasDerivWithinAt (fun s => F (s,x)) (u 1 t x) (Icc 0 T) (t:ℝ) :=
      (huT 0 t x).hasDerivWithinAt.congr hEqT (hEqT t t.property)
    have hUnique := uniqueDiffOn_Icc hT t t.property
    exact hx.trans ((hu.derivWithin hUnique).symm.trans (hf.hasDerivWithinAt.derivWithin hUnique))

theorem norm_unweightedTrialSoundTimeLayer_le_of_scaledGraph
    {T freq : ℝ} (hT : 0 < T) (hf : 1 ≤ freq) {q b : ℕ} (hb : q+4 ≤ b)
    (U V : Fin 3 → List Space → Trace T EnergySpace)
    (hU : ∀ i k t, HasSpatialWeakDerivativesTo k (fun l => U i l t))
    (hUt : ∀ (i : Fin 2) l (t : Icc (0:ℝ) T), HasDerivWithinAt
      (traceExtension hT.le (U i.castSucc l)) (U i.succ l t) (Icc 0 T) t)
    (hLoss : ∀ i n, ‖spatialSobolevTraceSize (V i) n‖ ≤
      (2:ℝ)^(2*n)*(2:ℝ)^(4*(n+1)^3)*‖spatialSobolevTraceSize (U i) n‖)
    (i : Fin 3) :
    let C := (2:ℝ)^(2*(q+2))*(2:ℝ)^(4*(q+3)^3)/Sobolev.angularFourierFactor
    ‖spatialSobolevTraceSize (V i) (q+2)‖ ≤ C*(freq^(q+4)*
      ‖scaledSoundCorrectionOfTimeLayers hT.le (zero_lt_one.trans_le hf) b U hU hUt‖) := by
  intro C
  let n := q+2
  let L := (2:ℝ)^(2*n)*(2:ℝ)^(4*(n+1)^3)
  let B := freq^(q+4)*‖scaledSoundCorrectionOfTimeLayers hT.le (zero_lt_one.trans_le hf) b U hU hUt‖
  have hLow := norm_scaledSoundCorrectionOfTimeLayers_lowPhysical hT hf hb U hU hUt i
  have hNorm : ‖spatialSobolevTraceSize (U i) n‖ ≤ B/Sobolev.angularFourierFactor :=
    (le_div_iff₀ Sobolev.angularFourierFactor_pos).mpr ((mul_comm _ _).le.trans hLow)
  calc
    _ ≤ L*‖spatialSobolevTraceSize (U i) n‖ := hLoss i n
    _ ≤ L*(B/Sobolev.angularFourierFactor) := mul_le_mul_of_nonneg_left hNorm (by dsimp only [L]; positivity)
    _ = C*B := by dsimp only [L,C,n]; ring

end ChaplyginBlowup.Acoustic
