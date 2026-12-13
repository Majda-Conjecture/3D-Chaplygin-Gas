import ChaplyginBlowup.SoundSymmetricEvolution
import ChaplyginBlowup.AcousticLinearConjugation

/-! The actual quadratic remainder in the weighted Newton equation.
Passing the weight through a spatial derivative contributes exactly
the logarithmic gradient of the prescribed weight. -/

noncomputable section

open ContinuousLinearMap
open scoped ContDiff RealInnerProductSpace
namespace ChaplyginBlowup.Acoustic

open Newtonian

set_option maxHeartbeats 5500000 in
theorem soundQuadraticResidual_eq_neg_sum_principal
    {w : SpaceTime → Space} {s : SpaceTime → ℝ} {p : SpaceTime}
    (hw : DifferentiableAt ℝ w p) (hs : DifferentiableAt ℝ s p) :
    let U (z : SpaceTime) := energyPairMap (s z,w z)
    let Q := soundQuadraticResidual w s p
    energyPairMap (Q.2,Q.1) =
      -(∑ i : Fin 3, soundPrincipal (axis i) (U p) (fderiv ℝ U p (0,axis i))) := by
  intro U Q
  have hRest (z : SpaceTime) : soundRest+soundPerturbation w s z = U z := by
    change energyPairMap (1,0)+energyPairMap (s z-1,w z) = energyPairMap (s z,w z)
    rw [← map_add]
    congr 1
    exact Prod.ext (by change 1+(s z-1) = s z; ring) (by simp)
  have hD (d : SpaceTime) : fderiv ℝ U p d = energyPairMap (fderiv ℝ s p d,fderiv ℝ w p d) := by
    have h := (energyPairMap.hasFDerivAt.comp p (hs.hasFDerivAt.prodMk hw.hasFDerivAt)).fderiv
    exact congrArg (fun L : SpaceTime →L[ℝ] AcousticFibre => L d) h
  have hPart (d : SpaceTime) :
      fderiv ℝ (soundPerturbation w s) p d = fderiv ℝ U p d := by
    have h := (energyPairMap.hasFDerivAt.comp p ((hs.hasFDerivAt.sub_const (1:ℝ)).prodMk
      hw.hasFDerivAt)).fderiv
    exact (congrArg (fun L : SpaceTime →L[ℝ] AcousticFibre => L d) h).trans (hD d).symm
  have hRes : energyPairMap ((soundResidual w s p).2,(soundResidual w s p).1) =
      fderiv ℝ U p (1,0)+energyPairMap (Q.2,Q.1) := by
    rw [hD,← map_add]
    congr 1
    have hwD : fderiv ℝ w p (1,w p) = fderiv ℝ w p (1,0)+fderiv ℝ w p (0,w p) := by
      rw [← map_add]
      congr 1
      simp
    have hsD : fderiv ℝ s p (1,w p) = fderiv ℝ s p (1,0)+fderiv ℝ s p (0,w p) := by
      rw [← map_add]
      congr 1
      simp
    apply Prod.ext
    · simp only [soundResidual,materialDerivative,soundQuadraticResidual,hsD,Q,Prod.fst_add]
      abel
    · simp only [soundResidual,materialDerivative,soundQuadraticResidual,
        velocityJacobian_apply hw,directional,hwD,Q,Prod.snd_add]
      abel
  have h := soundPerturbation_symmetric_equation hw hs
  dsimp only at h
  rw [hRest,hRes] at h
  simp only [hPart] at h
  calc
    _ = (fderiv ℝ U p (1,0)+energyPairMap (Q.2,Q.1))-fderiv ℝ U p (1,0) := by abel
    _ = _ := by rw [← h]; abel

set_option maxHeartbeats 5500000 in
theorem conjugatingWeight_smul_soundPrincipal_spatial
    (a R : ℝ) {U V : SpaceTime → AcousticFibre} {p : SpaceTime}
    (hV : DifferentiableAt ℝ V p) (i : Fin 3) :
    let χ (z : SpaceTime) := conjugatingWeight a R z.2
    let Uχ (z : SpaceTime) := χ z • U z
    let Vχ (z : SpaceTime) := χ z • V z
    let g := conjugatingLogGradient a R
    χ p • soundPrincipal (axis i) (U p) (fderiv ℝ V p (0,axis i)) =
      (χ p)⁻¹ • soundPrincipal (axis i) (Uχ p)
        (fderiv ℝ Vχ p (0,axis i)-(g p.2 i) • Vχ p) := by
  intro χ Uχ Vχ g
  have hχ : DifferentiableAt ℝ χ p :=
    ((conjugatingWeight_contDiff a R).comp contDiff_snd).differentiable (by simp) p
  have hD : fderiv ℝ Vχ p (0,axis i)-(g p.2 i) • Vχ p =
      χ p • fderiv ℝ V p (0,axis i) := by
    change fderiv ℝ (fun z => χ z • V z) p (0,axis i)-(g p.2 i) • (χ p • V p) = _
    rw [fderiv_fun_smul hχ hV,add_apply,smul_apply,smulRight_apply]
    rw [show fderiv ℝ χ p (0,axis i) = χ p * g p.2 i by
      simpa only [inner_axis] using fderiv_spatial_conjugatingWeight a R p (0,axis i)]
    rw [smul_smul,mul_comm (g p.2 i) (χ p),add_sub_cancel_right]
  rw [hD]
  change _ = (χ p)⁻¹ • soundPrincipal (axis i) (χ p • U p) (χ p • fderiv ℝ V p (0,axis i))
  simp only [map_smul,smul_apply]
  rw [← smul_assoc,smul_eq_mul,inv_mul_cancel₀ (conjugatingWeight_pos a R p.2).ne',one_smul]

set_option maxHeartbeats 5500000 in
theorem weightedSoundQuadraticResidual_eq_weightedProducts (a R : ℝ)
    {w : SpaceTime → Space} {s : SpaceTime → ℝ} {p : SpaceTime}
    (hw : DifferentiableAt ℝ w p) (hs : DifferentiableAt ℝ s p) :
    let χ (z : SpaceTime) := conjugatingWeight a R z.2
    let U (z : SpaceTime) := χ z • energyPairMap (s z,w z)
    let Q := soundQuadraticResidual w s p
    χ p • energyPairMap (Q.2,Q.1) =
      -((χ p)⁻¹ • ∑ i : Fin 3, soundPrincipal (axis i) (U p)
        (fderiv ℝ U p (0,axis i)-(conjugatingLogGradient a R p.2 i) • U p)) := by
  intro χ U Q
  let V (z : SpaceTime) := energyPairMap (s z,w z)
  have hV : DifferentiableAt ℝ V p := (energyPairMap.hasFDerivAt.comp p
    (hs.hasFDerivAt.prodMk hw.hasFDerivAt)).differentiableAt
  rw [soundQuadraticResidual_eq_neg_sum_principal hw hs,smul_neg,Finset.smul_sum,Finset.smul_sum]
  congr 1
  exact Finset.sum_congr rfl fun i _ => conjugatingWeight_smul_soundPrincipal_spatial a R
    (U := V) hV i

end ChaplyginBlowup.Acoustic
