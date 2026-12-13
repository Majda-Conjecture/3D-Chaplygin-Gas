import ChaplyginBlowup.AcousticClosedSlabFluxError
import ChaplyginBlowup.SpatialMollifierRepresentative

/-! Identify the closed-slab commutator with the pointwise physical flux
error of the original pressure and weak gradient after spatial smoothing. -/

noncomputable section

open Set Filter MeasureTheory
open scoped ENNReal

namespace ChaplyginBlowup.Acoustic

open TimeSobolev

local notation "Fibre" => WithLp 2 (ℝ × Space)

/-- Both original physical fluxes are convolved by the same actual pure
spatial kernel. Only then is the flux of the convolved fields subtracted. -/
def physicalSpatialFluxError (n : ℕ) (c : SpaceTime → ℝ) (v : SpaceTime → Space)
    (U : Variables ℝ) (z : SpaceTime) : Fibre :=
  spatialConvolution (spatialSmoothingKernel n)
    (fun y => acousticFluxPairMap (c (z.1,y)) (v (z.1,y)) (U.kineticPair (z.1,y))) z.2 -
  acousticFluxPairMap (c z) (v z)
    (spatialConvolution (spatialSmoothingKernel n) (fun y => U.kineticPair (z.1,y)) z.2)

set_option maxHeartbeats 2400000 in
/-- The same Bochner commutator represents the original physical flux
error almost everywhere on the original time-space slab. -/
theorem spatialFluxError_ae_representation {T : ℝ} (hT : 0 ≤ T)
    {c : SpaceTime → ℝ} {v : SpaceTime → Space}
    (hA : ∀ t ∈ Icc 0 T, MemLp (fun x => acousticFluxPairMap (c (t,x)) (v (t,x))) ⊤ (volume : Measure Space))
    {U : Variables ℝ} (u : TimeL2 T EnergySpace)
    (hu : ∀ᵐ t ∂timeMeasure T, (u t : Space → Fibre) =ᵐ[volume] fun x => U.kineticPair (t,x))
    (n : ℕ) (E : TimeL2 T EnergySpace) :
    let A (t : ℝ) := spatialCoefficientL2 (hA (projIcc 0 T hT t) (projIcc 0 T hT t).property)
    let J := spatialMollifier (K := Fibre) n
    (∀ᵐ t ∂timeMeasure T, E t = J (A t (u t)) - A t (J (u t))) →
    ∀ᵐ t ∂timeMeasure T, (E t : Space → Fibre) =ᵐ[volume] fun x => physicalSpatialFluxError n c v U (t,x) := by
  intro A J hE
  have ht : ∀ᵐ t ∂timeMeasure T, t ∈ Icc 0 T :=
    (ae_restrict_mem (μ := volume) measurableSet_Ioc).mono fun _ ht => Ioc_subset_Icc_self ht
  filter_upwards [hE,hu,ht] with t hEt hut ht'
  have hA' (w : EnergySpace) : (A t w : Space → Fibre) =ᵐ[volume]
      fun x => acousticFluxPairMap (c (t,x)) (v (t,x)) (w x) := by
    have h := spatialCoefficientL2_ae (hA (projIcc 0 T hT t) (projIcc 0 T hT t).property) w
    filter_upwards [h] with y hy
    change A t w y = _
    exact hy.trans (by rw [projIcc_of_mem hT ht'])
  have hAu : (A t (u t) : Space → Fibre) =ᵐ[volume]
      fun y => acousticFluxPairMap (c (t,y)) (v (t,y)) (U.kineticPair (t,y)) := by
    filter_upwards [hA' (u t),hut] with y hy huu
    rw [hy,huu]
  rw [hEt]
  filter_upwards [Lp.coeFn_sub (J (A t (u t))) (A t (J (u t))),
    spatialMollifier_ae_spatialConvolution n (A t (u t)),spatialMollifier_ae_spatialConvolution n (u t),
    hA' (J (u t))] with x hx hJA hJu hJm
  have he₁ : spatialConvolution (spatialSmoothingKernel n) (A t (u t)) x =
      spatialConvolution (spatialSmoothingKernel n)
        (fun y => acousticFluxPairMap (c (t,y)) (v (t,y)) (U.kineticPair (t,y))) x :=
    integral_congr_ae (hAu.mono fun y hy => congrArg (spatialSmoothingKernel n (x-y) • ·) hy)
  have he₂ : spatialConvolution (spatialSmoothingKernel n) (u t) x =
      spatialConvolution (spatialSmoothingKernel n) (fun y => U.kineticPair (t,y)) x :=
    integral_congr_ae (hut.mono fun y hy => congrArg (spatialSmoothingKernel n (x-y) • ·) hy)
  rw [hx,Pi.sub_apply,hJA,hJm,hJu,he₁,he₂]
  rfl

end ChaplyginBlowup.Acoustic
