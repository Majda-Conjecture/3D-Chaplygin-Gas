import ChaplyginBlowup.SoundConservativeFibreRows

/-! The conservative four-component formulation uses the same sound speed,
velocity, force and pressure as the original weak Chaplygin pair. -/

noncomputable section

open Set Filter MeasureTheory ContinuousLinearMap InnerProductSpace
open scoped ContDiff ENNReal RealInnerProductSpace
namespace ChaplyginBlowup.Acoustic

open TimeSobolev

set_option maxHeartbeats 13000000 in
theorem IsWeakChaplyginPair.weightedFibre_weakBalance {T a R : ℝ}
    {c p f : SpaceTime → ℝ} {v w F : SpaceTime → Space}
    (hPair : IsWeakChaplyginPair T c v (fun z => (c z)⁻¹^2*f z) F p w)
    (hc : ContDiffOn ℝ 1 c (slabInterior T))
    (hc₀ : ∀ z : SpaceTime, z.1 ∈ Ioo 0 T → c z ≠ 0)
    (hv : ContDiffOn ℝ 2 v (slabInterior T))
    (hp : LocallyIntegrableOn p (slabInterior T) volume)
    (hFlux : LocallyIntegrableOn (fun z => vectorFlux (c z) (v z) (w z) (p z))
      (slabInterior T) volume)
    (hSource : LocallyIntegrableOn (fun z => (c z)⁻¹^2*f z+
      2*(spatialDivergence v z-materialDerivative v c z/c z)*p z) (slabInterior T) volume)
    (hV : MemLp v ⊤ (slabVolume T)) (hM : MemLp (velocityJacobian v) ⊤ (slabVolume T))
    (hw : MemLp w 2 (slabVolume T)) (hF : MemLp F 2 (slabVolume T))
    (hP : MemLp (fun z => c z^3*p z) 2 (slabVolume T)) :
    let χ (z : SpaceTime) := conjugatingWeight a R z.2
    let g (z : SpaceTime) := conjugatingLogGradient a R z.2
    let Z (z : SpaceTime) := energyPairMap (c z,v z)
    let U (z : SpaceTime) := energyPairMap (χ z*(c z^2*p z),χ z • w z)
    let C (z : SpaceTime) := weightedSoundConservativeLower (g z) (Z z)
      (fderiv ℝ (fun x => c (z.1,x)) z.2) (velocityJacobian v z)
    let B (z : SpaceTime) := energyPairMap (χ z*f z,χ z • F z)+C z (U z)
    ∀ i, WeakBalanceOn (Ioo 0 T) (fun z => soundFibreCoordinate i (U z))
      (fun z => weightedSoundConservativeFluxRow i (Z z) (U z))
      (fun z => soundFibreCoordinate i (B z)) := by
  intro χ g Z U C B i
  let S (z : SpaceTime) := χ z*(c z^2*p z)
  let W (z : SpaceTime) := χ z • w z
  have hOpen : IsOpen (slabInterior T : Set SpaceTime) := (slabInterior T).isOpen
  have hc' : ContDiffOn ℝ 1 c (Prod.fst ⁻¹' Ioo 0 T) :=
    hc.mono (fun z hz => ⟨hz,mem_univ z.2⟩)
  have hI : ∀ᵐ z : SpaceTime ∂((timeMeasure T).prod (volume : Measure Space)),
      z.1 ∈ Ioo 0 T :=
    (ae_on_time_cylinder measurableSet_Ioo (ae_timeInterior T)).mono fun _ h => h.1
  have hGrad (z : SpaceTime) (hz : z.1 ∈ Ioo 0 T) :
      fderiv ℝ (fun x => c (z.1,x)) z.2 (W z) = ⟪spatialGradient c z,W z⟫ := by
    have hz' : z ∈ (slabInterior T : Set SpaceTime) := ⟨hz,mem_univ z.2⟩
    have hC := (hc.contDiffAt (hOpen.mem_nhds hz')).differentiableAt one_ne_zero
    have hDx : HasFDerivAt (fun x : Space => c (z.1,x))
        ((fderiv ℝ c z).comp (inr ℝ ℝ Space)) z.2 :=
      hC.hasFDerivAt.comp z.2 (hasFDerivAt_prodMk_right (𝕜 := ℝ) z.1 z.2)
    calc
      _ = fderiv ℝ c z (0,W z) := congrArg (fun L : Space →L[ℝ] ℝ => L (W z)) hDx.fderiv
      _ = _ := (spatialGradient_inner hC (W z)).symm
  have hDiv (z : SpaceTime) : VectorPotential.coordinateTrace (velocityJacobian v z) = spatialDivergence v z := by
    simp only [VectorPotential.coordinateTrace,sum_apply,comp_apply,apply_apply,
      spatialDivergence,VectorPotential.divergence_eq_coordinate_sum,velocityJacobian]
    rfl
  have hSourceRow (z : SpaceTime) := weightedSoundConservativeLower_components (g z) (c z)
    (S z) (v z) (W z) (fderiv ℝ (fun x => c (z.1,x)) z.2) (velocityJacobian v z)
  cases i with
  | none =>
    have h := hPair.weightedSoundSpeed_weakBalance hc' hc₀
      (hp.mono_set (fun z hz => ⟨hz,mem_univ z.2⟩))
      (hFlux.mono_set (fun z hz => ⟨hz,mem_univ z.2⟩))
      (hSource.mono_set (fun z hz => ⟨hz,mem_univ z.2⟩)) (a := a) (R := R)
    refine h.congr_slab EventuallyEq.rfl (Eventually.of_forall fun z => ?_) ?_
    · exact (weightedSoundConservativeFluxRow_components (c z) (S z) (v z) (W z)).1.symm
    · filter_upwards [hI] with z hz
      have hSrc := (hSourceRow z).1
      change (C z (U z)).fst = _ at hSrc
      rw [hDiv,hGrad z hz] at hSrc
      change (χ z)*f z+2*(spatialDivergence v z*S z-⟪spatialGradient c z,W z⟫)-
        ⟪g z,c z • W z-S z • v z⟫ = χ z*f z+(C z (U z)).fst
      rw [hSrc]
      ring
  | some i =>
    have h := hPair.2.weightedCoordinate_weakBalance hv hV hM hw hF hP i (a := a) (R := R)
    refine h.congr_slab EventuallyEq.rfl (Eventually.of_forall fun z => ?_) ?_
    · exact ((weightedSoundConservativeFluxRow_components (c z) (S z) (v z) (W z)).2 i).symm
    · apply Eventually.of_forall
      intro z
      have hSrc := (hSourceRow z).2 i
      change (C z (U z)).snd i = _ at hSrc
      rw [hDiv] at hSrc
      change χ z*F z i-(velocityJacobian v z (W z)) i+spatialDivergence v z*W z i-
        ⟪g z,(c z*S z) • axis i-W z i • v z⟫ = χ z*F z i+(C z (U z)).snd i
      rw [hSrc]
      ring

end ChaplyginBlowup.Acoustic
