import ChaplyginBlowup.SoundProfileMeanClosedRegularity
import ChaplyginBlowup.ClosedLinearSoundTimeRecurrence
import ChaplyginBlowup.SoundProfileSlabRemainder

/-! Read the actual all-space mean with the closed profile source. The
same solution carries its sound initial value, actual weighted spatial
traces, and the time recurrence used in the finite profile construction. -/

noncomputable section

open Set Filter MeasureTheory InnerProductSpace ContinuousLinearMap
open scoped ContDiff
namespace ChaplyginBlowup.Acoustic

open Angle Ray TimeSobolev

set_option backward.isDefEq.respectTransparency false in
set_option maxHeartbeats 22500000 in
theorem exists_closedProfileMean_of_physicalInverse {T a R p : ℝ} (hT : 0 < T) (ha : 0 ≤ a) (hR : 0 < R)
    {n : ℕ} (c c' : SpaceTime → ℝ) (v m : SpaceTime → Space) (V : ℕ → SoundProfile)
    (G : SpaceTime → SoundState) (W : SlabEnergy T)
    (hc₂ : ContDiff ℝ 2 c) (hv₂ : ContDiff ℝ 2 v)
    (Pc : ClosedBackgroundSobolevPath hT c 1) (Pv : ClosedBackgroundSobolevPath hT v 0)
    {d D Vmax K : ℝ} (hd : 0 < d)
    (hRange : ∀ t ∈ Ioo 0 T, ∀ x, d ≤ c (t,x) ∧ c (t,x) ≤ D ∧ ‖v (t,x)‖ ≤ Vmax)
    (hJac : ∀ᵐ z ∂slabVolume T, ‖velocityJacobian v z‖ ≤ K)
    (U Ssrc S₁ : List Space → Trace T EnergySpace)
    (hU : ∀ j t, HasSpatialWeakDerivativesTo j (fun w => U w t))
    (hS : ∀ j t, HasSpatialWeakDerivativesTo j (fun w => Ssrc w t))
    (hS₁ : ∀ j t, HasSpatialWeakDerivativesTo j (fun w => S₁ w t))
    (hSt : ∀ l (t : Icc (0:ℝ) T), HasDerivWithinAt (traceExtension hT.le (Ssrc l))
      (S₁ l t) (Icc 0 T) t)
    (hInit : acousticScalarL2 (U [] (leftEndpoint hT.le)) = 0) :
    let I := Icc (0:ℝ) T
    let S := I ×ˢ (univ : Set Space)
    let O := Ioo (0:ℝ) T ×ˢ (univ : Set Space)
    let Z₀ (z : SpaceTime) : SoundState := (v z,c z)
    let Z (z : SpaceTime) := energyPairMap (c z,v z)
    let χ := conjugatingWeight a R
    let Gcl (z : SpaceTime) := G (projIcc 0 T hT.le z.1,z.2)
    let F (z : SpaceTime) := χ z.2 • energyPairMap ((G z).snd,(G z).fst)
    let Fcl (z : SpaceTime) := χ z.2 • energyPairMap ((Gcl z).snd,(Gcl z).fst)
    let A := weightedProfileMeanCoefficient a R Z
    EqOn c' c S → ContDiffOn ℝ ∞ c S → ContDiffOn ℝ ∞ v S → ContDiffOn ℝ ∞ G S →
    EqOn G (fun z => -averageOf p (fun θ => profileKnownForce n (m z) V (z,θ)+
      (inner ℝ (m z) (V n (z,θ)).fst • (profileAngleDerivative (V 1) (z,θ)).fst,0))) O →
    IsWeakChaplyginPair T c v (fun z => (c z)⁻¹^2*(Gcl z).snd) (fun z => (Gcl z).fst)
      (fun z => (χ z.2)⁻¹*(W z).fst) (fun z => (χ z.2)⁻¹ • (W z).snd) →
    (∀ᵐ t ∂timeMeasure T, ∀ᵐ x ∂(volume : Measure Space),
      jointEnergyTrace hT.le (U []) (t,x) = energyPairMap (c' (t,x)^2*(W (t,x)).fst,(W (t,x)).snd)) →
    (∀ᵐ t ∂timeMeasure T, (fun x => Fcl (t,x)) =ᵐ[volume]
      (traceExtension (E := EnergySpace) hT.le (Ssrc []) t : Space → AcousticFibre)) →
    (∀ t : I, (Ssrc [] t : Space → AcousticFibre) =ᵐ[volume] fun x => F (t,x)) →
    ∃ M : SpaceTime → SoundState, ContDiffOn ℝ ∞ M S ∧
      (∀ x, (M (0,x)).snd = 0) ∧
      (∀ z ∈ O, soundJetResidual (Z₀ z) (fderiv ℝ M z)+soundSpaceOperator (M z) (fderiv ℝ Z₀ z) =
        -averageOf p (fun θ => profileKnownForce n (m z) V (z,θ)+
          (inner ℝ (m z) (V n (z,θ)).fst • (profileAngleDerivative (V 1) (z,θ)).fst,0))) ∧
      let u (z : SpaceTime) := χ z.2 • energyPairMap ((M z).snd,(M z).fst)
      (∀ t : I, (U [] t : Space → AcousticFibre) =ᵐ[volume] fun x => u (t,x)) ∧
      ∀ j (t : I) x, profileSlabTimeSlice T u (j+1) t x = profileSlabTimeSlice T F j t x+
        ∑ k ∈ Finset.range (j+1), j.choose k • (profileSlabTimeSlice T (closedSoundSpatialOperator A) k t x)
          (profileSlabTimeSlice T u (j-k) t x,fderiv ℝ (profileSlabTimeSlice T u (j-k) t) x) := by
  intro I S O Z₀ Z χ Gcl F Fcl A hExt hc hv hG hGExact hPair hURep hSRep hS₀
  have hClamp : Continuous Gcl := hG.continuousOn.comp_continuous
    ((continuous_subtype_val.comp (continuous_projIcc.comp continuous_fst)).prodMk continuous_snd)
    (fun z => ⟨(projIcc 0 T hT.le z.1).property,mem_univ _⟩)
  have hGclEq (t : I) (x : Space) : Gcl (t,x) = G (t,x) := by
    simp only [Gcl,projIcc_of_mem hT.le t.property]
  let f (z : SpaceTime) := (Gcl z).snd
  let g (z : SpaceTime) := (Gcl z).fst
  have hProduct (z : SpaceTime) : energyPairMap (χ z.2*f z,χ z.2 • g z) = Fcl z := by
    change energyPairMap (χ z.2 • ((Gcl z).snd,(Gcl z).fst)) = _
    rw [map_smul]
  have hFclEq (t : I) (x : Space) : Fcl (t,x) = F (t,x) := by
    simp only [Fcl,F,hGclEq t]
  obtain ⟨w,σ,hw,hσ,hSlices,hRep,hSolve,hZero⟩ :=
    exists_classicalSoundCorrection_of_physicalInverse hT ha hR c c' f v g W hExt hc₂ hv₂ Pc Pv
      hd hRange hJac hClamp.snd hClamp.fst hPair U Ssrc S₁ hU hS hS₁ hSt hInit hURep
      (by
        filter_upwards [hSRep] with t ht
        filter_upwards [ht] with x hx
        exact (hProduct (t,x)).trans hx)
      (fun t => by
        filter_upwards [hS₀ t] with x hx
        exact hx.trans (((hFclEq t x).symm).trans (hProduct (t,x)).symm))
  let M (z : SpaceTime) : SoundState := (w z,σ z)
  have hM₂ : ContDiff ℝ 2 M := hw.prodMk hσ
  have hM (t : I) : ContDiff ℝ ∞ (fun x => M (t,x)) := (hSlices t).1.prodMk (hSlices t).2
  have hD (t : I) (x : Space) : DifferentiableAt ℝ v (t,x) ∧ DifferentiableAt ℝ c (t,x) :=
    ⟨hv₂.differentiable (by norm_num) _,hc₂.differentiable (by norm_num) _⟩
  have hRows (t : I) (x : Space) : soundJetResidual (Z₀ (t,x)) (fderiv ℝ M (t,x))+
      soundSpaceOperator (M (t,x)) (fderiv ℝ Z₀ (t,x)) = G (t,x) := by
    rw [← soundLinearization_eq_firstJets (Z := Z₀) ((hD t x).1.prodMk (hD t x).2)
      (hM₂.differentiable (by norm_num) (t,x))]
    exact (hSolve t x).trans (by simp only [f,g,hGclEq t])
  obtain ⟨hMreg,hSpatial,hRate⟩ := profileMean_closedRegularity_of_physicalTrace hT hR v c M G U hU hM₂
    hv hc hG hD hM hRows hRep
  have hZ : ContDiffOn ℝ ∞ Z S := energyPairMap.contDiff.comp_contDiffOn (hc.prodMk hv)
  have hF : ContDiffOn ℝ ∞ F S := ((conjugatingWeight_contDiff a R).comp contDiff_snd).contDiffOn.smul
    (energyPairMap.contDiff.comp_contDiffOn (hG.snd.prodMk hG.fst))
  refine ⟨M,hMreg,hZero,?_,hRep,?_⟩
  · intro z hz
    exact (hRows ⟨z.1,Ioo_subset_Icc_self hz.1⟩ z.2).trans (hGExact hz)
  · exact closedLinearSound_timeRecurrence hT A F _ (weightedProfileMeanCoefficient_contDiffOn hT a hR hZ) hF
      (hSpatial []) (hRate [])

/-- The weight is purely spatial. It therefore multiplies the actual
time derivative of the same mean, at the endpoints as well. -/
theorem profileMean_weightedTimeSlice_eq {T a R : ℝ} (hT : 0 < T)
    (M : SpaceTime → SoundState) (hM : ContDiffOn ℝ ∞ M (Icc 0 T ×ˢ (univ : Set Space)))
    (j : ℕ) (t : Icc (0:ℝ) T) (x : Space) :
    let Mj := profileSlabTimeSlice T M j t x
    profileSlabTimeSlice T (fun z : SpaceTime => conjugatingWeight a R z.2 •
      energyPairMap ((M z).snd,(M z).fst)) j t x = conjugatingWeight a R x • energyPairMap (Mj.snd,Mj.fst) := by
  intro Mj
  let L : SoundState →L[ℝ] AcousticFibre := energyPairMap.comp ((snd ℝ Space ℝ).prod (fst ℝ Space ℝ))
  have h := congrFun (profileSlabTimeSlice_map hT L hM j t) x
  change iteratedDerivWithin j (conjugatingWeight a R x • (fun s => L (M (s,x)))) (Icc 0 T) t =
    conjugatingWeight a R x • L Mj
  rw [iteratedDerivWithin_const_smul_field]
  exact congrArg (conjugatingWeight a R x • ·) h

end ChaplyginBlowup.Acoustic
