import ChaplyginBlowup.ClassicalNewtonCorrectionFromPhysicalInverse
import ChaplyginBlowup.ProjectedSoundProfiles
import ChaplyginBlowup.SoundProfileMeanForcing

/-! Read the actual angle-independent mean of the finite profile from
the Chapter 3 weak inverse, with precisely the prescribed mean source. -/

noncomputable section

open Set Filter MeasureTheory
open scoped ContDiff
namespace ChaplyginBlowup.Acoustic
open TimeSobolev

set_option maxHeartbeats 21500000 in
theorem exists_classicalProfileMean_of_physicalInverse
    {T a R period : ℝ} (hT : 0 < T) (ha : 0 ≤ a) (hR : 0 < R)
    (c c' : SpaceTime → ℝ) (v : SpaceTime → Space) (W : SlabEnergy T)
    (n : ℕ) (φ : SpaceTime → ℝ) (Vn : ℕ → SoundProfile) (An : SoundProfile)
    (hExt : EqOn c' c (Icc 0 T ×ˢ (univ : Set Space)))
    (hc : ContDiff ℝ 2 c) (hv : ContDiff ℝ 2 v)
    (Pc : ClosedBackgroundSobolevPath hT c 1) (Pv : ClosedBackgroundSobolevPath hT v 0)
    {d D V K : ℝ} (hd : 0 < d)
    (hRange : ∀ t ∈ Ioo 0 T, ∀ x, d ≤ c (t,x) ∧ c (t,x) ≤ D ∧ ‖v (t,x)‖ ≤ V)
    (hJac : ∀ᵐ z ∂slabVolume T, ‖velocityJacobian v z‖ ≤ K)
    (U S S₁ : List Space → Trace T EnergySpace)
    (hU : ∀ m t, HasSpatialWeakDerivativesTo m (fun w => U w t))
    (hS : ∀ m t, HasSpatialWeakDerivativesTo m (fun w => S w t))
    (hS₁ : ∀ m t, HasSpatialWeakDerivativesTo m (fun w => S₁ w t))
    (hSt : ∀ l (t : Icc (0:ℝ) T), HasDerivWithinAt (traceExtension hT.le (S l))
      (S₁ l t) (Icc 0 T) t)
    (hInit : acousticScalarL2 (U [] (leftEndpoint hT.le)) = 0) :
    let I := Icc (0:ℝ) T
    let χ := conjugatingWeight a R
    let Z (z : SpaceTime) : SoundState := (v z,c z)
    let G := profileMeanForce period n (spatialGradient φ) Vn An
    let g (z : SpaceTime) := χ z.2 • energyPairMap ((G z).snd,(G z).fst)
    Continuous G →
    IsWeakChaplyginPair T c v (fun z => (c z)⁻¹^2*(G z).snd) (fun z => (G z).fst)
      (fun z => (χ z.2)⁻¹*(W z).fst) (fun z => (χ z.2)⁻¹ • (W z).snd) →
    (∀ᵐ t ∂timeMeasure T, ∀ᵐ x ∂(volume : Measure Space),
      jointEnergyTrace hT.le (U []) (t,x) = energyPairMap (c' (t,x)^2*(W (t,x)).fst,(W (t,x)).snd)) →
    (∀ᵐ t ∂timeMeasure T, (fun x => g (t,x)) =ᵐ[volume]
      (traceExtension (E := EnergySpace) hT.le (S []) t : Space → AcousticFibre)) →
    (∀ t : I, (S [] t : Space → AcousticFibre) =ᵐ[volume] fun x => g (t,x)) →
    ∃ M : SpaceTime → SoundState, ContDiff ℝ 2 M ∧
      (∀ (t : I), ContDiff ℝ ∞ (fun x => M (t,x))) ∧
      (∀ t : I, (U [] t : Space → AcousticFibre) =ᵐ[volume]
        fun x => χ x • energyPairMap ((M (t,x)).snd,(M (t,x)).fst)) ∧
      (∀ (t : I) x, let z : SpaceTime := (t,x)
        soundJetResidual (Z z) (fderiv ℝ M z)+soundSpaceOperator (M z) (fderiv ℝ Z z) = G z) ∧
      ∀ x, (M (0,x)).snd = 0 := by
  intro I χ Z G g hG hPair hURep hSRep hS₀
  let f (z : SpaceTime) := (G z).snd
  let F (z : SpaceTime) := (G z).fst
  have hg : (fun z : SpaceTime => energyPairMap (χ z.2*f z,χ z.2 • F z)) = g := by
    funext z
    change energyPairMap (χ z.2*f z,χ z.2 • F z) = χ z.2 • energyPairMap (f z,F z)
    rw [← map_smul]
    rfl
  obtain ⟨w,s,hw,hs,hSlices,hRead,hSolve,hStart⟩ :=
    @exists_classicalSoundCorrection_of_physicalInverse T a R hT ha hR c c' f v F W hExt hc hv Pc Pv
      d D V K hd hRange hJac hG.snd hG.fst hPair U S S₁ hU hS hS₁ hSt hInit hURep
      (by rw [hg]; exact hSRep) (by rw [hg]; exact hS₀)
  let M (z : SpaceTime) : SoundState := (w z,s z)
  have hM : ContDiff ℝ 2 M := hw.prodMk hs
  refine ⟨M,hM,fun t => (hSlices t).1.prodMk (hSlices t).2,hRead,?_,hStart⟩
  intro t x z
  let N (p : SpaceTime × ℝ) : SoundState := M p.1
  have hN : ContDiff ℝ 2 N := hM.comp contDiff_fst
  have hNd : DifferentiableAt ℝ N (z,0) := hN.differentiable (by norm_num) _
  have hJet : HasFDerivAt M (profileSlowJet N (z,0)) z := by
    change HasFDerivAt (N ∘ fun y : SpaceTime => (y,(0:ℝ))) _ z
    exact hNd.hasFDerivAt.comp z (hasFDerivAt_prodMk_left (𝕜 := ℝ) z (0:ℝ))
  have hEq := @profileLinearized_eq_slice v c N z 0
    (hv.differentiable (by norm_num) z) (hc.differentiable (by norm_num) z) hNd
  unfold profileLinearized at hEq
  rw [← hJet.fderiv] at hEq
  exact hEq.trans ((hSolve t x).trans (show ((G z).fst,(G z).snd) = G z from Prod.mk.eta))

end ChaplyginBlowup.Acoustic
