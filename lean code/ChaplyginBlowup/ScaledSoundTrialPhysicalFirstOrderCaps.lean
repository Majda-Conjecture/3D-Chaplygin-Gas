import ChaplyginBlowup.ScaledSoundTrialPhysicalDerivativeBounds
import ChaplyginBlowup.WeightedSoundTrialFirstDerivatives
import ChaplyginBlowup.LagrangianFlow

/-! Project the same graph correction onto physical sound and velocity
and compare their joint derivatives on the original closed slab. -/

noncomputable section

open Set MeasureTheory ContinuousLinearMap
open scoped ContDiff
namespace ChaplyginBlowup.Acoustic
open TimeSobolev

set_option maxHeartbeats 15000000 in
theorem exists_scaledSoundTrial_physicalFirstOrderCaps :
    ∃ C : ℝ, 0 < C ∧
    ∀ {T freq a R : ℝ} (hT : 0 < T) (hf : 1 ≤ freq),
      0 ≤ a → a ≤ (3:ℝ)/2 → 1 ≤ R → ∀ {b : ℕ}, 5 ≤ b →
      let p := zero_lt_one.trans_le hf
      let E := ScaledSoundCorrectionSpace hT.le p b
      let Z := scaledSlabSobolevBaseTrace (E := AcousticFibre) hT.le p 2 b
      ∀ (base w : E),
      (∀ m, ∃ u : ScaledSoundCorrectionSpace hT.le p (b+m),
        lowerScaledSlabSobolevGraph (E := AcousticFibre) hT.le p 2 (Nat.le_add_right b m) u = w) →
      ∀ (c s : SpaceTime → ℝ) (v u : SpaceTime → Space),
      ContDiff ℝ 1 c → ContDiff ℝ 1 s → ContDiff ℝ 1 v → ContDiff ℝ 1 u →
      (∀ (t : Icc (0:ℝ) T), (Z base t : Space → AcousticFibre) =ᵐ[volume]
        fun x => conjugatingWeight a R x • soundPerturbation v c (t,x)) →
      (∀ (t : Icc (0:ℝ) T), (Z (base+w) t : Space → AcousticFibre) =ᵐ[volume]
        fun x => conjugatingWeight a R x • soundPerturbation (v+u) (c+s) (t,x)) →
      let M := C*(freq^5*‖w‖)
      ∀ z ∈ Icc (0:ℝ) T ×ˢ (univ : Set Space), let χ := conjugatingWeight a R z.2
        χ*|s z| ≤ M ∧ χ*‖u z‖ ≤ M ∧
          χ*‖fderiv ℝ s z‖ ≤ M ∧ χ*‖fderiv ℝ u z‖ ≤ M := by
  obtain ⟨K,hK,hCaps⟩ := exists_scaledSoundTrial_weightedDerivativeBounds 1
  refine ⟨4*K,mul_pos (by norm_num) hK,?_⟩
  intro T freq a R hT hf ha hUpper hR b hb p E Z base w hLift c s v u hc hs hv hu hBase hTrial M
  let D := K*(freq^5*‖w‖)
  have hD : 0 ≤ D := by dsimp only [D]; positivity
  have hM : M = 4*D := by dsimp only [M,D]; ring
  let I := Icc (0:ℝ) T
  let S := I ×ˢ (univ : Set Space)
  let B (t : I) (x : Space) := soundPerturbation v c (t,x)
  let W (t : I) (x : Space) := soundPerturbation (v+u) (c+s) (t,x)
  have hC₀ : Continuous (soundPerturbation v c) :=
    energyPairMap.continuous.comp ((hc.continuous.sub continuous_const).prodMk hv.continuous)
  have hC₁ : Continuous (soundPerturbation (v+u) (c+s)) :=
    energyPairMap.continuous.comp (((hc.add hs).continuous.sub continuous_const).prodMk (hv.add hu).continuous)
  obtain ⟨f,hfSmooth,hfTime,hfEq,hfPoint⟩ := @hCaps T freq a R hT hf ha hUpper hR b hb base w hLift W B
    (fun t => hC₁.comp (continuous_const.prodMk continuous_id))
    (fun t => hC₀.comp (continuous_const.prodMk continuous_id)) hTrial hBase
  let F (z : SpaceTime) := f 0 z.1 z.2
  let H (z : SpaceTime) := energyPairMap (s z,u z)
  have hH : ContDiff ℝ 1 H := energyPairMap.contDiff.comp (hs.prodMk hu)
  have hFH : EqOn F H S := by
    intro z hz
    have he := hfEq ⟨z.1,hz.1⟩ z.2
    change F z = W ⟨z.1,hz.1⟩ z.2-B ⟨z.1,hz.1⟩ z.2 at he
    rw [he]
    dsimp only [W,B,H,soundPerturbation]
    rw [← map_sub]
    congr 1
    exact Prod.ext (by change c z+s z-1-(c z-1) = s z; ring)
      (by change v z+u z-v z = u z; abel)
  have hUnique : UniqueDiffOn ℝ S := (uniqueDiffOn_Icc hT).prod uniqueDiffOn_univ
  intro z hz χ
  rcases z with ⟨t₀,x₀⟩
  let z : SpaceTime := (t₀,x₀)
  let t : I := ⟨z.1,hz.1⟩
  have hFd : DifferentiableAt ℝ F z := hfSmooth.differentiable (by norm_num) z
  have hHd : DifferentiableAt ℝ H z := hH.differentiable (by simp) z
  have hDer : fderiv ℝ F z = fderiv ℝ H z := by
    rw [← hFd.fderivWithin (hUnique z hz),← hHd.fderivWithin (hUnique z hz)]
    exact fderivWithin_congr' hFH hz
  have hF₀ : χ*‖F z‖ ≤ D := hfPoint 0 [] (by simp) t z.2
  have hFₜ : χ*‖fderiv ℝ F z (1,0)‖ ≤ D := by
    have ht : HasDerivAt (fun r => F (r,z.2)) (fderiv ℝ F z (1,0)) z.1 :=
      hasDerivAt_timeSlice hFd
    have ht' : HasDerivAt (fun r => F (r,z.2)) (f 1 z.1 z.2) z.1 := hfTime 0 z.1 z.2
    rw [ht.unique ht']
    exact hfPoint 1 [] (by simp) t z.2
  have hFₓ (i : Fin 3) : χ*‖fderiv ℝ F z (0,axis i)‖ ≤ D := by
    have hx : fderiv ℝ (fun x => F (z.1,x)) z.2 (axis i) = fderiv ℝ F z (0,axis i) := by
      have hInner : HasFDerivAt (fun x : Space => (t₀,x)) (inr ℝ ℝ Space) x₀ :=
        hasFDerivAt_prodMk_right t₀ x₀
      have hOuter : HasFDerivAt F (fderiv ℝ F z) ((fun x : Space => (t₀,x)) x₀) := hFd.hasFDerivAt
      have he : fderiv ℝ (fun x => F (z.1,x)) z.2 = (fderiv ℝ F z).comp (inr ℝ ℝ Space) :=
        (hOuter.comp x₀ hInner).fderiv
      rw [he]
      rfl
    rw [← hx]
    exact hfPoint 0 [i] (by simp) t z.2
  have h0 : χ*‖H z‖ ≤ D := hFH hz ▸ hF₀
  rw [hDer] at hFₜ hFₓ
  have hPhysical := weightedSoundTrial_firstOrderCaps (a := a) (R := R) hD hHd h0 hFₜ hFₓ
  rw [hM]
  exact ⟨hPhysical.1.trans (by linarith),hPhysical.2.1.trans (by linarith),hPhysical.2.2⟩

end ChaplyginBlowup.Acoustic
