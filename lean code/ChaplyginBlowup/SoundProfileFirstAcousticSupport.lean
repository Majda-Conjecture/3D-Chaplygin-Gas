import ChaplyginBlowup.SoundProfileFirstAcousticDrive
import ChaplyginBlowup.SoundProfileAcousticInputSupport

/-! At the first level the earlier pairs and incoming longitudinal
profile are zero. The remaining projected source stays on the same
moving support and has exactly the original zero-mean angular factor. -/

noncomputable section

open Set Filter Finset ContinuousLinearMap InnerProductSpace
open scoped ContDiff Topology RealInnerProductSpace

namespace ChaplyginBlowup.Acoustic

open Angle Ray

theorem closedProfileKnownForcing_first_zero (T : ℝ) (b : SpaceTime → Space)
    (V : ℕ → SoundProfile) : closedProfileKnownForcing T 1 b V = 0 := by
  funext w
  simp only [closedProfileKnownForcing,closedProfileKnownSlow,profileLevelPairs,
    show (1:ℕ)-1=0 by decide,Finset.Icc_eq_empty_of_lt (by decide : (0:ℕ) < 1),
    Finset.Icc_eq_empty_of_lt (by decide : (0:ℕ) < 2),Finset.empty_product,Finset.filter_empty,
    Finset.sum_empty,add_zero,Pi.zero_apply]

theorem closedProfileSlowLinearization_zero (T : ℝ) (Z : SpaceTime → SoundState) :
    closedProfileSlowLinearization T Z (0:SoundProfile) = 0 := by
  funext w
  have hD : fderivWithin ℝ (0:SoundProfile) ((Icc 0 T ×ˢ (univ : Set Space)) ×ˢ (univ : Set ℝ)) w=0 := by
    change fderivWithin ℝ (Function.const _ (0:SoundState)) _ w = 0
    rw [fderivWithin_const]
    rfl
  simp only [closedProfileSlowLinearization,hD,zero_comp,soundJetResidual,zero_apply,Pi.zero_apply,
    LinearMap.zero_apply,map_zero,add_zero]

theorem closedProfileAcousticInput_first_eq_transverse (T p : ℝ)
    (Z : SpaceTime → SoundState) (b : SpaceTime → Space) (M : ℕ → SpaceTime → SoundState)
    (κ : SpaceTime × ℝ → Space) :
    closedProfileAcousticInput T p 1 Z b M (fun _ => 0) κ = closedProfileAcousticTransverseInput T Z κ := by
  funext w
  simp only [closedProfileAcousticInput,closedProfileKnownForcing_first_zero,closedProfileSlowLinearization_zero,Pi.zero_apply,
    averageOf,intervalIntegral.integral_zero,smul_zero,sub_zero,zero_add]

set_option maxHeartbeats 10000000 in
theorem closedFirstAcousticProjection_support_and_mean {T p : ℝ}
    {K : Set Space} (hK : IsClosed K)
    (X Y v : SpaceTime → Space) (c : SpaceTime → ℝ) (b a : SpaceTime → Space) (f : ℝ → ℝ)
    (hf : ContDiff ℝ ∞ f) (hPer : Function.Periodic f p) (hf₀ : averageOf p f = 0) :
    let I := Icc (0:ℝ) T
    let S := I ×ˢ (univ : Set Space)
    let Ω := S ×ˢ (univ : Set ℝ)
    let Z (z : SpaceTime) : SoundState := (v z,c z)
    let κ (z : SpaceTime × ℝ) := f z.2 • a z.1
    let R (z : SpaceTime × ℝ) := profileAcousticPhaseProjection (b z.1)
      (closedProfileAcousticTransverseInput T Z κ z)
    ContinuousOn Y S → ContDiffOn ℝ ∞ v S → ContDiffOn ℝ ∞ c S → ContDiffOn ℝ ∞ a S →
    (∀ (t : I) x, X (t,Y (t,x)) = x) →
    (∀ (t : I) y, y ∉ K → a (t,X (t,y)) = 0) →
    (∀ w ∈ Ω, Y w.1 ∉ K → R w = 0) ∧
    ∀ z ∈ S, Function.Periodic (fun θ => R (z,θ)) p ∧ averageOf p (fun θ => R (z,θ)) = 0 := by
  intro I S Ω Z κ R hY hv hc ha hXY hSupp
  have hR := closedFirstAcousticDrive_readout (T := T) v c b a f hf hv hc ha
  constructor
  · rintro ⟨⟨s,x⟩,β⟩ hw hy
    let t : I := ⟨s,hw.1.1⟩
    let z : SpaceTime := (t,x)
    have hMap : MapsTo (fun x : Space => ((t:ℝ),x)) univ S := fun y _ => ⟨t.property,mem_univ y⟩
    have hYC : Continuous (fun y : Space => Y (t,y)) := continuousOn_univ.mp
      (hY.comp (continuous_const.prodMk continuous_id).continuousOn hMap)
    have hNear : ∀ᶠ y in 𝓝 x, Y (t,y) ∉ K := hYC.continuousAt
      (hK.isOpen_compl.mem_nhds (show Y z ∈ Kᶜ from hy))
    have hZero : (fun y : Space => a (t,y)) =ᶠ[𝓝 x] (fun _ => (0:Space)) := by
      filter_upwards [hNear] with y hy'
      have h := hSupp t (Y (t,y)) hy'
      rwa [hXY t y] at h
    have hA : a z = 0 := hZero.eq_of_nhds
    have hDer : fderiv ℝ (fun y : Space => a (t,y)) x = 0 :=
      hZero.fderiv_eq.trans (by simp)
    have hDiv : spatialDivergence a z = 0 := by
      change divergence (fun y : Space => a (t,y)) x = 0
      simp [divergence,hDer]
    have hDrive : closedFirstAcousticDrive v c b a z = 0 := by
      simp [closedFirstAcousticDrive,hA,hDiv]
    change R (z,β) = 0
    refine (hR hw).trans ?_
    change f β • closedFirstAcousticDrive v c b a z = 0
    rw [hDrive,smul_zero]
  · intro z hz
    let D := closedFirstAcousticDrive v c b a z
    let L := (ContinuousLinearMap.id ℝ ℝ).smulRight D
    have hEq : (fun θ => R (z,θ)) = L ∘ f := funext fun θ => hR ⟨hz,mem_univ θ⟩
    rw [hEq]
    refine ⟨hPer.comp L,?_⟩
    rw [show averageOf p (L ∘ f) = L (averageOf p f) from by
      unfold averageOf
      rw [show (∫ s in 0..p, (L ∘ f) s) = L (∫ s in 0..p, f s) from
        L.intervalIntegral_comp_comm (hf.continuous.intervalIntegrable _ _),map_smul],hf₀,map_zero]

end ChaplyginBlowup.Acoustic
