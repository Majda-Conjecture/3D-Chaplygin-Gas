import ChaplyginBlowup.SoundProfileLongitudinalStep
import ChaplyginBlowup.ProjectedSoundProfiles

/-!
At an intermediate profile order the mean and transverse equations
leave exactly a zero-mean longitudinal source for the next acoustic
primitive. The order of assembly follows the periodic Euler development,
TorusEuler/HierarchyConcreteMean.lean, revision
fd3a1588967810b9abe42a1dcf46ee662d6434e2.
-/

noncomputable section

open Set Filter MeasureTheory ContinuousLinearMap InnerProductSpace
open scoped ContDiff RealInnerProductSpace Topology

namespace ChaplyginBlowup.Acoustic

open Angle

private theorem profileLinearized_add {Z : SpaceTime → SoundState} {U V : SoundProfile}
    {w : SpaceTime × ℝ} (hU : DifferentiableAt ℝ U w) (hV : DifferentiableAt ℝ V w) :
    profileLinearized Z (fun y => U y+V y) w =
      profileLinearized Z U w+profileLinearized Z V w := by
  have h : fderiv ℝ (fun y => U y+V y) w = fderiv ℝ U w+fderiv ℝ V w :=
    (hU.hasFDerivAt.add hV.hasFDerivAt).fderiv
  simp only [profileLinearized,profileSlowJet,soundJetResidual,h,add_comp,add_apply,
    map_add,LinearMap.add_apply]
  abel

set_option maxHeartbeats 8900000 in
theorem exists_soundProfileOrder_completion
    {O : Set SpaceTime} (hO : IsOpen O) {p : ℝ} (hp : 0 < p)
    {N n : ℕ} (hn : 2 ≤ n) (hN : n < N)
    {Z : SpaceTime → SoundState} {φ : SpaceTime → ℝ} {V : ℕ → SoundProfile}
    {M : SpaceTime → SoundState} {P₀ : SoundProfile} {k : SpaceTime × ℝ → Space}
    {a : SpaceTime → Space} {f d : SpaceTime × ℝ → ℝ}
    (hZ : ContDiffOn ℝ ∞ Z O) (hφ : ContDiffOn ℝ ∞ φ O) :
    let Ω := O ×ˢ (univ : Set ℝ)
    let v (z : SpaceTime) := (Z z).fst
    let m := spatialGradient φ
    let S (w : SpaceTime × ℝ) := M w.1+P₀ w
    let K (w : SpaceTime × ℝ) : SoundState := (k w,0)
    let G (w : SpaceTime × ℝ) := profileKnownForce n (m w.1) V w+
      (⟪m w.1,(S w).fst⟫ • (d w • a w.1),0)
    let F (w : SpaceTime × ℝ) := profileLinearized Z (V n) w+G w
    V n = (fun w => S w+K w) →
    ContDiffOn ℝ ∞ S Ω → ContDiffOn ℝ ∞ k Ω →
    (∀ z ∈ O, materialDerivative v φ z = 0 ∧
      (Z z).snd ≠ 0 ∧ m z ≠ 0 ∧ ⟪m z,a z⟫ = 0) →
    (∀ w ∈ Ω, V 1 w = (f w • a w.1,0) ∧
      profileAngleDerivative (V 1) w = (d w • a w.1,0)) →
    (∀ w ∈ Ω, ⟪m w.1,k w⟫ = 0) →
    (∀ z ∈ O, averageOf p (fun θ => V n (z,θ)) = M z) →
    ContDiffOn ℝ ∞ F Ω →
    (∀ z ∈ O, Function.Periodic (fun θ => F (z,θ)) p) →
    (∀ z ∈ O, Continuous (fun θ => G (z,θ))) →
    (∀ z ∈ O, soundJetResidual (Z z) (fderiv ℝ M z)+
      soundSpaceOperator (M z) (fderiv ℝ Z z) = -averageOf p (fun θ => G (z,θ))) →
    (∀ w ∈ Ω, materialDerivative v (fun y => k (y,w.2)) w.1 =
      Ray.amplitudeRhs (velocityJacobian v w.1) (m w.1) (k w) -
      phaseTransverse (m w.1) (profileLinearized Z S w+G w).fst) →
    (∀ z ∈ O, averageOf p (fun θ => F (z,θ)) = 0) ∧
    ∃ W : SoundProfile, ContDiffOn ℝ ∞ W Ω ∧
      EqOn W (fun w => -phaseAcousticInverse (Z w.1).snd (m w.1)
        (normalizedPrimitive p (fun θ => F (w.1,θ)) w.2)) Ω ∧
      (∀ z ∈ O, Function.Periodic (fun θ => W (z,θ)) p ∧ averageOf p (fun θ => W (z,θ)) = 0) ∧
      (∀ z ∈ O, (∀ θ, F (z,θ) = F (z,0)) → ∀ θ, W (z,θ) = 0) ∧
      let V' := Function.update V (n+1) W
      (∀ j < n, soundProfileCoefficient N j Z φ V' = soundProfileCoefficient N j Z φ V) ∧
        EqOn (soundProfileCoefficient N n Z φ V') 0 Ω := by
  intro Ω v m S K G F hVn hS hk hGeo hLead hOrth hAvg hF hPer hG hMean hTrans
  have hΩ : IsOpen Ω := hO.prod isOpen_univ
  have hK : ContDiffOn ℝ ∞ K Ω := hk.prodMk contDiffOn_const
  have hV : ContDiffOn ℝ ∞ (V n) Ω := by rw [hVn]; exact hS.add hK
  have hMeanZero (z : SpaceTime) (hz : z ∈ O) : averageOf p (fun θ => F (z,θ)) = 0 := by
    have hFc : Continuous (fun θ => F (z,θ)) := by
      apply continuousOn_univ.mp
      exact hF.continuousOn.comp ((continuous_const.prodMk continuous_id).continuousOn)
        (fun θ _ => ⟨hz,mem_univ θ⟩)
    have hLc : Continuous (fun θ => profileLinearized Z (V n) (z,θ)) := by
      convert hFc.sub (hG z hz) using 1
      funext θ
      exact (add_sub_cancel_right _ _).symm
    have hAg : (fun y => averageOf p (fun θ => V n (y,θ))) =ᶠ[𝓝 z] M :=
      Filter.mem_of_superset (hO.mem_nhds hz) (fun y hy => hAvg y hy)
    have hL := profileLinearized_average_on_open hp.le hO Z hV hz
    rw [hAg.fderiv_eq (𝕜 := ℝ),hAvg z hz,hMean z hz] at hL
    have hAdd : averageOf p (fun θ => F (z,θ)) =
        averageOf p (fun θ => profileLinearized Z (V n) (z,θ))+
          averageOf p (fun θ => G (z,θ)) := by
      change averageOf p (fun θ => profileLinearized Z (V n) (z,θ)+G (z,θ)) = _
      unfold averageOf
      rw [intervalIntegral.integral_add (hLc.intervalIntegrable _ _) ((hG z hz).intervalIntegrable _ _),
        smul_add]
    rw [hAdd,hL,neg_add_cancel]
  have hLong (w : SpaceTime × ℝ) (hw : w ∈ Ω) : ∃ b : ℝ, (F w).fst = b • m w.1 := by
    have hz := hw.1
    have hZS := (hZ.contDiffAt (hO.mem_nhds hz)).differentiableAt (by simp)
    have hSd := (hS.contDiffAt (hΩ.mem_nhds hw)).differentiableAt (by simp)
    have hKd := (hK.contDiffAt (hΩ.mem_nhds hw)).differentiableAt (by simp)
    have he : (fun y => (v y,(Z y).snd)) = Z := funext fun _ => Prod.mk.eta
    have hD := profileLinearized_eq_slice (V := K) (z := w.1) (θ := w.2) hZS.fst hZS.snd
      (by simpa only [Prod.mk.eta] using hKd)
    rw [he] at hD
    have hRest : F w =
        soundLinearization v (fun y => (Z y).snd) (fun y => k (y,w.2)) 0 w.1+
          (profileLinearized Z S w+G w) := by
      change profileLinearized Z (V n) w+G w = _
      rw [hVn,profileLinearized_add hSd hKd,hD]
      change profileLinearized Z S w+
        soundLinearization v (fun y => (Z y).snd) (fun y => k (y,w.2)) 0 w.1+G w = _
      abel
    rw [hRest,Prod.fst_add]
    exact longitudinal_remainder_of_forced_amplitude (c := fun y => (Z y).snd)
      (hGeo w.1 hz).2.2.1 (hTrans w hw)
  let F' (w : SpaceTime × ℝ) :=
    profileLinearized Z (V n) w+profileKnownForce n (m w.1) V w+
      (⟪m w.1,(V n w).fst⟫ • (d w • a w.1),0)
  have hEq : EqOn F' F Ω := by
    intro w hw
    have hInner : ⟪m w.1,(V n w).fst⟫_ℝ = ⟪m w.1,(S w).fst⟫_ℝ := by
      rw [congrFun hVn w,Prod.fst_add,inner_add_right,show (K w).fst = k w from rfl,hOrth w hw,add_zero]
    dsimp only [F',F,G]
    rw [hInner,add_assoc]
  have hF' : ContDiffOn ℝ ∞ F' Ω := hF.congr hEq
  have hSlices (z : SpaceTime) (hz : z ∈ O) :
      (fun θ => F' (z,θ)) = (fun θ => F (z,θ)) :=
    funext fun θ => hEq ⟨hz,mem_univ θ⟩
  have hPeriod (z : SpaceTime) (hz : z ∈ O) :
      Function.Periodic (fun θ => F' (z,θ)) p ∧ averageOf p (fun θ => F' (z,θ)) = 0 := by
    rw [hSlices z hz]
    exact ⟨hPer z hz,hMeanZero z hz⟩
  obtain ⟨W,hW,hFormula,hPeriodW,hSupport,hLower,hNext⟩ :=
    exists_fill_longitudinal_profile hO hp hn hN (V := V) (a := a) (f := f) (d := d)
    hZ hφ hGeo hLead hF' hPeriod (fun w hw => by
      change ∃ b : ℝ, (F' w).fst = b • m w.1
      rw [hEq hw]
      exact hLong w hw)
  refine ⟨hMeanZero,W,hW,?_,hPeriodW,?_,hLower,hNext⟩
  · intro w hw
    have hForm := congrFun hFormula w
    change W w = -phaseAcousticInverse (Z w.1).snd (m w.1)
      (normalizedPrimitive p (fun θ => F' (w.1,θ)) w.2) at hForm
    rw [hSlices w.1 hw.1] at hForm
    exact hForm
  · intro z hz hConst
    exact hSupport z hz (fun θ => by
      change F' (z,θ) = F' (z,0)
      rw [hEq ⟨hz,mem_univ θ⟩,hEq ⟨hz,mem_univ (0:ℝ)⟩,hConst θ])

end ChaplyginBlowup.Acoustic
