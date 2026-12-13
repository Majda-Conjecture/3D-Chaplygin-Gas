import ChaplyginBlowup.RayClosedNormalPaths
import ChaplyginBlowup.RayFirstAmplitudePaths
import ChaplyginBlowup.RayParticleActivation

/-! Zero-history rays and amplitudes from the actual closed particle
paths. The normal is the inverse transpose of the same flow Jacobian. -/

noncomputable section

open Set ContinuousLinearMap InnerProductSpace
open EulerContinuousTimeIntegral
open scoped ContDiff RealInnerProductSpace

namespace ChaplyginBlowup.Acoustic

open Ray TimeSobolev

set_option maxHeartbeats 11000000 in
/-- The closed particle trace and its integral equation give the
canonical transported normal and the amplitude with constant initial
value. All derivative assertions use the original closed interval. -/
theorem closedParticle_exists_zeroHistory_family {T : ℝ} (hT : 0 ≤ T)
    (A : SmoothTimeField (Icc (0:ℝ) T) Space Space)
    {X v : SpaceTime → Space} {P : Space → Trace T Space}
    (hP : ContDiff ℝ ∞ P)
    (hEq : ∀ a, P a = (ContinuousLinearMap.const ℝ (Icc (0:ℝ) T)) a+
      integral T hT (A.superposition (P a)))
    (hA : ∀ (t : Icc (0:ℝ) T) x, A.field t x = v (t,x))
    (hPX : ∀ a (t : Icc (0:ℝ) T), P a t = X (t,a))
    {n u₀ : Space} (hn : n ≠ 0) (hOrth : ⟪n,u₀⟫ = 0) :
    let I := Icc (0:ℝ) T
    let M (a : Space) (s : ℝ) := velocityJacobian v (flowLift X (s,a))
    let r (a : Space) (s : ℝ) := transportedPhaseCovector X n (s,a)
    ∃ u : Space → ℝ → Space,
      (∀ a, r a 0 = n ∧ u a 0 = u₀) ∧
      (∀ t ∈ I, ContDiff ℝ ∞ (fun a => M a t)) ∧
      (∀ a, ContinuousOn (M a) I) ∧
      ∀ a t, t ∈ I →
        r a t ≠ 0 ∧ ⟪r a t,u a t⟫ = 0 ∧
        HasDerivWithinAt (r a) (-(M a t).adjoint (r a t)) I t ∧
        HasDerivWithinAt (u a) (amplitudeRhs (M a t) (r a t) (u a t)) I t := by
  intro I M r
  have normal := exists_closedParticle_normalPaths hT A hP hEq hn
  rcases normal with ⟨J,m,hJ,hm,hm₀,hNormal⟩
  have hM (a : Space) (t : I) : J a t = M a t := by
    rw [(hNormal a t).1,hPX a t]
    change fderiv ℝ (A.field t : Space → Space) (X (t,a)) = fderiv ℝ (fun x => v (t,x)) (X (t,a))
    rw [show (A.field t : Space → Space) = (fun x => v (t,x)) from funext (hA t)]
  have hmR (a : Space) (t : I) : m a t = r a t := by
    rw [(hNormal a t).2.1]
    change (Ring.inverse (fderiv ℝ (fun x => P x t) a)).adjoint n =
      (Ring.inverse (fderiv ℝ (fun x => X (t,x)) a)).adjoint n
    rw [funext (fun x => hPX x t)]
  have amp := exists_firstAmplitude_paths hT hJ hm
    (fun a t => (hNormal a t).2.2.1) (fun a t => (hNormal a t).2.2.2)
    (u₀ := fun _ => u₀) contDiff_const (fun a => by rw [hm₀ a]; exact hOrth)
  rcases amp with ⟨U,_,hU₀,_,hU⟩
  let u (a : Space) := traceExtension hT (U a)
  have uRead (a : Space) (t : I) : u a t = U a t := by
    simp only [u,traceExtension,projIcc_of_mem hT t.property,Subtype.coe_eta]
  refine ⟨u,?_,?_,?_,?_⟩
  · intro a
    let t₀ := leftEndpoint hT
    exact ⟨(hmR a t₀).symm.trans (hm₀ a),(uRead a t₀).trans (hU₀ a)⟩
  · intro t ht
    let j : I := ⟨t,ht⟩
    let eval : Trace T (Space →L[ℝ] Space) →L[ℝ] (Space →L[ℝ] Space) :=
      ContinuousMap.evalCLM ℝ j
    have same : eval ∘ J = fun a => M a t := funext (fun a => hM a j)
    rw [← same]
    exact eval.contDiff.comp hJ
  · intro a
    have smooth := (J a).continuous.comp (continuous_projIcc (a := (0:ℝ)) (b := T) (h := hT))
    apply smooth.continuousOn.congr
    intro t ht
    refine (hM a ⟨t,ht⟩).symm.trans ?_
    change J a ⟨t,ht⟩ = J a (projIcc 0 T hT t)
    rw [projIcc_of_mem hT ht]
  · intro a t ht
    let j : I := ⟨t,ht⟩
    have hN0 : r a t ≠ 0 := (hmR a j) ▸ (hNormal a j).2.2.1
    have hUj := hU a j
    rw [hM a j,hmR a j,← uRead a j] at hUj
    have hD := (hNormal a j).2.2.2
    rw [hM a j,hmR a j] at hD
    refine ⟨hN0,hUj.1,hD.congr_of_mem ?_ ht,hUj.2⟩
    intro s hs
    rw [traceExtension,projIcc_of_mem hT hs]
    exact (hmR a ⟨s,hs⟩).symm

end ChaplyginBlowup.Acoustic
