import ChaplyginBlowup.SmoothParticleFlowPaths

/-! The Volterra inverse gives the actual continuous solution and its
smooth dependence on the label and angle. The inverse-map argument is
adapted from OpenAI, NavierStokesAndEuler, Euler/LinearDuhamelParameter.lean,
revision f9e8bc5b38b6e212696e8a30e3e91517af887bbd, Apache-2.0.
See ThirdParty/OpenAI-LICENSE.txt. -/

noncomputable section

open Set ContinuousLinearMap
open scoped ContDiff

namespace ChaplyginBlowup

open TimeSobolev EulerContinuousTimeIntegral EulerContinuousPathCalculus

variable {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E] [CompleteSpace E]

def pathVolterra {T : ℝ} (hT : 0 ≤ T) (B : Trace T (E →L[ℝ] E)) :
    Trace T E →L[ℝ] Trace T E :=
  ContinuousLinearMap.id ℝ _ - (integral T hT).comp (multiplier B)

def linearPathSolution {T : ℝ} (hT : 0 ≤ T) (B : Trace T (E →L[ℝ] E))
    (F : Trace T E) (x : E) : Trace T E :=
  (pathVolterra hT B).inverse
    (ContinuousLinearMap.const ℝ (Icc (0:ℝ) T) x + integral T hT F)

theorem linearPathSolution_eq_integral {T : ℝ} (hT : 0 ≤ T)
    (B : Trace T (E →L[ℝ] E)) (F : Trace T E) (x : E) :
    let U := linearPathSolution hT B F x
    U = ContinuousLinearMap.const ℝ (Icc (0:ℝ) T) x +
      integral T hT (multiplier B U + F) := by
  intro U
  obtain ⟨L,hL⟩ := exists_pathVolterraEquiv hT B
  change (L : Trace T E →L[ℝ] Trace T E) = pathVolterra hT B at hL
  let V := ContinuousLinearMap.const ℝ (Icc (0:ℝ) T) x
  let I := integral (E := E) T hT
  have he : pathVolterra hT B U = V + I F := by
    change pathVolterra hT B ((pathVolterra hT B).inverse (V+I F)) = _
    rw [← hL,inverse_equiv]
    exact L.apply_symm_apply _
  have h' : U-I (multiplier B U) = V+I F := he
  calc
    U = V+I F+I (multiplier B U) := sub_eq_iff_eq_add.mp h'
    _ = _ := by rw [map_add]; abel

theorem linearPathSolution_initial {T : ℝ} (hT : 0 ≤ T)
    (B : Trace T (E →L[ℝ] E)) (F : Trace T E) (x : E) :
    linearPathSolution hT B F x (leftEndpoint hT) = x := by
  have h := congrArg (fun w : Trace T E => w (leftEndpoint hT))
    (linearPathSolution_eq_integral hT B F x)
  change linearPathSolution hT B F x (leftEndpoint hT) =
    x+integral T hT (multiplier B (linearPathSolution hT B F x)+F) ⟨0,le_rfl,hT⟩ at h
  simpa only [integral_initial,add_zero] using h

theorem linearPathSolution_hasDerivWithinAt {T : ℝ} (hT : 0 ≤ T)
    (B : Trace T (E →L[ℝ] E)) (F : Trace T E) (x : E) (t : Icc (0:ℝ) T) :
    let U := linearPathSolution hT B F x
    HasDerivWithinAt (traceExtension hT U) (B t (U t)+F t) (Icc 0 T) t := by
  intro U
  let H := multiplier B U+F
  have he : U = ContinuousLinearMap.const ℝ (Icc (0:ℝ) T) x+integral T hT H :=
    linearPathSolution_eq_integral hT B F x
  have he' : traceExtension hT U = fun t => x+traceExtension hT (integral T hT H) t := by
    funext t
    rw [he]
    rfl
  rw [he']
  exact (integral_hasDerivWithinAt T hT H t).const_add x

theorem pathVolterraInverse_contDiffOn {P : Type*} [NormedAddCommGroup P] [NormedSpace ℝ P]
    {O : Set P} {T : ℝ} (hT : 0 ≤ T) {n : ℕ∞ω}
    {B : P → Trace T (E →L[ℝ] E)} (hB : ContDiffOn ℝ n B O) :
    ContDiffOn ℝ n (fun z => (pathVolterra hT (B z)).inverse) O := by
  let C : Trace T (E →L[ℝ] E) →L[ℝ] (Trace T E →L[ℝ] Trace T E) :=
    coefficientMap (K := Icc (0:ℝ) T) (E := E) (F := E)
  have hM : ContDiffOn ℝ n (fun z => multiplier (B z)) O := by
    change ContDiffOn ℝ n (C ∘ B) O
    have hC : ContDiff ℝ n (C : Trace T (E →L[ℝ] E) → (Trace T E →L[ℝ] Trace T E)) :=
      ContinuousLinearMap.contDiff (𝕜 := ℝ) (n := n) (E := Trace T (E →L[ℝ] E))
        (F := Trace T E →L[ℝ] Trace T E) C
    exact hC.comp_contDiffOn (f := B) hB
  have hd : ContDiffOn ℝ n (fun z => pathVolterra hT (B z)) O :=
    contDiffOn_const.sub (contDiffOn_const.clm_comp hM)
  intro z hz
  obtain ⟨L,hL⟩ := exists_pathVolterraEquiv hT (B z)
  change (L : Trace T E →L[ℝ] Trace T E) = pathVolterra hT (B z) at hL
  have h : ContDiffAt ℝ n ContinuousLinearMap.inverse (pathVolterra hT (B z)) :=
    hL ▸ contDiffAt_map_inverse L
  exact h.comp_contDiffWithinAt z (hd z hz)

theorem linearPathSolution_contDiffOn {P : Type*} [NormedAddCommGroup P] [NormedSpace ℝ P]
    {O : Set P} {T : ℝ} (hT : 0 ≤ T) {n : ℕ∞ω}
    {B : P → Trace T (E →L[ℝ] E)} {F : P → Trace T E} {x : P → E}
    (hB : ContDiffOn ℝ n B O) (hF : ContDiffOn ℝ n F O) (hx : ContDiffOn ℝ n x O) :
    ContDiffOn ℝ n (fun z => linearPathSolution hT (B z) (F z) (x z)) O := by
  have hInv := pathVolterraInverse_contDiffOn hT hB
  exact hInv.clm_apply
    (((ContinuousLinearMap.const ℝ (Icc (0:ℝ) T)).contDiff.comp_contDiffOn hx).add
      ((integral T hT).contDiff.comp_contDiffOn hF))

end ChaplyginBlowup
