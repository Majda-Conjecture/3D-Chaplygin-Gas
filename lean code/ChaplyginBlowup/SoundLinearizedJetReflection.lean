import ChaplyginBlowup.SoundReflection
import ChaplyginBlowup.SoundProfileJet

/-! Reflection equivariance of the actual Chaplygin linearization for
arbitrary corrections. This uses the parity argument of the forced
Euler formalization (EulerBlowup/S4/Iteration.lean at d012468), with
the scalar sound-speed component kept even under the reflection. -/

noncomputable section

open Set Filter ContinuousLinearMap
open scoped ContDiff Topology

namespace ChaplyginBlowup.Acoustic

def soundStateReflect : SoundState →L[ℝ] SoundState :=
  (-ContinuousLinearMap.fst ℝ Space ℝ).prod (ContinuousLinearMap.snd ℝ Space ℝ)

@[simp] theorem soundStateReflect_apply (U : SoundState) :
    soundStateReflect U = (-U.fst,U.snd) := rfl

def soundJetReflect (J : SoundJet) : SoundJet :=
  (soundStateReflect.comp J).comp soundSpaceReflect

theorem soundSpaceOperator_reflect (U : SoundState) (J : SoundJet) :
    soundSpaceOperator (soundStateReflect U) (soundJetReflect J) =
      soundStateReflect (soundSpaceOperator U J) := by
  let B := soundJetReflect J
  have hAdv : B (0,-U.1) = soundStateReflect (J (0,U.1)) := by
    change soundStateReflect (J (0,-(-U.1))) = _
    rw [neg_neg]
  have hAxis (i : Fin 3) : B (0,axis i) = ((J (0,axis i)).1,-(J (0,axis i)).2) := by
    change soundStateReflect (J (0,-axis i)) = _
    rw [show ((0:ℝ),-axis i) = -((0:ℝ),axis i) by simp,map_neg]
    simp only [soundStateReflect_apply,Prod.fst_neg,Prod.snd_neg,neg_neg]
  change
    ((B (0,-U.1)).1 - U.2 • (∑ i : Fin 3, (B (0,axis i)).2 • axis i),
      (B (0,-U.1)).2 - U.2 * (∑ i : Fin 3, (B (0,axis i)).1 i)) =
    (-((J (0,U.1)).1 - U.2 • (∑ i : Fin 3, (J (0,axis i)).2 • axis i)),
      (J (0,U.1)).2 - U.2 * (∑ i : Fin 3, (J (0,axis i)).1 i))
  apply Prod.ext <;>
    simp only [hAdv,hAxis,Prod.fst,Prod.snd,soundStateReflect_apply,neg_smul,smul_neg,
      Finset.sum_neg_distrib] <;> abel

theorem soundJetResidual_reflect (U : SoundState) (J : SoundJet) :
    soundJetResidual (soundStateReflect U) (soundJetReflect J) =
      soundStateReflect (soundJetResidual U J) := by
  have hTime : soundJetReflect J (1,0) = soundStateReflect (J (1,0)) := by
    simp [soundJetReflect]
  rw [soundJetResidual,soundJetResidual,hTime,soundSpaceOperator_reflect,map_add]

private theorem soundResidual_eq_temporal_add_quadratic {W : SpaceTime → SoundState}
    {z : SpaceTime} (hW : DifferentiableAt ℝ W z) :
    soundResidual (fun y => (W y).fst) (fun y => (W y).snd) z =
      fderiv ℝ W z ((1,0):SpaceTime) +
        soundQuadraticResidual (fun y => (W y).fst) (fun y => (W y).snd) z := by
  let w (y : SpaceTime) := (W y).fst
  let σ (y : SpaceTime) := (W y).snd
  have hProd : fderiv ℝ W z = (fderiv ℝ w z).prod (fderiv ℝ σ z) := by
    exact (hW.fst.hasFDerivAt.prodMk hW.snd.hasFDerivAt).fderiv
  have hVec : ((1,w z):SpaceTime) = ((1,0):SpaceTime)+(0,w z) := by simp
  change soundResidual w σ z = fderiv ℝ W z (1,0) + soundQuadraticResidual w σ z
  rw [hProd]
  apply Prod.ext
  · have hJac : velocityJacobian w z (w z) = fderiv ℝ w z (0,w z) :=
      velocityJacobian_apply (v := w) hW.fst (w z)
    simp only [soundResidual,soundQuadraticResidual,materialDerivative,Prod.fst_add,
      ContinuousLinearMap.prod_apply]
    rw [hVec,map_add,hJac]
    abel
  · simp only [soundResidual,soundQuadraticResidual,materialDerivative,Prod.snd_add,
      ContinuousLinearMap.prod_apply]
    rw [hVec,map_add]
    ring

theorem soundLinearization_eq_firstJets {Z W : SpaceTime → SoundState}
    {z : SpaceTime} (hZ : DifferentiableAt ℝ Z z) (hW : DifferentiableAt ℝ W z) :
    soundLinearization (fun y => (Z y).fst) (fun y => (Z y).snd)
      (fun y => (W y).fst) (fun y => (W y).snd) z =
      soundJetResidual (Z z) (fderiv ℝ W z) + soundSpaceOperator (W z) (fderiv ℝ Z z) := by
  have hQ : soundQuadraticResidual (fun y => (W y).fst) (fun y => (W y).snd) z =
      soundSpaceOperator (W z) (fderiv ℝ W z) := by
    have h := soundResidual_eq_temporal_add_quadratic hW
    have h₁ : soundJetResidual (W z) (fderiv ℝ W z) =
        soundResidual (fun y => (W y).fst) (fun y => (W y).snd) z :=
      soundJetResidual_eq_soundResidual hW.fst hW.snd
    rw [← h₁,soundJetResidual] at h
    exact (add_left_cancel h).symm
  have hZ₀ : soundJetResidual (Z z) (fderiv ℝ Z z) =
      soundResidual (fun y => (Z y).fst) (fun y => (Z y).snd) z :=
    soundJetResidual_eq_soundResidual hZ.fst hZ.snd
  have hZ₁ : soundJetResidual ((Z+W) z) (fderiv ℝ (Z+W) z) =
      soundResidual (fun y => ((Z+W) y).fst) (fun y => ((Z+W) y).snd) z :=
    soundJetResidual_eq_soundResidual (hZ.add hW).fst (hZ.add hW).snd
  have h := soundResidual_add_eq hZ.fst hW.fst hZ.snd hW.snd
  change soundResidual (fun y => ((Z+W) y).fst) (fun y => ((Z+W) y).snd) z = _ at h
  rw [← hZ₁,← hZ₀,hQ,fderiv_add hZ hW] at h
  simp only [soundJetResidual,Pi.add_apply,map_add,add_apply,LinearMap.add_apply] at h ⊢
  let B := fderiv ℝ Z z (1,0) + soundSpaceOperator (Z z) (fderiv ℝ Z z)
  let Q := soundSpaceOperator (W z) (fderiv ℝ W z)
  calc
    _ = (B + soundLinearization (fun y => (Z y).fst) (fun y => (Z y).snd)
        (fun y => (W y).fst) (fun y => (W y).snd) z + Q)-B-Q := by abel
    _ = _ := by
      dsimp only [B,Q]
      rw [← h]
      abel

def reflectSoundCorrection (W : SpaceTime → SoundState) : SpaceTime → SoundState :=
  soundStateReflect ∘ W ∘ soundSpaceReflect

theorem fderiv_reflectSoundCorrection {W : SpaceTime → SoundState} {z : SpaceTime}
    (hW : DifferentiableAt ℝ W (soundSpaceReflect z)) :
    fderiv ℝ (reflectSoundCorrection W) z =
      soundJetReflect (fderiv ℝ W (soundSpaceReflect z)) :=
  (soundStateReflect.hasFDerivAt.comp z (hW.hasFDerivAt.comp z soundSpaceReflect.hasFDerivAt)).fderiv

theorem soundLinearization_reflectCorrection {O : Set SpaceTime} (hO : IsOpen O)
    (hMap : MapsTo soundSpaceReflect O O) {Z W : SpaceTime → SoundState}
    (hZ : DifferentiableOn ℝ Z O) (hW : DifferentiableOn ℝ W O)
    (hParity : EqOn (reflectSoundCorrection Z) Z O) {z : SpaceTime} (hz : z ∈ O) :
    let V := reflectSoundCorrection W
    soundLinearization (fun y => (Z y).fst) (fun y => (Z y).snd)
      (fun y => (V y).fst) (fun y => (V y).snd) z =
      soundStateReflect (soundLinearization (fun y => (Z y).fst) (fun y => (Z y).snd)
        (fun y => (W y).fst) (fun y => (W y).snd) (soundSpaceReflect z)) := by
  intro V
  have hZ₀ := (hZ z hz).differentiableAt (hO.mem_nhds hz)
  have hZ₁ := (hZ _ (hMap hz)).differentiableAt (hO.mem_nhds (hMap hz))
  have hW₁ := (hW _ (hMap hz)).differentiableAt (hO.mem_nhds (hMap hz))
  have hV : DifferentiableAt ℝ V z := soundStateReflect.differentiableAt.comp z
    (hW₁.comp z soundSpaceReflect.differentiableAt)
  have he : reflectSoundCorrection Z =ᶠ[𝓝 z] Z :=
    Filter.mem_of_superset (hO.mem_nhds hz) hParity
  have hDZ : fderiv ℝ Z z = soundJetReflect (fderiv ℝ Z (soundSpaceReflect z)) :=
    (he.fderiv_eq (𝕜 := ℝ)).symm.trans (fderiv_reflectSoundCorrection hZ₁)
  rw [soundLinearization_eq_firstJets hZ₀ hV,soundLinearization_eq_firstJets hZ₁ hW₁,
    hDZ,show fderiv ℝ V z = _ from fderiv_reflectSoundCorrection hW₁,
    ← hParity hz,map_add]
  change soundJetResidual (soundStateReflect (Z (soundSpaceReflect z))) _ +
    soundSpaceOperator (soundStateReflect (W (soundSpaceReflect z))) _ = _
  rw [soundJetResidual_reflect,soundSpaceOperator_reflect]

theorem soundLinearization_scaledSum {Z W V : SpaceTime → SoundState}
    {z : SpaceTime} (hZ : DifferentiableAt ℝ Z z) (hW : DifferentiableAt ℝ W z)
    (hV : DifferentiableAt ℝ V z) (r : ℝ) :
    let L (U : SpaceTime → SoundState) :=
      soundLinearization (fun y => (Z y).fst) (fun y => (Z y).snd)
        (fun y => (U y).fst) (fun y => (U y).snd) z
    L (r • (W+V)) = r • (L W+L V) := by
  intro L
  dsimp only [L]
  rw [soundLinearization_eq_firstJets hZ ((hW.add hV).const_smul r),
    soundLinearization_eq_firstJets hZ hW,soundLinearization_eq_firstJets hZ hV,
    fderiv_const_smul (hW.add hV),fderiv_add hW hV]
  simp only [soundJetResidual,Pi.smul_apply,Pi.add_apply,map_smul,map_add,smul_apply,
    add_apply,LinearMap.smul_apply,LinearMap.add_apply,smul_add]
  abel

def averageSoundCorrection (W : SpaceTime → SoundState) : SpaceTime → SoundState :=
  (1/2:ℝ) • (W+reflectSoundCorrection W)

theorem averageSoundCorrection_reflection (W : SpaceTime → SoundState) :
    reflectSoundCorrection (averageSoundCorrection W) = averageSoundCorrection W := by
  funext z
  have hR : soundSpaceReflect (soundSpaceReflect z) = z := by simp
  have hS (u : SoundState) : soundStateReflect (soundStateReflect u) = u := by simp
  change soundStateReflect ((1/2:ℝ) •
    (W (soundSpaceReflect z) + soundStateReflect (W (soundSpaceReflect (soundSpaceReflect z))))) =
      (1/2:ℝ) • (W z+soundStateReflect (W (soundSpaceReflect z)))
  rw [map_smul,map_add,hR,hS,add_comm]

theorem averageSoundCorrection_initial {W : SpaceTime → SoundState}
    (hW : ∀ x, (W (0,x)).snd = 0) (x : Space) :
    (averageSoundCorrection W (0,x)).snd = 0 := by
  change ((1/2:ℝ) • (W (0,x) + soundStateReflect (W (0,-x)))).snd = 0
  simp only [Prod.smul_snd,Prod.snd_add,soundStateReflect_apply,hW,add_zero,smul_zero]

/-- The parity projection preserves the equation with the same forcing.
It can be applied to a classical correction of the weighted solve. -/
theorem soundLinearization_averageCorrection_eqOn {O : Set SpaceTime} (hO : IsOpen O)
    (hMap : MapsTo soundSpaceReflect O O) {Z W F : SpaceTime → SoundState}
    (hZ : DifferentiableOn ℝ Z O) (hW : DifferentiableOn ℝ W O)
    (hParity : EqOn (reflectSoundCorrection Z) Z O)
    (hForce : EqOn (reflectSoundCorrection F) F O)
    (hEq : EqOn (soundLinearization (fun y => (Z y).fst) (fun y => (Z y).snd)
      (fun y => (W y).fst) (fun y => (W y).snd)) F O) :
    let V := averageSoundCorrection W
    EqOn (soundLinearization (fun y => (Z y).fst) (fun y => (Z y).snd)
      (fun y => (V y).fst) (fun y => (V y).snd)) F O := by
  intro V z hz
  have hZ₀ := (hZ z hz).differentiableAt (hO.mem_nhds hz)
  have hW₀ := (hW z hz).differentiableAt (hO.mem_nhds hz)
  have hW₁ := (hW _ (hMap hz)).differentiableAt (hO.mem_nhds (hMap hz))
  have hV₀ : DifferentiableAt ℝ (reflectSoundCorrection W) z :=
    soundStateReflect.differentiableAt.comp z (hW₁.comp z soundSpaceReflect.differentiableAt)
  change soundLinearization (fun y => (Z y).fst) (fun y => (Z y).snd)
    (fun y => (((1/2:ℝ) • (W+reflectSoundCorrection W)) y).fst)
    (fun y => (((1/2:ℝ) • (W+reflectSoundCorrection W)) y).snd) z = F z
  have hSum := soundLinearization_scaledSum hZ₀ hW₀ hV₀ (1/2)
  have hRef := soundLinearization_reflectCorrection hO hMap hZ hW hParity hz
  dsimp only at hSum hRef
  rw [hSum,hEq hz,hRef,hEq (hMap hz)]
  change (1/2:ℝ) • (F z+reflectSoundCorrection F z) = F z
  rw [hForce hz,← two_smul ℝ (F z),smul_smul] <;> norm_num

end ChaplyginBlowup.Acoustic
