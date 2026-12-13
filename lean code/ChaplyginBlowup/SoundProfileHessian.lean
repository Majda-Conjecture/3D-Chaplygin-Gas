import ChaplyginBlowup.OrderedDerivatives
import ChaplyginBlowup.MorawetzCurrent
import ChaplyginBlowup.SoundEnthalpyCalculus
import ChaplyginBlowup.PacketCurvatureBound
import Mathlib.Analysis.Calculus.ContDiff.Deriv

/-! The exact Hessian of the second sound-speed profile. The formula
identifies which terms survive two fast derivatives. -/

noncomputable section

open ContinuousLinearMap InnerProductSpace
open scoped ContDiff RealInnerProductSpace

namespace ChaplyginBlowup.Acoustic

variable {X : Type*} [NormedAddCommGroup X] [NormedSpace ℝ X]

def scalarPhaseEval (frequency : ℝ) (φ : X → ℝ) (g : ℝ → ℝ) (x : X) : ℝ := g (frequency*φ x)

private theorem direction_real_product {d : X} {f g : X → ℝ} {x : X}
    (hf : DifferentiableAt ℝ f x) (hg : DifferentiableAt ℝ g x) :
    directional d (fun y => f y*g y) x =
      directional d f x*g x+f x*directional d g x := by
  change fderiv ℝ (fun y => f y*g y) x d = _
  rw [fderiv_fun_mul hf hg]
  simp only [directional,add_apply,smul_apply,smul_eq_mul]
  ring

private theorem direction_real_add {d : X} {f g : X → ℝ} {x : X}
    (hf : DifferentiableAt ℝ f x) (hg : DifferentiableAt ℝ g x) :
    directional d (fun y => f y+g y) x =
      directional d f x+directional d g x := by
  simp only [directional,fderiv_fun_add hf hg,add_apply]

private theorem direction_real_scale (r : ℝ) (d : X) (u : X → ℝ) (x : X) :
    directional d (fun y => r*u y) x = r*directional d u x := by
  change fderiv ℝ (r • u) x d = _
  rw [fderiv_const_smul_field]
  rfl

private theorem phaseEval_smooth (frequency : ℝ) {φ : X → ℝ} {g : ℝ → ℝ}
    (hφ : ContDiff ℝ ∞ φ) (hg : ContDiff ℝ ∞ g) :
    ContDiff ℝ ∞ (scalarPhaseEval frequency φ g) :=
  hg.comp (contDiff_const.mul hφ)

theorem phaseEval_directional (frequency : ℝ) {φ : X → ℝ} {g : ℝ → ℝ}
    (hφ : ContDiff ℝ ∞ φ) (hg : ContDiff ℝ ∞ g) (d : X) :
    directional d (scalarPhaseEval frequency φ g) =
      fun x => frequency*(scalarPhaseEval frequency φ (deriv g) x*directional d φ x) := by
  funext x
  have hd := ((hg.differentiable (by simp) (frequency*φ x)).hasFDerivAt.comp x
    ((hφ.differentiable (by simp) x).hasFDerivAt.const_smul frequency)).fderiv
  change fderiv ℝ (scalarPhaseEval frequency φ g) x = _ at hd
  rw [directional,hd,comp_apply,smul_apply,fderiv_eq_smul_deriv]
  simp only [smul_eq_mul,scalarPhaseEval,directional]
  ring

set_option maxHeartbeats 6800000 in
theorem phaseEval_two_directions (frequency : ℝ) {φ : X → ℝ} {g : ℝ → ℝ}
    (hφ : ContDiff ℝ ∞ φ) (hg : ContDiff ℝ ∞ g) (e d x : X) :
    directional e (directional d (scalarPhaseEval frequency φ g)) x =
      frequency^2*scalarPhaseEval frequency φ (deriv (deriv g)) x*directional e φ x*directional d φ x+
        frequency*scalarPhaseEval frequency φ (deriv g) x*directional e (directional d φ) x := by
  have hg' : ContDiff ℝ ∞ (deriv g) := (contDiff_infty_iff_deriv.mp hg).2
  have hD (w : X) : ContDiff ℝ ∞ (directional w φ) :=
    contDiffOn_univ.mp (directional_contDiffOn isOpen_univ w hφ.contDiffOn)
  rw [phaseEval_directional frequency hφ hg d,direction_real_scale,
    direction_real_product ((phaseEval_smooth frequency hφ hg').differentiable (by simp) x)
      ((hD d).differentiable (by simp) x),phaseEval_directional frequency hφ hg' e]
  ring

set_option maxHeartbeats 8300000 in
theorem second_sound_profile_hessian {frequency : ℝ} (hFrequency : frequency ≠ 0) {b φ : X → ℝ} {g : ℝ → ℝ}
    (hb : ContDiff ℝ ∞ b) (hφ : ContDiff ℝ ∞ φ) (hg : ContDiff ℝ ∞ g) (e d x : X) :
    let U := scalarPhaseEval frequency φ g
    let V := scalarPhaseEval frequency φ (deriv g)
    let W := scalarPhaseEval frequency φ (deriv (deriv g))
    directional e (directional d (fun y => (frequency^2)⁻¹*(b y*U y))) x =
      b x*W x*directional e φ x*directional d φ x+
      (directional d b x*V x*directional e φ x+
        directional e b x*V x*directional d φ x+
        b x*V x*directional e (directional d φ) x)/frequency+
      directional e (directional d b) x*U x/frequency^2 := by
  intro U V W
  have hu : ContDiff ℝ ∞ U := phaseEval_smooth frequency hφ hg
  have hB : ContDiff ℝ ∞ (directional d b) :=
    contDiffOn_univ.mp (directional_contDiffOn isOpen_univ d hb.contDiffOn)
  have hU : ContDiff ℝ ∞ (directional d U) :=
    contDiffOn_univ.mp (directional_contDiffOn isOpen_univ d hu.contDiffOn)
  have hd : directional d (fun y => b y*U y) =
      fun y => directional d b y*U y+b y*directional d U y := by
    funext y
    exact direction_real_product (hb.differentiable (by simp) y) (hu.differentiable (by simp) y)
  have hScale : directional d (fun y => (frequency^2)⁻¹*(b y*U y)) =
      fun y => (frequency^2)⁻¹*directional d (fun z => b z*U z) y :=
    funext (direction_real_scale (frequency^2)⁻¹ d (fun y => b y*U y))
  rw [hScale,direction_real_scale,hd,
    direction_real_add ((hB.mul hu).differentiable (by simp) x) ((hb.mul hU).differentiable (by simp) x),
    direction_real_product (hB.differentiable (by simp) x) (hu.differentiable (by simp) x),
    direction_real_product (hb.differentiable (by simp) x) (hU.differentiable (by simp) x)]
  have hDe : directional e U x = frequency*(V x*directional e φ x) :=
    congrFun (phaseEval_directional frequency hφ hg e) x
  have hDd : directional d U x = frequency*(V x*directional d φ x) :=
    congrFun (phaseEval_directional frequency hφ hg d) x
  have hDeD : directional e (directional d U) x =
      frequency^2*W x*directional e φ x*directional d φ x+
        frequency*V x*directional e (directional d φ) x := phaseEval_two_directions frequency hφ hg e d x
  rw [hDe,hDd,hDeD]
  field_simp [hFrequency] <;> ring

private theorem directional_eq_gradient_inner (f : Space → ℝ) (x e : Space) :
    directional e f x = ⟪gradient f x,e⟫ := (inner_gradient_left (𝕜 := ℝ)).symm

private theorem directional_twice_eq_hessian_inner {f : Space → ℝ} (hf : ContDiff ℝ ∞ f)
    (x e d : Space) :
    directional e (directional d f) x = ⟪fderiv ℝ (gradient f) x e,d⟫ := by
  let L := innerSL ℝ d
  have hD : directional d f = L ∘ gradient f := by
    funext y
    rw [directional_eq_gradient_inner]
    exact real_inner_comm _ _
  have hg := ((smooth_gradient hf).differentiable (by simp) x).hasFDerivAt
  rw [hD,directional,(L.hasFDerivAt.comp x hg).fderiv,comp_apply]
  exact real_inner_comm (fderiv ℝ (gradient f) x e) d

def secondSoundProfileHessianRemainder (frequency : ℝ) (b φ : Space → ℝ) (g : ℝ → ℝ) (x : Space) :
    Space →L[ℝ] Space :=
  (scalarPhaseEval frequency φ (deriv g) x/frequency) •
    (rankOne ℝ (gradient b x) (gradient φ x)+rankOne ℝ (gradient φ x) (gradient b x)+
      b x • fderiv ℝ (gradient φ) x) +
  (scalarPhaseEval frequency φ g x/frequency^2) • fderiv ℝ (gradient b) x

set_option maxHeartbeats 5600000 in
theorem second_sound_profile_hessian_operator {frequency : ℝ} (hFrequency : frequency ≠ 0)
    {b φ : Space → ℝ} {g : ℝ → ℝ} (hb : ContDiff ℝ ∞ b) (hφ : ContDiff ℝ ∞ φ)
    (hg : ContDiff ℝ ∞ g) (x : Space) :
    fderiv ℝ (gradient (fun y => (frequency^2)⁻¹*(b y*scalarPhaseEval frequency φ g y))) x =
      (b x*scalarPhaseEval frequency φ (deriv (deriv g)) x) • rankOne ℝ (gradient φ x) (gradient φ x)+
      secondSoundProfileHessianRemainder frequency b φ g x := by
  have hU : ContDiff ℝ ∞ (fun y => (frequency^2)⁻¹*(b y*scalarPhaseEval frequency φ g y)) :=
    contDiff_const.mul (hb.mul (phaseEval_smooth frequency hφ hg))
  apply ContinuousLinearMap.ext
  intro e
  apply ext_inner_right ℝ
  intro d
  have h := second_sound_profile_hessian hFrequency hb hφ hg e d x
  dsimp only at h
  rw [directional_twice_eq_hessian_inner hU x e d,
    directional_twice_eq_hessian_inner hφ x e d,directional_twice_eq_hessian_inner hb x e d] at h
  simp only [directional_eq_gradient_inner] at h
  rw [h]
  simp only [secondSoundProfileHessianRemainder,add_apply,smul_apply,rankOne_apply,
    inner_add_left,real_inner_smul_left]
  ring

theorem norm_secondSoundProfileHessianRemainder_le {frequency : ℝ} (hFrequency : 0 < frequency)
    (b φ : Space → ℝ) (g : ℝ → ℝ) (x : Space) :
    ‖secondSoundProfileHessianRemainder frequency b φ g x‖ ≤
      (|scalarPhaseEval frequency φ (deriv g) x| / frequency) *
        (2*‖gradient b x‖*‖gradient φ x‖+|b x| * ‖fderiv ℝ (gradient φ) x‖) +
      (|scalarPhaseEval frequency φ g x| / frequency^2)*‖fderiv ℝ (gradient b) x‖ := by
  unfold secondSoundProfileHessianRemainder
  apply (norm_add_le _ _).trans
  simp only [norm_smul,Real.norm_eq_abs,abs_div,abs_of_pos hFrequency,abs_pow]
  apply add_le_add_left
  apply mul_le_mul_of_nonneg_left _ (div_nonneg (abs_nonneg _) hFrequency.le)
  refine (norm_add_le _ _).trans ((add_le_add_left (norm_add_le _ _) _).trans_eq ?_)
  simp only [norm_rankOne,norm_smul,Real.norm_eq_abs]
  ring

/-- Multiplication by the background sound speed cancels its reciprocal
in the leading acoustic profile. The other terms use the same actual
sound-speed perturbation and retain their operator norm estimates. -/
theorem exists_enthalpyHessian_split_of_packet {c d : Space → ℝ} {x : Space}
    (hc : ContDiff ℝ ∞ c) (hd : ContDiff ℝ ∞ d) (hc₀ : c x ≠ 0)
    (m : Space) (strength s : ℝ) :
    let H (f : Space → ℝ) := fderiv ℝ (gradient f) x
    let P (f : Space → ℝ) (y : Space) := (1-f y^2)/2
    let Q := (2*strength*s/(c x*‖m‖^2)) • rankOne ℝ m m
    ∃ E : Space →L[ℝ] Space,
      H (P (c+d))-H (P c) = leadingPacketEnthalpyHessian m strength s+E ∧
      ‖E‖ ≤ |c x| * ‖H d-Q‖+|d x| * ‖H (c+d)‖+
        ‖gradient d x‖*‖gradient c x‖+‖gradient c x+gradient d x‖*‖gradient d x‖ := by
  intro H P Q
  have hc' := hc.differentiable (by simp)
  have hd' := hd.differentiable (by simp)
  let E := -c x • (H d-Q) - d x • H (c+d) -
    rankOne ℝ (gradient d x) (gradient c x) - rankOne ℝ (gradient c x+gradient d x) (gradient d x)
  have hQ : -c x • Q = leadingPacketEnthalpyHessian m strength s := by
    rw [leadingPacketEnthalpyHessian_eq]
    change -c x • ((2*strength*s/(c x*‖m‖^2)) • rankOne ℝ m m) = _
    rw [smul_smul]
    congr 1
    by_cases hm : m = 0
    · simp [hm]
    · field_simp [hc₀,norm_ne_zero_iff.mpr hm] <;> ring
  refine ⟨E,?_,?_⟩
  · have h : H (P (c+d))-H (P c) =
        -c x • H d-d x • H (c+d)-rankOne ℝ (gradient d x) (gradient c x)-
          rankOne ℝ (gradient c x+gradient d x) (gradient d x) := by
      simpa only [H,P,Pi.add_apply,gradient_add_of_differentiable hc' hd'] using
        enthalpy_hessian_perturbation hc' hd'
          ((smooth_gradient hc).differentiable (by simp) x)
          ((smooth_gradient hd).differentiable (by simp) x)
    rw [h,← hQ]
    simp only [E,smul_sub]
    abel
  · let A := -c x • (H d-Q)
    let B := d x • H (c+d)
    let C := rankOne ℝ (gradient d x) (gradient c x)
    let D := rankOne ℝ (gradient c x+gradient d x) (gradient d x)
    change ‖A-B-C-D‖ ≤ _
    calc
      _ ≤ ‖A-B-C‖+‖D‖ := norm_sub_le _ _
      _ ≤ ‖A-B‖+‖C‖+‖D‖ := add_le_add_left (norm_sub_le _ _) _
      _ ≤ ‖A‖+‖B‖+‖C‖+‖D‖ :=
        add_le_add_left (add_le_add_left (norm_sub_le _ _) _) _
      _ = _ := by simp only [A,B,C,D,norm_rankOne,norm_smul,Real.norm_eq_abs,abs_neg]

set_option maxHeartbeats 5300000 in
theorem exists_enthalpyHessian_split_of_phase_profile {frequency : ℝ} (hFrequency : 0 < frequency)
    {c b φ r : Space → ℝ} {g : ℝ → ℝ} {x : Space} (hc : ContDiff ℝ ∞ c)
    (hb : ContDiff ℝ ∞ b) (hφ : ContDiff ℝ ∞ φ) (hr : ContDiff ℝ ∞ r) (hg : ContDiff ℝ ∞ g)
    (hc₀ : c x ≠ 0) (strength s : ℝ)
    (hLead : b x*scalarPhaseEval frequency φ (deriv (deriv g)) x =
      2*strength*s/(c x*‖gradient φ x‖^2)) :
    let d := (fun y => (frequency^2)⁻¹*(b y*scalarPhaseEval frequency φ g y))+r
    let H (f : Space → ℝ) := fderiv ℝ (gradient f) x
    let P (f : Space → ℝ) (y : Space) := (1-f y^2)/2
    ∃ E : Space →L[ℝ] Space,
      H (P (c+d))-H (P c) = leadingPacketEnthalpyHessian (gradient φ x) strength s+E ∧
      ‖E‖ ≤ |c x| * (‖secondSoundProfileHessianRemainder frequency b φ g x‖+‖H r‖)+
        |d x| * ‖H (c+d)‖+‖gradient d x‖*‖gradient c x‖+
        ‖gradient c x+gradient d x‖*‖gradient d x‖ := by
  intro d H P
  let f (y : Space) := (frequency^2)⁻¹*(b y*scalarPhaseEval frequency φ g y)
  have hf : ContDiff ℝ ∞ f := contDiff_const.mul (hb.mul (phaseEval_smooth frequency hφ hg))
  have hd : ContDiff ℝ ∞ d := hf.add hr
  have hD : H d = H f+H r := by
    change fderiv ℝ (gradient (f+r)) x = _
    rw [gradient_add_of_differentiable (hf.differentiable (by simp)) (hr.differentiable (by simp)),
      fderiv_add ((smooth_gradient hf).differentiable (by simp) x)
        ((smooth_gradient hr).differentiable (by simp) x)]
  let m := gradient φ x
  let Q := (2*strength*s/(c x*‖m‖^2)) • rankOne ℝ m m
  let W := secondSoundProfileHessianRemainder frequency b φ g x
  have hF : H f = Q+W := by
    have h := second_sound_profile_hessian_operator hFrequency.ne' hb hφ hg x
    rw [hLead] at h
    exact h
  have hQ : H d-Q = W+H r := by rw [hD,hF]; abel
  obtain ⟨E,hE,hBound⟩ := exists_enthalpyHessian_split_of_packet hc hd hc₀ m strength s
  refine ⟨E,hE,hBound.trans ?_⟩
  change |c x| * ‖H d-Q‖+_+_+_ ≤ _
  rw [hQ]
  gcongr <;> exact norm_add_le _ _

end ChaplyginBlowup.Acoustic
