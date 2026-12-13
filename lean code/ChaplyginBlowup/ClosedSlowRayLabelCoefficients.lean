import ChaplyginBlowup.ClosedPhysicalLowSpatialJets
import ChaplyginBlowup.ExactPacketSlowParticleGradient
import Mathlib.Analysis.Calculus.MeanValue

/-! The closed-time label comparison uses the same four deformation
and pressure coefficients as the actual transverse action. -/

noncomputable section
open Set ContinuousLinearMap InnerProductSpace
open scoped ContDiff
namespace ChaplyginBlowup.Seed
open Acoustic

/-- One cap for the coefficients of the slow transverse action and
their differences at fixed time between any two material labels. -/
def SlowRayLabelCoefficientBounds (μ T B : ℝ) (f : Flow)
    (Φ : ℝ → Space ≃ₜ Space) : Prop :=
  let X := slowParticleMap μ Φ
  ∀ τ ∈ Icc 0 (μ*T),
    let F (a : Space) := velocityJacobian X (τ,a)
    let G (a : Space) := inverseFlowJacobian X (τ,a)
    let M (a : Space) := slowParticleVelocityGradient μ f Φ (τ,a)
    let H (a : Space) := slowPressureSpatialHessian μ f (τ,Φ (τ/μ) a)
    (∀ a, ‖F a‖ ≤ B ∧ ‖G a‖ ≤ B ∧ ‖M a‖ ≤ B ∧ ‖M a*F a‖ ≤ B ∧ ‖H a‖ ≤ B) ∧
    ∀ a b, ‖F b-F a‖ ≤ B*‖b-a‖ ∧ ‖G b-G a‖ ≤ B*‖b-a‖ ∧
      ‖M b-M a‖ ≤ B*‖b-a‖ ∧ ‖M b*F b-M a*F a‖ ≤ B*‖b-a‖ ∧ ‖H b-H a‖ ≤ B*‖b-a‖

set_option maxHeartbeats 9000000 in
theorem closed_slow_ray_label_coefficients
    {μ T J : ℝ} (hμ : 0 < μ) (hJ : 0 ≤ J) {f : Flow} {Φ : ℝ → Space ≃ₜ Space}
    (smooth : ContDiffOn ℝ ∞ (fun w : SpaceTime => (f.v w.1 w.2,(f.ρ w.1 w.2)⁻¹))
      (Icc (0:ℝ) T ×ˢ (univ : Set Space)))
    (flow : ContDiffOn ℝ ∞ (fun w : SpaceTime => Φ w.1 w.2)
      (Icc (0:ℝ) T ×ˢ (univ : Set Space)))
    (unit : ∀ (t : Icc (0:ℝ) T) a,
      IsUnit (velocityJacobian (fun w : SpaceTime => Φ w.1 w.2) (t,a)))
    (cap : ∀ (t : Icc (0:ℝ) T) m, m ≤ 3 → ∀ a,
      ‖iteratedFDeriv ℝ m (fun x => flowSoundField f (t,x)) a‖ ≤ J ∧
      ‖iteratedFDeriv ℝ m (fun x => velocityJacobian (fun w : SpaceTime => Φ w.1 w.2) (t,x)-1) a‖ ≤ J ∧
      ‖iteratedFDeriv ℝ m (fun x => inverseFlowJacobian (fun w : SpaceTime => Φ w.1 w.2) (t,x)-1) a‖ ≤ J) :
    SlowRayLabelCoefficientBounds μ T (4*(1+μ⁻¹)^2*(1+J)^3) f Φ := by
  unfold SlowRayLabelCoefficientBounds
  intro X τ hτ F G M H
  let t : Icc (0:ℝ) T := ⟨τ/μ,div_nonneg hτ.1 hμ.le,
    (div_le_iff₀ hμ).mpr (hτ.2.trans_eq (mul_comm μ T))⟩
  let P : Space → Space := Φ t
  let v := f.v t
  let c (y : Space) := (f.ρ t y)⁻¹
  let V := fderiv ℝ v
  let p (y : Space) := (1-(c y)^2)/(2*μ^2)
  let K := fderiv ℝ (gradient p)
  let D := 1+μ⁻¹
  let A := 1+J
  let B := 4*D^2*A^3
  have iμ : 0 ≤ μ⁻¹ := inv_nonneg.mpr hμ.le
  have hD : 1 ≤ D := le_add_of_nonneg_right iμ
  have hiD : μ⁻¹ ≤ D := le_add_of_nonneg_left zero_le_one
  have hA : 1 ≤ A := le_add_of_nonneg_right hJ
  have hJA : J ≤ A := le_add_of_nonneg_left zero_le_one
  have hD₀ : 0 ≤ D := zero_le_one.trans hD
  have hA₀ : 0 ≤ A := zero_le_one.trans hA
  have hD₂ : D ≤ D^2 := by nlinarith only [mul_nonneg hD₀ (sub_nonneg.mpr hD)]
  have hA₂ : A ≤ A^2 := by nlinarith only [mul_nonneg hA₀ (sub_nonneg.mpr hA)]
  have hA₃ : A^2 ≤ A^3 := by nlinarith only [mul_nonneg (sq_nonneg A) (sub_nonneg.mpr hA)]
  have hB₂ : D*A^2 ≤ B := by
    dsimp only [B]
    calc
      _ ≤ D^2*A^3 := mul_le_mul hD₂ hA₃ (sq_nonneg A) (sq_nonneg D)
      _ = 1*(D^2*A^3) := by ring
      _ ≤ 4*(D^2*A^3) := mul_le_mul_of_nonneg_right (by norm_num) (by positivity)
      _ = _ := by ring
  have hB₁ : D*A ≤ B := (mul_le_mul_of_nonneg_left hA₂ hD₀).trans hB₂
  have hB₃ : 2*D^2*A^2 ≤ B := by
    dsimp only [B]
    exact mul_le_mul (mul_le_mul_of_nonneg_right (by norm_num) (sq_nonneg D)) hA₃ (sq_nonneg A) (by positivity)
  have hB₄ : 2*D*A^3 ≤ B := by
    dsimp only [B]
    apply mul_le_mul_of_nonneg_right _ (by positivity)
    exact (mul_le_mul_of_nonneg_left hD₂ zero_le_two).trans
      (mul_le_mul_of_nonneg_right (by norm_num) (sq_nonneg D))
  have hDA : A ≤ D*A := by simpa only [one_mul] using mul_le_mul_of_nonneg_right hD hA₀
  have hAB : A ≤ B := hDA.trans hB₁
  have hP : ContDiff ℝ ∞ P := contDiffOn_univ.mp
    (flow.comp (contDiff_const.prodMk contDiff_id).contDiffOn (fun x _ => ⟨t.property,mem_univ x⟩))
  obtain ⟨hv,hc,state⟩ := closed_physical_low_spatial_jets smooth t (fun n hn x => (cap t n hn x).1)
  have hV : ContDiff ℝ ∞ V := hv.fderiv_right (by simp)
  have hp : ContDiff ℝ ∞ p := (contDiff_const.sub (hc.pow 2)).div_const _
  have hgrad : ContDiff ℝ ∞ (gradient p) :=
    (toDual ℝ Space).symm.toContinuousLinearEquiv.contDiff.comp (hp.fderiv_right (by simp))
  have hK : ContDiff ℝ ∞ K := hgrad.fderiv_right (by simp)
  have hF : ContDiff ℝ ∞ F := hP.fderiv_right (by simp)
  have hG (a : Space) : DifferentiableAt ℝ G a :=
    (differentiableAt_inverse (𝕜 := ℝ) (unit t a)).comp a (hF.differentiable (by simp) a)
  have norms (a : Space) : ‖F a‖ ≤ A ∧ ‖G a‖ ≤ A := by
    obtain ⟨_,f,g⟩ := cap t 0 (by decide) a
    rw [norm_iteratedFDeriv_zero] at f g
    have add_one_bound (S : Space →L[ℝ] Space) (h : ‖S-1‖ ≤ J) : ‖S‖ ≤ A := calc
      _ = ‖S-1+1‖ := by rw [sub_add_cancel]
      _ ≤ ‖S-1‖+‖(1 : Space →L[ℝ] Space)‖ := norm_add_le _ _
      _ ≤ A := by
        have hOne : ‖(1 : Space →L[ℝ] Space)‖ ≤ 1 := norm_id_le
        simpa only [A,add_comm] using add_le_add h hOne
    exact ⟨add_one_bound (F a) f,add_one_bound (G a) g⟩
  have derivs (a : Space) : ‖fderiv ℝ F a‖ ≤ A ∧ ‖fderiv ℝ G a‖ ≤ A := by
    obtain ⟨_,f,g⟩ := cap t 1 (by decide) a
    rw [norm_iteratedFDeriv_one,fderiv_sub_const] at f g
    exact ⟨f.trans hJA,g.trans hJA⟩
  have hM (a : Space) : M a = μ⁻¹ • V (P a) := slowParticleVelocityGradient_eq_scaled μ f Φ τ a
  have hH (a : Space) : H a = K (P a) := rfl
  have mNorm (a : Space) : ‖M a‖ ≤ D*A := by
    have v₁ := (state 1 (by decide) (P a)).1
    rw [norm_iteratedFDeriv_one] at v₁
    rw [hM,norm_smul,Real.norm_of_nonneg iμ]
    exact mul_le_mul hiD (v₁.trans hJA) (norm_nonneg _) hD₀
  have kNorm (a : Space) : ‖H a‖ ≤ 2*D^2*A^2 := by
    rw [hH]
    have h := norm_hessian_of_slow_enthalpy (μ := μ) c hc hA₀ hμ (P a)
      (fun m hm => (state m (hm.trans (by decide)) (P a)).2)
    refine h.trans ?_
    rw [← inv_pow]
    exact mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left
      (pow_le_pow_left₀ iμ hiD 2) zero_le_two) (sq_nonneg A)
  have MVT {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E]
      {g : Space → E} {L : ℝ} (hd : ∀ a, DifferentiableAt ℝ g a)
      (hl : ∀ a, ‖fderiv ℝ g a‖ ≤ L) (a b : Space) : ‖g b-g a‖ ≤ L*‖b-a‖ :=
    (convex_univ : Convex ℝ (univ : Set Space)).norm_image_sub_le_of_norm_fderiv_le
      (fun a _ => hd a) (fun a _ => hl a) (mem_univ a) (mem_univ b)
  refine ⟨fun a => ⟨(norms a).1.trans hAB,(norms a).2.trans hAB,(mNorm a).trans hB₁,?_,(kNorm a).trans hB₃⟩,?_⟩
  · exact (norm_mul_le _ _).trans ((mul_le_mul (mNorm a) (norms a).1 (norm_nonneg _) (by positivity)).trans
      (by rw [mul_assoc,← pow_two]; exact hB₂))
  intro a b
  have pDiff : ‖P b-P a‖ ≤ A*‖b-a‖ :=
    MVT (fun a => hP.differentiable (by simp) a) (fun a => show ‖fderiv ℝ P a‖ ≤ A from (norms a).1) a b
  have fDiff : ‖F b-F a‖ ≤ A*‖b-a‖ :=
    MVT (fun a => hF.differentiable (by simp) a) (fun a => (derivs a).1) a b
  have gDiff : ‖G b-G a‖ ≤ A*‖b-a‖ := MVT hG (fun a => (derivs a).2) a b
  have vDiff := MVT (g := V) (fun a => hV.differentiable (by simp) a) (L := A) (fun a => by
    rw [← norm_iteratedFDeriv_one,norm_iteratedFDeriv_fderiv]
    exact ((state 2 (by decide) a).1).trans hJA) (P a) (P b)
  have kDiff := MVT (g := K) (fun a => hK.differentiable (by simp) a) (L := 4*D^2*A^2) (fun a => by
    have h := norm_third_derivative_of_slow_enthalpy (μ := μ) c hc hA₀ hμ a (fun m hm => (state m hm a).2)
    refine h.trans ?_
    rw [← inv_pow]
    exact mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left
      (pow_le_pow_left₀ iμ hiD 2) (by norm_num)) (sq_nonneg A)) (P a) (P b)
  have mDiff : ‖M b-M a‖ ≤ (D*A^2)*‖b-a‖ := calc
    _ = μ⁻¹*‖V (P b)-V (P a)‖ := by
      rw [hM b,hM a,← smul_sub μ⁻¹ (V (P b)) (V (P a)),norm_smul,Real.norm_of_nonneg iμ]
    _ ≤ D*(A*(A*‖b-a‖)) := mul_le_mul hiD
      (vDiff.trans (mul_le_mul_of_nonneg_left pDiff hA₀)) (norm_nonneg _) hD₀
    _ = _ := by ring
  have fmdiff : M b*F b-M a*F a = (M b-M a)*F b+M a*(F b-F a) := by
    rw [sub_mul,mul_sub]
    abel
  refine ⟨fDiff.trans (mul_le_mul_of_nonneg_right hAB (norm_nonneg _)),
    gDiff.trans (mul_le_mul_of_nonneg_right hAB (norm_nonneg _)),
    mDiff.trans (mul_le_mul_of_nonneg_right hB₂ (norm_nonneg _)),?_,?_⟩
  · rw [fmdiff]
    calc
      _ ≤ ‖M b-M a‖*‖F b‖+‖M a‖*‖F b-F a‖ :=
        (norm_add_le _ _).trans (add_le_add (norm_mul_le _ _) (norm_mul_le _ _))
      _ ≤ ((D*A^2)*‖b-a‖)*A+(D*A)*(A*‖b-a‖) :=
        add_le_add (mul_le_mul mDiff (norms b).1 (norm_nonneg _) (by positivity))
          (mul_le_mul (mNorm a) fDiff (norm_nonneg _) (by positivity))
      _ ≤ B*‖b-a‖ := by
        have hPow : D*A^2 ≤ D*A^3 := mul_le_mul_of_nonneg_left hA₃ hD₀
        have ht := mul_le_mul_of_nonneg_right hPow (norm_nonneg (b-a))
        have hpart := mul_le_mul_of_nonneg_right hB₄ (norm_nonneg (b-a))
        nlinarith only [ht,hpart]
  · rw [hH,hH]
    exact (kDiff.trans (mul_le_mul_of_nonneg_left pDiff (by positivity))).trans_eq (by ring)

end ChaplyginBlowup.Seed
