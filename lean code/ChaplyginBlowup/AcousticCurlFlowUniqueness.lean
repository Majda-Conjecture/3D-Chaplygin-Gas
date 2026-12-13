import ChaplyginBlowup.AcousticCurlTransport
import ChaplyginBlowup.LagrangianFlowBounds
import Mathlib.Analysis.Calculus.MeanValue

/-! The transported acoustic curl vanishes along the same particle path
when its initial value is zero and its flow Jacobian is invertible. -/

noncomputable section

open Set ContinuousLinearMap
open scoped ContDiff

namespace ChaplyginBlowup.Acoustic

theorem acousticCurl_along_flow_eq_zero {T : ℝ} (hT : 0 < T)
    (F C M : ℝ → (Space →L[ℝ] Space))
    (hFcontinuous : ContinuousOn F (Icc 0 T)) (hCcontinuous : ContinuousOn C (Icc 0 T))
    (hF : ∀ t ∈ Ioo 0 T, HasDerivAt F (M t*F t) t)
    (hC : ∀ t ∈ Ioo 0 T, HasDerivAt C (-((M t).adjoint*C t+C t*M t)) t)
    (hInv : ∀ t ∈ Icc 0 T, IsUnit (F t)) (hC₀ : C 0 = 0) :
    ∀ t ∈ Icc 0 T, C t = 0 := by
  intro t ht
  let B (s : ℝ) := (F s).adjoint*C s*F s
  have hBcontinuous : ContinuousOn B (Icc 0 T) :=
    (((ContinuousLinearMap.adjoint (E := Space) (F := Space) (𝕜 := ℝ)).continuous.comp_continuousOn
      hFcontinuous).mul hCcontinuous).mul hFcontinuous
  have hDer (s : ℝ) (hs : s ∈ Ioo 0 T) : HasDerivWithinAt B 0 (Ioo 0 T) s :=
    hasDerivWithinAt_acousticCurl_pullback_zero (M s) (hF s hs).hasDerivWithinAt (hC s hs).hasDerivWithinAt
  let t₀ := T/2
  have ht₀ : t₀ ∈ Ioo 0 T := ⟨by dsimp [t₀]; linarith,by dsimp [t₀]; linarith⟩
  have hConst : EqOn B (fun _ => B t₀) (Ioo 0 T) := by
    intro s hs
    have hNorm := (convex_Ioo (0:ℝ) T).norm_image_sub_le_of_norm_hasDerivWithin_le (C := 0)
      hDer (fun _ _ => by simp only [norm_zero,le_refl]) ht₀ hs
    rw [zero_mul] at hNorm
    exact sub_eq_zero.mp (norm_eq_zero.mp (le_antisymm hNorm (norm_nonneg _)))
  have hClosed : EqOn B (fun _ => B t₀) (Icc 0 T) :=
    hConst.of_subset_closure hBcontinuous continuousOn_const Ioo_subset_Icc_self
      (by rw [closure_Ioo hT.ne])
  have hB₀ : B 0 = 0 := by simp only [B,hC₀,mul_zero,zero_mul]
  have hB : B t = 0 := (hClosed ht).trans
    ((hClosed (left_mem_Icc.mpr hT.le)).symm.trans hB₀)
  obtain ⟨u,hu⟩ := hInv t ht
  change star (F t)*C t*F t = 0 at hB
  rw [← hu] at hB
  let V : Space →L[ℝ] Space := ((u⁻¹ : (Space →L[ℝ] Space)ˣ) : Space →L[ℝ] Space)
  have hR : (u : Space →L[ℝ] Space)*V = 1 := u.mul_inv
  have hL : star V*star (u : Space →L[ℝ] Space) = 1 := by
    rw [← star_mul,hR,star_one]
  calc
    C t = (star V*star (u : Space →L[ℝ] Space))*C t*((u : Space →L[ℝ] Space)*V) := by
      rw [hL,hR,one_mul,mul_one]
    _ = star V*(star (u : Space →L[ℝ] Space)*C t*(u : Space →L[ℝ] Space))*V := by
      simp only [mul_assoc]
    _ = 0 := by rw [hB,mul_zero,zero_mul]

/-- Apply the curl transport to the actual physical flow and recover the
zero curl on the closed slab using the same flow's surjectivity. -/
theorem acousticCurl_eq_zero_of_materialEquation_on_slab {T : ℝ} (hT : 0 < T)
    {X v : SpaceTime → Space} {O V : Set SpaceTime} (hO : IsOpen O) (hV : IsOpen V)
    (hX : ContDiffOn ℝ ∞ X O) (hv : ContDiffOn ℝ ∞ v V)
    (hMap : MapsTo (flowLift X) O V)
    (hFlow : EqOn (directional (1,0) X) (v ∘ flowLift X) O)
    (hClosed : Icc (0:ℝ) T ×ˢ (univ : Set Space) ⊆ O)
    (hInv : ∀ z ∈ O, IsUnit (velocityJacobian X z))
    (hSurj : ∀ t ∈ Icc (0:ℝ) T, Function.Surjective (fun a => X (t,a)))
    (C : SpaceTime → Space →L[ℝ] Space)
    (hContinuous : ContinuousOn C (Icc (0:ℝ) T ×ˢ (univ : Set Space)))
    (hDifferentiable : ∀ y : SpaceTime, y.1 ∈ Ioo 0 T → DifferentiableAt ℝ C y)
    (hEquation : ∀ y : SpaceTime, y.1 ∈ Ioo 0 T →
      materialDerivative v C y = -((velocityJacobian v y).adjoint*C y+C y*velocityJacobian v y))
    (hInitial : ∀ x, C (0,x) = 0) :
    ∀ t ∈ Icc (0:ℝ) T, ∀ x, C (t,x) = 0 := by
  intro t ht x
  obtain ⟨a,ha⟩ := hSurj t ht x
  let F (s : ℝ) := velocityJacobian X (s,a)
  let Q (s : ℝ) := C (flowLift X (s,a))
  let M (s : ℝ) := velocityJacobian v (flowLift X (s,a))
  have hIn (s : ℝ) (hs : s ∈ Icc (0:ℝ) T) : (s,a) ∈ O := hClosed ⟨hs,mem_univ a⟩
  have hFc : ContinuousOn F (Icc (0:ℝ) T) :=
    (velocityJacobian_contDiffOn hO hX).continuousOn.comp
      (continuous_id.prodMk continuous_const).continuousOn hIn
  have hLift : ContinuousOn (fun s => flowLift X (s,a)) (Icc (0:ℝ) T) :=
    (contDiff_fst.contDiffOn.prodMk hX).continuousOn.comp
      (continuous_id.prodMk continuous_const).continuousOn hIn
  have hQc : ContinuousOn Q (Icc (0:ℝ) T) := hContinuous.comp hLift
    (fun s hs => ⟨hs,mem_univ (X (s,a))⟩)
  have hFder (s : ℝ) (hs : s ∈ Ioo (0:ℝ) T) : HasDerivAt F (M s*F s) s :=
    flowJacobian_hasDerivAt hO hV hX hv hMap hFlow (hIn s (Ioo_subset_Icc_self hs))
  have hQder (s : ℝ) (hs : s ∈ Ioo (0:ℝ) T) : HasDerivAt Q (-((M s).adjoint*Q s+Q s*M s)) s := by
    have hz := hIn s (Ioo_subset_Icc_self hs)
    have hx := (hX.contDiffAt (hO.mem_nhds hz)).differentiableAt (by simp)
    have hC := hDifferentiable (flowLift X (s,a)) hs
    have h := hasDerivAt_timeSlice (z := (s,a))
      (hC.comp (s,a) (flowLift_hasFDerivAt hx).differentiableAt)
    rw [directional_flowLift_time hx hC (hFlow hz),hEquation (flowLift X (s,a)) hs] at h
    exact h
  have hQ := acousticCurl_along_flow_eq_zero hT F Q M hFc hQc hFder hQder
    (fun s hs => hInv _ (hIn s hs)) (hInitial (X (0,a))) t ht
  change C (t,X (t,a)) = 0 at hQ
  simpa only [ha] using hQ

end ChaplyginBlowup.Acoustic
