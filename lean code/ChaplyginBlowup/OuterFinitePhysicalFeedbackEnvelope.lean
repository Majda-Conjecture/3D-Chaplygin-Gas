import ChaplyginBlowup.OuterFiniteRadialPhysicalBounds

/-! The original five radial coefficients give the combined feedback
majorant on the whole spatial slice using only local C² regularity. -/
noncomputable section
open Set Filter MeasureTheory
open scoped ContDiff ENNReal RealInnerProductSpace
namespace ChaplyginBlowup.Acoustic

theorem exists_finite_background_feedback_envelope {T ε : ℝ} (hT : 0 < T)
    {V : Set SpaceTime} (hV : IsOpen V) (slab : Icc (0:ℝ) T ×ˢ (univ : Set Space) ⊆ V)
    {cₚ : SpaceTime → ℝ} {vₚ : SpaceTime → Space} (hc : ContDiffOn ℝ 2 cₚ V) (hv : ContDiffOn ℝ 2 vₚ V)
    (cpos : ∀ z ∈ V, 0 < cₚ z)
    {B : ℝ → ℝ} (hBm : Measurable B) (hMono : AntitoneOn B (Ioi 0)) (hB : ∀ r ∈ Ioi 0, 0 ≤ B r)
    (hRad : ∀ t ∈ Ioo 0 T, ∀ x : Space, 0 < ‖x‖ →
          |timePartial cₚ (t,x)| ≤ B ‖x‖ ∧ ‖fderiv ℝ vₚ (t,x) (1,0)‖ ≤ B ‖x‖ ∧
          ‖fderiv ℝ (fun y => cₚ (t,y)) x‖ ≤ B ‖x‖ ∧ ‖velocityJacobian vₚ (t,x)‖ ≤ B ‖x‖ ∧
          |relativeMassResidual (fun z => (cₚ z)⁻¹) vₚ (t,x)| ≤ B ‖x‖) :
    let r := volume.restrict (Ioi (0:ℝ))
    eLpNorm B 1 r+(ENNReal.ofReal T)^(3/4:ℝ)*eLpNorm B 4 r ≤ ENNReal.ofReal (ε/3) →
    ∃ (A : ℝ → ℝ) (M : ℝ), 0 ≤ M ∧ Measurable A ∧ AntitoneOn A (Ioi 0) ∧ (∀ x, 0 ≤ A x) ∧ (∀ x, A x ≤ M) ∧
      (∀ t ∈ Ioo 0 T, ∀ x, |timePartial cₚ (t,x)| ≤ A ‖x‖ ∧ ‖fderiv ℝ vₚ (t,x) (1,0)‖ ≤ A ‖x‖) ∧
      (∀ t ∈ Ioo 0 T, ∀ x, ‖fderiv ℝ (fun y => cₚ (t,y)) x‖ ≤ A ‖x‖ ∧ ‖velocityJacobian vₚ (t,x)‖ ≤ A ‖x‖) ∧
      (∀ t ∈ Ioo 0 T, ∀ x, 2*‖velocityJacobian vₚ (t,x)‖+|relativeMassResidual (fun z => (cₚ z)⁻¹) vₚ (t,x)| ≤ A ‖x‖) ∧
      eLpNorm A 1 r+(ENNReal.ofReal T)^(3/4:ℝ)*eLpNorm A 4 r ≤ ENNReal.ofReal ε ∧
      T*(eLpNorm A 4 r).toReal^(4/3:ℝ) ≤ (3:ℝ)^(4/3:ℝ)*(T*(eLpNorm B 4 r).toReal^(4/3:ℝ)) := by
  intro r hn
  have finite := ne_top_of_le_ne_top ENNReal.ofReal_ne_top
    ((le_add_of_nonneg_right (by positivity)).trans hn)
  obtain ⟨cap,M,_,_,pos,maxBound,_,phys⟩ :=
    exists_bounded_radial_envelope_of_joint_background hT hV slab hc hv cpos hBm hMono hB finite hRad
  have hM : 0 ≤ 3*M := mul_nonneg (by norm_num) ((pos 0).trans (maxBound 0))
  have hCap (t : ℝ) (ht : t ∈ Ioo 0 T) (x : Space) :
      |timePartial cₚ (t,x)| ≤ 3*M ∧ ‖directional (1,0) vₚ (t,x)‖ ≤ 3*M ∧
      ‖fderiv ℝ (fun y => cₚ (t,y)) x‖ ≤ 3*M ∧ ‖velocityJacobian vₚ (t,x)‖ ≤ 3*M ∧
      2*‖velocityJacobian vₚ (t,x)‖+|relativeMassResidual (fun z => (cₚ z)⁻¹) vₚ (t,x)| ≤ 3*M := by
    obtain ⟨h₁,h₂,h₃,h₄,h₅⟩ := phys t ht x
    have bound := maxBound ‖x‖
    have bigger : cap ‖x‖ ≤ 3*M := by linarith only [bound,hM]
    exact ⟨h₁.trans bigger,h₂.trans bigger,h₃.trans bigger,h₄.trans bigger,by linarith only [h₄,h₅,bound]⟩
  obtain ⟨A,hAm,hMonoA,hA,hAM,hLift,hnA,hMomA⟩ := exists_scaled_bounded_radial_envelope hT hM hBm hMono hB hn
  have triple {x y : ℝ} (hx : 0 < x) (hy : y ≤ B x) : y ≤ 3*B x := by linarith only [hy,hB x hx]
  have hDt (t : ℝ) (ht : t ∈ Ioo 0 T) (x : Space) :=
    And.intro (hLift _ _ (hCap t ht x).1 (fun hx => triple hx (hRad t ht x hx).1))
      (hLift _ _ (hCap t ht x).2.1 (fun hx => triple hx (hRad t ht x hx).2.1))
  have hDx (t : ℝ) (ht : t ∈ Ioo 0 T) (x : Space) :=
    And.intro (hLift _ _ (hCap t ht x).2.2.1 (fun hx => triple hx (hRad t ht x hx).2.2.1))
      (hLift _ _ (hCap t ht x).2.2.2.1 (fun hx => triple hx (hRad t ht x hx).2.2.2.1))
  have hGA (t : ℝ) (ht : t ∈ Ioo 0 T) (x : Space) := hLift _ _ (hCap t ht x).2.2.2.2
    (fun hx => by
      obtain ⟨_,_,_,hj,hg⟩ := hRad t ht x hx
      linarith only [hj,hg])
  exact ⟨A,3*M,hM,hAm,hMonoA,hA,hAM,hDt,hDx,hGA,hnA,hMomA⟩

end ChaplyginBlowup.Acoustic
