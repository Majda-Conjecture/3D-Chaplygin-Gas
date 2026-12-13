import ChaplyginBlowup.SeedPreparedCenterFrame
import ChaplyginBlowup.OuterSelectedSeedInputsAtMach
import ChaplyginBlowup.OuterSeedFirstRaySchedule

/-! The center decomposition on the first outer window uses the old
frame of the same parent and the center remainder of the exact seed. -/

noncomputable section

open Set ContinuousLinearMap InnerProductSpace
open EulerPacketNormalizedPrimary EulerPacketMovingFrame
open scoped ContDiff RealInnerProductSpace

namespace ChaplyginBlowup.Seed

open Acoustic

/-- The center transport and rank-one decomposition needed by the first
outer ray comparison. -/
abbrev SeedFirstCenterFrameLaw (S Emax : ℝ) (M B E : ℝ → Space →L[ℝ] Space)
    (p q : ℝ → Space) (h : ℝ → ℝ) : Prop :=
  ∀ s ∈ Icc (0:ℝ) S, ‖p s‖ = 1 ∧ ‖q s‖ = 1 ∧ ⟪p s,q s⟫ = 0 ∧ 0 < h s ∧
    HasDerivWithinAt p (rayRate (B s) (p s)) (Icc 0 S) s ∧
    HasDerivWithinAt q (velocityRate (B s) (p s) (q s)) (Icc 0 S) s ∧
    HasDerivWithinAt h ((-⟪p s,B s (p s)⟫-⟪q s,B s (q s)⟫)*h s) (Icc 0 S) s ∧
    M s = B s+h s • rankOne ℝ (q s) (p s)+E s ∧ ‖E s‖ ≤ Emax

set_option maxHeartbeats 11000000 in
/-- The actual first center shear, prepared frame and small remainder
on the scheduled slow-time window of the same exact seed. -/
theorem SeedMachCenterRemainderBound.frame_on_first_window
    {X μ L Cgeom G Kcap : ℝ} {d N b qProfile : ℕ}
    {U : SpaceTime → SoundState} {f : Flow} {baseCap : Option ℝ}
    (data : SeedMachCenterRemainderBound X (6*X^(-(498:ℝ))) μ (X^L)
      ((X^L)^(-(1/4:ℝ))) N b qProfile U f (baseCap := baseCap))
    (window : FirstSeedRaySchedule X Cgeom G Kcap d) (hμ : 0 < μ) (hN : 2 ≤ N) :
    let z := X^(1/4:ℝ)
    let S := outerSlowWidth z 0+6*outerSlowWidth z 1
    let I := Icc (0:ℝ) S
    let M (s : ℝ) := μ⁻¹ • fderiv ℝ (f.v (s/μ)) 0
    ∃ (B E : ℝ → Space →L[ℝ] Space) (p q : ℝ → Space) (h : ℝ → ℝ),
      B 0 = baseMatrix X ∧ p 0 = axis 0 ∧ q 0 = axis 1 ∧ h 0 = X^1000 ∧
      ⟪p 0,B 0 (q 0)⟫ = 1 ∧
      ⟪EulerPacketCrossProduct.cross (p 0) (q 0),B 0 (q 0)⟫ = (X^2)⁻¹ ∧
      ContinuousOn B I ∧ ContDiffOn ℝ 1 E I ∧
      let laws := SeedFirstCenterFrameLaw S ((X^L)^(-(1/4:ℝ))) M B E p q h
      match baseCap with
      | none => laws
      | some Gbase =>
        (∃ B₁ : ℝ → Space →L[ℝ] Space, ∀ s ∈ I,
          HasDerivWithinAt B (B₁ s) I s ∧ ‖B s‖ ≤ Gbase ∧ ‖B₁ s‖ ≤ Gbase^2) ∧ laws := by
  intro z S I M
  let τ := 6*X^(-(498:ℝ))
  let J := Icc (0:ℝ) τ
  have X16 := window.1
  have hX : 2 ≤ X := (by norm_num : (2:ℝ) ≤ 16).trans X16
  have hXp := zero_lt_two.trans_le hX
  have hτ : 0 < τ := by dsimp only [τ]; positivity
  have hEnd : S ≤ τ :=
    ((div_lt_div_iff_of_pos_right hμ).mp (window.physical_window hμ).2).le
  have sub : I ⊆ J := Icc_subset_Icc_right hEnd
  rcases data with ⟨speed,A,Q,At,Qt,Bn,Rn,P,r,H,Ht,w,φ,m,a,P₂,V,K,hist,_,_,smooth,bound⟩
  let B (s : ℝ) := μ⁻¹ • fderiv ℝ (w.v (s/μ)) (0:Space)
  let n (s : ℝ) := m (s/μ,0)
  let v (s : ℝ) := a (s/μ,0)
  let p (s : ℝ) := unit (n s)
  let q (s : ℝ) := unit (v s)
  let c := μ⁻¹*(angularWidth X)⁻¹
  let h := primaryShear c n v
  let E (s : ℝ) := M s-(B s+c • (innerSL ℝ (n s)).smulRight (v s))
  have frame := hist.center_frame_slow_time hX hτ hμ hN
  rcases frame with ⟨hB₀,hp₀,hq₀,hh₀,coupling,tilt,hBc,rates⟩
  have error (s : ℝ) (hs : s ∈ J) : ‖E s‖ ≤ (X^L)^(-(1/4:ℝ)) := by
    cases baseCap with
    | none => exact (bound s hs).1
    | some Gbase => exact (bound.1 s hs).1
  have law : SeedFirstCenterFrameLaw S ((X^L)^(-(1/4:ℝ))) M B E p q h := by
    intro s hs
    have ht := sub hs
    rcases rates s ht with ⟨hp,hq,orth,pos,dp,dq,dh,rank⟩
    refine ⟨hp,hq,orth,pos,dp.mono sub,dq.mono sub,dh.mono sub,?_,error s ht⟩
    change M s = B s+h s • rankOne ℝ (q s) (p s)+(M s-(B s+c • (innerSL ℝ (n s)).smulRight (v s)))
    rw [rank]
    abel
  refine ⟨B,E,p,q,h,hB₀,hp₀,hq₀,hh₀,coupling,tilt,hBc.mono sub,smooth.mono sub,?_⟩
  cases baseCap with
  | none => exact law
  | some Gbase =>
    have base := bound.2
    change SeedBaseCenterGradientBound τ μ Gbase w at base
    rcases base with ⟨B₁,hB⟩
    refine ⟨⟨B₁,?_⟩,law⟩
    intro s hs
    have rate := hB s (sub hs)
    exact ⟨rate.1.mono sub,rate.2⟩

end ChaplyginBlowup.Seed
