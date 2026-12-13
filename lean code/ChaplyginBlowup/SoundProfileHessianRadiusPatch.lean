import ChaplyginBlowup.SoundProfileOutsideEnthalpyCurvature
import ChaplyginBlowup.PacketCurvatureBound

/-! The physical Hessian remainder is the sum of an interior contribution
at inverse frequency and the radial tail of the actual mean at inverse
frequency squared. -/

noncomputable section

open Set ContinuousLinearMap InnerProductSpace
open scoped ContDiff RealInnerProductSpace

namespace ChaplyginBlowup.Acoustic

theorem leadingPacketEnthalpyHessian_of_smul_amplitude (m : Space) (J : Space →L[ℝ] Space)
    (u : Space) (strength slope : ℝ) :
    leadingPacketEnthalpyHessian m 1 (⟪m,J (strength • u)⟫_ℝ*slope) =
      leadingPacketEnthalpyHessian m strength (⟪m,J u⟫_ℝ*slope) := by
  simp only [map_smul,real_inner_smul_right,leadingPacketEnthalpyHessian]
  congr 1
  ring

set_option maxHeartbeats 4500000 in
theorem ClosedSoundProfilePrefix.phaseGraph_enthalpyHessian_with_radial_tail :
    ∃ C₀ : ℝ, 0 < C₀ ∧
    ∀ {T w R ℓ L freq Cc Gc Hc Cint : ℝ} {N : ℕ} (hN : 2 ≤ N)
      {X normal a v : SpaceTime → Space} {K : Set Space} {c φ : SpaceTime → ℝ}
      {f : ℝ → ℝ} {amp : Icc (0:ℝ) T → ℝ}
      (P : ClosedSoundProfilePrefix T w R N N X normal K (fun z => (v z,c z)) φ amp (fun z => (f z.2 • a z.1,0)))
      (hT : 0 < T) (hw : 0 ≤ w) (hw' : |w| ≤ (3:ℝ)/2) (hR : 1 ≤ R) (hf : 1 ≤ freq)
      (Y : SpaceTime → Space) (hL : 0 ≤ L) (hK : K ⊆ Metric.closedBall 0 (ℓ/2))
      (t : Icc (0:ℝ) T) (hXY : ∀ x : Space, X (t,Y (t,x)) = x) (hX : ∀ y : Space, ‖X (t,y)‖ ≤ L*‖y‖)
      (ha : ∀ y ∉ K, a (t,X (t,y)) = 0) (x : Space),
      let c₀ (y : Space) := c (t,y)
      let c₁ (y : Space) := ((v (t,y),c (t,y))+∑ i ∈ Finset.Icc 1 N,
        (freq⁻¹)^i • (P.mean i (t,y)+P.oscillation i (phaseGraph freq φ (t,y)))).snd
      let H (g : Space → ℝ) := fderiv ℝ (gradient g) x
      let ent (g : Space → ℝ) (y : Space) := (1-g y^2)/2
      let M := 9*C₀*(∑ i ∈ Finset.Icc 2 N, P.meanCap i 0)*DerivativeWeight.weight 4 (max P.A 33) P.r
      let Cext := Cc*M+M*(Hc+M)+M*Gc+(Gc+M)*M
      let radius := (ℓ/2)*L
      let lead := leadingPacketEnthalpyHessian (normal (t,x)) 1
        (⟪normal (t,x),velocityJacobian v (t,x) (a (t,x))⟫*deriv f (freq*φ (t,x)))
      let E := H (ent c₁)-H (ent c₀)-lead
      ContDiff ℝ ∞ c₀ → c₀ x ≠ 0 → |c₀ x| ≤ Cc → ‖gradient c₀ x‖ ≤ Gc → ‖H c₀‖ ≤ Hc →
      0 ≤ Cint → (‖x‖ ≤ radius → ‖E‖ ≤ Cint*(freq⁻¹+(freq^2)⁻¹)) →
      ‖E‖ ≤ 2*Cint*freq⁻¹*(if ‖x‖ ≤ radius then 1 else 0)+
        Cext*((freq^2)⁻¹*radialPowerEnvelope w R ‖x‖) := by
  obtain ⟨C₀,hC₀,outside⟩ := ClosedSoundProfilePrefix.phaseGraph_enthalpyHessian_outside_packet
  refine ⟨C₀,hC₀,?_⟩
  intro T w R ℓ L freq Cc Gc Hc Cint N hN X normal a v K c φ f amp P hT hw hw' hR hf Y hL hK t hXY hX ha x
    c₀ c₁ H ent M Cext radius lead E hc hcz hCc hGc hHc hCint hInterior
  have hf₀ := zero_lt_one.trans_le hf
  have hδ : (freq^2)⁻¹ ≤ freq⁻¹ := inv_anti₀ hf₀
    (by simpa only [pow_one] using pow_le_pow_right₀ hf (by decide : 1 ≤ 2))
  by_cases hx : ‖x‖ ≤ radius
  · have hM : 0 ≤ M := by
      have hSum : 0 ≤ ∑ i ∈ Finset.Icc 2 N, P.meanCap i 0 := Finset.sum_nonneg fun i _ => (P.caps_nonneg i 0).1
      have hr := zero_le_one.trans P.radius_one_le
      dsimp only [M,DerivativeWeight.weight]
      positivity
    have hCcz := (abs_nonneg _).trans hCc
    have hGcz := (norm_nonneg _).trans hGc
    have hHcz := (norm_nonneg _).trans hHc
    have hCext : 0 ≤ Cext := by dsimp only [Cext]; positivity
    have hRad : 0 ≤ radialPowerEnvelope w R ‖x‖ := by unfold radialPowerEnvelope; positivity
    rw [if_pos hx,mul_one]
    refine (hInterior hx).trans ?_
    calc
      _ ≤ Cint*(freq⁻¹+freq⁻¹) := mul_le_mul_of_nonneg_left (add_le_add le_rfl hδ) hCint
      _ = 2*Cint*freq⁻¹ := by ring
      _ ≤ _ := le_add_of_nonneg_right (mul_nonneg hCext (mul_nonneg (inv_nonneg.mpr (sq_nonneg _)) hRad))
  · have hx' : radius < ‖x‖ := lt_of_not_ge hx
    have hOut := outside hN P hT hw hw' hR hf Y hL hK t hXY hX x hx' hc hcz hCc hGc hHc
    have hy : Y (t,x) ∉ K := by
      intro hY
      have hy' : ‖Y (t,x)‖ ≤ ℓ/2 := by simpa only [Metric.mem_closedBall,dist_zero_right] using hK hY
      exact hx ((hXY x ▸ hX (Y (t,x))).trans ((mul_le_mul_of_nonneg_left hy' hL).trans_eq (mul_comm _ _)))
    have hZero : a (t,x) = 0 := (hXY x) ▸ ha (Y (t,x)) hy
    have hLead : lead = 0 := by
      dsimp only [lead]
      simp only [hZero,map_zero,inner_zero_right,zero_mul,mul_zero,leadingPacketEnthalpyHessian,zero_smul]
    rw [if_neg hx,mul_zero,zero_add,show E = H (ent c₁)-H (ent c₀) by dsimp only [E]; rw [hLead,sub_zero]]
    exact hOut

end ChaplyginBlowup.Acoustic
