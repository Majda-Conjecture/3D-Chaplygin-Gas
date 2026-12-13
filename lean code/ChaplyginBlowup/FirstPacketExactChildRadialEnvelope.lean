import ChaplyginBlowup.FirstPacketExactOuterChildOnRay
import ChaplyginBlowup.FirstPacketClosedSolutionOnExactFlow
import ChaplyginBlowup.ExactSeedWindowRestriction
import ChaplyginBlowup.ExactOuterNextPacketWindow
import ChaplyginBlowup.PreparedPacketExteriorCoefficients

/-! Transfer the prepared radial estimate and weighted Newton error to the
same selected first child on its physical window. -/

noncomputable section
open Set Filter MeasureTheory InnerProductSpace
open scoped ContDiff ENNReal Topology
namespace ChaplyginBlowup.Seed
open Acoustic Ray

/-- Radial integration constant for the first packet's weight exponent. -/
def firstPacketRadialWeightConstant : ℝ :=
  1+((5:ℝ)/4-1)⁻¹+(1+(4*((5:ℝ)/4)-1)⁻¹)^(1/4:ℝ)

set_option maxRecDepth 14000 in
set_option synthInstance.maxHeartbeats 650000 in
set_option maxHeartbeats 25000000 in
theorem IsFirstPacketExactOuterChild.spatial_radial_envelope
    {μ z S ℓ K : ℝ} {old : ExactOuterLayer μ z 0}
    {ray : FirstOuterRayPhysicalFlow μ S ℓ K (Function.uncurry old.flow.v)} {hμ : 0 < μ}
    {freq R : ℝ} {hf : 1 ≤ freq} {hR : 1 ≤ R} {q bLin b : ℕ} {hb : 6 ≤ b} {N : ℕ}
    {Rmean U Pparent P₀ Yquarter ε X Ch εsolver Csolver Bphys γ Cq Dq : ℝ}
    {child : ExactOuterLayer μ z 1}
    (cert : IsFirstPacketExactOuterChild ray hμ hf hR q bLin b hb N
      Rmean U Pparent P₀ Yquarter ε X Ch εsolver Csolver Bphys γ Cq Dq child)
    (hq : 1 ≤ q) (hε : 0 ≤ ε) (hTR : S/μ ≤ R) (hMean : Rmean ≤ R)
    (hWindow : child.nextPacketStop ≤ S/μ) (hRadius : R ≤ P₀^276) (hQuarter : Yquarter ≤ freq) :
    SeedSpatialRadialEnvelope child.nextPacketStop
      (ENNReal.ofReal (3*ε/2+6*firstPacketRadialWeightConstant*freq⁻¹)) child.flow := by
  let T := S/μ
  obtain ⟨_target,_clock,_gradient,_cap,_n,_e,_coupling,_tilt,prepared⟩ := cert
  obtain ⟨F,F₁,G,G₁,geometry,hEnd,a,V,leading,hg,hg₀,P,parity,second,cost,finite,
    low,graphs,radial,phase⟩ := prepared
  let φ (w : SpaceTime) := innerSL ℝ (EulerPacketCrossProduct.cross (axis 0) (axis 1))
    ((ray.maps w.1).symm w.2)
  let Z (w : SpaceTime) : SoundState := (old.flow.v w.1 w.2,(old.flow.ρ w.1 w.2)⁻¹)+
    ∑ i ∈ Finset.Icc 1 N, (freq⁻¹)^i • (P.mean i w+P.oscillation i (phaseGraph freq φ w))
  obtain ⟨_hessian,exactFlow⟩ := finite
  obtain ⟨correction,same,order⟩ := exactFlow.closed_newton_solution_on_field
  obtain ⟨L,Ader,hL,hLf,hAder,states,sources,v,c,statesAgree,sourcesAgree,high,readout,
    normBase,finiteBase,price,hv,hc,agree,_⟩ := graphs hR hMean
  have hGraphPrice := low.2 v hv (fun w hw => congrArg Prod.fst (agree hw))
  have hRf : R ≤ freq := (hRadius.trans hGraphPrice.2.2.2.1).trans hQuarter
  obtain ⟨B,meas,anti,non,_integrable,hCoeffs,hMoments⟩ := radial c v hc hv agree
  have baseSmooth := (phase (zero_lt_one.trans_le hf).ne').2.2.2.2.1
  have sameNear (t : ℝ) (ht : t ∈ Ioo 0 T) (x : Space) :
      (fun w => (v w,c w)) =ᶠ[𝓝 (t,x)] Z := by
    apply Filter.mem_of_superset ((isOpen_Ioo.prod isOpen_univ).mem_nhds
      (show (t,x) ∈ Ioo 0 T ×ˢ (univ : Set Space) from ⟨ht,mem_univ _⟩))
    exact fun w hw => agree ⟨Ioo_subset_Icc_self hw.1,hw.2⟩
  have coef (t : ℝ) (ht : t ∈ Ioo 0 T) (x : Space) :=
    newtonFirstOrderCoefficients_eq_of_eventuallyEq ((sameNear t ht x).fun_comp Prod.snd)
      ((sameNear t ht x).fun_comp Prod.fst)
  have hf₀ := (zero_le_one : (0:ℝ) ≤ 1).trans hf
  have hExponent : -(N:ℝ)+Dq ≤ -2 := by
    linarith only [order,Nat.cast_nonneg (α := ℝ) q]
  have hPay : R*freq^(-(N:ℝ)+Dq) ≤ freq⁻¹ := calc
    _ ≤ freq*freq^(-2:ℝ) := mul_le_mul hRf (Real.rpow_le_rpow_of_exponent_le hf hExponent)
      (Real.rpow_nonneg hf₀ _) hf₀
    _ = _ := by
      rw [Real.rpow_neg hf₀,Real.rpow_ofNat]
      field_simp
  have moments := correction.spatial_radial_envelope (by norm_num : (1:ℝ) < 5/4)
    (zero_lt_one.trans_le hR) hTR (Real.rpow_nonneg hf₀ _) hPay
    (by positivity : 0 ≤ 3*ε/2) hq baseSmooth B meas anti non
    (fun t ht x i => (congrFun (coef t ht x) i) ▸ hCoeffs t ht x i)
    (by convert hMoments using 2; ring)
  obtain ⟨MD,AD,PD,ID,BD,gradients⟩ := moments
  have physical : SeedSpatialRadialEnvelope T
      (ENNReal.ofReal (3*ε/2+6*firstPacketRadialWeightConstant*freq⁻¹)) correction.flow :=
    ⟨_,MD,AD,PD,ID,BD,gradients⟩
  rw [same] at physical
  exact physical.restrict_time hWindow

end ChaplyginBlowup.Seed
