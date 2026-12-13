import ChaplyginBlowup.FirstPacketSamePrefixNewtonDerivativeClass
import ChaplyginBlowup.PreparedPacketPhysicalNewtonGraphData
import ChaplyginBlowup.PreparedPacketClosedPhysicalResidual

/-! Construct the physical Newton graphs of the existing first packet.
The parent, phase-time and measured arrays are derived on its actual
ray before invoking the graph construction. -/

noncomputable section
open Set MeasureTheory ContinuousLinearMap InnerProductSpace
open scoped ContDiff ENNReal RealInnerProductSpace Topology
namespace ChaplyginBlowup.Seed
open Acoustic Ray TimeSobolev Sobolev
local notation "n₀" => EulerPacketCrossProduct.cross (axis 0) (axis 1)

set_option synthInstance.maxHeartbeats 650000 in
set_option maxRecDepth 10000 in
set_option maxHeartbeats 28000000 in
theorem exists_first_packet_physicalNewtonGraphs_from_actual_parent (b : ℕ) (hb : 6 ≤ b) :
    ∃ Cder Cgraph : ℝ, 1 ≤ Cder ∧ 1 ≤ Cgraph ∧
    ∀ {μ S ℓ K Rseed R B Tparent U Peak : ℝ} {u : Flow} {N : ℕ}
      (ray : FirstOuterRayPhysicalFlow μ S ℓ K (Function.uncurry u.v)),
      1 ≤ K → 1 ≤ Rseed → Rseed ≤ R → S/μ ≤ Tparent → SolvesOn u Tparent →
      WeightedSeedStateClass u (S/μ) (5/4) Rseed B →
      let T := S/μ
      let slab := Icc (0:ℝ) T ×ˢ (univ : Set Space)
      let X (z : SpaceTime) := ray.maps z.1 z.2
      let Y (z : SpaceTime) := (ray.maps z.1).symm z.2
      let normal (z : SpaceTime) := (velocityJacobian Y z).adjoint n₀
      let φ (z : SpaceTime) := innerSL ℝ n₀ (Y z)
      let old (z : SpaceTime) : SoundState := (u.v z.1 z.2,(u.ρ z.1 z.2)⁻¹)
      let paid := max U (1+Cder*(1+Real.log (1+T)+Real.log K+B))
      let toCov := (toDual ℝ Space).toContinuousLinearEquiv.toContinuousLinearMap
      ContDiffOn ℝ ∞ old slab → 2 ≤ N →
      ∀ {amp : Icc (0:ℝ) T → ℝ} {leading : SoundProfile}
        (P : ClosedSoundProfilePrefix T (5/4) R N N X normal
          (Metric.closedBall 0 (ℓ/2)) old φ amp leading),
        P.CommonCostBound U U → (∀ t, 0 < amp t ∧ amp t ≤ Peak) → Peak ≤ Real.exp U →
        ∀ {freq Rcorr G : ℝ} (hf : 1 ≤ freq) (hRcorr : 1 ≤ Rcorr),
          R ≤ Rcorr → 1 ≤ G → Real.log freq ≤ G →
          Cgraph*((1025+3*((N:ℝ)+1)+‖toCov‖)*paid) ≤ Real.log freq →
          (2:ℝ)^30*67*paid ≤ G →
          let V (i : ℕ) (z : SpaceTime × ℝ) := P.mean i z.1+P.oscillation i z
          let Z (z : SpaceTime) := old z+∑ i ∈ Finset.Icc 1 N, (freq⁻¹)^i • V i (phaseGraph freq φ z)
          let Q := normalizedProfileRemainderWithin slab N freq⁻¹ old φ V
          PreparedPacketPhysicalNewtonGraphData (G := G) ray.time_pos hf (by norm_num : 0 ≤ (5:ℝ)/4)
            hRcorr b hb N φ Z Q := by
  obtain ⟨Cd,hCd,join⟩ := exists_first_ray_same_prefix_newton_derivative_class
  obtain ⟨Cg,hCg,construct⟩ := ClosedSoundProfilePrefix.exists_physicalNewtonGraphs_of_commonCost b hb
  refine ⟨Cd,Cg,hCd,hCg,?_⟩
  intro μ S ℓ K Rseed R B Tparent U Peak u N ray hK hRseed hRadius hWindow sol state
    T slab X Y normal φ old paid toCov hOld hN amp leading P hCost hAmp hPeak
    freq Rcorr G hf hRcorr hRRcorr hG hLog hGate hAderGate V Z Q
  obtain ⟨hPaid,P',sameMean,sameOsc,_sameMeanCap,_sameOscCap,paidCost,
    H,hH,hHPaid,oldWords,normalWords,normalJets,timeJets,parentWords⟩ :=
    join ray hK hRseed hRadius hWindow sol state hOld P hCost
  obtain ⟨hPhase,hNormal,_,hCov,_⟩ := ray.closed_material_phase n₀
  obtain ⟨hPsi,hTime⟩ := ray.closed_phase_time_coefficient n₀
  have hGrad : EqOn normal (spatialGradient φ) (Ioo (0:ℝ) T ×ˢ (univ : Set Space)) := by
    intro w hw
    have hOS : Ioo (0:ℝ) T ×ˢ (univ : Set Space) ⊆ slab := prod_mono Ioo_subset_Icc_self Subset.rfl
    have hNear : slab ∈ 𝓝 w := Filter.mem_of_superset ((isOpen_Ioo.prod isOpen_univ).mem_nhds hw) hOS
    have hg : HasGradientAt (fun y => φ (w.1,y)) (normal w) w.2 :=
      hasGradientAt_iff_hasFDerivAt.mpr (hCov ⟨w.1,(hOS hw).1⟩ w.2)
    rw [spatialGradient_slice ((hPhase.contDiffAt hNear).differentiableAt (by simp)),hg.gradient]
  have constructed := construct P' ray.time_pos hN hf (by norm_num) (by norm_num)
    (zero_lt_one.trans_le (hRseed.trans hRadius)) hRcorr hRRcorr
    ((hAmp (leftEndpoint ray.time_pos.le)).1.le.trans (hAmp (leftEndpoint ray.time_pos.le)).2) hAmp
    (fun z => -⟪normal z,u.v z.1 z.2⟫_ℝ) (fun _ => H) (fun _ => H) (fun _ => H) (fun _ => H)
    hG hLog hPaid le_rfl (hPeak.trans (Real.exp_le_exp.mpr (le_max_left _ _))) paidCost
    hGate hAderGate hOld hPhase hNormal hPsi hGrad hCov hTime
    (soundJetResidualWithin_zero_of_exact_parent ray.time_pos hWindow sol hOld)
    (fun _ => zero_le_one.trans hH) (fun _ => zero_le_one.trans hH)
    (fun _ _ => ⟨⟨zero_le_one.trans hH,hHPaid⟩,hHPaid⟩)
    (fun _ _ => ⟨zero_le_one.trans hH,hHPaid⟩) (fun _ _ => hHPaid)
    oldWords normalWords normalJets timeJets parentWords
  refine ⟨_,_,constructed.2.2.1,constructed.1,constructed.2.1,?_⟩
  simpa only [sameMean,sameOsc] using constructed.2.2.2

end ChaplyginBlowup.Seed
