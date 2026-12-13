import ChaplyginBlowup.SecondPacketPhysicalTransverseTrace
import ChaplyginBlowup.SecondPacketPhysicalHistoryCurvature
import ChaplyginBlowup.SecondPacketGramPropagator
import ChaplyginBlowup.SecondPacketLagrangianTotalJets
import ChaplyginBlowup.SecondPacketLiteralLeadingAmplitude
import ChaplyginBlowup.LeadingCutoffActualFrameWeights
import ChaplyginBlowup.LeadingCutoffActualPhysicalCarleman
import ChaplyginBlowup.SpatialCutoff
import ChaplyginBlowup.SecondPacketLeadingPrimitiveCaps
import ChaplyginBlowup.SecondPacketLeadingCostFromPrimitives

/-! The same second-packet history and forward amplification produce the
two zeroth-time-grade Carleman norms of its literal Eulerian leading wave. -/

noncomputable section
open Set MeasureTheory ContinuousLinearMap InnerProductSpace
open scoped ContDiff ENNReal RealInnerProductSpace
namespace ChaplyginBlowup.Seed
open Acoustic Ray TimeSobolev Variational EulerPacketMovingFrame DerivativeWeight

theorem manuscript_scaledSpatialCutoff_eq (ℓ : ℝ) :
    ManuscriptPacketCutoff.scaledSpatialCutoff ℓ = fun x => SpatialCutoff.χ₀ (ℓ⁻¹ • x) := rfl

theorem manuscript_angular_profile_eq (ν : ℝ) :
    ManuscriptPacketAngle.profile ν = Angle.profile ν := rfl

/-- The scalar costs of the original physical leading wave that enter
the next finite-profile choice. -/
def secondPacketLeadingLogBase (Bflow Γ T P a₀ Θ ε ℓ : ℝ) : ℝ :=
  1+Bflow+Γ+Real.log (1+T)+Real.log (1+P)+Real.log (1+a₀)+Real.log (1+Θ)+
    Real.log (1+ε⁻¹)+Real.log (1+ℓ⁻¹)

set_option maxRecDepth 15500 in
set_option maxHeartbeats 33000000 in
/-- On the exact first child, the original second packet has measured
weighted L² and L∞ spatial bounds at the same normalization on both
parts of its closed window. -/
theorem exists_centered_packet_leading_closed_spatial_with_log_cost :
    ∃ Clog : ℝ, 0 < Clog ∧ ∀ {μ z U R Bflow Cnext seedTime absolute budget CH R' : ℝ}
    {child : ExactOuterLayer μ z 1} {Φ : ℝ → Space ≃ₜ Space}
    (_hμ : 0 < μ) (_hR : 1 ≤ R')
    (_window : FirstChildOnNextPacketWindow child U R Bflow Cnext)
      (_center : CenteredPacketProfileParticles child U R Bflow Cnext seedTime absolute budget Φ),
    μ*child.target ≤ seedTime → budget ≤ 1 →
    let T := child.nextPacketStop
    let I := Icc (0:ℝ) T
    let ℓ := Real.exp (-8*z^2)
    let L := μ*child.target
    let m₀ := particleFlowActivationCovector (slowParticleMap μ Φ) (L,0)
      (EulerPacketCrossProduct.cross child.normal child.amplitudeDirection)
    let Y (p : SpaceTime) := (Φ p.1).symm p.2
    ∀ {hL : 0 < L} {hn : m₀ ≠ 0} {ξ : EuclideanSpace ℝ (Fin 2)} {u : Space → ℝ → Space},
    IsSecondPacketAmplitudeFamily (CH := CH) child Φ (hL := hL) m₀ hn ξ u →
    ∀ {D : PhysicalGeometryData (Metric.closedBall (0:Space) ℓ)} {F F₁ Z Z₁ : ℝ → ℝ},
    IsSecondPacketPhysicalGeometry child Φ u D F F₁ Z Z₁ →
    let lead (p : ℝ × (Space × ℝ)) :=
      Angle.profile ℓ p.2.2 • ((μ * D.amplitude * SpatialCutoff.χ₀ (ℓ⁻¹ • Y (p.1,p.2.1))) •
        u (Y (p.1,p.2.1)) (μ*p.1))
    let P := secondPacketLowCoefficientCap μ z Cnext
    let cost := secondPacketLeadingLogBase Bflow (Cnext*(outerFastScale z 2)^(7/16:ℝ))
      T P ‖L⁻¹ • ξ‖ D.Θ D.ε ℓ
    ∃ (g : Trace T ℝ) (H r A : ℝ), 0 ≤ H ∧ 1 ≤ r ∧ 0 ≤ A ∧
      (μ ≤ 1 → Real.log (1+H)+Real.log r+A ≤ Clog*cost) ∧
      (∀ t : I, g t = physicalProfile Z D.t₀ D.a D.ε (max D.t₀ (μ*t))) ∧
      (∀ t, 0 < g t) ∧ (∀ t : I, (t:ℝ) ≤ child.target → g t = 1) ∧
      ∀ (t : I) m,
        let w := profileSlabTimeWordJet transverseLabelAngleAxis (D.amplitude*g t)⁻¹ lead 0 t m
        MemLp w 2 (profileCylinderMeasure (5/4) R') ∧
        lpNorm w 2 (profileCylinderMeasure (5/4) R') ≤ H*weight m A r ∧
        MemLp w ∞ (profileCylinderMeasure 0 R') ∧
        lpNorm w ∞ (profileCylinderMeasure 0 R') ≤ H*weight m A r := by
  obtain ⟨Cj,hCj,jetCost⟩ := exists_centered_packet_lagrangian_total_jet_cost
  obtain ⟨Ce,hCe,frameWeights⟩ := exists_leadingCutoff_frameWeights_of_actualFlow (E := EuclideanSpace ℝ (Fin 2))
  obtain ⟨M,hM,carleman⟩ := exists_leadingCutoff_closedPhysicalZeroGrade_of_actualRay
    (E := EuclideanSpace ℝ (Fin 2))
  let Cell := (transverseWeightedLabelAngleMeasure 1 (5/4) 1).real univ
  have hCell : 0 ≤ Cell := ENNReal.toReal_nonneg
  let F₀ := 2+Cj+Real.log (1+M)+Real.log (1+Cell)
  let C₀ := 24+Ce*(2:ℝ)^17
  have hLM : 0 ≤ Real.log (1+M) := Real.log_nonneg (by linarith only [hM])
  have hLC : 0 ≤ Real.log (1+Cell) := Real.log_nonneg (le_add_of_nonneg_right hCell)
  have hF₀ : 1 ≤ F₀ := by dsimp only [F₀]; linarith only [hCj,hLM,hLC]
  have hC₀ : 0 < C₀ := by unfold C₀; positivity
  refine ⟨452*C₀*F₀,by positivity [zero_lt_one.trans_le hF₀],?_⟩
  intro μ z U R Bflow Cnext seedTime absolute budget CH R' child Φ hμ hR window center clock small
    T I ℓ L m₀ Y hL hn ξ u hu D F F₁ Z Z₁ geometry lead P logBase
  let X (p : SpaceTime) := Φ p.1 p.2
  let v := Function.uncurry child.flow.v
  let S := I ×ˢ (univ : Set Space)
  let s : I := ⟨child.target,window.1.le,window.2.1.le.trans window.2.2.2.2.1.le⟩
  let Q₀ := fixedTransverseFrame m₀ hn
  let J := P^2*(560*D.Θ^10/D.ε)
  have hT : 0 < T := window.1.trans (window.2.1.trans window.2.2.2.2.1)
  have hP : 0 < P := by unfold P secondPacketLowCoefficientCap; positivity [inv_pos.mpr hμ]
  have ellpos : 0 < ℓ := Real.exp_pos _
  have ellone : ℓ ≤ 1 := Real.exp_le_one_iff.mpr (by nlinarith only [sq_nonneg z])
  have alphapos := (center.literal_second_packet_amplitude hμ window hu geometry).1
  have hv : ContDiffOn ℝ ∞ v S := window.2.2.2.2.2.2.2.1.fst
  have coeff := center.ray.low_label_coefficients hμ window
  obtain ⟨K,hK,logK,_,regular,hX,hY,hJac,_⟩ := center.ray
  obtain ⟨Q,Q₁,V,W,hQ,hQ₁,hW,mean,frame⟩ := center.physical_transverse_trace hμ window hu
  have valQ (a : Space) (t : I) : Q a t = (velocityJacobian X (t,a)).comp Q₀.toContinuousLinearMap :=
    (frame a t).1
  have valQ₁ (a : Space) (t : I) : Q₁ a t = (velocityJacobian v (flowLift X (t,a))).comp (Q a t) := by
    rw [(frame a t).2.2.1,(frame a t).2.1]
  have lower (a : Space) (t : I) : ∀ e, ‖e‖ ≤ P*‖Q a t e‖ := (frame a t).2.2.2.2.1
  obtain ⟨A,_,hA,_,readA⟩ := exists_transverseHistory_normalizedTraceData hP (S := (univ : Set Space))
    Q Q₁ (fun _ => 0) hQ.contDiffOn hQ₁.contDiffOn contDiffOn_const (fun a _ t => lower a t)
  have aval (a : Space) (t : I) : A a t =
      -(2:ℝ) • ((Ring.inverse (gramOperator (Q a t))).comp (Q a t).adjoint).comp (Q₁ a t) :=
    ((readA a (mem_univ _)).2.2 t).1
  obtain ⟨g,hgValue,hg,hgHistory,hProp⟩ := center.second_packet_gram_propagator hμ window geometry hn Q Q₁ A
    valQ valQ₁ aval
  obtain ⟨C,hC,curvCost,gap,H,hH,_,curvature,rate₁⟩ := center.physical_history_curvature hμ window clock small
    Q₀.toContinuousLinearMap Q Q₁ valQ valQ₁
  obtain ⟨Δ,rY,AY,hΔ,hrY,hAY,paidY,movement,positiveJets,Hj,rj,aj,Lj,hHj,hrj,haj,hLj,paidJ,jets⟩ :=
    jetCost hR window center
  obtain ⟨hDX,hDY,hVX,_⟩ := jets 0
  obtain ⟨bounds,fibre,hQC,hAC,words⟩ := frameWeights hT isOpen_univ X Y v Q₀ Q Q₁ A haj hrj
    (zero_le_one.trans hHj) (zero_le_one.trans hLj) (show (0:ℝ)<1 by norm_num) le_rfl hX hY hv
    regular.path_rate (fun t x => (Φ t).symm_apply_apply x) (fun t x => (Φ t).apply_symm_apply x)
    hDX hDY hVX hQ.contDiffOn hQ₁.contDiffOn (fun a _ t => valQ a t) (fun a _ t => valQ₁ a t)
    (fun a _ t => aval a t)
  let rΓ := 2 * max rj (2*rj*(1+3*(1+Hj)^2*(‖Q₀.toContinuousLinearMap‖*Hj)^2))
  let aΓ := aj+1*(1+aj)
  let a := aΓ+AY
  let cost := closedProfileFrameWordCosts Ce aj rj Hj Lj 1 ‖Q₀.toContinuousLinearMap‖ 0
  have hΓ : 0 ≤ rΓ := by
    unfold rΓ
    exact mul_nonneg (by norm_num) ((zero_le_one.trans hrj).trans (le_max_left _ _))
  have haΓ : 0 ≤ aΓ := by unfold aΓ; positivity
  have ha : 0 ≤ a := add_nonneg haΓ hAY
  have rj0 := zero_le_one.trans hrj
  have hVBound (x : Space) (t : I) : ‖V x t‖ ≤ μ*P := by
    have ht : μ*(t:ℝ) ∈ Icc 0 (μ*T) :=
      ⟨mul_nonneg hμ.le t.property.1,mul_le_mul_of_nonneg_left t.property.2 hμ.le⟩
    have he : V x t = μ • slowParticleVelocityGradient μ child.flow Φ (μ*t,x) := by
      rw [(frame x t).2.1,slowParticleVelocityGradient_eq_scaled,smul_smul,mul_inv_cancel₀ hμ.ne',one_smul]
      rw [show μ*(t:ℝ)/μ = t by field_simp [hμ.ne']]
      rfl
    rw [he,norm_smul,Real.norm_of_nonneg hμ.le]
    exact mul_le_mul_of_nonneg_left ((coeff (μ*t) ht).1 x).2.2.1 hμ.le
  have hJ : 0 ≤ J := by unfold J; positivity [D.Theta_pos,D.epsilon_pos]
  have diffX (t : I) : ContDiff ℝ ∞ (fun y => X (t,y)) :=
    hX.comp_contDiff (contDiff_const.prodMk contDiff_id) (fun y => ⟨t.property,mem_univ y⟩)
  have diffY (t : I) : ContDiff ℝ ∞ (fun y => Y (t,y)) :=
    hY.comp_contDiff (contDiff_const.prodMk contDiff_id) (fun y => ⟨t.property,mem_univ y⟩)
  have det (t : I) (y : Space) : |(fderiv ℝ (fun x => X (t,x)) y).det| ≤ 6*K^3 :=
    (abs_det_spaceMap_le _).trans (mul_le_mul_of_nonneg_left
      (pow_le_pow_left₀ (norm_nonneg _) (hJac t y).1 3) (by norm_num))
  let r := 2*max rΓ (M*ℓ⁻¹)
  have rBound : 2*max (M*ℓ⁻¹) (M*ℓ⁻¹) ≤ r :=
    mul_le_mul_of_nonneg_left (by rw [max_self]; exact le_max_right _ _) (by norm_num)
  have hΓr : rΓ ≤ r :=
    (le_max_left rΓ (M*ℓ⁻¹)).trans (le_mul_of_one_le_left (hΓ.trans (le_max_left _ _)) (by norm_num))
  have liftWeight (m : ℕ) {b t : ℝ} (hb : b ≤ a) (ht : 0 ≤ t) (hr : t ≤ r) :
      weight m b t ≤ weight m a r := by unfold weight; gcongr
  have genWords (m : ℕ) (t : I) (p : transverseLabelAngleRegion ℓ) :
      ‖orderedWordJet transverseLabelAngleAxis (fun q : Space × ℝ => A q.1 t) p.val m‖ ≤
        cost.generator*weight m a r :=
    ((words t p.val (mem_univ _) m).2).trans
      (mul_le_mul_of_nonneg_left (liftWeight m (le_add_of_nonneg_right hAY) hΓ hΓr) hAC)
  have frameWords (t : I) (m : ℕ) (p : transverseLabelAngleRegion ℓ) :
      ‖orderedWordJet transverseLabelAngleAxis (fun q : Space × ℝ => Q q.1 t) p.val m‖ ≤
        cost.frame*weight m a rΓ :=
    ((words t p.val (mem_univ _) m).1).trans
      (mul_le_mul_of_nonneg_left (by unfold weight; gcongr; exact le_add_of_nonneg_right hAY) hQC)
  have invJets (t : I) (m : ℕ) (hm : 0 < m) (y : Space) :
      ‖iteratedFDeriv ℝ m (fun x => Y (t,x)) y‖ ≤ Δ*weight m a rY :=
    ((positiveJets m hm t y).2).trans (mul_le_mul_of_nonneg_left
      (by unfold weight; gcongr; exact le_add_of_nonneg_left haΓ) (zero_le_one.trans hΔ))
  have oldV (x : Space) (_ : x ∈ (univ : Set Space)) (t : I) (_ : t ≤ s) : ‖V x t‖ ≤ μ*P := hVBound x t
  have hRaw := carleman (ℓ := ℓ) (ν := ℓ) (ρ := (5/4:ℝ)) (R := R') ellpos ellpos ellone s
    hC (show 0<1+Hj by positivity) (mul_nonneg hμ.le hP.le) gap
    (mul_nonneg (norm_nonneg _) (zero_le_one.trans hHj))
    (by unfold weight; positivity [zero_le_one.trans hHj,rj0]) hJ hAC ha rBound
    g hg hgHistory isOpen_univ (subset_univ _) Q Q₁ V H A W (L⁻¹ • ξ) hA hW.contDiffOn
    (fun x _ t _ => (frame x t).2.2.1) (fun x _ t _ => (frame x t).2.2.2.1)
    (fun x _ t ht => rate₁ x t ht) oldV
    (fun x _ t ht e => (curvature x t ht).2.2 e)
    fibre (fun x _ => (bounds x (mem_univ _)).1) (fun x _ => (bounds x (mem_univ _)).2)
    (fun x _ t => aval x t) (fun _ x _ => mean x) (fun hs => (window.1.ne' hs).elim)
    (fun x _ t => by rw [aval,smul_apply,comp_apply]; exact (frame x t).2.2.2.2.2.2)
    hProp (fun n _ t p => genWords n t p)
    hμ.le alphapos (by norm_num) (zero_lt_one.trans_le hR) (zero_le_one.trans hΔ) hQC hrY hΓ
    X Y (fun a t => u a (μ*t)) (fun t => (diffX t).of_le (by simp)) diffY
    (fun t x => (Φ t).symm_apply_apply x) (fun t x => (Φ t).apply_symm_apply x) movement det invJets
    hQ.contDiffOn (fun x _ t => (frame x t).2.2.2.2.2.1) frameWords
  obtain ⟨_,_,hnorm,hrad,est⟩ := hRaw
  refine ⟨g,_,_,a,hnorm,hrad,ha,?_,hgValue,hg,hgHistory,?_⟩
  · intro hμ₁
    have covered := center.ray
    obtain ⟨_,_,_,_,_,_,_,_,_,classes,_⟩ := covered
    obtain ⟨Hbase,rbase,Abase,hHb,hrb,hAb,baseCost,_,_⟩ := classes R' hR
    have hΓ : 0 ≤ Cnext*(outerFastScale z 2)^(7/16:ℝ) :=
      (add_nonneg (add_nonneg (Real.log_nonneg hHb) (Real.log_nonneg hrb)) hAb).trans baseCost
    have hBflow := (Real.log_nonneg hK).trans logK
    have hLTime : 0 ≤ Real.log (1+T) := Real.log_nonneg (le_add_of_nonneg_right hT.le)
    have hLP : 0 ≤ Real.log (1+P) := Real.log_nonneg (le_add_of_nonneg_right hP.le)
    have hLa₀ : 0 ≤ Real.log (1+‖L⁻¹ • ξ‖) := Real.log_nonneg (le_add_of_nonneg_right (norm_nonneg _))
    have hLΘ : 0 ≤ Real.log (1+D.Θ) := Real.log_nonneg (le_add_of_nonneg_right D.Theta_pos.le)
    have hLε : 0 ≤ Real.log (1+D.ε⁻¹) := Real.log_nonneg (le_add_of_nonneg_right (inv_nonneg.mpr D.epsilon_pos.le))
    have hLℓ : 0 ≤ Real.log (1+ℓ⁻¹) := Real.log_nonneg (le_add_of_nonneg_right (inv_nonneg.mpr ellpos.le))
    have bigBase : 1 ≤ logBase := by
      dsimp only [logBase,secondPacketLeadingLogBase]
      linarith only [hBflow,hΓ,hLTime,hLP,hLa₀,hLΘ,hLε,hLℓ]
    let Λ := F₀*logBase
    have hΛ : 1 ≤ Λ := one_le_mul_of_one_le_of_one_le hF₀ bigBase
    have baseΛ : logBase ≤ Λ := le_mul_of_one_le_left (zero_le_one.trans bigBase) hF₀
    let B := Real.exp Λ
    have hB : 2 ≤ B := by
      have h := Real.add_one_le_exp Λ
      unfold B
      linarith only [h,hΛ]
    let E := Real.exp (Ce*(2:ℝ)^17*Λ)
    have hE : 1 ≤ E := Real.one_le_exp (by positivity [zero_le_one.trans hΛ])
    let Up := B^24*E
    have cap_log {x : ℝ} (hx : 0 < x) (cap : Real.log x ≤ Λ) : x ≤ B :=
      (Real.log_le_iff_le_exp hx).1 cap
    have cap_plus {x : ℝ} (hx : 0 ≤ x) (cap : Real.log (1+x) ≤ Λ) : x ≤ B :=
      (le_add_of_nonneg_left zero_le_one).trans (cap_log (by positivity) cap)
    have hNext : 1+Cnext*(outerFastScale z 2)^(7/16:ℝ) ≤ logBase := by
      dsimp only [logBase,secondPacketLeadingLogBase]
      linarith only [hBflow,hLTime,hLP,hLa₀,hLΘ,hLε,hLℓ]
    have pay : Cj*(1+Cnext*(outerFastScale z 2)^(7/16:ℝ)) ≤ Λ :=
      mul_le_mul (by unfold F₀; linarith only [hLM,hLC]) hNext
        (zero_le_one.trans (le_add_of_nonneg_right hΓ))
        (zero_le_one.trans hF₀)
    have hAYΛ : AY ≤ Λ := by linarith only [paidY.trans pay,Real.log_nonneg hΔ,Real.log_nonneg hrY]
    have hajΛ : aj ≤ Λ := by
      linarith only [paidJ.trans pay,Real.log_nonneg hHj,Real.log_nonneg hrj,Real.log_nonneg hLj]
    have hLogTiny : Real.log (1+T) ≤ logBase ∧ Real.log (1+P) ≤ logBase ∧
        Real.log (1+‖L⁻¹ • ξ‖) ≤ logBase ∧ Real.log (1+D.Θ) ≤ logBase ∧
        Real.log (1+D.ε⁻¹) ≤ logBase ∧ Real.log (1+ℓ⁻¹) ≤ logBase ∧ Bflow ≤ logBase := by
      refine ⟨?_,?_,?_,?_,?_,?_,?_⟩ <;> dsimp only [logBase,secondPacketLeadingLogBase] <;>
        linarith only [hBflow,hΓ,hLTime,hLP,hLa₀,hLΘ,hLε,hLℓ]
    obtain ⟨payT,payP,paya₀,payΘ,payε,payℓ,payK⟩ := hLogTiny
    have Btime := cap_plus hT.le (payT.trans baseΛ)
    have BP := cap_plus hP.le (payP.trans baseΛ)
    have Ba₀ := cap_plus (norm_nonneg (L⁻¹ • ξ)) (paya₀.trans baseΛ)
    have BΘ := cap_plus D.Theta_pos.le (payΘ.trans baseΛ)
    have Bε := cap_plus (inv_nonneg.mpr D.epsilon_pos.le) (payε.trans baseΛ)
    have Bℓ := cap_plus (inv_nonneg.mpr ellpos.le) (payℓ.trans baseΛ)
    have BK := cap_log (zero_lt_one.trans_le hK) (logK.trans (payK.trans baseΛ))
    have BΔ := cap_log (zero_lt_one.trans_le hΔ) (by
      linarith only [paidY.trans pay,Real.log_nonneg hrY,hAY])
    have BrY := cap_log (zero_lt_one.trans_le hrY) (by
      linarith only [paidY.trans pay,Real.log_nonneg hΔ,hAY])
    have BHj := cap_log (zero_lt_one.trans_le hHj) (by
      linarith only [paidJ.trans pay,Real.log_nonneg hrj,haj,Real.log_nonneg hLj])
    have Brj := cap_log (zero_lt_one.trans_le hrj) (by
      linarith only [paidJ.trans pay,Real.log_nonneg hHj,haj,Real.log_nonneg hLj])
    have FΛ : F₀ ≤ Λ := le_mul_of_one_le_right (zero_le_one.trans hF₀) bigBase
    have BM := cap_plus (zero_le_one.trans hM) (by
      dsimp only [F₀] at FΛ
      linarith only [FΛ,hCj,hLC])
    have BCell := cap_plus hCell (by dsimp only [F₀] at FΛ; linarith only [FΛ,hCj,hLM])
    have tCell : (transverseWeightedLabelAngleMeasure ℓ (5/4) R').real univ ≤ B :=
      (weighted_labelAngleMeasure_le_unit ellone (by norm_num) hR).trans BCell
    have shift : Real.exp (Ce*(1+aj)*(2:ℝ)^16) ≤ E := by
      apply Real.exp_le_exp.mpr
      have lower : 1+aj ≤ 2*Λ := by linarith only [hajΛ,hΛ]
      have h := mul_le_mul_of_nonneg_left lower (show 0 ≤ Ce*(2:ℝ)^16 by positivity)
      nlinarith only [h]
    have hB₁ := one_le_two.trans hB
    have BUp : B ≤ Up := calc
      _ ≤ B^24 := by simpa only [pow_one] using pow_le_pow_right₀ hB₁ (by decide : 1 ≤ 24)
      _ ≤ Up := le_mul_of_one_le_right (by positivity) hE
    have Up₂ : 2 ≤ Up := hB.trans BUp
    have haUp : Real.exp a ≤ Up := calc
      _ ≤ Real.exp (4*Λ) := Real.exp_le_exp.mpr (by dsimp only [a,aΓ]; linarith only [hajΛ,hAYΛ,hΛ])
      _ = B^4 := by simpa only [B,Nat.cast_ofNat] using Real.exp_nat_mul Λ 4
      _ ≤ Up := (pow_le_pow_right₀ hB₁ (by decide : 4 ≤ 24)).trans (le_mul_of_one_le_right (by positivity) hE)
    obtain ⟨BKf,BQ,BL,BgenLow,BJ,BrΓ,Br,BCQ,BBder,BCdist⟩ := second_packet_leading_primitive_caps
      (Lj := Lj) hB hE hμ.le hμ₁ ellpos Bℓ hCe.le haj (Real.exp_le_exp.mpr hajΛ) shift
      ⟨rj0,Brj⟩ ⟨zero_le_one.trans hHj,BHj⟩ ⟨norm_nonneg _,Q₀.norm_toContinuousLinearMap_le⟩
      ⟨hP.le,BP⟩ ⟨D.Theta_pos.le,BΘ⟩ D.epsilon_pos Bε ⟨zero_le_one.trans hM,BM⟩
      ⟨zero_le_one.trans hΔ,BΔ⟩ ⟨zero_le_one.trans hK,BK⟩ hR
    have numeric := leadingCutoff_physical_cost_from_primitives Up₂ hμ.le hμ₁ s.property.1 s.property.2
      (Btime.trans BUp) curvCost BKf BL BQ BgenLow BJ BBder Br
      ⟨zero_le_one.trans hM,BM.trans BUp⟩ ⟨norm_nonneg _,Ba₀.trans BUp⟩
      ⟨ENNReal.toReal_nonneg,tCell.trans BUp⟩ BCdist haUp ⟨zero_le_one.trans hΔ,BΔ.trans BUp⟩
      BCQ ⟨zero_le_one.trans hrY,BrY.trans BUp⟩ BrΓ
    have paidNorm := leadingCutoff_log_of_power_caps Up₂ hnorm hrad numeric.1 numeric.2 haUp
    have logUp : Real.log Up = C₀*Λ := by
      unfold Up C₀ E B
      rw [Real.log_mul (by positivity) (Real.exp_pos _).ne',Real.log_pow,Real.log_exp,Real.log_exp]
      push_cast
      ring
    simpa only [logUp,Λ,mul_assoc] using paidNorm
  · simpa only [lead,manuscript_angular_profile_eq,manuscript_scaledSpatialCutoff_eq] using est

theorem exists_second_packet_leading_closed_spatial_with_log_cost :
    ∃ Clog : ℝ, 0 < Clog ∧ ∀ {μ z U R Bflow Cnext seedTime absolute budget ζ CH R' : ℝ}
    {child : ExactOuterLayer μ z 1} {Φ : ℝ → Space ≃ₜ Space}
    (_hμ : 0 < μ) (_hR : 1 ≤ R')
    (_window : FirstChildOnNextPacketWindow child U R Bflow Cnext)
      (_center : FirstChildSecondCenterData child U R Bflow Cnext seedTime absolute budget ζ Φ),
    μ*child.target ≤ seedTime → budget ≤ 1 →
    let T := child.nextPacketStop
    let I := Icc (0:ℝ) T
    let ℓ := Real.exp (-8*z^2)
    let L := μ*child.target
    let m₀ := particleFlowActivationCovector (slowParticleMap μ Φ) (L,0)
      (EulerPacketCrossProduct.cross child.normal child.amplitudeDirection)
    let Y (p : SpaceTime) := (Φ p.1).symm p.2
    ∀ {hL : 0 < L} {hn : m₀ ≠ 0} {ξ : EuclideanSpace ℝ (Fin 2)} {u : Space → ℝ → Space},
    IsSecondPacketAmplitudeFamily (CH := CH) child Φ (hL := hL) m₀ hn ξ u →
    ∀ {D : PhysicalGeometryData (Metric.closedBall (0:Space) ℓ)} {F F₁ Z Z₁ : ℝ → ℝ},
    IsSecondPacketPhysicalGeometry child Φ u D F F₁ Z Z₁ →
    let lead (p : ℝ × (Space × ℝ)) :=
      Angle.profile ℓ p.2.2 • ((μ * D.amplitude * SpatialCutoff.χ₀ (ℓ⁻¹ • Y (p.1,p.2.1))) •
        u (Y (p.1,p.2.1)) (μ*p.1))
    let P := secondPacketLowCoefficientCap μ z Cnext
    let cost := secondPacketLeadingLogBase Bflow (Cnext*(outerFastScale z 2)^(7/16:ℝ))
      T P ‖L⁻¹ • ξ‖ D.Θ D.ε ℓ
    ∃ (g : Trace T ℝ) (H r A : ℝ), 0 ≤ H ∧ 1 ≤ r ∧ 0 ≤ A ∧
      (μ ≤ 1 → Real.log (1+H)+Real.log r+A ≤ Clog*cost) ∧
      (∀ t : I, g t = physicalProfile Z D.t₀ D.a D.ε (max D.t₀ (μ*t))) ∧
      (∀ t, 0 < g t) ∧ (∀ t : I, (t:ℝ) ≤ child.target → g t = 1) ∧
      ∀ (t : I) m,
        let w := profileSlabTimeWordJet transverseLabelAngleAxis (D.amplitude*g t)⁻¹ lead 0 t m
        MemLp w 2 (profileCylinderMeasure (5/4) R') ∧
        lpNorm w 2 (profileCylinderMeasure (5/4) R') ≤ H*weight m A r ∧
        MemLp w ∞ (profileCylinderMeasure 0 R') ∧
        lpNorm w ∞ (profileCylinderMeasure 0 R') ≤ H*weight m A r := by
  obtain ⟨C,hC,make⟩ := exists_centered_packet_leading_closed_spatial_with_log_cost
  refine ⟨C,hC,?_⟩
  intro μ z U R Bflow Cnext seedTime absolute budget ζ CH R' child Φ hμ hR window center clock small
  exact make (CH := CH) hμ hR window center.profile_particles clock small

/-- The literal leading wave has the two measured spatial bounds on the
same physical closed window. -/
theorem FirstChildSecondCenterData.second_packet_leading_closed_spatial
    {μ z U R Bflow Cnext seedTime absolute budget ζ CH R' : ℝ}
    {child : ExactOuterLayer μ z 1} {Φ : ℝ → Space ≃ₜ Space}
    (hμ : 0 < μ) (hR : 1 ≤ R')
    (window : FirstChildOnNextPacketWindow child U R Bflow Cnext)
    (center : FirstChildSecondCenterData child U R Bflow Cnext seedTime absolute budget ζ Φ)
    (clock : μ*child.target ≤ seedTime) (small : budget ≤ 1) :
    let T := child.nextPacketStop
    let I := Icc (0:ℝ) T
    let ℓ := Real.exp (-8*z^2)
    let L := μ*child.target
    let m₀ := particleFlowActivationCovector (slowParticleMap μ Φ) (L,0)
      (EulerPacketCrossProduct.cross child.normal child.amplitudeDirection)
    let Y (p : SpaceTime) := (Φ p.1).symm p.2
    ∀ {hL : 0 < L} {hn : m₀ ≠ 0} {ξ : EuclideanSpace ℝ (Fin 2)} {u : Space → ℝ → Space},
    IsSecondPacketAmplitudeFamily (CH := CH) child Φ (hL := hL) m₀ hn ξ u →
    ∀ {D : PhysicalGeometryData (Metric.closedBall (0:Space) ℓ)} {F F₁ Z Z₁ : ℝ → ℝ},
    IsSecondPacketPhysicalGeometry child Φ u D F F₁ Z Z₁ →
    let lead (p : ℝ × (Space × ℝ)) :=
      Angle.profile ℓ p.2.2 • ((μ * D.amplitude * SpatialCutoff.χ₀ (ℓ⁻¹ • Y (p.1,p.2.1))) •
        u (Y (p.1,p.2.1)) (μ*p.1))
    ∃ (g : Trace T ℝ) (H r A : ℝ), 0 ≤ H ∧ 1 ≤ r ∧ 0 ≤ A ∧
      (∀ t : I, g t = physicalProfile Z D.t₀ D.a D.ε (max D.t₀ (μ*t))) ∧
      (∀ t, 0 < g t) ∧ (∀ t : I, (t:ℝ) ≤ child.target → g t = 1) ∧
      ∀ (t : I) m,
        let w := profileSlabTimeWordJet transverseLabelAngleAxis (D.amplitude*g t)⁻¹ lead 0 t m
        MemLp w 2 (profileCylinderMeasure (5/4) R') ∧
        lpNorm w 2 (profileCylinderMeasure (5/4) R') ≤ H*weight m A r ∧
        MemLp w ∞ (profileCylinderMeasure 0 R') ∧
        lpNorm w ∞ (profileCylinderMeasure 0 R') ≤ H*weight m A r := by
  obtain ⟨_,_,checked⟩ := exists_second_packet_leading_closed_spatial_with_log_cost
  intro T I ℓ L m₀ Y hL hn ξ u hu D F F₁ Z Z₁ geometry lead
  obtain ⟨g,H,r,A,hH,hr,hA,_,value,pos,old,est⟩ :=
    checked hμ hR window center clock small hu geometry
  exact ⟨g,H,r,A,hH,hr,hA,value,pos,old,est⟩

end ChaplyginBlowup.Seed
