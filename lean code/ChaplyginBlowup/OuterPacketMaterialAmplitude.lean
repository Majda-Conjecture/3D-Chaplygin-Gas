import ChaplyginBlowup.OuterPacketNormalizedAmplitude
import ChaplyginBlowup.NextPacketLowSpatialDerivatives
import ChaplyginBlowup.ClosedSlowRayHistoryAmplitudeBound
import ChaplyginBlowup.SlowRaySmoothHistoryTrace
import ChaplyginBlowup.RayClosedAmplitudeJointReadout
import ChaplyginBlowup.ClosedSlabMaterialPhase
import ChaplyginBlowup.OuterSeedFirstRayAmplitude

/-! Label estimates and joint smoothness of the specified uncut
amplitude of a positive packet. The phase is read on its own inverse
particle map and the physical-time ODE uses its own parent's velocity. -/

noncomputable section
open Set ContinuousLinearMap InnerProductSpace
open scoped ContDiff RealInnerProductSpace
namespace ChaplyginBlowup.Seed
open Acoustic Ray TimeSobolev

def outerPacketLowLabelCost (μ y Cnext : ℝ) : ℝ :=
  let J := 36*Real.exp ((3:ℝ)^16*(Cnext*y^(7/16:ℝ)))
  4*(1+μ⁻¹)^2*(1+J)^3

def outerPacketHistoryLabelCost (μ z Cnext CH : ℝ) (n : ℕ) : ℝ :=
  let C := outerPacketHistoryActionCost CH
  2+outerPacketLowLabelCost μ (outerFastScale z (n+1)) Cnext*(1+8*(C+1)*(4*C*(C+1)+1))+outerShearSize z n

theorem OuterParentOnNextWindow.low_label_coefficients {μ z U R B Cnext : ℝ}
    {n : ℕ} {child : ExactOuterLayer μ z n} {Φ : ℝ → Space ≃ₜ Space}
    (window : OuterParentOnNextWindow child U R B Cnext Φ) (hμ : 0 < μ) :
    SlowRayLabelCoefficientBounds μ child.nextPacketStop
      (outerPacketLowLabelCost μ (outerFastScale z (n+1)) Cnext) child.flow Φ :=
  closed_slow_ray_label_coefficients hμ (by positivity) window.smooth window.forward
    window.particles.jacobian_isUnit (window.next_radius 1 le_rfl).low_spatial_derivatives

/-- The explicit label cost only involves the scheduled low derivatives,
the shear and the history action constant. -/
theorem IsOuterPacketAmplitudeFamily.history_label_bounds
    {μ z U R B Cnext CH seedTime absolute : ℝ} {n : ℕ} {child : ExactOuterLayer μ z n}
    {Φ : ℝ → Space ≃ₜ Space} {hL : 0 < μ*child.target} {m₀ : Space} {hn : m₀ ≠ 0}
    {ξ : EuclideanSpace ℝ (Fin 2)} {u : Space → ℝ → Space}
    (amplitude : IsOuterPacketAmplitudeFamily child Φ CH hL m₀ hn ξ u)
    (history : OuterPacketPositiveRayHistory child seedTime absolute Φ)
    (window : OuterParentOnNextWindow child U R B Cnext Φ) (hμ : 0 < μ)
    (oneA : 1 ≤ outerShearSize z n) (time : (μ*child.target)⁻¹ ≤ outerShearSize z n)
    (past : μ*child.target ≤ 1) :
    let L := μ*child.target
    let P := outerPacketHistoryLabelCost μ z Cnext CH n
    2 ≤ P ∧ SlowRayLabelCoefficientBounds μ child.nextPacketStop P child.flow Φ ∧ ‖ξ‖ ≤ P ∧
      (∀ a t, t ∈ Icc 0 L → ‖u a t‖ ≤ P^34) ∧
      ∀ a b t, t ∈ Icc 0 L → ‖u b t-u a t‖ ≤ P^34*‖b-a‖ := by
  intro L P
  let X := slowParticleMap μ Φ
  let B₀ := outerPacketLowLabelCost μ (outerFastScale z (n+1)) Cnext
  let C := outerPacketHistoryActionCost CH
  let K := 8*(C+1)*(4*C*(C+1)+1)
  let A := outerShearSize z n
  have hB : 0 ≤ B₀ := by unfold B₀ outerPacketLowLabelCost; positivity
  have hC : 0 ≤ C := zero_le_one.trans (one_le_outerPacketHistoryActionCost CH)
  have hK : 0 ≤ K := by dsimp only [K]; positivity
  have hA : 0 ≤ A := zero_le_one.trans oneA
  have hp : 2 ≤ P := (le_add_of_nonneg_right (mul_nonneg hB (add_nonneg zero_le_one hK))).trans
    (le_add_of_nonneg_right hA)
  have hBP : B₀ ≤ P := by change B₀ ≤ 2+B₀*(1+K)+A; nlinarith only [hB,mul_nonneg hB hK,hA]
  have htime : L⁻¹ ≤ P :=
    time.trans (show A ≤ 2+B₀*(1+K)+A from le_add_of_nonneg_left (by positivity))
  have coeff := window.low_label_coefficients hμ
  have coeffP : SlowRayLabelCoefficientBounds μ child.nextPacketStop P child.flow Φ := by
    intro t ht
    obtain ⟨bounds,diffs⟩ := coeff t ht
    refine ⟨fun a => ?_,fun a b => ?_⟩
    · obtain ⟨f,g,m,mf,h⟩ := bounds a
      exact ⟨f.trans hBP,g.trans hBP,m.trans hBP,mf.trans hBP,h.trans hBP⟩
    · obtain ⟨f,g,m,mf,h⟩ := diffs a b
      have le := mul_le_mul_of_nonneg_right hBP (norm_nonneg (b-a))
      exact ⟨f.trans le,g.trans le,m.trans le,mf.trans le,h.trans le⟩
  let Q := fixedTransverseFrame m₀ hn
  let F := velocityJacobian X (L,0)
  let G := inverseFlowJacobian X (L,0)
  let Y := F (Q ξ)
  have last := mul_le_mul_of_nonneg_left (window.advance.le.trans window.target_before_stop.le) hμ.le
  have rates := history.2.2.1
  have unit := (rates.2.2 (0:Space) L ⟨hL.le,le_rfl⟩).1
  have recover : G Y = Q ξ := congrArg (fun mat : Space →L[ℝ] Space => mat (Q ξ)) (Ring.inverse_mul_cancel F unit)
  have hG : ‖G‖ ≤ B₀ := ((coeff L ⟨hL.le,last⟩).1 0).2.1
  have hY : ‖Y‖ ≤ K := amplitude.endpoint_size.trans (div_le_self hK oneA)
  have coord : ‖ξ‖ ≤ P := calc
    _ = ‖G Y‖ := by rw [recover,Q.norm_map]
    _ ≤ B₀*K := (G.le_opNorm Y).trans (mul_le_mul hG hY (norm_nonneg Y) hB)
    _ ≤ P := by change B₀*K ≤ 2+B₀*(1+K)+A; linarith only [hB,hA]
  exact ⟨hp,coeffP,coord,fun a => closed_slow_ray_history_amplitude_bound hL last past hp htime rates
    history.1 coeffP hn ξ coord a (u a) (amplitude.path a).2,
    closed_slow_ray_history_label_comparison hL last past hp htime rates history.1 coeffP hn ξ coord u
      (fun a => (amplitude.path a).2)⟩

/-- Advected phase and normal in Eulerian coordinates, together with
their exact gradients on the closed time faces. -/
def OuterPacketMaterialPhase {μ z : ℝ} {n : ℕ} (child : ExactOuterLayer μ z n)
    (Φ : ℝ → Space ≃ₜ Space) (m₀ : Space) : Prop :=
  let I := Icc (0:ℝ) child.nextPacketStop
  let slab := I ×ˢ (univ : Set Space)
  let Y (p : SpaceTime) := (Φ p.1).symm p.2
  let φ (p : SpaceTime) := innerSL ℝ m₀ (Y p)
  let m (p : SpaceTime) := (velocityJacobian Y p).adjoint m₀
  ContDiffOn ℝ ∞ φ slab ∧ ContDiffOn ℝ ∞ m slab ∧
    EqOn (fun p => fderivWithin ℝ φ slab p (1,child.flow.v p.1 p.2)) 0 slab ∧
    (∀ p ∈ slab, m p ≠ 0) ∧
    ∀ (t : I) (a : Space), φ (t,0) = 0 ∧ φ (t,Φ t a) = innerSL ℝ m₀ a ∧
      HasFDerivAt (fun y => φ (t,y)) (innerSL ℝ (m (t,a))) a ∧
      m (t,Φ t a) = transportedPhaseCovector (slowParticleMap μ Φ) m₀ (μ*t,a)

theorem OuterParentOnNextWindow.material_phase {μ z U R B Cnext : ℝ}
    {n : ℕ} {child : ExactOuterLayer μ z n} {Φ : ℝ → Space ≃ₜ Space}
    (window : OuterParentOnNextWindow child U R B Cnext Φ) (hμ : 0 < μ) {m₀ : Space} (hn : m₀ ≠ 0)
    (origin : ∀ t ∈ Icc (0:ℝ) child.nextPacketStop, (Φ t).symm 0 = 0) :
    OuterPacketMaterialPhase child Φ m₀ := by
  obtain ⟨phase,normal,label,dφ,read,material,nonzero⟩ := window.particles.material_phase_on_closed_slab Φ
    window.solves.positiveTime window.forward window.inverse m₀
  refine ⟨phase,normal,material,nonzero hn,fun t a => ⟨?_,label t a,dφ t a,(read t a).trans ?_⟩⟩
  · change innerSL ℝ m₀ ((Φ t).symm 0) = 0
    rw [origin t t.property,map_zero]
  · have sameJac : velocityJacobian (slowParticleMap μ Φ) (μ*t,a) = velocityJacobian (fun w => Φ w.1 w.2) (t,a) := by
      change fderiv ℝ (fun x => Φ ((μ*(t:ℝ))/μ) x) a = _
      rw [mul_div_cancel_left₀ _ hμ.ne']
      rfl
    simp only [transportedPhaseCovector,inverseFlowJacobian,sameJac]

/-- Recover the smooth initial label trace from this family's own
variational history, then use its physical-time ODE through both closed faces. -/
theorem IsOuterPacketAmplitudeFamily.smooth_material_amplitude
    {μ z U R B Cnext CH seedTime absolute : ℝ} {n : ℕ} {child : ExactOuterLayer μ z n}
    {Φ : ℝ → Space ≃ₜ Space} {hL : 0 < μ*child.target} {m₀ : Space} {hn : m₀ ≠ 0}
    {ξ : EuclideanSpace ℝ (Fin 2)} {u : Space → ℝ → Space}
    (amplitude : IsOuterPacketAmplitudeFamily child Φ CH hL m₀ hn ξ u)
    (history : OuterPacketPositiveRayHistory child seedTime absolute Φ)
    (window : OuterParentOnNextWindow child U R B Cnext Φ) (hμ : 0 < μ) (phase : OuterPacketMaterialPhase child Φ m₀) :
    let T := child.nextPacketStop
    let I := Icc (0:ℝ) T
    let slab := I ×ˢ (univ : Set Space)
    let X (p : SpaceTime) := Φ p.1 p.2
    let Y (p : SpaceTime) := (Φ p.1).symm p.2
    let m (p : SpaceTime) := (velocityJacobian Y p).adjoint m₀
    let w (a : Space) (t : ℝ) := u a (μ*t)
    ContDiffOn ℝ ∞ (fun p : SpaceTime => w p.2 p.1) slab ∧
      ∀ (t : I) (a : Space), ⟪m (t,X (t,a)),w a t⟫_ℝ = 0 ∧ HasDerivWithinAt (w a)
        (amplitudeRhs (velocityJacobian (Function.uncurry child.flow.v) (t,X (t,a))) (m (t,X (t,a))) (w a t)) I t := by
  intro T I slab X Y m w
  let L := μ*child.target
  let v := Function.uncurry child.flow.v
  let rs (p : SpaceTime) : SpaceTime := (p.1/μ,p.2)
  let lift := flowLift X
  let M (p : SpaceTime) := velocityJacobian v (lift p)
  let cov := m ∘ lift
  have hT := window.solves.positiveTime
  have last := mul_le_mul_of_nonneg_left (window.advance.le.trans window.target_before_stop.le) hμ.le
  have hrs : ContDiff ℝ ∞ rs := (contDiff_fst.div_const μ).prodMk contDiff_snd
  have hMap : MapsTo rs (Icc 0 L ×ˢ (univ : Set Space)) slab := fun p hp =>
    ⟨⟨div_nonneg hp.1.1 hμ.le,(div_le_iff₀ hμ).mpr ((hp.1.2.trans last).trans_eq (mul_comm μ T))⟩,mem_univ _⟩
  have hV : ContDiffOn ℝ ∞ v slab := window.smooth.fst
  have hp : 0 < outerPacketLowLabelCost μ (outerFastScale z (n+1)) Cnext := by
    unfold outerPacketLowLabelCost; positivity [inv_pos.mpr hμ]
  obtain ⟨Q,_,W,hQ,_,hW,_,read⟩ := exists_slow_ray_smooth_history_trace hL last hp history.2.2.1 history.1
    (window.low_label_coefficients hμ) hn ξ u (window.forward.comp hrs.contDiffOn hMap)
    ((contDiffOn_const (c := μ⁻¹)).smul (hV.comp hrs.contDiffOn hMap)) (fun a => (amplitude.path a).2)
  let base := leftEndpoint hL.le
  have initRead : (fun a => w a 0) = fun a => Q a base (W a base) := by
    funext a
    change u a (μ*0) = Q a base (W a base)
    rw [mul_zero]
    exact ((read a base).2.2.2.2.1).symm
  have initial : ContDiff ℝ ∞ (fun a => w a 0) := by
    rw [initRead]
    exact (((ContinuousMap.evalCLM ℝ base).contDiff.comp hQ).clm_apply
      ((ContinuousMap.evalCLM ℝ base).contDiff.comp hW))
  have hlift : ContDiffOn ℝ ∞ lift slab := contDiff_fst.contDiffOn.prodMk window.forward
  have maps : MapsTo lift slab slab := fun _ p => ⟨p.1,mem_univ _⟩
  have hM : ContDiffOn ℝ ∞ M slab :=
    ((profile_timeJet_spatialSliceDerivative hT isOpen_univ hV 0).1).comp hlift maps
  have relations (a : Space) (t : I) :
      ⟪cov (t,a),w a t⟫_ℝ = 0 ∧ HasDerivWithinAt (w a) (amplitudeRhs (M (t,a)) (cov (t,a)) (w a t)) I t := by
    have ts : μ*(t:ℝ) ∈ Icc 0 (μ*T) := ⟨mul_nonneg hμ.le t.property.1,mul_le_mul_of_nonneg_left t.property.2 hμ.le⟩
    have normal : cov (t,a) = transportedPhaseCovector (slowParticleMap μ Φ) m₀ (μ*t,a) := (phase.2.2.2.2 t a).2.2.2
    have sameM : μ • slowParticleVelocityGradient μ child.flow Φ (μ*t,a) = M (t,a) := by
      rw [slowParticleVelocityGradient_eq_scaled,smul_smul,mul_inv_cancel₀ hμ.ne',one_smul,mul_div_cancel_left₀ _ hμ.ne']
      rfl
    have own := (amplitude.path a).1 (μ*t) ts
    have dtime : HasDerivAt (fun s : ℝ => μ*s) μ (t:ℝ) := by
      simpa only [id_eq,mul_one] using (hasDerivAt_id (t:ℝ)).const_mul μ
    have d := own.2.2.1.scomp (t:ℝ) dtime
    rw [← amplitudeRhs_scale_matrix,sameM] at d
    change HasDerivAt (w a) (amplitudeRhs (M (t,a))
      (transportedPhaseCovector (slowParticleMap μ Φ) m₀ (μ*t,a)) (w a t)) (t:ℝ) at d
    rw [← normal] at d
    exact ⟨normal.symm ▸ own.2.2.2,d.hasDerivWithinAt⟩
  exact ⟨closed_amplitude_contDiffOn_of_initial_label hT M cov w hM (phase.2.1.comp hlift maps)
    (fun p hp => phase.2.2.2.1 _ (maps hp)) initial (fun a t => (relations a t).2),
    fun t a => relations a t⟩

end ChaplyginBlowup.Seed
