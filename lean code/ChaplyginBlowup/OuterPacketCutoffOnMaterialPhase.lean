import ChaplyginBlowup.OuterPacketMaterialAmplitude
import ChaplyginBlowup.LeadingAmplitudeLiteralEulerian
import ChaplyginBlowup.SecondPacketExactCenterOnRay

/-! The actual Eulerian leading amplitude on a positive parent, with
the manuscript cutoff and the normalization at its physical next target. -/

noncomputable section
open Set ContinuousLinearMap InnerProductSpace
open scoped ContDiff NNReal RealInnerProductSpace
namespace ChaplyginBlowup.Seed
open Acoustic Ray EulerPacketNormalizedPrimary

private theorem amplitude_ne_zero_at_interior {S L t : ℝ} {M : ℝ → Space →L[ℝ] Space} {m u : ℝ → Space}
    (hM : ContinuousOn M (Icc 0 S)) (ode : ∀ r ∈ Icc 0 S, HasDerivAt u (amplitudeRhs (M r) (m r) (u r)) r)
    (old : L ∈ Icc 0 S) (initial : u L ≠ 0) (atTarget : t ∈ Ioo 0 S) : u t ≠ 0 := by
  intro zero
  obtain ⟨K,bound⟩ := isCompact_Icc.exists_bound_of_continuousOn hM
  let k : ℝ≥0 := ⟨max K 0,le_max_right _ _⟩
  have eq : EqOn u (fun _ => (0:Space)) (Icc 0 S) :=
    ODE_solution_unique_of_mem_Icc (v := fun s => amplitudeRhs (M s) (m s)) (s := fun _ => univ)
      (K := k) (fun s hs => (amplitudeRhs_lipschitz _ _
        ((bound s (Ioo_subset_Icc_self hs)).trans (le_max_left _ _))).lipschitzOnWith) atTarget
      (fun s hs => (ode s hs).continuousAt.continuousWithinAt) (fun s hs => ode s (Ioo_subset_Icc_self hs))
      (fun _ _ => mem_univ _) continuousOn_const
      (fun s _ => by simpa [amplitudeRhs] using (hasDerivAt_const s (0:Space))) (fun _ _ => mem_univ _) zero
  exact initial (eq old)

/-- The literal Eulerian wave uses one uncut amplitude, the transported
covector of one inverse flow, and the prescribed radius and shear. -/
def IsOuterPacketPhysicalWave {μ z : ℝ} {n : ℕ} (parent : ExactOuterLayer μ z n)
    (Φ : ℝ → Space ≃ₜ Space) (m₀ : Space) (u : Space → ℝ → Space) : Prop :=
  let T := parent.nextPacketStop
  let t := parent.nextPacketTarget
  let I := Icc (0:ℝ) T
  let slab := I ×ˢ (univ : Set Space)
  let Y (p : SpaceTime) := (Φ p.1).symm p.2
  let b (p : SpaceTime) := (velocityJacobian Y p).adjoint m₀
  let mTar := b (t,0)
  let uTar := u 0 (μ*t)
  let ℓ := Real.exp (-8*outerFastScale z n)
  let A := outerShearSize z (n+1)
  let α := ℓ*A/(‖mTar‖*‖uTar‖)
  let a (p : SpaceTime) := (μ*α*ManuscriptPacketCutoff.scaledSpatialCutoff ℓ (Y p)) • u (Y p) (μ*p.1)
  let v := Function.uncurry parent.flow.v
  OuterPacketMaterialPhase parent Φ m₀ ∧ ContDiffOn ℝ ∞ (fun p : SpaceTime => u p.2 (μ*p.1)) slab ∧
    0 < α ∧ α*(‖mTar‖*‖uTar‖) = ℓ*A ∧ ‖unit mTar‖ = 1 ∧ ‖unit uTar‖ = 1 ∧
    ⟪unit mTar,unit uTar⟫_ℝ = 0 ∧ ContDiffOn ℝ ∞ a slab ∧
    (∀ p ∈ slab, ⟪b p,a p⟫_ℝ = 0) ∧
    (∀ p ∈ Ioo (0:ℝ) T ×ˢ (univ : Set Space), materialDerivative v a p =
      amplitudeRhs (velocityJacobian v p) (b p) (a p)) ∧
    (∀ t ∈ I, ∀ y, a (t,Φ t y) = (μ*α*ManuscriptPacketCutoff.scaledSpatialCutoff ℓ y) • u y (μ*t)) ∧
    ∀ t ∈ I, tsupport (fun x => a (t,x)) ⊆ (Φ t : Space → Space) '' Metric.closedBall (0:Space) (3*ℓ/8)

theorem IsOuterPacketAmplitudeFamily.physical_wave
    {μ z R B Cnext Bprev cost CH seedTime absolute : ℝ} {n q : ℕ}
    {parent : ExactOuterLayer μ z n} {child : ExactOuterLayer μ z (n+1)} {Φ : ℝ → Space ≃ₜ Space}
    {hL : 0 < μ*child.target} {m₀ : Space} {hn : m₀ ≠ 0} {ξ : EuclideanSpace ℝ (Fin 2)} {u : Space → ℝ → Space}
    (amplitude : IsOuterPacketAmplitudeFamily child Φ CH hL m₀ hn ξ u)
    (history : OuterPacketPositiveRayHistory child seedTime absolute Φ)
    (window : OuterParentOnNextWindow child parent.nextPacketStop R B Cnext Φ) (hμ : 0 < μ)
    (step : ExactOuterLayerUpdate q Bprev cost parent child) :
    IsOuterPacketPhysicalWave child Φ m₀ u := by
  unfold IsOuterPacketPhysicalWave
  intro T t I slab Y b mTar uTar ℓ A α a v
  let X (p : SpaceTime) := Φ p.1 p.2
  let w (y : Space) (r : ℝ) := u y (μ*r)
  let S := μ*T
  let L := μ*child.target
  have origin := (window.center_on_physical_particles hμ step).1
  have phase := window.material_phase hμ hn (fun r hr => (origin r hr).2)
  obtain ⟨smooth,rate⟩ := amplitude.smooth_material_amplitude history window hμ phase
  have atT : t ∈ I := ⟨(window.target_pos.trans window.advance).le,window.target_before_stop.le⟩
  have htSlow : μ*t ∈ Ioo 0 S := ⟨mul_pos hμ (window.target_pos.trans window.advance),
    mul_lt_mul_of_pos_left window.target_before_stop hμ⟩
  have old : L ∈ Icc 0 S := ⟨hL.le,mul_le_mul_of_nonneg_left (window.advance.le.trans window.target_before_stop.le) hμ.le⟩
  have initial : u 0 L ≠ 0 := by
    intro zero
    have norm := amplitude.center_tangent
    change ⟪u 0 L,child.amplitudeDirection⟫_ℝ = 1 at norm
    rw [zero,inner_zero_left] at norm
    exact zero_ne_one norm
  have un : uTar ≠ 0 := amplitude_ne_zero_at_interior
    (fun r hr => (history.2.1.2.2 (0:Space) r hr).2.2.2.2.1.continuousWithinAt)
    (fun r hr => ((amplitude.path 0).1 r hr).2.2.1) old initial htSlow
  have mn : mTar ≠ 0 := phase.2.2.2.1 (t,0) ⟨atT,mem_univ _⟩
  have orth := (rate ⟨t,atT⟩ (0:Space)).1
  change ⟪b (t,Φ t 0),uTar⟫_ℝ = 0 at orth
  rw [(origin t atT).1] at orth
  have denom : 0 < ‖mTar‖*‖uTar‖ := mul_pos (norm_pos_iff.mpr mn) (norm_pos_iff.mpr un)
  have hℓ : 0 < ℓ := Real.exp_pos _
  have hα : 0 < α := div_pos (mul_pos hℓ (Real.exp_pos _)) denom
  obtain ⟨_,_,_,_,cov,_,_⟩ := window.particles.material_phase_on_closed_slab Φ window.solves.positiveTime
    window.forward window.inverse m₀
  have physicalCov (y : Space) (_ : y ∈ (univ : Set Space)) (r : ℝ) (hr : r ∈ I) :
      b (r,X (r,y)) = transportedPhaseCovector X m₀ (r,y) := cov ⟨r,hr⟩ y
  have physicalRate (y : Space) (hy : y ∈ (univ : Set Space)) (r : ℝ) (hr : r ∈ I) :
      ⟪b (r,X (r,y)),w y r⟫_ℝ = 0 ∧ HasDerivWithinAt (w y)
        (amplitudeRhs (velocityJacobian v (r,X (r,y))) (transportedPhaseCovector X m₀ (r,y)) (w y r)) I r := by
    rw [← physicalCov y hy r hr]
    exact rate ⟨r,hr⟩ y
  obtain ⟨aSmooth,tangent,material,support,along,_⟩ :=
    leadingAmplitude_eulerian_manuscriptCutoff_of_actualRay (α := α) (μ := μ) window.solves.positiveTime hℓ
      isOpen_univ (subset_univ _) X Y v b w window.particles window.inverse smooth
      (fun r _ y => (Φ r).symm_apply_apply y) (fun r _ x => (Φ r).apply_symm_apply x) physicalCov physicalRate
  refine ⟨phase,smooth,hα,div_mul_cancel₀ _ denom.ne',unit_norm mn,unit_norm un,unit_inner_zero orth,
    aSmooth,tangent,material,along,?_⟩
  intro r hr
  apply closure_minimal _ (((Φ r).isClosed_image).2 Metric.isClosed_closedBall)
  intro x hx
  let y := (Φ r).symm x
  have pre : Φ r y = x := (Φ r).apply_symm_apply x
  refine ⟨y,?_,pre⟩
  by_contra outside
  apply hx
  have zero := support r hr y outside
  change a (r,Φ r y) = 0 at zero
  rwa [pre] at zero

/-- One family supplies the measured label bounds and physical wave. -/
def OuterPacketMaterialAmplitude {μ z : ℝ} {n : ℕ} (child : ExactOuterLayer μ z n)
    (Φ : ℝ → Space ≃ₜ Space) (Cnext CH : ℝ) : Prop :=
  let L := μ*child.target
  let m₀ := particleFlowActivationCovector (slowParticleMap μ Φ) (L,0)
    (EulerPacketCrossProduct.cross child.normal child.amplitudeDirection)
  let P := outerPacketHistoryLabelCost μ z Cnext CH n
  ∃ (hL : 0 < L) (hn : m₀ ≠ 0) (ξ : EuclideanSpace ℝ (Fin 2)) (u : Space → ℝ → Space),
    IsOuterPacketAmplitudeFamily child Φ CH hL m₀ hn ξ u ∧ 2 ≤ P ∧
    SlowRayLabelCoefficientBounds μ child.nextPacketStop P child.flow Φ ∧ ‖ξ‖ ≤ P ∧
    (∀ a t, t ∈ Icc 0 L → ‖u a t‖ ≤ P^34) ∧
    (∀ a b t, t ∈ Icc 0 L → ‖u b t-u a t‖ ≤ P^34*‖b-a‖) ∧ IsOuterPacketPhysicalWave child Φ m₀ u

theorem OuterPacketMaterialAmplitude.normalized {μ z Cnext CH : ℝ} {n : ℕ} {child : ExactOuterLayer μ z n}
    {Φ : ℝ → Space ≃ₜ Space} (data : OuterPacketMaterialAmplitude child Φ Cnext CH) :
    OuterPacketNormalizedAmplitude child Φ CH := by
  obtain ⟨hL,hn,ξ,u,family,_⟩ := data
  exact ⟨hL,hn,ξ,u,family⟩

theorem OuterPacketNormalizedAmplitude.on_material_particles
    {μ z R B Cnext Bprev cost CH seedTime absolute : ℝ} {n q : ℕ}
    {parent : ExactOuterLayer μ z n} {child : ExactOuterLayer μ z (n+1)} {Φ : ℝ → Space ≃ₜ Space}
    (data : OuterPacketNormalizedAmplitude child Φ CH) (history : OuterPacketPositiveRayHistory child seedTime absolute Φ)
    (window : OuterParentOnNextWindow child parent.nextPacketStop R B Cnext Φ) (hμ : 0 < μ)
    (step : ExactOuterLayerUpdate q Bprev cost parent child)
    (oneA : 1 ≤ outerShearSize z (n+1)) (time : (μ*child.target)⁻¹ ≤ outerShearSize z (n+1))
    (past : μ*child.target ≤ 1) : OuterPacketMaterialAmplitude child Φ Cnext CH := by
  obtain ⟨hL,hn,ξ,u,family⟩ := data
  obtain ⟨hP,coeff,coord,size,diff⟩ := family.history_label_bounds history window hμ oneA time past
  exact ⟨hL,hn,ξ,u,family,hP,coeff,coord,size,diff,family.physical_wave history window hμ step⟩

end ChaplyginBlowup.Seed
