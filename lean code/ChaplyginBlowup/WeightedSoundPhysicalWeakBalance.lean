import ChaplyginBlowup.SoundSpeedWeakBalance
import ChaplyginBlowup.OriginalMomentumCoordinateBalance
import ChaplyginBlowup.WeakBalanceCoefficient

/-! The physical right-inverse trace is conjugated by the time-independent
weight. Its actual weak flux and source retain the weight derivative. -/

noncomputable section

open Set Filter MeasureTheory ContinuousLinearMap InnerProductSpace
open scoped ContDiff ENNReal RealInnerProductSpace
namespace ChaplyginBlowup.Acoustic

/-- The precise weak conjugation of a scalar conservation equation. -/
theorem WeakBalanceOn.conjugatingWeight {I : Set ℝ} (hI : IsOpen I)
    {u b : SpaceTime → ℝ} {A : SpaceTime → Space} (h : WeakBalanceOn I u A b)
    (a R : ℝ) :
    let χ (z : SpaceTime) := conjugatingWeight a R z.2
    let g (z : SpaceTime) := conjugatingLogGradient a R z.2
    WeakBalanceOn I (fun z => χ z*u z) (fun z => χ z • A z)
      (fun z => χ z*b z-⟪g z,χ z • A z⟫) := by
  intro χ g
  have hχ : ContDiff ℝ ∞ χ := (conjugatingWeight_contDiff a R).comp contDiff_snd
  have hTime (z : SpaceTime) : timePartial χ z = 0 := by
    change fderiv ℝ χ z (1,0) = 0
    rw [fderiv_spatial_conjugatingWeight]
    simp
  have hGrad (z : SpaceTime) : spatialGradient χ z = χ z • g z := by
    apply ext_inner_right ℝ
    intro e
    rw [spatialGradient_inner (hχ.differentiable (by simp) z),
      fderiv_spatial_conjugatingWeight,real_inner_smul_left]
  have hSrc : (fun z => χ z*b z+timePartial χ z*u z-⟪spatialGradient χ z,A z⟫) =
      (fun z => χ z*b z-⟪g z,χ z • A z⟫) := by
    funext z
    rw [hTime,hGrad,zero_mul,add_zero,real_inner_smul_left,real_inner_smul_right]
  rw [← hSrc]
  exact h.mul_coefficient hI hχ.contDiffOn

set_option maxHeartbeats 6100000 in
/-- The same weighted scalar and velocity used by the physical right inverse,
with all source terms including the exact spatial weight contribution. -/
theorem IsWeakChaplyginPair.weightedSoundSpeed_weakBalance {T a R : ℝ}
    {c p f : SpaceTime → ℝ} {v w F : SpaceTime → Space}
    (hPair : IsWeakChaplyginPair T c v (fun z => (c z)⁻¹^2*f z) F p w)
    (hc : ContDiffOn ℝ 1 c (Prod.fst ⁻¹' Ioo 0 T))
    (hc₀ : ∀ z : SpaceTime, z.1 ∈ Ioo 0 T → c z ≠ 0)
    (hp : LocallyIntegrableOn p (Prod.fst ⁻¹' Ioo 0 T) volume)
    (hFlux : LocallyIntegrableOn (fun z => vectorFlux (c z) (v z) (w z) (p z))
      (Prod.fst ⁻¹' Ioo 0 T) volume)
    (hSource : LocallyIntegrableOn (fun z => (c z)⁻¹^2*f z+
      2*(spatialDivergence v z-materialDerivative v c z/c z)*p z)
      (Prod.fst ⁻¹' Ioo 0 T) volume) :
    let χ (z : SpaceTime) := conjugatingWeight a R z.2
    let g (z : SpaceTime) := conjugatingLogGradient a R z.2
    let S (z : SpaceTime) := χ z*(c z^2*p z)
    let W (z : SpaceTime) := χ z • w z
    let V (z : SpaceTime) := c z • W z-S z • v z
    WeakBalanceOn (Ioo 0 T) S V (fun z => χ z*f z+
      2*(spatialDivergence v z*S z-⟪spatialGradient c z,W z⟫)-⟪g z,V z⟫) := by
  intro χ g S W V
  have h := (hPair.soundSpeed_weakBalance hc hc₀ hp hFlux hSource).conjugatingWeight isOpen_Ioo a R
  have hV : (fun z => χ z • (c z • w z-(c z^2*p z) • v z)) = V := by
    funext z
    simp only [V,S,W,smul_sub,smul_smul,mul_comm (χ z) (c z)]
  have hEq : (fun z => χ z*(f z+
          2*(spatialDivergence v z*(c z^2*p z)-⟪spatialGradient c z,w z⟫))-⟪g z,V z⟫) =
        (fun z => χ z*f z+2*(spatialDivergence v z*S z-⟪spatialGradient c z,W z⟫)-⟪g z,V z⟫) := by
    funext z
    simp only [S,W,real_inner_smul_right]
    ring
  refine h.congr_slab EventuallyEq.rfl (EventuallyEq.of_eq hV) ?_
  apply Eventually.of_forall
  intro z
  change χ z*(f z+2*(spatialDivergence v z*(c z^2*p z)-⟪spatialGradient c z,w z⟫)) -
    ⟪g z,χ z • (c z • w z-(c z^2*p z) • v z)⟫ = _
  rw [congrFun hV z]
  exact congrFun hEq z

set_option maxHeartbeats 6500000 in
/-- The momentum component of the same weighted physical right inverse.
The true pressure component is `c*S` and the flux contributes its exact
weight derivative to the source. -/
theorem IsWeakLinearMomentum.weightedCoordinate_weakBalance {T a R : ℝ}
    {c p : SpaceTime → ℝ} {v w F : SpaceTime → Space}
    (h : IsWeakLinearMomentum T c v F w p)
    (hv : ContDiffOn ℝ 2 v (slabInterior T))
    (hV : MemLp v ⊤ (slabVolume T))
    (hM : MemLp (velocityJacobian v) ⊤ (slabVolume T))
    (hw : MemLp w 2 (slabVolume T)) (hF : MemLp F 2 (slabVolume T))
    (hp : MemLp (fun z => c z^3*p z) 2 (slabVolume T)) (i : Fin 3) :
    let χ (z : SpaceTime) := conjugatingWeight a R z.2
    let g (z : SpaceTime) := conjugatingLogGradient a R z.2
    let S (z : SpaceTime) := χ z*(c z^2*p z)
    let W (z : SpaceTime) := χ z • w z
    let A (z : SpaceTime) := (c z*S z) • axis i-W z i • v z
    WeakBalanceOn (Ioo 0 T) (fun z => W z i) A
      (fun z => χ z*F z i-(velocityJacobian v z (W z)) i+
        spatialDivergence v z*W z i-⟪g z,A z⟫) := by
  intro χ g S W A
  have hEq := (h.coordinate_weakBalance hv hV hM hw hF hp i).conjugatingWeight isOpen_Ioo a R
  have hA (z : SpaceTime) : χ z • ((c z^3*p z) • axis i-w z i • v z) = A z := by
    simp only [A,W,smul_sub,smul_smul,PiLp.smul_apply,smul_eq_mul]
    have he : χ z*(c z^3*p z) = c z*S z := by dsimp only [S]; ring
    rw [he]
  refine hEq.congr_slab ?_ (Eventually.of_forall hA) ?_
  · exact Eventually.of_forall fun z => by simp only [W,χ,PiLp.smul_apply,smul_eq_mul]
  · apply Eventually.of_forall
    intro z
    change χ z*(F z i-(velocityJacobian v z (w z)) i+spatialDivergence v z*w z i) -
      ⟪g z,χ z • ((c z^3*p z) • axis i-w z i • v z)⟫ = _
    rw [hA]
    simp only [W,map_smul,PiLp.smul_apply,smul_eq_mul]
    ring

end ChaplyginBlowup.Acoustic
