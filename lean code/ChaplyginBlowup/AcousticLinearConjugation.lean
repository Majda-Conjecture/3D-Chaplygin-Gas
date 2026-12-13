import ChaplyginBlowup.AcousticWeightedForces

/-! Derive the weighted scalar acoustic equation from the unweighted linearized mass equation.
Compute the derivatives of the weight, its logarithmic gradient, and the divergence terms directly. -/

noncomputable section

open Set ContinuousLinearMap
open scoped ContDiff RealInnerProductSpace

namespace ChaplyginBlowup.Acoustic

theorem conjugatingWeight_fderiv_apply (a R : ℝ) (x y : Space) :
    fderiv ℝ (conjugatingWeight a R) x y =
      conjugatingWeight a R x * ⟪conjugatingLogGradient a R x,y⟫ := by
  have hp := (conjugatingWeight_pos a R x).ne'
  have hw := (conjugatingWeight_contDiff a R).differentiable (by simp) x
  have hd := hw.hasFDerivAt.log hp
  unfold conjugatingLogGradient
  rw [inner_gradient_left, hd.fderiv, smul_apply, smul_eq_mul, ← mul_assoc, mul_inv_cancel₀ hp, one_mul]

theorem fderiv_spatial_conjugatingWeight (a R : ℝ) (z d : SpaceTime) :
    fderiv ℝ (fun w : SpaceTime => conjugatingWeight a R w.2) z d =
      conjugatingWeight a R z.2 * ⟪conjugatingLogGradient a R z.2,d.2⟫ := by
  have h : HasFDerivAt (fun w : SpaceTime => conjugatingWeight a R w.2)
      ((fderiv ℝ (conjugatingWeight a R) z.2).comp (snd ℝ ℝ Space)) z :=
    (((conjugatingWeight_contDiff a R).differentiable (by simp) z.2).hasFDerivAt.comp z
      (snd ℝ ℝ Space).hasFDerivAt)
  rw [h.fderiv]
  exact conjugatingWeight_fderiv_apply a R z.2 d.2

def materialDerivative {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    (v : SpaceTime → Space) (u : SpaceTime → E) (z : SpaceTime) : E :=
  fderiv ℝ u z (1,v z)

/-- The extra transport term in the conjugated equation is precisely
`(v · ∇log ϖ_R) ϖ_R u`. -/
theorem materialDerivative_conjugated {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    (a R : ℝ) {v : SpaceTime → Space} {u : SpaceTime → E} {z : SpaceTime}
    (hu : DifferentiableAt ℝ u z) :
    materialDerivative v (fun w => conjugatingWeight a R w.2 • u w) z =
      conjugatingWeight a R z.2 • materialDerivative v u z +
        (conjugatingWeight a R z.2 * ⟪conjugatingLogGradient a R z.2,v z⟫) • u z := by
  have hw : DifferentiableAt ℝ (fun w : SpaceTime => conjugatingWeight a R w.2) z :=
    ((conjugatingWeight_contDiff a R).comp contDiff_snd).differentiable (by simp) z
  unfold materialDerivative
  rw [fderiv_fun_smul hw hu, add_apply, smul_apply, smulRight_apply, fderiv_spatial_conjugatingWeight]

theorem spatialGradient_conjugated (a R : ℝ) {u : SpaceTime → ℝ} {z : SpaceTime}
    (hu : DifferentiableAt ℝ u z) :
    spatialGradient (fun w => conjugatingWeight a R w.2 * u w) z =
      conjugatingWeight a R z.2 • spatialGradient u z +
        (conjugatingWeight a R z.2 * u z) • conjugatingLogGradient a R z.2 := by
  have hw : DifferentiableAt ℝ (fun w : SpaceTime => conjugatingWeight a R w.2) z :=
    ((conjugatingWeight_contDiff a R).comp contDiff_snd).differentiable (by simp) z
  have hwu : DifferentiableAt ℝ (fun w : SpaceTime => conjugatingWeight a R w.2 * u w) z :=
    hw.mul hu
  apply ext_inner_right ℝ
  intro y
  rw [spatialGradient_inner hwu, inner_add_left, real_inner_smul_left,
    real_inner_smul_left, spatialGradient_inner hu, fderiv_fun_mul hw hu, add_apply,
    smul_apply, smul_apply, fderiv_spatial_conjugatingWeight]
  simp only [smul_eq_mul]
  ring

/-- The weighted linear momentum equation retains the actual material
derivative and the two correction terms from the spatial weight. -/
theorem conjugated_linear_momentum {O : Set SpaceTime} (hO : IsOpen O)
    (a R : ℝ) {c r : SpaceTime → ℝ} {v w F : SpaceTime → Space}
    (hc : ContDiffOn ℝ ∞ c O) (hr : ContDiffOn ℝ ∞ r O) (hw : ContDiffOn ℝ ∞ w O) :
    let wt := fun z : SpaceTime => conjugatingWeight a R z.2
    let g := fun z : SpaceTime => conjugatingLogGradient a R z.2
    let V := fun z => wt z • w z
    let p := fun z => -(wt z*r z)
    EqOn (fun z => materialDerivative v w z + velocityJacobian v z (w z) +
      spatialGradient (fun y => (c y)^3*r y) z) F O →
    EqOn (fun z => materialDerivative v V z + velocityJacobian v z (V z) -
      spatialGradient (fun y => (c y)^3*p y) z) (fun z =>
        wt z • F z + ⟪v z,g z⟫ • V z - ((c z)^3*p z) • g z) O := by
  intro wt g V p hEq
  let C := fun z => (c z)^3*r z
  have hC : ContDiffOn ℝ ∞ C O := (hc.pow 3).mul hr
  have hfun : (fun y => (c y)^3*p y) = fun y => -(wt y*C y) := by
    funext y
    change (c y)^3 * (-(wt y*r y)) = -(wt y*((c y)^3*r y))
    ring
  intro z hz
  have hdw := (hw.contDiffAt (hO.mem_nhds hz)).differentiableAt (by simp)
  have hdC := (hC.contDiffAt (hO.mem_nhds hz)).differentiableAt (by simp)
  have hV : materialDerivative v V z =
      wt z • materialDerivative v w z + ⟪v z,g z⟫ • V z := by
    have hh := materialDerivative_conjugated a R (v := v) hdw
    change materialDerivative v V z = _
    rw [hh]
    change wt z • materialDerivative v w z + (wt z*⟪g z,v z⟫) • w z =
      wt z • materialDerivative v w z + ⟪v z,g z⟫ • (wt z • w z)
    rw [smul_smul,mul_comm (wt z),real_inner_comm (g z) (v z)]
  have hgrad : spatialGradient (fun y => (c y)^3*p y) z =
      -(wt z • spatialGradient C z + (wt z*C z) • g z) := by
    have e : spatialGradient (fun y => -(wt y*C y)) z =
        -spatialGradient (fun y => wt y*C y) z := by
      simp only [spatialGradient,fderiv_fun_neg,map_neg]
    rw [hfun, e]
    exact congrArg Neg.neg (spatialGradient_conjugated a R hdC)
  change materialDerivative v V z + velocityJacobian v z (V z) -
    spatialGradient (fun y => (c y)^3*p y) z = wt z • F z + ⟪v z,g z⟫ • V z - ((c z)^3*p z) • g z
  rw [hV,show velocityJacobian v z (V z) = wt z • velocityJacobian v z (w z) from map_smul _ _ _,
    hgrad,congrFun hfun z]
  have he : materialDerivative v w z + velocityJacobian v z (w z) + spatialGradient C z = F z := hEq hz
  rw [← he]
  simp only [sub_neg_eq_add, neg_smul, smul_add]
  abel

set_option maxHeartbeats 1300000 in
/-- The exact weighted form of the linear mass equation in the original
density variable, with the acoustic sign convention `p = -ϖ_R r`. -/
theorem conjugated_linear_density_balance {O : Set SpaceTime} (hO : IsOpen O)
    (a R : ℝ) {c r f γ : SpaceTime → ℝ} {v w : SpaceTime → Space}
    (hc : ContDiffOn ℝ ∞ c O) (hc₀ : ∀ z ∈ O, c z ≠ 0)
    (hr : ContDiffOn ℝ ∞ r O) (hv : ContDiffOn ℝ ∞ v O) (hw : ContDiffOn ℝ ∞ w O) :
    let ρ := fun z => (c z)⁻¹
    let wt := fun z : SpaceTime => conjugatingWeight a R z.2
    let g := fun z : SpaceTime => conjugatingLogGradient a R z.2
    let J := fun z => ρ z • w z + r z • v z
    let p := fun z => -(wt z * r z)
    let V := fun z => wt z • w z
    EqOn (fun z => timePartial r z + spatialDivergence J z) (fun z => -(ρ z)^2 * f z + 2 * γ z * r z) O →
    EqOn (timePartial p) (fun z => spatialDivergence (fun y => ρ y • V y - p y • v y) z +
      ((ρ z)^2 * wt z * f z - ρ z * ⟪g z,V z⟫ + (⟪v z,g z⟫ + 2*γ z)*p z)) O := by
  intro ρ wt g J p V hEq
  have hJ : ContDiffOn ℝ ∞ J O := ((hc.inv hc₀).smul hw).add (hr.smul hv)
  have eJ : EqOn (fun y => ρ y • V y - p y • v y) (fun y => wt y • J y) O := by
    intro z _
    change ρ z • (wt z • w z) - (-(wt z * r z)) • v z =
      wt z • (ρ z • w z + r z • v z)
    simp only [smul_smul,neg_smul,sub_neg_eq_add,smul_add]
    rw [mul_comm (ρ z) (wt z)]
  intro z hz
  have htime : timePartial p z = -(wt z * timePartial r z) := by
    have hwt : DifferentiableAt ℝ wt z :=
      ((conjugatingWeight_contDiff a R).comp contDiff_snd).differentiable (by simp) z
    have hrz := (hr.contDiffAt (hO.mem_nhds hz)).differentiableAt (by simp)
    change fderiv ℝ (fun y => -(wt y * r y)) z (1,0) = _
    rw [fderiv_fun_neg, fderiv_fun_mul hwt hrz, neg_apply, add_apply, smul_apply, smul_apply,
      fderiv_spatial_conjugatingWeight]
    simp [timePartial, wt]
  have hdiv : spatialDivergence (fun y => wt y • J y) z =
      wt z * spatialDivergence J z + wt z * ⟪g z,J z⟫ := by
    obtain ⟨t,x⟩ := z
    have hd : DifferentiableAt ℝ (fun y : Space => J (t,y)) x :=
      (((hJ.contDiffAt (hO.mem_nhds hz)).differentiableAt (by simp)).hasFDerivAt.comp x
        (hasFDerivAt_prodMk_right t x)).differentiableAt
    have he := (conjugatingWeight_contDiff a R).differentiable (by simp) x
    change divergence (fun y => conjugatingWeight a R y • J (t,y)) x =
      conjugatingWeight a R x * divergence (fun y => J (t,y)) x +
        conjugatingWeight a R x * ⟪conjugatingLogGradient a R x,J (t,x)⟫
    rw [divergence_scalar_velocity he hd,conjugatingWeight_fderiv_apply]
  have hinner : wt z * ⟪g z,J z⟫ = ρ z * ⟪g z,V z⟫ - ⟪v z,g z⟫ * p z := by
    change wt z * ⟪g z,ρ z • w z + r z • v z⟫ =
      ρ z * ⟪g z,wt z • w z⟫ - ⟪v z,g z⟫ * (-(wt z*r z))
    rw [inner_add_right, real_inner_smul_right, real_inner_smul_right, real_inner_smul_right,
      real_inner_comm (g z) (v z)]
    ring
  have hSolve : timePartial r z = -(ρ z)^2 * f z + 2 * γ z * r z - spatialDivergence J z :=
    eq_sub_of_add_eq (hEq hz)
  change timePartial p z = spatialDivergence (fun y => ρ y • V y - p y • v y) z + _
  rw [htime, spatialDivergence_congr hO eJ hz, hdiv, hinner, hSolve]
  dsimp only [p]
  ring

set_option maxHeartbeats 1500000 in
/-- The scalar equation used by the high-order estimate follows from the
unweighted linear equation and the actual mass-solenoidal decomposition. -/
theorem conjugated_acoustic_scalar_balance {O : Set SpaceTime} (hO : IsOpen O)
    (a R : ℝ) {c r f γ ψ : SpaceTime → ℝ} {v w u : SpaceTime → Space}
    (hc : ContDiffOn ℝ ∞ c O) (hc₀ : ∀ z ∈ O, c z ≠ 0)
    (hr : ContDiffOn ℝ ∞ r O) (hv : ContDiffOn ℝ ∞ v O) (hw : ContDiffOn ℝ ∞ w O)
    (hψ : ContDiffOn ℝ ∞ ψ O) (hu : ContDiffOn ℝ ∞ u O) :
    let ρ := fun z => (c z)⁻¹
    let wt := fun z : SpaceTime => conjugatingWeight a R z.2
    let p := fun z => -(wt z * r z)
    let q := spatialGradient ψ
    let J := fun z => ρ z • w z + r z • v z
    let G := fun z => weightedScalarBase a R c f u z + weightedScalarOperator a R c γ v z (p z,q z)
    EqOn (fun z => timePartial r z + spatialDivergence J z) (fun z => -(ρ z)^2 * f z + 2 * γ z * r z) O →
    EqOn (fun z => wt z • w z) (fun z => u z + q z) O →
    EqOn (spatialDivergence (fun z => ρ z • u z)) 0 O →
    EqOn (timePartial p) (fun z => spatialDivergence (fun y => vectorFlux (c y) (v y) (q y) (p y)) z + G z) O := by
  intro ρ wt p q J G hEq hV hu₀
  let D := fun z => vectorFlux (c z) (v z) (q z) (p z)
  have hwt : ContDiffOn ℝ ∞ wt O := ((conjugatingWeight_contDiff a R).comp contDiff_snd).contDiffOn
  have hp : ContDiffOn ℝ ∞ p O := (hwt.mul hr).neg
  have hD : ContDiffOn ℝ ∞ D O := ((hc.inv hc₀).smul (spatialGradient_contDiffOn hO hψ)).sub (hp.smul hv)
  have hρu : ContDiffOn ℝ ∞ (fun z => ρ z • u z) O := (hc.inv hc₀).smul hu
  have hFlux : EqOn (fun y => ρ y • (wt y • w y) - p y • v y) (fun y => ρ y • u y + D y) O := by
    intro z hz
    change ρ z • (wt z • w z) - p z • v z = ρ z • u z + D z
    have e : wt z • w z = u z + q z := hV hz
    rw [e,smul_add]
    change (ρ z • u z + ρ z • q z) - p z • v z = ρ z • u z + (ρ z • q z - p z • v z)
    abel
  intro z hz
  have hh := conjugated_linear_density_balance hO a R hc hc₀ hr hv hw hEq hz
  dsimp only at hh
  have hZero : spatialDivergence (fun y => ρ y • u y) z = 0 := hu₀ hz
  rw [spatialDivergence_congr hO hFlux hz,
    spatialDivergence_add ((hρu.contDiffAt (hO.mem_nhds hz)).differentiableAt (by simp))
      ((hD.contDiffAt (hO.mem_nhds hz)).differentiableAt (by simp)), hZero] at hh
  have e : wt z • w z = u z + q z := hV hz
  rw [zero_add,e,inner_add_right] at hh
  change timePartial p z = spatialDivergence D z +
    (weightedScalarBase a R c f u z + weightedScalarOperator a R c γ v z (p z,q z))
  rw [hh, weightedScalarOperator_apply]
  unfold weightedScalarBase conjugatingScalarSource
  ring

end ChaplyginBlowup.Acoustic
