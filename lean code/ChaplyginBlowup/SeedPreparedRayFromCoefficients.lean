import ChaplyginBlowup.SeedLeadingRayResidualReadout
import ChaplyginBlowup.SeedActualFiniteProfileCone
import ChaplyginBlowup.SeedRayCoefficientGevrey

/-! On any prepared history, vanishing of its actual coefficients at zero
and one, together with its own second sound component, gives the first ray
law. This identifies the ray without selecting another finite history. -/
noncomputable section
open Set Filter ContinuousLinearMap InnerProductSpace
open scoped Topology ContDiff RealInnerProductSpace
namespace ChaplyginBlowup.Seed
open Acoustic Ray Angle

private theorem angle_profile_nonzero {ν : ℝ} (hn : 0 < ν) (h1 : ν ≤ 1) :
    ∃ θ, Angle.profile ν θ ≠ 0 := by
  by_contra! all
  have eq : Angle.profile ν = (0 : ℝ → ℝ) := funext all
  have d := Angle.profile_slope_zero hn h1
  rw [eq,deriv_zero] at d
  exact (inv_ne_zero hn.ne') d.symm

set_option maxHeartbeats 3500000 in
theorem PreparedFiniteSeedHistory.first_ray_from_coefficients
    {X₀ τ μ speed A Q At Qt B R P r H Ht : ℝ} {N : ℕ} {w : Flow}
    {φ : SpaceTime → ℝ} {m a : SpaceTime → Space} {P₂ : SoundProfile} {V : ℕ → SoundProfile} {K : Set Space}
    (data : PreparedFiniteSeedHistory X₀ τ μ speed A Q At Qt B R P r H Ht N w φ m a P₂ V K)
    (scale : 2 ≤ X₀) (hτ : 0 < τ) (hμ : 0 < μ) (hN : 2 ≤ N) :
    let S := Icc (0:ℝ) (τ/μ) ×ˢ (univ : Set Space)
    (∀ x, a (0,x) = (μ*(X₀^10)⁻¹*SpatialCutoff.χ₀ (X₀^1000 • x)) • axis 1) ∧
    ∀ z ∈ S, ⟪m z,a z⟫_ℝ = 0 ∧ fderivWithin ℝ a S z (1,w.v z.1 z.2) =
      amplitudeRhs (fderiv ℝ (w.v z.1) z.2) (m z) (a z) := by
  intro S
  let T := τ/μ
  let O := Ioo (0:ℝ) T ×ˢ (univ : Set Space)
  let W (z : SpaceTime) : SoundState := (w.v z.1 z.2,(w.ρ z.1 z.2)⁻¹)
  let v (z : SpaceTime) := (W z).fst
  let c (z : SpaceTime) := (W z).snd
  let ν := angularWidth X₀
  let f := Angle.profile ν
  have hn : 0 < ν := inv_pos.mpr (pow_pos (zero_lt_two.trans_le scale) _)
  have h1 : ν ≤ 1 := inv_le_one_of_one_le₀ (one_le_pow₀ (one_le_two.trans scale))
  obtain ⟨θ,dθ⟩ := angle_profile_nonzero hn h1
  have fθ : f θ ≠ 0 := dθ
  have sf : Continuous f := (Angle.profile_smooth hn h1).continuous
  have hT : 0 < T := div_pos hτ hμ
  have sub : O ⊆ S := prod_mono Ioo_subset_Icc_self Subset.rfl
  have dense : S ⊆ closure O := by
    simp only [O,S,T,closure_prod_eq,closure_Ioo hT.ne,closure_univ,Subset.rfl]
  have op : IsOpen O := isOpen_Ioo.prod isOpen_univ
  obtain ⟨_,_,⟨_,_,_,_,_,_,_,density,_⟩,_,_,_,sw,sφ,sm,sa,_,_,geo,_,_,_,sc,col,one,ini,_,_,_,_,_,_,reg,coeff⟩ := data
  have c0 (z : SpaceTime) (hz : z ∈ S) : c z ≠ 0 :=
    inv_ne_zero ((by norm_num : (0:ℝ) < 1/2).trans_le (density ⟨z.1,hz.1⟩ z.2).1).ne'
  have interior (z : SpaceTime) (hz : z ∈ O) :
      ⟪m z,a z⟫_ℝ = 0 ∧ fderivWithin ℝ a S z (1,v z) = amplitudeRhs (velocityJacobian v z) (m z) (a z) := by
    have near : S ∈ 𝓝 z := mem_of_superset (op.mem_nhds hz) sub
    have dφ := (sφ.contDiffAt near).differentiableAt (by simp)
    have da := (sa.contDiffAt near).differentiableAt (by simp)
    have dW := (sw.contDiffAt near).differentiableAt (by simp)
    have dx (j : ℕ) (hj : j ∈ Finset.Icc 1 N) (q : ℝ) : DifferentiableAt ℝ (V j) (z,q) :=
      ((reg j hj).1.contDiffAt (prod_mem_nhds near Filter.univ_mem)).differentiableAt (by simp)
    have grad : spatialGradient φ z = m z :=
      (spatialGradient_slice dφ).trans (geo z (sub hz)).1.symm
    have ph : materialDerivative v φ z = 0 := by
      have h := (geo z (sub hz)).2.2
      rw [fderivWithin_of_mem_nhds near] at h
      exact h
    have oneMem : 1 ∈ Finset.Icc 1 N := Finset.mem_Icc.mpr ⟨le_rfl,by omega⟩
    have twoMem : 2 ∈ Finset.Icc 1 N := Finset.mem_Icc.mpr ⟨by decide,hN⟩
    have der₁ := profileAngleDerivative_at_slice (dx 1 oneMem 0)
    have form₁ (q : ℝ) : V 1 (z,q) = (f q • a z,0) := congrFun one (z,q)
    have derf := (Angle.profile_hasDerivAt hn h1 0).deriv.symm.trans (Angle.profile_slope_zero hn h1)
    have first : profileAngleDerivative (V 1) (z,0) = (ν⁻¹ • a z,0) := by
      rw [show (fun q => V 1 (z,q)) = (fun q => (f q • a z,(0:ℝ))) from funext form₁] at der₁
      have fd : HasDerivAt f ν⁻¹ 0 := derf ▸ Angle.profile_hasDerivAt hn h1 0
      exact der₁.deriv.symm.trans ((fd.smul_const (a z)).prodMk (hasDerivAt_const 0 (0:ℝ))).deriv
    have perp := leading_profile_perpendicular_of_zero_coefficient (V := V) (by omega : 1 ≤ N)
      dφ ph (c0 z (sub hz)) (inv_ne_zero hn.ne') first (coeff 0 (by omega) ⟨hz,mem_univ _⟩)
    let d := 2*⟪m z,velocityJacobian v z (a z)⟫_ℝ/(c z*‖m z‖^2)
    have form (q : ℝ) : (V 2 (z,q)).snd =
        d*normalizedPrimitive Angle.period f q + ((V 2 (z,0)).snd-(P₂ (z,0)).snd) := by
      have eq := col z q
      rw [sc (z,q) ⟨sub hz,mem_univ _⟩] at eq
      change (V 2 (z,q)).snd-d*normalizedPrimitive Angle.period f q = _ at eq
      linarith only [eq]
    have der₂ := (profileAngleDerivative_at_slice (dx 2 twoMem θ)).snd
    have sd : (profileAngleDerivative (V 2) (z,θ)).snd = d*f θ := by
      change HasDerivAt (fun q => (V 2 (z,q)).snd) _ θ at der₂
      rw [funext form] at der₂
      exact der₂.deriv.symm.trans
        (((normalizedPrimitive_hasDerivAt Angle.period sf θ).const_mul d).add_const _).deriv
    have geom := leading_ray_of_first_order_coefficient (N := N) (by omega)
      dW dφ da (dx 1 oneMem θ) ph (c0 z (sub hz)) fθ perp one
      (by rw [grad]; exact sd) (coeff 1 (by omega) ⟨hz,mem_univ _⟩)
    rw [grad] at perp geom
    exact ⟨perp,by rw [fderivWithin_of_mem_nhds near]; exact geom⟩
  have unique : UniqueDiffOn ℝ S := (uniqueDiffOn_Icc hT).prod uniqueDiffOn_univ
  have sj := (closedSlab_spatialJacobian_time_derivative hT sw.fst).1
  have m0 (z : SpaceTime) (hz : z ∈ S) := (geo z hz).2.1
  have inv : ContDiffOn ℝ ∞ (fun z => (‖m z‖^2)⁻¹) S :=
    (sm.norm_sq (𝕜 := ℝ)).inv (fun z hz => pow_ne_zero _ (norm_ne_zero_iff.mpr (m0 z hz)))
  have kr : ContinuousOn (fun z => amplitudeRhs (velocityJacobian v z) (m z) (a z)) S := by
    let j : SpaceTime → Space := fun z => velocityJacobian v z (a z)
    have js : ContDiffOn ℝ ∞ j S := sj.clm_apply sa
    have s := js.neg.add ((((contDiffOn_const (c := (2:ℝ))).mul (sm.inner ℝ js)).mul inv).smul sm)
    apply s.continuousOn.congr
    intro z _
    change -(velocityJacobian v z (a z))+(2*⟪m z,velocityJacobian v z (a z)⟫_ℝ/‖m z‖^2) • m z =
      -(velocityJacobian v z (a z))+(2*⟪m z,velocityJacobian v z (a z)⟫_ℝ*(‖m z‖^2)⁻¹) • m z
    rw [div_eq_mul_inv]
  have d := ((sa.fderivWithin unique (m := ∞) (by simp)).clm_apply
    ((contDiffOn_const (c := (1:ℝ))).prodMk sw.fst)).continuousOn
  have all1 : EqOn (fun z => ⟪m z,a z⟫_ℝ) 0 S := EqOn.of_subset_closure
    (fun z hz => (interior z hz).1) (sm.inner ℝ sa).continuousOn continuousOn_const sub dense
  have all2 : EqOn (fun z => fderivWithin ℝ a S z (1,v z))
      (fun z => amplitudeRhs (velocityJacobian v z) (m z) (a z)) S :=
    EqOn.of_subset_closure (fun z hz => (interior z hz).2) d kr sub dense
  refine ⟨?_,fun z hz => ⟨all1 hz,all2 hz⟩⟩
  intro x
  apply smul_right_injective Space fθ
  have h := congrArg Prod.fst ((congrFun one ((0,x),θ)).symm.trans (ini x θ))
  change f θ • a (0,x) = ((μ*(X₀^10)⁻¹*SpatialCutoff.χ₀ (X₀^1000 • x))*f θ) • axis 1 at h
  change f θ • a (0,x) = f θ • ((μ*(X₀^10)⁻¹*SpatialCutoff.χ₀ (X₀^1000 • x)) • axis 1)
  rw [h,smul_smul,mul_comm (f θ)]

end ChaplyginBlowup.Seed
