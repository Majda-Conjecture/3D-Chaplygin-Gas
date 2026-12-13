import ChaplyginBlowup.OuterSeedFirstPacketProfiles
import ChaplyginBlowup.OuterSeedFirstRayGramEvolution
import ChaplyginBlowup.OuterCenteredPacketGradient

/-! The scalar upper bound and the leading oscillatory profile share the
activation weight of the actual relative Gram evolution. -/

noncomputable section

open Set ContinuousLinearMap InnerProductSpace EulerPacketMovingFrame EulerPacketNormalizedPrimary
open scoped ContDiff

namespace ChaplyginBlowup.Ray

open TimeSobolev

/-- The geometric amplitude cap holds for the same clamped physical weight
used by the relative Gram estimate, including on the history segment. -/
theorem geometryActivationWeight_amplitude_le
    {L : Type*} {D : PhysicalGeometryData L} {F F₁ Z Z₁ : ℝ → ℝ}
    (geometry : PhysicalGeometryConclusion D F F₁ Z Z₁)
    {T μ : ℝ} (hμ : 0 ≤ μ) (hEnd : μ*T ≤ D.time D.H) (t : Icc (0:ℝ) T) :
    D.amplitude*geometryActivationWeight geometry hμ hEnd t ≤
      8*Real.exp 6*D.δ*D.hchild/D.s₀ := by
  have hStart : D.t₀ ≤ D.time D.H := by
    change D.t₀ ≤ D.t₀+(D.ε/D.a)*D.H
    exact le_add_of_nonneg_right (mul_nonneg (div_nonneg D.epsilon_pos.le D.a_pos.le) D.horizon_pos.le)
  have hTime : max D.t₀ (μ*t) ∈ Icc D.t₀ (D.time D.H) :=
    ⟨le_max_left _ _,max_le hStart ((mul_le_mul_of_nonneg_left t.property.2 hμ).trans hEnd)⟩
  change D.amplitude*Z (scaledTime D.t₀ D.a D.ε (max D.t₀ (μ*t))) ≤ _
  exact geometry.amplitude_profile _ (scaledTime_mem D.a_pos D.epsilon_pos hTime)

end ChaplyginBlowup.Ray

namespace ChaplyginBlowup.Seed

open Acoustic Ray TimeSobolev

/-- The transported oscillatory profile has a zeroth-order bound after
division by the activation factor of the actual relative evolution. -/
theorem FirstOuterRayPhysicalFlow.normalized_leading_profile_le
    {μ S ℓ K : ℝ} {v : SpaceTime → Space} (ray : FirstOuterRayPhysicalFlow μ S ℓ K v)
    (hμ : 0 < μ) (hℓ : 0 < ℓ) (hℓ₁ : ℓ ≤ 1)
    {F F₁ Z Z₁ : ℝ → ℝ}
    (geometry : PhysicalGeometryConclusion ray.data F F₁ Z Z₁)
    (hEnd : μ*(S/μ) ≤ ray.data.time ray.data.H)
    {a : SpaceTime → Space} {V : ℕ → SoundProfile} :
    let I := Icc (0:ℝ) (S/μ)
    let D := ray.data
    let α := D.amplitude
    let X (z : SpaceTime) := ray.maps z.1 z.2
    let g := geometryActivationWeight geometry hμ.le hEnd
    0 < α →
    (∀ (t : I) (y : Metric.closedBall (0:Space) ℓ),
      a (t,X (t,y)) = (μ*α*SpatialCutoff.χ₀ (ℓ⁻¹ • (y:Space))) • D.w y (μ*t)) →
    (∀ (t : I) y, y ∉ Metric.closedBall (0:Space) (ℓ/2) → ∀ θ, V 1 ((t,X (t,y)),θ) = 0) →
    V 1 = (fun w => (Angle.profile ℓ w.2 • a w.1,0)) →
    ∀ (t : I) x θ, ‖(α*g t)⁻¹ • V 1 ((t,x),θ)‖ ≤
      μ*Angle.period*(560*D.Θ^10/D.ε) := by
  intro I D α X g hα hAmp hOff hV t x θ
  have hTime : μ*(t:ℝ) ∈ Icc D.t₀ (D.time D.H) := by
    rw [ray.start]
    exact ⟨mul_nonneg hμ.le t.property.1,(mul_le_mul_of_nonneg_left t.property.2 hμ.le).trans hEnd⟩
  have hHist : D.t₀ ∈ Icc D.t₀ (D.time D.H) := ⟨le_rfl,hTime.1.trans hTime.2⟩
  have hZ₀ : physicalProfile Z D.t₀ D.a D.ε D.t₀ = 1 := by
    simpa only [physicalProfile,scaledTime,sub_self,mul_zero] using geometry.initial_values.2.2.1
  let y := (ray.maps t).symm x
  have hy : X (t,y) = x := (ray.maps t).apply_symm_apply x
  have hConst : 0 ≤ 560*D.Θ^10/D.ε := by
    exact div_nonneg (mul_nonneg (by norm_num) (pow_nonneg (zero_le_one.trans D.Theta_lower) _))
      D.epsilon_pos.le
  by_cases hY : y ∈ Metric.closedBall (0:Space) ℓ
  · let q : Metric.closedBall (0:Space) ℓ := ⟨y,hY⟩
    have hRay := geometry.tangent_propagator q (D.w q) (D.velocity_equation q)
      (D.initial_tangent q) D.t₀ (μ*t) hHist hTime hTime.1
    have hg : g t = physicalProfile Z D.t₀ D.a D.ε (μ*t) :=
      geometryActivationWeight_eq_forward geometry hμ.le hEnd t hTime.1
    have hAxis : ‖axis (1:Fin 3)‖ = 1 := by simp [axis,PiLp.norm_single]
    have hInitial : ‖D.w q D.t₀‖ = 1 := by
      change ‖ray.data.w q ray.data.t₀‖ = 1
      rw [ray.start,ray.amplitude_initial,hAxis]
    change ‖D.w q (μ*t)‖ ≤ (560*D.Θ^10/D.ε)*
      (physicalProfile Z D.t₀ D.a D.ε (μ*t)/physicalProfile Z D.t₀ D.a D.ε D.t₀)*
      ‖D.w q D.t₀‖ at hRay
    rw [← hg,hZ₀,div_one,hInitial,mul_one] at hRay
    have hPos := mul_pos hα (geometryActivationWeight_pos geometry hμ.le hEnd t)
    have hCut := SpatialCutoff.cutoff_range (ℓ⁻¹ • y)
    have hA : ‖a (t,x)‖ ≤ μ*α*((560*D.Θ^10/D.ε)*g t) := by
      rw [← hy,hAmp t q,norm_smul,Real.norm_of_nonneg (mul_nonneg (mul_nonneg hμ.le hα.le) hCut.1)]
      calc
        _ ≤ (μ*α)*‖D.w q (μ*t)‖ := mul_le_mul_of_nonneg_right
          (mul_le_of_le_one_right (mul_nonneg hμ.le hα.le) hCut.2) (norm_nonneg _)
        _ ≤ _ := mul_le_mul_of_nonneg_left hRay (mul_nonneg hμ.le hα.le)
    rw [norm_smul,Real.norm_of_nonneg (inv_nonneg.mpr hPos.le)]
    apply (inv_mul_le_iff₀ hPos).mpr
    rw [hV,Prod.norm_def,norm_zero,max_eq_left (norm_nonneg _),norm_smul,Real.norm_eq_abs]
    calc
      _ ≤ Angle.period*(μ*α*((560*D.Θ^10/D.ε)*g t)) :=
        mul_le_mul (Angle.profile_abs_le hℓ hℓ₁ θ) hA (norm_nonneg _) Angle.period_pos.le
      _ = _ := by ring
  · have hY' : y ∉ Metric.closedBall (0:Space) (ℓ/2) :=
      fun h => hY (Metric.closedBall_subset_closedBall (by linarith only [hℓ]) h)
    have hz := hOff t y hY' θ
    rw [hy] at hz
    rw [hz,smul_zero,norm_zero]
    exact mul_nonneg (mul_nonneg hμ.le Angle.period_pos.le) hConst

/-- The first physical harmonic on the actual centered ray has the
prescribed target shear. The frequency cancels against the phase
derivative at the center of the original angular profile. -/
theorem FirstOuterRayPhysicalFlow.leading_gradient_at_target
    {μ S ℓ K freq : ℝ} {v : SpaceTime → Space} (ray : FirstOuterRayPhysicalFlow μ S ℓ K v)
    (hμ : 0 < μ) (hℓ : 0 < ℓ) (hℓ₁ : ℓ ≤ 1) (hf : freq ≠ 0)
    {a : SpaceTime → Space} {V : ℕ → SoundProfile} :
    let I := Icc (0:ℝ) (S/μ)
    let D := ray.data
    let n₀ := EulerPacketCrossProduct.cross (axis 0) (axis 1)
    let Y (z : SpaceTime) := (ray.maps z.1).symm z.2
    let φ (z : SpaceTime) := innerSL ℝ n₀ (Y z)
    let t := D.targetTime/μ
    let m := D.r D.center D.targetTime
    let u := D.w D.center D.targetTime
    ContDiffOn ℝ ∞ a (I ×ˢ (univ : Set Space)) →
    (∀ (s : I) (y : Metric.closedBall (0:Space) ℓ),
      a (s,ray.maps s y) = (μ*D.amplitude*SpatialCutoff.χ₀ (ℓ⁻¹ • (y:Space))) • D.w y (μ*s)) →
    V 1 = (fun w => (Angle.profile ℓ w.2 • a w.1,0)) →
    let A := fderiv ℝ (fun x => freq⁻¹ • (V 1 (phaseGraph freq φ (t,x))).fst) 0
    t ∈ I ∧ A = (μ*D.hchild) • (innerSL ℝ (unit m)).smulRight (unit u) ∧
      ‖A‖ = μ*D.hchild := by
  intro I D n₀ Y φ t m u ha hAmp hV A
  have hTarget : D.targetTime ∈ Icc (0:ℝ) S := by
    rw [← ray.window]
    exact D.target_time_mem
  have ht : t ∈ I :=
    ⟨div_nonneg hTarget.1 hμ.le,div_le_div_of_nonneg_right hTarget.2 hμ.le⟩
  have hTime : μ*t = D.targetTime := by dsimp only [t]; field_simp
  have hx₀ : ray.maps t D.center = 0 := by rw [ray.center,ray.center_fixed ⟨t,ht⟩]
  let φ₀ (x : Space) := φ (t,x)
  let a₀ (x : Space) := a (t,x)
  obtain ⟨_,_,hPhase,hDiff,hNormal,_,_⟩ := ray.closed_material_phase n₀
  have hφ₀ : HasFDerivAt φ₀ (innerSL ℝ m) 0 := by
    have hGrad : (velocityJacobian Y (t,0)).adjoint n₀ = m := by
      have h := hNormal (⟨t,ht⟩ : I) D.center
      change (velocityJacobian Y (t,ray.maps t D.center)).adjoint n₀ =
        transportedPhaseCovector (fun z => ray.maps z.1 z.2) n₀ (t,D.center) at h
      rwa [← ray.phaseNormal ⟨t,ht⟩ D.center,hTime,hx₀] at h
    have h := hDiff (⟨t,ht⟩ : I) 0
    change HasFDerivAt φ₀ (innerSL ℝ ((velocityJacobian Y (t,0)).adjoint n₀)) 0 at h
    rwa [hGrad] at h
  have hZero : φ₀ 0 = 0 := by
    have h := hPhase (⟨t,ht⟩ : I) D.center
    change φ (t,ray.maps t D.center) = innerSL ℝ n₀ (D.center : Space) at h
    rwa [hx₀,ray.center,map_zero] at h
  have ha₀ : DifferentiableAt ℝ a₀ 0 := by
    have hCompose : ContDiffOn ℝ ∞ a₀ (univ : Set Space) :=
      ha.comp (contDiff_const.prodMk contDiff_id).contDiffOn (fun _ _ => ⟨ht,mem_univ _⟩)
    exact ((contDiffOn_univ.mp hCompose).differentiable (by simp)) 0
  obtain ⟨_,_,_,_,geometry⟩ := ray.geometry
  have he : D.targetSize = ‖m‖*‖u‖ := rfl
  have hSize : ‖m‖*‖u‖ ≠ 0 := he ▸ geometry.target_positive.ne'
  have hNormalization : D.amplitude = ℓ*D.hchild/(‖m‖*‖u‖) := by
    exact (eq_div_iff hSize).mpr
      (by simpa only [← he, ← ray.amplitude_radius] using geometry.amplitude_normalization)
  have hA₀ : a₀ 0 = (μ*(ℓ*D.hchild/(‖m‖*‖u‖))) • u := by
    have h := hAmp (⟨t,ht⟩ : I) D.center
    change a (t,ray.maps t D.center) =
      (μ*D.amplitude*SpatialCutoff.χ₀ (ℓ⁻¹ • (D.center:Space))) • D.w D.center (μ*t) at h
    rwa [hx₀,ray.center,smul_zero,SpatialCutoff.cutoff_one (by simp),mul_one,hTime,hNormalization] at h
  have hGradient := centered_packet_target_gradient hℓ hℓ₁ hf φ₀ a₀ m u
    hφ₀.differentiableAt ha₀ hZero (hasGradientAt_iff_hasFDerivAt.mpr hφ₀).gradient hA₀
  let pulse (x : Space) := (freq⁻¹*Angle.profile ℓ (freq*φ (t,x))) • a (t,x)
  have hpulse : (fun x => freq⁻¹ • (V 1 (phaseGraph freq φ (t,x))).fst) = pulse := by
    funext x
    rw [hV]
    change freq⁻¹ • (Angle.profile ℓ (freq*φ (t,x)) • a (t,x)) = pulse x
    exact smul_smul _ _ _
  have hRead : A = (μ*D.hchild) • (innerSL ℝ (unit m)).smulRight (unit u) := by
    dsimp only [A]
    rw [hpulse]
    exact hGradient
  refine ⟨ht,hRead,?_⟩
  have hm : m ≠ 0 := fun h => hSize (by simp [h])
  have hu : u ≠ 0 := fun h => hSize (by simp [h])
  rw [hRead,norm_smul,Real.norm_of_nonneg (mul_nonneg hμ.le ray.height_pos.le)]
  change μ*D.hchild * ‖rankOne ℝ (unit u) (unit m)‖ = μ*D.hchild
  rw [norm_rankOne,unit_norm hm,unit_norm hu,mul_one,mul_one]

/-- Choose one leading family on the actual first parent flow. Its first
two cancellations, fixed-time normalized bound, and target gradient all
hold for the same family, with the geometry chosen by the Gram evolution. -/
theorem FirstOuterRayPhysicalFlow.exists_normalized_leading_profiles
    {μ S ℓ K freq : ℝ} {v : SpaceTime → Space} (ray : FirstOuterRayPhysicalFlow μ S ℓ K v)
    (hμ : 0 < μ) (hℓ : 0 < ℓ) (hℓ₁ : ℓ ≤ 1) (hf : freq ≠ 0)
    {c : SpaceTime → ℝ} {N : ℕ}
    {F F₁ Z Z₁ : ℝ → ℝ} (geometry : PhysicalGeometryConclusion ray.data F F₁ Z Z₁)
    (hEnd : μ*(S/μ) ≤ ray.data.time ray.data.H) :
    let I := Icc (0:ℝ) (S/μ)
    let D := ray.data
    let g := geometryActivationWeight geometry hμ.le hEnd
    let n₀ := EulerPacketCrossProduct.cross (axis 0) (axis 1)
    let φ (z : SpaceTime) := innerSL ℝ n₀ ((ray.maps z.1).symm z.2)
    let t := D.targetTime/μ
    let m := D.r D.center D.targetTime
    let u := D.w D.center D.targetTime
    FirstOuterPacketLeadingProfiles ray c N →
    ∃ a V, FirstOuterPacketLeadingProfilesOn ray c N a V ∧
      (∀ s : I, 0 < g s ∧ D.amplitude*g s ≤ 8*Real.exp 6*D.δ*D.hchild/D.s₀) ∧
      (∀ (s : I) x θ, ‖(D.amplitude*g s)⁻¹ • V 1 ((s,x),θ)‖ ≤
        μ*Angle.period*(560*D.Θ^10/D.ε)) ∧
      let A := fderiv ℝ (fun x => freq⁻¹ • (V 1 (phaseGraph freq φ (t,x))).fst) 0
      t ∈ I ∧ A = (μ*D.hchild) • (innerSL ℝ (unit m)).smulRight (unit u) ∧
        ‖A‖ = μ*D.hchild := by
  intro I D g n₀ φ t m u hProfiles
  obtain ⟨a,V,hLead⟩ := hProfiles
  have hData := hLead
  rcases hData with ⟨hα,_,ha,hAmp,hV,_,_,_,hOff,_⟩
  exact ⟨a,V,hLead,fun s => ⟨geometryActivationWeight_pos geometry hμ.le hEnd s,
    geometryActivationWeight_amplitude_le geometry hμ.le hEnd s⟩,
    ray.normalized_leading_profile_le hμ hℓ hℓ₁ geometry hEnd hα hAmp
      (fun s y hy θ => (hOff s y hy θ).1) hV,
    ray.leading_gradient_at_target hμ hℓ hℓ₁ hf ha hAmp hV⟩

end ChaplyginBlowup.Seed
