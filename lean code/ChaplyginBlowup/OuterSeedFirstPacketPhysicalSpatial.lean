import ChaplyginBlowup.OuterSeedFirstPacketLabelJets
import ChaplyginBlowup.DerivativeWeightComposition

/-! Read the actual spatial amplitude in Eulerian coordinates. Outside the
moving support the physical slice is locally zero, including at the time faces. -/

noncomputable section

open Set Filter ContinuousLinearMap
open scoped ContDiff Topology

namespace ChaplyginBlowup.Seed

open Acoustic Ray TimeSobolev DerivativeWeight

private theorem exists_nonzero_leading_angle {ℓ : ℝ} (hℓ : 0 < ℓ) (hℓ₁ : ℓ ≤ 1) :
    ∃ θ, Angle.profile ℓ θ ≠ 0 := by
  by_contra! h
  have he : Angle.profile ℓ = (fun _ : ℝ => 0) := funext h
  have hd := Angle.profile_slope_zero hℓ hℓ₁
  rw [he,deriv_const] at hd
  exact (inv_pos.mpr hℓ).ne' hd.symm

/-- The original amplitude is zero outside the moving label support, whose
image lies in a fixed ball by the actual flow's distortion estimate. -/
theorem FirstOuterRayPhysicalFlow.leading_amplitude_support
    {μ S ℓ K : ℝ} {v : SpaceTime → Space} (ray : FirstOuterRayPhysicalFlow μ S ℓ K v)
    (hℓ : 0 < ℓ) (hℓ₁ : ℓ ≤ 1) (hK : 0 ≤ K)
    {c : SpaceTime → ℝ} {N : ℕ} {a : SpaceTime → Space} {V : ℕ → SoundProfile}
    (hProfiles : FirstOuterPacketLeadingProfilesOn ray c N a V) :
    ∀ t : Icc (0:ℝ) (S/μ),
      let L₀ := Metric.closedBall (0:Space) (ℓ/2)
      let P := (ray.maps t : Space → Space) '' L₀
      (∀ x ∉ P, a (t,x) = 0) ∧ P ⊆ Metric.closedBall (0:Space) (K*(ℓ/2)) := by
  intro t L₀ P
  rcases hProfiles with ⟨_,_,_,_,hV,_,_,_,hOff,_⟩
  let X : Space → Space := ray.maps t
  let Y : Space → Space := (ray.maps t).symm
  have hXt : ContDiff ℝ ∞ X := contDiffOn_univ.mp (ray.smooth_forward.comp
    (contDiff_const.prodMk contDiff_id).contDiffOn (fun _ _ => ⟨t.property,mem_univ _⟩))
  obtain ⟨θ₀,hθ₀⟩ := exists_nonzero_leading_angle hℓ hℓ₁
  have hVan (x : Space) (hx : x ∉ P) : a (t,x) = 0 := by
    have hy : Y x ∉ L₀ := fun h => hx ⟨Y x,h,(ray.maps t).apply_symm_apply x⟩
    have hv := (hOff t (Y x) hy θ₀).1
    rw [hV] at hv
    have h : Angle.profile ℓ θ₀ • a (t,x) = 0 := by
      have h1 := congrArg Prod.fst hv
      change Angle.profile ℓ θ₀ • a (t,(ray.maps t) (Y x)) = 0 at h1
      rwa [(ray.maps t).apply_symm_apply x] at h1
    exact (smul_eq_zero.mp h).resolve_left hθ₀
  have hPbound : P ⊆ Metric.closedBall (0:Space) (K*(ℓ/2)) := by
    rintro x ⟨y,hy,rfl⟩
    have hn := (show Convex ℝ (univ : Set Space) from convex_univ).norm_image_sub_le_of_norm_fderiv_le (𝕜 := ℝ)
      (f := X) (fun y _ => (hXt.differentiable (by simp)) y)
      (fun y _ => (ray.distortion t y).1) (mem_univ 0) (mem_univ y)
    change ‖X y-X 0‖ ≤ K*‖y-0‖ at hn
    have hZero : X 0 = 0 := ray.center_fixed t
    rw [hZero,sub_zero,sub_zero] at hn
    rw [Metric.mem_closedBall,dist_zero_right] at hy ⊢
    exact hn.trans (mul_le_mul_of_nonneg_left hy hK)
  exact ⟨hVan,hPbound⟩

/-- All closed physical time grades have the same fixed support bound.
The scalar normalization is applied after taking the time derivative. -/
theorem FirstOuterRayPhysicalFlow.leading_amplitude_time_spatial_support
    {μ S ℓ K : ℝ} {v : SpaceTime → Space} (ray : FirstOuterRayPhysicalFlow μ S ℓ K v)
    (hℓ : 0 < ℓ) (hℓ₁ : ℓ ≤ 1) (hK : 0 ≤ K)
    {c : SpaceTime → ℝ} {N : ℕ} {a : SpaceTime → Space} {V : ℕ → SoundProfile}
    (hProfiles : FirstOuterPacketLeadingProfilesOn ray c N a V) :
    let I := Icc (0:ℝ) (S/μ)
    let Ω := I ×ˢ (univ : Set Space)
    let B := Metric.closedBall (0:Space) (K*(ℓ/2))
    ∀ (t : I) (p : ℝ) (i m : ℕ) (x : Space), x ∉ B →
      iteratedFDeriv ℝ m (fun y => p •
        orderedDerivativeWithin Ω (List.replicate i ((1,0):SpaceTime)) a (t,y)) x = 0 := by
  intro I Ω B t p i m x hx
  have hClosed : IsClosed B := Metric.isClosed_closedBall
  have hTime (n : ℕ) (z : SpaceTime) (hz : z ∈ Ω) (hOut : z.2 ∉ B) :
      orderedDerivativeWithin Ω (List.replicate n ((1,0):SpaceTime)) a z = 0 := by
    induction n generalizing z with
    | zero =>
      obtain ⟨hVan,hLoc⟩ := ray.leading_amplitude_support hℓ hℓ₁ hK hProfiles ⟨z.1,hz.1⟩
      exact hVan z.2 (fun h => hOut (hLoc h))
    | succ n ih =>
      let f := orderedDerivativeWithin Ω (List.replicate n ((1,0):SpaceTime)) a
      have hopen : IsOpen (Prod.snd ⁻¹' Bᶜ : Set SpaceTime) :=
        hClosed.isOpen_compl.preimage continuous_snd
      have he : f =ᶠ[𝓝[Ω] z] (fun _ : SpaceTime => (0:Space)) := by
        filter_upwards [self_mem_nhdsWithin,
          mem_nhdsWithin_of_mem_nhds (hopen.mem_nhds hOut)] with y hy hy'
        exact ih y hy hy'
      change fderivWithin ℝ f Ω z ((1,0):SpaceTime) = 0
      rw [he.fderivWithin_eq_of_mem hz]
      simp
  have he : (fun y => p • orderedDerivativeWithin Ω (List.replicate i ((1,0):SpaceTime)) a (t,y))
      =ᶠ[𝓝 x] (fun _ : Space => (0:Space)) := by
    filter_upwards [hClosed.isOpen_compl.mem_nhds hx] with y hy
    rw [hTime i (t,y) ⟨t.property,mem_univ y⟩ hy,smul_zero]
  rw [(he.iteratedFDeriv (𝕜 := ℝ) m).eq_of_nhds]
  simp only [iteratedFDeriv_fun_zero,Pi.zero_apply]

set_option maxHeartbeats 12500000 in
/-- Compose the normalized label amplitude with the same inverse parent
map, using only its spatial jets. Every derivative vanishes beyond the
physical ball that contains the moving support. -/
theorem FirstOuterRayPhysicalFlow.normalized_amplitude_physical_spatial
    {μ S ℓ K : ℝ} {v : SpaceTime → Space} (ray : FirstOuterRayPhysicalFlow μ S ℓ K v)
    (hℓ : 0 < ℓ) (hℓ₁ : ℓ ≤ 1) (hK : 0 ≤ K)
    {c : SpaceTime → ℝ} {N : ℕ} {a : SpaceTime → Space} {V : ℕ → SoundProfile}
    (hProfiles : FirstOuterPacketLeadingProfilesOn ray c N a V) :
    let I := Icc (0:ℝ) (S/μ)
    let L := Metric.closedBall (0:Space) ℓ
    ∀ (g : Trace (S/μ) ℝ) {A H r D rY : ℝ},
      0 ≤ A → 0 ≤ H → 0 ≤ r → 0 ≤ D → 0 ≤ rY →
      let u (t : I) (x : Space) := (ray.data.amplitude*g t)⁻¹ • a (t,x)
      (∀ m (t : I) (y : L),
        ‖iteratedFDerivWithin ℝ m (fun x => u t (ray.maps t x)) L y‖ ≤ H*weight m A r) →
      (∀ j, 0 < j → ∀ (t : I) x,
        ‖iteratedFDeriv ℝ j ((ray.maps t).symm : Space → Space) x‖ ≤ D*weight j A rY) →
      ∀ (t : I), ContDiff ℝ ∞ (u t) ∧
        ∀ m x, ‖iteratedFDeriv ℝ m (u t) x‖ ≤ H*weight m A (rY*(D*r+2)*Real.exp A) ∧
          (x ∉ Metric.closedBall (0:Space) (K*(ℓ/2)) → iteratedFDeriv ℝ m (u t) x = 0) := by
  intro I L g A H r D rY hA hH hr hD hrY u hLabel hY t
  let L₀ := Metric.closedBall (0:Space) (ℓ/2)
  have hCopy := hProfiles
  rcases hCopy with ⟨_,_,ha,_,_⟩
  let X : Space → Space := ray.maps t
  let Y : Space → Space := (ray.maps t).symm
  let P := X '' L₀
  have hXt : ContDiff ℝ ∞ X := contDiffOn_univ.mp (ray.smooth_forward.comp
    (contDiff_const.prodMk contDiff_id).contDiffOn (fun _ _ => ⟨t.property,mem_univ _⟩))
  have hYt : ContDiff ℝ ∞ Y := contDiffOn_univ.mp (ray.smooth_inverse.comp
    (contDiff_const.prodMk contDiff_id).contDiffOn (fun _ _ => ⟨t.property,mem_univ _⟩))
  have hu : ContDiff ℝ ∞ (u t) :=
    (contDiffOn_univ.mp (ha.comp (contDiff_const.prodMk contDiff_id).contDiffOn
      (fun _ _ => ⟨t.property,mem_univ _⟩))).const_smul _
  have hPclosed : IsClosed P := ((isCompact_closedBall _ _).image hXt.continuous).isClosed
  obtain ⟨hZero,hPbound⟩ := ray.leading_amplitude_support hℓ hℓ₁ hK hProfiles t
  have hVan (x : Space) (hx : x ∉ P) : u t x = 0 := by
    change (ray.data.amplitude*g t)⁻¹ • a (t,x) = 0
    rw [hZero x hx,smul_zero]
  have hDerivZero (m : ℕ) (x : Space) (hx : x ∉ P) : iteratedFDeriv ℝ m (u t) x = 0 := by
    have he : u t =ᶠ[𝓝 x] (fun _ : Space => (0:Space)) := by
      filter_upwards [hPclosed.isOpen_compl.mem_nhds hx] with y hy
      exact hVan y hy
    have hz := (he.iteratedFDeriv (𝕜 := ℝ) m).eq_of_nhds
    rw [hz]
    exact by simp only [iteratedFDeriv_fun_zero,Pi.zero_apply]
  refine ⟨hu,fun m x => ⟨?_,fun hx => hDerivZero m x (fun hx' => hx (hPbound hx'))⟩⟩
  by_cases hx : x ∈ P
  · have hy₀ : Y x ∈ L₀ := by
      obtain ⟨y,hy,he⟩ := hx
      change (ray.maps t) y = x at he
      rw [← he]
      change (ray.maps t).symm ((ray.maps t) y) ∈ L₀
      rwa [(ray.maps t).symm_apply_apply]
    let O := Y ⁻¹' Metric.ball (0:Space) ℓ
    have hO : IsOpen O := Metric.isOpen_ball.preimage hYt.continuous
    have hOL : MapsTo Y O L := fun _ h => Metric.ball_subset_closedBall h
    have hxo : x ∈ O := by
      change dist (Y x) 0 < ℓ
      exact (Metric.mem_closedBall.mp hy₀).trans_lt (by linarith)
    have hL : UniqueDiffOn ℝ L := uniqueDiffOn_convex (convex_closedBall _ _)
      ⟨0,Metric.ball_subset_interior_closedBall (Metric.mem_ball_self hℓ)⟩
    let w : Space → Space := u t ∘ X
    have hSmooth : ContDiff ℝ ∞ w := hu.comp hXt
    have hEq : w ∘ Y = u t := funext (fun x => congrArg (u t) ((ray.maps t).apply_symm_apply x))
    have hF (j : ℕ) (hj : 0 < j) : ‖iteratedFDerivWithin ℝ j Y O x‖ ≤ D*weight j A rY := by
      rw [iteratedFDerivWithin_eq_iteratedFDeriv hO.uniqueDiffOn
        (hYt.contDiffAt.of_le (ENat.natCast_le_of_coe_top_le_withTop le_rfl j)) hxo]
      exact hY j hj t x
    have h := norm_iteratedFDerivWithin_comp_le_weight hxo hO.uniqueDiffOn hL hOL
      hYt.contDiffOn hSmooth.contDiffOn hA hH hD hrY hr
      (fun j => hLabel j t ⟨Y x,hOL hxo⟩) hF m
    rw [hEq,iteratedFDerivWithin_eq_iteratedFDeriv hO.uniqueDiffOn
      (hu.contDiffAt.of_le (ENat.natCast_le_of_coe_top_le_withTop le_rfl m)) hxo] at h
    exact h
  · rw [hDerivZero m x hx,norm_zero]
    unfold weight
    positivity

end ChaplyginBlowup.Seed
