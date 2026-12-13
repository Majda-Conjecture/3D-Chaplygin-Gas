import ChaplyginBlowup.AcousticJacobiMaterialDecomposition
import ChaplyginBlowup.AcousticRadialPressureJets

/-! Low coefficient regularity used in the Bessel representation of the
material source. All time integrability statements use the open finite
interval. The Lipschitz bound for the sound speed includes both endpoints. -/
noncomputable section
open Set Filter MeasureTheory ContinuousLinearMap
open scoped ContDiff ENNReal NNReal InnerProductSpace RealInnerProductSpace
namespace ChaplyginBlowup.Acoustic
open TimeSobolev

set_option maxRecDepth 3200 in
set_option maxHeartbeats 5500000 in
theorem AcousticDriveSolution.bessel_physical_slab_bounds_contDiffOne
    {T P : ℝ} (hT : 0 < T) (hP : 0 < P)
    {O : Set SpaceTime} (hO : IsOpen O) (hSlab : Icc 0 T ×ˢ (univ : Set Space) ⊆ O)
    {c f : SpaceTime → ℝ} {v J : SpaceTime → Space} (Y : AcousticDriveSolution T hT c v f J)
    (hc : ContDiffOn ℝ 1 c O) (hv : ContinuousOn v (Ioo 0 T ×ˢ (univ : Set Space))) :
    let I := Icc (0:ℝ) T
    let Jopen := Ioo (0:ℝ) T ×ˢ (univ : Set Space)
    let μ := (timeMeasure T).prod (volume : Measure Space)
    let γ (z : SpaceTime) := spatialDivergence v z-materialDerivative v c z/c z
    ContinuousOn γ Jopen → (∀ (t : I) x, c (t,x) ∈ Icc P⁻¹ P) →
    ∀ B : ℝ≥0, (∀ t ∈ I, ∀ x, |timePartial c (t,x)| ≤ B) →
    (∀ t ∈ Ioo 0 T, ∀ x, ‖v (t,x)‖ ≤ B ∧ |γ (t,x)| ≤ B ∧ ‖spatialGradient c (t,x)‖ ≤ B) →
    (∀ t ∈ I, ∀ s ∈ I, ∀ x, |c (t,x)-c (s,x)| ≤ B*dist t s) ∧
      MemLp c ⊤ μ ∧ MemLp (fun z => (c z)⁻¹) ⊤ μ ∧ MemLp v ⊤ μ ∧ MemLp γ ⊤ μ ∧
      MemLp (timePartial c) ⊤ μ ∧ MemLp (spatialGradient c) ⊤ μ ∧
      MemLp (fun z => scalarFlux (c z) (v z) (Y.state.q z) (Y.state.p z)) 2 μ := by
  intro I Jopen μ γ hγ hRange B htime hSpace
  have hClosed (t : ℝ) (ht : t ∈ I) (x : Space) : DifferentiableAt ℝ c (t,x) :=
    (hc.contDiffAt (hO.mem_nhds (hSlab ⟨ht,mem_univ x⟩))).differentiableAt (by simp)
  have hLip (t : ℝ) (ht : t ∈ I) (s : ℝ) (hs : s ∈ I) (x : Space) :
      |c (t,x)-c (s,x)| ≤ B*dist t s := by
    have hd (w : ℝ) (hw : w ∈ I) : HasDerivAt (fun s : ℝ => c (s,x)) (timePartial c (w,x)) w :=
      hasDerivAt_timeSlice (hClosed w hw x)
    have hDer (w : ℝ) (hw : w ∈ I) : ‖deriv (fun s : ℝ => c (s,x)) w‖ ≤ (B:ℝ) := by
      rw [(hd w hw).deriv,Real.norm_eq_abs]
      exact htime w hw x
    have h := (convex_Icc (0:ℝ) T).norm_image_sub_le_of_norm_deriv_le
      (fun w hw => (hd w hw).differentiableAt) hDer hs ht
    simpa only [Real.norm_eq_abs,Real.dist_eq] using h
  have hSub : Jopen ⊆ O := fun z hz => hSlab ⟨Ioo_subset_Icc_self hz.1,hz.2⟩
  have hIn : ∀ᵐ z ∂μ, z ∈ Jopen := by
    apply (Measure.quasiMeasurePreserving_fst.ae (ae_timeInterior T)).mono
    intro z hz
    exact ⟨hz,mem_univ z.2⟩
  have hBound {E : Type} [NormedAddCommGroup E] [MeasurableSpace E] [BorelSpace E] [SecondCountableTopology E]
      {g : SpaceTime → E} (hg : ContinuousOn g Jopen) {C : ℝ}
      (hn : ∀ z ∈ Jopen, ‖g z‖ ≤ C) : MemLp g ⊤ μ :=
    memLp_top_of_bound (continuousOn_time_cylinder_aestronglyMeasurable measurableSet_Ioo (ae_timeInterior T) hg)
      C (hIn.mono hn)
  have hCx (z : SpaceTime) (hz : z ∈ Jopen) := hRange ⟨z.1,Ioo_subset_Icc_self hz.1⟩ z.2
  have hPos (z : SpaceTime) (hz : z ∈ Jopen) : 0 < c z := (inv_pos.mpr hP).trans_le (hCx z hz).1
  have hC := hBound (g := c) (hc.continuousOn.mono hSub) (C := P) (fun z hz => by
    rw [Real.norm_eq_abs,abs_of_pos (hPos z hz)]
    exact (hCx z hz).2)
  have hi := hBound (g := fun z => (c z)⁻¹) ((hc.continuousOn.mono hSub).inv₀ fun z hz => (hPos z hz).ne') (C := P)
    (fun z hz => by
      rw [Real.norm_eq_abs,abs_of_pos (inv_pos.mpr (hPos z hz))]
      simpa only [inv_inv] using (inv_le_inv₀ (hPos z hz) (inv_pos.mpr hP)).2 (hCx z hz).1)
  have hV := hBound hv (C := (B:ℝ)) (fun z hz => (hSpace z.1 hz.1 z.2).1)
  have hΓ := hBound hγ (C := (B:ℝ)) (fun z hz => (hSpace z.1 hz.1 z.2).2.1)
  have hd := (hc.fderiv_of_isOpen hO (m := 0) (by norm_num)).continuousOn
  have hTimeCont : ContinuousOn (timePartial c) Jopen := (hd.clm_apply continuousOn_const).mono hSub
  have hGrad : ContinuousOn (spatialGradient c) O := by
    unfold spatialGradient
    exact (ContinuousLinearMap.continuous _).comp_continuousOn hd
  have hDt := hBound hTimeCont (C := (B:ℝ)) (fun z hz => htime z.1 (Ioo_subset_Icc_self hz.1) z.2)
  have hDx := hBound (hGrad.mono hSub) (C := (B:ℝ))
    (fun z hz => (hSpace z.1 hz.1 z.2).2.2)
  let pr := WithLp.fstL 2 ℝ ℝ Space
  let qr := WithLp.sndL 2 ℝ ℝ Space
  have hp : MemLp Y.state.p 2 μ := pr.lipschitz.comp_memLp pr.map_zero Y.state_l2
  have hq : MemLp Y.state.q 2 μ := qr.lipschitz.comp_memLp qr.map_zero Y.state_l2
  have hCube : MemLp (fun z => c z^3) ⊤ μ := by
    apply hBound ((hc.continuousOn.mono hSub).pow 3) (C := P^3)
    intro z hz
    change ‖c z^3‖ ≤ P^3
    rw [norm_pow,Real.norm_eq_abs,abs_of_pos (hPos z hz)]
    exact pow_le_pow_left₀ (hPos z hz).le (hCx z hz).2 3
  have hInner : MemLp (fun z => ⟪v z,Y.state.q z⟫_ℝ) 2 μ := by
    have hProd : MemLp (fun z => ‖v z‖*‖Y.state.q z‖) 2 μ := hq.norm.mul' hV.norm
    apply hProd.mono (hV.1.inner hq.1)
    filter_upwards with z
    rw [Real.norm_of_nonneg (mul_nonneg (norm_nonneg _) (norm_nonneg _))]
    exact norm_inner_le_norm (𝕜 := ℝ) _ _
  exact ⟨hLip,hC,hi,hV,hΓ,hDt,hDx,(hp.mul' hCube).sub hInner⟩

set_option maxHeartbeats 3200000 in
/-- The qualitative coefficient bounds for the material decomposition
follow from the original radial envelope. Continuity of the physical
time derivative gives the same pointwise bound at both endpoints. -/
theorem bessel_source_lowBounds_of_radial_envelope_contDiffOne {T : ℝ} (hT : 0 < T)
    {O : Set SpaceTime} (hO : IsOpen O) (hSlab : Icc 0 T ×ˢ (univ : Set Space) ⊆ O)
    {c γ : SpaceTime → ℝ} {v : SpaceTime → Space} (hc : ContDiffOn ℝ 1 c O)
    {ν cMax β₀ : ℝ} (hν : 0 ≤ ν) (β : ℝ → ℝ)
    (hRange : ∀ t ∈ Ioo 0 T, ∀ x, c (t,x) ≤ cMax ∧ ‖v (t,x)‖ ≤ ν*c (t,x))
    (ht : ∀ t ∈ Ioo 0 T, ∀ x, |timePartial c (t,x)| ≤ β ‖x‖)
    (hx : ∀ t ∈ Ioo 0 T, ∀ x, ‖fderiv ℝ (fun y => c (t,y)) x‖ ≤ β ‖x‖ ∧ |γ (t,x)| ≤ β ‖x‖)
    (hCap : ∀ r ≥ 0, β r ≤ β₀) :
    ∃ L : ℝ≥0, (∀ t ∈ Icc 0 T, ∀ x, |timePartial c (t,x)| ≤ L) ∧
      ∀ t ∈ Ioo 0 T, ∀ x, ‖v (t,x)‖ ≤ L ∧ |γ (t,x)| ≤ L ∧ ‖spatialGradient c (t,x)‖ ≤ L := by
  let L : ℝ≥0 := ⟨max 0 (max β₀ (ν*cMax)),le_max_left _ _⟩
  have hβ : β₀ ≤ (L:ℝ) := (le_max_left _ _).trans (le_max_right _ _)
  have hVel : ν*cMax ≤ (L:ℝ) := (le_max_right _ _).trans (le_max_right _ _)
  refine ⟨L,?_,?_⟩
  · intro t htime x
    let p (s : ℝ) : SpaceTime := ((projIcc 0 T hT.le s:ℝ),x)
    have hp : Continuous p := (continuous_subtype_val.comp continuous_projIcc).prodMk continuous_const
    have hpO (s : ℝ) : p s ∈ O := hSlab ⟨(projIcc 0 T hT.le s).property,mem_univ x⟩
    have hD := (hc.fderiv_of_isOpen hO (m := 0) (by norm_num)).continuousOn
    have hd : ContinuousOn (timePartial c) O := hD.clm_apply continuousOn_const
    have hcont : Continuous (fun s => |timePartial c (p s)|) :=
      (hd.comp_continuous hp hpO).abs
    have hset : Ioo 0 T ⊆ {s | |timePartial c (p s)| ≤ (L:ℝ)} := by
      intro s hs
      have he : p s = (s,x) := by simp only [p,projIcc_of_mem hT.le (Ioo_subset_Icc_self hs)]
      change |timePartial c (p s)| ≤ _
      rw [he]
      exact (ht s hs x).trans ((hCap _ (norm_nonneg x)).trans hβ)
    have hclose := closure_minimal hset (isClosed_le hcont continuous_const)
    rw [closure_Ioo hT.ne] at hclose
    have he := hclose htime
    change |timePartial c (p t)| ≤ _ at he
    simpa only [p,projIcc_of_mem hT.le htime] using he
  · intro t htime x
    have hcap := (hCap _ (norm_nonneg x)).trans hβ
    refine ⟨(hRange t htime x).2.trans ((mul_le_mul_of_nonneg_left (hRange t htime x).1 hν).trans hVel),
      (hx t htime x).2.trans hcap,?_⟩
    have hi : (t,x) ∈ O := hSlab ⟨Ioo_subset_Icc_self htime,mem_univ x⟩
    have hd := (hc.contDiffAt (hO.mem_nhds hi)).differentiableAt (by simp)
    rw [spatialGradient_slice hd,gradient,LinearIsometryEquiv.norm_map]
    exact (hx t htime x).1.trans hcap

theorem AcousticDriveSolution.bessel_physical_slab_bounds
    {T P : ℝ} (hT : 0 < T) (hP : 0 < P)
    {O : Set SpaceTime} (hO : IsOpen O) (hSlab : Icc 0 T ×ˢ (univ : Set Space) ⊆ O)
    {c f : SpaceTime → ℝ} {v J : SpaceTime → Space} (Y : AcousticDriveSolution T hT c v f J)
    (hc : ContDiffOn ℝ ∞ c O) (hv : ContinuousOn v (Ioo 0 T ×ˢ (univ : Set Space))) :
    let I := Icc (0:ℝ) T
    let Jopen := Ioo (0:ℝ) T ×ˢ (univ : Set Space)
    let μ := (timeMeasure T).prod (volume : Measure Space)
    let γ (z : SpaceTime) := spatialDivergence v z-materialDerivative v c z/c z
    ContinuousOn γ Jopen → (∀ (t : I) x, c (t,x) ∈ Icc P⁻¹ P) →
    ∀ B : ℝ≥0, (∀ t ∈ I, ∀ x, |timePartial c (t,x)| ≤ B) →
    (∀ t ∈ Ioo 0 T, ∀ x, ‖v (t,x)‖ ≤ B ∧ |γ (t,x)| ≤ B ∧ ‖spatialGradient c (t,x)‖ ≤ B) →
    (∀ t ∈ I, ∀ s ∈ I, ∀ x, |c (t,x)-c (s,x)| ≤ B*dist t s) ∧
      MemLp c ⊤ μ ∧ MemLp (fun z => (c z)⁻¹) ⊤ μ ∧ MemLp v ⊤ μ ∧ MemLp γ ⊤ μ ∧
      MemLp (timePartial c) ⊤ μ ∧ MemLp (spatialGradient c) ⊤ μ ∧
      MemLp (fun z => scalarFlux (c z) (v z) (Y.state.q z) (Y.state.p z)) 2 μ := by
  exact Y.bessel_physical_slab_bounds_contDiffOne hT hP hO hSlab
    (hc.of_le (WithTop.coe_le_coe.mpr (show (1:ℕ∞) ≤ ⊤ from le_top))) hv

theorem bessel_source_lowBounds_of_radial_envelope {T : ℝ} (hT : 0 < T)
    {O : Set SpaceTime} (hO : IsOpen O) (hSlab : Icc 0 T ×ˢ (univ : Set Space) ⊆ O)
    {c γ : SpaceTime → ℝ} {v : SpaceTime → Space} (hc : ContDiffOn ℝ ∞ c O)
    {ν cMax β₀ : ℝ} (hν : 0 ≤ ν) (β : ℝ → ℝ)
    (hRange : ∀ t ∈ Ioo 0 T, ∀ x, c (t,x) ≤ cMax ∧ ‖v (t,x)‖ ≤ ν*c (t,x))
    (ht : ∀ t ∈ Ioo 0 T, ∀ x, |timePartial c (t,x)| ≤ β ‖x‖)
    (hx : ∀ t ∈ Ioo 0 T, ∀ x, ‖fderiv ℝ (fun y => c (t,y)) x‖ ≤ β ‖x‖ ∧ |γ (t,x)| ≤ β ‖x‖)
    (hCap : ∀ r ≥ 0, β r ≤ β₀) :
    ∃ L : ℝ≥0, (∀ t ∈ Icc 0 T, ∀ x, |timePartial c (t,x)| ≤ L) ∧
      ∀ t ∈ Ioo 0 T, ∀ x, ‖v (t,x)‖ ≤ L ∧ |γ (t,x)| ≤ L ∧ ‖spatialGradient c (t,x)‖ ≤ L := by
  exact bessel_source_lowBounds_of_radial_envelope_contDiffOne hT hO hSlab
    (hc.of_le (WithTop.coe_le_coe.mpr (show (1:ℕ∞) ≤ ⊤ from le_top))) hν β hRange ht hx hCap

end ChaplyginBlowup.Acoustic
