import ChaplyginBlowup.OuterSeedFirstTarget
import ChaplyginBlowup.SeedActualRayTimeGrades

/-! Read the initial outer frame from the same base, transported normal,
and leading amplitude used by the selected finite seed construction. -/

noncomputable section
open Set Filter ContinuousLinearMap InnerProductSpace
open scoped ContDiff RealInnerProductSpace Topology
namespace ChaplyginBlowup.Seed
open Acoustic

theorem PreparedFiniteSeedHistory.outer_initial_frame
    {X τ μ speed A Q At Qt Bn Rn P rad H Ht : ℝ} {N : ℕ} {w : Flow}
    {φ : SpaceTime → ℝ} {m a : SpaceTime → Space} {P₂ : SoundProfile}
    {V : ℕ → SoundProfile} {K : Set Space}
    (p : PreparedFiniteSeedHistory X τ μ speed A Q At Qt Bn Rn P rad H Ht N w φ m a P₂ V K)
    (hX : 1 ≤ X) (hμ : 0 < μ) (hτ : 0 ≤ τ) :
    fderiv ℝ (fun x => μ⁻¹ • w.v (0/μ) x) 0 = fderiv ℝ (seedBaseField X) 0 ∧
    m (0,0) = axis 0 ∧ (μ*(X^10)⁻¹)⁻¹ • a (0,0) = axis 1 := by
  obtain ⟨_,_,_,_,hBase,_,_,_,_,_,_,_,hNormal,hPhase,_,_,_,_,hFirst,hInitial,_⟩ := p
  have hV : (fun x => μ⁻¹ • w.v (0/μ) x) = seedBaseField X := by
    funext x
    rw [zero_div,hBase,Pi.smul_apply,smul_smul,inv_mul_cancel₀ hμ.ne',one_smul]
  refine ⟨congrArg (fun v : Space → Space => fderiv ℝ v 0) hV,?_,?_⟩
  · rw [(hNormal (0,0) ⟨⟨le_rfl,div_nonneg hτ hμ.le⟩,mem_univ _⟩).1]
    have hφ : (fun y => φ (0,y)) = (EuclideanSpace.proj 0 : Space →L[ℝ] ℝ) := funext hPhase
    rw [hφ]
    apply PiLp.ext
    intro i
    rw [← Newtonian.inner_axis,inner_gradient_left,ContinuousLinearMap.fderiv]
    fin_cases i <;> norm_num [axis,PiLp.single_apply]
  · let f := Angle.profile (angularWidth X)
    have hν : 0 < angularWidth X := inv_pos.mpr (pow_pos (zero_lt_one.trans_le hX) _)
    have hν₁ : angularWidth X ≤ 1 := inv_le_one_of_one_le₀ (one_le_pow₀ hX)
    obtain ⟨θ,hθ⟩ : ∃ θ, f θ ≠ 0 := by
      by_contra! h
      have he : f = (fun _ => 0) := funext h
      have hSlope : deriv f 0 = (angularWidth X)⁻¹ := Angle.profile_slope_zero hν hν₁
      rw [he,deriv_const] at hSlope
      exact (inv_ne_zero hν.ne') hSlope.symm
    have hχ : SpatialCutoff.χ₀ 0 = 1 := SpatialCutoff.cutoff_one (by simp)
    have hLead := congrArg Prod.fst (hInitial (0:Space) θ)
    rw [hFirst] at hLead
    change f θ • a (0,0) = initialComponent μ X 0 θ • axis 1 at hLead
    simp only [initialComponent,component,smul_zero,hχ,mul_one] at hLead
    let d := μ*(X^10)⁻¹
    have hd : 0 < d := mul_pos hμ (inv_pos.mpr (pow_pos (zero_lt_one.trans_le hX) _))
    have heq : f θ • a (0,0) = f θ • (d • axis 1) := by
      rw [smul_smul,mul_comm (f θ) d]
      exact hLead
    have hA : a (0,0) = d • axis 1 := by
      simpa only [smul_smul,← mul_assoc,inv_mul_cancel₀ hθ,one_mul,one_smul] using congrArg (fun v : Space => (f θ)⁻¹ • v) heq
    change d⁻¹ • a (0,0) = _
    rw [hA,smul_smul,inv_mul_cancel₀ hd.ne',one_smul]

/-- A layer using the selected seed history's parent derivative and frame
has exactly the coupling and tilt used in the first physical delay. -/
theorem PreparedFiniteSeedHistory.outer_first_target
    {μ z τ speed A Q At Qt Bn Rn P rad H Ht K cost : ℝ} {N q : ℕ} {w : Flow}
    {φ : SpaceTime → ℝ} {m a : SpaceTime → Space} {P₂ : SoundProfile}
    {V : ℕ → SoundProfile} {support : Set Space}
    (p : PreparedFiniteSeedHistory (outerFrameScale z 0) τ μ speed A Q At Qt Bn Rn P rad H Ht N w φ m a P₂ V support)
    (hz : 1 ≤ z) (hμ : 0 < μ) (hτ : 0 ≤ τ)
    {L : ExactOuterLayer μ z 0} {L' : ExactOuterLayer μ z 1}
    (h₀ : L.target = 0) (hB : L.parentGradient = fderiv ℝ (fun x => μ⁻¹ • w.v (0/μ) x) 0)
    (hm : L.normal = m (0,0)) (ha : L.amplitudeDirection = (μ*((outerFrameScale z 0)^10)⁻¹)⁻¹ • a (0,0))
    (step : ExactOuterLayerUpdate q K cost L L') :
    L.IsManuscriptSeed ∧ L.coupling = 1 ∧ L.tilt = ((outerFrameScale z 0)^2)⁻¹ ∧
      L'.target = outerSlowWidth z 0/μ := by
  obtain ⟨hMatrix,hNormal,hAmp⟩ := p.outer_initial_frame (one_le_pow₀ hz) hμ hτ
  have hSeed : L.IsManuscriptSeed := ⟨h₀,hB.trans hMatrix,hm.trans hNormal,ha.trans hAmp⟩
  exact ⟨hSeed,hSeed.frame_coefficients.1,hSeed.frame_coefficients.2,
    step.first_physical_target hSeed (zero_lt_one.trans_le hz)⟩


/-- Choose the base, phase and profiles jointly on the original seed slab
with slow length six times the first width. The constants precede μ and N. -/
theorem eventually_exists_preparedSeedHistory_on_outer_window (timeOrder : ℕ) {D : ℝ} (hD : 0 < D) :
    ∃ speed A Q At Qt Bn Rn P rad H Ht C : ℝ, 2 ≤ speed ∧
      0 < A ∧ 0 < Q ∧ 0 < At ∧ 0 < Qt ∧ 0 ≤ Bn ∧ 0 < Rn ∧ 1 ≤ P ∧ 0 < rad ∧ 0 < H ∧ 0 < Ht ∧ 0 < C ∧
      ∀ᶠ μ : ℝ in 𝓝[>] 0,
        let z := (μ^(-1/D))^(1/4:ℝ)
        let X := outerFrameScale z 0
        let τ := 6*outerSlowWidth z 0
        ∀ N : ℕ, 2 ≤ N → ∃ (w : Flow) (φ : SpaceTime → ℝ) (m a : SpaceTime → Space)
          (P₂ : SoundProfile) (V : ℕ → SoundProfile) (support : Set Space),
          PreparedFiniteSeedHistory X τ μ speed A Q At Qt Bn Rn P rad H Ht N w φ m a P₂ V support ∧
          fderiv ℝ (fun x => μ⁻¹ • w.v (0/μ) x) 0 = fderiv ℝ (seedBaseField X) 0 ∧
          m (0,0) = axis 0 ∧ (μ*(X^10)⁻¹)⁻¹ • a (0,0) = axis 1 ∧
          let I := Icc (0:ℝ) (τ/μ)
          let S := I ×ˢ (univ : Set Space)
          ∀ (t : I) i, i ≤ timeOrder → SpatialGevreyL2
            (fun x => orderedDerivativeWithin S (List.replicate i ((1,0):SpaceTime)) a (t,x))
            (C*(X^1000)^timeOrder*μ^(if i = 0 then 1 else 2)) (C*X^1000) := by
  obtain ⟨τ₀,μ₀,speed,A,Q,At,Qt,Bn,Rn,P,rad,H,Ht,C,hτ₀,hμ₀,hs,hA,hQ,hAt,hQt,hBn,hRn,hP,
      hrad,hH,hHt,hC,hGet⟩ := exists_actualSeed_amplitude_time_grades timeOrder
  refine ⟨speed,A,Q,At,Qt,Bn,Rn,P,rad,H,Ht,C,hs,hA,hQ,hAt,hQt,hBn,hRn,hP,hrad,hH,hHt,hC,?_⟩
  have hX := tendsto_rpow_neg_nhdsGT_zero (div_neg_of_neg_of_pos (by norm_num : (-1:ℝ) < 0) hD)
  have hZ := (tendsto_rpow_atTop (by norm_num : (0:ℝ) < 1/4)).comp hX
  have hFrame := (tendsto_pow_atTop (α := ℝ) (by decide : (4:ℕ) ≠ 0)).comp hZ
  have hShear := (tendsto_pow_atTop (α := ℝ) (by decide : (498:ℕ) ≠ 0)).comp hFrame
  have hμSmall : ∀ᶠ μ : ℝ in 𝓝[>] 0, μ ≤ μ₀ :=
    eventually_nhdsWithin_of_eventually_nhds (Filter.mem_of_superset (Iio_mem_nhds hμ₀) Set.Iio_subset_Iic_self)
  filter_upwards [hFrame.eventually (eventually_ge_atTop 2),hShear.eventually (eventually_ge_atTop (6/τ₀)),
    self_mem_nhdsWithin,hμSmall] with μ hXlarge hTime hμ hSmall
  intro z X τ N hN
  have hX₂ : 2 ≤ X := hXlarge
  have hμpos : 0 < μ := hμ
  have hPos : 0 < X^498 := pow_pos (zero_lt_two.trans_le hX₂) _
  have hτ : 0 < τ := mul_pos (by norm_num) (inv_pos.mpr hPos)
  have hBudget : τ ≤ τ₀ := by
    change 6*(X^498)⁻¹ ≤ τ₀
    rw [← div_eq_mul_inv,div_le_iff₀ hPos,mul_comm τ₀]
    exact (div_le_iff₀ hτ₀).mp hTime
  obtain ⟨w,φ,m,a,P₂,V,support,p,grades⟩ := hGet X hX₂ hτ hBudget hμpos hSmall N hN
  obtain ⟨matrix,normal,amp⟩ := p.outer_initial_frame (one_le_two.trans hX₂) hμpos hτ.le
  exact ⟨w,φ,m,a,P₂,V,support,p,matrix,normal,amp,grades⟩

end ChaplyginBlowup.Seed
