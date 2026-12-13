import ChaplyginBlowup.FirstPacketSamePrefixPhysicalParentClass
import ChaplyginBlowup.FirstPacketPhysicalParentRadialEnvelope
import ChaplyginBlowup.FirstPacketPhysicalParentFirstDerivative
import ChaplyginBlowup.FirstPacketClosedPhaseAmplitude
import ChaplyginBlowup.FirstPacketLeadingRadialOnSeed
import ChaplyginBlowup.FirstPacketLowAmplitudeBounds
import ChaplyginBlowup.SoundProfileClosedRadialCommonCost

/-! The actual parent, leading ray and same completed profiles supply the
radial margin of every agreeing physical representative. Scalar frequency
and primitive prices remain explicit here and are paid at Mach scale. -/

noncomputable section
open Set Filter MeasureTheory InnerProductSpace
open scoped ContDiff ENNReal Topology RealInnerProductSpace
namespace ChaplyginBlowup.Seed
open Acoustic Ray DerivativeWeight TimeSobolev
local notation "n₀" => EulerPacketCrossProduct.cross (axis 0) (axis 1)

set_option maxRecDepth 10000 in
set_option maxHeartbeats 28000000 in
theorem exists_first_packet_radial_margin_from_actual_parent :
    ∃ C C₀ : ℝ, 1 ≤ C ∧ 0 < C₀ ∧
    ∀ {μ S ℓ K Rseed R B Tparent U Ξ Dslow ε δ freq : ℝ} {u : Flow} {N : ℕ}
      (ray : FirstOuterRayPhysicalFlow μ S ℓ K (Function.uncurry u.v))
      (coeff : ClosedSoundVelocityRepresentatives ray.time_pos (3/4)
        (fun w : SpaceTime => (u.ρ w.1 w.2)⁻¹) (Function.uncurry u.v)),
      0 < μ → 0 < ℓ → ℓ ≤ 1 → 1 ≤ K → 1 ≤ Rseed → Rseed ≤ R →
      S/μ ≤ Tparent → SolvesOn u Tparent →
      WeightedSeedStateClass u (S/μ) (5/4) Rseed B →
      SeedSpatialRadialEnvelope Tparent (ENNReal.ofReal δ) u →
      (∀ (t : Icc (0:ℝ) (S/μ)) x,
        3/4 ≤ coeff.C (t,x) ∧ coeff.C (t,x) ≤ 5/4 ∧ ‖coeff.V (t,x)‖ ≤ (1/2)*coeff.C (t,x)) →
      0 < ε → 7*δ ≤ ε/2 →
      FirstOuterRayLeadingRadialReserve ray (fun w => (u.ρ w.1 w.2)⁻¹) ε →
      let T := S/μ
      let slab := Icc (0:ℝ) T ×ˢ (univ : Set Space)
      let X (w : SpaceTime) := ray.maps w.1 w.2
      let Y (w : SpaceTime) := (ray.maps w.1).symm w.2
      let normal (w : SpaceTime) := (velocityJacobian Y w).adjoint n₀
      let φ (w : SpaceTime) := innerSL ℝ n₀ (Y w)
      let old (w : SpaceTime) : SoundState := (u.v w.1 w.2,(u.ρ w.1 w.2)⁻¹)
      let Peak := 8*Real.exp 6*ray.data.δ*ray.data.hchild/ray.data.s₀
      ∀ {amp : Icc (0:ℝ) T → ℝ} {a : SpaceTime → Space} {Vleading : ℕ → SoundProfile},
      FirstOuterPacketLeadingProfilesOn ray (fun w => (u.ρ w.1 w.2)⁻¹) N a Vleading →
      ∀ P : ClosedSoundProfilePrefix T (5/4) R N N X normal
        (Metric.closedBall 0 (ℓ/2)) old φ amp (fun w => (Angle.profile ℓ w.2 • a w.1,0)),
      P.CommonCostBound U U →
      max U (1+C*(1+Real.log (1+T)+Real.log K+B)) ≤ Ξ →
      (∀ t, 0 < amp t ∧ amp t ≤ Peak) →
      4 ≤ Real.exp Ξ → Angle.period ≤ Real.exp Ξ → ε⁻¹ ≤ Real.exp Ξ →
      R ≤ Real.exp Ξ → Peak ≤ Real.exp Ξ → 2*K ≤ Real.exp Ξ →
      0 ≤ Dslow → Dslow ≤ Real.exp Ξ →
      (∀ w ∈ slab, ‖fderivWithin ℝ a slab w‖ ≤ Dslow) →
      2 ≤ N → 1 ≤ freq → 14*preparedPacketRadialCostMultiplier C₀ N*Ξ ≤ Real.log freq →
      let V (i : ℕ) (w : SpaceTime × ℝ) := P.mean i w.1+P.oscillation i w
      let Z (w : SpaceTime) := old w+∑ i ∈ Finset.Icc 1 N, (freq⁻¹)^i • V i (phaseGraph freq φ w)
      ∀ (c₁ : SpaceTime → ℝ) (v₁ : SpaceTime → Space), ContDiff ℝ 2 c₁ → ContDiff ℝ 2 v₁ →
      EqOn (fun w => (v₁ w,c₁ w)) Z slab →
      (∀ w ∈ slab, (1:ℝ)/2 ≤ c₁ w ∧ c₁ w ≤ 2 ∧ ‖v₁ w‖ ≤ (1/2)*c₁ w) →
      ∃ D : ℝ → ℝ, Measurable D ∧ AntitoneOn D (Ioi 0) ∧ (∀ r, 0 ≤ D r) ∧
        IntegrableOn D (Ioi 0) ∧
        (∀ t ∈ Ioo 0 T, ∀ x i, newtonFirstOrderCoefficients c₁ v₁ (t,x) i ≤ D ‖x‖) ∧
        eLpNorm D 1 (volume.restrict (Ioi 0))+
          (ENNReal.ofReal T)^(3/4:ℝ)*eLpNorm D 4 (volume.restrict (Ioi 0)) ≤ ENNReal.ofReal (3*ε/4) := by
  obtain ⟨Cp,hCp,getPrefix⟩ := exists_first_ray_same_prefix_physical_parent_derivative_class
  obtain ⟨Cd,hCd,firstDer⟩ := exists_first_ray_physical_parent_first_derivative_cost
  obtain ⟨C₀,hC₀,radialMargin⟩ := ClosedSoundProfilePrefix.closedRepresentative_radialMargin_of_commonCost
  refine ⟨Cp+Cd+1,C₀,by linarith only [hCp,hCd],hC₀,?_⟩
  intro μ S ℓ K Rseed R B Tparent U Ξ Dslow ε δ freq u N ray coeff hμ hℓ hℓ₁ hK
    hRseed hRadius hWindow sol state parentRadial parentRange hε hδ reserve
    T slab X Y normal φ old Peak amp a Vleading leading P cost common hAmp
    fourPrice anglePrice epsilonPrice radiusPrice peakPrice phasePrice hSlow slowPrice slow
    hN hf gate V Z c₁ v₁ hc₁ hv₁ agree range₁
  have costs : max U (1+Cp*(1+Real.log (1+T)+Real.log K+B)) ≤ Ξ ∧
      Cd*(1+Real.log (1+T)+Real.log K+B) ≤ Ξ ∧ 1 ≤ Ξ ∧ T ≤ Real.exp Ξ := by
    let Λ := 1+Real.log (1+T)+Real.log K+B
    have hB : 0 ≤ B := by
      obtain ⟨_,H₀,r₀,A₀,_,_,_,hH₀,hr₀,hA₀,hBudget,_⟩ := state
      exact (add_nonneg (add_nonneg (Real.log_nonneg hH₀) (Real.log_nonneg hr₀)) hA₀).trans hBudget
    have hLogT := Real.log_nonneg (le_add_of_nonneg_right ray.time_pos.le)
    have hLogK := Real.log_nonneg hK
    have hΛ : 1 ≤ Λ := by dsimp only [Λ,T]; linarith only [hB,hLogT,hLogK]
    have all : 1+(Cp+Cd+1)*Λ ≤ Ξ := (le_max_right _ _).trans common
    have comparisons : Cp*Λ ≤ (Cp+Cd+1)*Λ ∧ Cd*Λ ≤ (Cp+Cd+1)*Λ ∧ Λ ≤ (Cp+Cd+1)*Λ :=
      ⟨mul_le_mul_of_nonneg_right (by linarith only [hCd]) (zero_le_one.trans hΛ),
        mul_le_mul_of_nonneg_right (by linarith only [hCp]) (zero_le_one.trans hΛ),
        le_mul_of_one_le_left (zero_le_one.trans hΛ) (by linarith only [hCp,hCd])⟩
    have hΛΞ : Λ ≤ Ξ := comparisons.2.2.trans ((le_add_of_nonneg_left zero_le_one).trans all)
    refine ⟨max_le ((le_max_left _ _).trans common)
      ((add_le_add le_rfl comparisons.1).trans all),
      comparisons.2.1.trans ((le_add_of_nonneg_left zero_le_one).trans all),hΛ.trans hΛΞ,?_⟩
    have logPrice : Real.log (1+T) ≤ Ξ :=
      (show Real.log (1+T) ≤ Λ by dsimp only [Λ]; linarith only [hB,hLogK]).trans hΛΞ
    exact (le_add_of_nonneg_left zero_le_one).trans
      ((Real.log_le_iff_le_exp (by linarith only [ray.time_pos] : 0 < 1+T)).mp logPrice)
  obtain ⟨_hPaid,Q,sameMean,sameOsc,_sameMeanCap,_sameOscCap,costQ,H,hH,hHex,
      oldWords,normalWords,parentWords⟩ :=
    getPrefix ray coeff hK hRseed hRadius hWindow sol state P cost
  obtain ⟨parentResidual,E,measE,antiE,nonE,_integE,budgetE,parentCoefficients⟩ :=
    coeff.exact_parent_radial_envelope sol hWindow parentRadial parentRange
  obtain ⟨hφ,hNormal,hAmplitude,_nonzero,_transported,phaseGradient,_phaseMaterial,_orthogonal,_amplitudeLaw,_support⟩ :=
    leading.closed_inverse_phase_amplitude coeff ray.maps (fun _ _ => rfl) hμ hℓ hℓ₁
      (zero_le_one.trans hK) (norm_pos_iff.mp (by
        rw [first_outer_phase_normal_eq_axis_two]
        simpa only [axis,PiLp.norm_single,norm_one] using (zero_lt_one : (0:ℝ) < 1)))
  obtain ⟨Alead,hAlead,leadingBudget,leadingCoefficient⟩ := reserve
  have agreeQ : EqOn (fun w => (v₁ w,c₁ w))
      (fun w => (coeff.V w,coeff.C w)+∑ i ∈ Finset.Icc 1 N,
        (freq⁻¹)^i • (Q.mean i w+Q.oscillation i (phaseGraph freq φ w))) slab := by
    intro w hw
    simpa only [Z,V,old,sameMean,sameOsc,coeff.velocity_agree hw,coeff.sound_eq hw,
      Function.uncurry,phaseGraph] using agree hw
  have parentLow : ∀ w ∈ slab, DifferentiableAt ℝ coeff.C w ∧ DifferentiableAt ℝ coeff.V w ∧
      (1:ℝ)/2 ≤ coeff.C w ∧ (1:ℝ)/2 ≤ c₁ w ∧ ‖coeff.V w‖ ≤ 1 ∧ ‖v₁ w‖ ≤ 1 ∧
      ‖fderiv ℝ coeff.C w‖ ≤ Real.exp Ξ := by
    intro w hw
    have loc := (isOpen_Ioo.prod isOpen_univ).mem_nhds (coeff.closed_subset_collar hw)
    have r := parentRange ⟨w.1,hw.1⟩ w.2
    have r₁ := range₁ w hw
    exact ⟨(coeff.sound_joint.contDiffAt loc).differentiableAt (by norm_num),
      (coeff.velocity_joint.contDiffAt loc).differentiableAt (by norm_num),
      (by norm_num : (1:ℝ)/2 ≤ 3/4).trans r.1,r₁.1,
      by linarith only [r.2.1,r.2.2],by linarith only [r₁.2.1,r₁.2.2],
      ((firstDer ray coeff hK hRseed hWindow sol state w hw).1).trans
        (Real.exp_le_exp.mpr costs.2.1)⟩
  have phaseBound : ∀ w ∈ slab, ‖fderivWithin ℝ φ slab w‖ ≤ 2*K := by
    have velocity : ∀ w ∈ slab, ‖Function.uncurry u.v w‖ ≤ 1 := fun w hw => by
      rw [← coeff.velocity_agree hw]
      exact (parentLow w hw).2.2.2.2.1
    exact fun w hw => by simpa only [mul_one,show (1:ℝ)+1 = 2 by norm_num,mul_comm K 2] using
      ray.closed_phase_first_derivative_le (zero_lt_one.trans_le hK) velocity w hw
  have grow (t : Icc (0:ℝ) T) (y : Space) : ‖X (t,y)‖ ≤ K*‖y‖ := by
    have slice : ContDiff ℝ ∞ (ray.maps t : Space → Space) :=
      ray.smooth_forward.comp_contDiff (contDiff_const.prodMk contDiff_id)
        (fun x => ⟨t.property,mem_univ x⟩)
    have bound := (show Convex ℝ (univ : Set Space) from convex_univ).norm_image_sub_le_of_norm_fderiv_le
      (𝕜 := ℝ) (f := (ray.maps t : Space → Space))
      (fun x _ => slice.differentiable (by simp) x)
      (fun x _ => (ray.distortion t x).1) (mem_univ 0) (mem_univ y)
    simpa only [ray.center_fixed t,sub_zero] using bound
  have wave (t : ℝ) (ht : t ∈ Ioo 0 T) (x : Space) (_hx : ‖x‖ ≤ (ℓ/2)*K) :
      DifferentiableAt ℝ a (t,x) ∧ DifferentiableAt ℝ φ (t,x) ∧
      DifferentiableAt ℝ (Angle.profile ℓ) (freq*φ (t,x)) ∧
      ‖fderiv ℝ a (t,x)‖ ≤ Dslow ∧ ‖fderiv ℝ φ (t,x)‖ ≤ 2*K ∧
      |Angle.profile ℓ (freq*φ (t,x))| ≤ Angle.period ∧
      2*(|deriv (Angle.profile ℓ) (freq*φ (t,x))| * ‖a (t,x)‖*‖fderiv ℝ φ (t,x)‖) ≤ Alead := by
    have closed : (t,x) ∈ slab := ⟨Ioo_subset_Icc_self ht,mem_univ _⟩
    have near : slab ∈ 𝓝 ((t,x) : SpaceTime) :=
      mem_of_superset ((isOpen_Ioo.prod isOpen_univ).mem_nhds ⟨ht,mem_univ x⟩)
        (prod_mono Ioo_subset_Icc_self Subset.rfl)
    refine ⟨(hAmplitude.contDiffAt near).differentiableAt (by simp),
      (hφ.contDiffAt near).differentiableAt (by simp),
      (Angle.profile_smooth hℓ hℓ₁).differentiable (by simp) _,
      ?_,?_,Angle.profile_abs_le hℓ hℓ₁ _,?_⟩
    · simpa only [fderivWithin_of_mem_nhds near] using slow (t,x) closed
    · simpa only [fderivWithin_of_mem_nhds near] using phaseBound (t,x) closed
    · have hLead : 2*(|deriv (Angle.profile ℓ) (freq*φ (t,x))| * ‖a (t,x)‖*
          ‖fderivWithin ℝ φ slab (t,x)‖) ≤ Alead :=
        leadingCoefficient N a Vleading leading (freq*φ (t,x)) (t,x) closed
      simpa only [fderivWithin_of_mem_nhds near] using hLead
  have packetPrice : (ℓ/2)*K ≤ Real.exp Ξ :=
    ((mul_le_mul_of_nonneg_right (show ℓ/2 ≤ 2 by linarith only [hℓ₁])
      (zero_le_one.trans hK))).trans phasePrice
  obtain ⟨measD,antiD,nonD,coefficientsD,budgetD⟩ :=
    radialMargin (d := 1/2) (V := 1) (Kc := Real.exp Ξ) (Dₐ := Dslow)
      (Dφ := 2*K) (F := Angle.period) (Alead := Alead) (Ξ := Ξ) (ΞA := Ξ)
      hN Q costs.2.2.1 peakPrice (costQ.mono costs.1 costs.1) le_rfl
      costs.2.2.2 radiusPrice packetPrice
      (by norm_num at ⊢; exact fourPrice)
      ((by norm_num : ((1:ℝ)/2)⁻¹ ≤ 4).trans fourPrice) epsilonPrice
      anglePrice slowPrice phasePrice ((by norm_num : (1:ℝ) ≤ 4).trans fourPrice) le_rfl
      ray.time_pos (by norm_num) (by norm_num) (hRseed.trans hRadius) hf (by norm_num)
      ((hAmp (leftEndpoint ray.time_pos.le)).1.le.trans (hAmp (leftEndpoint ray.time_pos.le)).2)
      hAmp zero_le_one (Real.exp_nonneg _) hSlow (mul_nonneg zero_le_two (zero_le_one.trans hK))
      Angle.period_pos.le hAlead hε Y (zero_le_one.trans hK)
      (mul_pos (div_pos hℓ zero_lt_two) (zero_lt_one.trans_le hK)) Subset.rfl
      (fun t x => (ray.maps t).apply_symm_apply x) grow c₁ v₁ (fun _ => H) (fun _ => H) (fun _ => H)
      E measE antiE nonE (coeff.velocity_closed.prodMk coeff.sound_closed) hφ hNormal phaseGradient
      (fun _ _ => ⟨⟨zero_le_one.trans hH,hHex.trans (Real.exp_le_exp.mpr costs.1)⟩,
        ⟨zero_le_one.trans hH,hHex.trans (Real.exp_le_exp.mpr costs.1)⟩⟩)
      (fun _ _ => ⟨zero_le_one.trans hH,hHex.trans (Real.exp_le_exp.mpr costs.1)⟩)
      oldWords normalWords parentWords agreeQ
      (fun w _ => ⟨hv₁.differentiable (by norm_num) w,hc₁.differentiable (by norm_num) w⟩)
      parentResidual parentLow wave parentCoefficients
      (budgetE.trans (ENNReal.ofReal_le_ofReal hδ)) leadingBudget gate
  exact ⟨_,measD,antiD,nonD,
    memLp_one_iff_integrable.mp ⟨measD.aestronglyMeasurable,
      (le_self_add.trans budgetD).trans_lt ENNReal.ofReal_lt_top⟩,
    coefficientsD,budgetD⟩

end ChaplyginBlowup.Seed
