import ChaplyginBlowup.OuterSeedFirstRayAmplitude
import ChaplyginBlowup.SoundFirstProfileFamily
import ChaplyginBlowup.SeedAngularPrimitiveGevrey

/-! The first two profile cancellations on the exact seed, with the
actual transported phase, ray amplitude, and original angular profile. -/

noncomputable section

open Set Filter ContinuousLinearMap InnerProductSpace EulerPacketMovingFrame
open scoped ContDiff ENNReal Topology RealInnerProductSpace

namespace ChaplyginBlowup.Seed

open Acoustic Angle Ray TimeSobolev

local notation "n₀" => EulerPacketCrossProduct.cross (axis 0) (axis 1)

/-- The actual leading profile and the second longitudinal profile.
Their phase, amplitude, and localization come from the same parent
particle map used by the Gram propagation. -/
def FirstOuterPacketLeadingProfilesOn {μ S ℓ K : ℝ} {v : SpaceTime → Space}
    (ray : FirstOuterRayPhysicalFlow μ S ℓ K v) (c : SpaceTime → ℝ) (N : ℕ)
    (a : SpaceTime → Space) (V : ℕ → SoundProfile) : Prop :=
  let T := S/μ
  let I := Icc (0:ℝ) T
  let slab := I ×ˢ (univ : Set Space)
  let O := Ioo (0:ℝ) T ×ˢ (univ : Set Space)
  let Ω := O ×ˢ (univ : Set ℝ)
  let X (z : SpaceTime) := ray.maps z.1 z.2
  let Y (z : SpaceTime) := (ray.maps z.1).symm z.2
  let φ (z : SpaceTime) := ⟪n₀,Y z⟫_ℝ
  let m (z : SpaceTime) := (velocityJacobian Y z).adjoint n₀
  let Z (z : SpaceTime) : SoundState := (v z,c z)
  let D := ray.data
  let α := D.amplitude
  let f := Angle.profile ℓ
  0 < α ∧ α*D.targetSize = ℓ*D.hchild ∧
  ContDiffOn ℝ ∞ a slab ∧
  (∀ (t : I) (y : Metric.closedBall (0:Space) ℓ),
    a (t,X (t,y)) = (μ*α*SpatialCutoff.χ₀ (ℓ⁻¹ • (y:Space))) • D.w y (μ*t)) ∧
  V 1 = (fun w => (f w.2 • a w.1,0)) ∧
  ContDiffOn ℝ ∞ (V 1) (slab ×ˢ univ) ∧ ContDiffOn ℝ ∞ (V 2) (slab ×ˢ univ) ∧
  (∀ z ∈ slab, ∀ j ∈ ({1,2} : Set ℕ),
    Function.Periodic (fun θ => V j (z,θ)) Angle.period ∧
    averageOf Angle.period (fun θ => V j (z,θ)) = 0) ∧
  (∀ (t : I) y, y ∉ Metric.closedBall (0:Space) (ℓ/2) → ∀ θ,
    V 1 ((t,X (t,y)),θ) = 0 ∧ V 2 ((t,X (t,y)),θ) = 0) ∧
  (∀ w ∈ Ω, (V 2 w).fst =
    (normalizedPrimitive Angle.period f w.2*
      (fderiv ℝ c w.1 (0,a w.1)/c w.1-spatialDivergence a w.1)/‖m w.1‖^2) • m w.1) ∧
  (∀ w ∈ Ω, (V 2 w).snd =
    (2*⟪m w.1,velocityJacobian v w.1 (a w.1)⟫/(c w.1*‖m w.1‖^2))*
      normalizedPrimitive Angle.period f w.2) ∧
  EqOn (soundProfileCoefficient N 0 Z φ V) 0 Ω ∧
  EqOn (soundProfileCoefficient N 1 Z φ V) 0 Ω

/-- The first two profile cancellations and geometric readouts are realized
by one amplitude and one family of profiles. -/
def FirstOuterPacketLeadingProfiles {μ S ℓ K : ℝ} {v : SpaceTime → Space}
    (ray : FirstOuterRayPhysicalFlow μ S ℓ K v) (c : SpaceTime → ℝ) (N : ℕ) : Prop :=
  ∃ a V, FirstOuterPacketLeadingProfilesOn ray c N a V

set_option maxHeartbeats 23000000 in
/-- Start the actual finite recurrence at its first two coefficients. -/
theorem FirstOuterRayPhysicalFlow.exists_leading_profiles
    {μ S ℓ K : ℝ} {v : SpaceTime → Space} (ray : FirstOuterRayPhysicalFlow μ S ℓ K v)
    (hμ : 0 < μ) (hℓ : 0 < ℓ) (hℓ₁ : ℓ ≤ 1)
    {c : SpaceTime → ℝ} {N : ℕ} (hN : 1 < N) :
    let slab := Icc (0:ℝ) (S/μ) ×ˢ (univ : Set Space)
    ContDiffOn ℝ ∞ c slab → (∀ z ∈ slab, 0 < c z) →
    FirstOuterPacketLeadingProfiles ray c N := by
  intro slab hc hPos
  let T := S/μ
  let I := Icc (0:ℝ) T
  let O := Ioo (0:ℝ) T ×ˢ (univ : Set Space)
  let X (z : SpaceTime) := ray.maps z.1 z.2
  let Y (z : SpaceTime) := (ray.maps z.1).symm z.2
  let φ (z : SpaceTime) := ⟪n₀,Y z⟫_ℝ
  let m (z : SpaceTime) := (velocityJacobian Y z).adjoint n₀
  let Z (z : SpaceTime) : SoundState := (v z,c z)
  let f := Angle.profile ℓ
  have hT : 0 < T := ray.time_pos
  have hOS : O ⊆ slab := Set.prod_mono Ioo_subset_Icc_self Subset.rfl
  have hS (z : SpaceTime) (hz : z ∈ O) : slab ∈ 𝓝 z :=
    mem_of_superset ((isOpen_Ioo.prod isOpen_univ).mem_nhds hz) hOS
  have hn₀ : n₀ ≠ 0 := by
    rw [first_outer_phase_normal_eq_axis_two]
    intro h
    have hn : ‖axis (2:Fin 3)‖ = 1 := by simp [axis,PiLp.norm_single]
    rw [h,norm_zero] at hn
    norm_num at hn
  obtain ⟨hφ,hm,_,hφd,_,hMaterial,hNe⟩ := ray.closed_material_phase n₀
  obtain ⟨U,a,hαpos,hα,hU,ha,hExact,hAt,hSupp,hAmp⟩ := ray.exists_packet_amplitude hμ hℓ
  have hGrad : EqOn m (spatialGradient φ) O := by
    rintro ⟨t,x⟩ ht
    have hd : DifferentiableAt ℝ φ (t,x) := (hφ.contDiffAt (hS (t,x) ht)).differentiableAt (by simp)
    have hg : HasGradientAt (fun y => φ (t,y)) (m (t,x)) x :=
      hasGradientAt_iff_hasFDerivAt.mpr (hφd ⟨t,(hOS ht).1⟩ x)
    rw [spatialGradient_slice hd,hg.gradient]
  have hϕ (z : SpaceTime) (hz : z ∈ O) :
      materialDerivative v φ z = 0 ∧ ⟪m z,a z⟫_ℝ = 0 := by
    have hd := hMaterial (hOS hz)
    change fderivWithin ℝ φ slab z (1,v z) = 0 at hd
    rw [fderivWithin_of_mem_nhds (hS z hz)] at hd
    exact ⟨hd,(hAmp z (hOS hz)).1⟩
  have hA (z : SpaceTime) (hz : z ∈ O) :
      materialDerivative v a z = amplitudeRhs (velocityJacobian v z) (m z) (a z) := by
    have hd := (hAmp z (hOS hz)).2
    rwa [fderivWithin_of_mem_nhds (hS z hz)] at hd
  obtain ⟨V,h₁,hV₁,hV₂,hPer,hAngle,hV₂v,hV₂c,hZero,hOne⟩ :=
    exists_firstSoundProfileFamily_on_closedSlab (Z := Z) (φ := φ) (m := m) (a := a)
      hT (by unfold Angle.period; positivity) hN
      (Angle.profile_smooth hℓ hℓ₁) (Angle.profile_periodic hℓ hℓ₁) (Angle.averageOf_profile_eq_zero hℓ hℓ₁)
      (ray.smooth_velocity.prodMk hc) hφ hm ha hGrad
      (fun z hz => ⟨(hPos z hz).ne',hNe hn₀ z hz⟩) hϕ hA
  refine ⟨a,V,hαpos,hα,ha,?_,h₁,hV₁,hV₂,hPer,?_,hV₂v,hV₂c,hZero,hOne⟩
  · intro t y
    exact (hAt t y).trans (congrArg (_ • ·) (hExact t y))
  · intro t y hy θ
    have hOut (s : ℝ) : X (s,y) ∉ (ray.maps s : Space → Space) '' Metric.closedBall (0:Space) (ℓ/2) := by
      rintro ⟨q,hq,he⟩
      have he' : q = y := (ray.maps s).injective he
      exact hy (he' ▸ hq)
    have hAway (s : I) :
        (fun x => a (s,x)) =ᶠ[𝓝 (X (s,y))] (fun _ : Space => 0) := by
      have hClosed : IsClosed ((ray.maps s : Space → Space) '' Metric.closedBall (0:Space) (ℓ/2)) :=
        ((isCompact_closedBall _ _).image (ray.maps s).continuous).isClosed
      filter_upwards [hClosed.isOpen_compl.mem_nhds (hOut s)] with x hx
      have hn : x ∉ tsupport (fun x => a (s,x)) := fun h => hx (hSupp s h)
      exact image_eq_zero_of_notMem_tsupport (f := fun x => a (s,x)) hn
    have hFirst : V 1 ((t,X (t,y)),θ) = 0 := by
      rw [h₁]
      change (f θ • a (t,X (t,y)),0) = 0
      rw [(hAway t).eq_of_nhds,smul_zero]
      rfl
    refine ⟨hFirst,?_⟩
    let P (s : ℝ) : SpaceTime × ℝ := ((s,X (s,y)),θ)
    have hP : ContinuousOn P I := by
      have hXc := ray.smooth_forward.continuousOn.comp (continuous_id.prodMk continuous_const).continuousOn
        (fun _ hs => ⟨hs,mem_univ y⟩)
      exact (continuousOn_id.prodMk hXc).prodMk continuousOn_const
    have hCont : ContinuousOn (V 2 ∘ P) I :=
      hV₂.continuousOn.comp hP (fun _ hs => ⟨⟨hs,mem_univ _⟩,mem_univ _⟩)
    have hInterior : EqOn (V 2 ∘ P) 0 (Ioo 0 T) := by
      intro s hs
      let t' : I := ⟨s,Ioo_subset_Icc_self hs⟩
      have hzero := (hAway t').eq_of_nhds
      have hJet : fderiv ℝ (fun x => a (s,x)) (X (s,y)) = 0 :=
        (hAway t').fderiv_eq.trans (by simp)
      have hDiv : spatialDivergence a (s,X (s,y)) = 0 := by
        unfold spatialDivergence divergence
        rw [hJet]
        simp
      have hmem : P s ∈ O ×ˢ (univ : Set ℝ) := ⟨⟨hs,mem_univ _⟩,mem_univ _⟩
      have hpv := hV₂v (P s) hmem
      have hpc := hV₂c (P s) hmem
      change a (s,X (s,y)) = 0 at hzero
      dsimp only [P,Z] at hpv hpc
      rw [hzero,hDiv] at hpv
      rw [hzero] at hpc
      apply Prod.ext
      · simpa only [Function.comp_apply,P,show ((0:ℝ),(0:Space)) = (0:SpaceTime) from rfl,
          map_zero,zero_div,sub_zero,mul_zero,zero_smul,Pi.zero_apply,Prod.fst_zero] using hpv
      · simpa only [Function.comp_apply,P,map_zero,inner_zero_right,mul_zero,zero_div,zero_mul,Pi.zero_apply,Prod.snd_zero] using hpc
    have hClosed : EqOn (V 2 ∘ P) 0 I :=
      hInterior.of_subset_closure hCont continuousOn_const Ioo_subset_Icc_self
        (by rw [closure_Ioo hT.ne])
    exact hClosed t.property

set_option maxHeartbeats 17000000 in
/-- For the original Mach selection, the seed's own density supplies the
sound speed of the first actual packet kernel. -/
theorem exists_exact_seed_with_actual_first_packet_profiles
    {ι : Type*} [Fintype ι] [DecidableEq ι] (basis : OrthonormalBasis ι ℝ AcousticFibre)
    {s η : ℝ} (hs : (5:ℝ)/2 < s) (hη : 0 < η) {δ : ℝ} (hδ : 0 < δ)
    (q bLin b : ℕ) (hsq : s < (q:ℝ)) (hLin : 5 ≤ bLin) (hb : bLin+10 ≤ b) (hq : q+4 ≤ b) :
    let Rm : ℝ := s+11+s/η
    ∃ L Dinit Kstate Ch Cflow Gbase : ℝ,
      1 ≤ L ∧ 0 < Dinit ∧ 0 < Kstate ∧ 0 < Ch ∧ 0 ≤ Cflow ∧ 1 ≤ Gbase ∧
      ∀ᶠ μ : ℝ in 𝓝[>] 0,
        let X := μ^(-1/(Rm*L))
        let z := X^(1/4:ℝ)
        let S := outerSlowWidth z 0+6*outerSlowWidth z 1
        let T := 6*X^(-(498:ℝ))/μ
        let ℓ := Real.exp (-8*z)
        let G := 1+(1+Rm)*Real.log (X^L)
        0 < μ ∧ 12000 ≤ X ∧
        ∃ old : ExactOuterLayer μ z 0,
          old.IsManuscriptSeed ∧
          ExactSeedInitialFourierBudget s (Dinit*μ^(1/(1+η):ℝ)) old.flow ∧
          SeedMachStateBound T μ Kstate old.flow ∧
          SeedMachEnthalpyHessianBound T μ X Ch old.flow ∧
          SeedSpatialRadialEnvelope T (ENNReal.ofReal δ) old.flow ∧
          ∃ ray : FirstOuterRayPhysicalFlow μ S ℓ (Real.exp (Cflow*G)) (fun p => old.flow.v p.1 p.2),
            ∀ N : ℕ, 1 < N → FirstOuterPacketLeadingProfiles ray
              (fun p => (old.flow.ρ p.1 p.2)⁻¹) N := by
  intro Rm
  obtain ⟨L,Dinit,Kstate,Ch,Cflow,Gbase,hL,hInit,hState,hCh,hCflow,hGbase,hRay⟩ :=
    exists_exact_seed_with_actual_first_physical_flow basis hs hη hδ q bLin b hsq hLin hb hq
  refine ⟨L,Dinit,Kstate,Ch,Cflow,Gbase,hL,hInit,hState,hCh,hCflow,hGbase,hRay.mono ?_⟩
  intro μ h
  rcases h with ⟨hμ,hX,old,hOld,hInitial,hBounds,hHess,hRadial,hEnd,⟨ray⟩⟩
  let X := μ^(-1/(Rm*L))
  let z := X^(1/4:ℝ)
  let S := outerSlowWidth z 0+6*outerSlowWidth z 1
  let ℓ := Real.exp (-8*z)
  have hx : 0 < X := (by norm_num : (0:ℝ) < 12000).trans_le hX
  have hPow : z^4 = X := by
    dsimp only [z]
    rw [← Real.rpow_natCast,← Real.rpow_mul hx.le]
    norm_num
  have hWidth : outerSlowWidth z 0 = X^(-(498:ℝ)) := by
    change ((z^4)^498)⁻¹ = _
    rw [hPow,Real.rpow_neg hx.le,Real.rpow_ofNat]
  have hLife : S/μ < old.target+6*outerSlowWidth z 0/μ :=
    hEnd.trans_eq (by rw [hOld.target,zero_add,hWidth])
  have hRho (p : SpaceTime) (hp : p.1 ∈ Icc 0 (S/μ)) : 0 < old.flow.ρ p.1 p.2 :=
    old.solves.positiveRho p.1 ⟨hp.1,hp.2.trans_lt hLife⟩ p.2
  let slab := Icc 0 (S/μ) ×ˢ (univ : Set Space)
  have hRhoS : ContDiffOn ℝ ∞ (fun p : SpaceTime => old.flow.ρ p.1 p.2) slab :=
    old.solves.smoothRho.mono (fun p hp => ⟨⟨hp.1.1,hp.1.2.trans_lt hLife⟩,hp.2⟩)
  have hℓ₁ : ℓ ≤ 1 := Real.exp_le_one_iff.mpr
    (mul_nonpos_of_nonpos_of_nonneg (by norm_num : (-8:ℝ) ≤ 0) (Real.rpow_nonneg hx.le _))
  refine ⟨hμ,hX,old,hOld,hInitial,hBounds,hHess,hRadial,ray,fun N hN => ?_⟩
  apply ray.exists_leading_profiles hμ (Real.exp_pos _) hℓ₁ hN
    (hRhoS.inv (fun p hp => (hRho p hp.1).ne'))
  exact fun p hp => inv_pos.mpr (hRho p hp.1)

end ChaplyginBlowup.Seed
