import ChaplyginBlowup.FirstPacketSelectedSeedParentBudgets
import ChaplyginBlowup.FirstPacketActualParentRepresentatives
import ChaplyginBlowup.ExactParentCurvatureOnAmbientSlab
import ChaplyginBlowup.SeedHessianReserveAtMach

/-! The selected actual seed supplies its own closed inverse background,
with the exact equation, separate curvature scales and positive reserve. -/

noncomputable section
open Set Filter MeasureTheory InnerProductSpace
open scoped ContDiff ENNReal Topology RealInnerProductSpace
namespace ChaplyginBlowup.Seed
open Acoustic TimeSobolev Helmholtz

/-- The closed representative of this exact parent, with its equation,
Sobolev paths and distinct absolute and one-sided curvature bounds. -/
def FirstOuterSeedClosedInverseBackground (T μ X Ch : ℝ) (f : Flow) : Prop :=
  ∃ (hT : 0 < T)
    (A : ClosedSoundVelocityRepresentatives hT (3/4)
      (fun w : SpaceTime => (f.ρ w.1 w.2)⁻¹) (Function.uncurry f.v)),
    Nonempty (ClosedBackgroundSobolevPath hT A.C 1) ∧
    Nonempty (ClosedBackgroundSobolevPath hT A.V 0) ∧
    SoundEquations (fun t x => A.V (t,x)) (fun t x => A.C (t,x)) T ∧
    (∀ (t : Icc (0:ℝ) T) x,
      3/4 ≤ A.C (t,x) ∧ A.C (t,x) ≤ 5/4 ∧ ‖A.V (t,x)‖ ≤ (1/2)*A.C (t,x)) ∧
    (∀ᵐ w ∂slabVolume T,
      ‖jacobiCurvature (fun w => (A.C w)⁻¹) A.V w‖ ≤ Ch*μ^2*X^1000) ∧
    (∀ᵐ w ∂slabVolume T, ∀ e : Space,
      ⟪effectiveJacobiCurvature (fun w => (A.C w)⁻¹) A.V w e,e⟫ ≤ (Ch*μ^2)*‖e‖^2) ∧
    3/4 ≤ 1-(Ch*μ^2)*T^2/Real.pi^2

/-- Choose the geometric budget and all low constants before Mach. The
same selected parent, ray, representatives and inverse budget are kept. -/
theorem exists_exact_seed_with_closed_parent_inverse_background
    {ι : Type*} [Fintype ι] [DecidableEq ι] (basis : OrthonormalBasis ι ℝ AcousticFibre)
    {s η : ℝ} (hs : (5:ℝ)/2 < s) (hη : 0 < η) {δ : ℝ} (hδ : 0 < δ)
    {ε : ℝ} (hε : 0 < ε) (q bLin b : ℕ) (hsq : s < (q:ℝ)) (hLin : 5 ≤ bLin) (hb : bLin+10 ≤ b) (hq : q+4 ≤ b)
    {Cinv : ℝ} (hInv : 0 ≤ Cinv) :
    let Rm : ℝ := s+11+s/η
    let δparent : ℝ := min δ (annularDensityThreshold*(3/4)/4)
    ∃ C₀ C₁ Eslow L Dinit Kstate Ch Cflow Cweighted Cprop Ctime C : ℝ,
      1 ≤ C₀ ∧ 0 < C₁ ∧ 1 ≤ Eslow ∧ 1 ≤ L ∧ 0 < Dinit ∧ 0 < Kstate ∧ 0 < Ch ∧ 0 ≤ Cflow ∧ 0 < Cweighted ∧ 0 < Cprop ∧ 0 < Ctime ∧ 0 < C ∧
      ∀ Bparent : ℝ,
        max (1+Kstate+Cweighted)
          (510+Cweighted+Cflow+C₀*(1+Cweighted)+Real.log (1+max Cinv massEstimateConstant)) ≤ Bparent →
        ∃ E : ℝ, 1 ≤ E ∧ ∀ᶠ μ : ℝ in 𝓝[>] 0,
          let X : ℝ := μ^(-1/(Rm*L))
          let z : ℝ := X^(1/4:ℝ)
          let Tseed := 6*X^(-(498:ℝ))/μ
          let S := outerSlowWidth z 0+6*outerSlowWidth z 1
          let T : ℝ := S/μ
          let ℓ := Real.exp (-8*z)
          let Rw := μ⁻¹*X^(9034:ℕ)
          let G : ℝ := 1+(1+Rm)*Real.log (X^L)
          let K := Real.exp (Cflow*G)
          0 < μ ∧ 12000 ≤ X ∧
          ∃ old : ExactOuterLayer μ z 0,
            old.IsManuscriptSeed ∧
            ExactSeedInitialFourierBudget s (Dinit*μ^(1/(1+η):ℝ)) old.flow ∧
            SeedMachStateBound Tseed μ Kstate old.flow ∧
            SeedMachEnthalpyHessianBound Tseed μ X Ch old.flow ∧
            SeedSpatialRadialEnvelope Tseed (ENNReal.ofReal δparent) old.flow ∧
            T < Tseed ∧ 1 ≤ Rw ∧ 1 ≤ G ∧
            FirstOuterSeedState true T Tseed (X^L) Rw G b old.flow (Cweighted*G) ∧
            ∃ ray : FirstOuterRayPhysicalFlow μ S ℓ K (fun w => old.flow.v w.1 w.2),
              ray.data.targetTime = outerSlowWidth z 0 ∧ ray.data.hchild = outerShearSize z 1 ∧
              ray.data.Θ ≤ 4*X^(2:ℕ) ∧ ray.data.σ = Real.sqrt ((X^(2:ℕ))⁻¹) ∧
              ray.data.nextCoupling ∈ Icc (1/2:ℝ) 2 ∧
              ray.data.nextTilt*(outerFrameScale z 1)^(2:ℕ) ∈ Icc (1/2:ℝ) 2 ∧
              FirstOuterRayVelocityNormalTimeClass ray (Ctime*G) ∧
              FirstOuterRayPacketCylinderWordClass ray (fun w => (old.flow.ρ w.1 w.2)⁻¹)
                Rw (Cprop*G) (C*(G+(8:ℝ)*z)) ∧
              FirstOuterRayLeadingRadialReserve ray (fun w => (old.flow.ρ w.1 w.2)⁻¹) ε ∧
              (∀ {N : ℕ} {a : SpaceTime → Space} {V : ℕ → SoundProfile},
                FirstOuterPacketLeadingProfilesOn ray (fun w => (old.flow.ρ w.1 w.2)⁻¹) N a V →
                ∀ w ∈ Icc (0:ℝ) T ×ˢ (univ : Set Space),
                  ‖fderivWithin ℝ a (Icc (0:ℝ) T ×ˢ (univ : Set Space)) w‖ ≤ Real.exp (Eslow*z)) ∧
              FirstOuterRayClosedVelocityBudget ray (fun w => (old.flow.ρ w.1 w.2)⁻¹)
                (Real.exp (Bparent*G)) E z ∧
              FirstOuterSeedParentInverseBudget bLin old.flow T G Cweighted Cflow Cinv C₁
                (Real.exp (Bparent*G)) ∧
              FirstOuterSeedClosedInverseBackground T μ X Ch old.flow := by
  intro Rm δparent
  have hδparent : 0 < δparent := lt_min hδ
    (div_pos (mul_pos annularDensityThreshold_pos (by norm_num)) (by norm_num))
  obtain ⟨C₀,C₁,Eslow,L,Dinit,Kstate,Ch,Cflow,Cweighted,Cprop,Ctime,C,
    hC₀,hC₁,hSlow,hL,hInit,hState,hCh,hFlow,hWeighted,hProp,hTime,hC,selected⟩ :=
    exists_exact_seed_with_common_parent_inverse_and_velocity_budget
      basis hs hη hδparent hε q bLin b hsq hLin hb hq hInv
  have hRm : 0 < Rm := add_pos (by linarith only [hs])
    (div_pos (by linarith only [hs]) hη)
  refine ⟨C₀,C₁,Eslow,L,Dinit,Kstate,Ch,Cflow,Cweighted,Cprop,Ctime,C,
    hC₀,hC₁,hSlow,hL,hInit,hState,hCh,hFlow,hWeighted,hProp,hTime,hC,?_⟩
  intro Bparent hBparent
  obtain ⟨E,hE,seed⟩ := selected Bparent hBparent
  have small : ∀ᶠ μ : ℝ in 𝓝[>] 0, μ < min 1 ((4*Kstate)⁻¹) :=
    (eventually_lt_nhds (lt_min zero_lt_one (inv_pos.mpr (mul_pos (by norm_num) hState)))).filter_mono
      nhdsWithin_le_nhds
  have reserve := eventually_seed_hessian_reserve_at_mach
    (mul_pos hRm (zero_lt_one.trans_le hL)) hCh.le
  refine ⟨E,hE,?_⟩
  filter_upwards [seed,small,reserve] with μ entry hμSmall hReserve
  rcases entry with ⟨hμ,hX,old,hOld,hInitial,hBounds,hHess,hRadial,hWindow,hRw,hG,hStateClass,
    ray,hTarget,hChild,hΘ,hσ,hCoupling,hTilt,hTimeClass,hPacket,hLeadingRadial,hSlowBound,hVelocity,hInverse⟩
  refine ⟨hμ,hX,old,hOld,hInitial,hBounds,hHess,hRadial,hWindow,hRw,hG,hStateClass,
    ray,hTarget,hChild,hΘ,hσ,hCoupling,hTilt,hTimeClass,hPacket,hLeadingRadial,hSlowBound,hVelocity,hInverse,?_⟩
  have hSpeed : Kstate*μ ≤ 1/4 := calc
    _ ≤ Kstate*(4*Kstate)⁻¹ := mul_le_mul_of_nonneg_left (lt_min_iff.mp hμSmall).2.le hState.le
    _ = _ := by field_simp [hState.ne']
  obtain ⟨hT,A,cPath,vPath,equations,range⟩ := hInverse.exists_physical_representatives
    hStateClass.parent hWindow.le hBounds hState.le hμ.le (lt_min_iff.mp hμSmall).1.le hSpeed
    hRadial (min_le_right _ _)
  have curvature := hStateClass.parent.solves.curvature_bounds_on_ambient_packet
    hWindow.le hHess A.C A.V A.sound_eq A.velocity_agree
  refine ⟨hT,A,cPath,vPath,equations,range,curvature.1,curvature.2.1,?_⟩
  exact seed_curvature_reserve_of_slow_time hT.le hμ (mul_nonneg hμ.le hT.le) hCh.le
    le_rfl (hReserve hT.le hWindow.le)

end ChaplyginBlowup.Seed
