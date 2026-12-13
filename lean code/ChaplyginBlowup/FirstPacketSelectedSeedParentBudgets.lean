import ChaplyginBlowup.FirstPacketSelectedSeedVelocityBudget
import ChaplyginBlowup.FirstPacketParentInverseBudget

/-! Choose one actual seed and ray with a shared parent parameter for
both closed velocity bounds and the original inverse inputs. -/

noncomputable section
open Set Filter MeasureTheory
open scoped ContDiff ENNReal Topology
namespace ChaplyginBlowup.Seed
open Acoustic TimeSobolev Helmholtz

/-- The low parent exponent is selected before Mach and truncation.
The scalar speed threshold is paid by the final Mach threshold, and the
same actual f supplies both budgets, its Bg and its closed Sobolev paths. -/
theorem exists_exact_seed_with_common_parent_inverse_and_velocity_budget
    {ι : Type*} [Fintype ι] [DecidableEq ι] (basis : OrthonormalBasis ι ℝ AcousticFibre)
    {s η : ℝ} (hs : (5:ℝ)/2 < s) (hη : 0 < η) {δ : ℝ} (hδ : 0 < δ)
    {ε : ℝ} (hε : 0 < ε) (q bLin b : ℕ) (hsq : s < (q:ℝ)) (hLin : 5 ≤ bLin) (hb : bLin+10 ≤ b) (hq : q+4 ≤ b)
    {Cinv : ℝ} (hInv : 0 ≤ Cinv) :
    let Rm : ℝ := s+11+s/η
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
            SeedSpatialRadialEnvelope Tseed (ENNReal.ofReal δ) old.flow ∧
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
                (Real.exp (Bparent*G)) := by
  intro Rm
  obtain ⟨C₀,C₁,hC₀,hC₁,inverse⟩ := exists_first_packet_actual_parent_inverse_inputs bLin
  obtain ⟨Eslow,L,Dinit,Kstate,Ch,Cflow,Cweighted,Cprop,Ctime,C,
    hSlow,hL,hInit,hState,hCh,hFlow,hWeighted,hProp,hTime,hC,selected⟩ :=
    exists_exact_seed_with_first_packet_closed_velocity_budget
      basis hs hη hδ hε q bLin b hsq hLin hb hq (retainGraph := true)
  refine ⟨C₀,C₁,Eslow,L,Dinit,Kstate,Ch,Cflow,Cweighted,Cprop,Ctime,C,
    hC₀,hC₁,hSlow,hL,hInit,hState,hCh,hFlow,hWeighted,hProp,hTime,hC,?_⟩
  intro Bparent hBparent
  obtain ⟨E,hE,seed⟩ := selected Bparent ((le_max_left _ _).trans hBparent)
  have small : ∀ᶠ μ : ℝ in 𝓝[>] 0, μ < min 1 Kstate⁻¹ :=
    (eventually_lt_nhds (lt_min zero_lt_one (inv_pos.mpr hState))).filter_mono nhdsWithin_le_nhds
  refine ⟨E,hE,?_⟩
  filter_upwards [seed,small] with μ entry hμSmall
  rcases entry with ⟨hμ,hX,old,hOld,hInitial,hBounds,hHess,hRadial,hWindow,hRw,hG,hStateClass,
    ray,hTarget,hChild,hΘ,hσ,hCoupling,hTilt,hTimeClass,hPacket,hLeadingRadial,hSlowBound,hVelocity⟩
  refine ⟨hμ,hX,old,hOld,hInitial,hBounds,hHess,hRadial,hWindow,hRw,hG,hStateClass,
    ray,hTarget,hChild,hΘ,hσ,hCoupling,hTilt,hTimeClass,hPacket,hLeadingRadial,hSlowBound,hVelocity,?_⟩
  have hRm : 0 < Rm := add_pos (by linarith only [hs])
    (div_pos (by linarith only [hs]) hη)
  have hSpeed : Kstate*μ ≤ 1 :=
    (mul_le_mul_of_nonneg_left (lt_min_iff.mp hμSmall).2.le hState.le).trans_eq
      (mul_inv_cancel₀ hState.ne')
  obtain ⟨Bg,weak,rep,cPath,vPath,caps⟩ := inverse hμ (lt_min_iff.mp hμSmall).1.le
    hRm hL hWeighted.le hFlow hInv hSpeed ray.time_pos hWindow.le hBounds hStateClass
  refine ⟨ray.time_pos,Bg,weak,rep,cPath,vPath,?_⟩
  intro v same
  obtain ⟨H,r,A,hH,hr,hA,hCost,high,low⟩ := caps v same
  exact ⟨H,r,A,hH,hr,hA,hCost,high,low (Real.exp_le_exp.mpr
    (mul_le_mul_of_nonneg_right ((le_max_right _ _).trans hBparent) (zero_le_one.trans hG)))⟩

end ChaplyginBlowup.Seed
