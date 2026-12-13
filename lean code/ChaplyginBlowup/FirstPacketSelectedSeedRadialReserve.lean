import ChaplyginBlowup.FirstPacketLeadingRadialOnSeed
import ChaplyginBlowup.OuterSeedActualFirstPacketCylinderClass

/-! The selected exact seed retains the same first ray, cylinder arrays
and actual leading radial reserve at every sufficiently small Mach number. -/

noncomputable section
open Set Filter
open scoped ContDiff ENNReal Topology
namespace ChaplyginBlowup.Seed
open Acoustic TimeSobolev

/-- Select the original exact seed and its first-profile arrays together
with the leading radial reserve, on the same physical particle map. -/
theorem exists_exact_seed_with_first_packet_cylinder_and_radial_reserve
    {ι : Type*} [Fintype ι] [DecidableEq ι] (basis : OrthonormalBasis ι ℝ AcousticFibre)
    {s η : ℝ} (hs : (5:ℝ)/2 < s) (hη : 0 < η) {δ : ℝ} (hδ : 0 < δ)
    {ε : ℝ} (hε : 0 < ε) (q bLin b : ℕ) (hsq : s < (q:ℝ)) (hLin : 5 ≤ bLin) (hb : bLin+10 ≤ b) (hq : q+4 ≤ b)
    (retainGraph : Bool := false) :
    let Rm : ℝ := s+11+s/η
    ∃ L Dinit Kstate Ch Cflow Cweighted Cprop Ctime C : ℝ,
      1 ≤ L ∧ 0 < Dinit ∧ 0 < Kstate ∧ 0 < Ch ∧ 0 ≤ Cflow ∧ 0 < Cweighted ∧ 0 < Cprop ∧ 0 < Ctime ∧ 0 < C ∧
      ∀ᶠ μ : ℝ in 𝓝[>] 0,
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
          FirstOuterSeedState retainGraph T Tseed (X^L) Rw G b old.flow (Cweighted*G) ∧
          ∃ ray : FirstOuterRayPhysicalFlow μ S ℓ K (fun w => old.flow.v w.1 w.2),
            ray.data.targetTime = outerSlowWidth z 0 ∧ ray.data.hchild = outerShearSize z 1 ∧
            ray.data.Θ ≤ 4*X^(2:ℕ) ∧ ray.data.σ = Real.sqrt ((X^(2:ℕ))⁻¹) ∧
            ray.data.nextCoupling ∈ Icc (1/2:ℝ) 2 ∧
            ray.data.nextTilt*(outerFrameScale z 1)^(2:ℕ) ∈ Icc (1/2:ℝ) 2 ∧
            FirstOuterRayVelocityNormalTimeClass ray (Ctime*G) ∧
            FirstOuterRayPacketCylinderWordClass ray (fun w => (old.flow.ρ w.1 w.2)⁻¹)
              Rw (Cprop*G) (C*(G+(8:ℝ)*z)) ∧
            FirstOuterRayLeadingRadialReserve ray (fun w => (old.flow.ρ w.1 w.2)⁻¹) ε := by
  intro Rm
  rcases exists_exact_seed_with_actual_first_packet_cylinder_word_bounds_with_frame_bounds
    basis hs hη hδ q bLin b hsq hLin hb hq (retainGraph := retainGraph) with
    ⟨L,Dinit,Kstate,Ch,Cflow,Cweighted,Cprop,Ctime,C,
      hL,hInit,hState,hCh,hFlow,hWeighted,hProp,hTime,hC,selected⟩
  have hRm : 0 < Rm := add_pos (by linarith only [hs])
    (div_pos (by linarith only [hs]) hη)
  have grow := tendsto_rpow_neg_nhdsGT_zero
    (div_neg_of_neg_of_pos (by norm_num : (-1:ℝ) < 0)
      (mul_pos hRm (zero_lt_one.trans_le hL)))
  have radial := grow.eventually (eventually_first_outer_ray_radial_reserve_of_seed_state
    hFlow hRm.le (zero_le_one.trans hL) hState.le hε)
  have small : ∀ᶠ μ : ℝ in 𝓝[>] 0, μ < 1 :=
    (eventually_lt_nhds (zero_lt_one : (0:ℝ) < 1)).filter_mono nhdsWithin_le_nhds
  refine ⟨L,Dinit,Kstate,Ch,Cflow,Cweighted,Cprop,Ctime,C,
    hL,hInit,hState,hCh,hFlow,hWeighted,hProp,hTime,hC,?_⟩
  filter_upwards [selected,radial,small] with μ entry pay hμ₁
  rcases entry with ⟨hμ,hX,old,hOld,hInitial,hBounds,hHess,hRadial,hWindow,hRw,hG,hStateClass,
    ray,hTarget,hChild,hΘ,hσ,hCoupling,hTilt,hTimeClass,hPacket⟩
  refine ⟨hμ,hX,old,hOld,hInitial,hBounds,hHess,hRadial,hWindow,hRw,hG,hStateClass,
    ray,hTarget,hChild,hΘ,hσ,hCoupling,hTilt,hTimeClass,hPacket,?_⟩
  exact pay hμ hμ₁.le hWindow.le hBounds ray hΘ hChild

end ChaplyginBlowup.Seed
