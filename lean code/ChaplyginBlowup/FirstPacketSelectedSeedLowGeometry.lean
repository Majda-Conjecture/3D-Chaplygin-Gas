import ChaplyginBlowup.FirstPacketSelectedSeedRadialReserve
import ChaplyginBlowup.FirstPacketSlowAmplitudeAtScale

/-! The selected exact seed supplies the original cylinder arrays,
leading radial reserve and a uniform slow amplitude derivative bound. -/

noncomputable section
open Set Filter
open scoped ContDiff ENNReal Topology
namespace ChaplyginBlowup.Seed
open Acoustic TimeSobolev

/-- The same actual seed and ray carry the leading radial reserve and
one slow derivative exponent chosen before Mach and truncation. -/
theorem exists_exact_seed_with_first_packet_radial_and_slow_bounds
    {ι : Type*} [Fintype ι] [DecidableEq ι] (basis : OrthonormalBasis ι ℝ AcousticFibre)
    {s η : ℝ} (hs : (5:ℝ)/2 < s) (hη : 0 < η) {δ : ℝ} (hδ : 0 < δ)
    {ε : ℝ} (hε : 0 < ε) (q bLin b : ℕ) (hsq : s < (q:ℝ)) (hLin : 5 ≤ bLin) (hb : bLin+10 ≤ b) (hq : q+4 ≤ b)
    (retainGraph : Bool := false) :
    let Rm : ℝ := s+11+s/η
    ∃ E L Dinit Kstate Ch Cflow Cweighted Cprop Ctime C : ℝ,
      1 ≤ E ∧ 1 ≤ L ∧ 0 < Dinit ∧ 0 < Kstate ∧ 0 < Ch ∧ 0 ≤ Cflow ∧ 0 < Cweighted ∧ 0 < Cprop ∧ 0 < Ctime ∧ 0 < C ∧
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
            FirstOuterRayLeadingRadialReserve ray (fun w => (old.flow.ρ w.1 w.2)⁻¹) ε ∧
            ∀ {N : ℕ} {a : SpaceTime → Space} {V : ℕ → SoundProfile},
              FirstOuterPacketLeadingProfilesOn ray (fun w => (old.flow.ρ w.1 w.2)⁻¹) N a V →
              ∀ w ∈ Icc (0:ℝ) T ×ˢ (univ : Set Space),
                ‖fderivWithin ℝ a (Icc (0:ℝ) T ×ˢ (univ : Set Space)) w‖ ≤ Real.exp (E*z) := by
  intro Rm
  rcases exists_exact_seed_with_first_packet_cylinder_and_radial_reserve
    basis hs hη hδ hε q bLin b hsq hLin hb hq (retainGraph := retainGraph) with
    ⟨L,Dinit,Kstate,Ch,Cflow,Cweighted,Cprop,Ctime,C,
      hL,hInit,hState,hCh,hFlow,hWeighted,hProp,hTime,hC,selected⟩
  have hRm : 0 < Rm := add_pos (by linarith only [hs])
    (div_pos (by linarith only [hs]) hη)
  obtain ⟨E,hE,slow⟩ := exists_first_packet_slow_amplitude_exponent
    hRm.le (zero_le_one.trans hL) hC.le
  have small : ∀ᶠ μ : ℝ in 𝓝[>] 0, μ < 1 :=
    (eventually_lt_nhds (zero_lt_one : (0:ℝ) < 1)).filter_mono nhdsWithin_le_nhds
  refine ⟨E,L,Dinit,Kstate,Ch,Cflow,Cweighted,Cprop,Ctime,C,
    hE,hL,hInit,hState,hCh,hFlow,hWeighted,hProp,hTime,hC,?_⟩
  filter_upwards [selected,small] with μ entry hμ₁
  rcases entry with ⟨hμ,hX,old,hOld,hInitial,hBounds,hHess,hRadial,hWindow,hRw,hG,hStateClass,
    ray,hTarget,hChild,hΘ,hσ,hCoupling,hTilt,hTimeClass,hPacket,hLeadingRadial⟩
  refine ⟨hμ,hX,old,hOld,hInitial,hBounds,hHess,hRadial,hWindow,hRw,hG,hStateClass,
    ray,hTarget,hChild,hΘ,hσ,hCoupling,hTilt,hTimeClass,hPacket,hLeadingRadial,?_⟩
  let X : ℝ := μ^(-1/(Rm*L))
  let z : ℝ := X^(1/4:ℝ)
  have hX₁ : 1 ≤ X := (by norm_num : (1:ℝ) ≤ 12000).trans hX
  have hz : 1 ≤ z := Real.one_le_rpow hX₁ (by norm_num)
  have hzX : z^4 = X := by
    dsimp only [z]
    rw [← Real.rpow_natCast,← Real.rpow_mul (zero_le_one.trans hX₁)]
    norm_num
  exact fun {_} {_} {_} profiles => slow ray hμ.le hμ₁.le (Real.exp_pos _)
    (Real.exp_le_one_iff.mpr (by linarith only [hz])) hz hzX hChild hPacket profiles

end ChaplyginBlowup.Seed
