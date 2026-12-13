import ChaplyginBlowup.OuterSeedActualFirstPacketMixedClass
import ChaplyginBlowup.OuterSeedFirstPacketCylinderWords

/-! The actual Mach-selected first packet supplies the weighted cylinder
arrays for its first profile on the same ray and parent solution. -/

noncomputable section

open Set Filter
open scoped ContDiff ENNReal Topology

namespace ChaplyginBlowup.Seed

open Acoustic TimeSobolev

/-- The original Gram propagation price and the first packet's mixed
word-array bounds on one ray for every truncation of order at least two. -/
def FirstOuterRayPacketCylinderWordClass {μ S ℓ K : ℝ} {v : SpaceTime → Space}
    (ray : FirstOuterRayPhysicalFlow μ S ℓ K v)
    (c : SpaceTime → ℝ) (Rw propagationBudget profileBudget : ℝ) : Prop :=
  let J : ℝ := (K^2*(560*ray.data.Θ^10/ray.data.ε))*(1+S/μ)
  1 ≤ J ∧ Real.log J ≤ propagationBudget ∧
    ∀ (hμ : 0 ≤ μ) (N : ℕ), 1 < N →
      FirstOuterPacketCylinderWordBounds ray hμ c N (5/4) Rw profileBudget

set_option maxHeartbeats 6000000 in
/-- On the actual selected first ray the original first profile has its
weighted cylinder array estimates at Eulerian time grades zero
through two, with constants fixed before Mach selection. -/
theorem exists_exact_seed_with_actual_first_packet_cylinder_word_bounds_with_frame_bounds
    {ι : Type*} [Fintype ι] [DecidableEq ι] (basis : OrthonormalBasis ι ℝ AcousticFibre)
    {s η : ℝ} (hs : (5:ℝ)/2 < s) (hη : 0 < η) {δ : ℝ} (hδ : 0 < δ)
    (q bLin b : ℕ) (hsq : s < (q:ℝ)) (hLin : 5 ≤ bLin) (hb : bLin+10 ≤ b) (hq : q+4 ≤ b)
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
              Rw (Cprop*G) (C*(G+(8:ℝ)*z)) := by
  intro Rm
  rcases exists_exact_seed_with_actual_first_packet_mixed_bounds_with_frame_bounds basis hs hη hδ q bLin b hsq hLin hb hq (retainGraph := retainGraph)
    with ⟨L,Dinit,Kstate,Ch,Cflow,Cweighted,Cprop,Ctime,C,
      hL,hInit,hState,hCh,hFlow,hCweighted,hCprop,hCtime,hC,selected⟩
  have hLog4 : 0 ≤ Real.log 4 := Real.log_nonneg (by norm_num)
  refine ⟨L,Dinit,Kstate,Ch,Cflow,Cweighted,Cprop,Ctime,C+Real.log 4,
    hL,hInit,hState,hCh,hFlow,hCweighted,hCprop,hCtime,add_pos_of_pos_of_nonneg hC hLog4,
    selected.mono ?_⟩
  intro μ h
  rcases h with ⟨hμ,hX,old,hOld,hInitial,hBounds,hHess,hRadial,hWindow,hRw,hG,hWeighted,
    ray,hTarget,hChild,hΘ,hσ,hCoupling,hTilt,hTime,hPacket⟩
  let X : ℝ := μ^(-1/(Rm*L))
  let z : ℝ := X^(1/4:ℝ)
  let G : ℝ := 1+(1+Rm)*Real.log (X^L)
  have hz : 0 ≤ z := Real.rpow_nonneg ((by norm_num : (0:ℝ) ≤ 12000).trans hX) _
  have hΛ : 1 ≤ G+8*z := hG.trans (le_add_of_nonneg_right (by positivity))
  have hPay : C*(G+8*z)+Real.log 4 ≤ (C+Real.log 4)*(G+8*z) := by
    nlinarith only [mul_nonneg hLog4 (sub_nonneg.mpr hΛ)]
  have hRw₀ : 0 < μ⁻¹*X^(9034:ℕ) := zero_lt_one.trans_le hRw
  have hScale : 0 ≤ 1+Real.exp (Cflow*G)*(Real.exp (-8*z)/2)/(μ⁻¹*X^(9034:ℕ)) := by
    positivity
  refine ⟨hμ,hX,old,hOld,hInitial,hBounds,hHess,hRadial,hWindow,hRw,hG,hWeighted,
    ray,hTarget,hChild,hΘ,hσ,hCoupling,hTilt,hTime,hPacket.1,hPacket.2.1,?_⟩
  intro hμ₀ N hN
  exact ((hPacket.2.2 hμ₀ N hN).cylinderWordBounds hScale).mono_budget hPay

set_option synthInstance.maxHeartbeats 700000 in
set_option maxRecDepth 8000 in
set_option maxHeartbeats 6000000 in
/-- Preserve the previous interface on the same geometric witness. -/
theorem exists_exact_seed_with_actual_first_packet_cylinder_word_bounds_with_geometry_scales
    {ι : Type*} [Fintype ι] [DecidableEq ι] (basis : OrthonormalBasis ι ℝ AcousticFibre)
    {s η : ℝ} (hs : (5:ℝ)/2 < s) (hη : 0 < η) {δ : ℝ} (hδ : 0 < δ)
    (q bLin b : ℕ) (hsq : s < (q:ℝ)) (hLin : 5 ≤ bLin) (hb : bLin+10 ≤ b) (hq : q+4 ≤ b)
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
            FirstOuterRayVelocityNormalTimeClass ray (Ctime*G) ∧
            FirstOuterRayPacketCylinderWordClass ray (fun w => (old.flow.ρ w.1 w.2)⁻¹)
              Rw (Cprop*G) (C*(G+(8:ℝ)*z)) := by
  intro Rm
  obtain ⟨L,Dinit,Kstate,Ch,Cflow,Cweighted,Cprop,Ctime,C,hL,hInit,hState,hCh,hFlow,hWeighted,hProp,hTime,hC,selected⟩ :=
    exists_exact_seed_with_actual_first_packet_cylinder_word_bounds_with_frame_bounds
      basis hs hη hδ q bLin b hsq hLin hb hq (retainGraph := retainGraph)
  refine ⟨L,Dinit,Kstate,Ch,Cflow,Cweighted,Cprop,Ctime,C,hL,hInit,hState,hCh,hFlow,hWeighted,hProp,hTime,hC,selected.mono ?_⟩
  intro μ h
  obtain ⟨hμ,hX,old,hOld,hInitial,hBounds,hHess,hRadial,hWindow,hR,hG,state,
    ray,hTarget,hChild,hΘ,hσ,_,_,hTimeClass,hPacket⟩ := h
  exact ⟨hμ,hX,old,hOld,hInitial,hBounds,hHess,hRadial,hWindow,hR,hG,state,
    ray,hTarget,hChild,hΘ,hσ,hTimeClass,hPacket⟩

set_option synthInstance.maxHeartbeats 700000 in
set_option maxRecDepth 8000 in
set_option maxHeartbeats 6000000 in
/-- Preserve the previous public interface by forgetting only the extra scales. -/
theorem exists_exact_seed_with_actual_first_packet_cylinder_word_bounds
    {ι : Type*} [Fintype ι] [DecidableEq ι] (basis : OrthonormalBasis ι ℝ AcousticFibre)
    {s η : ℝ} (hs : (5:ℝ)/2 < s) (hη : 0 < η) {δ : ℝ} (hδ : 0 < δ)
    (q bLin b : ℕ) (hsq : s < (q:ℝ)) (hLin : 5 ≤ bLin) (hb : bLin+10 ≤ b) (hq : q+4 ≤ b)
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
            FirstOuterRayVelocityNormalTimeClass ray (Ctime*G) ∧
            FirstOuterRayPacketCylinderWordClass ray (fun w => (old.flow.ρ w.1 w.2)⁻¹)
              Rw (Cprop*G) (C*(G+(8:ℝ)*z)) := by
  intro Rm
  obtain ⟨L,Dinit,Kstate,Ch,Cflow,Cweighted,Cprop,Ctime,C,hL,hInit,hState,hCh,hFlow,hWeighted,hProp,hTime,hC,selected⟩ :=
    exists_exact_seed_with_actual_first_packet_cylinder_word_bounds_with_geometry_scales
      basis hs hη hδ q bLin b hsq hLin hb hq (retainGraph := retainGraph)
  refine ⟨L,Dinit,Kstate,Ch,Cflow,Cweighted,Cprop,Ctime,C,hL,hInit,hState,hCh,hFlow,hWeighted,hProp,hTime,hC,selected.mono ?_⟩
  intro μ h
  obtain ⟨hμ,hX,old,hOld,hInitial,hBounds,hHess,hRadial,hWindow,hR,hG,state,
    ray,hTarget,hChild,_,_,hTimeClass,hPacket⟩ := h
  exact ⟨hμ,hX,old,hOld,hInitial,hBounds,hHess,hRadial,hWindow,hR,hG,state,
    ray,hTarget,hChild,hTimeClass,hPacket⟩

end ChaplyginBlowup.Seed
