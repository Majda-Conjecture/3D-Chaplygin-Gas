import ChaplyginBlowup.OuterSeedActualFirstPacketSpatialClass
import ChaplyginBlowup.OuterSeedFirstPacketMixedBudget

/-! The actual Mach-selected first packet preserves its two leading
cancellations and the mixed physical estimate on its first profile. -/

noncomputable section

open Set Filter
open scoped ContDiff ENNReal Topology

namespace ChaplyginBlowup.Seed

open Acoustic TimeSobolev

/-- The original Gram propagation price and the first packet's mixed
bounds, on one selected ray and for every truncation of order at least two. -/
def FirstOuterRayPacketMixedClass {μ S ℓ K : ℝ} {v : SpaceTime → Space}
    (ray : FirstOuterRayPhysicalFlow μ S ℓ K v)
    (c : SpaceTime → ℝ) (Rw propagationBudget profileBudget : ℝ) : Prop :=
  let J : ℝ := (K^2*(560*ray.data.Θ^10/ray.data.ε))*(1+S/μ)
  1 ≤ J ∧ Real.log J ≤ propagationBudget ∧
    ∀ (hμ : 0 ≤ μ) (N : ℕ), 1 < N →
      FirstOuterPacketMixedBounds ray hμ c N (5/4) Rw profileBudget

set_option synthInstance.maxHeartbeats 550000 in
set_option maxRecDepth 7500 in
set_option maxHeartbeats 29000000 in
/-- On the actual selected first ray the original first profile has its
weighted spatial and angular estimates at Eulerian time grades zero
through two, with constants fixed before Mach selection. -/
theorem exists_exact_seed_with_actual_first_packet_mixed_bounds_with_frame_bounds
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
            FirstOuterRayPacketMixedClass ray (fun w => (old.flow.ρ w.1 w.2)⁻¹)
              Rw (Cprop*G) (C*(G+(8:ℝ)*z)) := by
  intro Rm
  have entries := exists_exact_seed_with_actual_first_packet_label_and_parent_time_bounds_with_frame_bounds
    basis hs hη hδ q bLin b hsq hLin hb hq (retainGraph := retainGraph)
  rcases entries with ⟨L,Dinit,Kstate,Ch,Cflow,Cweighted,Cprop,Ctime,Cspace,Cpacket,
    hL,hInit,hState,hCh,hFlow,hCweighted,hCprop,hCtime,hCspace,hCpacket,selected⟩
  rcases exists_first_ray_coefficient_time_class with ⟨Cb,hCb,coeff⟩
  rcases exists_first_packet_closed_mixed_class with ⟨Cm,hm,mixed⟩
  let Ccoef := Cb*(1+Cflow+Ctime)
  let D := 1+Cspace+Cpacket+Ccoef
  let C := Cm*D
  have hCcoef : 0 < Ccoef := by dsimp only [Ccoef]; positivity
  have hD : 1 ≤ D := by dsimp only [D]; linarith only [hCspace,hCpacket,hCcoef]
  have hC : 0 < C := mul_pos hm (zero_lt_one.trans_le hD)
  refine ⟨L,Dinit,Kstate,Ch,Cflow,Cweighted,Cprop,Ctime,C,hL,hInit,hState,hCh,hFlow,hCweighted,hCprop,
    hCtime,hC,selected.mono ?_⟩
  intro μ h
  rcases h with ⟨hμ,hX,old,hOld,hInitial,hBounds,hHess,hRadial,hWindow,hRw,hG,hWeighted,
    ray,hTarget,hChild,hΘ,hσ,hCoupling,hTilt,hTime,hSpace,hLabel⟩
  rcases hSpace with ⟨Hx,rx,Ax,hHx,hrx,hAx,hXlog,_,hMaps⟩
  let X : ℝ := μ^(-1/(Rm*L))
  let z := X^(1/4:ℝ)
  let ℓ := Real.exp (-8*z)
  let G := 1+(1+Rm)*Real.log (X^L)
  let K := Real.exp (Cflow*G)
  let Λ := D*(G+8*z)
  have hZ : 0 ≤ z := Real.rpow_nonneg ((by norm_num : (0:ℝ) ≤ 12000).trans hX) _
  have hG₀ : 0 ≤ G := zero_le_one.trans hG
  have hGz : G ≤ G+8*z := le_add_of_nonneg_right (by positivity)
  have hGz₀ := hG₀.trans hGz
  have hGΛ : G+8*z ≤ Λ := le_mul_of_one_le_left hGz₀ hD
  have hΛ : 1 ≤ Λ := (hG.trans hGz).trans hGΛ
  have hℓ : 0 < ℓ := Real.exp_pos _
  have hℓ₁ : ℓ ≤ 1 := Real.exp_le_one_iff.mpr (by linarith only [hZ])
  have hK : 1 ≤ K := Real.one_le_exp (mul_nonneg hFlow hG₀)
  have cap {Z : ℝ} (hZ₀ : 0 ≤ Z) (hZ' : Z ≤ D) : Z*G ≤ Λ :=
    (mul_le_mul hZ' hGz hG₀ (zero_le_one.trans hD))
  have hCut : Real.log ℓ⁻¹ ≤ Λ := by
    dsimp only [ℓ]
    rw [Real.log_inv,Real.log_exp]
    exact (by linarith only [hG₀] : -(-8*z) ≤ G+8*z).trans hGΛ
  have hXΛ := hXlog.trans (cap hCspace.le (by dsimp only [D]; linarith only [hCpacket,hCcoef]))
  have hPD : Cpacket ≤ D := by dsimp only [D]; linarith only [hCspace,hCcoef]
  have hBD : Ccoef ≤ D := by dsimp only [D]; linarith only [hCspace,hCpacket]
  have hCpay : Cb*(1+Real.log K+Ctime*G) ≤ Ccoef*G := by
    dsimp only [K,Ccoef]
    rw [Real.log_exp,mul_assoc]
    exact mul_le_mul_of_nonneg_left (by nlinarith only [hG]) hCb.le
  have hCoeff := (coeff ray hK hTime).mono_budget (hCpay.trans (cap hCcoef.le hBD))
  have hPck : Cpacket*(G+8*z) ≤ Λ := mul_le_mul_of_nonneg_right hPD hGz₀
  have hFinal : Cm*Λ = C*(G+8*z) := by dsimp only [Λ,C]; ring
  refine ⟨hμ,hX,old,hOld,hInitial,hBounds,hHess,hRadial,hWindow,hRw,hG,hWeighted,
    ray,hTarget,hChild,hΘ,hσ,hCoupling,hTilt,hTime,hLabel.1,hLabel.2.1,?_⟩
  intro hμ₀ N hN
  have h := mixed (aw := (5:ℝ)/4) ray hμ hℓ hℓ₁ (zero_le_one.trans hK)
    hHx hrx hAx (by norm_num) (zero_lt_one.trans_le hRw) hΛ hCut hXΛ
    (fun n hn t x => (hMaps n hn t x).2) hCoeff ((hLabel.2.2 hμ₀ N hN).mono_budget hPck)
  exact h.mono_budget hFinal.le

set_option synthInstance.maxHeartbeats 700000 in
set_option maxRecDepth 8000 in
set_option maxHeartbeats 6000000 in
/-- Preserve the previous interface on the same geometric witness. -/
theorem exists_exact_seed_with_actual_first_packet_mixed_bounds_with_geometry_scales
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
            FirstOuterRayPacketMixedClass ray (fun w => (old.flow.ρ w.1 w.2)⁻¹)
              Rw (Cprop*G) (C*(G+(8:ℝ)*z)) := by
  intro Rm
  obtain ⟨L,Dinit,Kstate,Ch,Cflow,Cweighted,Cprop,Ctime,C,hL,hInit,hState,hCh,hFlow,hWeighted,hProp,hTime,hC,selected⟩ :=
    exists_exact_seed_with_actual_first_packet_mixed_bounds_with_frame_bounds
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
theorem exists_exact_seed_with_actual_first_packet_mixed_bounds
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
            FirstOuterRayPacketMixedClass ray (fun w => (old.flow.ρ w.1 w.2)⁻¹)
              Rw (Cprop*G) (C*(G+(8:ℝ)*z)) := by
  intro Rm
  obtain ⟨L,Dinit,Kstate,Ch,Cflow,Cweighted,Cprop,Ctime,C,hL,hInit,hState,hCh,hFlow,hWeighted,hProp,hTime,hC,selected⟩ :=
    exists_exact_seed_with_actual_first_packet_mixed_bounds_with_geometry_scales
      basis hs hη hδ q bLin b hsq hLin hb hq (retainGraph := retainGraph)
  refine ⟨L,Dinit,Kstate,Ch,Cflow,Cweighted,Cprop,Ctime,C,hL,hInit,hState,hCh,hFlow,hWeighted,hProp,hTime,hC,selected.mono ?_⟩
  intro μ h
  obtain ⟨hμ,hX,old,hOld,hInitial,hBounds,hHess,hRadial,hWindow,hR,hG,state,
    ray,hTarget,hChild,_,_,hTimeClass,hPacket⟩ := h
  exact ⟨hμ,hX,old,hOld,hInitial,hBounds,hHess,hRadial,hWindow,hR,hG,state,
    ray,hTarget,hChild,hTimeClass,hPacket⟩

end ChaplyginBlowup.Seed
