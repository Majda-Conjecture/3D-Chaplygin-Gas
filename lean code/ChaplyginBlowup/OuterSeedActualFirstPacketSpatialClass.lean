import ChaplyginBlowup.OuterSeedFirstRayPropagationCost
import ChaplyginBlowup.OuterSeedFirstPacketSpatialBudget
import ChaplyginBlowup.OuterSeedFirstRayTimeTensorClass

/-! The actual first packet inherits its spatial and angular estimates
from the same Mach-selected exact seed and the same Gram ray. -/

noncomputable section

open Set Filter
open scoped ContDiff ENNReal Topology

namespace ChaplyginBlowup.Seed

open Acoustic TimeSobolev

/-- The propagation and leading-profile budgets of the selected
first packet, for every requested finite truncation of order at least two. -/
def FirstOuterRayPacketSpatialClass {μ S ℓ K : ℝ} {v : SpaceTime → Space}
    (ray : FirstOuterRayPhysicalFlow μ S ℓ K v)
    (c : SpaceTime → ℝ) (Rw propagationBudget profileBudget : ℝ) : Prop :=
  let J : ℝ := (K^2*(560*ray.data.Θ^10/ray.data.ε))*(1+S/μ)
  1 ≤ J ∧ Real.log J ≤ propagationBudget ∧
    ∀ (hμ : 0 ≤ μ) (N : ℕ), 1 < N →
      FirstOuterPacketSpatialAngleBounds ray hμ c N (5/4) Rw profileBudget

/-- The original first packet with the label derivative bounds of its
normalized amplitude, along with the actual Gram propagation price. -/
def FirstOuterRayPacketLabelClass {μ S ℓ K : ℝ} {v : SpaceTime → Space}
    (ray : FirstOuterRayPhysicalFlow μ S ℓ K v)
    (c : SpaceTime → ℝ) (Rw propagationBudget profileBudget : ℝ) : Prop :=
  let J : ℝ := (K^2*(560*ray.data.Θ^10/ray.data.ε))*(1+S/μ)
  1 ≤ J ∧ Real.log J ≤ propagationBudget ∧
    ∀ (hμ : 0 ≤ μ) (N : ℕ), 1 < N →
      FirstOuterPacketSpatialAngleLabelBounds ray hμ c N (5/4) Rw profileBudget

theorem FirstOuterRayPacketLabelClass.spatialClass {μ S ℓ K Rw p b : ℝ}
    {v : SpaceTime → Space} {ray : FirstOuterRayPhysicalFlow μ S ℓ K v}
    {c : SpaceTime → ℝ} (h : FirstOuterRayPacketLabelClass ray c Rw p b) :
    FirstOuterRayPacketSpatialClass ray c Rw p b :=
  ⟨h.1,h.2.1,fun hμ N hN => (h.2.2 hμ N hN).spatialAngleBounds⟩

set_option synthInstance.maxHeartbeats 550000 in
set_option maxRecDepth 7500 in
set_option maxHeartbeats 29000000 in
/-- The selected ray simultaneously supplies the first two profiles, the
normalized spatial–angular bounds on the first profile, their label amplitude bounds,
and the actual parent velocity and normal time grades. The original cutoff cost `8*z`
enters the spatial–angular packet budget. -/
theorem exists_exact_seed_with_actual_first_packet_label_and_parent_time_bounds_with_frame_bounds
    {ι : Type*} [Fintype ι] [DecidableEq ι] (basis : OrthonormalBasis ι ℝ AcousticFibre)
    {s η : ℝ} (hs : (5:ℝ)/2 < s) (hη : 0 < η) {δ : ℝ} (hδ : 0 < δ)
    (q bLin b : ℕ) (hsq : s < (q:ℝ)) (hLin : 5 ≤ bLin) (hb : bLin+10 ≤ b) (hq : q+4 ≤ b)
    (retainGraph : Bool := false) :
    let Rm : ℝ := s+11+s/η
    ∃ L Dinit Kstate Ch Cflow Cweighted Cprop Ctime Cspace C : ℝ,
      1 ≤ L ∧ 0 < Dinit ∧ 0 < Kstate ∧ 0 < Ch ∧ 0 ≤ Cflow ∧ 0 < Cweighted ∧ 0 < Cprop ∧ 0 < Ctime ∧ 0 < Cspace ∧ 0 < C ∧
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
            FirstOuterRaySelectedSpatialClass (R := Rw) ray (Cspace*G) ∧
            FirstOuterRayPacketLabelClass ray (fun w => (old.flow.ρ w.1 w.2)⁻¹)
              Rw (Cprop*G) (C*(G+(8:ℝ)*z)) := by
  intro Rm
  have selected := exists_exact_seed_with_actual_first_ray_spatial_class_and_frame_bounds
    basis hs hη hδ q bLin b hsq hLin hb hq (retainGraph := retainGraph)
  rcases selected with ⟨L,Dinit,Kstate,Ch,Cflow,Cweighted,Cspace,
    hL,hInit,hState,hCh,hFlow,hCweighted,hCspace,selection⟩
  rcases exists_first_ray_actual_gram_amplitude_jets with ⟨Cgram,hCgram,gram⟩
  rcases exists_first_packet_spatial_angle_label_class_of_gram with ⟨Cpacket,hCpacket,packet⟩
  rcases exists_first_ray_velocity_normal_time_class_of_state with ⟨Ct,hCt,readTime⟩
  let Ctime := Ct*(1+Cweighted+Cspace)
  let Cprop := Real.log 560+10*Real.log 4+527+2*Cflow
  let Cg := Cgram*(1+Cflow+Cspace+Cweighted)
  let D := 1+Cg+Cspace+Cprop
  let C := Cpacket*D
  have hCprop : 0 < Cprop := by
    have := Real.log_nonneg (by norm_num : (1:ℝ) ≤ 560)
    have := Real.log_nonneg (by norm_num : (1:ℝ) ≤ 4)
    dsimp only [Cprop]
    positivity
  have hCg : 0 < Cg := by dsimp only [Cg]; positivity
  have hD : 1 ≤ D := by dsimp only [D]; linarith only [hCg,hCspace,hCprop]
  have hC : 0 < C := mul_pos hCpacket (zero_lt_one.trans_le hD)
  have hCtime : 0 < Ctime := by dsimp only [Ctime]; positivity
  refine ⟨L,Dinit,Kstate,Ch,Cflow,Cweighted,Cprop,Ctime,Cspace,C,hL,hInit,hState,hCh,hFlow,hCweighted,hCprop,hCtime,hCspace,
    hC,selection.mono ?_⟩
  intro μ h
  rcases h with ⟨hμ,hX,old,hOld,hInitial,hBounds,hHess,hRadial,hWindow,hRw,hG,hWeighted,hSmooth,
    ray,hTarget,hChild,hΘ,hε,hσ,hCoupling,hTilt,hTime,space⟩
  have hParentTime := readTime ray hWeighted.weighted hSmooth space
  have originalSpace := space
  rcases space with ⟨Hx,rx,Ax,hHx,hrx,hAx,hSpaceCost,_,hJets⟩
  let X := μ^(-1/(Rm*L))
  let z := X^(1/4:ℝ)
  let Tseed := 6*X^(-(498:ℝ))/μ
  let S := outerSlowWidth z 0+6*outerSlowWidth z 1
  let T := S/μ
  let ℓ := Real.exp (-8*z)
  let G := 1+(1+Rm)*Real.log (X^L)
  let K := Real.exp (Cflow*G)
  let Λ := D*G+8*z
  have hX₁ : 1 ≤ X := (by norm_num : (1:ℝ) ≤ 12000).trans hX
  have hG₀ := zero_le_one.trans hG
  have hz : 0 ≤ z := Real.rpow_nonneg (zero_le_one.trans hX₁) _
  have hℓ : 0 < ℓ := Real.exp_pos _
  have hℓ₁ : ℓ ≤ 1 := Real.exp_le_one_iff.mpr (mul_nonpos_of_nonpos_of_nonneg (by norm_num) hz)
  have hK : 1 ≤ K := Real.one_le_exp (mul_nonneg hFlow hG₀)
  have hRm : 0 ≤ Rm := by
    have hs' : 0 ≤ s := (by norm_num : (0:ℝ) ≤ 5/2).trans hs.le
    dsimp only [Rm]
    positivity
  have hLogX : Real.log X ≤ G := by
    have hlog := Real.log_nonneg hX₁
    dsimp only [G]
    rw [Real.log_rpow (zero_lt_one.trans_le hX₁)]
    have hLx : Real.log X ≤ L*Real.log X := le_mul_of_one_le_left hlog hL
    have hRmx : L*Real.log X ≤ (1+Rm)*(L*Real.log X) :=
      le_mul_of_one_le_left (by positivity) (le_add_of_nonneg_right hRm)
    linarith only [hLx,hRmx]
  have hLogK : Real.log K ≤ Cflow*G := (Real.log_exp (Cflow*G)).le
  have hTimeBudget : Ct*(1+Cweighted*G+Cspace*G) ≤ Ctime*G := by
    dsimp only [Ctime]
    rw [mul_assoc]
    exact mul_le_mul_of_nonneg_left (by nlinarith only [hG]) hCt.le
  have hProp := ray.gram_propagation_log_le (Cflow := Cflow) hX₁ hK hG hΘ hε hTime hLogK hLogX
  have hAll := gram ray hμ hℓ hK (by norm_num) hHx hrx hAx hWeighted.weighted hSmooth
    (fun n hn t x => (hJets n hn t x).1)
  have hGramCost : Cgram*(1+Real.log K+(Real.log Hx+Real.log rx+Ax)+Cweighted*G) ≤ Cg*G := by
    dsimp only [K,Cg]
    rw [Real.log_exp,mul_assoc]
    exact mul_le_mul_of_nonneg_left (by nlinarith only [hG,hSpaceCost]) hCgram.le
  have hΛ : 1 ≤ Λ := hG.trans (by dsimp only [Λ]; nlinarith only [mul_nonneg (sub_nonneg.mpr hD) hG₀,hz])
  have cap (d : ℝ) (hd : d ≤ D) : d*G ≤ Λ :=
    (mul_le_mul_of_nonneg_right hd hG₀).trans (le_add_of_nonneg_right (by positivity))
  have hSpaceΛ : Real.log Hx+Real.log rx+Ax ≤ Λ := hSpaceCost.trans
    (cap Cspace (by dsimp only [D]; linarith only [hCg,hCprop]))
  have hGramΛ : Cg*G ≤ Λ := cap Cg (by dsimp only [D]; linarith only [hCspace,hCprop])
  have hPropΛ : Cprop*G ≤ Λ := cap Cprop (by dsimp only [D]; linarith only [hCspace,hCg])
  have hCutΛ : Real.log ℓ⁻¹ ≤ Λ := by
    dsimp only [ℓ,Λ]
    rw [Real.log_inv,Real.log_exp]
    linarith only [mul_nonneg (zero_le_one.trans hD) hG₀]
  have hBudget : Cpacket*Λ ≤ C*(G+8*z) := by
    dsimp only [Λ,C]
    rw [mul_assoc]
    apply mul_le_mul_of_nonneg_left _ hCpacket.le
    nlinarith only [mul_nonneg (sub_nonneg.mpr hD) hz]
  have hPow : z^4 = X := by
    dsimp only [z]
    rw [← Real.rpow_natCast,← Real.rpow_mul (zero_le_one.trans hX₁)]
    norm_num
  have hWidth : outerSlowWidth z 0 = X^(-(498:ℝ)) := by
    change ((z^4)^498)⁻¹ = _
    rw [hPow,Real.rpow_neg (zero_le_one.trans hX₁),Real.rpow_ofNat]
  have hEnd : old.target+6*outerSlowWidth z 0/μ = Tseed := by rw [hOld.target,zero_add,hWidth]
  have hcPos (w : SpaceTime) (hw : w ∈ Icc (0:ℝ) T ×ˢ (univ : Set Space)) :
      0 < (old.flow.ρ w.1 w.2)⁻¹ :=
    inv_pos.mpr (old.solves.positiveRho w.1 ⟨hw.1.1,(hw.1.2.trans_lt hWindow).trans_eq hEnd.symm⟩ w.2)
  refine ⟨hμ,hX,old,hOld,hInitial,hBounds,hHess,hRadial,hWindow,hRw,hG,hWeighted,
    ray,hTarget,hChild,hΘ,hσ,hCoupling,hTilt,hParentTime.mono_budget hTimeBudget,originalSpace,hProp.1,hProp.2,?_⟩
  intro hm N hN
  have h := packet (aw := (5:ℝ)/4) ray hμ hℓ hℓ₁ (zero_le_one.trans hK) hHx hrx hAx (by norm_num)
    (zero_lt_one.trans_le hRw) hΛ hSpaceΛ hCutΛ hProp.1 (hProp.2.trans hPropΛ)
    (hAll.mono_budget (hGramCost.trans hGramΛ)) (fun n hn t x => (hJets n hn t x).2)
    hN hSmooth.snd hcPos
  exact h.mono_budget hBudget

set_option synthInstance.maxHeartbeats 700000 in
set_option maxRecDepth 8000 in
set_option maxHeartbeats 6000000 in
/-- Preserve the previous interface on the same geometric witness. -/
theorem exists_exact_seed_with_actual_first_packet_label_and_parent_time_bounds_with_geometry_scales
    {ι : Type*} [Fintype ι] [DecidableEq ι] (basis : OrthonormalBasis ι ℝ AcousticFibre)
    {s η : ℝ} (hs : (5:ℝ)/2 < s) (hη : 0 < η) {δ : ℝ} (hδ : 0 < δ)
    (q bLin b : ℕ) (hsq : s < (q:ℝ)) (hLin : 5 ≤ bLin) (hb : bLin+10 ≤ b) (hq : q+4 ≤ b)
    (retainGraph : Bool := false) :
    let Rm : ℝ := s+11+s/η
    ∃ L Dinit Kstate Ch Cflow Cweighted Cprop Ctime Cspace C : ℝ,
      1 ≤ L ∧ 0 < Dinit ∧ 0 < Kstate ∧ 0 < Ch ∧ 0 ≤ Cflow ∧ 0 < Cweighted ∧ 0 < Cprop ∧ 0 < Ctime ∧ 0 < Cspace ∧ 0 < C ∧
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
            FirstOuterRaySelectedSpatialClass (R := Rw) ray (Cspace*G) ∧
            FirstOuterRayPacketLabelClass ray (fun w => (old.flow.ρ w.1 w.2)⁻¹)
              Rw (Cprop*G) (C*(G+(8:ℝ)*z)) := by
  intro Rm
  obtain ⟨L,Dinit,Kstate,Ch,Cflow,Cweighted,Cprop,Ctime,Cspace,C,hL,hInit,hState,hCh,hFlow,hWeighted,hProp,hTime,hSpace,hC,selected⟩ :=
    exists_exact_seed_with_actual_first_packet_label_and_parent_time_bounds_with_frame_bounds
      basis hs hη hδ q bLin b hsq hLin hb hq (retainGraph := retainGraph)
  refine ⟨L,Dinit,Kstate,Ch,Cflow,Cweighted,Cprop,Ctime,Cspace,C,hL,hInit,hState,hCh,hFlow,hWeighted,hProp,hTime,hSpace,hC,selected.mono ?_⟩
  intro μ h
  obtain ⟨hμ,hX,old,hOld,hInitial,hBounds,hHess,hRadial,hWindow,hR,hG,state,
    ray,hTarget,hChild,hΘ,hσ,_,_,hTimeClass,hSpaceClass,hPacket⟩ := h
  exact ⟨hμ,hX,old,hOld,hInitial,hBounds,hHess,hRadial,hWindow,hR,hG,state,
    ray,hTarget,hChild,hΘ,hσ,hTimeClass,hSpaceClass,hPacket⟩

set_option synthInstance.maxHeartbeats 700000 in
set_option maxRecDepth 8000 in
set_option maxHeartbeats 6000000 in
/-- Preserve the previous public interface by forgetting only the extra scales. -/
theorem exists_exact_seed_with_actual_first_packet_label_and_parent_time_bounds
    {ι : Type*} [Fintype ι] [DecidableEq ι] (basis : OrthonormalBasis ι ℝ AcousticFibre)
    {s η : ℝ} (hs : (5:ℝ)/2 < s) (hη : 0 < η) {δ : ℝ} (hδ : 0 < δ)
    (q bLin b : ℕ) (hsq : s < (q:ℝ)) (hLin : 5 ≤ bLin) (hb : bLin+10 ≤ b) (hq : q+4 ≤ b)
    (retainGraph : Bool := false) :
    let Rm : ℝ := s+11+s/η
    ∃ L Dinit Kstate Ch Cflow Cweighted Cprop Ctime Cspace C : ℝ,
      1 ≤ L ∧ 0 < Dinit ∧ 0 < Kstate ∧ 0 < Ch ∧ 0 ≤ Cflow ∧ 0 < Cweighted ∧ 0 < Cprop ∧ 0 < Ctime ∧ 0 < Cspace ∧ 0 < C ∧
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
            FirstOuterRaySelectedSpatialClass (R := Rw) ray (Cspace*G) ∧
            FirstOuterRayPacketLabelClass ray (fun w => (old.flow.ρ w.1 w.2)⁻¹)
              Rw (Cprop*G) (C*(G+(8:ℝ)*z)) := by
  intro Rm
  obtain ⟨L,Dinit,Kstate,Ch,Cflow,Cweighted,Cprop,Ctime,Cspace,C,hL,hInit,hState,hCh,hFlow,hWeighted,hProp,hTime,hSpace,hC,selected⟩ :=
    exists_exact_seed_with_actual_first_packet_label_and_parent_time_bounds_with_geometry_scales
      basis hs hη hδ q bLin b hsq hLin hb hq (retainGraph := retainGraph)
  refine ⟨L,Dinit,Kstate,Ch,Cflow,Cweighted,Cprop,Ctime,Cspace,C,hL,hInit,hState,hCh,hFlow,hWeighted,hProp,hTime,hSpace,hC,selected.mono ?_⟩
  intro μ h
  obtain ⟨hμ,hX,old,hOld,hInitial,hBounds,hHess,hRadial,hWindow,hR,hG,state,
    ray,hTarget,hChild,_,_,hTimeClass,hSpaceClass,hPacket⟩ := h
  exact ⟨hμ,hX,old,hOld,hInitial,hBounds,hHess,hRadial,hWindow,hR,hG,state,
    ray,hTarget,hChild,hTimeClass,hSpaceClass,hPacket⟩

set_option synthInstance.maxHeartbeats 550000 in
set_option maxRecDepth 7500 in
set_option maxHeartbeats 29000000 in
/-- The selected ray simultaneously supplies the first two profiles, the
normalized spatial–angular bounds on the first profile, and the actual
parent velocity and normal time grades. The original cutoff cost `8*z`
enters the spatial–angular packet budget. -/
theorem exists_exact_seed_with_actual_first_packet_and_parent_time_bounds
    {ι : Type*} [Fintype ι] [DecidableEq ι] (basis : OrthonormalBasis ι ℝ AcousticFibre)
    {s η : ℝ} (hs : (5:ℝ)/2 < s) (hη : 0 < η) {δ : ℝ} (hδ : 0 < δ)
    (q bLin b : ℕ) (hsq : s < (q:ℝ)) (hLin : 5 ≤ bLin) (hb : bLin+10 ≤ b) (hq : q+4 ≤ b) :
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
          WeightedSeedStateClass old.flow T (5/4) Rw (Cweighted*G) ∧
          ∃ ray : FirstOuterRayPhysicalFlow μ S ℓ K (fun w => old.flow.v w.1 w.2),
            ray.data.targetTime = outerSlowWidth z 0 ∧ ray.data.hchild = outerShearSize z 1 ∧
            FirstOuterRayVelocityNormalTimeClass ray (Ctime*G) ∧
            FirstOuterRayPacketSpatialClass ray (fun w => (old.flow.ρ w.1 w.2)⁻¹)
              Rw (Cprop*G) (C*(G+(8:ℝ)*z)) := by
  intro Rm
  have actual := exists_exact_seed_with_actual_first_packet_label_and_parent_time_bounds
    basis hs hη hδ q bLin b hsq hLin hb hq
  rcases actual with ⟨L,Dinit,Kstate,Ch,Cflow,Cweighted,Cprop,Ctime,Cspace,C,hL,hInit,hState,hCh,hFlow,hCweighted,
    hCprop,hCtime,_,hC,selection⟩
  refine ⟨L,Dinit,Kstate,Ch,Cflow,Cweighted,Cprop,Ctime,C,hL,hInit,hState,hCh,hFlow,hCweighted,hCprop,hCtime,hC,
    selection.mono ?_⟩
  intro μ h
  rcases h with ⟨hμ,hX,old,hOld,hInitial,hBounds,hHess,hRadial,hWindow,hRw,hG,hWeighted,
    ray,hTarget,hChild,hTime,_,hPacket⟩
  exact ⟨hμ,hX,old,hOld,hInitial,hBounds,hHess,hRadial,hWindow,hRw,hG,hWeighted,
    ray,hTarget,hChild,hTime,hPacket.spatialClass⟩

set_option synthInstance.maxHeartbeats 550000 in
set_option maxRecDepth 7500 in
set_option maxHeartbeats 29000000 in
/-- The first two profile cancellations and the normalized spatial–angular
bounds for the first profile use the same actual parent ray. Uniform
constants are fixed before Mach selection, and the cost of the original
oscillatory cutoff enters as `8*z`. -/
theorem exists_exact_seed_with_actual_first_packet_spatial_angle_bounds
    {ι : Type*} [Fintype ι] [DecidableEq ι] (basis : OrthonormalBasis ι ℝ AcousticFibre)
    {s η : ℝ} (hs : (5:ℝ)/2 < s) (hη : 0 < η) {δ : ℝ} (hδ : 0 < δ)
    (q bLin b : ℕ) (hsq : s < (q:ℝ)) (hLin : 5 ≤ bLin) (hb : bLin+10 ≤ b) (hq : q+4 ≤ b) :
    let Rm : ℝ := s+11+s/η
    ∃ L Dinit Kstate Ch Cflow Cweighted Cprop C : ℝ,
      1 ≤ L ∧ 0 < Dinit ∧ 0 < Kstate ∧ 0 < Ch ∧ 0 ≤ Cflow ∧ 0 < Cweighted ∧ 0 < Cprop ∧ 0 < C ∧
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
          WeightedSeedStateClass old.flow T (5/4) Rw (Cweighted*G) ∧
          ∃ ray : FirstOuterRayPhysicalFlow μ S ℓ K (fun w => old.flow.v w.1 w.2),
            ray.data.targetTime = outerSlowWidth z 0 ∧ ray.data.hchild = outerShearSize z 1 ∧
            FirstOuterRayPacketSpatialClass ray (fun w => (old.flow.ρ w.1 w.2)⁻¹)
              Rw (Cprop*G) (C*(G+(8:ℝ)*z)) := by
  intro Rm
  have actual := exists_exact_seed_with_actual_first_packet_and_parent_time_bounds
    basis hs hη hδ q bLin b hsq hLin hb hq
  rcases actual with ⟨L,Dinit,Kstate,Ch,Cflow,Cweighted,Cprop,Ctime,C,hL,hInit,hState,hCh,hFlow,hCweighted,
    hCprop,_,hC,selection⟩
  refine ⟨L,Dinit,Kstate,Ch,Cflow,Cweighted,Cprop,C,hL,hInit,hState,hCh,hFlow,hCweighted,hCprop,hC,
    selection.mono ?_⟩
  intro μ h
  rcases h with ⟨hμ,hX,old,hOld,hInitial,hBounds,hHess,hRadial,hWindow,hRw,hG,hWeighted,
    ray,hTarget,hChild,_,hPacket⟩
  exact ⟨hμ,hX,old,hOld,hInitial,hBounds,hHess,hRadial,hWindow,hRw,hG,hWeighted,ray,hTarget,hChild,hPacket⟩

end ChaplyginBlowup.Seed
