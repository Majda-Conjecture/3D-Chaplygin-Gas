import ChaplyginBlowup.OuterSeedFlowSpatialClass
import ChaplyginBlowup.OuterSeedActualFirstRay
import ChaplyginBlowup.OuterSeedFirstFrameRanges

/-! The spatial class of the first parent maps along the actual Mach
selection, with the original corrected state on the same closed slab. -/

noncomputable section

open Set Filter
open scoped ContDiff ENNReal Topology

namespace ChaplyginBlowup.Seed

open Acoustic DerivativeWeight

/-- A common spatial class on the original two-time and endpoint
particle maps of the selected ray. -/
def FirstOuterRaySelectedSpatialClass
    {μ S ℓ K R : ℝ} {v : SpaceTime → Space}
    (ray : FirstOuterRayPhysicalFlow μ S ℓ K v) (budget : ℝ) : Prop :=
  let I := Icc (0:ℝ) (S/μ)
  ∃ H r A : ℝ, 1 ≤ H ∧ 1 ≤ r ∧ 0 ≤ A ∧ Real.log H+Real.log r+A ≤ budget ∧
    (∀ (n : ℕ), 2 ≤ n → ∀ (s t : I) x,
      let Y (y : Space) := ray.maps t ((ray.maps s).symm y)
      conjugatingWeight (5/4) R x*‖iteratedFDeriv ℝ n Y x‖ ≤ H*weight n A r) ∧
    ∀ (n : ℕ), 0 < n → ∀ (t : I) x,
      ‖iteratedFDeriv ℝ n (ray.maps t : Space → Space) x‖ ≤ H*weight n A r ∧
      ‖iteratedFDeriv ℝ n ((ray.maps t).symm : Space → Space) x‖ ≤ H*weight n A r

set_option synthInstance.maxHeartbeats 600000 in
set_option maxRecDepth 7500 in
set_option maxHeartbeats 16000000 in
/-- At every sufficiently small positive Mach number, the same exact
seed supplies its weighted state and the spatial class of the original
physical first-ray maps. The logarithmic constant is chosen first. -/
theorem exists_exact_seed_with_actual_first_ray_spatial_class_and_frame_bounds
    {ι : Type*} [Fintype ι] [DecidableEq ι] (basis : OrthonormalBasis ι ℝ AcousticFibre)
    {s η : ℝ} (hs : (5:ℝ)/2 < s) (hη : 0 < η) {δ : ℝ} (hδ : 0 < δ)
    (q bLin b : ℕ) (hsq : s < (q:ℝ)) (hLin : 5 ≤ bLin) (hb : bLin+10 ≤ b) (hq : q+4 ≤ b)
    (retainGraph : Bool := false) :
    let Rm : ℝ := s+11+s/η
    ∃ L Dinit Kstate Ch Cflow Cweighted C : ℝ,
      1 ≤ L ∧ 0 < Dinit ∧ 0 < Kstate ∧ 0 < Ch ∧ 0 ≤ Cflow ∧ 0 < Cweighted ∧ 0 < C ∧
      ∀ᶠ μ : ℝ in 𝓝[>] 0,
        let X := μ^(-1/(Rm*L))
        let z := X^(1/4:ℝ)
        let T := 6*X^(-(498:ℝ))/μ
        let S := outerSlowWidth z 0+6*outerSlowWidth z 1
        let I := Icc (0:ℝ) (S/μ)
        let ℓ := Real.exp (-8*z)
        let R := μ⁻¹*X^(9034:ℕ)
        let G := 1+(1+Rm)*Real.log (X^L)
        0 < μ ∧ 12000 ≤ X ∧
        ∃ old : ExactOuterLayer μ z 0,
          old.IsManuscriptSeed ∧
          ExactSeedInitialFourierBudget s (Dinit*μ^(1/(1+η):ℝ)) old.flow ∧
          SeedMachStateBound T μ Kstate old.flow ∧
          SeedMachEnthalpyHessianBound T μ X Ch old.flow ∧
          SeedSpatialRadialEnvelope T (ENNReal.ofReal δ) old.flow ∧
          S/μ < T ∧ 1 ≤ R ∧ 1 ≤ G ∧
          FirstOuterSeedState retainGraph (S/μ) T (X^L) R G b old.flow (Cweighted*G) ∧
          ContDiffOn ℝ ∞ (fun w : SpaceTime => (old.flow.v w.1 w.2,(old.flow.ρ w.1 w.2)⁻¹))
            (I ×ˢ (univ : Set Space)) ∧
          ∃ ray : FirstOuterRayPhysicalFlow μ S ℓ (Real.exp (Cflow*G)) (fun w => old.flow.v w.1 w.2),
            ray.data.targetTime = outerSlowWidth z 0 ∧ ray.data.hchild = outerShearSize z 1 ∧
            ray.data.Θ ≤ (4:ℝ)*X^(2:ℕ) ∧ ray.data.ε = (X^(500:ℕ))⁻¹ ∧ ray.data.σ = Real.sqrt ((X^(2:ℕ))⁻¹) ∧
            ray.data.nextCoupling ∈ Icc (1/2:ℝ) 2 ∧
            ray.data.nextTilt*(outerFrameScale z 1)^(2:ℕ) ∈ Icc (1/2:ℝ) 2 ∧ Real.log (1+S/μ) ≤ 7*G ∧
            FirstOuterRaySelectedSpatialClass (R := R) ray (C*G) := by
  intro Rm
  have entries := exists_exact_seed_with_actual_first_outer_ray_and_weighted_state
    basis hs hη hδ q bLin b hsq hLin hb hq (retainGraph := retainGraph)
  rcases entries with ⟨L,Dinit,Kstate,Ch,Cflow,Gbase,Cweighted,
    hL,hInit,hState,hCh,hFlow,hBase,hCWeighted,data⟩
  rcases exists_first_ray_particle_spatial_class with ⟨C₀,hC₀,spatial⟩
  let C := C₀*(8+Cflow+Cweighted)
  refine ⟨L,Dinit,Kstate,Ch,Cflow,Cweighted,C,hL,hInit,hState,hCh,hFlow,hCWeighted,
    by dsimp only [C]; positivity,data.mono ?_⟩
  intro μ h
  rcases h with ⟨hμ,hX,old,hOld,hInitial,hBounds,hHess,hRadial,slow,hWindow,hR,hG,hTime,hWeighted,hSmooth⟩
  let X := μ^(-1/(Rm*L))
  let z := X^(1/4:ℝ)
  let T := 6*X^(-(498:ℝ))/μ
  let S := outerSlowWidth z 0+6*outerSlowWidth z 1
  let G := 1+(1+Rm)*Real.log (X^L)
  have hx₁ : 1 ≤ X := (by norm_num : (1:ℝ) ≤ 12000).trans hX
  have hz : 1 ≤ z := Real.one_le_rpow hx₁ (by norm_num)
  have hS : 0 < S := add_pos (outerSlowWidth_pos hz 0)
    (mul_pos (by norm_num) (outerSlowWidth_pos hz 1))
  have hXpow : z^4 = X := by
    dsimp only [z]
    rw [← Real.rpow_natCast,← Real.rpow_mul (zero_le_one.trans hx₁)]
    norm_num
  have hWidth : outerSlowWidth z 0 = X^(-(498:ℝ)) := by
    change ((z^4)^498)⁻¹ = _
    rw [hXpow,Real.rpow_neg (zero_le_one.trans hx₁),Real.rpow_ofNat]
  have hEnd : old.target+6*outerSlowWidth z 0/μ = T := by rw [hOld.target,zero_add,hWidth]
  have selected := slow.exists_physical_flow_with_geometry_and_frame_data hμ hS (hWindow.trans_eq hEnd.symm)
  let ray := selected.choose
  have hTarget := selected.choose_spec.1
  have hChild := selected.choose_spec.2.1
  have hΘ := selected.choose_spec.2.2.1
  have hε := selected.choose_spec.2.2.2.1
  have hσ := selected.choose_spec.2.2.2.2.1
  have ha : ray.data.a = 1 := selected.choose_spec.2.2.2.2.2.1
  have hCoupling : |ray.data.nextCoupling-1| ≤ 22*(X^4)⁻¹ := by
    have hRaw : |ray.data.nextCoupling/ray.data.a-1| ≤ 22*(X^4)⁻¹ :=
      selected.choose_spec.2.2.2.2.2.2.1
    simpa only [ha,div_one] using hRaw
  have hFrame := first_outer_frame_ranges_of_seed_scale
    ((by norm_num : (4:ℝ) ≤ 12000).trans hX) hCoupling selected.choose_spec.2.2.2.2.2.2.2
  have hK : 1 ≤ Real.exp (Cflow*G) := Real.one_le_exp (mul_nonneg hFlow (zero_le_one.trans hG))
  have bounds := spatial ray hK (by norm_num) (by norm_num) hR hWeighted.weighted hSmooth
  rcases bounds with ⟨H,r,A,hH,hr,hA,hLog,hTwo,hMaps⟩
  have hBudget : Real.log H+Real.log r+A ≤ C*G := by
    apply hLog.trans
    dsimp only [C]
    rw [mul_assoc,Real.log_exp]
    exact mul_le_mul_of_nonneg_left (by nlinarith only [hG,hTime]) hC₀.le
  have hClass : FirstOuterRaySelectedSpatialClass (R := μ⁻¹*X^(9034:ℕ)) ray (C*G) :=
    ⟨H,r,A,hH,hr,hA,hBudget,hTwo,hMaps⟩
  exact ⟨hμ,hX,old,hOld,hInitial,hBounds,hHess,hRadial,hWindow,hR,hG,hWeighted,hSmooth,
    ray,hTarget,hChild,hΘ,hε,hσ,hFrame.1,hFrame.2,hTime,hClass⟩

set_option synthInstance.maxHeartbeats 700000 in
set_option maxRecDepth 8000 in
set_option maxHeartbeats 6000000 in
/-- Keep the previous interface by forgetting only the frame bounds. -/
theorem exists_exact_seed_with_actual_first_ray_spatial_class_and_geometry_scales
    {ι : Type*} [Fintype ι] [DecidableEq ι] (basis : OrthonormalBasis ι ℝ AcousticFibre)
    {s η : ℝ} (hs : (5:ℝ)/2 < s) (hη : 0 < η) {δ : ℝ} (hδ : 0 < δ)
    (q bLin b : ℕ) (hsq : s < (q:ℝ)) (hLin : 5 ≤ bLin) (hb : bLin+10 ≤ b) (hq : q+4 ≤ b)
    (retainGraph : Bool := false) :
    let Rm : ℝ := s+11+s/η
    ∃ L Dinit Kstate Ch Cflow Cweighted C : ℝ,
      1 ≤ L ∧ 0 < Dinit ∧ 0 < Kstate ∧ 0 < Ch ∧ 0 ≤ Cflow ∧ 0 < Cweighted ∧ 0 < C ∧
      ∀ᶠ μ : ℝ in 𝓝[>] 0,
        let X := μ^(-1/(Rm*L))
        let z := X^(1/4:ℝ)
        let T := 6*X^(-(498:ℝ))/μ
        let S := outerSlowWidth z 0+6*outerSlowWidth z 1
        let I := Icc (0:ℝ) (S/μ)
        let ℓ := Real.exp (-8*z)
        let R := μ⁻¹*X^(9034:ℕ)
        let G := 1+(1+Rm)*Real.log (X^L)
        0 < μ ∧ 12000 ≤ X ∧
        ∃ old : ExactOuterLayer μ z 0,
          old.IsManuscriptSeed ∧
          ExactSeedInitialFourierBudget s (Dinit*μ^(1/(1+η):ℝ)) old.flow ∧
          SeedMachStateBound T μ Kstate old.flow ∧
          SeedMachEnthalpyHessianBound T μ X Ch old.flow ∧
          SeedSpatialRadialEnvelope T (ENNReal.ofReal δ) old.flow ∧
          S/μ < T ∧ 1 ≤ R ∧ 1 ≤ G ∧
          FirstOuterSeedState retainGraph (S/μ) T (X^L) R G b old.flow (Cweighted*G) ∧
          ContDiffOn ℝ ∞ (fun w : SpaceTime => (old.flow.v w.1 w.2,(old.flow.ρ w.1 w.2)⁻¹))
            (I ×ˢ (univ : Set Space)) ∧
          ∃ ray : FirstOuterRayPhysicalFlow μ S ℓ (Real.exp (Cflow*G)) (fun w => old.flow.v w.1 w.2),
            ray.data.targetTime = outerSlowWidth z 0 ∧ ray.data.hchild = outerShearSize z 1 ∧
            ray.data.Θ ≤ (4:ℝ)*X^(2:ℕ) ∧ ray.data.ε = (X^(500:ℕ))⁻¹ ∧ ray.data.σ = Real.sqrt ((X^(2:ℕ))⁻¹) ∧ Real.log (1+S/μ) ≤ 7*G ∧
            FirstOuterRaySelectedSpatialClass (R := R) ray (C*G) := by
  intro Rm
  obtain ⟨L,Dinit,Kstate,Ch,Cflow,Cweighted,C,hL,hInit,hState,hCh,hFlow,hWeighted,hC,selected⟩ :=
    exists_exact_seed_with_actual_first_ray_spatial_class_and_frame_bounds
      basis hs hη hδ q bLin b hsq hLin hb hq (retainGraph := retainGraph)
  refine ⟨L,Dinit,Kstate,Ch,Cflow,Cweighted,C,hL,hInit,hState,hCh,hFlow,hWeighted,hC,selected.mono ?_⟩
  intro μ h
  obtain ⟨hμ,hX,old,hOld,hInitial,hBounds,hHess,hRadial,hWindow,hR,hG,state,smooth,
    ray,hTarget,hChild,hΘ,hε,hσ,_,_,hTime,space⟩ := h
  exact ⟨hμ,hX,old,hOld,hInitial,hBounds,hHess,hRadial,hWindow,hR,hG,state,smooth,
    ray,hTarget,hChild,hΘ,hε,hσ,hTime,space⟩

set_option synthInstance.maxHeartbeats 700000 in
set_option maxRecDepth 8000 in
set_option maxHeartbeats 6000000 in
/-- Preserve the previous public interface by forgetting only the extra scales. -/
theorem exists_exact_seed_with_actual_first_ray_spatial_class_and_scale
    {ι : Type*} [Fintype ι] [DecidableEq ι] (basis : OrthonormalBasis ι ℝ AcousticFibre)
    {s η : ℝ} (hs : (5:ℝ)/2 < s) (hη : 0 < η) {δ : ℝ} (hδ : 0 < δ)
    (q bLin b : ℕ) (hsq : s < (q:ℝ)) (hLin : 5 ≤ bLin) (hb : bLin+10 ≤ b) (hq : q+4 ≤ b)
    (retainGraph : Bool := false) :
    let Rm : ℝ := s+11+s/η
    ∃ L Dinit Kstate Ch Cflow Cweighted C : ℝ,
      1 ≤ L ∧ 0 < Dinit ∧ 0 < Kstate ∧ 0 < Ch ∧ 0 ≤ Cflow ∧ 0 < Cweighted ∧ 0 < C ∧
      ∀ᶠ μ : ℝ in 𝓝[>] 0,
        let X := μ^(-1/(Rm*L))
        let z := X^(1/4:ℝ)
        let T := 6*X^(-(498:ℝ))/μ
        let S := outerSlowWidth z 0+6*outerSlowWidth z 1
        let I := Icc (0:ℝ) (S/μ)
        let ℓ := Real.exp (-8*z)
        let R := μ⁻¹*X^(9034:ℕ)
        let G := 1+(1+Rm)*Real.log (X^L)
        0 < μ ∧ 12000 ≤ X ∧
        ∃ old : ExactOuterLayer μ z 0,
          old.IsManuscriptSeed ∧
          ExactSeedInitialFourierBudget s (Dinit*μ^(1/(1+η):ℝ)) old.flow ∧
          SeedMachStateBound T μ Kstate old.flow ∧
          SeedMachEnthalpyHessianBound T μ X Ch old.flow ∧
          SeedSpatialRadialEnvelope T (ENNReal.ofReal δ) old.flow ∧
          S/μ < T ∧ 1 ≤ R ∧ 1 ≤ G ∧
          FirstOuterSeedState retainGraph (S/μ) T (X^L) R G b old.flow (Cweighted*G) ∧
          ContDiffOn ℝ ∞ (fun w : SpaceTime => (old.flow.v w.1 w.2,(old.flow.ρ w.1 w.2)⁻¹))
            (I ×ˢ (univ : Set Space)) ∧
          ∃ ray : FirstOuterRayPhysicalFlow μ S ℓ (Real.exp (Cflow*G)) (fun w => old.flow.v w.1 w.2),
            ray.data.targetTime = outerSlowWidth z 0 ∧ ray.data.hchild = outerShearSize z 1 ∧
            ray.data.Θ ≤ (4:ℝ)*X^(2:ℕ) ∧ ray.data.ε = (X^(500:ℕ))⁻¹ ∧ Real.log (1+S/μ) ≤ 7*G ∧
            FirstOuterRaySelectedSpatialClass (R := R) ray (C*G) := by
  intro Rm
  obtain ⟨L,Dinit,Kstate,Ch,Cflow,Cweighted,C,hL,hInit,hState,hCh,hFlow,hWeighted,hC,selected⟩ :=
    exists_exact_seed_with_actual_first_ray_spatial_class_and_geometry_scales
      basis hs hη hδ q bLin b hsq hLin hb hq (retainGraph := retainGraph)
  refine ⟨L,Dinit,Kstate,Ch,Cflow,Cweighted,C,hL,hInit,hState,hCh,hFlow,hWeighted,hC,selected.mono ?_⟩
  intro μ h
  obtain ⟨hμ,hX,old,hOld,hInitial,hBounds,hHess,hRadial,hWindow,hR,hG,state,smooth,
    ray,hTarget,hChild,hΘ,hε,_,hTime,space⟩ := h
  exact ⟨hμ,hX,old,hOld,hInitial,hBounds,hHess,hRadial,hWindow,hR,hG,state,smooth,
    ray,hTarget,hChild,hΘ,hε,hTime,space⟩

/-- Spatial class on the actual first ray, with its original state class. -/
theorem exists_exact_seed_with_actual_first_ray_spatial_class
    {ι : Type*} [Fintype ι] [DecidableEq ι] (basis : OrthonormalBasis ι ℝ AcousticFibre)
    {s η : ℝ} (hs : (5:ℝ)/2 < s) (hη : 0 < η) {δ : ℝ} (hδ : 0 < δ)
    (q bLin b : ℕ) (hsq : s < (q:ℝ)) (hLin : 5 ≤ bLin) (hb : bLin+10 ≤ b) (hq : q+4 ≤ b) :
    let Rm : ℝ := s+11+s/η
    ∃ L Dinit Kstate Ch Cflow Cweighted C : ℝ,
      1 ≤ L ∧ 0 < Dinit ∧ 0 < Kstate ∧ 0 < Ch ∧ 0 ≤ Cflow ∧ 0 < Cweighted ∧ 0 < C ∧
      ∀ᶠ μ : ℝ in 𝓝[>] 0,
        let X := μ^(-1/(Rm*L))
        let z := X^(1/4:ℝ)
        let T := 6*X^(-(498:ℝ))/μ
        let S := outerSlowWidth z 0+6*outerSlowWidth z 1
        let I := Icc (0:ℝ) (S/μ)
        let ℓ := Real.exp (-8*z)
        let R := μ⁻¹*X^(9034:ℕ)
        let G := 1+(1+Rm)*Real.log (X^L)
        0 < μ ∧ 12000 ≤ X ∧
        ∃ old : ExactOuterLayer μ z 0,
          old.IsManuscriptSeed ∧
          ExactSeedInitialFourierBudget s (Dinit*μ^(1/(1+η):ℝ)) old.flow ∧
          SeedMachStateBound T μ Kstate old.flow ∧
          SeedMachEnthalpyHessianBound T μ X Ch old.flow ∧
          SeedSpatialRadialEnvelope T (ENNReal.ofReal δ) old.flow ∧
          S/μ < T ∧ 1 ≤ R ∧ 1 ≤ G ∧
          WeightedSeedStateClass old.flow (S/μ) (5/4) R (Cweighted*G) ∧
          ContDiffOn ℝ ∞ (fun w : SpaceTime => (old.flow.v w.1 w.2,(old.flow.ρ w.1 w.2)⁻¹))
            (I ×ˢ (univ : Set Space)) ∧
          ∃ ray : FirstOuterRayPhysicalFlow μ S ℓ (Real.exp (Cflow*G)) (fun w => old.flow.v w.1 w.2),
            ray.data.targetTime = outerSlowWidth z 0 ∧ ray.data.hchild = outerShearSize z 1 ∧
            ∃ H r A : ℝ, 1 ≤ H ∧ 1 ≤ r ∧ 0 ≤ A ∧ Real.log H+Real.log r+A ≤ C*G ∧
              (∀ (n : ℕ), 2 ≤ n → ∀ (s t : I) x,
                let Y (y : Space) := ray.maps t ((ray.maps s).symm y)
                conjugatingWeight (5/4) R x*‖iteratedFDeriv ℝ n Y x‖ ≤ H*weight n A r) ∧
              ∀ (n : ℕ), 0 < n → ∀ (t : I) x,
                ‖iteratedFDeriv ℝ n (ray.maps t : Space → Space) x‖ ≤ H*weight n A r ∧
                ‖iteratedFDeriv ℝ n ((ray.maps t).symm : Space → Space) x‖ ≤ H*weight n A r := by
  intro Rm
  have entries := exists_exact_seed_with_actual_first_ray_spatial_class_and_scale
    basis hs hη hδ q bLin b hsq hLin hb hq
  rcases entries with ⟨L,Dinit,Kstate,Ch,Cflow,Cweighted,C,
    hL,hInit,hState,hCh,hFlow,hCWeighted,hC,data⟩
  refine ⟨L,Dinit,Kstate,Ch,Cflow,Cweighted,C,hL,hInit,hState,hCh,hFlow,hCWeighted,hC,data.mono ?_⟩
  intro μ h
  rcases h with ⟨hμ,hX,old,hOld,hInitial,hBounds,hHess,hRadial,hWindow,hR,hG,hWeighted,hSmooth,
    ray,hTarget,hChild,_,_,_,space⟩
  exact ⟨hμ,hX,old,hOld,hInitial,hBounds,hHess,hRadial,hWindow,hR,hG,hWeighted,hSmooth,
    ray,hTarget,hChild,space⟩

end ChaplyginBlowup.Seed
