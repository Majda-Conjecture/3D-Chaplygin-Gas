import ChaplyginBlowup.OuterActualSeedExactCorrectionAtMach
import ChaplyginBlowup.OuterSeedFirstCenterFrame

/-! Choose the first slow-time window together with the same Mach
threshold and the uniform old-base and Newton flow constants. -/

noncomputable section

open Set Filter
open scoped Topology

namespace ChaplyginBlowup.Seed

open Acoustic

set_option synthInstance.maxHeartbeats 600000 in
set_option maxRecDepth 7500 in
set_option maxHeartbeats 16000000 in
/-- Lower the Mach threshold for the first-ray schedule using the
actual old-base constant already fixed in the exact seed selection. -/
theorem exists_exact_seed_at_manuscript_mach_with_first_ray_schedule
    {ι : Type*} [Fintype ι] [DecidableEq ι] (basis : OrthonormalBasis ι ℝ AcousticFibre)
    {s η : ℝ} (hs : (5:ℝ)/2 < s) (hη : 0 < η) {δ : ℝ} (hδ : 0 < δ)
    (q bLin b : ℕ) (hsq : s < (q:ℝ)) (hLin : 5 ≤ bLin) (hb : bLin+10 ≤ b) (hq : q+4 ≤ b) :
    let Rm : ℝ := s+11+s/η
    ∃ (N qProfile : ℕ) (L Cq Dinit Kstate Ccenter Ch Cflow Gbase : ℝ),
      2 ≤ N ∧ 1 ≤ L ∧ 0 < Cq ∧ 0 < Dinit ∧ 0 < Kstate ∧ 0 < Ccenter ∧ 0 < Ch ∧
      0 ≤ Cflow ∧ 1 ≤ Gbase ∧ 1506 < Rm*L ∧
      ((qProfile*2+3:ℕ):ℝ) < L ∧ SeedFirstRayFrequencyMargin qProfile L ∧
      ∀ (Cgeom K : ℝ) (d : ℕ), 0 ≤ Cgeom →
        ∀ᶠ μ : ℝ in 𝓝[>] 0,
          let X := μ^(-1/(Rm*L))
          0 < μ ∧ FirstSeedRaySchedule X Cgeom Gbase K d ∧
          SeedFirstRayCenterPayment N qProfile X L Ccenter ∧
          HasExactSeedCorrectionAtMachWithBounds (some Ch) (some δ) Rm L Cq Dinit Kstate Ccenter s η
            N qProfile q b μ (flowCap := some Cflow) (baseCap := some Gbase) := by
  intro Rm
  have selected := exists_exact_seed_correction_at_manuscript_mach_with_uniform_flow_and_center_budgets
    basis hs hη hδ q bLin b hsq hLin hb hq
  rcases selected with ⟨N,qProfile,L,Cq,Dinit,Kstate,Ccenter,Ch,Cflow,Gbase,hN,hL,hCq,hInit,hState,
    hCenter,hH,hFlow,hBase,hTime,hFreq,hMargin,seed⟩
  refine ⟨N,qProfile,L,Cq,Dinit,Kstate,Ccenter,Ch,Cflow,Gbase,hN,hL,hCq,hInit,hState,hCenter,hH,
    hFlow,hBase,hTime,hFreq,hMargin,?_⟩
  intro Cgeom K d hGeom
  have hPositive : ∀ᶠ μ : ℝ in 𝓝[>] 0, 0 < μ := self_mem_nhdsWithin
  have window := eventually_first_seed_ray_schedule_at_mach ((by norm_num : (0:ℝ) < 1506).trans hTime)
    Cgeom Gbase K hGeom d
  filter_upwards [hPositive,window,seed] with μ hμ hWindow hSeed
  exact ⟨hμ,hWindow,hSeed⟩

end ChaplyginBlowup.Seed
