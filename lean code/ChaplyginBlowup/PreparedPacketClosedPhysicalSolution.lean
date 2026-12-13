import ChaplyginBlowup.ExactPacketWeightedPhysicalSlices
import ChaplyginBlowup.SeedClosedNewtonSolutionFromNormalizedReadout

/-! Recover a single closed physical Newton solution from the corrected
weighted state and its particle maps. -/

noncomputable section
open Set MeasureTheory
open scoped ContDiff ENNReal
namespace ChaplyginBlowup.Seed
open Acoustic TimeSobolev Sobolev

set_option maxRecDepth 14000 in
set_option maxHeartbeats 20000000 in
/-- Normalize a weighted packet readout on its own finite trial. The
returned velocity and inverse density use the pointwise representative
of the same corrected weighted trace. -/
theorem ClosedSeedNewtonSolution.of_weighted_packet_readout
    {T Rcorr err G Cflow : ℝ} {q : ℕ} (hT : 0 < T) {Z : SpaceTime → SoundState}
    {vA vNew : SpaceTime → Space} {cA : SpaceTime → ℝ} {Φ : ℝ → Space ≃ₜ Space}
    (u : Icc (0:ℝ) T → Space → AcousticFibre)
    (U : Fin 3 → List Space → Trace T EnergySpace) (ζ : Fin 3 → ℝ → Space → AcousticFibre) :
    let I := Icc (0:ℝ) T
    let S := I ×ˢ (univ : Set Space)
    let f : Flow := ⟨fun t x => (u (projIcc 0 T hT.le t) x).snd,fun t x => ((u (projIcc 0 T hT.le t) x).fst+1)⁻¹⟩
    EqOn (fun w => (vA w,cA w)) Z S → SolvesOn f T →
    (∀ x, f.ρ 0 x = ((soundPerturbation vA cA (0,x)).fst+1)⁻¹) →
    (∀ (t : I) x, f.ρ t (-x) = f.ρ t x ∧ f.v t (-x) = -f.v t x) →
    (∀ (t : I) x, (1/2:ℝ) ≤ (u t x).fst+1 ∧ (u t x).fst+1 ≤ 2 ∧
      ‖(u t x).snd‖ ≤ (1/2:ℝ)*((u t x).fst+1)) →
    ContDiffOn ℝ ∞ (fun w : SpaceTime => u (projIcc 0 T hT.le w.1) w.2) S →
    (∀ (i : Fin 2) t x, HasDerivAt (fun s => ζ i.castSucc s x) (ζ i.succ t x) t) →
    (∀ (t : I) x, ζ 0 t x = u t x-soundPerturbation vA cA (t,x)) →
    (∀ i (t : I), (U i [] t : Space → AcousticFibre) =ᵐ[volume]
      fun x => conjugatingWeight (5/4) Rcorr x • ζ i t x) →
    (∀ i k t, HasSpatialWeakDerivativesTo k (fun w => U i w t)) →
    (∀ i, angularFourierFactor*‖spatialSobolevTraceSize (U i) q‖ ≤ err) →
    (∀ i (l : List (Fin 3)), l.length ≤ q → ∀ (t : I) x,
      conjugatingWeight (5/4) Rcorr x*‖orderedDerivative (l.map axis) (ζ i t) x‖ ≤ err) →
    ExactPacketWeightedFlowClass (5/4) Rcorr G Cflow Φ vNew u →
    ∃ solution : ClosedSeedNewtonSolution Z T (5/4) Rcorr err q, solution.flow = f ∧
      ∀ (t : I) x, f.v t x = (u t x).snd ∧ (f.ρ t x)⁻¹ = (u t x).fst+1 := by
  intro I S f hApprox hSol hInit hParity hState hSmooth hTime hDiff hRep hWeak hL2 hWord hFlow
  have read (s : I) (x : Space) : f.v s x = (u s x).snd ∧ (f.ρ s x)⁻¹ = (u s x).fst+1 := by
    change (u (projIcc 0 T hT.le (s:ℝ)) x).snd = _ ∧
      ((u (projIcc 0 T hT.le (s:ℝ)) x).fst+1)⁻¹⁻¹ = _
    rw [projIcc_of_mem hT.le s.property,inv_inv]
    exact ⟨rfl,rfl⟩
  have uSmooth (s : I) : ContDiff ℝ ∞ (u s) := by
    have h := hSmooth.comp_contDiff (contDiff_const.prodMk contDiff_id) (fun x => ⟨s.property,mem_univ x⟩)
    change ContDiff ℝ ∞ (u (projIcc 0 T hT.le (s:ℝ))) at h
    rwa [projIcc_of_mem hT.le s.property] at h
  obtain ⟨⟨Mdecay,hDecay⟩,hSob⟩ := hFlow.physical_slices (by norm_num) uSmooth
  have soundEq (s : I) : (fun x => (f.ρ s x)⁻¹-1) = fun x => (u s x).fst := by
    funext x
    rw [(read s x).2,add_sub_cancel_right]
  have velEq (s : I) : f.v s = fun x => (u s x).snd := funext fun x => (read s x).1
  have decay : ∃ M : ℝ, ∀ (s : I) x, conjugatingWeight (5/4) Rcorr x*(‖f.v s x‖+‖(f.ρ s x)⁻¹-1‖) ≤ M := by
    refine ⟨Mdecay,fun s x => ?_⟩
    rw [(read s x).1,(read s x).2,add_sub_cancel_right]
    exact hDecay s x
  have sobolev (s : I) (l : List (Fin 3)) :
      MemLp (orderedDerivative (l.map axis) (f.v s)) 2 volume ∧
      MemLp (orderedDerivative (l.map axis) (fun x => (f.ρ s x)⁻¹-1)) 2 volume := by
    rw [velEq s,soundEq s]
    exact hSob s l
  have initial (x : Space) : f.ρ 0 x = ((Z (0,x)).snd)⁻¹ := by
    have equality := congrArg Prod.snd (hApprox (show (0,x) ∈ S from ⟨⟨le_rfl,hT.le⟩,mem_univ _⟩))
    trans (cA (0,x))⁻¹
    · have h := hInit x
      change f.ρ 0 x = (((cA (0,x)-1)+1))⁻¹ at h
      rwa [sub_add_cancel] at h
    · change cA (0,x) = (Z (0,x)).snd at equality
      rw [equality]
  have diff (s : I) (x : Space) : ζ 0 s x = u s x-(soundFibreEquiv (Z (s,x))-soundRest) := by
    have eq := hApprox (show (↑s,x) ∈ S from ⟨s.property,mem_univ _⟩)
    rw [hDiff s x,← eq]
    congr 1
    change energyPairMap (cA (s,x)-1,vA (s,x)) =
      energyPairMap (cA (s,x),vA (s,x))-energyPairMap (1,0)
    rw [← map_sub]
    simp only [Prod.mk_sub_mk,sub_zero]
  obtain ⟨correction,same⟩ := ClosedSeedNewtonSolution.of_normalized_physical_readout hT u U ζ
    (show f = _ from rfl) hSol initial hParity hState hSmooth hTime diff hRep hWeak hL2 hWord decay sobolev
  exact ⟨correction,same,read⟩

end ChaplyginBlowup.Seed
