import ChaplyginBlowup.FixedSeedOrderInitialFourier
import ChaplyginBlowup.FirstPacketInitialHistoryOnNewtonChild
import ChaplyginBlowup.InitialVelocitySoundOnSameReference
import ChaplyginBlowup.InitialDensityFromReferenceSound
import ChaplyginBlowup.ExactSeedInitialFourierBudget
import ChaplyginBlowup.ActualCompactFlowOnPositiveHistory

/-! The normal-data sum of Proposition 6.6 and the compact approximation
in §7.2, using the measured initial traces of the actual seed and first layer.
The remaining increments come from the same positive history. -/

noncomputable section
open Filter Set MeasureTheory
open scoped Topology ENNReal
namespace ChaplyginBlowup.Seed
open Acoustic Sobolev

set_option maxRecDepth 14000 in
set_option maxHeartbeats 6500000 in
/-- Transfer the original seed budget to the compact flow selected on its own
reference. The first comparison uses its fixed physical order at time zero. -/
theorem eventually_compact_initial_size_from_physical_seed_traces
    {D s : ℝ} (hD : 0 < D) (hs : 0 < s) (p : ℕ) (order : s ≤ (p:ℝ)) :
    ∃ C : ℝ, 1 ≤ C ∧ ∀ᶠ μ : ℝ in 𝓝[>] 0,
      let z := (μ^(-1/D))^(1/4:ℝ)
      ∀ {q : ℕ → ℕ} (stages : PositiveOuterLayers μ z q), p ≤ q 1 → Monotone q →
        FirstPacketInitialHistoryAtOrder p (outerLayerFrequency z 0) (stages.layer 0).flow (stages.layer 1).flow →
        ∀ {seedCap : ℝ}, ExactSeedInitialFourierBudget s seedCap (stages.layer 0).flow →
        ∀ {w exterior v : Flow} {Rcut : ℝ} {e ep : EndpointPair stages.limitTime},
          ReferenceOnPositiveOuterLayers stages w → CompactOnPositiveHistory s stages w exterior v Rcut e ep →
          dataSize s v.trace ≤ ENNReal.ofReal (C*(seedCap+μ^2)+μ^2/2) := by
  obtain ⟨C,one,density⟩ := exists_initial_density_bound_on_reference_state hs
  refine ⟨C,one,?_⟩
  filter_upwards [eventually_initial_fourier_on_fixed_seed_order hD] with μ increments
  intro z q stages base mono first seedCap seed w exterior v Rcut e ep ref cut
  have t₀ : (0:ℝ) ∈ Ico 0 stages.limitTime := ⟨le_rfl,ref.lifespan.1⟩
  have windows (j : ℕ) : 0 ≤ (stages.layer (j+1)).target :=
    stages.seed.target.symm.le.trans (ref.increasing.monotone (Nat.zero_le (j+1)))
  obtain ⟨V₀,C₀,hV,hC,readV,readC,firstBound⟩ := first
  obtain ⟨V,G,P,g,vRep,vHat,cRep,cHat,summable,cost⟩ := increments stages.layer p q base mono windows
    stages.step V₀ C₀ hV hC readV readC firstBound
  obtain ⟨Bv,Bc,seedV,_,seedC,seedSize⟩ := seed
  obtain ⟨U₀,H₀,c,h,physV,weightV,physC,weightC,normVC⟩ := initial_velocity_and_sound_on_same_physical_reference
    hs.le order (fun n => (stages.layer n).flow) w seedV seedC (ref.physical_limit 0 t₀)
    (fun x => (ref.solves.positiveRho 0 t₀ x).ne') V G P g vRep vHat cRep cHat summable cost
  obtain ⟨a₀,b₀,physR,weightR,normR⟩ := density w ref.solves ref.endpoint
    (fun j => (ref.initial_sobolev j).2) physC weightC
  obtain ⟨Ucut,Hcut,_,_,acut,bcut,_,_,uRep,uHat,aRep,aHat,_,_,_,_,_,size⟩ := cut.fourier
  have sameV (i : Fin 3) : Hcut i = H₀ i := by
    have src : Ucut i = U₀ i := Lp.ext ((uRep i).trans (physV i).symm)
    have hat : IsWeightedTransform s (U₀ i) (Hcut i) := src ▸ uHat i
    exact Lp.ext (hat.trans (weightV i).symm)
  have src : acut = a₀ := Lp.ext (aRep.trans physR.symm)
  have hat : IsWeightedTransform s a₀ bcut := src ▸ aHat
  have sameR : bcut = b₀ := Lp.ext (hat.trans weightR.symm)
  refine size.trans (ENNReal.ofReal_le_ofReal (add_le_add ?_ (le_refl (μ^2/2))))
  rw [funext sameV,sameR]
  calc
    _ ≤ C*Real.sqrt (∑ i, ‖H₀ i‖^2)+C*‖h‖ :=
      add_le_add (le_mul_of_one_le_left (Real.sqrt_nonneg _) one) normR
    _ = C*(Real.sqrt (∑ i, ‖H₀ i‖^2)+‖h‖) := (mul_add _ _ _).symm
    _ ≤ _ := mul_le_mul_of_nonneg_left (normVC.trans (add_le_add seedSize (le_refl (μ^2))))
      (zero_le_one.trans one)

end ChaplyginBlowup.Seed
