import ChaplyginBlowup.OuterSeedClosedOriginalFields
import ChaplyginBlowup.OuterOriginalResidualOnClosedSlab
import ChaplyginBlowup.OuterReflectedSeedAtMach
import ChaplyginBlowup.SoundProfileClosedResidual
import ChaplyginBlowup.ScaledSoundSourceNewtonReadout

/-! Construct the source lifts of the actual seed, directly from its
normalized coefficient remainder on the original closed physical cylinder.
The normalization λᴺ is exact in the source readout at every order. -/
noncomputable section
open Set MeasureTheory ContinuousLinearMap
open scoped ContDiff
namespace ChaplyginBlowup.Seed
open Acoustic Sobolev TimeSobolev Newton

set_option synthInstance.maxHeartbeats 600000 in
set_option backward.isDefEq.respectTransparency false in
set_option maxRecDepth 6500 in
set_option maxHeartbeats 25000000 in
theorem PreparedFiniteSeedHistory.normalized_weighted_residual_graphs
    {X τ μ speed A Q At Qt B Rn P r M Mt freq aw R : ℝ} {N : ℕ} {w : Flow}
    {φ : SpaceTime → ℝ} {m a : SpaceTime → Space} {P₂ : SoundProfile} {V : ℕ → SoundProfile} {K : Set Space}
    (data : PreparedFiniteSeedHistory X τ μ speed A Q At Qt B Rn P r M Mt N w φ m a P₂ V K)
    (ht : 0 < τ) (hm : 0 < μ) (hf : 0 < freq) (ha : 0 ≤ aw) (hR : 0 < R) (b : ℕ) (hb : 3 ≤ b) :
    let T := τ/μ
    let hT := div_pos ht hm
    let I := Icc (0:ℝ) T
    let S := I ×ˢ (univ : Set Space)
    let W (z : SpaceTime) : SoundState := (w.v z.1 z.2,(w.ρ z.1 z.2)⁻¹)
    let U (z : SpaceTime) := W z+∑ j ∈ Finset.Icc 1 N, (freq⁻¹)^j • V j (phaseGraph freq φ z)
    let E := normalizedProfileRemainderWithin S N freq⁻¹ W φ V
    let base := (data.existsUnique_weighted_base_graph ht hm hf aw R b).exists.choose
    let L := weightedSoundRestLinear hT.le hf b aw hR
    let Bq := weightedSoundBilinear hT.le hf ha hR b (by omega)
    ∃ source : ∀ n, ScaledSoundSourceSpace hT.le hf (b+n),
      (∀ n (t : I), (scaledSlabSobolevBaseTrace (E := AcousticFibre) hT.le hf 1 (b+n) (source n) t : Space → AcousticFibre)
        =ᵐ[volume] fun x => conjugatingWeight aw R x • soundFibreEquiv (E (phaseGraph freq φ (t,x)))) ∧
      (∀ n, (freq⁻¹)^N • scaledSoundSourceNewtonReadout hT.le hf (b+n) (source n) =
        angularFourierFactor • (L base+Bq base base)) ∧
      (∀ z ∈ S, soundJetResidual (U z) (fderivWithin ℝ U S z) = (freq⁻¹)^N • E (phaseGraph freq φ z)) := by
  intro T hT I S W U E base L Bq
  have traces := (data.existsUnique_weighted_base_graph ht hm hf aw R b).exists.choose_spec.1
  have fields := data.closed_weighted_finite_fields ht hm hf aw R
  rcases fields with ⟨compact,smooth,parentOff,_,sf,_,off,physical⟩
  have read := weighted_newton_residual_of_closed_physical_jet hT hf ha hR b hb base
    compact smooth parentOff traces
  let f (z : SpaceTime) := conjugatingWeight aw R z.2 • soundFibreEquiv (E (phaseGraph freq φ z))
  have jets := exists_compactSlab_physicalL2Jets hT compact sf off
  rcases jets with ⟨Y,rep,weak,rate⟩
  let D (i : Fin 2) := Y i.val
  let upper (n : ℕ) : ScaledSoundSourceSpace hT.le hf (b+n) := scaledSlabSobolevOfPhysicalTraces
    hT.le hf 1 (b+n) D (fun i => weak i.val) (fun i l t _ => rate i.val l t)
  have source (n : ℕ) (t : I) :
      (scaledSlabSobolevBaseTrace (E := AcousticFibre) hT.le hf 1 (b+n) (upper n) t : Space → AcousticFibre)
        =ᵐ[volume] fun x => f (t,x) := by
    have val := scaledSlabSobolevValue_ofPhysicalTraces hT.le hf 1 (b+n) D (fun i => weak i.val)
      (fun i l t _ => rate i.val l t) t
    change scaledSlabSobolevBaseTrace (E := AcousticFibre) hT.le hf 1 (b+n) (upper n) t = Y 0 [] t at val
    have sameAt (x : Space) := congrArg (fun e : EnergySpace => (e : Space → AcousticFibre) x) val
    exact Filter.EventuallyEq.trans (Filter.Eventually.of_forall sameAt) (rep 0 [] t)
  refine ⟨upper,source,?_,physical⟩
  intro n
  let trace := scaledSlabSobolevBaseTrace (E := AcousticFibre) hT.le hf 1 (b+n) (upper n)
  have same : ((freq⁻¹)^N) • trace = L base+Bq base base := by
    apply ContinuousMap.ext
    intro t
    apply Lp.ext
    filter_upwards [source n t,read t,Lp.coeFn_smul ((freq⁻¹)^N) (trace t)] with x hs hp hx
    let c := (freq⁻¹)^N
    let g := conjugatingWeight aw R x
    let y : SpaceTime := (t,x)
    let rem := E (phaseGraph freq φ y)
    let res := soundJetResidual (U y) (fderivWithin ℝ U S y)
    have coord : (trace t : Space → AcousticFibre) x = g • soundFibreEquiv rem := hs
    have point : ((L base+Bq base base) t : Space → AcousticFibre) x = g • soundFibreEquiv res := hp
    have normEq : res = c • rem := physical y ⟨t.property,mem_univ x⟩
    calc
      (((c • trace t : EnergySpace) : Space → AcousticFibre) x) = c • ((trace t : Space → AcousticFibre) x) := hx
      _ = c • (g • soundFibreEquiv rem) := congrArg (c • ·) coord
      _ = g • (c • soundFibreEquiv rem) := smul_comm c g _
      _ = g • soundFibreEquiv (c • rem) := congrArg (g • ·) (soundFibreEquiv.map_smul c rem).symm
      _ = g • soundFibreEquiv res := congrArg (fun v : SoundState => g • soundFibreEquiv v) normEq.symm
      _ = _ := point.symm
  change (freq⁻¹)^N • (angularFourierFactor • trace) = _
  exact (smul_comm _ _ _).trans (congrArg (fun v : Trace T EnergySpace => angularFourierFactor • v) same)

end ChaplyginBlowup.Seed
