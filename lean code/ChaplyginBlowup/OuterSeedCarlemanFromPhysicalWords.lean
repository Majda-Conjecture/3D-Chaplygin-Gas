import ChaplyginBlowup.OuterSeedCompactGevreyGraphs
import ChaplyginBlowup.OuterSeedCanonicalCarlemanInput

/-! Read the manuscript's separated-order bound on the same prepared seed
from ordinary derivatives of its two original weighted physical fields. -/
noncomputable section
open Set MeasureTheory
open scoped ENNReal
namespace ChaplyginBlowup.Seed
open Acoustic Sobolev TimeSobolev Newton

set_option maxRecDepth 6500 in
set_option synthInstance.maxHeartbeats 600000 in
set_option maxHeartbeats 18000000 in
theorem separated_seed_carleman_from_physical_words (b k : ℕ) (hb : 3 ≤ b) :
    ∃ p : ℕ, ∀ {X τ μ speed A Q At Qt B Rn P r M Mt freq aw R : ℝ} {N : ℕ} {w : Flow}
    {φ : SpaceTime → ℝ} {m a : SpaceTime → Space} {P₂ : SoundProfile} {V : ℕ → SoundProfile} {K : Set Space},
    (data : PreparedFiniteSeedHistory X τ μ speed A Q At Qt B Rn P r M Mt N w φ m a P₂ V K) →
    (ht : 0 < τ) → (hm : 0 < μ) → (hf₁ : 1 ≤ freq) → (ha : 0 ≤ aw) → (hR : 0 < R) → 2 ≤ X →
    let hf := zero_lt_one.trans_le hf₁
    let T := τ/μ
    let hT := div_pos ht hm
    let I := Icc (0:ℝ) T
    let S := I ×ˢ (univ : Set Space)
    let W (z : SpaceTime) : SoundState := (w.v z.1 z.2,(w.ρ z.1 z.2)⁻¹)
    let U (z : SpaceTime) := W z+∑ j ∈ Finset.Icc 1 N, (freq⁻¹)^j • V j (phaseGraph freq φ z)
    let E := normalizedProfileRemainderWithin S N freq⁻¹ W φ V
    let F (z : SpaceTime) := conjugatingWeight aw R z.2 • (soundFibreEquiv (U z)-soundRest)
    let H (z : SpaceTime) := conjugatingWeight aw R z.2 • soundFibreEquiv (E (phaseGraph freq φ z))
    let base := (data.existsUnique_weighted_base_graph ht hm hf aw R b).exists.choose
    let low (n : ℕ) := lowerScaledSlabSobolevGraph (E := AcousticFibre) hT.le hf 2 (Nat.le_add_right b n)
    let src (n : ℕ) := scaledSoundSourceNewtonReadout hT.le hf (b+n)
    let L := weightedSoundRestLinear hT.le hf b aw hR
    let Bq := weightedSoundBilinear hT.le hf ha hR b (by omega)
    let original := angularFourierFactor • (L base+Bq base base)
    seedPhysicalWordBounds T freq X k 2 F → seedPhysicalWordBounds T freq X k 1 H →
    ∀ {G : ℝ}, 1 ≤ G → Real.log freq ≤ G → X^p ≤ freq →
      carlemanOrderNorm G freq low base+ENNReal.ofReal (freq^N)*carlemanOrderNorm G freq src original ≤
        ENNReal.ofReal (Real.exp (2*G)) := by
  have witness := compact_seed_physical_pair_budget b k
  rcases witness with ⟨p,order⟩
  refine ⟨p,?_⟩
  intro X τ μ speed A Q At Qt B Rn P r M Mt freq aw R N w φ m a P₂ V K data ht hm hfreq ha hR hx
    hf T hT I S W U E F H base low src L Bq original hfWords hsWords G hG hlog gate
  have fields := data.closed_weighted_finite_fields ht hm hf aw R
  rcases fields with ⟨compact,_,_,smoothF,smoothH,fOff,hOff,_⟩
  have lifts := data.canonical_seed_carleman_input ht hm hfreq ha hR b hb
  rcases lifts with ⟨u,v,_,uRep,vRep,_,budget⟩
  exact budget p ((by norm_num : (0:ℝ) ≤ 2).trans hx) hG hlog gate
    (order hx hT hf compact F H smoothF smoothH fOff hOff u v uRep vRep hfWords hsWords)

end ChaplyginBlowup.Seed
