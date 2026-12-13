import ChaplyginBlowup.SeedPreparedWeightedResidualCylinders
import ChaplyginBlowup.OuterSeedCarlemanFromOriginalCylinders
import ChaplyginBlowup.ScaledSoundNewtonBall

/-! Lu's two cylinder bounds feed the exact correction and the Newton ball
with the original weighted graph and the normalized residual of one sum. -/
noncomputable section
open Set
open scoped ENNReal
namespace ChaplyginBlowup.Seed
open Acoustic TimeSobolev Newton

set_option synthInstance.maxHeartbeats 600000 in
set_option maxRecDepth 6500 in
set_option maxHeartbeats 22000000 in
theorem separated_seed_carleman_from_selected_cylinders (b k : ℕ) (hb : 3 ≤ b)
    {B Rn : ℝ} (hB : 0 ≤ B) (hRn : 0 ≤ Rn) :
    ∃ p : ℕ, ∀ {X τ μ speed A Q At Qt P r M Mt freq aw R : ℝ}
      {N : ℕ} {w : Flow} {φ : SpaceTime → ℝ} {m a : SpaceTime → Space}
      {P₂ : SoundProfile} {V : ℕ → SoundProfile} {K : Set Space},
    (data : PreparedFiniteSeedHistory X τ μ speed A Q At Qt B Rn P r M Mt N w φ m a P₂ V K) →
    (ht : 0 < τ) → (hm : 0 < μ) → (hfreq : 1 ≤ freq) →
    (ha : 0 ≤ aw) → (hR : 0 < R) → 2 ≤ X →
    let hf := zero_lt_one.trans_le hfreq
    let T := τ/μ
    let hT := div_pos ht hm
    let W (z : SpaceTime) : SoundState := (w.v z.1 z.2,(w.ρ z.1 z.2)⁻¹)
    let base := (data.existsUnique_weighted_base_graph ht hm hf aw R b).exists.choose
    let low (n : ℕ) := lowerScaledSlabSobolevGraph (E := AcousticFibre) hT.le hf 2 (Nat.le_add_right b n)
    let src (n : ℕ) := scaledSoundSourceNewtonReadout hT.le hf (b+n)
    let L := weightedSoundRestLinear hT.le hf b aw hR
    let Bq := weightedSoundBilinear hT.le hf ha hR b (by omega)
    let original := Sobolev.angularFourierFactor • (L base+Bq base base)
    FiniteSeedWeightedCylinders T freq X k N aw R W φ V →
    ∀ {G : ℝ}, 1 ≤ G → Real.log freq ≤ G → X^p ≤ freq →
      carlemanOrderNorm G freq low base+ENNReal.ofReal (freq^N)*carlemanOrderNorm G freq src original ≤
        ENNReal.ofReal (Real.exp (2*G)) ∧ ‖base‖ ≤ Real.exp (2*G) := by
  let entry := separated_seed_carleman_from_original_cylinders b k hb B Rn hB hRn
  refine ⟨entry.choose,?_⟩
  intro X τ μ speed A Q At Qt P r M Mt freq aw R N w φ m a P₂ V K info ht hm hfreq ha hR hx
    hf T hT W base low src L Bq original cylinder G g1 lg paid
  have budget : carlemanOrderNorm G freq low base+
      ENNReal.ofReal (freq^N)*carlemanOrderNorm G freq src original ≤ ENNReal.ofReal (Real.exp (2*G)) :=
    entry.choose_spec (X := X) (freq := freq) (aw := aw) (R := R)
      info ht hm hfreq ha hR hx cylinder.1 cylinder.2 g1 lg paid
  have oneBudget : carlemanOrderNorm G freq low base ≤ ENNReal.ofReal (Real.exp (2*G)) :=
    (le_add_of_nonneg_right zero_le).trans budget
  exact ⟨budget,norm_scaledSoundCorrection_le_of_carlemanOrderNorm (radius := G) (A := 2*G)
    hT.le hf b base oneBudget⟩

end ChaplyginBlowup.Seed
