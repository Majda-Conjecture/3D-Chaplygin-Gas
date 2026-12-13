import ChaplyginBlowup.OuterSeedCarlemanFromPhysicalWords
import ChaplyginBlowup.OuterSeedOriginalCylinders
import ChaplyginBlowup.OuterSeedCylinderPhysicalBudget

/-! The original, weighted periodic cylinders of the same selected history
give the separated-order Carleman estimate at a pre-Mach frequency gate. -/
noncomputable section
open Set MeasureTheory InnerProductSpace
open scoped ENNReal
namespace ChaplyginBlowup.Seed
open Acoustic Sobolev TimeSobolev Newton

set_option maxRecDepth 6500 in
set_option synthInstance.maxHeartbeats 600000 in
set_option maxHeartbeats 18000000 in
theorem separated_seed_carleman_from_original_cylinders (b k : ℕ) (hb : 3 ≤ b)
    (B Rn : ℝ) (hB : 0 ≤ B) (hRn : 0 ≤ Rn) :
    ∃ p : ℕ, ∀ {X τ μ speed A Q At Qt P r M Mt freq aw R : ℝ} {N : ℕ} {w : Flow}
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
    let F (y : SpaceTime × ℝ) := conjugatingWeight aw R y.1.2 •
      ((W y.1+∑ j ∈ Finset.Icc 1 N, (freq⁻¹)^j • V j y)-((0,1):SoundState))
    let H (y : SpaceTime × ℝ) := conjugatingWeight aw R y.1.2 • E y
    let base := (data.existsUnique_weighted_base_graph ht hm hf aw R b).exists.choose
    let low (n : ℕ) := lowerScaledSlabSobolevGraph (E := AcousticFibre) hT.le hf 2 (Nat.le_add_right b n)
    let src (n : ℕ) := scaledSoundSourceNewtonReadout hT.le hf (b+n)
    let L := weightedSoundRestLinear hT.le hf b aw hR
    let Bq := weightedSoundBilinear hT.le hf ha hR b (by omega)
    let original := angularFourierFactor • (L base+Bq base base)
    seedCylinderDerivativeBounds T freq X k 2 φ F → seedCylinderDerivativeBounds T freq X k 1 φ H →
    ∀ {G : ℝ}, 1 ≤ G → Real.log freq ≤ G → X^p ≤ freq →
      carlemanOrderNorm G freq low base+ENNReal.ofReal (freq^N)*carlemanOrderNorm G freq src original ≤
        ENNReal.ofReal (Real.exp (2*G)) := by
  let J := (toDual ℝ Space).toContinuousLinearEquiv.toContinuousLinearMap
  let D := 1+‖J‖*B
  let Rφ := 1+3*Rn
  have hd : 0 ≤ D := add_nonneg zero_le_one (mul_nonneg (norm_nonneg J) hB)
  have hg : 0 ≤ Rφ := add_nonneg zero_le_one (mul_nonneg (by norm_num) hRn)
  have bound := physical_word_budget_of_cylinder k D Rφ hd hg soundFibreEquiv.toContinuousLinearMap
  rcases bound with ⟨c,words⟩
  have price := separated_seed_carleman_from_physical_words b c hb
  rcases price with ⟨p,pay⟩
  refine ⟨p,?_⟩
  intro X τ μ speed A Q At Qt P r M Mt freq aw R N w φ m a P₂ V K data ht hm hfreq ha hR hx
    hf T hT I S W U E F H base low src L Bq original fixedF fixedH G hG hlog gate
  have construction := data.weighted_original_cylinders ht hm hf hB hRn aw R
  rcases construction with ⟨support,sφ,phase,profiles,baseId,sourceId⟩
  have baseProps := profiles F (Set.mem_insert F _)
  have sourceProps := profiles H (Set.mem_insert_of_mem _ (Set.mem_singleton H))
  have costF := words hT hx hfreq 2 support.isClosed φ F sφ baseProps.1 baseProps.2.1 baseProps.2.2 phase fixedF
  have costH := words hT hx hfreq 1 support.isClosed φ H sφ sourceProps.1 sourceProps.2.1 sourceProps.2.2 phase fixedH
  have eqF : soundFibreEquiv.toContinuousLinearMap ∘ F ∘ phaseGraph freq φ =
      fun z : SpaceTime => conjugatingWeight aw R z.2 • (soundFibreEquiv (U z)-soundRest) := funext baseId
  have eqH : soundFibreEquiv.toContinuousLinearMap ∘ H ∘ phaseGraph freq φ =
      fun z : SpaceTime => conjugatingWeight aw R z.2 • soundFibreEquiv (E (phaseGraph freq φ z)) := funext sourceId
  exact pay data ht hm hfreq ha hR hx ((congrArg (seedPhysicalWordBounds T freq X c 2) eqF).mp costF)
    ((congrArg (seedPhysicalWordBounds T freq X c 1) eqH).mp costH) hG hlog gate

end ChaplyginBlowup.Seed
