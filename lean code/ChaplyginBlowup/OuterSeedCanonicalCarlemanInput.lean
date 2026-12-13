import ChaplyginBlowup.OuterSeedNormalizedResidualGraphs
import ChaplyginBlowup.OuterSeedCarlemanFromSeparatedOrders
import ChaplyginBlowup.ScaledSlabSobolevRestrictionInjectivity

/-! The two order arrays in the seed estimate are fixed by the original
finite fields. Their quantitative norm bound pays the normalized Newton
input without another choice of solution or of source. -/
noncomputable section
open Set MeasureTheory
open scoped ENNReal
namespace ChaplyginBlowup.Seed
open Acoustic Sobolev TimeSobolev Newton

private theorem carleman_of_scaled_seed_readouts
    {E F : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [NormedAddCommGroup F] [NormedSpace ℝ F]
    {U V : ℕ → Type*} [∀ m, NormedAddCommGroup (U m)] [∀ m, NormedSpace ℝ (U m)]
    [∀ m, NormedAddCommGroup (V m)] [∀ m, NormedSpace ℝ (V m)]
    (P : ∀ m, U m →L[ℝ] E) (Q : ∀ m, V m →L[ℝ] F) (x : E) (y : F)
    {X G freq : ℝ} (hx : 0 ≤ X) (hf : 1 ≤ freq) (hg : 1 ≤ G) (hlog : Real.log freq ≤ G)
    (k N : ℕ) (gate : X^k ≤ freq) (u : ∀ n, U n) (v : ∀ n, V n)
    (hu : ∀ n, P n (u n) = x) (hv : ∀ n, (freq⁻¹)^N • Q n (v n) = y)
    (cost : ∀ n, ‖u n‖+‖v n‖ ≤ X^(k*(n+1))*(n.factorial:ℝ)^2) :
    carlemanOrderNorm G freq P x+ENNReal.ofReal (freq^N)*carlemanOrderNorm G freq Q y ≤
      ENNReal.ofReal (Real.exp (2*G)) := by
  have hp := zero_lt_one.trans_le hf
  apply seed_carleman_budget_of_separated_orders P Q x y hx hf hg hlog k N gate
  intro n
  refine ⟨u n,(freq⁻¹)^N • v n,hu n,?_,?_⟩
  · exact ((Q n).map_smul _ _).trans (hv n)
  · simpa only [norm_smul,Real.norm_eq_abs,abs_of_nonneg (pow_nonneg (inv_nonneg.mpr hp.le) N),
      ← mul_assoc,inv_pow,abs_of_nonneg (inv_nonneg.mpr (pow_nonneg hp.le N)),mul_inv_cancel₀ (pow_ne_zero N hp.ne'),one_mul] using cost n

set_option synthInstance.maxHeartbeats 600000 in
set_option backward.isDefEq.respectTransparency false in
set_option maxRecDepth 6500 in
set_option maxHeartbeats 25000000 in
theorem PreparedFiniteSeedHistory.canonical_seed_carleman_input
    {X τ μ speed A Q At Qt B Rn P r M Mt freq aw R : ℝ} {N : ℕ} {w : Flow}
    {φ : SpaceTime → ℝ} {m a : SpaceTime → Space} {P₂ : SoundProfile} {V : ℕ → SoundProfile} {K : Set Space}
    (data : PreparedFiniteSeedHistory X τ μ speed A Q At Qt B Rn P r M Mt N w φ m a P₂ V K)
    (ht : 0 < τ) (hm : 0 < μ) (hfreq : 1 ≤ freq) (ha : 0 ≤ aw) (hR : 0 < R) (b : ℕ) (hb : 3 ≤ b) :
    let hf := zero_lt_one.trans_le hfreq
    let T := τ/μ
    let hT := div_pos ht hm
    let I := Icc (0:ℝ) T
    let S := I ×ˢ (univ : Set Space)
    let W (z : SpaceTime) : SoundState := (w.v z.1 z.2,(w.ρ z.1 z.2)⁻¹)
    let U (z : SpaceTime) := W z+∑ j ∈ Finset.Icc 1 N, (freq⁻¹)^j • V j (phaseGraph freq φ z)
    let E := normalizedProfileRemainderWithin S N freq⁻¹ W φ V
    let base := (data.existsUnique_weighted_base_graph ht hm hf aw R b).exists.choose
    let low (n : ℕ) := lowerScaledSlabSobolevGraph (E := AcousticFibre) hT.le hf 2 (Nat.le_add_right b n)
    let src (n : ℕ) := scaledSoundSourceNewtonReadout hT.le hf (b+n)
    let L := weightedSoundRestLinear hT.le hf b aw hR
    let Bq := weightedSoundBilinear hT.le hf ha hR b (by omega)
    let F := angularFourierFactor • (L base+Bq base base)
    ∃ (u : ∀ n, ScaledSoundCorrectionSpace hT.le hf (b+n)) (v : ∀ n, ScaledSoundSourceSpace hT.le hf (b+n)),
      (∀ n, low n (u n) = base ∧ (freq⁻¹)^N • src n (v n) = F) ∧
      (∀ n (t : I),
        (scaledSlabSobolevBaseTrace (E := AcousticFibre) hT.le hf 2 (b+n) (u n) t : Space → AcousticFibre)
          =ᵐ[volume] fun x => conjugatingWeight aw R x • (soundFibreEquiv (U (t,x))-soundRest)) ∧
      (∀ n (t : I),
        (scaledSlabSobolevBaseTrace (E := AcousticFibre) hT.le hf 1 (b+n) (v n) t : Space → AcousticFibre)
          =ᵐ[volume] fun x => conjugatingWeight aw R x • soundFibreEquiv (E (phaseGraph freq φ (t,x)))) ∧
      (∀ n (u' : ScaledSoundCorrectionSpace hT.le hf (b+n)) (v' : ScaledSoundSourceSpace hT.le hf (b+n)),
        low n u' = base → (freq⁻¹)^N • src n v' = F → u' = u n ∧ v' = v n) ∧
      ∀ (k : ℕ) {G : ℝ}, 0 ≤ X → 1 ≤ G → Real.log freq ≤ G → X^k ≤ freq →
        (∀ n, ‖u n‖+‖v n‖ ≤ X^(k*(n+1))*(n.factorial:ℝ)^2) →
        carlemanOrderNorm G freq low base+ENNReal.ofReal (freq^N)*carlemanOrderNorm G freq src F
          ≤ ENNReal.ofReal (Real.exp (2*G)) := by
  intro hf T hT I S W U E base low src L Bq F
  have original := (data.existsUnique_weighted_base_graph ht hm hf aw R b).exists.choose_spec
  choose u hu using original.2
  have residual := data.normalized_weighted_residual_graphs ht hm hf ha hR b hb
  rcases residual with ⟨v,trace,source,_⟩
  refine ⟨u,v,fun n => ⟨hu n,source n⟩,?_,trace,?_,?_⟩
  · intro n t
    have eq := scaledSlabSobolevBaseTrace_lower (E := AcousticFibre) hT.le hf 2 (Nat.le_add_right b n) (u n)
    let readBase := scaledSlabSobolevBaseTrace (E := AcousticFibre) hT.le hf 2 b
    have joined := eq.symm.trans (congrArg (fun z : ScaledSoundCorrectionSpace hT.le hf b => readBase z) (hu n))
    have atPoint (x : Space) := congrArg (fun z : Trace T EnergySpace => (z t : Space → AcousticFibre) x) joined
    exact Filter.EventuallyEq.trans (Filter.Eventually.of_forall atPoint) (original.1 t)
  · intro n u' v' sameU sameV
    have du := lowerScaledSlabSobolevGraph_injective (E := AcousticFibre) hT hf 2
      (Nat.le_add_right b n) (sameU.trans (hu n).symm)
    have back := congrArg (fun g : Trace T EnergySpace => freq^N • g) (sameV.trans (source n).symm)
    have factor : freq^N*(freq⁻¹)^N = 1 := by rw [inv_pow,mul_inv_cancel₀ (pow_ne_zero _ hf.ne')]
    have dv : src n v' = src n (v n) := by simpa only [smul_smul,factor,one_smul] using back
    exact ⟨du,scaledSoundSourceNewtonReadout_injective hT hf (b+n) dv⟩
  · intro k G hx hg hlog gate estimates
    exact carleman_of_scaled_seed_readouts low src base F hx hfreq hg hlog k N gate u v hu source estimates

end ChaplyginBlowup.Seed
