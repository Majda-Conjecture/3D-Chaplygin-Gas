import ChaplyginBlowup.SeedPhysicalReflectionOfAnyPreparedHistory
import ChaplyginBlowup.OuterPreparedSeedInitialFrame
import ChaplyginBlowup.OuterPreparedSeedWeightedGraph

/-! Use the actual reflected finite seed at the first outer Mach window.
Its phase-graph sum, original residual and the unique weighted Newton base
all have the physical symmetry at both endpoints. -/
noncomputable section
open Set MeasureTheory Filter
open scoped ContDiff Topology
namespace ChaplyginBlowup.Seed
open Acoustic TimeSobolev

/-- All physical reflections and all weighted lifts belong to the indicated
finite history. The base is the unique graph of its phase sum. -/
def ClosedSeedNewtonReflection
    {X τ μ speed A Q At Qt B R P r H Ht : ℝ} {N : ℕ} {w : Flow}
    {φ : SpaceTime → ℝ} {m a : SpaceTime → Space} {P₂ : SoundProfile} {V : ℕ → SoundProfile} {support : Set Space}
    (data : PreparedFiniteSeedHistory X τ μ speed A Q At Qt B R P r H Ht N w φ m a P₂ V support)
    (ht : 0 < τ) (hm : 0 < μ) : Prop :=
    let T := τ/μ
    let I := Icc (0:ℝ) T
    let S := I ×ˢ (univ : Set Space)
    (∀ j ∈ Finset.Icc 1 N, ∀ e ∈ S ×ˢ (univ : Set ℝ),
      V j (soundProfileInputReflect e) = soundStateReflect (V j e)) ∧
    ∀ (freq : ℝ) (hf : 0 < freq),
    let W (e : SpaceTime) : SoundState := (w.v e.1 e.2,(w.ρ e.1 e.2)⁻¹)
    let U (e : SpaceTime) := W e+∑ j ∈ Finset.Icc 1 N, (freq⁻¹)^j • V j (phaseGraph freq φ e)
    let F (e : SpaceTime) := soundJetResidual (U e) (fderivWithin ℝ U S e)
    (∀ e ∈ S, U (soundSpaceReflect e) = soundStateReflect (U e) ∧
      F (soundSpaceReflect e) = soundStateReflect (F e)) ∧
    ∀ (aw radius : ℝ) (b : ℕ),
    let hT : 0 < T := div_pos ht hm
    let base := (data.existsUnique_weighted_base_graph ht hm hf aw radius b).exists.choose
    let path := scaledSlabSobolevBaseTrace (E := AcousticFibre) hT.le hf 2 b base
    path = soundTraceReflection T path ∧
    (∀ t : I, (path t : Space → AcousticFibre) =ᵐ[volume]
      fun x => conjugatingWeight aw radius x • (soundFibreEquiv (U (t,x))-soundRest)) ∧
    ∀ n : ℕ, ∃ upper : ScaledSoundCorrectionSpace hT.le hf (b+n),
      lowerScaledSlabSobolevGraph (E := AcousticFibre) hT.le hf 2 (Nat.le_add_right b n) upper = base

theorem PreparedFiniteSeedHistory.finite_phaseGraph_contDiff
    {X τ μ speed A Q At Qt B R P r H Ht : ℝ} {N : ℕ} {w : Flow}
    {φ : SpaceTime → ℝ} {m a : SpaceTime → Space} {P₂ : SoundProfile} {V : ℕ → SoundProfile} {support : Set Space}
    (data : PreparedFiniteSeedHistory X τ μ speed A Q At Qt B R P r H Ht N w φ m a P₂ V support)
    (freq : ℝ) :
    let T := τ/μ
    let I := Icc (0:ℝ) T
    let S := I ×ˢ (univ : Set Space)
    let W (e : SpaceTime) : SoundState := (w.v e.1 e.2,(w.ρ e.1 e.2)⁻¹)
    ContDiffOn ℝ ∞ (fun e => W e+∑ j ∈ Finset.Icc 1 N, (freq⁻¹)^j • V j (phaseGraph freq φ e)) S := by
  intro T I S W
  obtain ⟨_,_,_,_,_,_,smW,smφ,_,_,_,_,_,_,_,_,_,_,_,_,_,_,_,_,_,_,profiles,_⟩ := data
  have sg : ContDiffOn ℝ ∞ (phaseGraph freq φ) S := contDiffOn_id.prodMk (smφ.const_smul freq)
  exact smW.add (ContDiffOn.sum fun j hj =>
    ((profiles j hj).1.comp sg (fun _ h => ⟨h,mem_univ _⟩)).const_smul ((freq⁻¹)^j))

set_option maxRecDepth 6500 in
set_option maxHeartbeats 10000000 in
theorem PreparedFiniteSeedHistory.closed_reflected_newton_graph
    {X τ μ speed A Q At Qt B R P r H Ht : ℝ} {N : ℕ} {w : Flow}
    {φ : SpaceTime → ℝ} {m a : SpaceTime → Space} {P₂ : SoundProfile} {V : ℕ → SoundProfile} {support : Set Space}
    (data : PreparedFiniteSeedHistory X τ μ speed A Q At Qt B R P r H Ht N w φ m a P₂ V support)
    (hX : 2 ≤ X) (ht : 0 < τ) (hm : 0 < μ) (hN : 2 ≤ N) :
    ClosedSeedNewtonReflection data ht hm := by
  unfold ClosedSeedNewtonReflection
  intro T I S
  have family := data.finite_family_physical_reflection hX ht hm hN
  refine ⟨family.1,?_⟩
  intro freq hf W U F
  have both := family.2 freq
  refine ⟨both,?_⟩
  intro aw radius b hT base path
  have trace := (data.existsUnique_weighted_base_graph ht hm hf aw radius b).exists.choose_spec
  have rep (t : I) : (path t : Space → AcousticFibre) =ᵐ[volume]
      fun x => conjugatingWeight aw radius x • (soundFibreEquiv (U (t,x))-soundRest) := trace.1 t
  exact ⟨closed_weighted_trace_reflection_of_physical_parity hT aw radius U path
    (data.finite_phaseGraph_contDiff freq).continuousOn rep (fun e he => (both e ⟨Ico_subset_Icc_self he.1,he.2⟩).1),
    rep,trace.2⟩

set_option maxRecDepth 6500 in
set_option maxHeartbeats 10000000 in
theorem eventually_exists_reflected_seed_newton_graph {D : ℝ} (hD : 0 < D) :
    ∃ speed A Q At Qt B R P r H Ht : ℝ, 2 ≤ speed ∧ 0 < A ∧ 0 < Q ∧
    0 < At ∧ 0 < Qt ∧ 0 ≤ B ∧ 0 < R ∧ 1 ≤ P ∧ 0 < r ∧ 0 < H ∧ 0 < Ht ∧
    ∀ᶠ μ : ℝ in 𝓝[>] 0,
      let z := (μ^(-1/D))^(1/4:ℝ)
      let X := outerFrameScale z 0
      let τ := 6*outerSlowWidth z 0
      ∀ N : ℕ, 2 ≤ N →
        ∃ (w : Flow) (φ : SpaceTime → ℝ) (m a : SpaceTime → Space) (P₂ : SoundProfile)
          (V : ℕ → SoundProfile) (support : Set Space)
          (data : PreparedFiniteSeedHistory X τ μ speed A Q At Qt B R P r H Ht N w φ m a P₂ V support)
          (ht : 0 < τ) (hm : 0 < μ),
        fderiv ℝ (fun x => μ⁻¹ • w.v (0/μ) x) 0 = fderiv ℝ (seedBaseField X) 0 ∧
        m (0,0) = axis 0 ∧ (μ*(X^10)⁻¹)⁻¹ • a (0,0) = axis 1 ∧
        ClosedSeedNewtonReflection data ht hm := by
  have family := eventually_exists_preparedSeedHistory_on_outer_window 0 hD
  rcases family with ⟨speed,A,Q,At,Qt,B,R,P,r,H,Ht,_,sp,hA,hQ,hAt,hQt,hB,hR,hP,hr,hH,hHt,_,get⟩
  refine ⟨speed,A,Q,At,Qt,B,R,P,r,H,Ht,sp,hA,hQ,hAt,hQt,hB,hR,hP,hr,hH,hHt,?_⟩
  have grow := tendsto_rpow_neg_nhdsGT_zero (div_neg_of_neg_of_pos (by norm_num : (-1:ℝ) < 0) hD)
  have gz := (tendsto_rpow_atTop (by norm_num : (0:ℝ) < 1/4)).comp grow
  have frame := (tendsto_pow_atTop (α := ℝ) (by decide : (4:ℕ) ≠ 0)).comp gz
  filter_upwards [get,frame.eventually (eventually_ge_atTop 2),self_mem_nhdsWithin] with μ selected xlarge hm
  intro z X τ N hN
  have x2 : 2 ≤ X := xlarge
  have hp : 0 < μ := hm
  have wid : 0 < X^498 := pow_pos (zero_lt_two.trans_le x2) _
  have ht : 0 < τ := mul_pos (by norm_num) (inv_pos.mpr wid)
  have choice := selected N hN
  rcases choice with ⟨w,φ,m,a,P₂,V,support,data,matrix,normal,amp,_⟩
  exact ⟨w,φ,m,a,P₂,V,support,data,ht,hp,matrix,normal,amp,data.closed_reflected_newton_graph x2 ht hp hN⟩

end ChaplyginBlowup.Seed
