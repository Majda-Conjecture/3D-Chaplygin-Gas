import ChaplyginBlowup.CompactSlabPhysicalL2Jets
import ChaplyginBlowup.ClosedSobolevSpaceTimeExtension
import ChaplyginBlowup.ScaledSoundPhysicalNewtonResidual
import ChaplyginBlowup.SoundProfileExpansion
import ChaplyginBlowup.SoundWeightedQuadratic

/-! Read the original physical jet residual at both time faces without
assuming that the manuscript fields were given outside their closed slab. -/
noncomputable section
open Set MeasureTheory
open scoped ContDiff
namespace ChaplyginBlowup.Seed
open Acoustic TimeSobolev

private theorem exists_closed_seed_smooth_extension {E : Type*} [NormedAddCommGroup E]
    [InnerProductSpace ℝ E] [CompleteSpace E] {T : ℝ} (hT : 0 < T) {K : Set Space}
    (hK : IsCompact K) {F : SpaceTime → E} :
    let I := Icc (0:ℝ) T
    let S := I ×ˢ (univ : Set Space)
    ContDiffOn ℝ ∞ F S → (∀ t ∈ I, ∀ x ∉ K, F (t,x) = 0) →
    ∃ G : SpaceTime → E, ContDiff ℝ 2 G ∧ (∀ t : ℝ, ContDiff ℝ ∞ (fun x => G (t,x))) ∧ EqOn G F S := by
  intro I S sm off
  obtain ⟨Y,rep,weak,rate⟩ := exists_compactSlab_physicalL2Jets hT hK sm off
  obtain ⟨G,_,_,read,_,slice,joint⟩ := exists_joint_contDiffTwo_extension_of_sobolevTimePaths hT
    (Y 0) (Y 1) (Y 2) (weak 0) (weak 1) (weak 2) (rate 0) (rate 1)
  refine ⟨fun z => G [] z.1 z.2,joint [],fun t => (slice [] t).1,?_⟩
  intro z hz
  let t : I := ⟨z.1,hz.1⟩
  have actual : (Y 0 [] t : Space → E) =ᵐ[volume] fun x => F (t,x) := rep 0 [] t
  have cont : Continuous (fun x : Space => F (t,x)) := sm.continuousOn.comp_continuous
    (continuous_const.prodMk continuous_id) (fun x => ⟨t.property,mem_univ x⟩)
  exact congrFun (Measure.eq_of_ae_eq (((read [] t).1).symm.trans actual) (G [] t).continuous cont) z.2

set_option maxRecDepth 6500 in
set_option synthInstance.maxHeartbeats 550000 in
set_option maxHeartbeats 14000000 in
theorem weighted_newton_residual_of_closed_physical_jet {T freq aw R : ℝ}
    (hT : 0 < T) (hf : 0 < freq) (ha : 0 ≤ aw) (hr : 0 < R) (b : ℕ) (hb : 3 ≤ b)
    (base : ScaledSoundCorrectionSpace hT.le hf b) {U : SpaceTime → SoundState} {K : Set Space} (hK : IsCompact K) :
    let I := Icc (0:ℝ) T
    let S := I ×ˢ (univ : Set Space)
    let W := scaledSlabSobolevBaseTrace (E := AcousticFibre) hT.le hf 2 b
    let A := weightedSoundRestLinear hT.le hf b aw hr
    let B := weightedSoundBilinear hT.le hf ha hr b (by omega)
    ContDiffOn ℝ ∞ U S → (∀ t ∈ I, ∀ x ∉ K, U (t,x) = (0,1)) →
    (∀ t : I, (W base t : Space → AcousticFibre) =ᵐ[volume] fun x =>
      conjugatingWeight aw R x • (soundFibreEquiv (U (t,x))-soundRest)) →
    ∀ t : I, ((A base+B base base) t : Space → AcousticFibre) =ᵐ[volume]
      fun x => conjugatingWeight aw R x • soundFibreEquiv (soundJetResidual (U (t,x)) (fderivWithin ℝ U S (t,x))) := by
  intro I S W A B sm off rep
  let f (z : SpaceTime) := soundFibreEquiv (U z)-soundRest
  have sf : ContDiffOn ℝ ∞ f S := (soundFibreEquiv.contDiff.comp_contDiffOn sm).sub contDiffOn_const
  have compact (t : ℝ) (ht : t ∈ I) (x : Space) (hx : x ∉ K) : f (t,x) = 0 := by
    dsimp only [f]
    rw [off t ht x hx,show soundFibreEquiv ((0,1):SoundState) = soundRest from rfl,sub_self]
  have extension := exists_closed_seed_smooth_extension hT hK sf compact
  rcases extension with ⟨g,c2,slice,same⟩
  let Z (y : SpaceTime) := soundFibreEquiv.symm (g y+soundRest)
  let v (y : SpaceTime) := (Z y).fst
  let c (y : SpaceTime) := (Z y).snd
  have smooth : ContDiff ℝ 2 Z := soundFibreEquiv.symm.contDiff.comp (c2.add contDiff_const)
  have slices (t : ℝ) : ContDiff ℝ ∞ (fun x => Z (t,x)) :=
    soundFibreEquiv.symm.contDiff.comp ((slice t).add contDiff_const)
  have eq : EqOn Z U S := by
    intro y hy
    change soundFibreEquiv.symm (g y+soundRest) = _
    rw [same hy]
    dsimp only [f]
    rw [sub_add_cancel,ContinuousLinearEquiv.symm_apply_apply]
  have zeroth (t : I) : (W base t : Space → AcousticFibre) =ᵐ[volume] fun x =>
      conjugatingWeight aw R x • soundPerturbation v c (t,x) := by
    apply (rep t).trans (Filter.Eventually.of_forall fun x => ?_)
    have h := eq (show (t.val,x) ∈ S from ⟨t.property,mem_univ x⟩)
    apply congrArg (fun u : AcousticFibre => conjugatingWeight aw R x • u)
    change soundFibreEquiv (U (t,x))-soundRest = soundPerturbation v c (t,x)
    rw [← h]
    apply WithLp.ofLp_injective 2
    apply Prod.ext
    · rfl
    · change (Z (t,x)).fst-0 = (Z (t,x)).fst
      rw [sub_zero]
  have physical := scaledSoundPhysicalNewtonResidual_ae hT hf ha hr b hb base v c
    smooth.fst smooth.snd (fun t => (slices t).fst) (fun t => (slices t).snd) zeroth
  have unique : UniqueDiffOn ℝ S := (uniqueDiffOn_Icc hT).prod uniqueDiffOn_univ
  intro t
  apply (physical t).trans (Filter.Eventually.of_forall fun x => ?_)
  let y : SpaceTime := (t,x)
  have hy : y ∈ S := ⟨t.property,mem_univ _⟩
  have dz := smooth.differentiable (by norm_num) y
  have rate : fderivWithin ℝ U S y = fderiv ℝ Z y :=
    (fderivWithin_congr' (fun z hz => (eq hz).symm) hy).trans ((dz.hasFDerivAt.hasFDerivWithinAt).fderivWithin (unique y hy))
  have residual : soundJetResidual (U y) (fderivWithin ℝ U S y) = soundResidual v c y := by
    rw [← eq hy,rate]
    exact soundJetResidual_eq_soundResidual dz.fst dz.snd
  exact congrArg (fun u => conjugatingWeight aw R x • soundFibreEquiv u) residual.symm

end ChaplyginBlowup.Seed
