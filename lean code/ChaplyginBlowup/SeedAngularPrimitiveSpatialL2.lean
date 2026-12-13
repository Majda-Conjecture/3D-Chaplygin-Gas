import ChaplyginBlowup.CompactSpatialIndicatorL2
import ChaplyginBlowup.ProfileAngularPrimitive
import Mathlib.Topology.UniformSpace.HeineCantor
import Mathlib.MeasureTheory.Function.LpSeminorm.LpNorm

/-! The period-normalized angular primitive preserves uniform physical
spatial L² bounds without charging the volume of the support ball. -/

noncomputable section

open Set MeasureTheory
open scoped BoundedContinuousFunction

namespace ChaplyginBlowup.Seed

open Angle

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [CompleteSpace E]

omit [NormedSpace ℝ E] [CompleteSpace E] in
private theorem exists_spatiallyCompact_boundedSlices {K : Set Space} (hK : IsCompact K)
    {F : ℝ × Space → E} (hF : Continuous F) (hOff : ∀ t x, x ∉ K → F (t,x) = 0) :
    ∃ U : ℝ → Space →ᵇ E, Continuous U ∧ ∀ t x, U t x = F (t,x) := by
  have hs (t : ℝ) : Continuous (fun x : Space => F (t,x)) := hF.comp (continuous_const.prodMk continuous_id)
  have hb (t : ℝ) : ∃ M : ℝ, ∀ x, ‖F (t,x)‖ ≤ M := by
    obtain ⟨C,hC⟩ := (hK.image_of_continuousOn (hs t).norm.continuousOn).bddAbove
    refine ⟨max 0 C,fun x => ?_⟩
    by_cases hx : x ∈ K
    · exact (hC ⟨x,hx,rfl⟩).trans (le_max_right _ _)
    · rw [hOff t x hx,norm_zero]; exact le_max_left _ _
  choose M hM using hb
  let U (t : ℝ) := BoundedContinuousFunction.ofNormedAddCommGroup (fun x => F (t,x)) (hs t) (M t) (hM t)
  refine ⟨U,?_,fun _ _ => rfl⟩
  refine Metric.continuous_iff.mpr fun t ε hε => ?_
  let I := Icc (t-1) (t+1)
  have hI : t ∈ I := ⟨by linarith,by linarith⟩
  obtain ⟨δ,hδ,hMod⟩ := Metric.uniformContinuousOn_iff.mp
    ((isCompact_Icc.prod hK).uniformContinuousOn_of_continuous (hF.continuousOn (s := I ×ˢ K)))
    (ε/2) (half_pos hε)
  refine ⟨min δ 1,lt_min hδ zero_lt_one,fun s hst => lt_of_le_of_lt ?_ (half_lt_self hε)⟩
  have hst' := abs_lt.mp (show |s-t| < 1 from hst.trans_le (min_le_right _ _))
  have hsI : s ∈ I := ⟨by linarith only [hst'.1], by linarith only [hst'.2]⟩
  apply (BoundedContinuousFunction.dist_le (half_pos hε).le).mpr
  intro x
  change dist (F (s,x)) (F (t,x)) ≤ ε/2
  by_cases hx : x ∈ K
  · exact (hMod (s,x) ⟨hsI,hx⟩ (t,x) ⟨hI,hx⟩
      (by simpa only [dist_prod_same_right] using hst.trans_le (min_le_left _ _))).le
  · rw [hOff s x hx,hOff t x hx,dist_self]; exact (half_pos hε).le

private theorem normalizedPrimitive_comp_clm {H : Type*} [NormedAddCommGroup H] [NormedSpace ℝ H]
    [CompleteSpace H] (C : E →L[ℝ] H) {f : ℝ → E} (hf : Continuous f) (p θ : ℝ) :
    normalizedPrimitive p (C ∘ f) θ = C (normalizedPrimitive p f θ) := by
  have h (s : ℝ) : (∫ a in 0..s, C (f a)) = C (∫ a in 0..s, f a) :=
    C.intervalIntegral_comp_comm (hf.intervalIntegrable _ _)
  have hI : Continuous (fun r : ℝ => ∫ a in (0:ℝ)..r, f a) :=
    continuous_iff_continuousAt.mpr fun r => (hf.integral_hasStrictDerivAt 0 r).hasDerivAt.continuousAt
  unfold normalizedPrimitive averageOf
  simp only [Function.comp_def,h,map_sub,map_smul]
  rw [C.intervalIntegral_comp_comm (hI.intervalIntegrable _ _)]

set_option maxHeartbeats 6500000 in
theorem lpNorm_normalizedPrimitive_spatial {K : Set Space} (hK : IsCompact K) {p H : ℝ}
    (hp : 0 < p) {F : Space × ℝ → E} (hF : Continuous F)
    (hOff : ∀ x ∉ K, ∀ θ, F (x,θ) = 0) (hPer : ∀ x, Function.Periodic (fun s => F (x,s)) p)
    (hMean : ∀ x, averageOf p (fun s => F (x,s)) = 0)
    (hSize : ∀ θ, lpNorm (fun x => F (x,θ)) 2 volume ≤ H) (θ : ℝ) :
    let fθ (x : Space) := normalizedPrimitive p (fun s => F (x,s)) θ
    MemLp fθ 2 volume ∧ lpNorm fθ 2 volume ≤ 2*p*H := by
  intro fθ
  obtain ⟨U,hU,hRead⟩ := exists_spatiallyCompact_boundedSlices (E := E) hK
    (F := fun z => F (z.2,z.1)) (hF.comp (continuous_snd.prodMk continuous_fst))
    (fun s x hx => hOff x hx s)
  let A := compactIndicatorSpatialL2 (E := E) hK
  let ev (x : Space) := BoundedContinuousFunction.evalCLM ℝ (β := E) x
  have hRaw (s : ℝ) : (A (U s) : Space → E) =ᵐ[volume] fun x => F (x,s) :=
    (compactIndicatorSpatialL2_ae hK (U s) (fun x hx => (hRead s x).trans (hOff x hx s))).trans
      (Filter.Eventually.of_forall (hRead s))
  have hPerU : Function.Periodic U p := fun s => BoundedContinuousFunction.ext
    (fun x => (hRead (s+p) x).trans ((hPer x s).trans (hRead s x).symm))
  have hMeanU : averageOf p U = 0 := by
    ext x
    change ev x (p⁻¹ • ∫ s in 0..p, U s) = 0
    rw [map_smul,← (ev x).intervalIntegral_comp_comm (hU.intervalIntegrable _ _)]
    simpa only [averageOf,ev,BoundedContinuousFunction.evalCLM_apply,hRead] using hMean x
  have hMeanA : averageOf p (A ∘ U) = 0 := by
    simp only [averageOf, Function.comp_apply]
    rw [A.intervalIntegral_comp_comm (hU.intervalIntegrable _ _),← map_smul]
    exact (congrArg A hMeanU).trans (map_zero A)
  have hReadNorm (s : ℝ) : ‖A (U s)‖ ≤ H := by
    have hmem := (Lp.memLp (A (U s))).ae_eq (hRaw s)
    rw [Lp.norm_def,eLpNorm_congr_ae (hRaw s),toReal_eLpNorm hmem.1]
    exact hSize s
  let Z := normalizedPrimitive p U θ
  have hZ (x : Space) : Z x = fθ x := by
    change ev x (normalizedPrimitive p U θ) = _
    rw [← normalizedPrimitive_comp_clm (ev x) hU p θ]
    exact congrArg (fun g : ℝ → E => normalizedPrimitive p g θ) (funext fun s => hRead s x)
  have hOffZ (x : Space) (hx : x ∉ K) : Z x = 0 := by
    rw [hZ x]
    change normalizedPrimitive p (fun s => F (x,s)) θ = 0
    simp only [show (fun s => F (x,s)) = (fun _ : ℝ => (0:E)) from funext (hOff x hx),
      normalizedPrimitive,averageOf,Pi.zero_apply,intervalIntegral.integral_zero,smul_zero,sub_self]
  have hRep := (compactIndicatorSpatialL2_ae hK Z hOffZ).trans (Filter.Eventually.of_forall hZ)
  have hMem : MemLp fθ 2 volume := (Lp.memLp (A Z)).ae_eq hRep
  refine ⟨hMem,?_⟩
  have hN := normalizedPrimitive_norm_le hp (A.continuous.comp hU)
    (fun s => congrArg A (hPerU s)) hMeanA hReadNorm θ
  rw [normalizedPrimitive_comp_clm A hU p θ] at hN
  change ‖A Z‖ ≤ _ at hN
  rwa [Lp.norm_def,eLpNorm_congr_ae hRep,toReal_eLpNorm hMem.1] at hN

end ChaplyginBlowup.Seed
