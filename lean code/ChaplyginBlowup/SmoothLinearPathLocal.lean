import ChaplyginBlowup.SmoothLinearPathJoint
import ChaplyginBlowup.TimeMeanZeroPrimitive
import Mathlib.Analysis.Calculus.BumpFunction.FiniteDimension

/-! Localize the existing closed-slab linear path regularity theorem in
the labels. On each chart the original trace is the solution throughout
the entire time interval, with its own one-sided time derivatives. -/

noncomputable section

open Set Filter Metric ContinuousLinearMap
open scoped ContDiff Topology
namespace ChaplyginBlowup

open TimeSobolev EulerContinuousTimeIntegral EulerContinuousPathCalculus

variable {D E : Type} [NormedAddCommGroup D] [NormedSpace ℝ D] [FiniteDimensional ℝ D]
    [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]

omit [FiniteDimensional ℝ D] in
private theorem contDiff_smul_supported_in_open {G : Type*}
    [NormedAddCommGroup G] [NormedSpace ℝ G] {O : Set D} (hO : IsOpen O)
    {χ : D → ℝ} (hχ : ContDiff ℝ ∞ χ) (hSupp : tsupport χ ⊆ O)
    {g : D → G} (hg : ContDiffOn ℝ ∞ g O) : ContDiff ℝ ∞ (fun x => χ x • g x) := by
  apply contDiff_iff_contDiffAt.mpr
  intro x
  by_cases hx : x ∈ O
  · exact hχ.contDiffAt.smul (hg.contDiffAt (hO.mem_nhds hx))
  · have hZero := notMem_tsupport_iff_eventuallyEq.mp (show x ∉ tsupport χ from fun h => hx (hSupp h))
    apply (contDiffAt_const (c := (0:G))).congr_of_eventuallyEq
    filter_upwards [hZero] with y hy
    rw [show χ y = 0 from hy,zero_smul]

omit [FiniteDimensional ℝ D] in
private theorem contDiffOn_smul_supported_in_label_chart {G : Type*}
    [NormedAddCommGroup G] [NormedSpace ℝ G] {I : Set ℝ} {O : Set D} (hO : IsOpen O)
    {χ : D → ℝ} (hχ : ContDiff ℝ ∞ χ) (hSupp : tsupport χ ⊆ O)
    {g : ℝ × D → G} (hg : ContDiffOn ℝ ∞ g (I ×ˢ O)) :
    ContDiffOn ℝ ∞ (fun z => χ z.2 • g z) (I ×ˢ (univ : Set D)) := by
  let S := I ×ˢ (univ : Set D)
  let Q := (univ : Set ℝ) ×ˢ O
  intro z hz
  by_cases hx : z.2 ∈ O
  · have hQ : Q ∈ 𝓝 z := (isOpen_univ.prod hO).mem_nhds ⟨mem_univ _,hx⟩
    have hSQ : S ∩ Q = I ×ˢ O := by ext w; simp [S,Q]
    apply (contDiffWithinAt_inter hQ).mp
    rw [hSQ]
    exact (hχ.comp contDiff_snd).contDiffAt.contDiffWithinAt.smul (hg z ⟨hz.1,hx⟩)
  · have hZero := notMem_tsupport_iff_eventuallyEq.mp (show z.2 ∉ tsupport χ from fun h => hx (hSupp h))
    have hNear := hZero.comp_tendsto (continuous_snd.continuousAt (x := z))
    apply ((contDiffAt_const (c := (0:G))).congr_of_eventuallyEq ?_).contDiffWithinAt
    filter_upwards [hNear] with y hy
    rw [show χ y.2 = 0 from hy,zero_smul]

omit [FiniteDimensional ℝ E] in
private theorem trace_eq_const_add_integral_of_rate [CompleteSpace E]
    {T : ℝ} (hT : 0 ≤ T) (W R : Trace T E)
    (hRate : ∀ t : Icc (0:ℝ) T, HasDerivWithinAt (traceExtension hT W) (R t) (Icc 0 T) (t:ℝ)) :
    W = (ContinuousLinearMap.const ℝ (Icc (0:ℝ) T)) (W (leftEndpoint hT))+integral T hT R := by
  apply ContinuousMap.ext
  intro t
  have hW : Continuous (traceExtension hT W) := W.continuous.comp continuous_projIcc
  have hR : Continuous (traceExtension hT R) := R.continuous.comp continuous_projIcc
  have hPrim : (∫ s in (0:ℝ)..(t:ℝ), traceExtension hT R s) =
      traceExtension hT W t - traceExtension hT W 0 := by
    refine intervalIntegral.integral_eq_sub_of_hasDeriv_right_of_le t.property.1
      hW.continuousOn ?_ (hR.intervalIntegrable _ _)
    intro s hs
    have hsT := hs.2.trans_le t.property.2
    have hin : s ∈ Icc 0 T := ⟨hs.1.le,hsT.le⟩
    have hd := (hRate ⟨s,hin⟩).hasDerivAt (Icc_mem_nhds hs.1 hsT)
    simpa only [traceExtension,projIcc_of_mem hT hin] using hd.hasDerivWithinAt (s := Ioi s)
  have h₀ : (0:ℝ) ∈ Icc 0 T := ⟨le_rfl,hT⟩
  change W t = W (leftEndpoint hT) + ∫ s in (0:ℝ)..(t:ℝ), traceExtension hT R s
  rw [hPrim]
  simp only [traceExtension,projIcc_of_mem hT t.property,projIcc_of_mem hT h₀,Subtype.eta,leftEndpoint]
  abel

set_option maxHeartbeats 18500000 in
theorem smoothLinearPath_contDiffOn_label_chart [CompleteSpace E]
    {T : ℝ} (hT : 0 < T) {O : Set D} (hO : IsOpen O)
    {B : D → Trace T (E →L[ℝ] E)} {W f : D → Trace T E}
    (hB : ContDiffOn ℝ ∞ B O) (hW : ContDiffOn ℝ ∞ W O) (hf : ContDiffOn ℝ ∞ f O)
    (hb : ContDiffOn ℝ ∞ (fun z : ℝ × D => traceExtension hT.le (B z.2) z.1) (Icc 0 T ×ˢ O))
    (hF : ContDiffOn ℝ ∞ (fun z : ℝ × D => traceExtension hT.le (f z.2) z.1) (Icc 0 T ×ˢ O))
    (hRate : ∀ x ∈ O, ∀ t : Icc (0:ℝ) T, HasDerivWithinAt (traceExtension hT.le (W x))
      (B x t (W x t)+f x t) (Icc 0 T) (t:ℝ)) :
    ContDiffOn ℝ ∞ (fun z : ℝ × D => traceExtension hT.le (W z.2) z.1) (Icc 0 T ×ˢ O) := by
  intro z hz
  obtain ⟨r,hr,hball⟩ := Metric.mem_nhds_iff.mp (hO.mem_nhds hz.2)
  let β : ContDiffBump z.2 := ⟨r/2,3*r/4,by positivity,by linarith⟩
  let χ : ContDiffBump z.2 := ⟨r/8,r/4,by positivity,by linarith⟩
  have hβ : tsupport (β : D → ℝ) ⊆ O := by
    rw [β.tsupport_eq]
    exact fun x hx => hball (mem_ball.mpr ((mem_closedBall.mp hx).trans_lt (by dsimp [β]; linarith)))
  have hχ : tsupport (χ : D → ℝ) ⊆ O := by
    rw [χ.tsupport_eq]
    exact fun x hx => hball (mem_ball.mpr ((mem_closedBall.mp hx).trans_lt (by dsimp [χ]; linarith)))
  have hβOne (x : D) (hx : χ x ≠ 0) : β x = 1 := by
    have hm : x ∈ Function.support χ := hx
    rw [χ.support_eq] at hm
    apply β.one_of_mem_closedBall
    exact mem_closedBall.mpr ((mem_ball.mp hm).le.trans (by dsimp [β,χ]; linarith))
  let B₀ (x : D) := β x • B x
  let W₀ (x : D) := χ x • W x
  let f₀ (x : D) := χ x • f x
  have hB₀ : ContDiff ℝ ∞ B₀ := contDiff_smul_supported_in_open hO β.contDiff hβ hB
  have hW₀ : ContDiff ℝ ∞ W₀ := contDiff_smul_supported_in_open hO χ.contDiff hχ hW
  have hf₀ : ContDiff ℝ ∞ f₀ := contDiff_smul_supported_in_open hO χ.contDiff hχ hf
  have hb₀ : ContDiffOn ℝ ∞ (fun p : ℝ × D => traceExtension hT.le (B₀ p.2) p.1)
      (Icc 0 T ×ˢ univ) := contDiffOn_smul_supported_in_label_chart hO β.contDiff hβ hb
  have hF₀ : ContDiffOn ℝ ∞ (fun p : ℝ × D => traceExtension hT.le (f₀ p.2) p.1)
      (Icc 0 T ×ˢ univ) := contDiffOn_smul_supported_in_label_chart hO χ.contDiff hχ hF
  let G (x : D) := W₀ x (leftEndpoint hT.le)
  let ev : Trace T E →L[ℝ] E := ContinuousMap.evalCLM ℝ (leftEndpoint hT.le)
  have hG : ContDiff ℝ ∞ G := show ContDiff ℝ ∞ (ev ∘ W₀) from ev.contDiff.comp hW₀
  have hEq (x : D) : W₀ x = (ContinuousLinearMap.const ℝ (Icc (0:ℝ) T)) (G x)+
      integral T hT.le (multiplier (B₀ x) (W₀ x)+f₀ x) := by
    apply trace_eq_const_add_integral_of_rate hT.le
    intro t
    by_cases hx : χ x = 0
    · have hZero : traceExtension hT.le (0 : Trace T E) = fun _ => 0 := rfl
      simpa [W₀,f₀,hx,hZero,multiplier_apply] using hasDerivWithinAt_const (t:ℝ) (Icc 0 T) (0:E)
    · have hxO := hχ (subset_closure (show x ∈ Function.support χ from hx))
      have h := (hRate x hxO t).const_smul (χ x)
      have hFun : traceExtension hT.le (W₀ x) = (χ x) • traceExtension hT.le (W x) := rfl
      rw [hFun]
      simpa only [B₀,W₀,f₀,multiplier_apply,ContinuousMap.add_apply,
        ContinuousMap.smul_apply,hβOne x hx,one_smul,map_smul,smul_add] using h
  have hSmooth := smoothLinearPath_contDiffOn hT hG hB₀ hW₀ hf₀ hEq hb₀ hF₀
  have hNear : ∀ᶠ p : ℝ × D in 𝓝 z, χ p.2 = 1 :=
    χ.eventuallyEq_one.comp_tendsto continuous_snd.continuousAt
  have hEqNear : (fun p : ℝ × D => traceExtension hT.le (W p.2) p.1) =ᶠ[𝓝[Icc 0 T ×ˢ O] z]
      fun p => traceExtension hT.le (W₀ p.2) p.1 := by
    have h := hNear.filter_mono (nhdsWithin_le_nhds (s := Icc (0:ℝ) T ×ˢ O) (a := z))
    filter_upwards [h] with p hp
    simp only [W₀,hp,one_smul]
  have hS : Icc (0:ℝ) T ×ˢ O ⊆ Icc (0:ℝ) T ×ˢ (univ : Set D) := prod_mono_right (subset_univ O)
  exact (hSmooth.mono hS z hz).congr_of_eventuallyEq_of_mem hEqNear hz

end ChaplyginBlowup
