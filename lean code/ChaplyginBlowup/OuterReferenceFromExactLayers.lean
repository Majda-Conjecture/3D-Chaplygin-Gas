import ChaplyginBlowup.OuterReferenceEndpoint
import ChaplyginBlowup.OuterReferencePeakGrowth

/-! Fixed-Mach reference solution of the limit proposition. All increment
representatives, radial derivatives, and central decompositions below refer
to the input sequence `u` at the stated physical times. -/

noncomputable section

open Set Filter MeasureTheory ContinuousLinearMap InnerProductSpace
open scoped ContDiff Topology RealInnerProductSpace ZeroAtInfty

namespace ChaplyginBlowup.Acoustic

open TimeSobolev

/-- Build the reference flow from exact stages with the manuscript estimates.
This is conditional on the stage construction. The same solution is maximal,
blows up at the origin, and has the velocity and density endpoint curves. -/
theorem exists_referenceFlow_from_exact_layers {z μ T Mv Mc b K : ℝ}
    (hz : 2 ≤ z) (hμ : 0 < μ) (hT : 0 < T)
    (u : ℕ → Flow) (S τ : ℕ → ℝ) (hS : ∀ n, T < S n) (hu : ∀ n, SolvesOn (u n) (S n))
    (hτ : Monotone τ) (hWindow : ∀ n, τ n ∈ Ico 0 T) (hTime : Tendsto τ atTop (𝓝 T))
    (q : ℕ → ℕ) (hq : Monotone q) (hqTop : Tendsto q atTop atTop) (hq₀ : 3 ≤ q 0)
    (Gv : (n : ℕ) → List Space → Trace (τ n) (HilbertSpatialL2 Space))
    (Gc : (n : ℕ) → List Space → Trace (τ n) (HilbertSpatialL2 ℝ))
    (hvD : ∀ n t, HasSpatialWeakDerivativesTo (q n) (fun l => Gv n l t))
    (hcD : ∀ n t, HasSpatialWeakDerivativesTo (q n) (fun l => Gc n l t))
    (hvRep : ∀ n t, (Gv n [] t : Space → Space) =ᵐ[volume] fun x => (u (n+1)).v t x-(u n).v t x)
    (hcRep : ∀ n t, (Gc n [] t : Space → ℝ) =ᵐ[volume] fun x => ((u (n+1)).ρ t x)⁻¹-((u n).ρ t x)⁻¹)
    (hStep : ∀ n, ‖spatialSobolevTraceSize (Gv n) (q n)+spatialSobolevTraceSize (Gc n) (q n)‖ ≤
      (outerLayerFrequency z n)⁻¹)
    (V : ℕ → C(Icc (0:ℝ) T,C₀(Space,Space))) (C : ℕ → C(Icc (0:ℝ) T,C₀(Space,ℝ)))
    (hV : ∀ n t x, V n t x = (u n).v t x) (hC : ∀ n t x, C n t x = ((u n).ρ t x)⁻¹-1)
    (B : ℕ → ℝ → ℝ) (hBI : ∀ n, IntegrableOn (B n) (Ioi 0)) (hB₀ : ∀ n s, 0 ≤ B n s)
    (hSum : Summable (fun n => ∫ s in Ioi (0:ℝ), B n s)) (hBudget : (∑' n, ∫ s in Ioi (0:ℝ), B n s) ≤ b)
    (hV₀ : ∀ t x, ‖V 0 t x‖ ≤ Mv) (hC₀ : ∀ t x, ‖C 0 t x‖ ≤ Mc)
    (hMv : Mv+b ≤ 1) (hMc : Mc+b ≤ 1/3)
    (hDV : ∀ n (t : Icc (0:ℝ) T) x, ‖fderiv ℝ (fun y => (u (n+1)).v t y-(u n).v t y) x‖ ≤ B n ‖x‖)
    (hDC : ∀ n (t : Icc (0:ℝ) T) x,
      ‖fderiv ℝ (fun y => ((u (n+1)).ρ t y)⁻¹-((u n).ρ t y)⁻¹) x‖ ≤ B n ‖x‖)
    (p r : ℕ → Space) (hp : ∀ n, ‖p n‖ = 1) (hr : ∀ n, ‖r n‖ = 1) (hpr : ∀ n, ⟪p n,r n⟫ = 0)
    (H E : ℕ → Space →L[ℝ] Space) (hOld : ∀ n, ‖H n‖ ≤ K*outerPeakAmplitude z n)
    (hE : ∀ n, ‖E n‖ ≤ (outerLayerFrequency z (n+1))^(-(1/4):ℝ))
    (hShear : ∀ n, fderiv ℝ ((u (n+2)).v (τ (n+2))) 0 =
      μ • (H n+outerPeakAmplitude z (n+1) • (innerSL ℝ (p n)).smulRight (r n)+E n)) :
    ∃ w : Flow, SolvesOn w T ∧ MaximalFrom w w.trace T ∧ OriginBlowup w T ∧ GradientBlowup w T ∧
      EndpointState w T ∧
      (∀ t ∈ Ico 0 T, ∀ x, Tendsto (fun n => (u n).v t x) atTop (𝓝 (w.v t x)) ∧
        Tendsto (fun n => (u n).ρ t x) atTop (𝓝 (w.ρ t x))) ∧
      (∀ᶠ n in atTop, μ*outerPeakAmplitude z (n+1)/4 ≤ ‖curl (w.v (τ (n+2))) 0‖) ∧
      ∃ (v : C(Icc (0:ℝ) T,C₀(Space,Space))) (c R : C(Icc (0:ℝ) T,C₀(Space,ℝ))),
        (∀ t : Icc (0:ℝ) T, (t:ℝ) < T → ∀ x, v t x = w.v t x ∧ R t x = w.ρ t x-1) ∧
        ∀ t x, R t x = (1+c t x)⁻¹-1 ∧ ‖v t x‖ ≤ Mv+b ∧ ‖c t x‖ ≤ Mc+b ∧
          ‖R t x‖ ≤ (3/2)*(Mc+b) := by
  have hCover (t : ℝ) (ht : t ∈ Ico 0 T) : ∃ j, t < τ j :=
    (hTime.eventually (Ioi_mem_nhds ht.2)).exists
  obtain ⟨Z,M,hM,hs,hd,hJ,hTail⟩ := exists_outer_reference_sound_limit hz u S τ hτ hu
    (fun j n _ => (hWindow j).2.trans (hS n)) hCover q hq hqTop Gv Gc hvD hcD hvRep hcRep hStep
  have hLimit (y : SpaceTime) (hy : y ∈ Ico 0 T ×ˢ (univ : Set Space)) :
      Tendsto (fun n => flowSoundField (u n) y) atTop (𝓝 (Z [] y)) := by
    obtain ⟨j,hj⟩ := hCover y.1 hy.1
    exact (hJ [] j).tendsto_at (x := y) ⟨⟨hy.1.1,hj.le⟩,hy.2⟩
  obtain ⟨hSol,hEnd,hCurves⟩ := outerReferenceFlow_solves_and_extends hT u Z (hs []) (hd []) hLimit
    V C hV hC B hBI hB₀ hSum hBudget hV₀ hC₀ hMv hMc S hS hu hDV hDC
  have hColumns (n : ℕ) (i : Fin 3) := hTail [i] n (show [i].length+2 ≤ q n from
    hq₀.trans (hq (Nat.zero_le n))) (τ n,0) ⟨⟨(hWindow n).1,le_rfl⟩,mem_univ _⟩
  obtain ⟨hPeak,hBlow⟩ := outerReferenceFlow_originBlowup_of_layers hz hμ hM.le u τ hWindow hTime Z
    (hd []) hColumns p r hp hr hpr H E hOld hE hShear
  let w := outerReferenceFlow (Z [])
  refine ⟨w,hSol,maximalFrom_of_originBlowup rfl hSol hBlow,hBlow,gradientBlowup_of_origin hSol hBlow,
    hEnd,?_,hPeak,hCurves⟩
  intro t ht x
  have h := hLimit (t,x) ⟨ht,mem_univ _⟩
  have hVlim := ((WithLp.sndL 2 ℝ ℝ Space).continuous.tendsto _).comp h
  have hClim := ((WithLp.fstL 2 ℝ ℝ Space).continuous.tendsto _).comp h
  have hc : Tendsto (fun n => 1+(flowSoundField (u n) (t,x)).fst) atTop (𝓝 (1+(Z [] (t,x)).fst)) :=
    tendsto_const_nhds.add hClim
  have hpos : 0 < 1+(Z [] (t,x)).fst := inv_pos.mp (hSol.positiveRho t ht x)
  refine ⟨hVlim,(hc.inv₀ hpos.ne').congr' (Eventually.of_forall fun n => ?_)⟩
  rw [flowSoundField_fst,inv_inv]

end ChaplyginBlowup.Acoustic
