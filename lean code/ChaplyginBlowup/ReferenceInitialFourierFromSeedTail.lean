import ChaplyginBlowup.OuterInitialCoordinateTails
import ChaplyginBlowup.OuterInitialScalarFourier
import ChaplyginBlowup.SmoothSpatialL2Jets
import ChaplyginBlowup.SeedCorrectedInitialSobolev
import ChaplyginBlowup.SobolevOrderReduction

/-! At the real order used in the lifespan theorem, the old-time
differences control the actual initial limit minus the original seed.
Only this difference uses the integer order of the old-time estimate. -/

noncomputable section

open Set Filter MeasureTheory
open scoped ContDiff Topology

namespace ChaplyginBlowup.Acoustic

open TimeSobolev Sobolev

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [CompleteSpace E]

set_option maxHeartbeats 14000000 in
/-- The real-order Fourier norm of the actual limit minus its first stage is controlled directly by the old-window tail. -/
theorem hasNormAtMost_initial_difference_of_old_windows
    {z s : ℝ} (hz : 2 ≤ z) (m : ℕ) (hs : s ≤ (m:ℝ))
    (τ : ℕ → ℝ) (hτ : ∀ n, 0 ≤ τ n) (q : ℕ → ℕ) (hq : Monotone q) (hm : m ≤ q 0)
    (u : ℕ → Space → E) (hu : ∀ n, ContDiff ℝ ∞ (u n))
    (D : (n : ℕ) → List Space → Trace (τ n) (HilbertSpatialL2 E))
    (hD : ∀ n, HasSpatialWeakDerivativesTo (q n) (fun w => D n w (leftEndpoint (hτ n))))
    (hRep : ∀ n, (D n [] (leftEndpoint (hτ n)) : Space → E) =ᵐ[volume] fun x => u (n+1) x-u n x)
    (hSize : ∀ n, ‖spatialSobolevTraceSize (D n) (q n)‖ ≤ (outerLayerFrequency z n)⁻¹)
    (f : Space → E) (hf : ContDiff ℝ ∞ f)
    (hLim : ∀ (w : List (Fin 3)) x, Tendsto (fun n => orderedDerivative (w.map axis) (u n) x)
      atTop (𝓝 (orderedDerivative (w.map axis) f x)))
    (P : E →L[ℝ] ℝ) (hP : ‖P‖ ≤ 1)
    : HasNormAtMost s (P ∘ (f-u 0)) ((2:ℝ)^m*(2*(outerLayerFrequency z 0)⁻¹)) := by
  let δ := 2*(outerLayerFrequency z 0)⁻¹
  have hδ : 0 ≤ δ := mul_nonneg zero_le_two (inv_pos.mpr (Real.exp_pos _)).le
  let d := P ∘ (f-u 0)
  have baseSmooth : ContDiff ℝ ∞ (f-u 0) := hf.sub (hu 0)
  have dSmooth : ContDiff ℝ ∞ d := P.contDiff.comp baseSmooth
  have tailWord (w : List (Fin 3)) (hw : w.length ≤ m) :
      ∃ J : HilbertSpatialL2 ℝ, (J : Space → ℝ) =ᵐ[volume] orderedDerivative (w.map axis) d ∧ ‖J‖ ≤ δ := by
    obtain ⟨J,hRead,hCap⟩ := outer_initial_coordinate_L2_tail hz τ hτ q hq u hu D hD hRep hSize
      w 0 (hw.trans hm) (orderedDerivative (w.map axis) f) (hLim w)
    let A := P.compLpL 2 (volume : Measure Space)
    refine ⟨A J,?_,(A.le_of_opNorm_le (P.norm_compLpL_le.trans hP) J).trans (by simpa only [one_mul] using hCap)⟩
    filter_upwards [P.coeFn_compLpL (p := 2) (μ := (volume : Measure Space)) J,hRead] with x hA hJ
    change (P.compLpL 2 (volume : Measure Space)) J x = orderedDerivative (w.map axis) d x
    rw [hA,hJ]
    dsimp only [d]
    rw [orderedDerivative_map isOpen_univ _ P baseSmooth.contDiffOn (mem_univ x)]
    change P (orderedDerivative (w.map axis) f x - orderedDerivative (w.map axis) (u 0) x) =
      P (orderedDerivative (w.map axis) (fun y => f y - u 0 y) x)
    rw [orderedDerivative_sub isOpen_univ _ hf.contDiffOn (hu 0).contDiffOn (mem_univ x)]
  obtain ⟨J,hRead,hWeak⟩ := exists_smoothSpatialL2Jets dSmooth m (fun w hw => by
    obtain ⟨R,hR,_⟩ := tailWord w hw
    exact (Lp.memLp R).ae_eq hR)
  let U (w : List Space) : Trace 1 (HilbertSpatialL2 ℝ) := ContinuousMap.const _ (J w)
  let t : Icc (0:ℝ) 1 := leftEndpoint zero_le_one
  obtain ⟨g,hG,exactSize⟩ := exists_scalarFourier_of_spatial_trace m U t (fun l e hl => hWeak l hl e)
  have jetsBound : ‖spatialSobolevTraceSize U m‖ ≤ (2:ℝ)^m*δ := by
    apply spatialSobolevTraceSize_le_of_wordBounds m U hδ
    intro k hk I
    let w := List.ofFn I
    have hw : w.length ≤ m := by simpa only [w,List.length_ofFn] using hk
    obtain ⟨R,hR,hRcap⟩ := tailWord w hw
    have same : J (w.map axis) = R :=
      Lp.ext ((hRead (w.map axis) (by simpa only [List.length_map] using hw)).trans hR.symm)
    apply (ContinuousMap.norm_le _ hδ).mpr
    intro _
    change ‖J (w.map axis)‖ ≤ δ
    rw [same]
    exact hRcap
  have boundG : ‖g‖ ≤ (2:ℝ)^m*δ := calc
    _ = spatialSobolevTraceSize U m t := exactSize.symm
    _ ≤ ‖spatialSobolevTraceSize U m‖ := (Real.le_norm_self _).trans ((spatialSobolevTraceSize U m).norm_coe_le_norm t)
    _ ≤ _ := jetsBound
  obtain ⟨g',hG',hLess⟩ := hG.exists_lower_norm_le hs
  let p := Complex.ofRealCLM.compLpL 2 (volume : Measure Space) (J [])
  have hp : (p : Space → ℂ) =ᵐ[volume] fun x => (d x : ℂ) := by
    filter_upwards [Complex.ofRealCLM.coeFn_compLpL (p := 2) (μ := (volume : Measure Space)) (J []),
      hRead [] (Nat.zero_le m)] with x hp hJ
    rw [hp,hJ]
    rfl
  exact ⟨p,g',hp,hG',hLess.trans boundG⟩

set_option maxHeartbeats 14000000 in
theorem hasNormAtMost_reference_of_seed_and_old_windows
    {z s B : ℝ} (hz : 2 ≤ z) (m : ℕ) (hs : s ≤ (m:ℝ))
    (τ : ℕ → ℝ) (hτ : ∀ n, 0 ≤ τ n) (q : ℕ → ℕ) (hq : Monotone q) (hm : m ≤ q 0)
    (u : ℕ → Space → E) (hu : ∀ n, ContDiff ℝ ∞ (u n))
    (D : (n : ℕ) → List Space → Trace (τ n) (HilbertSpatialL2 E))
    (hD : ∀ n, HasSpatialWeakDerivativesTo (q n) (fun w => D n w (leftEndpoint (hτ n))))
    (hRep : ∀ n, (D n [] (leftEndpoint (hτ n)) : Space → E) =ᵐ[volume] fun x => u (n+1) x-u n x)
    (hSize : ∀ n, ‖spatialSobolevTraceSize (D n) (q n)‖ ≤ (outerLayerFrequency z n)⁻¹)
    (f : Space → E) (hf : ContDiff ℝ ∞ f)
    (hLim : ∀ (w : List (Fin 3)) x, Tendsto (fun n => orderedDerivative (w.map axis) (u n) x)
      atTop (𝓝 (orderedDerivative (w.map axis) f x)))
    (P : E →L[ℝ] ℝ) (hP : ‖P‖ ≤ 1)
    (seed : HasNormAtMost s (P ∘ u 0) B) :
    HasNormAtMost s (P ∘ f) (B+(2:ℝ)^m*(2*(outerLayerFrequency z 0)⁻¹)) := by
  have tail := hasNormAtMost_initial_difference_of_old_windows hz m hs τ hτ q hq hm u hu D hD hRep hSize
    f hf hLim P hP
  have same : (P ∘ u 0)+(P ∘ (f-u 0)) = P ∘ f := by
    funext x
    change P (u 0 x)+P (f x-u 0 x) = P (f x)
    rw [map_sub,add_sub_cancel]
  rw [← same]
  exact seed.add tail

end ChaplyginBlowup.Acoustic
