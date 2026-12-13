import ChaplyginBlowup.OuterInitialSobolevLimit
import ChaplyginBlowup.SmoothSpatialL2Jets

/-! Quantitative initial Sobolev control of one physical limit component
from the seed and the actual increments on the old time intervals. -/

noncomputable section
open Set Filter MeasureTheory
open scoped Topology ContDiff
namespace ChaplyginBlowup.Acoustic
open TimeSobolev
variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [CompleteSpace E]

/-- All orders belong to the same physical initial field. At the target
integer order the coefficient is independent of the Mach number and
multiplies the seed size plus the true frequency tail. -/
theorem exists_initial_jets_from_seed_and_old_increments {z : ℝ} (hz : 2 ≤ z)
    (τ : ℕ → ℝ) (hτ : ∀ n, 0 ≤ τ n) (q : ℕ → ℕ) (hq : Monotone q)
    (hqTop : Tendsto q atTop atTop) {m : ℕ} (hm : m ≤ q 0)
    (u : ℕ → Space → E) (hu : ∀ n, ContDiff ℝ ∞ (u n))
    (hMem : ∀ n (w : List (Fin 3)), MemLp (orderedDerivative (w.map axis) (u n)) 2 (volume : Measure Space))
    (D : (n : ℕ) → List Space → Trace (τ n) (HilbertSpatialL2 E))
    (hD : ∀ n, HasSpatialWeakDerivativesTo (q n) (fun l => D n l (leftEndpoint (hτ n))))
    (hRep : ∀ n, (D n [] (leftEndpoint (hτ n)) : Space → E) =ᵐ[volume] fun x => u (n+1) x-u n x)
    (hSize : ∀ n, ‖spatialSobolevTraceSize (D n) (q n)‖ ≤ (outerLayerFrequency z n)⁻¹)
    (seed : List Space → HilbertSpatialL2 E) (hSeed : HasSpatialWeakDerivativesTo m seed)
    (hSeed₀ : (seed [] : Space → E) =ᵐ[volume] u 0)
    (f : Space → E) (hf : ContDiff ℝ ∞ f) (hLim : ∀ (w : List (Fin 3)) x, Tendsto
      (fun n => orderedDerivative (w.map axis) (u n) x) atTop (𝓝 (orderedDerivative (w.map axis) f x))) :
    let S (w : List Space) : Trace 1 (HilbertSpatialL2 E) := ContinuousMap.const _ (seed w)
    ∃ J : List Space → HilbertSpatialL2 E,
      (∀ n, HasSpatialWeakDerivativesTo n J) ∧
      (∀ w, (J w : Space → E) =ᵐ[volume] orderedDerivative w f) ∧
      let U (w : List Space) : Trace 1 (HilbertSpatialL2 E) := ContinuousMap.const _ (J w)
      ‖spatialSobolevTraceSize U m‖ ≤ (2:ℝ)^m*(‖spatialSobolevTraceSize S m‖+2*(outerLayerFrequency z 0)⁻¹) := by
  intro S
  have hTail (w : List (Fin 3)) (n : ℕ) (hw : w.length ≤ q n) :=
    outer_initial_coordinate_L2_tail hz τ hτ q hq u hu D hD hRep hSize w n hw _ (hLim w)
  have hCoord (w : List (Fin 3)) : MemLp (orderedDerivative (w.map axis) f) 2 (volume : Measure Space) := by
    obtain ⟨n,hn⟩ := (tendsto_atTop.1 hqTop w.length).exists
    obtain ⟨P,hP,_⟩ := hTail w n hn
    apply ((Lp.memLp P).add (hMem n w)).ae_eq
    filter_upwards [hP] with x hx
    change P x+orderedDerivative (w.map axis) (u n) x = _
    rw [hx,sub_add_cancel]
  have hAll (l : List Space) : MemLp (orderedDerivative l f) 2 (volume : Measure Space) :=
    orderedDerivative_memLp_of_spatial_coordinates hf (fun w _ => hCoord w) l le_rfl
  let J (l : List Space) := (hAll l).toLp (orderedDerivative l f)
  have hJ (l : List Space) : (J l : Space → E) =ᵐ[volume] orderedDerivative l f := (hAll l).coeFn_toLp
  refine ⟨J,?_,hJ,?_⟩
  · intro n l e _
    have hs : ContDiff ℝ ∞ (orderedDerivative l f) :=
      contDiffOn_univ.mp (orderedDerivative_contDiffOn isOpen_univ l hf.contDiffOn)
    exact isSpatialWeakDerivative_toLp_of_differentiable (hs.differentiable (by simp)) e (hAll l) (hAll (e::l))
  · intro U
    have hFreq : 0 < outerLayerFrequency z 0 := Real.exp_pos _
    apply spatialSobolevTraceSize_le_of_wordBounds m _ (add_nonneg (norm_nonneg _) (mul_nonneg zero_le_two (inv_pos.mpr hFreq).le))
    intro k hk I
    let w := List.ofFn I
    have hw : w.length ≤ m := by simpa only [w,List.length_ofFn] using hk
    obtain ⟨P,hP,hCap⟩ := hTail w 0 (hw.trans hm)
    have hS := hSeed.ae_eq_orderedDerivative_of_smoothBase (hu 0) hSeed₀ (w.map axis) (by simpa using hw)
    have hEq : J (w.map axis) = seed (w.map axis)+P := by
      apply Lp.ext
      filter_upwards [hJ (w.map axis),hS,hP,Lp.coeFn_add (seed (w.map axis)) P] with x h₁ h₂ h₃ h₄
      rw [h₁,h₄,Pi.add_apply,h₂,h₃]
      abel
    have hB := norm_coordinate_traceWord_le_sobolevTraceSize S hk I
    have hSeedBound : ‖seed (w.map axis)‖ ≤ ‖spatialSobolevTraceSize S m‖ :=
      ((S (w.map axis)).norm_coe_le_norm (leftEndpoint zero_le_one)).trans hB
    apply (ContinuousMap.norm_le _ (add_nonneg (norm_nonneg _) (mul_nonneg zero_le_two (inv_pos.mpr hFreq).le))).mpr
    intro t
    change ‖J (w.map axis)‖ ≤ _
    rw [hEq]
    exact (norm_add_le _ _).trans (add_le_add hSeedBound hCap)

end ChaplyginBlowup.Acoustic
