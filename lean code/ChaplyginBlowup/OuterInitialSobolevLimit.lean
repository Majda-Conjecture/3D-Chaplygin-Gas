import ChaplyginBlowup.OuterSpatialL2Tail
import ChaplyginBlowup.CoordinateDerivativeTensors
import ChaplyginBlowup.OuterReferenceEuler

/-! Full-space initial-time Sobolev membership of the same limit jets.
Any fixed order can start from a later finite stage of the growing schedule. -/

noncomputable section
open Set Filter MeasureTheory ContinuousLinearMap
open scoped Topology ContDiff
namespace ChaplyginBlowup.Acoustic
open TimeSobolev
variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [CompleteSpace E]

/-- Read an arbitrary spatial word of the joint limit on a preterminal slice,
including the initial slice. -/
theorem outer_sound_spatial_word {T t : ℝ} (ht : t ∈ Ico 0 T)
    (Z : List (Fin 3) → SpaceTime → AcousticFibre)
    (hD : ∀ l p, p ∈ Ico 0 T ×ˢ (univ : Set Space) → HasFDerivWithinAt (Z l)
      (soundJetDifferential l (fun w => Z w p)) (Ico 0 T ×ˢ univ) p)
    (l : List (Fin 3)) :
    orderedDerivative (l.map axis) (fun x => Z [] (t,x)) = fun x => Z l (t,x) := by
  induction l with
  | nil => rfl
  | cons i w ih =>
    funext x
    change fderiv ℝ (orderedDerivative (w.map axis) (fun y => Z [] (t,y))) x (axis i) = _
    rw [ih]
    have h := (hD w (t,x) ⟨ht,mem_univ _⟩).comp_hasFDerivAt x (hasFDerivAt_prodMk_right t x)
      (Eventually.of_forall fun _ => ⟨ht,mem_univ _⟩)
    change fderiv ℝ (Z w ∘ Prod.mk t) x (axis i) = _
    rw [h.fderiv]
    exact outer_sound_derivative_axis _ w i

/-- At time zero the original Sobolev trace estimate controls the L² error
of each coordinate word by the same inverse-frequency tail. -/
theorem outer_initial_coordinate_L2_tail {z : ℝ} (hz : 2 ≤ z)
    (τ : ℕ → ℝ) (hτ : ∀ n, 0 ≤ τ n) (q : ℕ → ℕ) (hq : Monotone q)
    (u : ℕ → Space → E) (hu : ∀ n, ContDiff ℝ ∞ (u n))
    (D : (n : ℕ) → List Space → Trace (τ n) (HilbertSpatialL2 E))
    (hD : ∀ n, HasSpatialWeakDerivativesTo (q n) (fun w => D n w (leftEndpoint (hτ n))))
    (hRep : ∀ n, (D n [] (leftEndpoint (hτ n)) : Space → E) =ᵐ[volume] fun x => u (n+1) x-u n x)
    (hSize : ∀ n, ‖spatialSobolevTraceSize (D n) (q n)‖ ≤ (outerLayerFrequency z n)⁻¹)
    (w : List (Fin 3)) (n : ℕ) (hw : w.length ≤ q n) (v : Space → E)
    (hLim : ∀ x, Tendsto (fun i => orderedDerivative (w.map axis) (u i) x) atTop (𝓝 (v x))) :
    ∃ U : HilbertSpatialL2 E, (U : Space → E) =ᵐ[volume] (fun x => v x-orderedDerivative (w.map axis) (u n) x) ∧
      ‖U‖ ≤ 2*(outerLayerFrequency z n)⁻¹ := by
  refine exists_outer_coordinate_L2_tail hz q hq u hu (fun i l => D i l (leftEndpoint (hτ i))) hD hRep w n hw ?_ v hLim
  intro i hi
  have hWord := norm_coordinate_traceWord_le_sobolevTraceSize (D i) (hw.trans (hq hi)) w.get
  calc
    _ ≤ ‖D i (w.map axis)‖ := (D i (w.map axis)).norm_coe_le_norm _
    _ ≤ ‖spatialSobolevTraceSize (D i) (q i)‖ := by simpa only [List.ofFn_get] using hWord
    _ ≤ _ := hSize i

omit [CompleteSpace E] in
/-- The coordinate tail identifies the genuine square-integrable derivatives
of the smooth limiting field on all of space. The Sobolev input concerns
only the finite approximating stages. -/
theorem outer_initial_sobolev_of_coordinate_tails (q : ℕ → ℕ) (hq : Tendsto q atTop atTop)
    (u : ℕ → Space → E) (v : Space → E) (hv : ContDiff ℝ ∞ v)
    (hStage : ∀ i (w : List (Fin 3)), MemLp (orderedDerivative (w.map axis) (u i)) 2 (volume : Measure Space))
    (hTail : ∀ (w : List (Fin 3)) i, w.length ≤ q i →
      ∃ U : HilbertSpatialL2 E, (U : Space → E) =ᵐ[volume]
        fun x => orderedDerivative (w.map axis) v x-orderedDerivative (w.map axis) (u i) x) :
    ∀ m, MemLp (iteratedFDeriv ℝ m v) 2 (volume : Measure Space) := by
  intro m
  refine (iteratedFDeriv_memLp_of_coordinateWord m hv ?_).1
  intro a
  let w := List.ofFn a
  obtain ⟨i,hi⟩ := (tendsto_atTop.1 hq w.length).exists
  obtain ⟨U,hU⟩ := hTail w i hi
  have h := (Lp.memLp U).add (hStage i w)
  apply h.ae_eq
  filter_upwards [hU] with x hx
  change U x+orderedDerivative (w.map axis) (u i) x = orderedDerivative (w.map axis) v x
  rw [hx,sub_add_cancel]

end ChaplyginBlowup.Acoustic
