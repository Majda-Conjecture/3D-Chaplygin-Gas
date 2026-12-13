import ChaplyginBlowup.OuterInitialSobolevLimit
import ChaplyginBlowup.OuterInitialDensitySobolev
import ChaplyginBlowup.OuterReferenceSoundLimit
import ChaplyginBlowup.CompactInitialRadius

/-! Global Sobolev regularity of the initial velocity and density of the
actual reference limit, from finite-stage initial regularity and the
ordinary old-window increments. -/

noncomputable section
open Set Filter MeasureTheory ContinuousLinearMap
open scoped Topology ContDiff ENNReal
namespace ChaplyginBlowup.Acoustic
open TimeSobolev

private theorem outer_initial_component {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [CompleteSpace E]
    {T : ℝ} (hT : 0 < T) (u : ℕ → Flow) (S : ℕ → ℝ) (hu : ∀ i, SolvesOn (u i) (S i))
    (Z : List (Fin 3) → SpaceTime → AcousticFibre)
    (hZ : ContDiffOn ℝ ∞ (Z []) (Ico 0 T ×ˢ (univ : Set Space)))
    (hD : ∀ l p, p ∈ Ico 0 T ×ˢ (univ : Set Space) → HasFDerivWithinAt (Z l)
      (soundJetDifferential l (fun w => Z w p)) (Ico 0 T ×ˢ univ) p)
    (hLim : ∀ (w : List (Fin 3)) x, Tendsto (fun i =>
      orderedDerivative (w.map axis) (fun y => flowSoundField (u i) (0,y)) x) atTop (𝓝 (Z w (0,x))))
    {z : ℝ} (hz : 2 ≤ z) (τ : ℕ → ℝ) (hτ : ∀ i, 0 ≤ τ i) (q : ℕ → ℕ)
    (hq : Monotone q) (hqTop : Tendsto q atTop atTop)
    (L : AcousticFibre →L[ℝ] E) (G : (i : ℕ) → List Space → Trace (τ i) (HilbertSpatialL2 E))
    (hJets : ∀ i, HasSpatialWeakDerivativesTo (q i) (fun w => G i w (leftEndpoint (hτ i))))
    (hRep : ∀ i, (G i [] (leftEndpoint (hτ i)) : Space → E) =ᵐ[volume] fun x =>
      L (flowSoundField (u (i+1)) (0,x))-L (flowSoundField (u i) (0,x)))
    (hStep : ∀ i, ‖spatialSobolevTraceSize (G i) (q i)‖ ≤ (outerLayerFrequency z i)⁻¹)
    (hStage : ∀ i (w : List (Fin 3)), MemLp (orderedDerivative (w.map axis)
      (fun x => L (flowSoundField (u i) (0,x)))) 2 (volume : Measure Space)) :
    ∀ w : List (Fin 3), MemLp (orderedDerivative (w.map axis) (fun x => L (Z [] (0,x)))) 2
      (volume : Measure Space) := by
  let f (i : ℕ) := fun x : Space => flowSoundField (u i) (0,x)
  let g := fun x : Space => Z [] (0,x)
  have hf (i : ℕ) : ContDiff ℝ ∞ (f i) :=
    (flowSoundField_contDiffOn (hu i)).comp_contDiff (contDiff_const.prodMk contDiff_id)
      (fun _ => ⟨⟨le_rfl,(hu i).positiveTime⟩,trivial⟩)
  have hg : ContDiff ℝ ∞ g := hZ.comp_contDiff (contDiff_const.prodMk contDiff_id)
    (fun _ => ⟨⟨le_rfl,hT⟩,trivial⟩)
  intro w
  obtain ⟨i,hi⟩ := (tendsto_atTop.1 hqTop w.length).exists
  have hConv (x : Space) : Tendsto (fun n => orderedDerivative (w.map axis) (L ∘ f n) x)
      atTop (𝓝 (orderedDerivative (w.map axis) (L ∘ g) x)) := by
    rw [orderedDerivative_map isOpen_univ _ L hg.contDiffOn (mem_univ x)]
    change Tendsto _ atTop (𝓝 (L (orderedDerivative (w.map axis) (fun y => Z [] (0,y)) x)))
    rw [congrFun (outer_sound_spatial_word (show (0:ℝ) ∈ Ico 0 T from ⟨le_rfl,hT⟩) Z hD w) x]
    apply ((L.continuous.tendsto _).comp (hLim w x)).congr'
    exact Eventually.of_forall fun n => (orderedDerivative_map isOpen_univ _ L (hf n).contDiffOn (mem_univ x)).symm
  obtain ⟨U,hU,_⟩ := outer_initial_coordinate_L2_tail hz τ hτ q hq (fun i => L ∘ f i)
    (fun i => L.contDiff.comp (hf i)) G hJets hRep hStep w i hi _ hConv
  apply ((Lp.memLp U).add (hStage i w)).ae_eq
  filter_upwards [hU] with x hx
  change U x+orderedDerivative (w.map axis) (L ∘ f i) x = orderedDerivative (w.map axis) (L ∘ g) x
  rw [hx,sub_add_cancel]

set_option maxHeartbeats 2300000 in
/-- This is the all-integer initial regularity used by the compact localization.
The density here is the reciprocal of the same limit sound speed. -/
theorem outerReference_initial_sobolev_and_cutoff {z T cMin : ℝ} (hz : 2 ≤ z) (hT : 0 < T)
    (u : ℕ → Flow) (S : ℕ → ℝ) (hu : ∀ i, SolvesOn (u i) (S i))
    (τ : ℕ → ℝ) (hτ : ∀ i, 0 ≤ τ i) (q : ℕ → ℕ) (hq : Monotone q) (hqTop : Tendsto q atTop atTop)
    (Z : List (Fin 3) → SpaceTime → AcousticFibre)
    (hZ : ContDiffOn ℝ ∞ (Z []) (Ico 0 T ×ˢ (univ : Set Space)))
    (hD : ∀ l p, p ∈ Ico 0 T ×ˢ (univ : Set Space) → HasFDerivWithinAt (Z l)
      (soundJetDifferential l (fun w => Z w p)) (Ico 0 T ×ˢ univ) p)
    (hLim : ∀ (w : List (Fin 3)) x, Tendsto (fun i => orderedDerivative (w.map axis)
      (fun y => flowSoundField (u i) (0,y)) x) atTop (𝓝 (Z w (0,x))))
    (hMin : 0 < cMin) (hPos : ∀ x, cMin ≤ 1+(Z [] (0,x)).fst)
    (Gv : (i : ℕ) → List Space → Trace (τ i) (HilbertSpatialL2 Space))
    (Gc : (i : ℕ) → List Space → Trace (τ i) (HilbertSpatialL2 ℝ))
    (hvD : ∀ i, HasSpatialWeakDerivativesTo (q i) (fun w => Gv i w (leftEndpoint (hτ i))))
    (hcD : ∀ i, HasSpatialWeakDerivativesTo (q i) (fun w => Gc i w (leftEndpoint (hτ i))))
    (hvRep : ∀ i, (Gv i [] (leftEndpoint (hτ i)) : Space → Space) =ᵐ[volume]
      fun x => (u (i+1)).v 0 x-(u i).v 0 x)
    (hcRep : ∀ i, (Gc i [] (leftEndpoint (hτ i)) : Space → ℝ) =ᵐ[volume]
      fun x => ((u (i+1)).ρ 0 x)⁻¹-((u i).ρ 0 x)⁻¹)
    (hStep : ∀ i, ‖spatialSobolevTraceSize (Gv i) (q i)+spatialSobolevTraceSize (Gc i) (q i)‖ ≤
      (outerLayerFrequency z i)⁻¹)
    (hStage : ∀ n (w : List (Fin 3)),
      MemLp (orderedDerivative (w.map axis) ((u n).v 0)) 2 (volume : Measure Space) ∧
      MemLp (orderedDerivative (w.map axis) (fun x => ((u n).ρ 0 x)⁻¹-1)) 2 (volume : Measure Space)) :
    let d := (outerReferenceFlow (Z [])).trace
    (∀ m, MemLp (iteratedFDeriv ℝ m d.v) 2 (volume : Measure Space) ∧
      MemLp (iteratedFDeriv ℝ m (fun x => d.ρ x-1)) 2 (volume : Measure Space)) ∧
    ∀ (m : ℕ) {δ : ℝ≥0∞}, 0 < δ → ∃ R : ℝ, 8*(1+3*T) < R ∧ ∀ j ≤ m, Gluing.CutoffJetBounds d R j δ := by
  intro d
  let P := WithLp.fstL 2 ℝ ℝ Space
  let Q := WithLp.sndL 2 ℝ ℝ Space
  have hVsize (i : ℕ) : ‖spatialSobolevTraceSize (Gv i) (q i)‖ ≤ (outerLayerFrequency z i)⁻¹ :=
    (norm_le_norm_add_of_nonneg_traces (spatialSobolevTraceSize (Gv i) (q i))
      (spatialSobolevTraceSize (Gc i) (q i)) (fun _ => Real.sqrt_nonneg _) (fun _ => Real.sqrt_nonneg _)).trans (hStep i)
  have hCsize (i : ℕ) : ‖spatialSobolevTraceSize (Gc i) (q i)‖ ≤ (outerLayerFrequency z i)⁻¹ := by
    have h := hStep i
    rw [add_comm (spatialSobolevTraceSize (Gv i) (q i))] at h
    exact (norm_le_norm_add_of_nonneg_traces (spatialSobolevTraceSize (Gc i) (q i))
      (spatialSobolevTraceSize (Gv i) (q i)) (fun _ => Real.sqrt_nonneg _) (fun _ => Real.sqrt_nonneg _)).trans h
  have hV := outer_initial_component (E := Space) hT u S hu Z hZ hD hLim hz τ hτ q hq hqTop Q Gv hvD hvRep
    hVsize (fun i w => (hStage i w).1)
  have hC := outer_initial_component (E := ℝ) hT u S hu Z hZ hD hLim hz τ hτ q hq hqTop P Gc hcD
    (fun i => (hcRep i).mono fun x hx => by
      change _ = (((u (i+1)).ρ 0 x)⁻¹-1)-(((u i).ρ 0 x)⁻¹-1)
      rw [hx,sub_sub_sub_cancel_right])
    hCsize
    (fun i w => (hStage i w).2)
  have hSmooth : ContDiff ℝ ∞ (fun x : Space => Z [] (0,x)) :=
    hZ.comp_contDiff (contDiff_const.prodMk contDiff_id) (fun _ => ⟨⟨le_rfl,hT⟩,trivial⟩)
  have hv : ContDiff ℝ ∞ d.v := Q.contDiff.comp hSmooth
  have hc := P.contDiff.comp hSmooth
  have hρ : ContDiff ℝ ∞ (fun x => d.ρ x-1) :=
    ((contDiff_const.add hc).inv (fun x => (hMin.trans_le (hPos x)).ne')).sub contDiff_const
  have hv₂ (m : ℕ) := (iteratedFDeriv_memLp_of_coordinateWord m hv (fun w => hV (List.ofFn w))).1
  have hρ₂ := outer_initial_density_sobolev_of_sound hc hMin hPos hC
  exact ⟨fun m => ⟨hv₂ m,hρ₂ m⟩,fun m _ hδ => Gluing.exists_large_compact_initial_radius T d hv hρ hv₂ hρ₂ m hδ⟩

end ChaplyginBlowup.Acoustic
