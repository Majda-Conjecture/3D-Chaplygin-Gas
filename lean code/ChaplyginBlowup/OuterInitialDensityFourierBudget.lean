import ChaplyginBlowup.OuterInitialFourierBudget
import ChaplyginBlowup.SoundReciprocalPerturbationTrace

/-! The initial Fourier budget of velocity and density from the original
integer-order velocity and sound-speed budget of the reference stages. -/

noncomputable section
open Set Filter MeasureTheory Finset
open scoped Topology ContDiff
namespace ChaplyginBlowup.Acoustic
open TimeSobolev

/-- At one physical time the tame reciprocal estimate changes the sound
speed into the density at the same integer order. The coefficient depends
only on the order, with the sound between one half and two. -/
theorem exists_initial_fourier_of_velocity_sound_budget (m : ℕ) (hm : 0 < m)
    (v : Space → Space) (c : Space → ℝ) (hc : ContDiff ℝ ∞ c)
    (hRange : ∀ x, c x ∈ Icc (2:ℝ)⁻¹ 2)
    (V : List Space → HilbertSpatialL2 Space) (C : List Space → HilbertSpatialL2 ℝ)
    (hV : HasSpatialWeakDerivativesTo m V) (hC : ∀ n, HasSpatialWeakDerivativesTo n C)
    (hV₀ : (V [] : Space → Space) =ᵐ[volume] v)
    (hC₀ : (C [] : Space → ℝ) =ᵐ[volume] fun x => c x-1) :
    let V' (w : List Space) : Trace 1 (HilbertSpatialL2 Space) := ContinuousMap.const _ (V w)
    let C' (w : List Space) : Trace 1 (HilbertSpatialL2 ℝ) := ContinuousMap.const _ (C w)
    ∃ (U G : Fin 3 → Sobolev.SpatialL2) (p g : Sobolev.SpatialL2),
      (∀ i, (U i : Space → ℂ) =ᵐ[volume] fun x => ((v x i : ℝ) : ℂ)) ∧
      (∀ i, Sobolev.IsWeightedTransform m (U i) (G i)) ∧
      ((p : Space → ℂ) =ᵐ[volume] fun x => (((c x)⁻¹-1 : ℝ) : ℂ)) ∧
      Sobolev.IsWeightedTransform m p g ∧
      Real.sqrt (∑ i, ‖G i‖^2)+‖g‖ ≤ ‖spatialSobolevTraceSize V' m‖+
        (2:ℝ)^m*(2^(4*(m+1))*Real.exp (8*((m:ℝ)+1)^3))*((3:ℝ)^m*‖spatialSobolevTraceSize C' m‖) := by
  intro V' C'
  let t := leftEndpoint (T := (1:ℝ)) zero_le_one
  let A (i : Fin 3) := Complex.ofRealCLM.comp (EuclideanSpace.proj i : Space →L[ℝ] ℝ)
  let U (i : Fin 3) := (A i).compLpL 2 (volume : Measure Space) (V [])
  obtain ⟨G,hG,hSum⟩ := exists_spatialSobolevTraceSize_fourier m V' (fun _ => hV)
  obtain ⟨W,hW,hW₀,hCap⟩ := exists_reciprocalSoundPerturbation_sobolevTrace zero_le_one
    (le_refl (2:ℝ)) (fun _ => c) C' (fun _ => hc) (fun _ => hRange)
    (fun n _ => hC n) (fun _ => hC₀)
  obtain ⟨g,hg,hgSize⟩ := exists_scalarFourier_of_spatial_trace m W t (hW m t)
  let p := Complex.ofRealCLM.compLpL 2 (volume : Measure Space) (W [] t)
  refine ⟨U,fun i => G i t,p,g,?_,fun i => hG i t,?_,hg,?_⟩
  · intro i
    filter_upwards [(A i).coeFn_compLpL (p := 2) (μ := (volume : Measure Space)) (V []),hV₀] with x hA hVx
    change (A i).compLpL 2 (volume : Measure Space) (V []) x = _
    rw [hA,hVx]
    rfl
  · filter_upwards [Complex.ofRealCLM.coeFn_compLpL (p := 2) (μ := (volume : Measure Space)) (W [] t),hW₀ t] with x hx hr
    change Complex.ofRealCLM.compLpL 2 (volume : Measure Space) (W [] t) x = _
    rw [hx,hr]
    rfl
  · rw [← hSum t,← hgSize]
    exact add_le_add ((Real.le_norm_self _).trans ((spatialSobolevTraceSize V' m).norm_coe_le_norm t))
      (((Real.le_norm_self _).trans ((spatialSobolevTraceSize W m).norm_coe_le_norm t)).trans (hCap m hm))

end ChaplyginBlowup.Acoustic
