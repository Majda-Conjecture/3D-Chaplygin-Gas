import ChaplyginBlowup.PositiveCoefficientPowers
import ChaplyginBlowup.SoundReciprocalCompositionBounds
import ChaplyginBlowup.SpatialCoefficientTraceAlgebra
import ChaplyginBlowup.SpatialMultiplierTraceProduct
import ChaplyginBlowup.PhysicalVectorSobolevTraceNorm
import ChaplyginBlowup.SoundConservativeSpatialTraceRate

/-! The reciprocal sound-speed perturbation of the actual background
has a continuous all-order trace and a tame bound linear in the high input. -/

noncomputable section

open Set Filter MeasureTheory ContinuousLinearMap
open scoped ContDiff Topology
namespace ChaplyginBlowup.Acoustic

open Sobolev TimeSobolev

set_option maxHeartbeats 30000000 in
theorem exists_reciprocalSoundPerturbation_sobolevTrace
    {T P : ℝ} (hT : 0 ≤ T) (hP : 2 ≤ P)
    (c : Icc (0:ℝ) T → Space → ℝ) (U : List Space → Trace T (HilbertSpatialL2 ℝ))
    (hc : ∀ t, ContDiff ℝ ∞ (c t))
    (hcRange : ∀ t x, c t x ∈ Icc P⁻¹ P)
    (hU : ∀ m t, HasSpatialWeakDerivativesTo m (fun w => U w t))
    (hU₀ : ∀ t, (U [] t : Space → ℝ) =ᵐ[volume] fun x => c t x-1) :
    ∃ W : List Space → Trace T (HilbertSpatialL2 ℝ),
      (∀ m t, HasSpatialWeakDerivativesTo m (fun w => W w t)) ∧
      (∀ t, (W [] t : Space → ℝ) =ᵐ[volume] fun x => (c t x)⁻¹-1) ∧
      ∀ m > 0, ‖spatialSobolevTraceSize W m‖ ≤
        (2:ℝ)^m*(P^(4*(m+1))*Real.exp (8*((m:ℝ)+1)^3))*((3:ℝ)^m*‖spatialSobolevTraceSize U m‖) := by
  let I := Icc (0:ℝ) T
  let z (t : I) (x : Space) := c t x-1
  let r (t : I) (x : Space) := (c t x)⁻¹
  let L := ((ContinuousLinearMap.id ℝ ℝ).smulRight (ContinuousLinearMap.id ℝ ℝ))
  let A (t : I) (x : Space) := (-L) (r t x)
  have hPpos : 0 < P := by linarith only [hP]
  have hMin (t : I) (x : Space) : 0 < c t x := (inv_pos.mpr hPpos).trans_le (hcRange t x).1
  have hz (t : I) : ContDiff ℝ ∞ (z t) := (hc t).sub contDiff_const
  have hr (t : I) : ContDiff ℝ ∞ (r t) := (hc t).inv (fun x => (hMin t x).ne')
  have hA (t : I) : ContDiff ℝ ∞ (A t) := (-L).contDiff.comp (hr t)
  have hcW (n : ℕ) : HasContinuousBoundedSpatialDerivativesTo n c := by
    have hZ := hasContinuousBoundedSpatialDerivativesTo_of_sobolevTrace (Nat.le_refl (n+2))
      U z hz (hU (n+2)) hU₀
    have he : c = fun t x => z t x+1 := by funext t x; simp [z]
    rw [he]
    exact hZ.add (HasContinuousBoundedSpatialDerivativesTo.const 1) hz (fun _ => contDiff_const)
  have hAW (n : ℕ) : HasContinuousBoundedSpatialDerivativesTo n A :=
    ((hcW n).inv (inv_pos.mpr hPpos) hc (fun t x => (hcRange t x).1)).map (-L) hr
  obtain ⟨W,hW₀,hW⟩ := exists_spatialMultiplierTraceProduct_of_boundedWords hT A hA hAW U hU
  have hWfun (t : I) : (W [] t : Space → ℝ) =ᵐ[volume] fun x => r t x-1 := by
    filter_upwards [hW₀ t,hU₀ t] with x hwx hu
    change W [] t x = (c t x)⁻¹-1
    rw [hwx,hu]
    change -((c t x)⁻¹*(c t x-1)) = _
    have hOne : 1+(c t x-1) = c t x := by ring
    have h := reciprocalSoundPerturbation_eq_mul (c t x-1) (by rw [hOne]; exact (hMin t x).ne')
    rw [hOne] at h
    exact h.symm
  refine ⟨W,hW,hWfun,?_⟩
  intro m hm
  let B := ‖spatialSobolevTraceSize U m‖
  let C := P^(4*(m+1))*Real.exp (8*((m:ℝ)+1)^3)
  let f (ε : ℝ) := (2:ℝ)^m*(C*((3:ℝ)^m*(B+ε)))
  have hf : Continuous f := by unfold f; fun_prop
  have hlim : Tendsto f (𝓝[Ioi (0:ℝ)] 0) (𝓝 (f 0)) :=
    hf.continuousAt.tendsto.mono_left nhdsWithin_le_nhds
  have hEvent : ∀ᶠ ε : ℝ in 𝓝[Ioi (0:ℝ)] 0, ‖spatialSobolevTraceSize W m‖ ≤ f ε := by
    filter_upwards [self_mem_nhdsWithin] with ε hε
    have hεp : 0 < ε := hε
    have hN : 0 < B+ε := add_pos_of_nonneg_of_pos (norm_nonneg _) hεp
    have hCap : 0 ≤ C*((3:ℝ)^m*(B+ε)) := by
      exact mul_nonneg (by positivity) (mul_nonneg (by positivity) hN.le)
    apply spatialSobolevTraceSize_le_of_wordBounds m W hCap
    intro k hk w
    apply (ContinuousMap.norm_le _ hCap).mpr
    intro t
    let J := List.ofFn w
    have hJ : J.length ≤ m := by simpa only [J,List.length_ofFn] using hk
    have hUword (L : List (Fin 3)) (hL : L.length ≤ m) :
        let D := orderedDerivative (L.map axis) (z t)
        MemLp D 2 (volume : Measure Space) ∧ lpNorm D 2 volume ≤ B+ε := by
      intro D
      have hLen : (L.map axis).length ≤ m := by simpa only [List.length_map] using hL
      have hRep := (hU m t).ae_eq_orderedDerivative_of_smoothBase (hz t) (hU₀ t) (L.map axis) hLen
      have hMem : MemLp D 2 (volume : Measure Space) := (Lp.memLp (U (L.map axis) t)).ae_eq hRep
      have hNorm : lpNorm D 2 volume = ‖U (L.map axis) t‖ := by
        symm
        rw [Lp.norm_def,eLpNorm_congr_ae hRep,toReal_eLpNorm hMem.1]
      rw [hNorm]
      refine ⟨hMem,(((U (L.map axis)).norm_coe_le_norm t).trans ?_).trans (le_add_of_nonneg_right hεp.le)⟩
      simpa only [List.ofFn_get] using norm_coordinate_traceWord_le_sobolevTraceSize U hL L.get
    have hOut := lpNorm_positivePower_coordinates_of_wordBound (p := -1) (by norm_num) hP (hc t)
      (hcRange t) hm hN hUword J hJ
    have hPow (x : Space) : (c t x)^(-1:ℝ)-1 = r t x-1 := by simp only [Real.rpow_neg_one,r]
    have hPowFun : (fun x => (c t x)^(-1:ℝ)-1) = fun x => r t x-1 := funext hPow
    simp only [hPowFun] at hOut
    have hLen : (J.map axis).length ≤ m := by simpa only [List.length_map] using hJ
    have hwRep := (hW m t).ae_eq_orderedDerivative_of_smoothBase ((hr t).sub contDiff_const)
      (hWfun t) (J.map axis) hLen
    change ‖W (J.map axis) t‖ ≤ _
    rw [Lp.norm_def,eLpNorm_congr_ae hwRep,toReal_eLpNorm hOut.1.1]
    exact hOut.2
  simpa only [f,C,B,add_zero,mul_assoc] using le_of_tendsto_of_tendsto tendsto_const_nhds hlim hEvent

end ChaplyginBlowup.Acoustic
