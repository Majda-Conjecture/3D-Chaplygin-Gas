import ChaplyginBlowup.NewtonPhysicalSoundTensorClass
import ChaplyginBlowup.ScaledSoundNewtonAllOrderPhysicalBudget
import ChaplyginBlowup.ScaledSoundCorrectionFiniteCarleman
import ChaplyginBlowup.ScaledSoundCorrectionPhysicalTimeJets
import ChaplyginBlowup.NewtonCarlemanReadoutNormalization

/-! Recover every derivative of the actual sound state from its common
Newton norm, keeping both closed-time jets on the same slices. -/

noncomputable section

open Set Filter MeasureTheory
open scoped ContDiff ENNReal BoundedContinuousFunction
namespace ChaplyginBlowup.Acoustic
open TimeSobolev Sobolev Newton

set_option synthInstance.maxHeartbeats 450000 in
set_option maxHeartbeats 32000000 in
theorem exists_weightedPhysicalSoundTimeClass_of_carlemanOrderNorm {B : ℝ} (hB : 0 ≤ B) :
    ∃ C : ℝ, 0 < C ∧ ∀ {T freq G M a R : ℝ}
      (hT : 0 < T) (hf : 1 ≤ freq), 1 ≤ G → Real.log freq ≤ G → 0 ≤ M → M ≤ 2*Real.exp (B*G) →
      0 ≤ a → a ≤ (3:ℝ)/2 → 1 ≤ R → ∀ {b : ℕ}, 4 ≤ b →
      let p := zero_lt_one.trans_le hf
      let E := ScaledSoundCorrectionSpace hT.le p b
      let P (m : ℕ) : ScaledSoundCorrectionSpace hT.le p (b+m) →L[ℝ] E :=
        lowerScaledSlabSobolevGraph (E := AcousticFibre) hT.le p 2 (Nat.le_add_right b m)
      let W := scaledSlabSobolevBaseTrace (E := AcousticFibre) hT.le p 2 b
      ∀ (u : E) (z : Icc (0:ℝ) T → Space → AcousticFibre),
      carlemanOrderNorm ((3/2:ℝ)*G) freq P u ≤ ENNReal.ofReal M →
      (∀ t, Continuous (z t)) →
      (∀ t, (W u t : Space → AcousticFibre) =ᵐ[volume] fun x => conjugatingWeight a R x • z t x) →
      ∃ (ζ : Fin 3 → ℝ → Space → AcousticFibre) (H K J : ℝ),
        ContDiff ℝ 2 (fun y : SpaceTime => ζ 0 y.1 y.2) ∧
        (∀ (t : Icc (0:ℝ) T) x, ζ 0 t x = z t x) ∧
        (∀ (i : Fin 2) t x, HasDerivAt (fun s => ζ i.castSucc s x) (ζ i.succ t x) t) ∧
        1 ≤ H ∧ 1 ≤ K ∧ 0 ≤ J ∧ Real.log H+Real.log K+J ≤ C*G ∧
        ∀ i m (t : Icc (0:ℝ) T),
        let μ := densityMeasure fun x => (conjugatingWeight a R x)^2
        let F := iteratedFDeriv ℝ m (ζ i t)
        let L := H*K^m*((m.factorial:ℝ)^2)*Real.exp (J*(m:ℝ)^16)
        MemLp F 2 μ ∧ lpNorm F 2 μ ≤ L ∧ ∀ x, conjugatingWeight a R x*‖F x‖ ≤ L := by
  let d := exists_weightedSoundTimeJetBounds_of_carlemanOrderNorm
  let D := d.choose
  have hd := d.choose_spec
  rcases hd with ⟨hD,hOrders⟩
  let data := exists_physicalSoundTensorClass_of_Newton_order_bounds hD hB
  let C := data.choose
  have hd := data.choose_spec
  rcases hd with ⟨hC,hClass⟩
  refine Exists.intro C (And.intro hC ?_)
  intro T freq G M a R hT hf hG hLog hM hMG ha hUpper hR b hb p E P W u z hNorm hz hRep
  have hFinite := ne_top_of_le_ne_top ENNReal.ofReal_ne_top hNorm
  have hArrays := exists_allOrderTimeLayers_of_finiteCorrectionCarlemanNorm (radius := (3/2:ℝ)*G)
    hT p b u hFinite
  rcases hArrays with ⟨U,hU₀,hU,hUt⟩
  have hRead := exists_physicalTimeJets_of_weightedCorrectionLayers hT ha hUpper hR U hU hUt
  rcases hRead with ⟨ζ,hζ,hζC,hTime,hζRep⟩
  let Z (i : Fin 3) (t : Icc (0:ℝ) T) := ζ i t
  have hZS (i : Fin 3) (t : Icc (0:ℝ) T) : ContDiff ℝ ∞ (Z i t) := by
    let χ := conjugatingWeight a R
    let F (x : Space) := χ x • Z i t x
    have hχ := conjugatingWeight_contDiff a R
    have hF : Continuous F := hχ.continuous.smul (hζC i t)
    obtain ⟨V,hV,hVsm⟩ := exists_allSpatial_boundedSobolevTimeRepresentatives (U i) (hU i)
    have hEq : F = (V [] t : Space → AcousticFibre) :=
      Measure.eq_of_ae_eq ((hζRep i t).symm.trans (hV [] t)) hF (V [] t).continuous
    have hFS : ContDiff ℝ ∞ F := hEq ▸ hVsm [] t
    have hZ : Z i t = fun x => (χ x)⁻¹ • F x := by
      funext x
      change Z i t x = (χ x)⁻¹ • (χ x • Z i t x)
      rw [smul_smul,inv_mul_cancel₀ (conjugatingWeight_pos a R x).ne',one_smul]
    exact hZ ▸ ((hχ.inv fun x => (conjugatingWeight_pos a R x).ne').smul hFS)
  have hSame (t : Icc (0:ℝ) T) x : ζ 0 t x = z t x := by
    have h := hζRep 0 t
    rw [hU₀] at h
    have hAe : ζ 0 t =ᵐ[volume] z t := by
      filter_upwards [h.symm.trans (hRep t)] with y hy
      have hE := congrArg (fun v : AcousticFibre => (conjugatingWeight a R y)⁻¹ • v) hy
      simpa only [smul_smul,inv_mul_cancel₀ (conjugatingWeight_pos a R y).ne',one_smul] using hE
    exact congrFun (Measure.eq_of_ae_eq hAe (hζC 0 t) (hz t)) x
  have hBudget := @hOrders T freq a R ((3/2:ℝ)*G) M hT hf ha hUpper hR hM b hb u hNorm U hU hUt
    hU₀ Z (fun i t => hζC i t) hζRep
  have hBound := @hClass T freq G M a R hf hG hLog hM hMG ha hUpper hR U Z hU hZS hζRep
    (fun i m => (hBudget m).1 i) (fun i m => (hBudget m).2 i)
  rcases hBound with ⟨H,K,J,hH,hK,hJ,hCost,hJets⟩
  exact ⟨ζ,H,K,J,hζ,hSame,hTime,hH,hK,hJ,hCost,hJets⟩

set_option synthInstance.maxHeartbeats 450000 in
set_option maxHeartbeats 14000000 in
theorem scaledSoundNewtonTotalGauge_le {T freq G B : ℝ} (hT : 0 < T) (hf : 0 < freq)
    (hG : 1 ≤ G) (hB : 0 ≤ B) (b : ℕ) (base z : ScaledSoundCorrectionSpace hT.le hf b) :
    let E := ScaledSoundCorrectionSpace hT.le hf b
    let P (m : ℕ) : ScaledSoundCorrectionSpace hT.le hf (b+m) →L[ℝ] E :=
      lowerScaledSlabSobolevGraph (E := AcousticFibre) hT.le hf 2 (Nat.le_add_right b m)
    carlemanOrderNorm G freq P base ≤ ENNReal.ofReal (Real.exp (B*G)) →
    carlemanOrderNorm ((3/2:ℝ)*G) freq P z ≤ 1 →
    carlemanOrderNorm ((3/2:ℝ)*G) freq P (base+z) ≤ ENNReal.ofReal (2*Real.exp (B*G)) := by
  intro E P hBase hz
  let H (m : ℕ) : Type := ScaledSoundCorrectionSpace hT.le hf (b+m)
  let A := (3/2:ℝ)*G
  have hGA : G ≤ A := by dsimp only [A]; linarith only [hG]
  have hP (m : ℕ) : Function.Injective (P m) :=
    lowerScaledSlabSobolevGraph_injective (E := AcousticFibre) hT hf 2 (Nat.le_add_right b m)
  have hMono := @carlemanOrderNorm_antitone_radius E (inferInstanceAs (NormedAddCommGroup E))
    (inferInstanceAs (NormedSpace ℝ E)) H (fun m => inferInstanceAs (NormedAddCommGroup (H m)))
    (fun m => inferInstanceAs (NormedSpace ℝ (H m))) G A freq hf.le hGA P base
  have hAdd := @carlemanOrderNorm_add_le E (inferInstanceAs (NormedAddCommGroup E))
    (inferInstanceAs (NormedSpace ℝ E)) H (fun m => inferInstanceAs (NormedAddCommGroup (H m)))
    (fun m => inferInstanceAs (NormedSpace ℝ (H m))) freq A hf P hP base z
  refine hAdd.trans ((add_le_add (hMono.trans hBase) hz).trans ?_)
  rw [← ENNReal.ofReal_one,← ENNReal.ofReal_add (Real.exp_nonneg _) (by norm_num : (0:ℝ) ≤ 1)]
  apply ENNReal.ofReal_le_ofReal
  have he := Real.one_le_exp (mul_nonneg hB (zero_le_one.trans hG))
  linarith only [he]

end ChaplyginBlowup.Acoustic
