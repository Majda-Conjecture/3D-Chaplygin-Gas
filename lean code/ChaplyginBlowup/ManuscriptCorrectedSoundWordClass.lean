import ChaplyginBlowup.ManuscriptSoundWordClass
import ChaplyginBlowup.NewtonCarlemanReadoutNormalization
import ChaplyginBlowup.ScaledSoundCorrectionFiniteCarleman
import ChaplyginBlowup.ScaledSoundCorrectionPhysicalTimeJets

/-! Read the total Newton graph on the original closed time slab, with
the same exact state and a common class for its first two time rates. -/

noncomputable section

open Set MeasureTheory
open scoped ContDiff ENNReal

namespace ChaplyginBlowup.Acoustic

open TimeSobolev Newton Sobolev

set_option synthInstance.maxHeartbeats 550000 in
set_option maxRecDepth 7000 in
set_option maxHeartbeats 25000000 in
theorem exists_manuscriptCorrectedSoundWordClass {B : ℝ} (hB : 0 ≤ B) :
    ∃ C : ℝ, 0 < C ∧ ∀ {T freq a R G : ℝ} (hT : 0 < T) (hf : 1 ≤ freq),
      0 ≤ a → a ≤ (3:ℝ)/2 → 1 ≤ R → 1 ≤ G → Real.log freq ≤ G → ∀ {b : ℕ}, 4 ≤ b →
      let p := zero_lt_one.trans_le hf
      let I := Icc (0:ℝ) T
      let E : Type := ScaledSoundCorrectionSpace hT.le p b
      let X (m : ℕ) : Type := ScaledSoundCorrectionSpace hT.le p (b+m)
      let P (m : ℕ) : X m →L[ℝ] E :=
        lowerScaledSlabSobolevGraph (E := AcousticFibre) hT.le p 2 (Nat.le_add_right b m)
      let W := scaledSlabSobolevBaseTrace (E := AcousticFibre) hT.le p 2 b
      ∀ (base z : E) (u : I → Space → AcousticFibre), (∀ t, Continuous (u t)) →
      (∀ t : I, (W (base+z) t : Space → AcousticFibre) =ᵐ[volume] fun x => conjugatingWeight a R x • u t x) →
      carlemanOrderNorm G freq P base ≤ ENNReal.ofReal (Real.exp (B*G)) →
      carlemanOrderNorm ((3/2:ℝ)*G) freq P z ≤ 1 →
      ∃ (U : Fin 3 → List Space → Trace T EnergySpace) (ζ : Fin 3 → ℝ → Space → AcousticFibre),
        ContDiff ℝ 2 (fun y : SpaceTime => ζ 0 y.1 y.2) ∧ (∀ i t, Continuous (ζ i t)) ∧
        (∀ (t : I) x, ζ 0 t x = u t x) ∧
        (∀ (i : Fin 2) t x, HasDerivAt (fun s => ζ i.castSucc s x) (ζ i.succ t x) t) ∧
        (∀ i (t : I), (U i [] t : Space → AcousticFibre) =ᵐ[volume] fun x => conjugatingWeight a R x • ζ i t x) ∧
        (∀ i n t, HasSpatialWeakDerivativesTo n (fun l => U i l t)) ∧
        ∃ H K A : ℝ, 1 ≤ H ∧ 1 ≤ K ∧ 0 ≤ A ∧ Real.log H+Real.log K+A ≤ C*G ∧
          ∀ (m : ℕ), let bound := H*K^m*((m.factorial:ℝ)^2)*Real.exp (A*(m:ℝ)^16)
          (∀ i, angularFourierFactor*‖spatialSobolevTraceSize (U i) m‖ ≤ bound) ∧
          ∀ i (w : List (Fin 3)), w.length ≤ m → ∀ (t : I) x,
            conjugatingWeight a R x*‖orderedDerivative (w.map axis) (ζ i t) x‖ ≤ bound := by
  obtain ⟨C,hC,hClass⟩ := exists_manuscriptSoundWordClass_of_carleman hB
  refine ⟨C,hC,?_⟩
  intro T freq a R G hT hf ha ha' hR hG hFreq b hb p I E X P W base z u hu hRep hBase hz
  let r := (3/2:ℝ)*G
  let M := 2*Real.exp (B*G)
  have hP (m : ℕ) : Function.Injective (P m) :=
    lowerScaledSlabSobolevGraph_injective (E := AcousticFibre) hT p 2 (Nat.le_add_right b m)
  have hGr : G ≤ r := by dsimp only [r]; linarith only [hG]
  have hMon := @carlemanOrderNorm_antitone_radius E (inferInstanceAs (NormedAddCommGroup E))
    (inferInstanceAs (NormedSpace ℝ E)) X (fun m => inferInstanceAs (NormedAddCommGroup (X m)))
    (fun m => inferInstanceAs (NormedSpace ℝ (X m))) G r freq p.le hGr P base
  have hAdd := @carlemanOrderNorm_add_le E (inferInstanceAs (NormedAddCommGroup E))
    (inferInstanceAs (NormedSpace ℝ E)) X (fun m => inferInstanceAs (NormedAddCommGroup (X m)))
    (fun m => inferInstanceAs (NormedSpace ℝ (X m))) freq r p P hP base z
  have hExp : 1 ≤ Real.exp (B*G) := Real.one_le_exp (by positivity)
  have hCosts : carlemanOrderNorm r freq P (base+z) ≤ ENNReal.ofReal M := by
    calc
      _ ≤ ENNReal.ofReal (Real.exp (B*G))+1 := hAdd.trans (add_le_add (hMon.trans hBase) hz)
      _ ≤ ENNReal.ofReal (Real.exp (B*G))+ENNReal.ofReal (Real.exp (B*G)) := by
        exact add_le_add le_rfl (by simpa only [ENNReal.ofReal_one] using ENNReal.ofReal_le_ofReal hExp)
      _ = _ := by rw [← ENNReal.ofReal_add (Real.exp_nonneg _) (Real.exp_nonneg _)]; simp only [M,two_mul]
  have hFinite := ne_top_of_le_ne_top ENNReal.ofReal_ne_top hCosts
  obtain ⟨U,hU₀,hU,hUt⟩ := exists_allOrderTimeLayers_of_finiteCorrectionCarlemanNorm hT p b (base+z) hFinite
  obtain ⟨ζ,hζJoint,hζ,hTime,hζRep⟩ := exists_physicalTimeJets_of_weightedCorrectionLayers hT ha ha' hR U hU hUt
  have hSame (t : I) : ζ 0 t = u t := by
    have hTrace := hζRep 0 t
    rw [hU₀] at hTrace
    have hEq : ζ 0 t =ᵐ[volume] u t := (hTrace.symm.trans (hRep t)).mono fun x hx => by
      have read := congrArg (fun y : AcousticFibre => (conjugatingWeight a R x)⁻¹ • y) hx
      simpa only [smul_smul,inv_mul_cancel₀ (conjugatingWeight_pos a R x).ne',one_smul] using read
    exact Measure.eq_of_ae_eq hEq (hζ 0 t) (hu t)
  have hM : 0 ≤ M := by dsimp only [M]; positivity
  have hClass' := @hClass T freq a R G M hT hf ha ha' hR hG hFreq hM le_rfl b hb
    (base+z) hCosts U hU hUt hU₀ (fun i t => ζ i t) (fun i t => hζ i t) hζRep
  exact ⟨U,ζ,hζJoint,hζ,fun t x => congrFun (hSame t) x,hTime,hζRep,hU,hClass'⟩

end ChaplyginBlowup.Acoustic
