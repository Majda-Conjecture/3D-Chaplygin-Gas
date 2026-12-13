import ChaplyginBlowup.ClosedLinearSoundSlab
import ChaplyginBlowup.ProfileMixedJetBudget
import ChaplyginBlowup.TransverseTimeLeibniz

/-! The mean equation recovers each time grade from the same source and
spatial first-order operator, keeping the one-sided time convention. -/

noncomputable section

open Set ContinuousLinearMap
open scoped ContDiff
namespace ChaplyginBlowup.Acoustic

open Ray TimeSobolev

abbrev SoundSpatialData := AcousticFibre × (Space →L[ℝ] AcousticFibre)

/-- Value and actual spatial differential of a sound field. -/
def soundSpatialData (u : SpaceTime → AcousticFibre) (z : SpaceTime) : SoundSpatialData :=
  (u z,fderiv ℝ (fun x => u (z.1,x)) z.2)

/-- Assemble one spatial operator out of a lower-order row and the three
first-order rows. This operator is the negative spatial part of `𝓛`. -/
def closedSoundSpatialOperator (A : Option (Fin 3) → SpaceTime → AcousticFibre →L[ℝ] AcousticFibre)
    (z : SpaceTime) : SoundSpatialData →L[ℝ] AcousticFibre :=
  (A none z).comp (fst ℝ AcousticFibre (Space →L[ℝ] AcousticFibre)) +
    ∑ i : Fin 3, (A (some i) z).comp
      ((ContinuousLinearMap.apply ℝ AcousticFibre (axis i)).comp
        (snd ℝ AcousticFibre (Space →L[ℝ] AcousticFibre)))

theorem closedLinearSoundRate_eq_operator (A : Option (Fin 3) → SpaceTime → AcousticFibre →L[ℝ] AcousticFibre)
    (F u : SpaceTime → AcousticFibre) (z : SpaceTime) :
    closedLinearSoundRate A F u z = F z + closedSoundSpatialOperator A z (soundSpatialData u z) := by
  rw [closedLinearSoundRate_eq_rows]
  simp only [closedSoundSpatialOperator,add_apply,comp_apply,sum_apply,soundSpatialData,
    ContinuousLinearMap.apply_apply,spatialSliceWord,orderedDerivative,directional]
  rfl

theorem closedSoundSpatialOperator_contDiffOn {S : Set SpaceTime}
    {A : Option (Fin 3) → SpaceTime → AcousticFibre →L[ℝ] AcousticFibre}
    (hA : ∀ j, ContDiffOn ℝ ∞ (A j) S) : ContDiffOn ℝ ∞ (closedSoundSpatialOperator A) S := by
  unfold closedSoundSpatialOperator
  exact ((hA none).clm_comp contDiffOn_const).add
    (ContDiffOn.sum fun i _ => (hA (some i)).clm_comp contDiffOn_const)

set_option backward.isDefEq.respectTransparency false in
set_option maxHeartbeats 9500000 in
theorem closedLinearSound_timeRecurrence {T : ℝ} (hT : 0 < T)
    (A : Option (Fin 3) → SpaceTime → AcousticFibre →L[ℝ] AcousticFibre) (F u : SpaceTime → AcousticFibre) :
    let I := Icc (0:ℝ) T
    let S := I ×ˢ (univ : Set Space)
    (∀ j, ContDiffOn ℝ ∞ (A j) S) → ContDiffOn ℝ ∞ F S → ContDiffOn ℝ ∞ u S →
    (∀ (t : I) x, HasDerivWithinAt (fun s => u (s,x)) (closedLinearSoundRate A F u (t,x)) I (t:ℝ)) →
    ∀ n (t : I) x, profileSlabTimeSlice T u (n+1) t x = profileSlabTimeSlice T F n t x +
      ∑ j ∈ Finset.range (n+1), n.choose j • (profileSlabTimeSlice T (closedSoundSpatialOperator A) j t x)
        (profileSlabTimeSlice T u (n-j) t x,fderiv ℝ (profileSlabTimeSlice T u (n-j) t) x) := by
  intro I S hA hF hu hRate n t x
  let B := closedSoundSpatialOperator A
  let J := soundSpatialData u
  have hB : ContDiffOn ℝ ∞ B S := closedSoundSpatialOperator_contDiffOn hA
  have hJs := Ray.profile_timeJet_spatialSliceDerivative hT isOpen_univ hu
  have hJ : ContDiffOn ℝ ∞ J S := hu.prodMk (hJs 0).1
  have hJEq (k : ℕ) : profileSlabTimeSlice T J k t x =
      (profileSlabTimeSlice T u k t x,fderiv ℝ (profileSlabTimeSlice T u k t) x) := by
    have h1 := congrFun (profileSlabTimeSlice_map hT (fst ℝ AcousticFibre (Space →L[ℝ] AcousticFibre)) hJ k t) x
    have h2 := congrFun (profileSlabTimeSlice_map hT (snd ℝ AcousticFibre (Space →L[ℝ] AcousticFibre)) hJ k t) x
    have hD := (hJs k).2 (show ((t:ℝ),x) ∈ S from ⟨t.property,mem_univ _⟩)
    apply Prod.ext
    · exact h1.symm
    · exact h2.symm.trans hD
  let path (r : ℝ) : SpaceTime := (r,x)
  have hc : ContDiff ℝ ∞ path := contDiff_id.prodMk contDiff_const
  have hPath : MapsTo path I S := fun _ hr => ⟨hr,mem_univ _⟩
  have hBs : ContDiffOn ℝ ∞ (fun r => B (r,x)) I := hB.comp hc.contDiffOn hPath
  have hJF : ContDiffOn ℝ ∞ (fun r => J (r,x)) I := hJ.comp hc.contDiffOn hPath
  have hFs : ContDiffOn ℝ ∞ (fun r => F (r,x)) I := hF.comp hc.contDiffOn hPath
  have hProd := hBs.clm_apply hJF
  have hDiff : EqOn (derivWithin (fun r => u (r,x)) I)
      ((fun r => F (r,x))+(fun r => B (r,x) (J (r,x)))) I := by
    intro r hr
    exact ((hRate ⟨r,hr⟩ x).derivWithin (uniqueDiffOn_Icc hT r hr)).trans (closedLinearSoundRate_eq_operator A F u (r,x))
  have hApply := iteratedDerivWithin_clm_apply_eq_sum (uniqueDiffOn_Icc hT) hBs hJF n t.property
  change iteratedDerivWithin (n+1) (fun r => u (r,x)) I t = _
  rw [iteratedDerivWithin_succ',iteratedDerivWithin_congr hDiff t.property,
    iteratedDerivWithin_add t.property (uniqueDiffOn_Icc hT) (contDiffOn_infty.mp hFs n t t.property)
      (contDiffOn_infty.mp hProd n t t.property),hApply]
  congr 1
  apply Finset.sum_congr rfl
  intro j _
  change n.choose j • (profileSlabTimeSlice T B j t x) (profileSlabTimeSlice T J (n-j) t x) = _
  rw [hJEq]

end ChaplyginBlowup.Acoustic
