import ChaplyginBlowup.SoundProfileInductivePointwise
import ChaplyginBlowup.ProfileOrderedFDerivNorm

/-! The full phase-flow estimate uses each actual profile's closed
cylinder derivative, including the one-sided time derivative. -/

noncomputable section

open Set MeasureTheory ContinuousLinearMap
open scoped ContDiff ENNReal

namespace ChaplyginBlowup.Acoustic

open Ray

set_option maxHeartbeats 13500000 in
theorem preparedPacketCylinder_firstOrder_of_measuredWords {T R H : ℝ} (hT : 0 < T)
    (V : SoundProfile) :
    let I := Icc (0:ℝ) T
    let S := I ×ˢ (univ : Set Space)
    let Ω := S ×ˢ (univ : Set ℝ)
    let J (t : I) (j m : ℕ) := profileSlabTimeWordJet transverseLabelAngleAxis 1 (profileSoundFibre V) j t m
    let C := ‖soundFibreEquiv.symm.toContinuousLinearMap‖*H
    ContDiffOn ℝ ∞ V Ω → (∀ z ∈ S, Function.Periodic (fun θ => V (z,θ)) (2*Real.pi)) →
    (∀ (t : I) j m, j+m ≤ 1 → MemLp (J t j m) ∞ (profileCylinderMeasure 0 R) ∧
      lpNorm (J t j m) ∞ (profileCylinderMeasure 0 R) ≤ H) →
    ∀ z ∈ Ω, ‖V z‖ ≤ C ∧ ‖fderivWithin ℝ V Ω z‖ ≤ 5*C := by
  intro I S Ω J C hV hPer hWords z hz
  let L := soundFibreEquiv.symm.toContinuousLinearMap
  let F := profileSoundFibre V
  let Ω' := I ×ˢ (univ : Set (Space × ℝ))
  let e := LinearIsometryEquiv.prodAssoc ℝ ℝ Space ℝ
  let E := e.toLinearIsometry.toContinuousLinearMap
  let t : I := ⟨z.1.1,hz.1.1⟩
  let y : Space × ℝ := (z.1.2,z.2)
  have hF : ContDiffOn ℝ ∞ F Ω' := profileSoundFibre_contDiffOn hV
  have hPerF (s : I) (x : Space) : Function.Periodic (fun θ => F (s,(x,θ))) (2*Real.pi) :=
    fun θ => congrArg soundFibreEquiv (hPer (s,x) ⟨s.property,mem_univ x⟩ θ)
  let g := profileSlabTimeSlice T F 0 t
  have hZero : g = fun u => F (t,u) := by
    funext u
    simp only [g,profileSlabTimeSlice,iteratedDerivWithin_zero]
  have hg := profileSlabTimeSlice_contDiff hT hF 0 t
  have hAll (j m : ℕ) (hjm : j+m ≤ 1) :
      ‖orderedWordJet transverseLabelAngleAxis (profileSlabTimeSlice T F j t) y m‖ ≤ H := by
    have h := norm_profileSlabTimeWordJet_le_of_periodic_lpNorm_top hT F hF hPerF t j m 1
      (hWords t j m hjm).1 (hWords t j m hjm).2 y
    simpa only [profileSlabTimeWordJet,one_smul] using h
  have hVal : ‖F (t,y)‖ ≤ H := by
    have h := hAll 0 0 (by decide)
    simpa [hZero,g,profileSlabTimeSlice,iteratedDerivWithin_zero,orderedWordJet,orderedDerivative,PiLp.norm_eq_of_L2] using h
  have ht : ‖derivWithin (fun s => F (s,y)) I t‖ ≤ H := by
    have h := hAll 1 0 (by decide)
    simpa [profileSlabTimeSlice,iteratedDerivWithin_one,orderedWordJet,orderedDerivative,PiLp.norm_eq_of_L2] using h
  have hx : ‖fderiv ℝ (fun u => F (t,u)) y‖ ≤ 4*H := by
    have h := norm_iteratedFDerivWithin_le_labelAngle_jet isOpen_univ (mem_univ y) g hg.contDiffOn 1
    rw [iteratedFDerivWithin_univ,norm_iteratedFDeriv_one,pow_one,hZero] at h
    exact h.trans (mul_le_mul_of_nonneg_left (by simpa only [hZero,g] using hAll 0 1 (by decide)) (by norm_num))
  have hD : ‖fderivWithin ℝ F Ω' (t,y)‖ ≤ 5*H :=
    (norm_fderivWithin_closedSlab_le_time_add_space hT isOpen_univ (hF.differentiableOn (by simp))
      t y (mem_univ y)).trans ((add_le_add ht hx).trans_eq (by ring))
  have hId : V = L ∘ F ∘ E := by
    funext q
    change V q = soundFibreEquiv.symm (soundFibreEquiv (V q))
    exact (soundFibreEquiv.symm_apply_apply _).symm
  have he : MapsTo E Ω Ω' := fun q hq => ⟨hq.1.1,mem_univ _⟩
  have hΩ : UniqueDiffOn ℝ Ω := ((uniqueDiffOn_Icc hT).prod uniqueDiffOn_univ).prod uniqueDiffOn_univ
  have hNormE : ‖E‖ ≤ 1 := E.opNorm_le_bound zero_le_one fun q => by
    change ‖e q‖ ≤ 1*‖q‖
    rw [e.norm_map,one_mul]
  have hDerF : HasFDerivWithinAt F (fderivWithin ℝ F Ω' (t,y)) Ω' (E z) :=
    (hF.differentiableOn (by simp) _ (he hz)).hasFDerivWithinAt
  have hDer := L.hasFDerivAt.comp_hasFDerivWithinAt z (hDerF.comp z E.hasFDerivAt.hasFDerivWithinAt he)
  constructor
  · have hVeq : V z = L (F (t,y)) := congrFun hId z
    rw [hVeq]
    exact (L.le_opNorm _).trans (mul_le_mul_of_nonneg_left hVal (norm_nonneg _))
  · rw [hId,hDer.fderivWithin (hΩ z hz)]
    calc
      _ ≤ ‖L‖*‖(fderivWithin ℝ F Ω' (t,y)).comp E‖ := opNorm_comp_le _ _
      _ ≤ ‖L‖*‖fderivWithin ℝ F Ω' (t,y)‖ := mul_le_mul_of_nonneg_left
        ((opNorm_comp_le _ _).trans (mul_le_of_le_one_right (norm_nonneg _) hNormE)) (norm_nonneg _)
      _ ≤ ‖L‖*(5*H) := mul_le_mul_of_nonneg_left hD (norm_nonneg _)
      _ = _ := by dsimp only [C,L]; ring

end ChaplyginBlowup.Acoustic
