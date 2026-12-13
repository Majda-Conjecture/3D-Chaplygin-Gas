import ChaplyginBlowup.SoundProfileMeanClosedRegularity
import ChaplyginBlowup.ProfileMixedJetBudget
import Mathlib.Analysis.Calculus.IteratedDeriv.Lemmas

/-! The actual conjugated mean coefficients have no additional time
derivatives of the spatial weight. The lower row retains the original
one spatial derivative and the logarithmic weight term. -/

noncomputable section

open Set ContinuousLinearMap
open scoped ContDiff

namespace ChaplyginBlowup.Acoustic

open Ray

set_option backward.isDefEq.respectTransparency false in
set_option maxHeartbeats 17200000 in
theorem weightedProfileMeanCoefficient_timeSlice_eq {T : ℝ} (hT : 0 < T)
    (a R : ℝ) (Z : SpaceTime → AcousticFibre)
    (hZ : ContDiffOn ℝ ∞ Z (Icc 0 T ×ˢ (univ : Set Space))) (j : ℕ) (t : Icc (0:ℝ) T) (x : Space) :
    let Zj := profileSlabTimeSlice T Z j t
    (∀ i : Fin 3, profileSlabTimeSlice T (weightedProfileMeanCoefficient a R Z (some i)) j t x =
      soundPrincipal (axis i) (Zj x)) ∧
    profileSlabTimeSlice T (weightedProfileMeanCoefficient a R Z none) j t x =
      ∑ i : Fin 3, ((soundPrincipal (axis i)).flip (directional (axis i) Zj x)-
        (conjugatingLogGradient a R x i) • soundPrincipal (axis i) (Zj x)) := by
  intro Zj
  let I := Icc (0:ℝ) T
  let S := I ×ˢ (univ : Set Space)
  let P (i : Fin 3) := soundPrincipal (axis i)
  let D (z : SpaceTime) := fderiv ℝ (fun y => Z (z.1,y)) z.2
  have hmap {E F : Type} [NormedAddCommGroup E] [NormedSpace ℝ E]
      [NormedAddCommGroup F] [NormedSpace ℝ F] (L : E →L[ℝ] F) {z : SpaceTime → E}
      (hz : ContDiffOn ℝ ∞ z S) :
      profileSlabTimeSlice T (L ∘ z) j t x = L (profileSlabTimeSlice T z j t x) :=
    congrArg (fun f : Space → F => f x) (profileSlabTimeSlice_map (D := Space) (E := E) (F := F) hT L hz j t)
  have hP (i : Fin 3) : profileSlabTimeSlice T (P i ∘ Z) j t x = P i (Zj x) := hmap (P i) hZ
  have hD := profile_timeJet_spatialSliceDerivative hT isOpen_univ hZ j
  have hDx : profileSlabTimeSlice T D j t x = fderiv ℝ Zj x :=
    hD.2 (show ((t:ℝ),x) ∈ S from ⟨t.property,mem_univ x⟩)
  let L (i : Fin 3) : (Space →L[ℝ] AcousticFibre) →L[ℝ] AcousticFibre →L[ℝ] AcousticFibre :=
    (P i).flip.comp (ContinuousLinearMap.apply ℝ AcousticFibre (axis i))
  have hL (i : Fin 3) : profileSlabTimeSlice T (L i ∘ D) j t x =
      (P i).flip (directional (axis i) Zj x) := by
    rw [hmap (L i) hD.1,hDx]
    rfl
  refine ⟨hP,?_⟩
  let η (i : Fin 3) := conjugatingLogGradient a R x i
  let A₀ (i : Fin 3) (s : ℝ) := L i (D (s,x))
  let A₁ (i : Fin 3) (s : ℝ) := P i (Z (s,x))
  let A (i : Fin 3) (s : ℝ) := A₀ i s-η i • A₁ i s
  have hφ : ContDiff ℝ ∞ (fun s : ℝ => (s,x)) := contDiff_id.prodMk contDiff_const
  have hDom : MapsTo (fun s : ℝ => (s,x)) I S := fun _ hs => ⟨hs,mem_univ x⟩
  have hA₀ (i : Fin 3) : ContDiffOn ℝ ∞ (A₀ i) I := (L i).contDiff.comp_contDiffOn
    (hD.1.comp hφ.contDiffOn hDom)
  have hA₁ (i : Fin 3) : ContDiffOn ℝ ∞ (A₁ i) I := (P i).contDiff.comp_contDiffOn
    (hZ.comp hφ.contDiffOn hDom)
  have hA (i : Fin 3) : ContDiffOn ℝ ∞ (A i) I := (hA₀ i).sub ((hA₁ i).const_smul _)
  have hOrder : (j:ℕ∞ω) ≤ ∞ := ENat.natCast_le_of_coe_top_le_withTop le_rfl j
  change iteratedDerivWithin j (fun s => ∑ i : Fin 3, A i s) I t = _
  rw [iteratedDerivWithin_fun_sum (I := (Finset.univ : Finset (Fin 3))) (f := A) t.property
    (uniqueDiffOn_Icc hT) (fun i _ => ((hA i).of_le hOrder) t t.property)]
  apply Finset.sum_congr rfl
  intro i _
  have hSplit : iteratedDerivWithin j (A i) I t = iteratedDerivWithin j (A₀ i) I t-
      η i • iteratedDerivWithin j (A₁ i) I t := by
    change iteratedDerivWithin j (A₀ i - η i • A₁ i) I t = _
    have hS : ContDiffWithinAt ℝ j (η i • A₁ i) I t := (((hA₁ i).const_smul (η i)).of_le hOrder) t t.property
    rw [iteratedDerivWithin_sub (f := A₀ i) (g := η i • A₁ i) t.property (uniqueDiffOn_Icc hT)
      (((hA₀ i).of_le hOrder) t t.property) hS,iteratedDerivWithin_const_smul_field]
  rw [hSplit]
  exact congrArg₂ (· - ·) (hL i) (congrArg (η i • ·) (hP i))

end ChaplyginBlowup.Acoustic
