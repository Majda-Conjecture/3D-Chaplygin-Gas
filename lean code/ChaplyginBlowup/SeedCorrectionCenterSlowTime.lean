import ChaplyginBlowup.ClosedSlabSpatialJacobianTime
import ChaplyginBlowup.SpatialWeakOrderedProduct
import ChaplyginBlowup.SoundWeightedQuadratic
import ChaplyginBlowup.ConjugatingWeight

/-! The correction term in the physical centre gradient, in the slow time
variable of the supplement (5736–5746). Only first spatial words of the two
physical correction layers enter the estimate. -/
noncomputable section

open Set ContinuousLinearMap
open scoped ContDiff

namespace ChaplyginBlowup.Seed
open Acoustic

/-- A weighted single-letter bound on the acoustic fibre controls the operator
norm of the spatial derivative of its physical velocity at the origin. -/
private theorem projected_center_norm {a R B : ℝ} {f : Space → AcousticFibre}
    (hf : DifferentiableAt ℝ f 0)
    (bound : ∀ i : Fin 3, conjugatingWeight a R 0 * ‖orderedDerivative [axis i] f 0‖ ≤ B) :
    ‖fderiv ℝ (fun x => (f x).snd) 0‖ ≤ 3*B := by
  let Q := WithLp.sndL 2 ℝ ℝ Space
  have hj : fderiv ℝ (fun x => (f x).snd) 0 = Q.comp (fderiv ℝ f 0) :=
    (Q.hasFDerivAt.comp 0 hf.hasFDerivAt).fderiv
  rw [hj]
  apply (opNorm_le_sum_axis _).trans
  calc
    _ ≤ ∑ _i : Fin 3, B := Finset.sum_le_sum fun i _ => by
      have h : ‖fderiv ℝ f 0 (axis i)‖ ≤ B := by
        simpa only [conjugatingWeight,norm_zero,zero_pow (by decide : 2 ≠ 0),zero_div,
          add_zero,Real.one_rpow,one_mul,orderedDerivative,directional] using bound i
      exact (WithLp.norm_snd_le (p := 2) (α := ℝ) (β := Space) (fderiv ℝ f 0 (axis i))).trans h
    _ = _ := by simp

set_option backward.isDefEq.respectTransparency false in
/-- The correction is supplied as the physical difference on the closed slab.
The right endpoint and the initial endpoint have the same slow-time bounds. -/
theorem correction_center_slow_time {T μ a R B : ℝ} (hT : 0 < T) (hμ : 0 < μ)
    (δ : SpaceTime → AcousticFibre) (ζ : Fin 3 → ℝ → Space → AcousticFibre) :
    let I := Icc (0:ℝ) T
    let S := I ×ˢ (univ : Set Space)
    let slow := Icc (0:ℝ) (μ*T)
    let C (s : ℝ) := μ⁻¹ • fderiv ℝ (fun x => (δ (s/μ,x)).snd) 0
    let C₁ (s : ℝ) := (μ⁻¹)^2 • fderiv ℝ (fun x => (ζ 1 (s/μ) x).snd) 0
    ContDiffOn ℝ ∞ δ S →
    (∀ t ∈ I, ∀ x, δ (t,x) = ζ 0 t x) →
    (∀ t x, HasDerivAt (fun t' => ζ 0 t' x) (ζ 1 t x) t) →
    (∀ (i : Fin 2) (j : Fin 3) t, t ∈ I → conjugatingWeight a R 0 *
      ‖orderedDerivative [axis j] (ζ i.castSucc t) 0‖ ≤ B) →
    ∀ s ∈ slow, HasDerivWithinAt C (C₁ s) slow s ∧
      ‖C s‖ ≤ μ⁻¹*(3*B) ∧ ‖C₁ s‖ ≤ (μ⁻¹)^2*(3*B) := by
  intro I S slow C C₁ hδ agree time jets
  let Da (z : SpaceTime) := fderivWithin ℝ δ S z (1,0)
  let v (z : SpaceTime) := (δ z).snd
  let Q := WithLp.sndL 2 ℝ ℝ Space
  have hs : UniqueDiffOn ℝ S := (uniqueDiffOn_Icc hT).prod uniqueDiffOn_univ
  have smDa : ContDiffOn ℝ ∞ Da S :=
    (hδ.fderivWithin hs (m := ∞) (by simp)).clm_apply contDiffOn_const
  have sv : ContDiffOn ℝ ∞ v S := Q.contDiff.comp_contDiffOn hδ
  have slice {F : Type} [NormedAddCommGroup F] [NormedSpace ℝ F] {u : SpaceTime → F}
      (sm : ContDiffOn ℝ ∞ u S) {t : ℝ} (ht : t ∈ I) :
      ContDiff ℝ ∞ (fun x => u (t,x)) :=
    contDiffOn_univ.mp (sm.comp (contDiff_const.prodMk contDiff_id).contDiffOn
      (fun x _ => ⟨ht,mem_univ x⟩))
  have phys {F : Type} [NormedAddCommGroup F] [NormedSpace ℝ F] {u : SpaceTime → F}
      (sm : ContDiffOn ℝ ∞ u S) (t : ℝ) (ht : t ∈ I) (x : Space) :
      HasDerivWithinAt (fun p => u (p,x)) (fderivWithin ℝ u S (t,x) (1,0)) I t := by
    have line : HasDerivWithinAt (fun p : ℝ => (p,x)) (1,0) I t :=
      (hasDerivWithinAt_id t I).prodMk ((hasDerivAt_const t x).hasDerivWithinAt)
    have maps : MapsTo (fun p : ℝ => (p,x)) I S := fun p hp => ⟨hp,mem_univ x⟩
    exact ((sm.differentiableOn (by simp) (t,x) ⟨ht,mem_univ x⟩).hasFDerivWithinAt).comp_hasDerivWithinAt
      t line maps
  have first (t : ℝ) (ht : t ∈ I) (x : Space) : Da (t,x) = ζ 1 t x := by
    have hz : HasDerivWithinAt (fun s => δ (s,x)) (ζ 1 t x) I t :=
      (time t x).hasDerivWithinAt.congr_of_mem (fun u hu => agree u hu x) ht
    exact ((phys hδ t ht x).derivWithin (uniqueDiffOn_Icc hT t ht)).symm.trans
      (hz.derivWithin (uniqueDiffOn_Icc hT t ht))
  have vfirst (t : ℝ) (ht : t ∈ I) (x : Space) :
      fderivWithin ℝ v S (t,x) (1,0) = (ζ 1 t x).snd := by
    have hz : HasDerivWithinAt (fun s => v (s,x)) (Q (ζ 1 t x)) I t :=
      (Q.hasFDerivAt.comp_hasDerivAt t (time t x)).hasDerivWithinAt.congr_of_mem
        (fun u hu => congrArg Q (agree u hu x)) ht
    exact ((phys sv t ht x).derivWithin (uniqueDiffOn_Icc hT t ht)).symm.trans
      (hz.derivWithin (uniqueDiffOn_Icc hT t ht))
  let L (t : ℝ) := fderiv ℝ (fun x => v (t,x)) 0
  let L₁ (t : ℝ) := fderiv ℝ (fun x => (ζ 1 t x).snd) 0
  obtain ⟨smJ,comm⟩ := closedSlab_spatialJacobian_time_derivative hT sv
  have physJ (t : ℝ) (ht : t ∈ I) : HasDerivWithinAt L (L₁ t) I t := by
    have hd := phys smJ t ht (0:Space)
    rw [comm (t,0) ⟨ht,mem_univ _⟩] at hd
    change HasDerivWithinAt L (fderiv ℝ (fun x => fderivWithin ℝ v S (t,x) (1,0)) 0) I t at hd
    have same : (fun x => fderivWithin ℝ v S (t,x) (1,0)) = (fun x => (ζ 1 t x).snd) :=
      funext (vfirst t ht)
    rwa [same] at hd
  have bounds (t : ℝ) (ht : t ∈ I) : ‖L t‖ ≤ 3*B ∧ ‖L₁ t‖ ≤ 3*B := by
    have eq₀ : (fun x => δ (t,x)) = ζ 0 t := funext (agree t ht)
    have eq₁ : (fun x => Da (t,x)) = ζ 1 t := funext (first t ht)
    have s₀ := (slice hδ ht).differentiable (by simp) (0:Space)
    have s₁ := (slice smDa ht).differentiable (by simp) (0:Space)
    rw [eq₀] at s₀
    rw [eq₁] at s₁
    have h₀ := projected_center_norm s₀ (fun j => jets 0 j t ht)
    have h₁ := projected_center_norm s₁ (fun j => jets 1 j t ht)
    exact ⟨by simpa only [L,v,agree t ht] using h₀,h₁⟩
  intro s hSlow
  have maps : MapsTo (fun u : ℝ => u/μ) slow I := fun u hu =>
    ⟨div_nonneg hu.1 hμ.le,(div_le_iff₀ hμ).mpr (by simpa only [mul_comm T μ] using hu.2)⟩
  have ht := maps hSlow
  have scaled : HasDerivWithinAt (fun u : ℝ => u/μ) μ⁻¹ slow s := by
    simpa only [id_eq,one_div] using ((hasDerivAt_id s).div_const μ).hasDerivWithinAt (s := slow)
  have derivative := ((physJ (s/μ) ht).scomp s scaled maps).const_smul μ⁻¹
  have hb := bounds (s/μ) ht
  refine ⟨?_,?_,?_⟩
  · simpa only [C,C₁,L,L₁,v,Pi.smul_def,Function.comp_def,smul_smul,pow_two] using derivative
  · change ‖μ⁻¹ • L (s/μ)‖ ≤ _
    rw [norm_smul,Real.norm_of_nonneg (inv_pos.mpr hμ).le]
    exact mul_le_mul_of_nonneg_left hb.1 (inv_pos.mpr hμ).le
  · change ‖(μ⁻¹)^2 • L₁ (s/μ)‖ ≤ _
    rw [norm_smul,Real.norm_of_nonneg (sq_nonneg _)]
    exact mul_le_mul_of_nonneg_left hb.2 (sq_nonneg _)

end ChaplyginBlowup.Seed
