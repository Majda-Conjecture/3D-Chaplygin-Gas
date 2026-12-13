import ChaplyginBlowup.ParticlePhaseEquation
import Mathlib.Analysis.Calculus.ContDiff.Operations
import Mathlib.Analysis.Normed.Operator.Banach

/-! The actual inverse particle flow is jointly smooth on the same
closed slab. Its derivative is the inverse of the derivative of the
map (t,a) ↦ (t,X(t,a)). The first time coordinate is preserved. -/

noncomputable section

open Set Filter ContinuousLinearMap
open scoped ContDiff Topology

namespace ChaplyginBlowup.Acoustic

set_option maxHeartbeats 11500000 in
theorem particleInverse_contDiffOn {T : ℝ} (hT : 0 < T)
    (X : ℝ → ℝ → Space → Space) (v : ℝ → Space → Space)
    (F : ℝ → Space → Space ≃L[ℝ] Space)
    (hInit : ∀ t a, X t t a = a)
    (hComp : ∀ t s r a, X t s (X s r a) = X t r a)
    (hCont : Continuous (fun z : ℝ × ℝ × Space => X z.1 z.2.1 z.2.2))
    (hTime : ∀ t ∈ Icc 0 T, ∀ a,
      HasDerivWithinAt (fun s => X s 0 a) (v t (X t 0 a)) (Icc 0 T) t)
    (hSpace : ∀ t ∈ Icc 0 T, ∀ a,
      HasFDerivAt (X t 0) (F t a : Space →L[ℝ] Space) a) :
    let S := Icc (0:ℝ) T ×ˢ (univ : Set Space)
    ContinuousOn (Function.uncurry v) S →
    ContDiffOn ℝ ∞ (fun z : SpaceTime => X z.1 0 z.2) S →
    ContDiffOn ℝ ∞ (fun z : SpaceTime => X 0 z.1 z.2) S := by
  intro S hv hX
  let B (z : SpaceTime) := (z.1,X z.1 0 z.2)
  let Y (z : SpaceTime) := (z.1,X 0 z.1 z.2)
  let E (z : SpaceTime) := particleTangent (v z.1 (X z.1 0 z.2)) (F z.1 z.2)
  have hS : UniqueDiffOn ℝ S := (uniqueDiffOn_Icc hT).prod uniqueDiffOn_univ
  have hY : Continuous Y := continuous_fst.prodMk
    (hCont.comp (continuous_const.prodMk continuous_id))
  have hB : ContDiffOn ℝ ∞ B S := contDiffOn_fst.prodMk hX
  have hBmap : MapsTo B S S := fun z hz => ⟨hz.1,mem_univ _⟩
  have hYmap : MapsTo Y S S := fun z hz => ⟨hz.1,mem_univ _⟩
  have hBY (z : SpaceTime) : B (Y z) = z := by
    obtain ⟨t,x⟩ := z
    change (t,X t 0 (X 0 t x)) = (t,x)
    rw [hComp,hInit]
  have hA : ContinuousOn (fun z : SpaceTime => v z.1 (X z.1 0 z.2)) S :=
    hv.comp hB.continuousOn hBmap
  have hD (z : SpaceTime) (hz : z ∈ S) :
      HasFDerivWithinAt B (E z : SpaceTime →L[ℝ] SpaceTime) S z := by
    obtain ⟨t,x⟩ := z
    have h := hasFDerivWithinAt_of_particlePartials hz.1 hTime hA (hSpace t hz.1 x)
    rw [show (E (t,x) : SpaceTime →L[ℝ] SpaceTime) = _ from particleTangent_forward _ _]
    exact (fst ℝ ℝ Space).hasFDerivAt.hasFDerivWithinAt.prodMk h
  let U (z : SpaceTime) : (SpaceTime →L[ℝ] SpaceTime)ˣ := by
    refine ⟨E z,(E z).symm,?_,?_⟩
    ·
      apply ContinuousLinearMap.ext
      intro x
      exact (E z).apply_symm_apply x
    ·
      apply ContinuousLinearMap.ext
      intro x
      exact (E z).symm_apply_apply x
  let R (z : SpaceTime) := Ring.inverse (fderivWithin ℝ B S z)
  have hDrep (z : SpaceTime) (hz : z ∈ S) :
      fderivWithin ℝ B S z = (U z : SpaceTime →L[ℝ] SpaceTime) :=
    (hD z hz).fderivWithin (hS z hz)
  have hR : ContDiffOn ℝ ∞ R S := by
    have hInv : ContDiffOn ℝ ∞ (Ring.inverse : (SpaceTime →L[ℝ] SpaceTime) → _)
        {r | IsUnit r} := by
      intro r hr
      have hunit : IsUnit r := hr
      rw [← hunit.unit_spec]
      exact (contDiffAt_ringInverse ℝ hunit.unit).contDiffWithinAt
    exact hInv.comp (hB.fderivWithin hS (by simp))
      (fun z hz => ⟨U z,(hDrep z hz).symm⟩)
  have hInvD (z : SpaceTime) (hz : z ∈ S) : HasFDerivWithinAt Y (R (Y z)) S z := by
    have h := HasFDerivWithinAt.of_local_left_inverse
      (hY.continuousWithinAt.tendsto_nhdsWithin hYmap) (hD (Y z) (hYmap hz)) hz
      (Eventually.of_forall hBY)
    apply h.congr_fderiv
    change (_ : SpaceTime →L[ℝ] SpaceTime) = Ring.inverse (fderivWithin ℝ B S (Y z))
    rw [hDrep (Y z) (hYmap hz),Ring.inverse_unit]
    rfl
  have hYn (n : ℕ) : ContDiffOn ℝ n Y S := by
    induction n with
    | zero => exact contDiffOn_zero.mpr hY.continuousOn
    | succ n ih =>
      rw [Nat.cast_succ,contDiffOn_succ_iff_hasFDerivWithinAt_of_uniqueDiffOn hS]
      refine ⟨?_,R ∘ Y,(hR.of_le (ENat.natCast_le_of_coe_top_le_withTop le_rfl n)).comp ih hYmap,hInvD⟩
      intro he
      exact (show ((n : ℕ∞ω) ≠ ω) from WithTop.coe_ne_top) he |>.elim
  exact contDiffOn_snd.comp (contDiffOn_infty.mpr hYn) (fun z _ => mem_univ _)

end ChaplyginBlowup.Acoustic
