import ChaplyginBlowup.SpaceTimeConvolution
import ChaplyginBlowup.AcousticSources
import ChaplyginBlowup.WeakGradient

/-! The spatial gradient of a mollified homogeneous Sobolev potential equals the convolution of its weak gradient with the mollifier. -/
noncomputable section
open Set MeasureTheory Filter Topology
open scoped ContDiff RealInnerProductSpace ENNReal NNReal
namespace ChaplyginBlowup.Acoustic
open Helmholtz

theorem compact_space_slice {φ : SpaceTime → ℝ} (h : HasCompactSupport φ) (t : ℝ) :
    HasCompactSupport (fun x : Space => φ (t,x)) := by
  apply h.comp_isClosedEmbedding (g := fun x : Space => (t,x))
  refine ⟨isEmbedding_prodMkRight t,?_⟩
  have he : range (fun x : Space => (t,x)) = ({t} ×ˢ (univ : Set Space)) := by simp [Set.singleton_prod]
  rw [he]
  exact isClosed_singleton.prod isClosed_univ

theorem mollify_weak_gradient {I : Set ℝ} (hI : MeasurableSet I) (U : Variables ℝ)
    (hU : U.Sobolev (volume.restrict I))
    (hu : LocallyIntegrable U.potential volume) (hq : LocallyIntegrable U.q volume)
    {κ : SpaceTime → ℝ} (hκ : ContDiff ℝ ∞ κ) (hK : HasCompactSupport κ)
    (z : SpaceTime) (hz : tsupport (fun w : SpaceTime => κ (z-w)) ⊆ Prod.fst ⁻¹' I) :
    spatialGradient (mollify κ U.potential) z = mollify κ U.q z := by
  apply ext_inner_right ℝ
  intro e
  let φ := fun w : SpaceTime => κ (z-w)
  have hφ : ContDiff ℝ ∞ φ := hκ.comp (contDiff_const.sub contDiff_id)
  have hφK : HasCompactSupport φ := hK.comp_homeomorph (Homeomorph.subLeft z)
  let Φ (t : ℝ) : ScalarTest := ⟨fun x => φ (t,x),hφ.comp (contDiff_const.prodMk contDiff_id),
    compact_space_slice hφK t,fun _ _ => trivial⟩
  have hd (t : ℝ) (x : Space) : fderiv ℝ (Φ t : Space → ℝ) x e = -fderiv ℝ κ (z-(t,x)) (0,e) := by
    have h : HasFDerivAt (fun y : Space => φ (t,y))
        ((fderiv ℝ φ (t,x)).comp (ContinuousLinearMap.inr ℝ ℝ Space)) x :=
      ((hφ.differentiable (by simp) (t,x)).hasFDerivAt).comp _ (hasFDerivAt_prodMk_right t x)
    change fderiv ℝ (fun y : Space => φ (t,y)) x e = _
    rw [h.fderiv]
    exact fderiv_reflect_kernel hκ z (t,x) (0,e)
  let P (w : SpaceTime) := fderiv ℝ κ (z-w) (0,e) * U.potential w
  let Q (w : SpaceTime) := κ (z-w) * ⟪U.q w,e⟫
  have mP : Integrable P volume := mollify_integrable
    ((hκ.continuous_fderiv (by simp)).clm_apply continuous_const) (hK.fderiv_apply ℝ (0,e)) hu z
  have mq := mollify_integrable hκ.continuous hK hq z
  let L := innerSL ℝ e
  have heq : (fun w => L (κ (z-w) • U.q w)) = Q := by
    funext w
    simp only [L,innerSL_apply_apply,real_inner_smul_right,Q,real_inner_comm e]
  have mQ : Integrable Q volume := heq ▸ L.integrable_comp mq
  have hR : ⟪mollify κ U.q z,e⟫ = ∫ w, Q w := by
    rw [real_inner_comm,← heq]
    exact (L.integral_comp_comm mq).symm
  rw [spatialGradient_inner ((smooth_mollify hκ hK hu).differentiable (by simp) z),fderiv_mollify hκ hK hu,hR]
  change (∫ w, P w) = ∫ w, Q w
  rw [show (volume : Measure SpaceTime) = (volume : Measure ℝ).prod (volume : Measure Space) from rfl,
    integral_prod P mP,integral_prod Q mQ]
  apply integral_congr_ae
  filter_upwards [(ae_restrict_iff' hI).mp hU.slices] with t ht
  by_cases hi : t ∈ I
  · obtain ⟨g,hQg,hUg⟩ := ht hi
    have hvol : (volume : Measure Space) ≤ ((1:ℝ≥0):ℝ≥0∞) • volume := by simp
    have hw := weak_gradient hvol (potentialOf_mem g) (Φ t) e
    calc
      (∫ x, P (t,x)) = -∫ x, (potentialOf g) x * fderiv ℝ (Φ t : Space → ℝ) x e := by
        rw [← integral_neg]
        apply integral_congr_ae
        filter_upwards [hUg] with x hx
        simp only [P,hd,hx]
        ring
      _ = ∫ x, ⟪g.val x,e⟫ * Φ t x := by rw [hw,neg_neg]
      _ = ∫ x, Q (t,x) := by
        apply integral_congr_ae
        filter_upwards [hQg] with x hx
        change ⟪g.val x,e⟫ * κ (z-(t,x)) = κ (z-(t,x)) * ⟪U.q (t,x),e⟫
        rw [hx,mul_comm]
  · have hzero : (Φ t : Space → ℝ) = 0 := by
      funext x
      apply Function.notMem_support.mp
      exact fun hx => hi (hz (subset_tsupport φ (show (t,x) ∈ Function.support φ from hx)))
    apply integral_congr_ae
    apply Eventually.of_forall
    intro x
    have hD := hd t x
    rw [hzero] at hD
    simp at hD
    have h₀ : κ (z-(t,x)) = 0 := congrFun hzero x
    simp [P,Q,hD,h₀]

end ChaplyginBlowup.Acoustic
