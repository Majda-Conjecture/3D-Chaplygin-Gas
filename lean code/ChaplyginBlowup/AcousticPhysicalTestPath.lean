import ChaplyginBlowup.CompactL2Curve
import ChaplyginBlowup.SpatialWeakDerivative
import Mathlib.Analysis.InnerProductSpace.Calculus

/-! Compact C¹ spacetime tests act as actual differentiable time tests
with their genuine spatial derivatives. -/

noncomputable section

open Set Filter MeasureTheory ContinuousLinearMap
open scoped Topology ENNReal ContDiff RealInnerProductSpace

namespace ChaplyginBlowup

open Acoustic

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [CompleteSpace E]

theorem compact_spatialTest_derivative_of_contDiffOne {f : Space → E}
    (hf : ContDiff ℝ 1 f) (hK : HasCompactSupport f)
    (i : Fin 3) {u d : HilbertSpatialL2 E}
    (hu : u =ᵐ[volume] f) (hd : d =ᵐ[volume] fun x => fderiv ℝ f x (axis i)) :
    IsSpatialWeakDerivative (axis i) u d := by
  intro φ
  let g : Space → E := φ
  let b := fun x => ⟪f x,g x⟫
  let J (x : Space) := b x • axis i
  have hb : ContDiff ℝ 1 b := hf.inner ℝ (φ.contDiff.of_le (by simp))
  have hJ : ContDiff ℝ 1 J := hb.smul contDiff_const
  have hB : HasCompactSupport b := by
    apply hK.of_isClosed_subset (isClosed_tsupport _)
    apply closure_minimal _ (isClosed_tsupport _)
    intro x hx
    by_contra hn
    have hz : f x = 0 := Function.notMem_support.mp (fun h => hn (subset_tsupport _ h))
    exact hx (by simp [b,hz])
  have hJS : HasCompactSupport J := hB.smul_right
  have hDiv : ∀ x, divergence J x = ⟪fderiv ℝ f x (axis i),g x⟫ + ⟪f x,fderiv ℝ g x (axis i)⟫ := by
    intro x
    change divergence (fun y => b y • axis i) x = _
    rw [divergence_scalar_velocity (hb.differentiable (by simp) x) (differentiableAt_const _)]
    have hZero : divergence (fun _ : Space => axis i) x = 0 := by
      simp [divergence]
    rw [hZero,mul_zero,zero_add]
    exact (fderiv_inner_apply (𝕜 := ℝ) (hf.differentiable (by simp) x)
      (φ.contDiff.differentiable (by simp) x) (axis i)).trans (add_comm _ _)
  have hComp (j : Fin 3) : Integrable (fun x => J x j) (volume : Measure Space) := by
    have h := (EuclideanSpace.proj j : Space →L[ℝ] ℝ).continuous.comp hJ.continuous
    exact h.integrable_of_hasCompactSupport (hJS.comp_left (g := fun z : Space => z j) rfl)
  have hDiag (j : Fin 3) : Integrable (fun x => fderiv ℝ J x (axis j) j) (volume : Measure Space) := by
    have h := (EuclideanSpace.proj j : Space →L[ℝ] ℝ).continuous.comp
      ((hJ.continuous_fderiv (by simp)).clm_apply (continuous_const (y := axis j)))
    exact h.integrable_of_hasCompactSupport ((hJS.fderiv ℝ).comp_left
      (g := fun L : Space →L[ℝ] Space => L (axis j) j) rfl)
  have hI := integral_divergence_zero J (hJ.differentiable (by simp)) hComp hDiag
  have hDir : (spatialTestL2 (TestFunction.lineDerivCLM ℝ (axis i) φ) : Space → E) =ᵐ[volume]
      fun x => fderiv ℝ g x (axis i) := by
    refine (spatialTestL2_ae _).trans (Eventually.of_forall fun x => ?_)
    rw [TestFunction.lineDerivCLM_apply,if_pos (by simp)]
    exact (φ.contDiff.differentiable (by simp) x).lineDeriv_eq_fderiv
  rw [L2.inner_def,L2.inner_def]
  have hI₀ : (∫ x, ⟪d x,spatialTestL2 φ x⟫ +
      ⟪u x,spatialTestL2 (TestFunction.lineDerivCLM ℝ (axis i) φ) x⟫) = 0 := by
    refine (integral_congr_ae ?_).trans hI
    filter_upwards [hu,hd,spatialTestL2_ae φ,hDir] with x h₁ h₂ h₃ h₄
    rw [h₁,h₂,h₃,h₄,hDiv]
  rw [integral_add (L2.integrable_inner (𝕜 := ℝ) d (spatialTestL2 φ))
    (L2.integrable_inner (𝕜 := ℝ) u (spatialTestL2 (TestFunction.lineDerivCLM ℝ (axis i) φ)))] at hI₀
  linarith only [hI₀]

theorem compact_spatialTest_derivative {f : Space → E}
    (hf : ContDiff ℝ ∞ f) (hK : HasCompactSupport f)
    (i : Fin 3) {u d : HilbertSpatialL2 E}
    (hu : u =ᵐ[volume] f) (hd : d =ᵐ[volume] fun x => fderiv ℝ f x (axis i)) :
    IsSpatialWeakDerivative (axis i) u d :=
  compact_spatialTest_derivative_of_contDiffOne (hf.of_le (by simp)) hK i hu hd

set_option maxHeartbeats 5200000 in
theorem exists_physicalTestPath_of_contDiffOne {f : SpaceTime → E} (hf : ContDiff ℝ 1 f)
    (hK : HasCompactSupport f) :
    ∃ (u du : ℝ → HilbertSpatialL2 E) (D : ℝ → Fin 3 → HilbertSpatialL2 E),
      (∀ t, HasDerivAt u (du t) t) ∧ Continuous du ∧
      (∀ t i, IsSpatialWeakDerivative (axis i) (u t) (D t i)) ∧
      (∀ i, Continuous fun t => D t i) ∧
      ∀ t, ((u t : Space → E) =ᵐ[volume] fun x => f (t,x)) ∧
        ((du t : Space → E) =ᵐ[volume] fun x => fderiv ℝ f (t,x) (1,0)) ∧
        ∀ i, (D t i : Space → E) =ᵐ[volume] fun x => fderiv ℝ f (t,x) (0,axis i) := by
  let K := Prod.snd '' tsupport f
  have hC : IsCompact K := hK.isCompact.image continuous_snd
  have hZ (g : SpaceTime → E) (hg : tsupport g ⊆ tsupport f)
      (t : ℝ) (x : Space) (hx : x ∉ K) : g (t,x) = 0 := by
    by_contra hz
    exact hx ⟨(t,x),hg (subset_tsupport _ hz),rfl⟩
  have hMem (g : SpaceTime → E) (hg : Continuous g) (hs : tsupport g ⊆ tsupport f) (t : ℝ) :
      MemLp (fun x => g (t,x)) 2 (volume : Measure Space) := by
    apply (hg.comp (continuous_const.prodMk continuous_id)).memLp_of_hasCompactSupport
    apply hC.of_isClosed_subset (isClosed_tsupport _)
    apply closure_minimal (fun x hx => ?_) hC.isClosed
    by_contra h
    exact hx (hZ g hs t x h)
  let w (g : SpaceTime → E) (hg : Continuous g) (hs : tsupport g ⊆ tsupport f) (t : ℝ) :=
    (hMem g hg hs t).toLp (fun x => g (t,x))
  have hw (g : SpaceTime → E) (hg : Continuous g) (hs : tsupport g ⊆ tsupport f) (t : ℝ) :
      (w g hg hs t : Space → E) =ᵐ[volume] fun x => g (t,x) := (hMem g hg hs t).coeFn_toLp
  have hCont (g : SpaceTime → E) (hg : Continuous g) (hs : tsupport g ⊆ tsupport f) :
      Continuous (w g hg hs) := by
    rw [continuous_iff_continuousAt]
    intro t
    have hN : Icc (t-1) (t+1) ∈ 𝓝 t := Icc_mem_nhds (by linarith) (by linarith)
    exact (Sobolev.continuousOn_spatialL2_of_common_support isCompact_Icc hC hg.continuousOn
      (fun r _ x hx => hZ g hs r x hx) (fun r _ => hw g hg hs r)
      t ⟨by linarith,by linarith⟩).continuousAt hN
  let d (e : SpaceTime) (z : SpaceTime) := fderiv ℝ f z e
  have hd (e : SpaceTime) : Continuous (d e) :=
    (hf.continuous_fderiv (by simp)).clm_apply continuous_const
  have hD (e : SpaceTime) : tsupport (d e) ⊆ tsupport f := tsupport_fderiv_apply_subset ℝ e
  let u := w f hf.continuous Subset.rfl
  let du := w (d (1,0)) (hd (1,0)) (hD (1,0))
  let D := fun t i => w (d (0,axis i)) (hd (0,axis i)) (hD (0,axis i)) t
  refine ⟨u,du,D,?_,hCont (d (1,0)) (hd _) (hD _),?_,
    fun i => hCont (d (0,axis i)) (hd _) (hD _),fun t =>
    ⟨hw f hf.continuous Subset.rfl t,hw (d (1,0)) (hd _) (hD _) t,
      fun i => hw (d (0,axis i)) (hd _) (hD _) t⟩⟩
  · intro t
    have hN : Icc (t-1) (t+1) ∈ 𝓝 t := Icc_mem_nhds (by linarith) (by linarith)
    have hPoint (r : ℝ) (x : Space) : HasDerivAt (fun s => f (s,x)) (d (1,0) (r,x)) r :=
      slice_derivative (hf.differentiable (by simp) (r,x))
    exact (Sobolev.spatialL2_hasDerivWithinAt_of_common_support hC (hd (1,0)).continuousOn
      (fun r _ x => (hPoint r x).hasDerivWithinAt)
      (fun r _ x hx => ⟨hZ f Subset.rfl r x hx,hZ (d (1,0)) (hD (1,0)) r x hx⟩)
      (fun r _ => hw f hf.continuous Subset.rfl r)
      (fun r _ => hw (d (1,0)) (hd _) (hD _) r)
      ⟨by linarith,by linarith⟩).hasDerivAt hN
  · intro t i
    have hReg : ContDiff ℝ 1 (fun x : Space => f (t,x)) := hf.comp (contDiff_const.prodMk contDiff_id)
    have hSupp : HasCompactSupport (fun x : Space => f (t,x)) := by
      apply hC.of_isClosed_subset (isClosed_tsupport _)
      exact closure_minimal (fun x hx => by by_contra hh; exact hx (hZ f Subset.rfl t x hh)) hC.isClosed
    have hSpace (x : Space) : fderiv ℝ (fun y : Space => f (t,y)) x (axis i) = d (0,axis i) (t,x) := by
      have h := (hf.differentiable (by simp) (t,x)).hasFDerivAt.comp x (hasFDerivAt_prodMk_right t x)
      change fderiv ℝ (f ∘ Prod.mk t) x (axis i) = _
      rw [h.fderiv]
      rfl
    exact compact_spatialTest_derivative_of_contDiffOne hReg hSupp i (hw f hf.continuous Subset.rfl t)
      ((hw (d (0,axis i)) (hd _) (hD _) t).trans (Eventually.of_forall fun x => (hSpace x).symm))

theorem exists_physicalTestPath {f : SpaceTime → E} (hf : ContDiff ℝ ∞ f)
    (hK : HasCompactSupport f) :
    ∃ (u du : ℝ → HilbertSpatialL2 E) (D : ℝ → Fin 3 → HilbertSpatialL2 E),
      (∀ t, HasDerivAt u (du t) t) ∧ Continuous du ∧
      (∀ t i, IsSpatialWeakDerivative (axis i) (u t) (D t i)) ∧
      (∀ i, Continuous fun t => D t i) ∧
      ∀ t, ((u t : Space → E) =ᵐ[volume] fun x => f (t,x)) ∧
        ((du t : Space → E) =ᵐ[volume] fun x => fderiv ℝ f (t,x) (1,0)) ∧
        ∀ i, (D t i : Space → E) =ᵐ[volume] fun x => fderiv ℝ f (t,x) (0,axis i) :=
  exists_physicalTestPath_of_contDiffOne (hf.of_le (by simp)) hK

end ChaplyginBlowup
