import ChaplyginBlowup.MollifiedWeakGradient
import ChaplyginBlowup.MollificationCommutator

/-! Use the same spacetime convolution for the potential, pressure, weak gradient, and both source terms in the two mollified acoustic equations. -/
noncomputable section
open Set MeasureTheory Filter ContinuousLinearMap
open scoped ContDiff RealInnerProductSpace
namespace ChaplyginBlowup.Acoustic

def KernelTimeInside (κ : SpaceTime → ℝ) (t : ℝ) (I : Set ℝ) : Prop :=
  ∀ y ∈ tsupport κ, t-y.1 ∈ I

theorem KernelTimeInside.test {κ : SpaceTime → ℝ} {t : ℝ} {I : Set ℝ}
    (h : KernelTimeInside κ t I) (x : Space) :
    tsupport (fun w : SpaceTime => κ ((t,x)-w)) ⊆ Prod.fst ⁻¹' I := by
  intro w hw
  have hy := tsupport_comp_subset_preimage (f := fun w : SpaceTime => (t,x)-w) κ (continuous_const.sub continuous_id) hw
  have ht := h ((t,x)-w) hy
  change t-(t-w.1) ∈ I at ht
  change w.1 ∈ I
  simpa only [sub_sub_cancel] using ht

def vectorFluxMap (c : ℝ) (v : Space) : (ℝ × Space) →L[ℝ] Space :=
  c⁻¹ • snd ℝ ℝ Space - (fst ℝ ℝ Space).smulRight v

def scalarFluxMap (c : ℝ) (v : Space) : (ℝ × Space) →L[ℝ] ℝ :=
  c^3 • fst ℝ ℝ Space - (innerSL ℝ v).comp (snd ℝ ℝ Space)

theorem vectorFluxMap_apply (c p : ℝ) (v q : Space) :
    vectorFluxMap c v (p,q) = vectorFlux c v q p := rfl

theorem scalarFluxMap_apply (c p : ℝ) (v q : Space) :
    scalarFluxMap c v (p,q) = scalarFlux c v q p := rfl

private theorem local_map {E F : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [NormedAddCommGroup F] [NormedSpace ℝ F] {u : SpaceTime → E} (hu : LocallyIntegrable u volume)
    (L : E →L[ℝ] F) : LocallyIntegrable (fun z => L (u z)) volume := by
  intro z
  obtain ⟨s,hs,hi⟩ := hu z
  exact ⟨s,hs,L.integrable_comp hi⟩

theorem mollify_add {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] {u v : SpaceTime → E}
    {κ : SpaceTime → ℝ} (hκ : Continuous κ) (hK : HasCompactSupport κ)
    (hu : LocallyIntegrable u volume) (hv : LocallyIntegrable v volume) (z : SpaceTime) :
    mollify κ (fun w => u w+v w) z = mollify κ u z + mollify κ v z := by
  change (∫ w, κ (z-w) • (u w+v w)) = _
  simp only [smul_add,integral_add (mollify_integrable hκ hK hu z) (mollify_integrable hκ hK hv z)]
  rfl

/-- Exact equations on every full spatial slice whose test kernels lie inside the time interval.
Only the weak equations and the canonical Sobolev representatives are used. -/
theorem weak_acoustic_mollify {I : Set ℝ} (hI : MeasurableSet I) (U : Variables ℝ) {c f G : SpaceTime → ℝ}
    {v : SpaceTime → Space} (hU : U.Sobolev (volume.restrict I))
    (hP : WeakBalanceOn I U.p (fun w => vectorFlux (c w) (v w) (U.q w) (U.p w)) G)
    (hΨ : WeakBalanceOn I U.potential 0 (fun w => scalarFlux (c w) (v w) (U.q w) (U.p w) + f w))
    (hW : LocallyIntegrable (fun w => (U.p w,U.q w)) volume) (hu : LocallyIntegrable U.potential volume)
    (hA : LocallyIntegrable (fun w => vectorFlux (c w) (v w) (U.q w) (U.p w)) volume)
    (hB : LocallyIntegrable (fun w => scalarFlux (c w) (v w) (U.q w) (U.p w)) volume)
    (hf : LocallyIntegrable f volume) (hG : LocallyIntegrable G volume)
    {κ : SpaceTime → ℝ} (hκ : ContDiff ℝ ∞ κ) (hK : HasCompactSupport κ) {t : ℝ}
    (ht : KernelTimeInside κ t I) (x : Space) :
    let W := fun w => (U.p w,U.q w)
    let Dv := mollificationError κ (fun w => vectorFluxMap (c w) (v w)) W
    let Ds := mollificationError κ (fun w => scalarFluxMap (c w) (v w)) W
    let p := mollify κ U.p
    let ψ := mollify κ U.potential
    spatialGradient ψ (t,x) = mollify κ U.q (t,x) ∧
    timePartial p (t,x) = divergence (fun y => vectorFlux (c (t,y)) (v (t,y)) (spatialGradient ψ (t,y)) (p (t,y)) + Dv (t,y)) x +
      mollify κ G (t,x) ∧
    timePartial ψ (t,x) = scalarFlux (c (t,x)) (v (t,x)) (spatialGradient ψ (t,x)) (p (t,x)) +
      (mollify κ f (t,x) + Ds (t,x)) := by
  let W := fun w => (U.p w,U.q w)
  let A := fun w => vectorFlux (c w) (v w) (U.q w) (U.p w)
  let B := fun w => scalarFlux (c w) (v w) (U.q w) (U.p w)
  let p := mollify κ U.p
  let ψ := mollify κ U.potential
  have hp : LocallyIntegrable U.p volume := local_map hW (fst ℝ ℝ Space)
  have hq : LocallyIntegrable U.q volume := local_map hW (snd ℝ ℝ Space)
  have grad (y : Space) := mollify_weak_gradient hI U hU hu hq hκ hK (t,y) (ht.test y)
  have prod (y : Space) : mollify κ W (t,y) = (p (t,y),spatialGradient ψ (t,y)) := by
    apply Prod.ext
    · exact (mollify_const_map (fst ℝ ℝ Space) hκ.continuous hK hW (t,y)).symm
    · exact (mollify_const_map (snd ℝ ℝ Space) hκ.continuous hK hW (t,y)).symm.trans (grad y).symm
  have flux : (fun y => vectorFlux (c (t,y)) (v (t,y)) (spatialGradient ψ (t,y)) (p (t,y)) +
      mollificationError κ (fun w => vectorFluxMap (c w) (v w)) W (t,y)) = fun y => mollify κ A (t,y) := by
    funext y
    dsimp only [mollificationError]
    rw [prod,vectorFluxMap_apply]
    change _ + (mollify κ A (t,y) - _) = _
    abel
  refine ⟨grad x,?_,?_⟩
  · change timePartial p (t,x) = divergence _ x + mollify κ G (t,x)
    rw [flux]
    exact hP.mollify hp hA hG hκ hK (t,x) (ht.test x)
  · have he := hΨ.mollify hu locallyIntegrable_zero (hB.add hf) hκ hK (t,x) (ht.test x)
    have hz : mollify κ (0 : SpaceTime → Space) = 0 := by
      funext w
      change (∫ u, κ (w-u) • (0:Space)) = 0
      simp
    rw [hz] at he
    have hd : divergence (fun _ : Space => (0:Space)) x = 0 := by simp [divergence]
    change timePartial ψ (t,x) = divergence (fun _ : Space => (0:Space)) x + mollify κ (fun w => B w + f w) (t,x) at he
    rw [hd,zero_add,mollify_add hκ.continuous hK hB hf] at he
    change timePartial ψ (t,x) = _ + (_ + mollificationError κ (fun w => scalarFluxMap (c w) (v w)) W (t,x))
    rw [he,mollificationError,prod,scalarFluxMap_apply]
    change mollify κ B (t,x) + _ = _ + (_ + (mollify κ B (t,x) - _))
    ring

end ChaplyginBlowup.Acoustic
