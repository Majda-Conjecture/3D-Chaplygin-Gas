import ChaplyginBlowup.AcousticKineticNorm
import ChaplyginBlowup.AcousticMollifiable
import ChaplyginBlowup.SlabSourceEstimates

/-! Bound each mollified source norm by the original norm and the norm of the approximation error, using additivity of the canonical potential. -/
noncomputable section

open Filter Set MeasureTheory
open scoped ENNReal ContDiff

namespace ChaplyginBlowup.Acoustic
open ChaplyginBlowup.Dyadic Helmholtz

theorem Variables.Sobolev.add {τ : Measure ℝ} {U V : Variables ℝ} (hU : U.Sobolev τ) (hV : V.Sobolev τ) :
    (U+V).Sobolev τ := by
  refine ⟨hU.p_meas.add hV.p_meas,hU.q_meas.add hV.q_meas,hU.potential_meas.add hV.potential_meas,?_⟩
  filter_upwards [hU.slices,hV.slices] with t hu hv
  obtain ⟨g,hg,ug⟩ := hu
  obtain ⟨k,hk,uk⟩ := hv
  have hsum : (potentialOf g+potentialOf k,(g+k).val) ∈ homogeneousSpace volume :=
    (homogeneousSpace volume).add_mem (potentialOf_mem g) (potentialOf_mem k)
  have he : potentialOf (g+k) = potentialOf g+potentialOf k :=
    (unique_potential volume 1 (by simp) (g+k).property).unique (potentialOf_mem (g+k)) hsum
  refine ⟨g+k,?_,?_⟩
  · exact (hg.add hk).trans (Lp.coeFn_add g.val k.val).symm
  · rw [he]
    exact (ug.add uk).trans (Lp.coeFn_add (potentialOf g) (potentialOf k)).symm

theorem Variables.ofFields_add_of_differentiable_slices {p P f g : SpaceTime → ℝ}
    (hf : ∀ t, Differentiable ℝ (fun x : Space => f (t,x)))
    (hg : ∀ t, Differentiable ℝ (fun x : Space => g (t,x))) :
    Variables.ofFields (p+P) (f+g) = Variables.ofFields p f + Variables.ofFields P g := by
  have he (z : SpaceTime) : gradient (fun x => (f+g) (z.1,x)) z.2 =
      gradient (fun x => f (z.1,x)) z.2 + gradient (fun x => g (z.1,x)) z.2 := by
    exact gradient_sum (hf z.1) (hg z.1) z.2
  change Variables.mk (p+P) (fun z => gradient (fun x => (f+g) (z.1,x)) z.2) (f+g) =
    Variables.mk (p+P) ((fun z => gradient (fun x => f (z.1,x)) z.2) +
      (fun z => gradient (fun x => g (z.1,x)) z.2)) (f+g)
  have eq : (fun z : SpaceTime => gradient (fun x => (f+g) (z.1,x)) z.2) =
      (fun z : SpaceTime => gradient (fun x => f (z.1,x)) z.2) +
      (fun z : SpaceTime => gradient (fun x => g (z.1,x)) z.2) := funext he
  exact congrArg (fun q => Variables.mk (p+P) q (f+g)) eq

theorem Variables.ofFields_add {p P f g : SpaceTime → ℝ}
    (hf : ContDiff ℝ ∞ f) (hg : ContDiff ℝ ∞ g) :
    Variables.ofFields (p+P) (f+g) = Variables.ofFields p f + Variables.ofFields P g := by
  have hs (t : ℝ) : ContDiff ℝ ∞ (fun x : Space => (t,x)) := contDiff_const.prodMk contDiff_id
  exact Variables.ofFields_add_of_differentiable_slices
    (fun t => (hf.comp (hs t)).differentiable (by simp)) (fun t => (hg.comp (hs t)).differentiable (by simp))

theorem mollified_eq_add_sourceError {I : Set ℝ} {U : Variables ℝ} (hm : (U.extend I).Mollifiable) (n : ℕ) :
    (U.extend I).mollified n = U + sourceError I n U := by
  let κ := smoothingKernel n
  let ψ := mollify κ (extendTime I U.potential)
  have hs := smooth_mollify (smoothingKernel_properties n).1 (smoothingKernel_properties n).2.1 hm.potential_loc
  have hP : (U + sourceError I n U).p = ((U.extend I).mollified n).p := by
    funext z
    change U.p z+(mollify κ (extendTime I U.p) z-U.p z) = mollify κ (extendTime I U.p) z
    abel
  have hQ : (U + sourceError I n U).q = ((U.extend I).mollified n).q := by
    funext z
    change U.q z+(spatialGradient ψ z-U.q z) = gradient (fun x => ψ (z.1,x)) z.2
    have h : spatialGradient ψ z = gradient (fun x => ψ (z.1,x)) z.2 :=
      spatialGradient_slice (hs.differentiable (by simp) z)
    rw [← h]
    abel
  have hΨ : (U + sourceError I n U).potential = ((U.extend I).mollified n).potential := by
    funext z
    change U.potential z+(ψ z-U.potential z) = ψ z
    abel
  exact (Variables.mk.injEq _ _ _ _ _ _).mpr ⟨hP.symm,hQ.symm,hΨ.symm⟩

theorem sourceError_kinetic_meas {I : Set ℝ} (hI : MeasurableSet I) {U : Variables ℝ}
    (hU : U.Sobolev (volume.restrict I)) (hm : (U.extend I).Mollifiable) (n : ℕ) :
    AEStronglyMeasurable (sourceError I n U).kinetic ((volume.restrict I).prod volume) := by
  let τ := (volume : Measure ℝ).restrict I
  let V := (U.extend I).mollified n
  let E := sourceError I n U
  have hV := hm.mollified_sobolev (hU.extend_time hI) n τ
  have he := mollified_eq_add_sourceError hm n
  have hp : E.p = V.p - U.p := by
    have h (z : SpaceTime) : V.p z = U.p z + E.p z :=
      congrArg (fun W : Variables ℝ => W.p z) he
    funext z
    change E.p z = V.p z-U.p z
    rw [h]
    abel
  have hq : E.q = V.q - U.q := by
    have h (z : SpaceTime) : V.q z = U.q z + E.q z :=
      congrArg (fun W : Variables ℝ => W.q z) he
    funext z
    change E.q z = V.q z-U.q z
    rw [h]
    abel
  have mP : AEStronglyMeasurable E.p (τ.prod volume) := hp.symm ▸ hV.p_meas.sub hU.p_meas
  have mQ : AEStronglyMeasurable E.q (τ.prod volume) := hq.symm ▸ hV.q_meas.sub hU.q_meas
  exact ((mP.aemeasurable.pow_const 2).add (mQ.norm.aemeasurable.pow_const 2)).sqrt.aestronglyMeasurable

theorem mollified_source_costs_le {I : Set ℝ} (hI : MeasurableSet I) {F Z : Variables ℝ}
    (hF : F.Sobolev (volume.restrict I)) (hZ : Z.Sobolev (volume.restrict I))
    (iF : (F.extend I).Mollifiable) (iZ : (Z.extend I).Mollifiable) (n : ℕ) :
    let τ := (volume : Measure ℝ).restrict I
    ordinaryNorm τ ((F.extend I).mollified n).kinetic ≤
        ordinaryNorm τ F.kinetic + ordinaryNorm τ (sourceError I n F).kinetic ∧
      sourceNorm τ ((Z.extend I).mollified n).kinetic ≤
        sourceNorm τ Z.kinetic + sourceNorm τ (sourceError I n Z).kinetic := by
  rw [mollified_eq_add_sourceError iF n, mollified_eq_add_sourceError iZ n]
  exact ⟨F.ordinary_kinetic_add_le _ hF.kinetic_meas (sourceError_kinetic_meas hI hF iF n),
    Z.weighted_kinetic_add_le _ hZ.kinetic_meas (sourceError_kinetic_meas hI hZ iZ n)⟩

end ChaplyginBlowup.Acoustic
