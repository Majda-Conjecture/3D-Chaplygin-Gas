import ChaplyginBlowup.ProfileEulerianTimeSupport
import ChaplyginBlowup.ProfilePhysicalTransportWeight

/-! Use the actual pullback, with the same closed support, to estimate
the physical time jet in the original weighted cylinder norm. -/

noncomputable section

open Set MeasureTheory Function ContinuousLinearMap
open scoped ContDiff ENNReal
namespace ChaplyginBlowup.Ray

open Acoustic (SpaceTime)
open DerivativeWeight

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]

set_option maxHeartbeats 18000000 in
theorem profile_eulerianTimeJet_physical_le_weight {T : ℝ} (hT : 0 < T) (X Y v : SpaceTime → Space)
    (u : ℝ × (Space × ℝ) → E) {K : Set Space} (hK : IsClosed K)
    {ℓ a R Δ J A r s D H : ℝ} (ha : 0 ≤ a) (hR : 0 < R) (hBall : K ⊆ Metric.closedBall 0 (ℓ/2))
    (hA : 0 ≤ A) (hr : 1 ≤ r) (hs : 0 ≤ s) (hD : 0 ≤ D) (hH : 0 ≤ H)
    {p : ℝ≥0∞} (hp : 1 ≤ p) :
    let I := Icc (0:ℝ) T
    let S := I ×ˢ (univ : Set (Space × ℝ))
    ContDiffOn ℝ ∞ u S →
    ContDiffOn ℝ ∞ X (I ×ˢ (univ : Set Space)) → ContDiffOn ℝ ∞ Y (I ×ˢ (univ : Set Space)) →
    (∀ (t : I) y, HasDerivWithinAt (fun q => X (q,y)) (v (t,X (t,y))) I (t:ℝ)) →
    (∀ (t : I) y, Y (t,X (t,y)) = y) → (∀ (t : I) x, X (t,Y (t,x)) = x) →
    (∀ (t : I) (z : Space × ℝ), z.1 ∉ K → u (t,z) = 0) →
    ∀ (t : I) (j : ℕ) (q : ℝ),
    (∀ y, ‖X (t,y)-y‖ ≤ Δ) → (∀ y, |(fderiv ℝ (fun x => X (t,x)) y).det| ≤ J) →
    (∀ n > 0, ∀ x, ‖iteratedFDeriv ℝ n (fun y => Y (t,y)) x‖ ≤ D*weight n A r) →
    let U (z : ℝ × (Space × ℝ)) := u (z.1,(Y (z.1,z.2.1),z.2.2))
    let Uj (x : Space × ℝ) := iteratedDerivWithin j (fun v => U (v,x)) I t
    let Lj (x : Space × ℝ) := Uj (X (t,x.1),x.2)
    (∀ m, let jet (x : transverseLabelAngleRegion ℓ) :=
      q • orderedWordJet transverseLabelAngleAxis Lj (x:Space × ℝ) m
      MemLp jet p (transverseWeightedLabelAngleMeasure ℓ a R) ∧
      lpNorm jet p (transverseWeightedLabelAngleMeasure ℓ a R) ≤ H*weight m A s) →
    ∀ m, let jet (x : Space × ℝ) := q • orderedWordJet transverseLabelAngleAxis Uj x m
    MemLp jet p (profileCylinderMeasure a R) ∧
      lpNorm jet p (profileCylinderMeasure a R) ≤
        (((1+Δ/R)^(2*a)*J)^(1/p).toReal*H)*weight m A (2*(r*((D+1)*(4*s)+2)*Real.exp A)) := by
  intro I S hu hX hY hPath hYX hXY hZero t j q hDisp hDet hYJet U Uj Lj hNorm
  obtain ⟨_,hPull,_⟩ := profile_eulerianTimeJet_pullback_recurrence hT X Y v u hu hX hY hPath hYX hXY
  have hLj : ContDiff ℝ ∞ Lj := contDiffOn_univ.mp ((hPull j).comp
    (contDiff_const.prodMk contDiff_id).contDiffOn (fun _ _ => ⟨t.property,mem_univ _⟩))
  have hOff := profile_eulerianTimeJet_zero_off_label_support hT X Y v u (hK.prod isClosed_univ)
    hu hX hY hPath hYX hXY (fun t z hz => hZero t z (fun h => hz ⟨h,mem_univ _⟩))
  have hLjOff (z : Space × ℝ) (hz : z.1 ∉ K) : Lj z = 0 :=
    hOff j t (X (t,z.1)) z.2 (by rw [hYX t z.1]; exact fun hz' => hz hz'.1)
  have hYt : ContDiff ℝ ∞ (fun x => Y (t,x)) := contDiffOn_univ.mp
    (hY.comp (contDiff_const.prodMk contDiff_id).contDiffOn (fun _ _ => ⟨t.property,mem_univ _⟩))
  have hXt : ContDiff ℝ 1 (fun x => X (t,x)) := contDiffOn_univ.mp
    ((hX.of_le (by simp)).comp (contDiff_const.prodMk contDiff_id).contDiffOn (fun _ _ => ⟨t.property,mem_univ _⟩))
  have hSmul {F : Space × ℝ → E} (hF : ContDiff ℝ ∞ F) (m : ℕ) (x : Space × ℝ) :
      orderedWordJet transverseLabelAngleAxis (fun z => q • F z) x m =
        q • orderedWordJet transverseLabelAngleAxis F x m := by
    let L := q • ContinuousLinearMap.id ℝ E
    apply PiLp.ext
    intro w
    exact orderedDerivative_map isOpen_univ (List.ofFn (transverseLabelAngleAxis ∘ w)) L hF.contDiffOn (mem_univ x)
  let F (x : Space × ℝ) := q • Lj x
  have hF : ContDiff ℝ ∞ F := hLj.const_smul q
  have hFLp (m : ℕ) :
      MemLp (fun x : transverseLabelAngleRegion ℓ => orderedWordJet transverseLabelAngleAxis F (x:Space × ℝ) m)
        p (transverseWeightedLabelAngleMeasure ℓ a R) ∧
      lpNorm (fun x : transverseLabelAngleRegion ℓ => orderedWordJet transverseLabelAngleAxis F (x:Space × ℝ) m)
        p (transverseWeightedLabelAngleMeasure ℓ a R) ≤ H*weight m A s := by
    simpa only [F,hSmul hLj] using hNorm m
  obtain ⟨_,_,_,hPhysical⟩ := physicalProfile_of_inverseFlow_zeroExtension_le_weight (ℓ := ℓ)
    hYt hXt (hYX t) (hXY t) ha hR hDisp hDet hA hr hs hD hH hYJet isOpen_univ hK hBall
    (subset_univ _) (subset_univ _) F hF.contDiffOn
    (fun x _ hx => by rw [show F x = q • Lj x from rfl,hLjOff x hx,smul_zero]) hp hFLp
  have hEq : (univ : Set (Space × ℝ)).indicator F ∘ Prod.map (fun x => Y (t,x)) (id : ℝ → ℝ) =
      fun z => q • Uj z := by
    funext z
    simp only [indicator_univ,Function.comp_apply]
    change q • Uj (X (t,Y (t,z.1)),z.2) = q • Uj z
    rw [hXY t z.1]
  have hUjEq : Uj = Lj ∘ Prod.map (fun x => Y (t,x)) (id : ℝ → ℝ) := by
    funext z
    change Uj z = Uj (X (t,Y (t,z.1)),z.2)
    rw [hXY t z.1]
  have hUj : ContDiff ℝ ∞ Uj := hUjEq.symm ▸ hLj.comp ((hYt.comp contDiff_fst).prodMk contDiff_snd)
  intro m
  simpa only [hEq,hSmul hUj] using hPhysical m

end ChaplyginBlowup.Ray
