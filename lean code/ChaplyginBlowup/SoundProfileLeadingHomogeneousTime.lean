import ChaplyginBlowup.SoundProfileClosedTransverseMixedWeight
import ChaplyginBlowup.ProfileMixedWordBilinearWeight

/-! Recover finite time grades of the same leading transverse profile
from its homogeneous Gram equation and its spatial zero-time grade. -/

noncomputable section

open Set MeasureTheory
open scoped ContDiff ENNReal

namespace ChaplyginBlowup.Acoustic

open Ray TimeSobolev DerivativeWeight

variable {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E]

set_option maxHeartbeats 16000000 in
theorem exists_leadingProfile_physicalTimeWords_of_homogeneousTrace :
    ∃ Cshift : ℝ, 0 < Cshift ∧
    ∀ {T ℓ w R Δ Jdet A r s D C CQ Cb Hb θ : ℝ} (hT : 0 < T)
      {O K : Set Space} (_ : IsOpen O) (_ : IsClosed K) (_ : K ⊆ O)
      (_ : K ⊆ Metric.closedBall 0 (ℓ/2)) (_ : transverseLabelAngleRegion ℓ ⊆ O ×ˢ (univ : Set ℝ))
      (X Y v : SpaceTime → Space) (a : SpaceTime → Space) (f : ℝ → ℝ)
      (Q : Space → Trace T (E →L[ℝ] Space)) (B : (Space × ℝ) → Trace T (E →L[ℝ] E))
      (W : (Space × ℝ) → Trace T E),
      0 ≤ w → 0 < R → 0 ≤ A → 1 ≤ r → 1 ≤ s → 0 ≤ D → 0 ≤ C → 0 ≤ CQ →
      0 ≤ Cb → 0 ≤ Hb → 0 < θ → θ ≤ 1 → ∀ {p : ℝ≥0∞}, 1 ≤ p →
      let I := Icc (0:ℝ) T
      let S := I ×ˢ (univ : Set Space)
      let O' := O ×ˢ (univ : Set ℝ)
      let S' := I ×ˢ O'
      let Qf (z : ℝ × (Space × ℝ)) := traceExtension hT.le (Q z.2.1) z.1
      let Bf (z : ℝ × (Space × ℝ)) := traceExtension hT.le (B z.2) z.1
      let Wf (z : ℝ × (Space × ℝ)) := traceExtension hT.le (W z.2) z.1
      let ν := transverseWeightedLabelAngleMeasure ℓ w R
      let d := transverseLabelAngleAxis
      ContDiffOn ℝ ∞ Qf S' → ContDiffOn ℝ ∞ Bf S' → ContDiffOn ℝ ∞ Wf S' →
      ContDiffOn ℝ ∞ X S → ContDiffOn ℝ ∞ Y S → ContDiffOn ℝ ∞ v S →
      (∀ (t : I) y, HasDerivWithinAt (fun u => X (u,y)) (v (t,X (t,y))) I (t:ℝ)) →
      (∀ (t : I) y, Y (t,X (t,y)) = y) → (∀ (t : I) x, X (t,Y (t,x)) = x) →
      (∀ x ∈ O', ∀ t : I, HasDerivWithinAt (traceExtension hT.le (W x)) (B x t (W x t)) I (t:ℝ)) →
      (∀ y ∈ O, ∀ (t : I) β, f β • a (t,X (t,y)) = Qf (t,(y,β)) (Wf (t,(y,β)))) →
      (∀ (t : I) y, y ∉ K → a (t,X (t,y)) = 0) →
      ∀ (t : I) (N : ℕ) (q : ℝ),
      (∀ y, ‖X (t,y)-y‖ ≤ Δ) → (∀ y, |(fderiv ℝ (fun x => X (t,x)) y).det| ≤ Jdet) →
      (∀ n > 0, ∀ x, ‖iteratedFDeriv ℝ n (fun y => Y (t,y)) x‖ ≤ D*weight n A r) →
      let adv (z : ℝ × (Space × ℝ)) : Space × ℝ :=
        ((fderiv ℝ (fun x => Y (z.1,x)) (X (z.1,z.2.1))) (v (z.1,X (z.1,z.2.1))),0)
      (∀ j < N, ∀ m (x : transverseLabelAngleRegion ℓ),
        ‖orderedWordJet d (profileSlabTimeSlice T adv j t) x.val m‖ ≤ C*weight m A s) →
      (∀ j ≤ N, ∀ m (x : transverseLabelAngleRegion ℓ),
        ‖orderedWordJet d (profileSlabTimeSlice T Qf j t) x.val m‖ ≤ CQ*weight m A s) →
      (∀ j < N, ∀ m (x : transverseLabelAngleRegion ℓ),
        ‖orderedWordJet d (profileSlabTimeSlice T Bf j t) x.val m‖ ≤ Cb*weight m A s) →
      (∀ m, let J (x : transverseLabelAngleRegion ℓ) := profileSlabTimeWordJet d q Wf 0 t m x.val
        MemLp J p ν ∧ lpNorm J p ν ≤ Hb*weight m A s) →
      let HW := Hb*(1+3*Cb*(2:ℝ)^N)^N
      let A' : ℕ → ℝ := Nat.rec A (fun _ b => b+θ*(1+b))
      let R' : ℕ → ℝ := Nat.rec s (fun _ r => 8*r)
      let L (j : ℕ) := 4*R' j*Real.exp (Cshift*(1+A' j)*2^16*(θ⁻¹)^15)
      let HJ : ℕ → ℝ := Nat.rec ((2:ℝ)^N*(3*CQ*HW)) (fun j h => h*(1+(2:ℝ)^N*(3*C*L j)))
      let U (z : ℝ × (Space × ℝ)) := f z.2.2 • a (z.1,z.2.1)
      ∀ j ≤ N, ∀ m,
        let J := profileSlabTimeWordJet d q U j t m
        MemLp J p (profileCylinderMeasure w R) ∧
        lpNorm J p (profileCylinderMeasure w R) ≤ (((1+Δ/R)^(2*w)*Jdet)^(1/p).toReal*HJ j)*
          weight m (A' j) (2*(r*((D+1)*(4*R' j)+2)*Real.exp (A' j))) := by
  obtain ⟨Cshift,hCshift,hTime⟩ := exists_closedTransverse_physicalTimeWeight_of_frameTrace (E := E)
  refine ⟨Cshift,hCshift,?_⟩
  intro T ℓ w R Δ Jdet A r s D C CQ Cb Hb θ hT O K hO hK hKO hBall hRegion X Y v a f Q B W
    hw hR hA hr hs hD hC hCQ hCb hHb hθ hθ₁ p hp I S O' S' Qf Bf Wf ν d
    hQ hB hW hX hY hv hPath hYX hXY hRate hRead hOff t N q hDisp hDet hYJet adv hAdv hQJet hBJet hBase
    HW A' R' L HJ U
  let κ (z : SpaceTime × ℝ) := f z.2 • a z.1
  let force (_ : Space × ℝ) : Trace T E := 0
  let F (z : ℝ × (Space × ℝ)) := traceExtension hT.le (force z.2) z.1
  have hF₀ : F = 0 := by
    funext z
    change (0:Trace T E) _ = 0
    simp
  have hF : ContDiffOn ℝ ∞ F S' := hF₀.symm ▸ contDiffOn_const
  have hForce (j : ℕ) (_ : j < N) (m : ℕ) :
      let J (x : transverseLabelAngleRegion ℓ) := profileSlabTimeWordJet d q F j t m x.val
      MemLp J p ν ∧ lpNorm J p ν ≤ 0*weight m A s := by
    have hZero : (fun x : transverseLabelAngleRegion ℓ => profileSlabTimeWordJet d q F j t m x.val) = 0 := by
      funext x
      simp only [hF₀,Pi.zero_apply]
      have hSlice : profileSlabTimeSlice T (0 : ℝ × (Space × ℝ) → E) j t = 0 := by
        funext y
        simp [profileSlabTimeSlice]
      change q • orderedWordJet d (profileSlabTimeSlice T (0 : ℝ × (Space × ℝ) → E) j t) x.val m = 0
      rw [hSlice]
      apply PiLp.ext
      intro z
      change q • orderedDerivative (List.ofFn (d ∘ z)) (fun _ => (0:E)) x.val = 0
      rw [orderedDerivative_zero,Pi.zero_apply,smul_zero]
    rw [hZero,zero_mul]
    change MemLp (0 : transverseLabelAngleRegion ℓ → FiniteL2Array (Fin m → Fin 4) E) p ν ∧
      lpNorm (0 : transverseLabelAngleRegion ℓ → FiniteL2Array (Fin m → Fin 4) E) p ν ≤ 0
    rw [lpNorm_zero]
    exact ⟨MemLp.zero,le_rfl⟩
  have hTime' := hTime (ℓ := ℓ) (w := w) (R := R) (Fb := 0) hT hO hK hKO hBall hRegion
    X Y v κ Q B force W hw hR hA hr hs hD hC hCQ hCb le_rfl hHb hθ hθ₁ hp hQ hB hF hW
    hX hY hv hPath hYX hXY (fun x hx t' => by simpa only [force,ContinuousMap.zero_apply,add_zero] using hRate x hx t')
    hRead (fun t' y hy β => by change f β • a (t',X (t',y)) = 0; rw [hOff t' y hy,smul_zero])
    t N q hDisp hDet hYJet hAdv hQJet hBJet hForce hBase
  intro j hj m J
  have hSame : J = fun x : Space × ℝ => q • orderedWordJet transverseLabelAngleAxis
      (fun y => iteratedDerivWithin j (fun u => κ ((u,y.1),y.2)) (Icc 0 T) t) x m := rfl
  rw [hSame]
  simpa only [zero_add] using hTime' j hj m

end ChaplyginBlowup.Acoustic
