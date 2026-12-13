import ChaplyginBlowup.SoundProfileClosedTransverseTimeReadout
import ChaplyginBlowup.TransverseFiniteTimeGrades

/-! The finite history time recurrence and the physical frame estimate
apply to the same transverse solve. The comparison amplitude is fixed
once the actual time slice has been differentiated. -/

noncomputable section

open Set MeasureTheory
open scoped ContDiff ENNReal

namespace ChaplyginBlowup.Acoustic

open Ray TimeSobolev DerivativeWeight

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]

set_option backward.isDefEq.respectTransparency false in
set_option maxHeartbeats 29000000 in
theorem exists_closedTransverse_physicalTimeWeight_of_frameTrace : ∃ Cshift : ℝ, 0 < Cshift ∧
    ∀ {T ℓ w R Δ Jdet A r s D C CQ Cb Fb Hb θ : ℝ} (hT : 0 < T)
      {O K : Set Space} (_ : IsOpen O) (_ : IsClosed K) (_ : K ⊆ O)
      (_ : K ⊆ Metric.closedBall 0 (ℓ/2)) (_ : transverseLabelAngleRegion ℓ ⊆ O ×ˢ (univ : Set ℝ))
      (X Y v : SpaceTime → Space) (κ : SpaceTime × ℝ → Space)
      (Q : Space → Trace T (E →L[ℝ] Space)) (B : (Space × ℝ) → Trace T (E →L[ℝ] E))
      (f W : (Space × ℝ) → Trace T E),
      0 ≤ w → 0 < R → 0 ≤ A → 1 ≤ r → 1 ≤ s → 0 ≤ D → 0 ≤ C → 0 ≤ CQ →
      0 ≤ Cb → 0 ≤ Fb → 0 ≤ Hb → 0 < θ → θ ≤ 1 → ∀ {p : ℝ≥0∞}, 1 ≤ p →
      let I := Icc (0:ℝ) T
      let S := I ×ˢ (univ : Set Space)
      let O' := O ×ˢ (univ : Set ℝ)
      let S' := I ×ˢ O'
      let Qf (z : ℝ × (Space × ℝ)) := traceExtension hT.le (Q z.2.1) z.1
      let Bf (z : ℝ × (Space × ℝ)) := traceExtension hT.le (B z.2) z.1
      let Ff (z : ℝ × (Space × ℝ)) := traceExtension hT.le (f z.2) z.1
      let Wf (z : ℝ × (Space × ℝ)) := traceExtension hT.le (W z.2) z.1
      let ν := transverseWeightedLabelAngleMeasure ℓ w R
      ContDiffOn ℝ ∞ Qf S' → ContDiffOn ℝ ∞ Bf S' → ContDiffOn ℝ ∞ Ff S' → ContDiffOn ℝ ∞ Wf S' →
      ContDiffOn ℝ ∞ X S → ContDiffOn ℝ ∞ Y S → ContDiffOn ℝ ∞ v S →
      (∀ (t : I) y, HasDerivWithinAt (fun q => X (q,y)) (v (t,X (t,y))) I (t:ℝ)) →
      (∀ (t : I) y, Y (t,X (t,y)) = y) → (∀ (t : I) x, X (t,Y (t,x)) = x) →
      (∀ x ∈ O', ∀ t : I, HasDerivWithinAt (traceExtension hT.le (W x)) (B x t (W x t)+f x t) I (t:ℝ)) →
      (∀ y ∈ O, ∀ (t : I) β, κ ((t,X (t,y)),β) = Qf (t,(y,β)) (Wf (t,(y,β)))) →
      (∀ (t : I) y, y ∉ K → ∀ β, κ ((t,X (t,y)),β) = 0) →
      ∀ (t : I) (N : ℕ) (q : ℝ),
      (∀ y, ‖X (t,y)-y‖ ≤ Δ) → (∀ y, |(fderiv ℝ (fun x => X (t,x)) y).det| ≤ Jdet) →
      (∀ n > 0, ∀ x, ‖iteratedFDeriv ℝ n (fun y => Y (t,y)) x‖ ≤ D*weight n A r) →
      let a (z : ℝ × (Space × ℝ)) : Space × ℝ :=
        ((fderiv ℝ (fun x => Y (z.1,x)) (X (z.1,z.2.1))) (v (z.1,X (z.1,z.2.1))),0)
      let aJ (j : ℕ) (x : Space × ℝ) := iteratedDerivWithin j (fun u => a (u,x)) I t
      let qJ (j : ℕ) (x : Space × ℝ) := iteratedDerivWithin j (fun u => Qf (u,x)) I t
      let bJ (j : ℕ) (x : Space × ℝ) := iteratedDerivWithin j (fun u => Bf (u,x)) I t
      let fJ (j : ℕ) (x : Space × ℝ) := iteratedDerivWithin j (fun u => Ff (u,x)) I t
      let wJ (j : ℕ) (x : Space × ℝ) := iteratedDerivWithin j (fun u => Wf (u,x)) I t
      let jet (z : Space × ℝ → E) (m : ℕ) (x : transverseLabelAngleRegion ℓ) :=
        q • orderedWordJet transverseLabelAngleAxis z (x:Space × ℝ) m
      (∀ j < N, ∀ m (x : transverseLabelAngleRegion ℓ),
        ‖orderedWordJet transverseLabelAngleAxis (aJ j) (x:Space × ℝ) m‖ ≤ C*weight m A s) →
      (∀ j ≤ N, ∀ m (x : transverseLabelAngleRegion ℓ),
        ‖orderedWordJet transverseLabelAngleAxis (qJ j) (x:Space × ℝ) m‖ ≤ CQ*weight m A s) →
      (∀ j < N, ∀ m (x : transverseLabelAngleRegion ℓ),
        ‖orderedWordJet transverseLabelAngleAxis (bJ j) (x:Space × ℝ) m‖ ≤ Cb*weight m A s) →
      (∀ j < N, ∀ m, MemLp (jet (fJ j) m) p ν ∧ lpNorm (jet (fJ j) m) p ν ≤ Fb*weight m A s) →
      (∀ m, MemLp (jet (wJ 0) m) p ν ∧ lpNorm (jet (wJ 0) m) p ν ≤ Hb*weight m A s) →
      let HW := (Fb+Hb)*(1+3*Cb*(2:ℝ)^N)^N
      let A' : ℕ → ℝ := Nat.rec A (fun _ b => b+θ*(1+b))
      let R' : ℕ → ℝ := Nat.rec s (fun _ r => 8*r)
      let L (j : ℕ) := 4*R' j*Real.exp (Cshift*(1+A' j)*2^16*(θ⁻¹)^15)
      let HJ : ℕ → ℝ := Nat.rec ((2:ℝ)^N*(3*CQ*HW)) (fun j h => h*(1+(2:ℝ)^N*(3*C*L j)))
      let kj (j : ℕ) (x : Space × ℝ) := iteratedDerivWithin j (fun u => κ ((u,x.1),x.2)) I t
      ∀ j ≤ N, ∀ m, let kjet (x : Space × ℝ) := q • orderedWordJet transverseLabelAngleAxis (kj j) x m
      MemLp kjet p (profileCylinderMeasure w R) ∧
      lpNorm kjet p (profileCylinderMeasure w R) ≤ (((1+Δ/R)^(2*w)*Jdet)^(1/p).toReal*HJ j)*
        weight m (A' j) (2*(r*((D+1)*(4*R' j)+2)*Real.exp (A' j))) := by
  obtain ⟨Cshift,hCshift,hPhys⟩ := exists_profile_physicalFrameTimeJets_le_weight (E := E) (V := Space)
  refine ⟨Cshift,hCshift,?_⟩
  intro T ℓ w R Δ Jdet A r s D C CQ Cb Fb Hb θ hT O K hO hK hKO hBall hRegion X Y v κ Q B f W
    hw hR hA hr hs hD hC hCQ hCb hFb hHb hθ hθ₁ p hp I S O' S' Qf Bf Ff Wf ν
    hQ hB hF hW hX hY hv hFlow hYX hXY hRate hRead hOff t N q hDisp hDet hYJet a aJ qJ bJ fJ wJ jet
    hAJet hQJet hBJet hFJet hWBase HW A' R' L HJ kj
  have hOpen : IsOpen O' := hO.prod isOpen_univ
  have hClose : K ×ˢ (univ : Set ℝ) ⊆ O' := prod_mono hKO Subset.rfl
  have hWAll := normalizedTransverse_finiteTimeGrades_le_weight (ν := ν) hp hT hOpen
    (Subtype.val : transverseLabelAngleRegion ℓ → Space × ℝ) continuous_subtype_val
    (fun x => hRegion x.property) transverseLabelAngleAxis B f W hRate N t q hA (zero_le_one.trans hs) hCb hFb hHb
    hB hF hW hBJet hFJet hWBase
  have hGrow : 1 ≤ 1+3*Cb*(2:ℝ)^N := le_add_of_nonneg_right (by positivity)
  have hHW : 0 ≤ HW := by dsimp only [HW]; positivity
  have hWJet (j : ℕ) (hj : j ≤ N) (m : ℕ) : MemLp (jet (wJ j) m) p ν ∧
      lpNorm (jet (wJ j) m) p ν ≤ HW*weight m A s := by
    obtain ⟨hLp,hN⟩ := hWAll j hj m
    exact ⟨hLp,hN.trans (mul_le_mul_of_nonneg_right
      (mul_le_mul_of_nonneg_left (pow_le_pow_right₀ hGrow hj) (add_nonneg hFb hHb)) (by unfold weight; positivity))⟩
  have hFrameOff (t : I) (z : Space × ℝ) (hz : z ∈ O') (hzo : z.1 ∉ K) : Qf (t,z) (Wf (t,z)) = 0 :=
    (hRead z.1 hz.1 t z.2).symm.trans (hOff t z.1 hzo z.2)
  have hBound := hPhys hT X Y v hOpen hK hBall hClose hRegion Qf Wf
    hw hR hA hr hs hD hC hCQ hHW hθ hθ₁ hp hQ hW hX hY hv hFlow hYX hXY hFrameOff
    t N q hDisp hDet hYJet hAJet hQJet hWJet
  let U (z : ℝ × (Space × ℝ)) := ((univ : Set ℝ) ×ˢ O').indicator
    (fun y : ℝ × (Space × ℝ) => Qf y (Wf y)) (z.1,(Y (z.1,z.2.1),z.2.2))
  have hEq (j : ℕ) : kj j = fun x => iteratedDerivWithin j (fun r => U (r,x)) I t :=
    closedTransverse_timeSlices_eq_supportedFrameProduct hKO X Y κ Qf Wf hXY hRead hOff j t
  intro j hj m
  change MemLp (fun x => q • orderedWordJet transverseLabelAngleAxis (kj j) x m) p (profileCylinderMeasure w R) ∧
    lpNorm (fun x => q • orderedWordJet transverseLabelAngleAxis (kj j) x m) p (profileCylinderMeasure w R) ≤ _
  rw [hEq j]
  exact hBound j hj m

end ChaplyginBlowup.Acoustic
