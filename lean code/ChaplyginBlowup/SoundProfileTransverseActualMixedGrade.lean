import ChaplyginBlowup.SoundProfileTransverseGramTimeData
import ChaplyginBlowup.SoundProfileClosedTransverseMixedWeight

/-! The one-sided finite mixed time estimates of the supported physical
profile follow by differentiating the actual Gram equation and returning
through the same particle flow. -/

noncomputable section

open Set MeasureTheory ContinuousLinearMap
open scoped ContDiff ENNReal

namespace ChaplyginBlowup.Acoustic

open Ray TimeSobolev Variational DerivativeWeight

variable {E : Type} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [CompleteSpace E] [FiniteDimensional ℝ E]

set_option maxHeartbeats 12500000 in
theorem exists_closedProfile_transversePhysicalMixed_of_actualTrace : ∃ Cshift : ℝ, 0 < Cshift ∧
    ∀ {T ℓ w Rw Δ Jdet A r s D C CQ Cb Cp Cf Hb θ p α Kf : ℝ} (hT : 0 < T)
      {O K : Set Space} (_ : IsOpen O) (_ : IsClosed K) (_ : K ⊆ O)
      (_ : K ⊆ Metric.closedBall 0 (ℓ/2)) (_ : transverseLabelAngleRegion ℓ ⊆ O ×ˢ (univ : Set ℝ))
      (X Y v b : SpaceTime → Space) (c : SpaceTime → ℝ) (ell σ : SpaceTime × ℝ → ℝ)
      (G : SoundProfile) (κ : SpaceTime × ℝ → Space)
      (Q Q₁ : Space → Trace T (E →L[ℝ] Space)) (f : Space × ℝ → Trace T Space)
      (W : Space × ℝ → Trace T E) (g : Trace T ℝ),
      0 ≤ w → 0 < Rw → 0 ≤ A → 1 ≤ r → 1 ≤ s → 0 ≤ D → 0 ≤ C → 0 ≤ CQ →
      0 ≤ Cb → 0 ≤ Cp → 0 ≤ Cf → 0 ≤ Hb → 0 < θ → θ ≤ 1 → 0 < Kf → ∀ {e : ℝ≥0∞}, 1 ≤ e →
      let I := Icc (0:ℝ) T
      let S := I ×ˢ (univ : Set Space)
      let O' := O ×ˢ (univ : Set ℝ)
      let S' := I ×ˢ O'
      let Qf (z : ℝ × (Space × ℝ)) := traceExtension hT.le (Q z.2.1) z.1
      let Q₁f (z : ℝ × (Space × ℝ)) := traceExtension hT.le (Q₁ z.2.1) z.1
      let P (z : ℝ × (Space × ℝ)) := (Ring.inverse (gramOperator (Qf z))).comp (Qf z).adjoint
      let Bf (z : ℝ × (Space × ℝ)) := -(2:ℝ) • (P z).comp (Q₁f z)
      let F (z : ℝ × (Space × ℝ)) := profileTransverseSpatialInput p v b c ell σ G ((z.1,X (z.1,z.2.1)),z.2.2)
      let Wf (z : ℝ × (Space × ℝ)) := traceExtension hT.le (W z.2) z.1
      let ν := transverseWeightedLabelAngleMeasure ℓ w Rw
      let d := transverseLabelAngleAxis
      ContDiffOn ℝ ∞ Q O → ContDiffOn ℝ ∞ Q₁ O → ContDiffOn ℝ ∞ f O' → ContDiffOn ℝ ∞ W O' →
      ContDiffOn ℝ ∞ Qf S' → ContDiffOn ℝ ∞ Q₁f S' → ContDiffOn ℝ ∞ P S' →
      ContDiffOn ℝ ∞ F (I ×ˢ (univ : Set (Space × ℝ))) →
      ContDiffOn ℝ ∞ X S → ContDiffOn ℝ ∞ Y S → ContDiffOn ℝ ∞ v S →
      (∀ (t : I) y, HasDerivWithinAt (fun u => X (u,y)) (v (t,X (t,y))) I (t:ℝ)) →
      (∀ (t : I) y, Y (t,X (t,y)) = y) → (∀ (t : I) x, X (t,Y (t,x)) = x) →
      (∀ x ∈ O', ∀ t : I, ∀ u, ‖u‖ ≤ Kf*‖Q x.1 t u‖) →
      (∀ x ∈ O', ∀ t : I, f x t = -F (t,x)) →
      (∀ x ∈ O', ∀ t : I, HasDerivWithinAt (traceExtension hT.le (W x))
        (Bf (t,x) (W x t)+P (t,x) (f x t)) I (t:ℝ)) →
      (∀ y ∈ O, ∀ (t : I) β, κ ((t,X (t,y)),β) = Qf (t,(y,β)) (Wf (t,(y,β)))) →
      (∀ (t : I) y, y ∉ K → ∀ β, κ ((t,X (t,y)),β) = 0) →
      ∀ (t : I) (N : ℕ),
      (∀ y, ‖X (t,y)-y‖ ≤ Δ) → (∀ y, |(fderiv ℝ (fun x => X (t,x)) y).det| ≤ Jdet) →
      (∀ n > 0, ∀ x, ‖iteratedFDeriv ℝ n (fun y => Y (t,y)) x‖ ≤ D*weight n A r) →
      let V (z : ℝ × (Space × ℝ)) : Space × ℝ :=
        ((fderiv ℝ (fun x => Y (z.1,x)) (X (z.1,z.2.1))) (v (z.1,X (z.1,z.2.1))),0)
      let q := (α*g t)⁻¹
      (∀ j < N, ∀ m (x : transverseLabelAngleRegion ℓ),
        ‖orderedWordJet d (profileSlabTimeSlice T V j t) x.val m‖ ≤ C*weight m A s) →
      (∀ j ≤ N, ∀ m (x : transverseLabelAngleRegion ℓ),
        ‖orderedWordJet d (profileSlabTimeSlice T Qf j t) x.val m‖ ≤ CQ*weight m A s) →
      (∀ j < N, ∀ m (x : transverseLabelAngleRegion ℓ),
        ‖orderedWordJet d (profileSlabTimeSlice T Bf j t) x.val m‖ ≤ Cb*weight m A s ∧
        ‖orderedWordJet d (profileSlabTimeSlice T P j t) x.val m‖ ≤ Cp*weight m A s) →
      (∀ j < N, ∀ m, let jet (x : transverseLabelAngleRegion ℓ) := profileSlabTimeWordJet d q F j t m x.val;
        MemLp jet e ν ∧ lpNorm jet e ν ≤ Cf*weight m A s) →
      (∀ m, let jet (x : transverseLabelAngleRegion ℓ) := profileSlabTimeWordJet d q Wf 0 t m x.val;
        MemLp jet e ν ∧ lpNorm jet e ν ≤ Hb*weight m A s) →
      let Fb := (2:ℝ)^N*(3*Cp*Cf)
      let HW := (Fb+Hb)*(1+3*Cb*(2:ℝ)^N)^N
      let A' : ℕ → ℝ := Nat.rec A (fun _ b => b+θ*(1+b))
      let R' : ℕ → ℝ := Nat.rec s (fun _ r => 8*r)
      let L (j : ℕ) := 4*R' j*Real.exp (Cshift*(1+A' j)*2^16*(θ⁻¹)^15)
      let HJ : ℕ → ℝ := Nat.rec ((2:ℝ)^N*(3*CQ*HW)) (fun j h => h*(1+(2:ℝ)^N*(3*C*L j)))
      let k (z : ℝ × (Space × ℝ)) := κ ((z.1,z.2.1),z.2.2)
      ∀ j ≤ N, ∀ m, let jet := profileSlabTimeWordJet d q k j t m;
        MemLp jet e (profileCylinderMeasure w Rw) ∧
        lpNorm jet e (profileCylinderMeasure w Rw) ≤ (((1+Δ/Rw)^(2*w)*Jdet)^(1/e).toReal*HJ j)*
          weight m (A' j) (2*(r*((D+1)*(4*R' j)+2)*Real.exp (A' j))) := by
  obtain ⟨Cshift,hCshift,hMixed⟩ := exists_closedTransverse_physicalTimeWeight_of_frameTrace (E := E)
  refine ⟨Cshift,hCshift,?_⟩
  intro T ℓ w Rw Δ Jdet A r s D C CQ Cb Cp Cf Hb θ p α Kf hT O K hO hK hKO hBall hRegion
    X Y v b c ell σ G κ Q Q₁ f W g hw hRw hA hr hs hD hC hCQ hCb hCp hCf hHb hθ hθ₁ hKf e he
    I S O' S' Qf Q₁f P Bf F Wf ν d hQ hQ₁ hf hW hQf hQ₁f hP hF hX hY hv hPath hYX hXY
    hFiber hFRead hRate hκ hOff t N hDisp hDet hYJet V q hVJet hQJet hCoeff hForce hBase
    Fb HW A' R' L HJ k
  obtain ⟨B,fP,hBf,hFf,hWf,_,hODE,hJets⟩ := closedProfile_exists_gramTimeData_of_actualForce
    (ℓ := ℓ) (w := w) (Rw := Rw) hT hA (zero_le_one.trans hs) he hO hRegion X v b c ell σ G
    Q Q₁ f W hKf t N q Cb Cp Cf hCp hCf hQ hQ₁ hf hW hQf hQ₁f hP hF hFiber hFRead hRate hCoeff hForce
  exact hMixed hT hO hK hKO hBall hRegion X Y v κ Q B fP W hw hRw hA hr hs hD hC hCQ hCb
    (show 0 ≤ Fb from mul_nonneg (by positivity) (mul_nonneg (mul_nonneg (by norm_num) hCp) hCf))
    hHb hθ hθ₁ he hQf hBf hFf hWf hX hY hv hPath hYX hXY hODE hκ hOff t N q hDisp hDet hYJet
    hVJet hQJet (fun j hj m x => (hJets j hj m).1 x) (fun j hj m => (hJets j hj m).2) hBase

end ChaplyginBlowup.Acoustic
