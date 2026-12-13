import ChaplyginBlowup.ProfileLagrangianUniformLabelWeight
import ChaplyginBlowup.NormalizedTransverseSpatialForceWeight
import ChaplyginBlowup.SoundProfileStageInputWidening

/-! The zero-time-grade budget of the same leading Gram coordinate comes
from the original physical wave by pullback and Gram multiplication. -/

noncomputable section

open Set MeasureTheory ContinuousLinearMap
open scoped ContDiff ENNReal

namespace ChaplyginBlowup.Acoustic

open Ray TimeSobolev Variational DerivativeWeight

private theorem realRec_zero (x : ℝ) (step : ℕ → ℝ → ℝ) :
    Nat.rec (motive := fun _ => ℝ) x step 0 = x := rfl

set_option maxHeartbeats 11000000 in
/-- Pull the physical leading wave back at the same slice time, then take
its actual Gram coordinate. The normalization stays outside the jets. -/
theorem leadingProfile_labelCoordinate_zeroGrade {T ℓ w R Δ J A r ρ D Aₚ rₚ H C : ℝ}
    (hT : 0 < T) {p : ℝ≥0∞} (hp : 1 ≤ p)
    (hw : 0 ≤ w) (hR : 0 < R) (hA : 0 ≤ A) (hr : 1 ≤ r) (hρ : 1 ≤ ρ) (hD : 0 ≤ D)
    (hrₚ : 0 ≤ rₚ) (hH : 0 ≤ H) (hC : 0 ≤ C)
    {E : Type} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [CompleteSpace E]
    {O : Set Space} (hO : IsOpen O) (hRegion : transverseLabelAngleRegion ℓ ⊆ O ×ˢ (univ : Set ℝ))
    (X Y v a : SpaceTime → Space) (f : ℝ → ℝ) (Q : Space → Trace T (E →L[ℝ] Space))
    (W : (Space × ℝ) → Trace T E) (t : Icc (0:ℝ) T) (q : ℝ) :
    let I := Icc (0:ℝ) T
    let S := I ×ˢ (univ : Set Space)
    let Λ := I ×ˢ (univ : Set (Space × ℝ))
    let Dₗ := O ×ˢ (univ : Set ℝ)
    let Λₗ := I ×ˢ Dₗ
    let d := transverseLabelAngleAxis
    let F (z : ℝ × (Space × ℝ)) := f z.2.2 • a (z.1,z.2.1)
    let G (z : ℝ × (Space × ℝ)) := F (z.1,(X (z.1,z.2.1),z.2.2))
    let Qf (z : ℝ × (Space × ℝ)) := traceExtension hT.le (Q z.2.1) z.1
    let P (z : ℝ × (Space × ℝ)) := (Ring.inverse (gramOperator (Qf z))).comp (Qf z).adjoint
    let Wf (z : ℝ × (Space × ℝ)) := traceExtension hT.le (W z.2) z.1
    let μ := profileCylinderMeasure w R
    let ν := transverseWeightedLabelAngleMeasure ℓ w R
    let rₗ := 2*(ρ*((D+1)*(4*r)+2)*Real.exp A)
    let Hₗ := ((1+Δ/R)^(2*w)*J)^(1/p).toReal * H
    ContDiffOn ℝ ∞ X S → ContDiffOn ℝ ∞ Y S → ContDiffOn ℝ ∞ v S → ContDiffOn ℝ ∞ F Λ →
    (∀ (s : I) y, HasDerivWithinAt (fun u => X (u,y)) (v (s,X (s,y))) I (s:ℝ)) →
    (∀ (s : I) y, Y (s,X (s,y)) = y) → (∀ (s : I) x, X (s,Y (s,x)) = x) →
    (∀ x, ‖Y (t,x)-x‖ ≤ Δ) → (∀ x, |(fderiv ℝ (fun y => Y (t,y)) x).det| ≤ J) →
    (∀ m > 0, ∀ y, ‖iteratedFDeriv ℝ m (fun x => X (t,x)) y‖ ≤ D*weight m A ρ) →
    ContDiffOn ℝ ∞ P Λₗ → EqOn Wf (fun z => P z (G z)) Λₗ →
    (∀ m (x : transverseLabelAngleRegion ℓ),
      ‖orderedWordJet d (profileSlabTimeSlice T P 0 t) x.val m‖ ≤ C*weight m Aₚ rₚ) →
    (∀ m, let U := profileSlabTimeWordJet d q F 0 t m
      MemLp U p μ ∧ lpNorm U p μ ≤ H*weight m A r) →
    0 ≤ Hₗ ∧ 0 ≤ rₗ ∧ ∀ m,
      let U (x : transverseLabelAngleRegion ℓ) := profileSlabTimeWordJet d q Wf 0 t m x.val
      MemLp U p ν ∧ lpNorm U p ν ≤ (3*C*Hₗ)*weight m (max A Aₚ) (max rₗ rₚ) := by
  intro I S Λ Dₗ Λₗ d F G Qf P Wf μ ν rₗ Hₗ hX hY hv hF hPath hYX hXY hDisp hDet hXJet hP hRead hPJet hFJet
  obtain ⟨_,_,hPull⟩ := exists_profile_lagrangianTimeJet_uniformLabel_le_weight (E := Space)
  have hLabel := hPull (ℓ := ℓ) (p := p) hT hp hw hR hA hr hρ hD zero_lt_one le_rfl (C := 0) le_rfl hH
    X Y v F hX hY hv hF hPath hYX hXY t 0 q hDisp hDet hXJet
    (fun _ hk => (Nat.not_lt_zero _ hk).elim) (fun j hj m => by
      have hz := Nat.eq_zero_of_le_zero hj
      subst j
      exact hFJet m)
  rcases hLabel with ⟨hrₗ,hHₗ,hGJet⟩
  have hr' : 0 ≤ rₗ := by simpa only [rₗ,Nat.zero_add,Finset.sum_range_one,realRec_zero] using hrₗ
  have hH' : 0 ≤ Hₗ := by simpa only [Hₗ,Nat.zero_add,Finset.sum_range_one,realRec_zero] using hHₗ
  have hG : ContDiffOn ℝ ∞ G Λₗ := by
    let L (z : ℝ × (Space × ℝ)) := (z.1,(X (z.1,z.2.1),z.2.2))
    have hL₀ : ContDiff ℝ ∞ (fun z : ℝ × (Space × ℝ) => (z.1,z.2.1)) :=
      contDiff_fst.prodMk (contDiff_fst.comp contDiff_snd)
    have hL : ContDiffOn ℝ ∞ L Λₗ := contDiff_fst.contDiffOn.prodMk
      ((hX.comp hL₀.contDiffOn (fun _ hz => ⟨hz.1,mem_univ _⟩)).prodMk (contDiff_snd.comp contDiff_snd).contDiffOn)
    exact hF.comp hL (fun _ hz => ⟨hz.1,mem_univ _⟩)
  have hW (x : Space × ℝ) (hx : x ∈ Dₗ) (s : I) : W x s = P (s,x) (G (s,x)) := by
    simpa only [Wf,traceExtension,projIcc_of_mem hT.le s.property] using hRead (show ((s:ℝ),x) ∈ Λₗ from ⟨s.property,hx⟩)
  have hG₀ (m : ℕ) : let U (x : transverseLabelAngleRegion ℓ) := profileSlabTimeWordJet d q G 0 t m x.val
      MemLp U p ν ∧ lpNorm U p ν ≤ Hₗ*weight m A rₗ := by
    simpa only [d,G,ν,Hₗ,rₗ,Nat.zero_add,Finset.sum_range_one,realRec_zero] using hGJet 0 le_rfl m
  refine ⟨hH',hr',?_⟩
  have h := normalizedTransverse_force_mixedWeight_le_of_spatialSource hT (hA.trans (le_max_left _ _))
    (hr'.trans (le_max_left _ _)) hp hO hRegion Q W G t 0 q (fun _ => C) (fun _ => Hₗ)
    hP hG hW (fun _ _ => hC) (fun _ _ => hH')
    (fun j hj m x => by
      obtain rfl := Nat.eq_zero_of_le_zero hj
      exact (hPJet m x).trans (mul_le_mul_of_nonneg_left
        (weight_le_of_parameters (le_max_right _ _) hrₚ (le_max_right _ _) m) hC))
    (fun j hj m => by
      obtain rfl := Nat.eq_zero_of_le_zero hj
      obtain ⟨hMem,hBound⟩ := hG₀ m
      exact ⟨hMem,hBound.trans (mul_le_mul_of_nonneg_left
        (weight_le_of_parameters (le_max_left _ _) hr' (le_max_left _ _) m) hH')⟩)
  intro m jet
  dsimp only [jet]
  unfold profileSlabTimeWordJet profileSlabTimeSlice
  simpa only [d,Wf,ν,Nat.zero_add,Finset.sum_range_one,Nat.choose_self,Nat.cast_one,one_mul,Nat.sub_self] using h m

end ChaplyginBlowup.Acoustic
