import ChaplyginBlowup.ProfileTransportFiniteMixedGrades
import ChaplyginBlowup.ProfileEulerianTimePhysicalWeight
import ChaplyginBlowup.ProfileTransportEvaluationWeight

/-! The finite mixed budgets for the same physical profile, pulled back
by its original flow and measured in the original cylinder. -/

noncomputable section

open Set MeasureTheory ContinuousLinearMap
open scoped ContDiff ENNReal
namespace ChaplyginBlowup.Ray

open Acoustic (SpaceTime)
open DerivativeWeight

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]

set_option maxHeartbeats 27500000 in
theorem exists_profile_eulerianFiniteTimeJets_le_weight : ∃ Cshift : ℝ, 0 < Cshift ∧
    ∀ {T : ℝ} (hT : 0 < T) (X Y v : SpaceTime → Space) (u : ℝ × (Space × ℝ) → E)
      {K : Set Space} (hK : IsClosed K) {ℓ w R Δ J a r s D C H θ : ℝ},
      0 ≤ w → 0 < R → K ⊆ Metric.closedBall 0 (ℓ/2) → 0 ≤ a → 1 ≤ r → 1 ≤ s →
      0 ≤ D → 0 ≤ C → 0 ≤ H → 0 < θ → θ ≤ 1 → ∀ {p : ℝ≥0∞}, 1 ≤ p →
      let I := Icc (0:ℝ) T
      let S := I ×ˢ (univ : Set (Space × ℝ))
      let B := I ×ˢ (univ : Set Space)
      ContDiffOn ℝ ∞ u S → ContDiffOn ℝ ∞ X B → ContDiffOn ℝ ∞ Y B → ContDiffOn ℝ ∞ v B →
      (∀ (t : I) y, HasDerivWithinAt (fun q => X (q,y)) (v (t,X (t,y))) I (t:ℝ)) →
      (∀ (t : I) y, Y (t,X (t,y)) = y) → (∀ (t : I) x, X (t,Y (t,x)) = x) →
      (∀ (t : I) (z : Space × ℝ), z.1 ∉ K → u (t,z) = 0) →
      ∀ (t : I) (N : ℕ) (q : ℝ),
      (∀ y, ‖X (t,y)-y‖ ≤ Δ) → (∀ y, |(fderiv ℝ (fun x => X (t,x)) y).det| ≤ J) →
      (∀ n > 0, ∀ x, ‖iteratedFDeriv ℝ n (fun y => Y (t,y)) x‖ ≤ D*weight n a r) →
      let A (z : ℝ × (Space × ℝ)) : Space × ℝ :=
        ((fderiv ℝ (fun x => Y (z.1,x)) (X (z.1,z.2.1))) (v (z.1,X (z.1,z.2.1))),0)
      let P (z : ℝ × (Space × ℝ)) := (ContinuousLinearMap.apply ℝ E) (A z)
      let aJet (k : ℕ) (x : Space × ℝ) := iteratedDerivWithin k (fun r => A (r,x)) I t
      let uj (k : ℕ) (x : Space × ℝ) := iteratedDerivWithin k (fun r => u (r,x)) I t
      (∀ k < N, ∀ m (x : transverseLabelAngleRegion ℓ),
        ‖orderedWordJet transverseLabelAngleAxis (aJet k) (x:Space × ℝ) m‖ ≤ C*weight m a s) →
      (∀ k ≤ N, ∀ m, let jet (x : transverseLabelAngleRegion ℓ) :=
        q • orderedWordJet transverseLabelAngleAxis (uj k) (x:Space × ℝ) m
        MemLp jet p (transverseWeightedLabelAngleMeasure ℓ w R) ∧
          lpNorm jet p (transverseWeightedLabelAngleMeasure ℓ w R) ≤ H*weight m a s) →
      let aJ : ℕ → ℝ := Nat.rec a (fun _ b => b+θ*(1+b))
      let rJ : ℕ → ℝ := Nat.rec s (fun _ r => 8*r)
      let L (j : ℕ) := 4*rJ j*Real.exp (Cshift*(1+aJ j)*2^16*(θ⁻¹)^15)
      let HJ : ℕ → ℝ := Nat.rec H (fun j h => h*(1+(2:ℝ)^N*(3*C*L j)))
      let U (z : ℝ × (Space × ℝ)) := u (z.1,(Y (z.1,z.2.1),z.2.2))
      let Uj (j : ℕ) (x : Space × ℝ) := iteratedDerivWithin j (fun v => U (v,x)) I t
      ∀ j ≤ N, ∀ m, let jet (x : Space × ℝ) := q • orderedWordJet transverseLabelAngleAxis (Uj j) x m
      MemLp jet p (profileCylinderMeasure w R) ∧
        lpNorm jet p (profileCylinderMeasure w R) ≤ (((1+Δ/R)^(2*w)*J)^(1/p).toReal*HJ j)*
          weight m (aJ j) (2*(r*((D+1)*(4*rJ j)+2)*Real.exp (aJ j))) := by
  obtain ⟨Cshift,hCshift,hFinite⟩ := exists_profile_transport_finiteMixedGrades_le_weight (E := E)
  refine ⟨Cshift,hCshift,?_⟩
  intro T hT X Y v u K hK ℓ w R Δ J a r s D C H θ hw hR hBall ha hr hs hD hC hH hθ hθ₁ p hp
    I S B hu hX hY hv hPath hYX hXY hZero t N q hDisp hDet hYJets A P aJet uj hB hLabel aJ rJ L HJ U Uj j hj m
  let ν := transverseWeightedLabelAngleMeasure ℓ w R
  let Z (j : ℕ) (z : ℝ × (Space × ℝ)) := iteratedDerivWithin j
    (fun r => U (r,(X (z.1,z.2.1),z.2.2))) I z.1
  let xLift (z : ℝ × (Space × ℝ)) : SpaceTime := (z.1,X (z.1,z.2.1))
  let input (z : ℝ × (Space × ℝ)) : SpaceTime := (z.1,z.2.1)
  have hInput : ContDiff ℝ ∞ input := contDiff_fst.prodMk (contDiff_fst.comp contDiff_snd)
  have hXlift : ContDiffOn ℝ ∞ xLift S := contDiff_fst.contDiffOn.prodMk
    (hX.comp hInput.contDiffOn (fun _ hz => ⟨hz.1,mem_univ _⟩))
  have hMap : MapsTo xLift S B := fun _ hz => ⟨hz.1,mem_univ _⟩
  have hDY := (profile_timeJet_spatialSliceDerivative hT isOpen_univ hY 0).1
  have hA : ContDiffOn ℝ ∞ A S :=
    ((hDY.comp hXlift hMap).clm_apply (hv.comp hXlift hMap)).prodMk contDiffOn_const
  have hCoeff (k : ℕ) (hk : k < N) (m : ℕ) (x : transverseLabelAngleRegion ℓ) :
      ‖orderedWordJet transverseLabelAngleAxis (fun y => iteratedDerivWithin k (fun r => P (r,y)) I t)
        (x:Space × ℝ) m‖ ≤ C*weight m a s :=
    (norm_transportEvaluation_timeJet_le (E := E) hT isOpen_univ hA t k m x (mem_univ _)).trans (hB k hk m x)
  obtain ⟨hZ₀,hZ,hRec⟩ := profile_eulerianTimeJet_pullback_recurrence hT X Y v u hu hX hY hPath hYX hXY
  have hStep (i : ℕ) (_ : i < N) : EqOn (Z (i+1))
      (fun z => derivWithin (fun s => Z i (s,z.2)) I z.1 - P z (fderiv ℝ (fun x => Z i (z.1,x)) z.2)) S := by
    intro z hz
    exact hRec i ⟨z.1,hz.1⟩ z.2.1 z.2.2
  have hBase (k : ℕ) (hk : k ≤ N) (m : ℕ) :
      let jet (x : transverseLabelAngleRegion ℓ) := q • orderedWordJet transverseLabelAngleAxis
        (fun y => iteratedDerivWithin k (fun r => Z 0 (r,y)) I t) (x:Space × ℝ) m
      MemLp jet p ν ∧ lpNorm jet p ν ≤ H*weight m a s := by
    have hEq (x : Space × ℝ) : iteratedDerivWithin k (fun r => Z 0 (r,x)) I t = uj k x :=
      iteratedDerivWithin_congr (fun r hr => hZ₀ (x := (r,x)) ⟨hr,mem_univ _⟩) t.property
    simpa only [funext hEq] using hLabel k hk m
  have hPulled := hFinite (ν := ν) hp hT isOpen_univ Subtype.val continuous_subtype_val (fun _ => mem_univ _)
    Z A N t q (a := a) (R := s) (θ := θ) (C := C) (H := H) ha hs hθ hθ₁ hC hH
    (fun i _ => hZ i) hA hStep hCoeff hBase j 0 (by simpa using hj)
  have hAMono (i : ℕ) : a ≤ aJ i := by
    induction i with
    | zero => exact le_rfl
    | succ i ih =>
      change a ≤ aJ i+θ*(1+aJ i)
      have : 0 ≤ aJ i := ha.trans ih
      exact ih.trans (le_add_of_nonneg_right (by positivity))
  have hrJ (i : ℕ) : 0 ≤ rJ i := by
    induction i with
    | zero => exact zero_le_one.trans hs
    | succ i ih => change 0 ≤ 8*rJ i; positivity
  have hHJ (i : ℕ) : 0 ≤ HJ i := by
    induction i with
    | zero => exact hH
    | succ i ih =>
      have hL : 0 ≤ L i := by have := hrJ i; dsimp only [L]; positivity
      change 0 ≤ HJ i*(1+(2:ℝ)^N*(3*C*L i))
      positivity
  have hNewY (n : ℕ) (hn : 0 < n) (x : Space) :
      ‖iteratedFDeriv ℝ n (fun y => Y (t,y)) x‖ ≤ D*weight n (aJ j) r := by
    refine (hYJets n hn x).trans (mul_le_mul_of_nonneg_left ?_ hD)
    unfold weight
    gcongr
    exact hAMono j
  have hPulled' (k : ℕ) :
      let jet (x : transverseLabelAngleRegion ℓ) := q • orderedWordJet transverseLabelAngleAxis
        (fun y => Z j (t,y)) (x:Space × ℝ) k
      MemLp jet p ν ∧ lpNorm jet p ν ≤ HJ j*weight k (aJ j) (rJ j) := by
    simpa only [iteratedDerivWithin_zero] using hPulled k
  exact profile_eulerianTimeJet_physical_le_weight hT X Y v u hK hw hR hBall (ha.trans (hAMono j))
    hr (hrJ j) hD (hHJ j) hp hu hX hY hPath hYX hXY hZero t j q hDisp hDet hNewY hPulled' m

end ChaplyginBlowup.Ray
