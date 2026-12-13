import ChaplyginBlowup.ManuscriptExactFlowLowBudget
import ChaplyginBlowup.ClosedFlowWeightedMapBudget

/-! The common weight is transported by the actual exact particle maps,
with the inverse derivative evaluated at the correct particle label. -/

noncomputable section

open Set MeasureTheory
open scoped ContDiff ENNReal

namespace ChaplyginBlowup.Acoustic

open TimeSobolev

theorem ManuscriptNewtonTrialLowGeometry.sameFlow_mapClass
    {T d D ν Cinv κ₀ Qmax ε C dLow Bphys G a R : ℝ} {bLin : ℕ}
    {c : SpaceTime → ℝ} {v : SpaceTime → Space} {Bg : List Space → Trace T EnergySpace}
    (g : ManuscriptNewtonTrialLowGeometry T d D ν Cinv κ₀ Qmax ε C dLow Bphys G a R bLin c v Bg)
    (hT : 0 < T) (hd : 0 < d) (hD : d ≤ D) (hν : 0 ≤ ν) (hν₁ : ν < 1)
    (ha : 0 ≤ a) (ha' : a ≤ (3:ℝ)/2) (hR : 0 < R) (hTR : T ≤ R)
    (hLow : 0 ≤ dLow) (hPhys : 0 ≤ Bphys) (hG : 1 ≤ G)
    (Φ : ℝ → Space ≃ₜ Space) :
    let I := Icc (0:ℝ) T
    let S := I ×ˢ (univ : Set Space)
    let X (z : SpaceTime) := Φ z.1 z.2
    let μ := densityMeasure fun x => (conjugatingWeight a R x)^2
    let B := 1+dLow*Bphys
    ClosedSlabFlowRegularity T X v → (∀ x, Φ 0 x = x) →
    (∀ (t : I), ContDiff ℝ ∞ (Φ t : Space → Space) ∧ ContDiff ℝ ∞ ((Φ t).symm : Space → Space)) →
    (∀ z ∈ S, ‖velocityJacobian X z‖ ≤ g.flow_bound ∧ ‖inverseFlowJacobian X z‖ ≤ g.flow_bound) →
    (∀ (t : I) x, ‖fderiv ℝ (Φ t : Space → Space) x‖ ≤ Real.exp (B*G) ∧
      ‖fderiv ℝ ((Φ t).symm : Space → Space) x‖ ≤ Real.exp (B*G)) ∧
    (∀ (s t : I), μ.map ((Φ t : Space → Space) ∘ ((Φ s).symm : Space → Space)) ≤
      ENNReal.ofReal (Real.exp (32*B*G)) • μ) ∧
    (∀ (t : I), μ.map (Φ t) ≤ ENNReal.ofReal (Real.exp (32*B*G)) • μ) := by
  intro I S X μ B hFlow hZero hFaces hJac
  obtain ⟨hB,_,hF,hDist,hV⟩ := g.flow_bounds_le_exp hT hd hD hν hν₁ hTR hLow hPhys hG
  have hD₀ : 0 ≤ D := hd.le.trans hD
  have hFaces₁ (t : I) : ContDiff ℝ 1 (Φ t : Space → Space) ∧ ContDiff ℝ 1 ((Φ t).symm : Space → Space) :=
    ⟨(hFaces t).1.of_le (by simp),(hFaces t).2.of_le (by simp)⟩
  have hMap := ClosedSlabFlowRegularity.weighted_map_between_times_le_exp hT Φ g.flow_bound_lower
    ha ha' hR hD₀ hB hG hF hDist hFlow hFaces₁ hJac hV
  refine ⟨?_,hMap,?_⟩
  · intro t x
    have hDirect : ‖fderiv ℝ (Φ t : Space → Space) x‖ ≤ g.flow_bound :=
      (hJac ((t:ℝ),x) ⟨t.property,mem_univ x⟩).1
    have hY := inverseFlowJacobian_eq_fderiv_symm Φ t ((Φ t).symm x)
      ((hFaces₁ t).1.differentiable (by norm_num)) ((hFaces₁ t).2.differentiable (by norm_num))
    rw [(Φ t).apply_symm_apply] at hY
    refine ⟨hDirect.trans hF,?_⟩
    rw [← hY]
    exact (hJac ((t:ℝ),(Φ t).symm x) ⟨t.property,mem_univ _⟩).2.trans hF
  · intro t
    let zero : I := ⟨0,le_rfl,hT.le⟩
    have hInv0 (x : Space) : (Φ 0).symm x = x :=
      (hZero ((Φ 0).symm x)).symm.trans ((Φ 0).apply_symm_apply x)
    have hComp : (Φ t : Space → Space) ∘ ((Φ zero).symm : Space → Space) = (Φ t : Space → Space) :=
      funext fun x => congrArg (Φ t) (hInv0 x)
    simpa only [hComp] using hMap zero t

end ChaplyginBlowup.Acoustic
