import ChaplyginBlowup.ClosedFlowJacobianRateClass
import ChaplyginBlowup.ClosedFlowMaterialJacobianPullback
import ChaplyginBlowup.ClosedVelocityMaterialJetEnvelope

/-! The same closed velocity supplies the material Jacobian on the
particle labels and hence both time layers of each actual particle matrix. -/

noncomputable section

open Set MeasureTheory
open scoped ContDiff ENNReal

namespace ChaplyginBlowup.Acoustic

set_option maxHeartbeats 16500000 in
theorem exists_closedFlow_jacobianTimeClass_of_velocity :
    ∃ Cjac : ℝ, 1 ≤ Cjac ∧ ∀ {T a R C G : ℝ} (hT : 0 < T)
      (ha : 0 ≤ a) (ha' : a ≤ (3:ℝ)/2) (hR : 1 ≤ R) (hC : 1 ≤ C) (hG : 1 ≤ G)
      {X v : SpaceTime → Space} (hFlow : ClosedSlabFlowRegularity T X v) (hv : ContDiff ℝ 2 v),
      let I := Icc (0:ℝ) T
      let S := I ×ˢ (univ : Set Space)
      let χ := conjugatingWeight a R
      let μ := densityMeasure fun x => (χ x)^2
      let vt := directional (1,0) v
      let V : Fin 2 → SpaceTime → Space := ![v,vt]
      let M := velocityJacobian v ∘ flowLift X
      let N := materialDerivative v (velocityJacobian v) ∘ flowLift X
      let F := velocityJacobian X
      let Q := inverseFlowJacobian X
      let F₁ (z : SpaceTime) := M z*F z
      let F₂ (z : SpaceTime) := (N z+M z*M z)*F z
      let Q₁ (z : SpaceTime) := -(Q z*M z)
      let Q₂ (z : SpaceTime) := Q z*(M z*M z-N z)
      let Z : Fin 4 → SpaceTime → (Space →L[ℝ] Space) := ![F₁,F₂,Q₁,Q₂]
      ContDiffOn ℝ ∞ v S →
      (∀ t : I, ContDiff ℝ ∞ (fun x => X (t,x)) ∧ ContDiff ℝ ∞ (fun x => F (t,x)) ∧
        ContDiff ℝ ∞ (fun x => Q (t,x))) →
      (∀ t : I, μ.map (fun x => X (t,x)) ≤ ENNReal.ofReal (Real.exp (C*G)) • μ) →
      (∀ (t : I) (m : ℕ), 0 < m → ∀ x,
        ‖iteratedFDeriv ℝ m (fun y => X (t,y)) x‖ ≤ Real.exp (C*G*((m:ℝ)+1)^16)) →
      (∀ (t : I) (m : ℕ) x, let B := Real.exp (C*G*((m:ℝ)+1)^16)
        ‖iteratedFDeriv ℝ m (fun y => F (t,y)) x‖ ≤ B ∧
        ‖iteratedFDeriv ℝ m (fun y => Q (t,y)) x‖ ≤ B) →
      (∀ (i : Fin 2) (t : I) (m : ℕ), let J := iteratedFDeriv ℝ m (fun x => V i (t,x))
        let B := Real.exp (C*G*((m:ℝ)+1)^16)
        MemLp J 2 μ ∧ lpNorm J 2 μ ≤ B ∧ ∀ x, ‖J x‖ ≤ B) →
      (∀ (t : I) x,
        HasDerivWithinAt (fun s => F (s,x)-1) (F₁ (t,x)) I t ∧ HasDerivWithinAt (fun s => F₁ (s,x)) (F₂ (t,x)) I t ∧
        HasDerivWithinAt (fun s => Q (s,x)-1) (Q₁ (t,x)) I t ∧ HasDerivWithinAt (fun s => Q₁ (s,x)) (Q₂ (t,x)) I t) ∧
      ∀ (i : Fin 4) (t : I), ContDiff ℝ ∞ (fun x => Z i (t,x)) ∧ ∀ m : ℕ,
        let J := iteratedFDeriv ℝ m (fun y => Z i (t,y))
        let B := Real.exp (Cjac*C*G*((m:ℝ)+1)^16)
        MemLp J 2 μ ∧ lpNorm J 2 μ ≤ B ∧ ∀ x, χ x*‖J x‖ ≤ B := by
  obtain ⟨Cp,hCp,pull⟩ := exists_closedFlow_materialJacobian_pullback_orderEnvelope
  obtain ⟨Ct,hCt,rates⟩ := exists_closedFlow_jacobianRate_class
  let D := ((2:ℝ)^16+7)*(2:ℝ)^32
  let Cjac := Ct*(Cp*D)
  have hD : 1 ≤ D := by dsimp only [D]; norm_num
  refine ⟨Cjac,one_le_mul_of_one_le_of_one_le hCt (one_le_mul_of_one_le_of_one_le hCp hD),?_⟩
  intro T a R C G hT ha ha' hR hC hG X v hFlow hv I S χ μ vt V M N F Q F₁ F₂ Q₁ Q₂ Z
    hV hSmooth hMap hX hFQ hVel
  let C₀ := D*C
  let C₁ := Cp*C₀
  have hC₀ : 1 ≤ C₀ := one_le_mul_of_one_le_of_one_le hD hC
  have hC₁ : 1 ≤ C₁ := one_le_mul_of_one_le_of_one_le hCp hC₀
  have hCC₀ : C ≤ C₀ := le_mul_of_one_le_left (zero_le_one.trans hC) hD
  have hCC₁ : C ≤ C₁ := hCC₀.trans (le_mul_of_one_le_left (zero_le_one.trans hC₀) hCp)
  have hG₀ := zero_le_one.trans hG
  have widen {A B : ℝ} (h : A ≤ B) (m : ℕ) : Real.exp (A*G*((m:ℝ)+1)^16) ≤
      Real.exp (B*G*((m:ℝ)+1)^16) := Real.exp_le_exp.mpr
    (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right h hG₀) (by positivity))
  have hMap₀ (t : I) : μ.map (fun x => X (t,x)) ≤ ENNReal.ofReal (Real.exp (C₀*G)) • μ := by
    refine (hMap t).trans (Measure.le_iff'.mpr fun w => ?_)
    rw [Measure.smul_apply,Measure.smul_apply]
    exact mul_le_mul' (ENNReal.ofReal_le_ofReal (Real.exp_le_exp.mpr
      (mul_le_mul_of_nonneg_right hCC₀ hG₀))) le_rfl
  have material := closedSlab_velocityMaterialJets_orderEnvelope (a := a) (R := R) hT hC hG hv hV
    (fun t m => ⟨⟨(hVel 0 t m).1,(hVel 0 t m).2.1⟩,⟨(hVel 1 t m).1,(hVel 1 t m).2.1⟩⟩)
    (fun t m x => ⟨(hVel 0 t m).2.2 x,(hVel 1 t m).2.2 x⟩)
  have pulled := @pull T a R C₀ G ha ha' hR hC₀ hG X v
    (fun t => ⟨(hSmooth t).1,(material t).2.1,(material t).2.2.1⟩) hMap₀
    (fun t m hm x => (hX t m hm x).trans (widen hCC₀ m))
    (fun t m => ((material t).2.2.2 m).2)
  have hAbs : |a| ≤ (3:ℝ)/2 := by rwa [abs_of_nonneg ha]
  have read := @rates T a R C₁ G X v hFlow hv hAbs hR hC₁ hG
    (fun t => ⟨(pulled t).1,(pulled t).2.1,(hSmooth t).2.1,(hSmooth t).2.2⟩)
    (fun t m x => ⟨((pulled t).2.2 m).1 x,((hFQ t m x).1.trans (widen hCC₁ m)),
      ((hFQ t m x).2.trans (widen hCC₁ m))⟩)
    (fun t m => ((pulled t).2.2 m).2)
  simpa only [C₁,C₀,Cjac,mul_assoc] using read

end ChaplyginBlowup.Acoustic
