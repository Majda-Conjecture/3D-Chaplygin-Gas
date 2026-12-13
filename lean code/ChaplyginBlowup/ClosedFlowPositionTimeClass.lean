import ChaplyginBlowup.ClosedVelocityMaterialJetEnvelope
import ChaplyginBlowup.ClosedFlowMatrixUnshiftedEnvelope
import ChaplyginBlowup.ClosedFlowForwardPositionClass
import ChaplyginBlowup.ClosedFlowInversePositionClass
import ChaplyginBlowup.ClosedFlowFirstJetsRegularity

/-! Recover both time layers of the two actual displacements from the
same physical velocity and both maps, keeping the inverse's spatial shift. -/

noncomputable section

open Set MeasureTheory
open scoped ContDiff ENNReal

namespace ChaplyginBlowup.Acoustic

set_option maxHeartbeats 16000000 in
theorem exists_closedFlow_positionTimeClass_of_velocity
    : ∃ Cpos : ℝ, 1 ≤ Cpos ∧ ∀ {T a R C G : ℝ} (hT : 0 < T)
      (ha : |a| ≤ (3:ℝ)/2) (hR : 1 ≤ R) (hC : 1 ≤ C) (hG : 1 ≤ G)
      (Φ : ℝ → Space ≃ₜ Space) (v : SpaceTime → Space) (hv : ContDiff ℝ 2 v),
      let I := Icc (0:ℝ) T
      let S := I ×ˢ (univ : Set Space)
      let X (z : SpaceTime) := Φ z.1 z.2
      let Y (z : SpaceTime) := (Φ z.1).symm z.2
      let χ := conjugatingWeight a R
      let μ := densityMeasure fun x => (χ x)^2
      let vt := directional (1,0) v
      let V : Fin 2 → SpaceTime → Space := ![v,vt]
      let X₁ (z : SpaceTime) := v (flowLift X z)
      let X₂ (z : SpaceTime) := materialDerivative v v (flowLift X z)
      let Y₁ (z : SpaceTime) := -(velocityJacobian Y z (v z))
      let Y₂ (z : SpaceTime) := -(velocityJacobian Y₁ z (v z))-velocityJacobian Y z (vt z)
      let U : Fin 4 → SpaceTime → Space := ![X₁,X₂,Y₁,Y₂]
      ClosedSlabFlowRegularity T X v → ContDiffOn ℝ ∞ v S →
      (∀ t : I, ContDiff ℝ ∞ (Φ t : Space → Space) ∧ ContDiff ℝ ∞ ((Φ t).symm : Space → Space)) →
      (∀ m, ContDiffOn ℝ 1 (fun z : SpaceTime => iteratedFDeriv ℝ m (fun x => Y (z.1,x)) z.2) S) →
      (∀ t : I, μ.map (Φ t) ≤ ENNReal.ofReal (Real.exp (C*G)) • μ) →
      (∀ (t : I) (m : ℕ), 0 < m → ∀ x, let B := Real.exp (C*G*((m:ℝ)+1)^16)
        ‖iteratedFDeriv ℝ m (Φ t : Space → Space) x‖ ≤ B ∧
        ‖iteratedFDeriv ℝ m ((Φ t).symm : Space → Space) x‖ ≤ B) →
      (∀ (i : Fin 2) (t : I) (m : ℕ), let J := iteratedFDeriv ℝ m (fun x => V i (t,x))
        let B := Real.exp (C*G*((m:ℝ)+1)^16)
        MemLp J 2 μ ∧ lpNorm J 2 μ ≤ B ∧ ∀ x, ‖J x‖ ≤ B) →
      (∀ (t : I) x,
        HasDerivWithinAt (fun s => X (s,x)-x) (X₁ (t,x)) I t ∧
        HasDerivWithinAt (fun s => X₁ (s,x)) (X₂ (t,x)) I t ∧
        HasDerivWithinAt (fun s => Y (s,x)-x) (Y₁ (t,x)) I t ∧
        HasDerivWithinAt (fun s => Y₁ (s,x)) (Y₂ (t,x)) I t) ∧
      ∀ (i : Fin 4) (t : I), ContDiff ℝ ∞ (fun x => U i (t,x)) ∧ ∀ m : ℕ,
        let J := iteratedFDeriv ℝ m (fun x => U i (t,x))
        let B := Real.exp (Cpos*C*G*((m:ℝ)+1)^16)
        MemLp J 2 μ ∧ lpNorm J 2 μ ≤ B ∧ ∀ x, χ x*‖J x‖ ≤ B := by
  obtain ⟨Cf,hCf,forward⟩ := exists_closedFlow_forwardPositionRate_class
  obtain ⟨Ci,hCi,inverse⟩ := exists_closedFlow_inversePositionRate_class
  let D := ((2:ℝ)^16+7)*(2:ℝ)^32
  let Cpos := (max Cf Ci)*D
  have hD : 1 ≤ D := by dsimp only [D]; norm_num
  have hD₂ : (2:ℝ)^16 ≤ D := by dsimp only [D]; norm_num
  refine ⟨Cpos,one_le_mul_of_one_le_of_one_le (hCf.trans (le_max_left _ _)) hD,?_⟩
  intro T a R C G hT ha hR hC hG Φ v hv I S X Y χ μ vt V X₁ X₂ Y₁ Y₂ U hFlow hV hFaces hYj hMap hMaps hVel
  let C₀ := D*C
  have hC₀ : 1 ≤ C₀ := one_le_mul_of_one_le_of_one_le hD hC
  have hC' : C ≤ C₀ := le_mul_of_one_le_left (zero_le_one.trans hC) hD
  have hG₀ := zero_le_one.trans hG
  have widen {A B : ℝ} (h : A ≤ B) (m : ℕ) : Real.exp (A*G*((m:ℝ)+1)^16) ≤
      Real.exp (B*G*((m:ℝ)+1)^16) := Real.exp_le_exp.mpr
    (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right h hG₀) (by positivity))
  have hMap₀ (t : I) : μ.map (Φ t) ≤ ENNReal.ofReal (Real.exp (C₀*G)) • μ := by
    refine (hMap t).trans (Measure.le_iff'.mpr fun w => ?_)
    rw [Measure.smul_apply,Measure.smul_apply]
    exact mul_le_mul' (ENNReal.ofReal_le_ofReal (Real.exp_le_exp.mpr
      (mul_le_mul_of_nonneg_right hC' hG₀))) le_rfl
  obtain ⟨hY,hQ⟩ := closedFlow_contDiffOn_of_first_spatialJets (W := Y) (hYj 0) (hYj 1)
  have hVt := (closedSlab_velocityTimeAndSpaceRates hT hv hV).1
  have hFace (i : Fin 2) (t : I) : ContDiff ℝ ∞ (fun x => V i (t,x)) := by
    have hi : ContDiffOn ℝ ∞ (V i) S := by fin_cases i <;> assumption
    exact hi.comp_contDiff (contDiff_const.prodMk contDiff_id) (fun x => ⟨t.property,mem_univ x⟩)
  have material := closedSlab_velocityMaterialJets_orderEnvelope (a := a) (R := R) hT hC hG hv hV
    (fun t m => ⟨⟨(hVel 0 t m).1,(hVel 0 t m).2.1⟩,⟨(hVel 1 t m).1,(hVel 1 t m).2.1⟩⟩)
    (fun t m x => ⟨(hVel 0 t m).2.2 x,(hVel 1 t m).2.2 x⟩)
  have hLp (i : Fin 2) (t : I) (m : ℕ) :
      eLpNorm (iteratedFDeriv ℝ m (fun x => V i (t,x))) 2 μ ≤
        ENNReal.ofReal (Real.exp (C₀*G*((m:ℝ)+1)^16)) := by
    rw [← ofReal_lpNorm (hVel i t m).1]
    exact ENNReal.ofReal_le_ofReal ((hVel i t m).2.1.trans (widen hC' m))
  have hWeight (i : Fin 2) (t : I) (m : ℕ) :
      eLpNorm (fun x => χ x • iteratedFDeriv ℝ m (fun y => V i (t,y)) x) 2 volume ≤
        ENNReal.ofReal (Real.exp (C₀*G*((m:ℝ)+1)^16)) :=
    (eLpNorm_density_sq (conjugatingWeight_contDiff a R).continuous (fun x => (conjugatingWeight_pos a R x).le)
      ((hFace i t).continuous_iteratedFDeriv (ENat.natCast_le_of_coe_top_le_withTop le_rfl m))).symm.le.trans (hLp i t m)
  have hForward := @forward T a R C₀ G X v hFlow hv ha hR hC₀ hG
    (fun t => ⟨(hFaces t).1,hFace 0 t,(material t).1⟩) hMap₀
    (fun t m hm x => (hMaps t m hm x).1.trans (widen hC' m))
    (fun t m => ⟨hLp 0 t m,((material t).2.2.2 m).1⟩)
  have hYmat (t : I) (m : ℕ) (x : Space) : ‖iteratedFDeriv ℝ m (fun y => velocityJacobian Y (t,y)) x‖ ≤
      Real.exp (C₀*G*((m:ℝ)+1)^16) :=
    (closedFlow_fullJacobian_orderEnvelope (Y := ((Φ t).symm : Space → Space)) (zero_le_one.trans hC) hG
      (fun n hn y => (hMaps t n hn y).2) m x).trans
      (widen (mul_le_mul_of_nonneg_right hD₂ (zero_le_one.trans hC)) m)
  obtain ⟨hBack,hBackClass⟩ := @inverse T a R C₀ G hT hC₀ hG ha hR Φ v hv hFlow hY hQ
    (fun t => (hFaces t).1.differentiable (by simp)) (fun t => (hFaces t).2)
    (fun t => ⟨hFace 0 t,hFace 1 t⟩)
    (fun t m x => ⟨hYmat t m x,((hVel 0 t m).2.2 x).trans (widen hC' m)⟩)
    (fun t m => ⟨hWeight 0 t m,hWeight 1 t m⟩)
  refine ⟨fun t x => ⟨(hForward.1 t x).1,(hForward.1 t x).2,(hBack t x).1,(hBack t x).2⟩,?_⟩
  have raise {A : ℝ} (h : A ≤ max Cf Ci) (m : ℕ) :
      Real.exp (A*C₀*G*((m:ℝ)+1)^16) ≤ Real.exp (Cpos*C*G*((m:ℝ)+1)^16) := by
    apply widen
    simpa only [C₀,Cpos,mul_assoc] using mul_le_mul_of_nonneg_right h (zero_le_one.trans hC₀)
  have read {F : Space → Space} {A : ℝ} (hA : A ≤ max Cf Ci) (hF : ContDiff ℝ ∞ F)
      (h : ∀ m : ℕ, let J := iteratedFDeriv ℝ m F
        let B := Real.exp (A*C₀*G*((m:ℝ)+1)^16)
        MemLp J 2 μ ∧ lpNorm J 2 μ ≤ B ∧ ∀ x, χ x*‖J x‖ ≤ B) :
      ContDiff ℝ ∞ F ∧ ∀ m : ℕ, let J := iteratedFDeriv ℝ m F
        let B := Real.exp (Cpos*C*G*((m:ℝ)+1)^16)
        MemLp J 2 μ ∧ lpNorm J 2 μ ≤ B ∧ ∀ x, χ x*‖J x‖ ≤ B :=
    ⟨hF,fun m => ⟨(h m).1,(h m).2.1.trans (raise hA m),fun x => ((h m).2.2 x).trans (raise hA m)⟩⟩
  intro i t
  obtain ⟨hX₁,hX₂,hX⟩ := hForward.2 t
  obtain ⟨hY₁,hY₂,hBackCaps⟩ := hBackClass t
  fin_cases i
  · exact read (le_max_left _ _) hX₁ (fun m => (hX m).1)
  · exact read (le_max_left _ _) hX₂ (fun m => (hX m).2)
  · exact read (le_max_right _ _) hY₁ (fun m => (hBackCaps m).1)
  · exact read (le_max_right _ _) hY₂ (fun m => (hBackCaps m).2)

end ChaplyginBlowup.Acoustic
