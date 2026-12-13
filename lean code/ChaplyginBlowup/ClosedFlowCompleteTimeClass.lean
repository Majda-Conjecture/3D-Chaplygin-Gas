import ChaplyginBlowup.ClosedFlowInitialSpatialClass
import ChaplyginBlowup.ClosedFlowPositionTimeClass
import ChaplyginBlowup.ClosedFlowJacobianTimeClass

/-! Use the same two-way displacement and physical velocity to recover
all three time layers of the four fields in the complete-flow class. -/

noncomputable section

open Set MeasureTheory
open scoped ContDiff ENNReal

namespace ChaplyginBlowup.Acoustic

set_option maxHeartbeats 20000000 in
theorem exists_closedFlow_completeTimeClass :
    ∃ Cflow : ℝ, 1 ≤ Cflow ∧ ∀ {T a R C G : ℝ} (hT : 0 < T)
      (ha : 0 ≤ a) (ha' : a ≤ (3:ℝ)/2) (hR : 1 ≤ R) (hC : 1 ≤ C) (hG : 1 ≤ G)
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
      let M := velocityJacobian v ∘ flowLift X
      let N := materialDerivative v (velocityJacobian v) ∘ flowLift X
      let F := velocityJacobian X
      let Q := inverseFlowJacobian X
      let F₁ (z : SpaceTime) := M z*F z
      let F₂ (z : SpaceTime) := (N z+M z*M z)*F z
      let Q₁ (z : SpaceTime) := -(Q z*M z)
      let Q₂ (z : SpaceTime) := Q z*(M z*M z-N z)
      let P : Fin 2 → Fin 3 → SpaceTime → Space :=
        ![![(fun z => X z-z.2),X₁,X₂],![(fun z => Y z-z.2),Y₁,Y₂]]
      let J : Fin 2 → Fin 3 → SpaceTime → (Space →L[ℝ] Space) :=
        ![![(fun z => F z-1),F₁,F₂],![(fun z => Q z-1),Q₁,Q₂]]
      let cap (m : ℕ) := Real.exp (C*G*((m:ℝ)+1)^16)
      ClosedSlabFlowRegularity T X v → ContDiffOn ℝ ∞ v S → (∀ x, Φ 0 x = x) →
      (∀ t : I, ContDiff ℝ ∞ (Φ t : Space → Space) ∧ ContDiff ℝ ∞ ((Φ t).symm : Space → Space)) →
      (∀ m, ContDiffOn ℝ 1 (fun z : SpaceTime => iteratedFDeriv ℝ m (fun x => Y (z.1,x)) z.2) S) →
      (∀ (t : I) x, ‖fderiv ℝ (Φ t : Space → Space) x‖ ≤ Real.exp (C*G) ∧
        ‖fderiv ℝ ((Φ t).symm : Space → Space) x‖ ≤ Real.exp (C*G)) →
      (∀ t : I, μ.map (Φ t) ≤ ENNReal.ofReal (Real.exp (C*G)) • μ) →
      (∀ (s t : I) (m : ℕ), let L := iteratedFDeriv ℝ m (fun x => Φ t ((Φ s).symm x)-x)
        MemLp L 2 μ ∧ lpNorm L 2 μ ≤ cap m) →
      (∀ (i : Fin 2) (t : I) (m : ℕ), let L := iteratedFDeriv ℝ m (fun x => V i (t,x))
        MemLp L 2 μ ∧ lpNorm L 2 μ ≤ cap m ∧ ∀ x, ‖L x‖ ≤ cap m) →
      (∀ (j h : Fin 2) (t : I) x,
        HasDerivWithinAt (fun s => P j h.castSucc (s,x)) (P j h.succ (t,x)) I t ∧
        HasDerivWithinAt (fun s => J j h.castSucc (s,x)) (J j h.succ (t,x)) I t) ∧
      ∀ (j : Fin 2) (h : Fin 3) (t : I),
        ContDiff ℝ ∞ (fun x => P j h (t,x)) ∧ ContDiff ℝ ∞ (fun x => J j h (t,x)) ∧ ∀ m : ℕ,
        let Xd := iteratedFDeriv ℝ m (fun x => P j h (t,x))
        let Jd := iteratedFDeriv ℝ m (fun x => J j h (t,x))
        let B := Real.exp (Cflow*C*G*((m:ℝ)+1)^16)
        (MemLp Xd 2 μ ∧ lpNorm Xd 2 μ ≤ B ∧ ∀ x, χ x*‖Xd x‖ ≤ B) ∧
        (MemLp Jd 2 μ ∧ lpNorm Jd 2 μ ≤ B ∧ ∀ x, χ x*‖Jd x‖ ≤ B) := by
  obtain ⟨Cs,hCs,space⟩ := exists_closedFlow_spatialClass_of_displacement_bounds
  obtain ⟨Cp,hCp,position⟩ := exists_closedFlow_positionTimeClass_of_velocity
  obtain ⟨Cj,_,jacobian⟩ := exists_closedFlow_jacobianTimeClass_of_velocity
  let K := max Cp Cj
  let Cflow := K*Cs
  have hK : 1 ≤ K := hCp.trans (le_max_left _ _)
  refine ⟨Cflow,one_le_mul_of_one_le_of_one_le hK hCs,?_⟩
  intro T a R C G hT ha ha' hR hC hG Φ v hv I S X Y χ μ vt V X₁ X₂ Y₁ Y₂ M N F Q F₁ F₂ Q₁ Q₂ P J cap
    hFlow hVs hInit hFaces hYj hLow hMap hDisp hVel
  let D := Cs*C
  have hD : 1 ≤ D := one_le_mul_of_one_le_of_one_le hCs hC
  have hCD : C ≤ D := le_mul_of_one_le_left (zero_le_one.trans hC) hCs
  have hG₀ := zero_le_one.trans hG
  have widen {A B : ℝ} (h : A ≤ B) (m : ℕ) : Real.exp (A*G*((m:ℝ)+1)^16) ≤
      Real.exp (B*G*((m:ℝ)+1)^16) := Real.exp_le_exp.mpr
    (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right h hG₀) (by positivity))
  have hMapD (t : I) : μ.map (Φ t) ≤ ENNReal.ofReal (Real.exp (D*G)) • μ := by
    refine (hMap t).trans (Measure.le_iff'.mpr fun w => ?_)
    rw [Measure.smul_apply,Measure.smul_apply]
    exact mul_le_mul' (ENNReal.ofReal_le_ofReal (Real.exp_le_exp.mpr
      (mul_le_mul_of_nonneg_right hCD hG₀))) le_rfl
  have hSpatial := @space T a R C G hT ha ha' hR hC hG Φ hInit hFaces hLow hMap hDisp
  have hVelD (i : Fin 2) (t : I) (m : ℕ) :
      let L := iteratedFDeriv ℝ m (fun x => V i (t,x))
      let B := Real.exp (D*G*((m:ℝ)+1)^16)
      MemLp L 2 μ ∧ lpNorm L 2 μ ≤ B ∧ ∀ x, ‖L x‖ ≤ B :=
    ⟨(hVel i t m).1,(hVel i t m).2.1.trans (widen hCD m),
      fun x => ((hVel i t m).2.2 x).trans (widen hCD m)⟩
  have haAbs : |a| ≤ (3:ℝ)/2 := by rwa [abs_of_nonneg ha]
  obtain ⟨hPosRate,hPos⟩ := @position T a R D G hT haAbs hR hD hG Φ v hv hFlow hVs hFaces hYj hMapD
    (fun t m hm x => (hSpatial t).2.2.1 m hm x) hVelD
  have hS (t : I) : ContDiff ℝ ∞ (fun x => X (t,x)) ∧ ContDiff ℝ ∞ (fun x => F (t,x)) ∧
      ContDiff ℝ ∞ (fun x => Q (t,x)) := by
    refine ⟨(hFaces t).1,(hFaces t).1.fderiv_right (by simp),?_⟩
    have hOne : ContDiff ℝ ∞ (fun _ : Space => (1 : Space →L[ℝ] Space)) := contDiff_const
    have hQ : ContDiff ℝ ∞ (fun x => Q (t,x)-1+1) := (hSpatial t).2.1.add hOne
    simpa only [sub_add_cancel] using hQ
  have hχ (x : Space) : 1 ≤ χ x := by
    change 1 ≤ (1+‖x‖^2/R^2)^(a/2)
    exact Real.one_le_rpow (le_add_of_nonneg_right (div_nonneg (sq_nonneg _) (sq_nonneg _))) (by positivity)
  have hFirst (t : I) (x : Space) : ‖F (t,x)‖ ≤ Real.exp (D*G) ∧ ‖Q (t,x)‖ ≤ Real.exp (D*G) := by
    have hExp := Real.exp_le_exp.mpr (mul_le_mul_of_nonneg_right hCD hG₀)
    refine ⟨(hLow t x).1.trans hExp,?_⟩
    have hQ := inverseFlowJacobian_eq_fderiv_symm Φ t x ((hFaces t).1.differentiable (by simp))
      ((hFaces t).2.differentiable (by simp))
    change ‖inverseFlowJacobian X (t,x)‖ ≤ _
    rw [hQ]
    exact (hLow t (Φ t x)).2.trans hExp
  have hFQ (t : I) (m : ℕ) (x : Space) :
      ‖iteratedFDeriv ℝ m (fun y => F (t,y)) x‖ ≤ Real.exp (D*G*((m:ℝ)+1)^16) ∧
      ‖iteratedFDeriv ℝ m (fun y => Q (t,y)) x‖ ≤ Real.exp (D*G*((m:ℝ)+1)^16) := by
    refine ⟨closedFlow_unshiftedMatrix_orderEnvelope (hS t).2.1 (fun y => (hFirst t y).1) ?_ m x,
      closedFlow_unshiftedMatrix_orderEnvelope (hS t).2.2 (fun y => (hFirst t y).2) ?_ m x⟩
    · intro n y
      have h := ((hSpatial t).2.2.2 n).2.2.1.2.2 y
      exact (le_mul_of_one_le_left (norm_nonneg _) (hχ y)).trans h
    · intro n y
      have h := ((hSpatial t).2.2.2 n).2.2.2.2.2 y
      exact (le_mul_of_one_le_left (norm_nonneg _) (hχ y)).trans h
  obtain ⟨hMatRate,hMat⟩ := @jacobian T a R D G hT ha ha' hR hD hG X v hFlow hv hVs hS hMapD
    (fun t m hm x => ((hSpatial t).2.2.1 m hm x).1) hFQ hVelD
  refine ⟨?_,?_⟩
  · intro j h t x
    obtain ⟨hX₁,hX₂,hY₁,hY₂⟩ := hPosRate t x
    obtain ⟨hF₁,hF₂,hQ₁,hQ₂⟩ := hMatRate t x
    fin_cases j <;> fin_cases h
    · exact ⟨hX₁,hF₁⟩
    · exact ⟨hX₂,hF₂⟩
    · exact ⟨hY₁,hQ₁⟩
    · exact ⟨hY₂,hQ₂⟩
  · have hZero : D ≤ Cflow*C := by
      simpa only [D,Cflow,mul_assoc] using le_mul_of_one_le_left (zero_le_one.trans hD) hK
    have hPcost : Cp*D ≤ Cflow*C := by
      simpa only [D,Cflow,mul_assoc] using mul_le_mul_of_nonneg_right (le_max_left Cp Cj) (zero_le_one.trans hD)
    have hJcost : Cj*D ≤ Cflow*C := by
      simpa only [D,Cflow,mul_assoc] using mul_le_mul_of_nonneg_right (le_max_right Cp Cj) (zero_le_one.trans hD)
    have enlarge {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E]
        {f : Space → E} {B : ℝ} (hB : B ≤ Cflow*C)
        (b : ∀ m : ℕ, let U := iteratedFDeriv ℝ m f
          let A := Real.exp (B*G*((m:ℝ)+1)^16)
          MemLp U 2 μ ∧ lpNorm U 2 μ ≤ A ∧ ∀ x, χ x*‖U x‖ ≤ A) (m : ℕ) :
        let U := iteratedFDeriv ℝ m f
        let A := Real.exp (Cflow*C*G*((m:ℝ)+1)^16)
        MemLp U 2 μ ∧ lpNorm U 2 μ ≤ A ∧ ∀ x, χ x*‖U x‖ ≤ A :=
      ⟨(b m).1,(b m).2.1.trans (widen hB m),fun x => ((b m).2.2 x).trans (widen hB m)⟩
    intro j h t
    obtain ⟨hF₀,hQ₀,_,hBase⟩ := hSpatial t
    have hX₀ := (hFaces t).1.sub contDiff_id
    have hY₀ := (hFaces t).2.sub contDiff_id
    obtain ⟨hX₁,hXcap₁⟩ := hPos 0 t
    obtain ⟨hX₂,hXcap₂⟩ := hPos 1 t
    obtain ⟨hY₁,hYcap₁⟩ := hPos 2 t
    obtain ⟨hY₂,hYcap₂⟩ := hPos 3 t
    obtain ⟨hF₁,hFcap₁⟩ := hMat 0 t
    obtain ⟨hF₂,hFcap₂⟩ := hMat 1 t
    obtain ⟨hQ₁,hQcap₁⟩ := hMat 2 t
    obtain ⟨hQ₂,hQcap₂⟩ := hMat 3 t
    fin_cases j <;> fin_cases h
    · exact ⟨hX₀,hF₀,fun m => ⟨enlarge hZero (fun n => (hBase n).1) m,
        enlarge (f := fun x => F (t,x)-1) hZero (fun n => (hBase n).2.2.1) m⟩⟩
    · exact ⟨hX₁,hF₁,fun m => ⟨enlarge hPcost hXcap₁ m,
        enlarge (f := fun x => F₁ (t,x)) hJcost hFcap₁ m⟩⟩
    · exact ⟨hX₂,hF₂,fun m => ⟨enlarge hPcost hXcap₂ m,
        enlarge (f := fun x => F₂ (t,x)) hJcost hFcap₂ m⟩⟩
    · exact ⟨hY₀,hQ₀,fun m => ⟨enlarge hZero (fun n => (hBase n).2.1) m,
        enlarge (f := fun x => Q (t,x)-1) hZero (fun n => (hBase n).2.2.2) m⟩⟩
    · exact ⟨hY₁,hQ₁,fun m => ⟨enlarge hPcost hYcap₁ m,
        enlarge (f := fun x => Q₁ (t,x)) hJcost hQcap₁ m⟩⟩
    · exact ⟨hY₂,hQ₂,fun m => ⟨enlarge hPcost hYcap₂ m,
        enlarge (f := fun x => Q₂ (t,x)) hJcost hQcap₂ m⟩⟩

end ChaplyginBlowup.Acoustic
