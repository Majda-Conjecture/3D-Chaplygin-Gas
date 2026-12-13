import ChaplyginBlowup.JointFromTimeDerivatives
import ChaplyginBlowup.ClosedSlabFlowEvolution
import ChaplyginBlowup.LagrangianTestPullback

/-! The joint first derivatives needed in the physical tests follow
from the particle path and spatial variation equations on the same slab. -/

noncomputable section

open Set Filter ContinuousLinearMap
open scoped ContDiff NNReal

namespace ChaplyginBlowup.Acoustic

theorem contDiffOn_one_of_closedSlab_partials {E F : Type*}
    [NormedAddCommGroup E] [NormedSpace ℝ E] [NormedAddCommGroup F] [NormedSpace ℝ F]
    {T : ℝ} (hT : 0 < T) {X A : ℝ × E → F} {B : ℝ × E → E →L[ℝ] F}
    (hA : ContinuousOn A (Icc 0 T ×ˢ (univ : Set E)))
    (hB : ContinuousOn B (Icc 0 T ×ˢ (univ : Set E)))
    (htime : ∀ (t : Icc (0:ℝ) T) x, HasDerivWithinAt (fun s => X (s,x)) (A (t,x))
      (Icc 0 T) (t:ℝ))
    (hspace : ∀ (t : Icc (0:ℝ) T) x, HasFDerivAt (fun y => X (t,y)) (B (t,x)) x) :
    ContDiffOn ℝ 1 X (Icc 0 T ×ˢ (univ : Set E)) := by
  let S := Icc 0 T ×ˢ (univ : Set E)
  let L := smulRightL ℝ (ℝ × E) F (fst ℝ ℝ E)
  let D (z : ℝ × E) := L (A z)+(B z).comp (snd ℝ ℝ E)
  have hD : ContinuousOn D S :=
    (L.continuous.comp_continuousOn hA).add (hB.clm_comp continuousOn_const)
  have hS := (uniqueDiffOn_Icc hT).prod (uniqueDiffOn_univ : UniqueDiffOn ℝ (univ : Set E))
  change ContDiffOn ℝ ((0:ℕ∞ω)+1) X S
  refine (contDiffOn_succ_iff_hasFDerivWithinAt_of_uniqueDiffOn hS).mpr
    ⟨by simp,D,contDiffOn_zero.mpr hD,?_⟩
  intro z hz
  exact hasFDerivWithinAt_of_time_and_space (X := fun t x => X (t,x)) (convex_Icc (0:ℝ) T)
    hA (fun t ht x => htime ⟨t,ht⟩ x) hz.1 (hspace ⟨z.1,hz.1⟩ z.2)

theorem ClosedSlabFlowRegularity.contDiffOn_one {T : ℝ} (hT : 0 < T)
    {X v : SpaceTime → Space} (h : ClosedSlabFlowRegularity T X v)
    (hv : ContinuousOn v (Icc 0 T ×ˢ (univ : Set Space)))
    (hXs : ∀ (t : Icc (0:ℝ) T), Differentiable ℝ (fun x => X (t,x))) :
    ContDiffOn ℝ 1 X (Icc 0 T ×ˢ (univ : Set Space)) := by
  have hV : ContinuousOn (v ∘ flowLift X) (Icc 0 T ×ˢ (univ : Set Space)) :=
    hv.comp (continuous_fst.continuousOn.prodMk h.continuous_position)
      (fun z hz => ⟨hz.1,mem_univ (X z)⟩)
  exact contDiffOn_one_of_closedSlab_partials hT hV h.continuous_forward h.path_rate
    (fun t x => (hXs t x).hasFDerivAt)

theorem ClosedSlabFlowRegularity.contDiffOn_one_jacobian {T : ℝ} (hT : 0 < T)
    {X v : SpaceTime → Space} (h : ClosedSlabFlowRegularity T X v)
    {B : SpaceTime → Space →L[ℝ] (Space →L[ℝ] Space)}
    (hB : ContinuousOn B (Icc 0 T ×ˢ (univ : Set Space)))
    (hD : ∀ (t : Icc (0:ℝ) T) x, HasFDerivAt (fun y => velocityJacobian X (t,y)) (B (t,x)) x) :
    ContDiffOn ℝ 1 (velocityJacobian X) (Icc 0 T ×ˢ (univ : Set Space)) :=
  contDiffOn_one_of_closedSlab_partials hT (h.continuous_gradient.mul h.continuous_forward)
    hB h.jacobian_rate hD

theorem exists_continuous_spatial_differential_of_particleJacobian {T : ℝ} (hT : 0 ≤ T)
    (A : SmoothTimeField (Icc (0:ℝ) T) Space Space)
    {X : SpaceTime → Space} {P : Space → TimeSobolev.Trace T Space} (hP : ContDiff ℝ ∞ P)
    (hPX : ∀ x (t : Icc (0:ℝ) T), P x t = X (t,x))
    (hEq : ∀ x, P x = (ContinuousLinearMap.const ℝ (Icc (0:ℝ) T)) x+
      EulerContinuousTimeIntegral.integral T hT (A.superposition (P x))) :
    ∃ B : SpaceTime → Space →L[ℝ] (Space →L[ℝ] Space),
      ContinuousOn B (Icc 0 T ×ˢ (univ : Set Space)) ∧
      ∀ (t : Icc (0:ℝ) T) x, HasFDerivAt (fun y => velocityJacobian X (t,y)) (B (t,x)) x := by
  let I := Icc (0:ℝ) T
  let S := I ×ˢ (univ : Set Space)
  let Xₜ (t : ℝ) (x : Space) := X (t,x)
  let W (t : ℝ) (x : Space) := TimeSobolev.traceExtension hT (P x) t
  let C := continuousMultilinearCurryLeftEquiv ℝ (fun _ : Fin 2 => Space) Space
  let L := (continuousMultilinearCurryFin1 ℝ Space Space).toContinuousLinearEquiv.toContinuousLinearMap
  let B (z : SpaceTime) := L.comp (C (iteratedFDeriv ℝ 2 (Xₜ z.1) z.2))
  have hw (t : ℝ) (ht : t ∈ I) : W t = Xₜ t := funext fun x => by
    simpa only [W,Xₜ,TimeSobolev.traceExtension,projIcc_of_mem hT ht] using hPX x ⟨t,ht⟩
  have h2 : ContinuousOn (fun z : SpaceTime => iteratedFDeriv ℝ 2 (Xₜ z.1) z.2) S := by
    apply (particleFlowSpatialJets_hasDerivWithinAt hT A hP hEq 2).1.continuousOn.congr
    intro z hz
    change iteratedFDeriv ℝ 2 (Xₜ z.1) z.2 = iteratedFDeriv ℝ 2 (W z.1) z.2
    exact congrArg (fun h : Space → Space => iteratedFDeriv ℝ 2 h z.2) (hw z.1 hz.1).symm
  refine ⟨B,continuousOn_const.clm_comp (C.continuous.comp_continuousOn h2),?_⟩
  intro t x
  have hSlice : ContDiff ℝ ∞ (Xₜ t) := by
    let ev : TimeSobolev.Trace T Space →L[ℝ] Space := ContinuousMap.evalCLM ℝ t
    have hRep : ev ∘ P = Xₜ t := funext fun y => hPX y t
    rw [← hRep]
    exact ev.contDiff.comp hP
  have hJ : (fun y => velocityJacobian X (t,y)) = L ∘ iteratedFDeriv ℝ 1 (Xₜ t) := by
    funext y
    apply ContinuousLinearMap.ext
    intro e
    change fderiv ℝ (Xₜ t) y e = continuousMultilinearCurryFin1 ℝ Space Space
      (iteratedFDeriv ℝ 1 (Xₜ t) y) e
    rw [continuousMultilinearCurryFin1_apply,iteratedFDeriv_one_apply,Fin.snoc_zero]
  rw [hJ]
  have h := (L.hasFDerivAt.comp x
    ((hSlice.differentiable_iteratedFDeriv (m := 1) (by simp)) x).hasFDerivAt)
  simpa only [fderiv_iteratedFDeriv,Function.comp_apply,B] using h

theorem continuousOn_inverseFlow_of_uniformSpatialLipschitz {T : ℝ}
    {X Y : SpaceTime → Space} (hX : ContinuousOn X (Icc 0 T ×ˢ (univ : Set Space)))
    {K : ℝ≥0} (hK : ∀ t ∈ Icc 0 T, LipschitzWith K (fun x => Y (t,x)))
    (hXY : ∀ t ∈ Icc 0 T, ∀ x, X (t,Y (t,x)) = x)
    (hYX : ∀ t ∈ Icc 0 T, ∀ x, Y (t,X (t,x)) = x) :
    ContinuousOn Y (Icc 0 T ×ˢ (univ : Set Space)) := by
  let S := Icc 0 T ×ˢ (univ : Set Space)
  intro z hz
  let B (w : SpaceTime) := w.2-X (w.1,Y z)
  have hB : ContinuousOn B S := continuous_snd.continuousOn.sub
    (hX.comp (continuous_fst.continuousOn.prodMk continuousOn_const) (fun w hw => ⟨hw.1,mem_univ _⟩))
  have hB₀ : B z = 0 := sub_eq_zero.mpr (hXY z.1 hz.1 z.2).symm
  apply Metric.continuousWithinAt_iff.mpr
  intro ε hε
  have hp : 0 < (K:ℝ)+1 := by positivity
  obtain ⟨δ,hδ,hClose⟩ :=
    Metric.continuousWithinAt_iff.mp (hB z hz) (ε/((K:ℝ)+1)) (div_pos hε hp)
  refine ⟨δ,hδ,fun w hw hdist => ?_⟩
  have he : dist (B w) 0 < ε/((K:ℝ)+1) := by simpa only [hB₀] using hClose hw hdist
  calc
    dist (Y w) (Y z) = dist (Y (w.1,w.2)) (Y (w.1,X (w.1,Y z))) := by
      rw [hYX w.1 hw.1] <;> rfl
    _ ≤ (K:ℝ)*dist w.2 (X (w.1,Y z)) := (hK w.1 hw.1).dist_le_mul _ _
    _ ≤ ((K:ℝ)+1)*dist (B w) 0 := by
      rw [dist_zero_right,dist_eq_norm]
      exact mul_le_mul_of_nonneg_right (le_add_of_nonneg_right zero_le_one) (norm_nonneg _)
    _ < ε := by simpa only [mul_comm ((K:ℝ)+1)] using (lt_div_iff₀ hp).mp he

set_option maxHeartbeats 9000000 in
theorem ClosedSlabFlowRegularity.contDiffOn_one_inverse {T : ℝ} (hT : 0 < T)
    {X Y v : SpaceTime → Space} (h : ClosedSlabFlowRegularity T X v)
    (hv : ContinuousOn v (Icc 0 T ×ˢ (univ : Set Space)))
    (hY : ContinuousOn Y (Icc 0 T ×ˢ (univ : Set Space)))
    (hXs : ∀ (t : Icc (0:ℝ) T), Differentiable ℝ (fun x => X (t,x)))
    (hXY : ∀ t ∈ Icc 0 T, ∀ x, X (t,Y (t,x)) = x) :
    ContDiffOn ℝ 1 Y (Icc 0 T ×ˢ (univ : Set Space)) := by
  let S := Icc 0 T ×ˢ (univ : Set Space)
  let A := v ∘ flowLift X
  let J := velocityJacobian X
  let G := inverseFlowJacobian X
  let Lt := smulRightL ℝ SpaceTime Space (fst ℝ ℝ Space)
  let B (z : SpaceTime) := (G z).comp (snd ℝ ℝ Space-Lt (A z))
  let L (z : SpaceTime) := (fst ℝ ℝ Space).prod (Lt (A z)+(J z).comp (snd ℝ ℝ Space))
  let M (z : SpaceTime) := (fst ℝ ℝ Space).prod (B z)
  have hA : ContinuousOn A S :=
    hv.comp (continuous_fst.continuousOn.prodMk h.continuous_position)
      (fun z hz => ⟨hz.1,mem_univ (X z)⟩)
  have hB : ContinuousOn B S :=
    h.continuous_inverse.clm_comp (continuousOn_const.sub (Lt.continuous.comp_continuousOn hA))
  have hYmap : MapsTo (flowLift Y) S S := fun z hz => ⟨hz.1,mem_univ (Y z)⟩
  have hYlift : ContinuousOn (flowLift Y) S := continuous_fst.continuousOn.prodMk hY
  have hYX : EqOn (flowLift X ∘ flowLift Y) id S := fun z hz =>
    Prod.ext rfl (hXY z.1 hz.1 z.2)
  have hD (z : SpaceTime) (hz : z ∈ S) : HasFDerivWithinAt (flowLift X) (L z) S z := by
    have hxf := hasFDerivWithinAt_of_time_and_space (X := fun t x => X (t,x))
      (convex_Icc (0:ℝ) T) hA (fun t ht x => h.path_rate ⟨t,ht⟩ x)
      hz.1 ((hXs ⟨z.1,hz.1⟩ z.2).hasFDerivAt)
    have hfst : HasFDerivWithinAt (Prod.fst : SpaceTime → ℝ) (fst ℝ ℝ Space) S z :=
      hasFDerivWithinAt_fst
    exact hfst.prodMk hxf
  have hLeft (z : SpaceTime) (hz : z ∈ S) : Function.LeftInverse (M z) (L z) := by
    intro w
    refine Prod.ext (show ((M z) ((L z) w)).1 = w.1 from rfl) ?_
    change G z ((w.1 • A z+J z w.2)-w.1 • A z) = w.2
    rw [add_sub_cancel_left]
    exact congrArg (fun F : Space →L[ℝ] Space => F w.2)
      (Ring.inverse_mul_cancel (J z) (h.jacobian_isUnit ⟨z.1,hz.1⟩ z.2))
  have hS := (uniqueDiffOn_Icc hT).prod (uniqueDiffOn_univ : UniqueDiffOn ℝ (univ : Set Space))
  change ContDiffOn ℝ ((0:ℕ∞ω)+1) Y S
  refine (contDiffOn_succ_iff_hasFDerivWithinAt_of_uniqueDiffOn hS).mpr
    ⟨by simp,B ∘ flowLift Y,contDiffOn_zero.mpr (hB.comp hYlift hYmap),?_⟩
  intro z hz
  have hz' := hYmap hz
  have hmem : ∀ᶠ w in nhdsWithin z S, w ∈ S := self_mem_nhdsWithin
  have hEq : flowLift X ∘ flowLift Y =ᶠ[nhdsWithin z S] id :=
    hmem.mono (fun _ hw => hYX hw)
  have hd := HasFDerivWithinAt.of_comp_of_leftInverse
    ((hYlift z hz).tendsto_nhdsWithin hYmap) (hD (flowLift Y z) hz')
    (hasFDerivWithinAt_id z S) hEq (hLeft (flowLift Y z) hz') hz
  have hProj := (snd ℝ ℝ Space).hasFDerivAt.comp_hasFDerivWithinAt z hd
  change HasFDerivWithinAt Y ((snd ℝ ℝ Space).comp ((M (flowLift Y z)).comp (ContinuousLinearMap.id ℝ SpaceTime))) S z at hProj
  simpa only [M,Function.comp_apply,ContinuousLinearMap.comp_id,
    ContinuousLinearMap.snd_comp_prod] using hProj

set_option maxHeartbeats 7000000 in
theorem lagrangianMass_contDiffOn_one_of_jacobian {T : ℝ} {X : SpaceTime → Space} {ρ : SpaceTime → ℝ}
    (hX : ContDiffOn ℝ 1 X (Icc 0 T ×ˢ (univ : Set Space)))
    (hJ : ContDiffOn ℝ 1 (velocityJacobian X) (Icc 0 T ×ˢ (univ : Set Space)))
    (hρ : ContDiffOn ℝ 1 ρ (Icc 0 T ×ˢ (univ : Set Space)))
    (hXs : ∀ (t : Icc (0:ℝ) T), Differentiable ℝ (fun x => X (t,x))) :
    ContDiffOn ℝ 1 (lagrangianMass X ρ) (Icc 0 T ×ˢ (univ : Set Space)) := by
  let S := Icc 0 T ×ˢ (univ : Set Space)
  let F (z : SpaceTime) := Piola.jacobian (fun a => X (z.1,a)) z.2
  have hE (i j : Fin 3) : ContDiffOn ℝ 1 (fun z => F z i j) S := by
    let L : (Space →L[ℝ] Space) →L[ℝ] ℝ :=
      (EuclideanSpace.proj i : Space →L[ℝ] ℝ).comp (ContinuousLinearMap.apply ℝ Space (axis j))
    apply (L.contDiff.comp_contDiffOn hJ).congr
    intro z hz
    dsimp only [F]
    rw [Piola.jacobian_eq_matrix (hXs ⟨z.1,hz.1⟩ z.2)]
    simp [L,velocityJacobian,LinearMap.toMatrix_apply,OrthonormalBasis.coe_toBasis,
      OrthonormalBasis.coe_toBasis_repr_apply,EuclideanSpace.basisFun_repr,EuclideanSpace.basisFun_apply,axis]
  have hDet : ContDiffOn ℝ 1 (fun z => (F z).det) S := by
    simp only [Matrix.det_fin_three]
    exact ((((((hE 0 0).mul (hE 1 1)).mul (hE 2 2)).sub
      (((hE 0 0).mul (hE 1 2)).mul (hE 2 1))).sub
      (((hE 0 1).mul (hE 1 0)).mul (hE 2 2))).add
      (((hE 0 1).mul (hE 1 2)).mul (hE 2 0))).add
      (((hE 0 2).mul (hE 1 0)).mul (hE 2 1)) |>.sub
      (((hE 0 2).mul (hE 1 1)).mul (hE 2 0))
  exact (hρ.comp (contDiff_fst.contDiffOn.prodMk hX) (fun z hz => ⟨hz.1,mem_univ (X z)⟩)).mul hDet

theorem materialDerivative_contDiffOn_one {E : Type*}
    [NormedAddCommGroup E] [NormedSpace ℝ E] {O : Set SpaceTime} (hO : IsOpen O)
    {v : SpaceTime → Space} {u : SpaceTime → E}
    (hv : ContDiffOn ℝ 1 v O) (hu : ContDiffOn ℝ 2 u O) :
    ContDiffOn ℝ 1 (materialDerivative v u) O :=
  (hu.fderiv_of_isOpen hO (m := 1) (by norm_num)).clm_apply (contDiffOn_const.prodMk hv)

theorem spatialDivergence_contDiffOn_one {O : Set SpaceTime} (hO : IsOpen O)
    {v : SpaceTime → Space} (hv : ContDiffOn ℝ 2 v O) :
    ContDiffOn ℝ 1 (spatialDivergence v) O := by
  have hDv := hv.fderiv_of_isOpen hO (m := 1) (by norm_num)
  have hSum : ContDiffOn ℝ 1 (fun z => ∑ i : Fin 3, directional (spatialDirection i) v z i) O := by
    apply ContDiffOn.sum
    intro i _
    exact (EuclideanSpace.proj i : Space →L[ℝ] ℝ).contDiff.comp_contDiffOn
      (hDv.clm_apply contDiffOn_const)
  exact hSum.congr (fun _ hz => divergence_spatial_eq
    ((hv.contDiffAt (hO.mem_nhds hz)).differentiableAt (by norm_num)))

theorem relativeMassResidual_contDiffOn_one {O : Set SpaceTime} (hO : IsOpen O)
    {v : SpaceTime → Space} {ρ : SpaceTime → ℝ}
    (hv : ContDiffOn ℝ 2 v O) (hρ : ContDiffOn ℝ 2 ρ O)
    (hρne : ∀ z ∈ O, ρ z ≠ 0) :
    ContDiffOn ℝ 1 (relativeMassResidual ρ v) O := by
  have hv₁ : ContDiffOn ℝ 1 v O := hv.of_le (by norm_num)
  have hρ₁ : ContDiffOn ℝ 1 ρ O := hρ.of_le (by norm_num)
  exact ((materialDerivative_contDiffOn_one hO hv₁ hρ).add
    (hρ₁.mul (spatialDivergence_contDiffOn_one hO hv))).div hρ₁ hρne

end ChaplyginBlowup.Acoustic
