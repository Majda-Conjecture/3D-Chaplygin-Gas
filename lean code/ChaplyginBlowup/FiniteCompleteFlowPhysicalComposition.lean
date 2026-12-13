import ChaplyginBlowup.FiniteFlowJetSobolev
import ChaplyginBlowup.LagrangianFlowBounds

/-! Composition in the displacement estimate uses the map from one
particle time to another. Its change of volume, determinant lower
bound, and Sobolev bounds below all refer to that same map. -/
noncomputable section
open Set Finset MeasureTheory ContinuousLinearMap
open scoped ContDiff ENNReal

namespace ChaplyginBlowup.Acoustic
open Sobolev

private theorem determinant_inverse_slices {f g : Space → Space}
    (hf : Differentiable ℝ f) (hg : Differentiable ℝ g)
    (hId : ∀ x, f (g x) = x) (x : Space) :
    (fderiv ℝ f (g x)).det*(fderiv ℝ g x).det = 1 := by
  have eq : f ∘ g = id := funext hId
  have hc : (fderiv ℝ f (g x)).comp (fderiv ℝ g x) = 1 := by
    rw [← fderiv_comp x (hf (g x)) (hg x),eq,fderiv_id]
    rfl
  have h : (fderiv ℝ f (g x)).toLinearMap.comp (fderiv ℝ g x).toLinearMap = LinearMap.id :=
    congrArg (fun L : Space →L[ℝ] Space => L.toLinearMap) hc
  simpa only [LinearMap.det_comp,LinearMap.det_id] using
    congrArg (fun L : Space →ₗ[ℝ] Space => L.det) h

set_option maxHeartbeats 8000000 in
theorem completeFlow_physicalComposition_geometry_of_slab_equation {T : ℝ} (hT : 0 < T)
    {O U : Set SpaceTime} (hO : IsOpen O) (hU : IsOpen U)
    {X v : SpaceTime → Space} (hX : ContDiffOn ℝ ∞ X O) (hv : ContDiffOn ℝ ∞ v U)
    (hMap : MapsTo (flowLift X) O U) (hFlow : EqOn (directional (1,0) X) (v ∘ flowLift X) O)
    (hInit : ∀ x, X (0,x) = x) (hInv : ∀ z ∈ O, IsUnit (velocityJacobian X z))
    (hSlab : Icc (0:ℝ) T ×ˢ (univ : Set Space) ⊆ O) {K : ℝ} (hK : 1 ≤ K)
    (hF : ∀ z ∈ Icc (0:ℝ) T ×ˢ (univ : Set Space), ‖velocityJacobian X z‖ ≤ K)
    (hG : ∀ z ∈ Icc (0:ℝ) T ×ˢ (univ : Set Space), ‖inverseFlowJacobian X z‖ ≤ K)
    (hPhysical : Icc (0:ℝ) T ×ˢ (univ : Set Space) ⊆ U)
    {M : ℝ} (hM : 0 ≤ M) (hSpeed : ∀ (t : Icc (0:ℝ) T) x, ‖v (t,x)‖ ≤ M)
    (V : Icc (0:ℝ) T → Space → Space) (hV : ∀ s, ContDiff ℝ ∞ (V s))
    (hXV : ∀ (s : Icc (0:ℝ) T) x, X (s,V s x) = x) (hVX : ∀ s x, V s (X (s,x)) = x) (m : ℕ)
    (B : ℕ → ℝ) (hB₀ : ∀ i, 0 ≤ B i)
    (hVelo : ∀ i ≤ m, ∀ (t : Icc (0:ℝ) T) x,
      ‖iteratedFDeriv ℝ i (fun y => v (t,y)) x‖ ≤ B i) :
    let I := Icc (0:ℝ) T
    let Y (s t : I) (x : Space) := X (t,V s x)
    ∃ L : ℝ, 1 ≤ L ∧ ∀ (s t : I),
    ContDiff ℝ ∞ (Y s t) ∧
    (∀ x, (6*K^6)⁻¹ ≤ (fderiv ℝ (Y s t) x).det) ∧
    (volume : Measure Space).map (Y s t) ≤ ENNReal.ofReal (6*K^6) • volume ∧
    (∀ x, ‖fderiv ℝ (Y s t) x‖ ≤ K^2+1 ∧
      ‖fderiv ℝ (fun y => Y s t y-y) x‖ ≤ K^2+1) ∧
    ∀ k, 1 ≤ k → k ≤ m → ∀ x, ‖iteratedFDeriv ℝ k (Y s t) x‖ ≤ L^k := by
  intro I Y
  have hKpos := zero_lt_one.trans_le hK
  have hGeometry := completeFlow_measure_of_slab_equation hT.le hO hX hFlow hInv hSlab hK hM
    hF hG hSpeed V hV hXV hVX (a := 0) (R := 1) le_rfl zero_lt_one
  have hGrad (s t : I) := (hGeometry.2 s t).2.2
  have hμ : densityMeasure (fun x : Space => (conjugatingWeight 0 1 x)^2) = volume := by
    change (volume : Measure Space).withDensity _ = volume
    simp [conjugatingWeight]
  have hMapY (s t : I) : (volume : Measure Space).map (Y s t) ≤ ENNReal.ofReal (6*K^6) • volume := by
    simpa only [hμ,mul_zero,Real.rpow_zero,one_mul] using (hGeometry.2 s t).2.1
  let Xₜ (s : I) (x : Space) := X (s,x)
  have hXs (t : I) : ContDiff ℝ ∞ (Xₜ t) := contDiffOn_univ.mp
    (hX.comp (contDiff_const.prodMk contDiff_id).contDiffOn (fun x _ => hSlab ⟨t.property,mem_univ x⟩))
  have hYS (s t : I) : ContDiff ℝ ∞ (Y s t) := (hGeometry.2 s t).1
  have hXdet (s : I) (x : Space) : 0 < (fderiv ℝ (Xₜ s) x).det := by
    have hp := flowDeterminant_pos hO hU hX hv hMap hFlow hInit (a := x)
      (fun r hr => hSlab ⟨hr,mem_univ x⟩) s.property
    rw [Piola.jacobian_eq_matrix ((hXs s).differentiable (by simp) x),LinearMap.det_toMatrix] at hp
    exact hp
  have hVdet (s : I) (x : Space) : 0 < (fderiv ℝ (V s) x).det := by
    have h := determinant_inverse_slices ((hXs s).differentiable (by simp))
      ((hV s).differentiable (by simp)) (hXV s) x
    by_contra! hn
    exact (not_lt_of_ge (mul_nonpos_of_nonneg_of_nonpos (hXdet s (V s x)).le hn)) (h.symm ▸ zero_lt_one)
  have hDet (s t : I) (x : Space) : 0 < (fderiv ℝ (Y s t) x).det := by
    change 0 < (fderiv ℝ (Xₜ t ∘ V s) x).det
    rw [fderiv_comp x ((hXs t).differentiable (by simp) _) ((hV s).differentiable (by simp) _)]
    change 0 < LinearMap.det
      ((fderiv ℝ (Xₜ t) (V s x)).toLinearMap.comp (fderiv ℝ (V s) x).toLinearMap)
    rw [LinearMap.det_comp]
    exact mul_pos (hXdet t (V s x)) (hVdet s x)
  have hId (s t : I) (x : Space) : Y t s (Y s t x) = x := by
    dsimp only [Y]
    rw [hVX,hXV]
  have hLow (s t : I) (x : Space) : (6*K^6)⁻¹ ≤ (fderiv ℝ (Y s t) x).det := by
    let D := fderiv ℝ (Y t s) (Y s t x)
    let F := fderiv ℝ (Y s t) x
    have hFE : D.det*F.det = 1 := determinant_inverse_slices ((hYS t s).differentiable (by simp))
      ((hYS s t).differentiable (by simp)) (hId s t) x
    have hInvDet : D.det = F.det⁻¹ := by
      rw [← one_div,eq_div_iff (hDet s t x).ne']
      exact hFE
    have hD : |D.det| ≤ 6*K^6 := (abs_det_spaceMap_le D).trans (calc
      _ ≤ 6*(K^2)^3 := mul_le_mul_of_nonneg_left
        (pow_le_pow_left₀ (norm_nonneg _) (hGrad t s (Y s t x)) 3) (by norm_num)
      _ = _ := by ring)
    apply (inv_le_comm₀ (by positivity : 0 < 6*K^6) (hDet s t x)).mpr
    have hDpos : 0 < D.det := hDet t s (Y s t x)
    rw [abs_of_pos hDpos,hInvDet] at hD
    exact hD
  have hUniform := completeFlow_uniform_spatialJets_of_slab_equation hT hO hU hX hv hMap hFlow hInv
    hSlab hPhysical hKpos.le hF hG V hV hXV B hB₀ hVelo
  have finite (k : ℕ) : ∃ C : ℝ, 0 ≤ C ∧
      (1 ≤ k → k ≤ m → ∀ (s t : I) x, ‖iteratedFDeriv ℝ k (Y s t) x‖ ≤ C) := by
    by_cases hk : 1 ≤ k ∧ k ≤ m
    · have hk' := hUniform k hk.1 hk.2
      obtain ⟨C,hC,hb⟩ := hk'
      exact ⟨C,hC,fun _ _ => hb⟩
    · exact ⟨0,le_rfl,fun h₁ h₂ => (hk ⟨h₁,h₂⟩).elim⟩
  choose C hC hb using finite
  let L := 1+∑ k ∈ range (m+1), C k
  have hL : 1 ≤ L := le_add_of_nonneg_right (sum_nonneg fun k _ => hC k)
  refine ⟨L,hL,fun s t => ⟨hYS s t,hLow s t,hMapY s t,?_,?_⟩⟩
  · intro x
    have hf := (hYS s t).differentiable (by simp) x
    refine ⟨(hGrad s t x).trans (le_add_of_nonneg_right zero_le_one),?_⟩
    have hDisp : HasFDerivAt (fun y => Y s t y-y)
        (fderiv ℝ (Y s t) x-ContinuousLinearMap.id ℝ Space) x :=
      hf.hasFDerivAt.sub (hasFDerivAt_id (𝕜 := ℝ) x)
    rw [hDisp.fderiv]
    exact (norm_sub_le _ _).trans (add_le_add (hGrad s t x) norm_id_le)
  · intro k hk hkm x
    have hSum := single_le_sum (s := range (m+1)) (fun i _ => hC i) (mem_range.mpr (Nat.lt_succ_of_le hkm))
    exact (hb k hk hkm s t x).trans (hSum.trans ((le_add_of_nonneg_left zero_le_one).trans (le_self_pow₀ hL (by omega))))

end ChaplyginBlowup.Acoustic
