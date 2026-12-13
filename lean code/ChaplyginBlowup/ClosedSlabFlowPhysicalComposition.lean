import ChaplyginBlowup.ClosedSlabFlowMeasure
import ChaplyginBlowup.ClosedSlabFlowVariation
import ChaplyginBlowup.FiniteCompleteFlowPhysicalComposition
import Mathlib.Topology.ContinuousMap.Compact

/-! Composition with the same particle flow and its inverse has the
required determinant and volume bounds under finite time regularity. -/

noncomputable section

open Set Finset MeasureTheory ContinuousLinearMap
open scoped ContDiff ENNReal BoundedContinuousFunction

namespace ChaplyginBlowup.Acoustic
open Sobolev TimeSobolev EulerContinuousTimeIntegral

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
theorem completeFlow_physicalComposition_geometry_of_closedPath {T : ℝ} (hT : 0 < T)
    {X v : SpaceTime → Space} (hFlow : ClosedSlabFlowRegularity T X v)
    (Ftime : SmoothTimeField (Icc (0:ℝ) T) Space Space) {P : Space → Trace T Space}
    (hP : ContDiff ℝ ∞ P)
    (hAX : ∀ (t : Icc (0:ℝ) T) x, Ftime.field t x = v (t,x))
    (hPX : ∀ x (t : Icc (0:ℝ) T), P x t = X (t,x))
    (hEq : ∀ x, P x = (ContinuousLinearMap.const ℝ (Icc (0:ℝ) T)) x+
      integral T hT.le (Ftime.superposition (P x)))
    (hPos : ∀ (t : Icc (0:ℝ) T) x, 0 < (velocityJacobian X (t,x)).det)
    {K : ℝ} (hK : 1 ≤ K)
    (hF : ∀ z ∈ Icc (0:ℝ) T ×ˢ (univ : Set Space), ‖velocityJacobian X z‖ ≤ K)
    (hG : ∀ z ∈ Icc (0:ℝ) T ×ˢ (univ : Set Space), ‖inverseFlowJacobian X z‖ ≤ K)
    {M : ℝ} (hM : 0 ≤ M) (hSpeed : ∀ (t : Icc (0:ℝ) T) x, ‖v (t,x)‖ ≤ M)
    (V : Icc (0:ℝ) T → Space → Space) (hV : ∀ s, ContDiff ℝ ∞ (V s))
    (hXV : ∀ (s : Icc (0:ℝ) T) x, X (s,V s x) = x) (hVX : ∀ s x, V s (X (s,x)) = x) (m : ℕ) :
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
  have hGeometry := completeFlow_measure_of_closedRates hT.le hFlow (closedFlow_spatialSlice_contDiff hP hPX)
    hK hM hF hG hSpeed V hV hXV hVX (a := 0) (R := 1) le_rfl zero_lt_one
  have hGrad (s t : I) := (hGeometry.2 s t).2.2
  have hμ : densityMeasure (fun x : Space => (conjugatingWeight 0 1 x)^2) = volume := by
    change (volume : Measure Space).withDensity _ = volume
    simp [conjugatingWeight]
  have hMapY (s t : I) : (volume : Measure Space).map (Y s t) ≤ ENNReal.ofReal (6*K^6) • volume := by
    simpa only [hμ,mul_zero,Real.rpow_zero,one_mul] using (hGeometry.2 s t).2.1
  let Xₜ (s : I) (x : Space) := X (s,x)
  have hXs (t : I) : ContDiff ℝ ∞ (Xₜ t) :=
    closedFlow_spatialSlice_contDiff hP hPX t
  have hYS (s t : I) : ContDiff ℝ ∞ (Y s t) := (hGeometry.2 s t).1
  have hXdet (s : I) (x : Space) : 0 < (fderiv ℝ (Xₜ s) x).det := hPos s x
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
  letI : CompactSpace I := isCompact_iff_compactSpace.mp isCompact_Icc
  let d (k : ℕ) (t : I) : ℝ := dist (Ftime.jet k t) 0
  have hd (k : ℕ) : Continuous (d k) := (Ftime.jet k).continuous.dist continuous_const
  choose A hA using fun k : ℕ => (isCompact_range (hd k)).bddAbove
  have hAn (k : ℕ) (t : I) : ‖Ftime.jet k t‖ ≤ A k := by
    rw [BoundedContinuousFunction.norm_def]
    exact hA k (mem_range_self t)
  let capV (k : ℕ) := max 0 (A k)
  have hCapV (k : ℕ) (t : I) (x : Space) :
      ‖iteratedFDeriv ℝ k (fun y => v (t,y)) x‖ ≤ capV k := by
    rw [show (fun y => v (t,y)) = Ftime.field t from (funext (hAX t)).symm,← Ftime.jet_eq]
    exact ((Ftime.jet k t).norm_coe_le_norm x).trans
      ((hAn k t).trans (le_max_right 0 (A k)))
  have hUniform := completeFlow_uniform_spatialJets_of_closedPath hT.le hFlow hKpos.le hF hG
    Ftime hP hAX hPX hEq V hV hXV capV (fun k => le_max_left 0 (A k)) hCapV
  have finite (k : ℕ) : ∃ C : ℝ, 0 ≤ C ∧
      (1 ≤ k → k ≤ m → ∀ (s t : I) x, ‖iteratedFDeriv ℝ k (Y s t) x‖ ≤ C) := by
    by_cases hk : 1 ≤ k ∧ k ≤ m
    · have hk' := hUniform k hk.1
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
