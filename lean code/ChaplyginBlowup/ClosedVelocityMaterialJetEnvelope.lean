import ChaplyginBlowup.ClosedSoundVelocityTimeAndSpaceRates
import ChaplyginBlowup.FlowSpatialDifferentialEnvelope
import ChaplyginBlowup.FlowMaterialRateOrderEnvelope

/-! The actual velocity, its Jacobian, and the two actual material
rates share the same closed-time weighted spatial class. -/

noncomputable section

open Set MeasureTheory
open scoped ContDiff ENNReal

namespace ChaplyginBlowup.Acoustic

set_option maxHeartbeats 15000000 in
theorem closedSlab_velocityMaterialJets_orderEnvelope
    {T a R C G : ℝ} (hT : 0 < T) (hC : 1 ≤ C) (hG : 1 ≤ G)
    {v : SpaceTime → Space} (hv : ContDiff ℝ 2 v)
    (hV : ContDiffOn ℝ ∞ v (Icc (0:ℝ) T ×ˢ (univ : Set Space))) :
    let I := Icc (0:ℝ) T
    let vt := directional (1,0) v
    let J := velocityJacobian v
    let μ := densityMeasure fun x => (conjugatingWeight a R x)^2
    (∀ (t : I) (m : ℕ), let B := Real.exp (C*G*((m:ℝ)+1)^16)
      (MemLp (iteratedFDeriv ℝ m (fun x => v (t,x))) 2 μ ∧ lpNorm (iteratedFDeriv ℝ m (fun x => v (t,x))) 2 μ ≤ B) ∧
      MemLp (iteratedFDeriv ℝ m (fun x => vt (t,x))) 2 μ ∧ lpNorm (iteratedFDeriv ℝ m (fun x => vt (t,x))) 2 μ ≤ B) →
    (∀ (t : I) (m : ℕ) x, let B := Real.exp (C*G*((m:ℝ)+1)^16)
      ‖iteratedFDeriv ℝ m (fun y => v (t,y)) x‖ ≤ B ∧ ‖iteratedFDeriv ℝ m (fun y => vt (t,y)) x‖ ≤ B) →
    ∀ (t : I),
      let V (x : Space) := materialDerivative v v (t,x)
      let M (x : Space) := J (t,x)
      let N (x : Space) := materialDerivative v J (t,x)
      ContDiff ℝ ∞ V ∧ ContDiff ℝ ∞ M ∧ ContDiff ℝ ∞ N ∧
      ∀ (m : ℕ), let B := ENNReal.ofReal (Real.exp (((2:ℝ)^16+7)*(2:ℝ)^32*C*G*((m:ℝ)+1)^16))
        eLpNorm (iteratedFDeriv ℝ m V) 2 μ ≤ B ∧ eLpNorm (iteratedFDeriv ℝ m M) 2 μ ≤ B ∧
          eLpNorm (iteratedFDeriv ℝ m N) 2 μ ≤ B := by
  intro I vt J μ hL2 hPoint t V M N
  let S := I ×ˢ (univ : Set Space)
  let C₁ := (2:ℝ)^16*C
  let C₂ := (2:ℝ)^16*C₁
  have hC₁ : 1 ≤ C₁ := one_le_mul_of_one_le_of_one_le (by norm_num : (1:ℝ)≤2^16) hC
  have hC₂ : 1 ≤ C₂ := one_le_mul_of_one_le_of_one_le (by norm_num : (1:ℝ)≤2^16) hC₁
  have hCC₁ : C ≤ C₁ := le_mul_of_one_le_left (zero_le_one.trans hC) (by norm_num : (1:ℝ)≤2^16)
  have hCC₂ : C₁ ≤ C₂ := le_mul_of_one_le_left (zero_le_one.trans hC₁) (by norm_num : (1:ℝ)≤2^16)
  have expand {U W : ℝ} (h : U ≤ W) (m : ℕ) : Real.exp (U*G*((m:ℝ)+1)^16) ≤ Real.exp (W*G*((m:ℝ)+1)^16) :=
    Real.exp_le_exp.mpr (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right h (zero_le_one.trans hG)) (by positivity))
  let f (x : Space) := v (t,x)
  let ft (x : Space) := vt (t,x)
  obtain ⟨hVt,_,_,hComm⟩ := closedSlab_velocityTimeAndSpaceRates hT hv hV
  have hSlice {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E] {f : SpaceTime → E}
      (hf : ContDiffOn ℝ ∞ f S) : ContDiff ℝ ∞ (fun x => f (t,x)) :=
    contDiffOn_univ.mp (hf.comp (contDiff_const.prodMk contDiff_id).contDiffOn
      (fun _ _ => ⟨t.property,mem_univ _⟩))
  have hf : ContDiff ℝ ∞ f := hSlice hV
  have hft : ContDiff ℝ ∞ ft := hSlice hVt
  obtain ⟨hM,hMF⟩ := spatialFDeriv_orderEnvelope hf μ (zero_le_one.trans hC) hG
    (fun m => (hL2 t (m+1)).1) (fun m x => (hPoint t (m+1) x).1)
  obtain ⟨hMt,hMtF⟩ := spatialFDeriv_orderEnvelope hft μ (zero_le_one.trans hC) hG
    (fun m => (hL2 t (m+1)).2) (fun m x => (hPoint t (m+1) x).2)
  obtain ⟨_,hD⟩ := spatialFDeriv_orderEnvelope hM μ (zero_le_one.trans hC₁) hG
    (fun m => ⟨(hMF (m+1)).1,(hMF (m+1)).2.1⟩) (fun m x => (hMF (m+1)).2.2 x)
  have timeJ : (fun x => directional (1,0) J (t,x)) = fderiv ℝ ft :=
    funext fun x => hComm ⟨t.property,mem_univ x⟩
  have eBound {E : Type} [NormedAddCommGroup E] {F : Space → E} (hM : MemLp F 2 μ) {B : ℝ}
      (hL : lpNorm F 2 μ ≤ B) : eLpNorm F 2 μ ≤ ENNReal.ofReal B := by
    rw [← ofReal_lpNorm hM]
    exact ENNReal.ofReal_le_ofReal hL
  have hF (m : ℕ) : eLpNorm (iteratedFDeriv ℝ m f) 2 μ ≤
      ENNReal.ofReal (Real.exp (C₂*G*((m:ℝ)+1)^16)) :=
    eBound (hL2 t m).1.1 ((hL2 t m).1.2.trans (expand (hCC₁.trans hCC₂) m))
  have hFt (m : ℕ) : eLpNorm (iteratedFDeriv ℝ m ft) 2 μ ≤
      ENNReal.ofReal (Real.exp (C₂*G*((m:ℝ)+1)^16)) :=
    eBound (hL2 t m).2.1 ((hL2 t m).2.2.trans (expand (hCC₁.trans hCC₂) m))
  have hTimeJs : ContDiff ℝ ∞ (fun x => directional (1,0) J (t,x)) := by rw [timeJ]; exact hMt
  have hTJ (m : ℕ) : eLpNorm (iteratedFDeriv ℝ m (fun x => directional (1,0) J (t,x))) 2 μ ≤
      ENNReal.ofReal (Real.exp (C₂*G*((m:ℝ)+1)^16)) := by
    rw [timeJ]
    exact eBound (hMtF m).1 ((hMtF m).2.1.trans (expand hCC₂ m))
  have hv1 : ContDiff ℝ 1 v := hv.of_le (by norm_num)
  have hJ1 : ContDiff ℝ 1 J := contDiffOn_univ.mp
    (velocityJacobian_contDiffOn_one_of_two isOpen_univ hv.contDiffOn)
  obtain ⟨hVs,hVL⟩ := materialDerivative_weighted_orderEnvelope (a := a) (R := R) v v t hC₂ hG hv1 hf hf hft
    (fun m x => ((hMF m).2.2 x).trans (expand hCC₂ m)) hF hFt
  obtain ⟨hNs,hNL⟩ := materialDerivative_weighted_orderEnvelope (a := a) (R := R) v J t hC₂ hG hJ1 hM hf hTimeJs
    (fun m x => (hD m).2.2 x) hF hTJ
  refine ⟨hVs,hM,hNs,?_⟩
  intro m B
  have coeff : ((2:ℝ)^16+7)*C₂ = ((2:ℝ)^16+7)*(2:ℝ)^32*C := by dsimp only [C₂,C₁]; ring
  have hCbound : C₁ ≤ ((2:ℝ)^16+7)*C₂ :=
    hCC₂.trans (le_mul_of_one_le_left (zero_le_one.trans hC₂) (by norm_num))
  refine ⟨?_,eBound (hMF m).1 ((hMF m).2.1.trans ?_),?_⟩
  · simpa only [B,coeff,mul_assoc] using hVL m
  · rw [← coeff]
    exact expand hCbound m
  · simpa only [B,coeff,mul_assoc] using hNL m

end ChaplyginBlowup.Acoustic
