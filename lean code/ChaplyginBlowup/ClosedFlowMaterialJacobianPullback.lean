import ChaplyginBlowup.WeightedFlowCompositionOrderEnvelope
import ChaplyginBlowup.WeightedFlowMatrixPointwise
import ChaplyginBlowup.ClosedSlabFlowSecondTimeRates

/-! The speed Jacobian and its material rate are evaluated on the same
particle map before they enter the two exact matrix evolution formulas. -/

noncomputable section

open Set MeasureTheory
open scoped ContDiff ENNReal

namespace ChaplyginBlowup.Acoustic

set_option maxHeartbeats 13500000 in
theorem exists_closedFlow_materialJacobian_pullback_orderEnvelope :
    ∃ Cpull : ℝ, 1 ≤ Cpull ∧ ∀ {T a R C G : ℝ},
      0 ≤ a → a ≤ (3:ℝ)/2 → 1 ≤ R → 1 ≤ C → 1 ≤ G → ∀ (X v : SpaceTime → Space),
      let I := Icc (0:ℝ) T
      let χ := conjugatingWeight a R
      let μ := densityMeasure fun x => (χ x)^2
      let vJ := velocityJacobian v
      let vN := materialDerivative v vJ
      let M := vJ ∘ flowLift X
      let N := vN ∘ flowLift X
      (∀ (t : I), ContDiff ℝ ∞ (fun x => X (t,x)) ∧ ContDiff ℝ ∞ (fun x => vJ (t,x)) ∧
        ContDiff ℝ ∞ (fun x => vN (t,x))) →
      (∀ t : I, μ.map (fun x => X (t,x)) ≤ ENNReal.ofReal (Real.exp (C*G)) • μ) →
      (∀ (t : I) (m : ℕ), 0 < m → ∀ x, ‖iteratedFDeriv ℝ m (fun y => X (t,y)) x‖ ≤
        Real.exp (C*G*((m:ℝ)+1)^16)) →
      (∀ (t : I) (m : ℕ), let B := ENNReal.ofReal (Real.exp (C*G*((m:ℝ)+1)^16))
        eLpNorm (iteratedFDeriv ℝ m (fun x => vJ (t,x))) 2 μ ≤ B ∧
        eLpNorm (iteratedFDeriv ℝ m (fun x => vN (t,x))) 2 μ ≤ B) →
      ∀ t : I, ContDiff ℝ ∞ (fun x => M (t,x)) ∧ ContDiff ℝ ∞ (fun x => N (t,x)) ∧
        ∀ m : ℕ, let B := Real.exp (Cpull*C*G*((m:ℝ)+1)^16)
          (∀ x, ‖iteratedFDeriv ℝ m (fun y => M (t,y)) x‖ ≤ B) ∧
          eLpNorm (fun x => χ x • iteratedFDeriv ℝ m (fun y => M (t,y)) x) 2 volume ≤ ENNReal.ofReal B ∧
          eLpNorm (fun x => χ x • iteratedFDeriv ℝ m (fun y => N (t,y)) x) 2 volume ≤ ENNReal.ofReal B := by
  obtain ⟨Cemb,hEmb,embed⟩ := exists_weightedFlowMatrixPointwise_of_orderEnvelope
  let D := (2:ℝ)^17+7
  let Cpull := Cemb*D
  have hD : 1 ≤ D := by dsimp only [D]; norm_num
  refine ⟨Cpull,one_le_mul_of_one_le_of_one_le hEmb hD,?_⟩
  intro T a R C G ha ha' hR hC hG X v I χ μ vJ vN M N hS hMap hJet hL2 t
  let f (x : Space) := X (t,x)
  let g (x : Space) := vJ (t,x)
  let h (x : Space) := vN (t,x)
  let Mface (x : Space) := M (t,x)
  let Nface (x : Space) := N (t,x)
  obtain ⟨hf,hg,hh⟩ := hS t
  have hM : ContDiff ℝ ∞ Mface := hg.comp hf
  have hN : ContDiff ℝ ∞ Nface := hh.comp hf
  let D₁ := D*C
  have hD₁ : 1 ≤ D₁ := one_le_mul_of_one_le_of_one_le hD hC
  let Cost (m : ℕ) := Real.exp (D₁*G*((m:ℝ)+1)^16)
  have hML (m : ℕ) : eLpNorm (iteratedFDeriv ℝ m Mface) 2 μ ≤ ENNReal.ofReal (Cost m) :=
    weightedFlow_spatialJets_comp_orderEnvelope hf hg μ hC hG (hMap t) (hJet t) (fun m => (hL2 t m).1) m
  have hNL (m : ℕ) : eLpNorm (iteratedFDeriv ℝ m Nface) 2 μ ≤ ENNReal.ofReal (Cost m) :=
    weightedFlow_spatialJets_comp_orderEnvelope hf hh μ hC hG (hMap t) (hJet t) (fun m => (hL2 t m).2) m
  have hL (m : ℕ) : MemLp (iteratedFDeriv ℝ m Mface) 2 μ ∧ lpNorm (iteratedFDeriv ℝ m Mface) 2 μ ≤ Cost m := by
    have hm := ENat.natCast_le_of_coe_top_le_withTop le_rfl m
    have hmem : MemLp (iteratedFDeriv ℝ m Mface) 2 μ :=
      ⟨(hM.continuous_iteratedFDeriv hm).aestronglyMeasurable,(hML m).trans_lt ENNReal.ofReal_lt_top⟩
    have hBound := hML m
    refine ⟨hmem,?_⟩
    rwa [← ofReal_lpNorm hmem,ENNReal.ofReal_le_ofReal_iff (Real.exp_nonneg _)] at hBound
  have haAbs : |a| ≤ (3:ℝ)/2 := by rwa [abs_of_nonneg ha]
  have hBound := embed haAbs hR hD₁ hG hM hL
  have hχ (x : Space) : 1 ≤ χ x := by
    change 1 ≤ (1+‖x‖^2/R^2)^(a/2)
    exact Real.one_le_rpow (le_add_of_nonneg_right (div_nonneg (sq_nonneg _) (sq_nonneg _))) (by positivity)
  have hχcont := (conjugatingWeight_contDiff a R).continuous
  have hχ₀ (x : Space) : 0 ≤ χ x := zero_le_one.trans (hχ x)
  have hAmp : D₁ ≤ Cpull*C := by
    simpa only [D₁,Cpull,mul_assoc] using le_mul_of_one_le_left (zero_le_one.trans hD₁) hEmb
  refine ⟨hM,hN,?_⟩
  intro m B
  have hS : Cost m ≤ B := Real.exp_le_exp.mpr (mul_le_mul_of_nonneg_right
    (mul_le_mul_of_nonneg_right hAmp (zero_le_one.trans hG)) (by positivity))
  have hm := ENat.natCast_le_of_coe_top_le_withTop le_rfl m
  have hMd := eLpNorm_density_sq hχcont hχ₀ (hM.continuous_iteratedFDeriv hm)
  have hNd := eLpNorm_density_sq hχcont hχ₀ (hN.continuous_iteratedFDeriv hm)
  refine ⟨fun x => ?_,hMd.symm.le.trans ((hML m).trans (ENNReal.ofReal_le_ofReal hS)),
    hNd.symm.le.trans ((hNL m).trans (ENNReal.ofReal_le_ofReal hS))⟩
  refine (le_mul_of_one_le_left (norm_nonneg _) (hχ x)).trans ?_
  simpa only [B,Cpull,D₁,mul_assoc] using hBound m x

end ChaplyginBlowup.Acoustic
