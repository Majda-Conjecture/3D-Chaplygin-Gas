import ChaplyginBlowup.CompactInitialFourierSize
import ChaplyginBlowup.CompactInitialRadius

/-! Quantitative Fourier sizes of the two initial data on the same admissible radius. -/

noncomputable section
open Set Filter MeasureTheory
open scoped ContDiff ENNReal
namespace ChaplyginBlowup.Gluing
open Acoustic

private theorem eLpNorm_le_of_cutoff_error {E : Type*} [NormedAddCommGroup E]
    {a b : Space → E} (ha : AEStronglyMeasurable a volume) (hb : AEStronglyMeasurable b volume)
    {δ B : ℝ} (hδ : 0 ≤ δ) (hB : 0 ≤ B)
    (he : eLpNorm (fun x => a x-b x) 2 volume ≤ ENNReal.ofReal δ)
    (h : eLpNorm b 2 volume ≤ ENNReal.ofReal B) :
    eLpNorm a 2 volume ≤ ENNReal.ofReal (B+δ) := calc
  _ = eLpNorm ((a-b)+b) 2 volume := by rw [sub_add_cancel]
  _ ≤ eLpNorm (a-b) 2 volume+eLpNorm b 2 volume := eLpNorm_add_le (ha.sub hb) hb (by norm_num)
  _ ≤ ENNReal.ofReal δ+ENNReal.ofReal B := add_le_add he h
  _ = _ := by rw [← ENNReal.ofReal_add hδ hB,add_comm]

private theorem cutoff_smooth_compact {d : Data} {D : Data} {χ : Space → ℝ}
    (hχ : ContDiff ℝ ∞ χ) (hc : HasCompactSupport χ)
    (hv : ContDiff ℝ ∞ d.v) (hρ : ContDiff ℝ ∞ (fun x => d.ρ x-1))
    (hV : D.v = fun x => χ x • d.v x)
    (hR : (fun x => D.ρ x-1) = fun x => χ x*(d.ρ x-1)) :
    ContDiff ℝ ∞ D.v ∧ HasCompactSupport D.v ∧
      ContDiff ℝ ∞ (fun x => D.ρ x-1) ∧ HasCompactSupport (fun x => D.ρ x-1) := by
  rw [hV,hR]
  exact ⟨hχ.smul hv,hc.smul_right,hχ.mul hρ,hc.mul_right⟩

/-- Both prescribed cutoffs give smooth compact velocity and density perturbations. -/
theorem compactData_smooth_compact {R : ℝ} (hR : 0 < R) (d : Data)
    (hv : ContDiff ℝ ∞ d.v) (hρ : ContDiff ℝ ∞ (fun x => d.ρ x-1)) :
    (ContDiff ℝ ∞ (compactReferenceData R d).v ∧ HasCompactSupport (compactReferenceData R d).v ∧
      ContDiff ℝ ∞ (fun x => (compactReferenceData R d).ρ x-1) ∧ HasCompactSupport (fun x => (compactReferenceData R d).ρ x-1)) ∧
    (ContDiff ℝ ∞ (compactExteriorData R d).v ∧ HasCompactSupport (compactExteriorData R d).v ∧
      ContDiff ℝ ∞ (fun x => (compactExteriorData R d).ρ x-1) ∧ HasCompactSupport (fun x => (compactExteriorData R d).ρ x-1)) := by
  let χ := outerCutoff R
  let ψ := fun x => (1-outerCutoff (R/8) x)*outerCutoff R x
  have href : (fun x => (compactReferenceData R d).ρ x-1) = fun x => χ x*(d.ρ x-1) := by
    funext x
    change 1+χ x*(d.ρ x-1)-1 = _
    ring
  have hext : (fun x => (compactExteriorData R d).ρ x-1) = fun x => ψ x*(d.ρ x-1) := by
    funext x
    change 1+ψ x*(d.ρ x-1)-1 = _
    ring
  obtain ⟨hRV,cRV,hRD,cRD⟩ := cutoff_smooth_compact (d := d)
    (D := compactReferenceData R d) (outerCutoff_smooth R) (outerCutoff_compact hR) hv hρ rfl href
  obtain ⟨hEV,cEV,hED,cED⟩ := cutoff_smooth_compact (d := d)
    (D := compactExteriorData R d) (χ := ψ) ((contDiff_const.sub (outerCutoff_smooth (R/8))).mul (outerCutoff_smooth R))
    (outerCutoff_compact hR).mul_left hv hρ rfl hext
  exact ⟨⟨hRV,cRV,hRD,cRD⟩,hEV,cEV,hED,cED⟩

/-- At one radius retaining the central cone, the reference datum pays only
the prescribed cutoff tolerance in each tensor bound. The exterior datum
has arbitrarily small size in the manuscript's original Fourier convention. -/
theorem exists_cutoff_dataSize_bounds {T : ℝ} (hT : 0 ≤ T) (d : Data)
    (hv : ContDiff ℝ ∞ d.v) (hρ : ContDiff ℝ ∞ (fun x => d.ρ x-1))
    (hv₂ : ∀ j, MemLp (iteratedFDeriv ℝ j d.v) 2 (volume : Measure Space))
    (hρ₂ : ∀ j, MemLp (iteratedFDeriv ℝ j (fun x => d.ρ x-1)) 2 (volume : Measure Space))
    (m : ℕ) {Bv Br δ : ℝ} (hBv : 0 ≤ Bv) (hBr : 0 ≤ Br) (hδ : 0 < δ)
    (hV : ∀ j ≤ m, eLpNorm (iteratedFDeriv ℝ j d.v) 2 (volume : Measure Space) ≤ ENNReal.ofReal Bv)
    (hD : ∀ j ≤ m, eLpNorm (iteratedFDeriv ℝ j (fun x => d.ρ x-1)) 2 (volume : Measure Space) ≤ ENNReal.ofReal Br) :
    ∃ R : ℝ, 8*(1+3*T) < R ∧ (∀ j ≤ m, CutoffJetBounds d R j (ENNReal.ofReal δ)) ∧
      dataSize m (compactReferenceData R d) ≤ ENNReal.ofReal ((2:ℝ)^m*(2*(Bv+δ)+(Br+δ))) ∧
      dataSize m (compactExteriorData R d) ≤ ENNReal.ofReal ((2:ℝ)^m*(3*δ)) := by
  obtain ⟨R,hLarge,hJets⟩ := exists_large_compact_initial_radius T d hv hρ hv₂ hρ₂ m (ENNReal.ofReal_pos.mpr hδ)
  have hR : 0 < R := lt_trans (by positivity) hLarge
  obtain ⟨⟨hRV,cRV,hRD,cRD⟩,hEV,cEV,hED,cED⟩ := compactData_smooth_compact hR d hv hρ
  refine ⟨R,hLarge,hJets,dataSize_le_of_compact_tensor_bounds _ m hRV cRV hRD cRD
    (add_nonneg hBv hδ.le) (add_nonneg hBr hδ.le) ?_ ?_,?_⟩
  · intro j hj
    exact eLpNorm_le_of_cutoff_error (hRV.continuous_iteratedFDeriv (ENat.natCast_le_of_coe_top_le_withTop le_rfl j)).aestronglyMeasurable
      (hv₂ j).1 hδ.le hBv (hJets j hj).1.le (hV j hj)
  · intro j hj
    exact eLpNorm_le_of_cutoff_error (hRD.continuous_iteratedFDeriv (ENat.natCast_le_of_coe_top_le_withTop le_rfl j)).aestronglyMeasurable
      (hρ₂ j).1 hδ.le hBr (hJets j hj).2.1.le (hD j hj)
  · simpa only [show 2*δ+δ = 3*δ by ring] using
      dataSize_le_of_compact_tensor_bounds _ m hEV cEV hED cED hδ.le hδ.le
        (fun j hj => (hJets j hj).2.2.1.le) (fun j hj => (hJets j hj).2.2.2.le)

end ChaplyginBlowup.Gluing
