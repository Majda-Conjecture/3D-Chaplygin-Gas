import ChaplyginBlowup.CompactReferenceData
import ChaplyginBlowup.WeightedCutoffJetLimit

/-! The two cutoffs in the compact-data transfer conserve the interior
data and make the exterior data small in each fixed spatial Sobolev order. -/

noncomputable section

open Filter MeasureTheory Set
open scoped ContDiff ENNReal Topology

namespace ChaplyginBlowup.Gluing

open Acoustic

private theorem outerCutoff_inv_smul (A r : ℝ) (x : Space) :
    outerCutoff A (r⁻¹ • x) = outerCutoff (A*r) x := by
  have hScale : (4*A)⁻¹*r⁻¹ = (4*(A*r))⁻¹ := by
    rw [show 4*(A*r) = r*(4*A) by ring,mul_inv_rev r (4*A)]
  simp only [outerCutoff,cutoffScale,smul_smul,hScale]

private theorem cutoff_jets_tendsto {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    {g : Space → E} (hg : ContDiff ℝ ∞ g)
    (hL2 : ∀ m, MemLp (iteratedFDeriv ℝ m g) 2 (volume : Measure Space)) (m : ℕ) :
    let R (k : ℕ) := 8*((k:ℝ)+1)
    (Tendsto (fun k => eLpNorm
      (fun x => iteratedFDeriv ℝ m (fun y => outerCutoff (R k) y • g y) x -
        iteratedFDeriv ℝ m g x) 2 (volume : Measure Space)) atTop (𝓝 0)) ∧
    Tendsto (fun k => eLpNorm
      (iteratedFDeriv ℝ m (fun x => ((1-outerCutoff (R k/8) x)*outerCutoff (R k) x) • g x))
      2 (volume : Measure Space)) atTop (𝓝 0) := by
  intro R
  let χe : Space → ℝ := fun x => (1-outerCutoff 1 x)*outerCutoff 8 x
  have hχe : ContDiff ℝ ∞ χe :=
    (contDiff_const.sub (outerCutoff_smooth 1)).mul (outerCutoff_smooth 8)
  have hSupport : HasCompactSupport χe :=
    (outerCutoff_compact (by norm_num : (0:ℝ) < 8)).mul_left
      (f := fun x => 1-outerCutoff 1 x)
  have hInner (x : Space) (hx : ‖x‖ < 1) : χe x = 0 := by
    simp only [χe,outerCutoff_inner one_pos hx.le,sub_self,zero_mul]
  have hr (k : ℕ) : R k/8 = (k:ℝ)+1 := by
    dsimp only [R]
    ring
  constructor
  · have h := Sobolev.scaledCutoff_jet_converges_measure (a := (1:ℝ))
      (outerCutoff_smooth 8) (outerCutoff_compact (by norm_num : (0:ℝ) < 8))
      (by norm_num : (0:ℝ) < 8) (fun x hx => outerCutoff_inner (by norm_num) hx.le)
      (volume : Measure Space) hg hL2 m
    simpa only [outerCutoff_inv_smul,one_smul,R] using h
  · have h := Sobolev.scaledCutoff_jet_converges_measure
      hχe hSupport one_pos hInner (volume : Measure Space) hg hL2 m
    simpa only [χe,outerCutoff_inv_smul,hr,R,one_mul,zero_smul,sub_zero] using h

/-- On the radii `8*(k+1)`, the reference cutoff tends to the same
initial perturbation and the exterior cutoff tends to zero. The limits
hold in the L² norm of each actual spatial derivative of velocity and
density perturbation. -/
theorem compact_initialData_cutoff_jets_tendsto (d : Data)
    (hv : ContDiff ℝ ∞ d.v) (hρ : ContDiff ℝ ∞ (fun x => d.ρ x-1))
    (hv₂ : ∀ m, MemLp (iteratedFDeriv ℝ m d.v) 2 (volume : Measure Space))
    (hρ₂ : ∀ m, MemLp (iteratedFDeriv ℝ m (fun x => d.ρ x-1)) 2 (volume : Measure Space))
    (m : ℕ) :
    let R (k : ℕ) := 8*((k:ℝ)+1)
    (Tendsto (fun k => eLpNorm
      (fun x => iteratedFDeriv ℝ m (compactReferenceData (R k) d).v x - iteratedFDeriv ℝ m d.v x)
      2 (volume : Measure Space)) atTop (𝓝 0)) ∧
    (Tendsto (fun k => eLpNorm
      (fun x => iteratedFDeriv ℝ m (fun y => (compactReferenceData (R k) d).ρ y-1) x -
        iteratedFDeriv ℝ m (fun y => d.ρ y-1) x) 2 (volume : Measure Space)) atTop (𝓝 0)) ∧
    (Tendsto (fun k => eLpNorm (iteratedFDeriv ℝ m (compactExteriorData (R k) d).v)
      2 (volume : Measure Space)) atTop (𝓝 0)) ∧
    Tendsto (fun k => eLpNorm (iteratedFDeriv ℝ m (fun x => (compactExteriorData (R k) d).ρ x-1))
      2 (volume : Measure Space)) atTop (𝓝 0) := by
  intro R
  have hvCut := cutoff_jets_tendsto hv hv₂ m
  have hρCut := cutoff_jets_tendsto hρ hρ₂ m
  have href (r : ℝ) (x : Space) :
      (compactReferenceData r d).ρ x-1 = outerCutoff r x • (d.ρ x-1) := by
    change (1+outerCutoff r x*(d.ρ x-1))-1 = outerCutoff r x*(d.ρ x-1)
    ring
  have hext (r : ℝ) (x : Space) :
      (compactExteriorData r d).ρ x-1 = ((1-outerCutoff (r/8) x)*outerCutoff r x) • (d.ρ x-1) := by
    change (1+(1-outerCutoff (r/8) x)*outerCutoff r x*(d.ρ x-1))-1 =
      (1-outerCutoff (r/8) x)*outerCutoff r x*(d.ρ x-1)
    ring
  exact ⟨hvCut.1,by simpa only [href] using hρCut.1,
    hvCut.2,by simpa only [hext] using hρCut.2⟩

end ChaplyginBlowup.Gluing
