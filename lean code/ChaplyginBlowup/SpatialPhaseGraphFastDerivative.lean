import ChaplyginBlowup.SpatialWeakOrderedProduct

/-! Separate the angular derivative from the derivative in the spatial
variables on a physical slice of the phase graph. -/

noncomputable section
open ContinuousLinearMap
namespace ChaplyginBlowup.Acoustic

theorem fderiv_spatial_phaseGraph_split {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    {V : Space × ℝ → E} {φ : Space → ℝ} (freq : ℝ) (x : Space)
    (hV : DifferentiableAt ℝ V (x,freq*φ x)) (hφ : DifferentiableAt ℝ φ x) :
    let D := fderiv ℝ V (x,freq*φ x)
    let m := fderiv ℝ φ x
    fderiv ℝ (fun y => V (y,freq*φ y)) x =
      D.comp (inl ℝ Space ℝ)+freq • m.smulRight (D (0,1)) := by
  intro D m
  let J := (ContinuousLinearMap.id ℝ Space).prod (freq • m)
  have graph : HasFDerivAt (fun y : Space => (y,freq*φ y)) J x :=
    (hasFDerivAt_id x).prodMk (hφ.hasFDerivAt.const_smul freq)
  have derivative : HasFDerivAt (fun y => V (y,freq*φ y)) (D.comp J) x := hV.hasFDerivAt.comp x graph
  rw [derivative.fderiv]
  ext e
  change D (e,freq*(m e)) = D (e,0)+freq • ((m e) • D (0,1))
  have split : (e,freq*(m e)) = (e,0)+(freq*(m e)) • ((0:Space),(1:ℝ)) := by ext <;> simp
  rw [split,map_add,map_smul,smul_smul]

end ChaplyginBlowup.Acoustic
