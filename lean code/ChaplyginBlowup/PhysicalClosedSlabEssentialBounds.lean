import ChaplyginBlowup.LagrangianChangeOfVariables
import ChaplyginBlowup.SpatialCoefficientTraceContinuity
import Mathlib.MeasureTheory.Measure.OpenPos

/-! The physical essential supremum controls every closed-time evaluation of
a continuous coefficient, including its evaluations on particle trajectories. -/

noncomputable section

open Set Filter MeasureTheory
open scoped ENNReal BoundedContinuousFunction

namespace ChaplyginBlowup.Acoustic

/-- A continuous closed-slab field satisfies the essential bound from the
open physical cylinder at each point of both end slices. -/
theorem norm_le_slab_lpNorm_of_continuousOn {T : ℝ} (hT : 0 < T)
    {E : Type*} [NormedAddCommGroup E] {f : SpaceTime → E}
    (hf : ContinuousOn f (Icc 0 T ×ˢ (univ : Set Space)))
    (hm : MemLp f ⊤ (slabVolume T)) :
    ∀ z ∈ Icc 0 T ×ˢ (univ : Set Space), ‖f z‖ ≤ lpNorm f ⊤ (slabVolume T) := by
  let K := lpNorm f ⊤ (slabVolume T)
  let S := Icc (0:ℝ) T ×ˢ (univ : Set Space)
  let O := Ioo (0:ℝ) T ×ˢ (univ : Set Space)
  have hOS : O ⊆ S := prod_mono Ioo_subset_Icc_self Subset.rfl
  have hCl : S ⊆ closure O := by
    dsimp only [S,O]
    rw [closure_prod_eq,closure_Ioo hT.ne,closure_univ]
  have hEq : (fun z => max ‖f z‖ K) =ᵐ[volume.restrict O] fun _ => K :=
    (ae_le_lpNorm_exponent_top hm).mono fun _ hx => max_eq_right hx
  have hCont : ContinuousOn (fun z => max ‖f z‖ K) S := continuous_max.comp_continuousOn (hf.norm.prodMk continuousOn_const)
  have hOpen := Measure.eqOn_open_of_ae_eq hEq (isOpen_Ioo.prod isOpen_univ)
    (hCont.mono hOS) continuousOn_const
  have hClosed := hOpen.of_subset_closure hCont continuousOn_const hOS hCl
  exact fun z hz => (le_max_left _ _).trans (hClosed hz).le

/-- Closed-time continuity in the bounded spatial norm supplies the finite
essential bound itself for the original representative. -/
theorem HasContinuousBoundedSpatialDerivativesTo.norm_le_slab_lpNorm
    {T : ℝ} (hT : 0 < T) {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    {f : SpaceTime → E} {n : ℕ}
    (hf : HasContinuousBoundedSpatialDerivativesTo n (fun (t : Icc (0:ℝ) T) x => f (t,x))) :
    MemLp f ⊤ (slabVolume T) ∧
      ∀ z ∈ Icc 0 T ×ˢ (univ : Set Space), ‖f z‖ ≤ lpNorm f ⊤ (slabVolume T) := by
  obtain ⟨G,hG,hRep⟩ := hf [] (Nat.zero_le n)
  let g (z : SpaceTime) := G (projIcc 0 T hT.le z.1) z.2
  have hgc : Continuous g := continuous_eval.comp
    ((hG.comp (continuous_projIcc.comp continuous_fst)).prodMk continuous_snd)
  have he (z : SpaceTime) (hz : z.1 ∈ Icc 0 T) : g z = f z := by
    dsimp only [g]
    rw [projIcc_of_mem hT.le hz]
    exact hRep ⟨z.1,hz⟩ z.2
  have hc : ContinuousOn f (Icc 0 T ×ˢ (univ : Set Space)) :=
    hgc.continuousOn.congr fun z hz => (he z hz.1).symm
  let W : ContinuousMap (Icc (0:ℝ) T) (BoundedContinuousFunction Space E) := ⟨G,hG⟩
  have hmeas : MeasurableSet (Ioo (0:ℝ) T ×ˢ (univ : Set Space)) :=
    measurableSet_Ioo.prod MeasurableSet.univ
  have hsub : Ioo (0:ℝ) T ×ˢ (univ : Set Space) ⊆ Icc 0 T ×ˢ univ :=
    prod_mono Ioo_subset_Icc_self Subset.rfl
  have hBound : ∀ᵐ z ∂slabVolume T, ‖f z‖ ≤ ‖W‖ := by
    filter_upwards [ae_restrict_mem hmeas] with z hz
    let t : Icc (0:ℝ) T := ⟨z.1,(hsub hz).1⟩
    have hr : G t z.2 = f z := hRep t z.2
    rw [← hr]
    exact ((G t).norm_coe_le_norm z.2).trans (W.norm_coe_le_norm t)
  have hm := memLp_top_of_bound ((hc.mono hsub).aestronglyMeasurable hmeas) ‖W‖ hBound
  exact ⟨hm,norm_le_slab_lpNorm_of_continuousOn hT hc hm⟩

end ChaplyginBlowup.Acoustic
