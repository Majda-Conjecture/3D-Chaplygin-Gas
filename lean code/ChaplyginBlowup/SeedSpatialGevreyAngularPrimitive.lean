import ChaplyginBlowup.SeedMixedAngularPrimitiveSpatialL2
import ChaplyginBlowup.SeedGevreySpatialShift
import ChaplyginBlowup.CoordinateDerivativeTensors

/-! The angular primitive of a projected remainder preserves the spatial
Gevrey radius and the Mach power at every angle. Evaluate each actual
spatial derivative on its coordinate word before taking the spatial norm. -/
noncomputable section
open Set Filter MeasureTheory
open scoped ContDiff Topology
namespace ChaplyginBlowup.Seed
open Angle

theorem spatialGevreyL2_normalizedPrimitive {E : Type*} [NormedAddCommGroup E]
    [NormedSpace ℝ E] [CompleteSpace E] {K : Set Space} (hK : IsCompact K)
    {p A R : ℝ} (hp : 0 < p) {F : Space × ℝ → E} (hF : ContDiff ℝ ∞ F)
    (off : ∀ x ∉ K, ∀ θ, F (x,θ) = 0)
    (per : ∀ x, Function.Periodic (fun θ => F (x,θ)) p)
    (mean : ∀ x, averageOf p (fun θ => F (x,θ)) = 0)
    (g : ∀ θ, SpatialGevreyL2 (fun x => F (x,θ)) A R) (θ : ℝ) :
    SpatialGevreyL2 (fun x => normalizedPrimitive p (fun s => F (x,s)) θ) (2*p*A) R := by
  intro l
  let T := ContinuousMultilinearMap.apply ℝ (fun _ : Fin l.length => Space) E (fun i => axis (l.get i))
  let J (w : Space × ℝ) := mixedPhaseJet F l.length 0 w.1 w.2
  obtain ⟨hJ,comm⟩ := mixedPhaseJet_primitive_eq hp hF per mean l.length 0
  have read {u : Space → E} (hu : ContDiff ℝ ∞ u) (x : Space) :
      T (iteratedFDeriv ℝ l.length u x) = orderedDerivative (l.map axis) u x := by
    simpa only [T,ContinuousMultilinearMap.apply_apply,List.ofFn_get] using iteratedFDeriv_apply_coordinateWord l.length l.get hu x
  have raw (s : ℝ) (x : Space) : T (J (x,s)) = orderedDerivative (l.map axis) (fun y => F (y,s)) x := by
    simpa only [J,mixedPhaseJet,iteratedDeriv_zero] using read (u := fun y => F (y,s)) (hF.comp (contDiff_id.prodMk contDiff_const)) x
  have jc (x : Space) : Continuous (fun s => J (x,s)) := hJ.comp (continuous_const.prodMk continuous_id)
  have bounds := lpNorm_normalizedPrimitive_spatial hK hp (F := fun w => T (J w)) (T.continuous.comp hJ)
    (fun x hx s => by
      have he : (fun y => F (y,s)) =ᶠ[𝓝 x] (fun _ => (0:E)) := by
        filter_upwards [hK.isClosed.isOpen_compl.mem_nhds hx] with y hy
        exact off y hy s
      simp only [J,mixedPhaseJet,iteratedDeriv_zero]
      rw [(he.iteratedFDeriv (𝕜 := ℝ) l.length).eq_of_nhds]
      simp)
    (fun x s => congrArg T ((comm x).1 s))
    (fun x => by
      change p⁻¹ • (∫ s in 0..p, T (J (x,s))) = 0
      rw [T.intervalIntegral_comp_comm ((jc x).intervalIntegrable _ _),← map_smul]
      exact (congrArg T (comm x).2.1).trans T.map_zero)
    (fun s => by simp_rw [raw]; exact (g s l).2) θ
  let U (w : Space × ℝ) := normalizedPrimitive p (fun s => F (w.1,s)) w.2
  have hU : ContDiff ℝ ∞ U := normalizedPrimitive_joint_contDiff hp.le hF
  have eq (x : Space) : orderedDerivative (l.map axis) (fun y => U (y,θ)) x =
      normalizedPrimitive p (fun s => T (J (x,s))) θ := by
    rw [← read (u := fun y => U (y,θ)) (hU.comp (contDiff_id.prodMk contDiff_const)) x]
    have h := congrArg T ((comm x).2.2 θ)
    simp only [mixedPhaseJet,iteratedDeriv_zero] at h
    refine h.trans ?_
    change T (normalizedPrimitive p (fun s => J (x,s)) θ) = _
    have hj (b : ℝ) := T.intervalIntegral_comp_comm ((jc x).intervalIntegrable (μ := volume) 0 b)
    have hi : Continuous (fun b : ℝ => ∫ s in (0:ℝ)..b, J (x,s)) :=
      continuous_iff_continuousAt.mpr fun b => ((jc x).integral_hasStrictDerivAt 0 b).hasDerivAt.continuousAt
    unfold normalizedPrimitive averageOf
    simp only [map_sub,map_smul,hj]
    rw [T.intervalIntegral_comp_comm (hi.intervalIntegrable _ _)]
  change MemLp (orderedDerivative (l.map axis) (fun y => U (y,θ))) 2 volume ∧ _
  rw [funext eq]
  exact ⟨bounds.1,bounds.2.trans_eq (by ring)⟩

end ChaplyginBlowup.Seed
