import ChaplyginBlowup.SmoothSpatialL2Jets
import ChaplyginBlowup.CoordinateDerivativeTensors
import ChaplyginBlowup.SpatialCoefficientTraceAlgebra
import ChaplyginBlowup.OrderedCoefficientInverse

/-! Initial density regularity on the full space, from the perturbation of the
same positive sound speed. -/

noncomputable section
open Set Filter MeasureTheory
open scoped Topology ContDiff
namespace ChaplyginBlowup.Acoustic
open TimeSobolev

/-- A positive lower bound for the sound speed and square-integrability of
all spatial derivatives of its perturbation give square-integrability of every
derivative of the reciprocal perturbation. -/
theorem outer_initial_density_sobolev_of_sound {g : Space → ℝ} (hg : ContDiff ℝ ∞ g)
    {cMin : ℝ} (hMin : 0 < cMin) (hPos : ∀ x, cMin ≤ 1+g x)
    (hMem : ∀ w : List (Fin 3), MemLp (orderedDerivative (w.map axis) g) 2 (volume : Measure Space)) :
    ∀ m, MemLp (iteratedFDeriv ℝ m (fun x => (1+g x)⁻¹-1)) 2 (volume : Measure Space) := by
  let c (x : Space) := 1+g x
  let ρ (x : Space) := (c x)⁻¹
  have hc : ContDiff ℝ ∞ c := contDiff_const.add hg
  have hρ : ContDiff ℝ ∞ ρ := hc.inv fun x => (hMin.trans_le (hPos x)).ne'
  have hAll (w : List Space) : MemLp (orderedDerivative w g) 2 (volume : Measure Space) :=
    orderedDerivative_memLp_of_spatial_coordinates hg (fun l _ => hMem l) w le_rfl
  have hBounded (n : ℕ) : HasContinuousBoundedSpatialDerivativesTo (T := 1) n (fun _ => ρ) := by
    obtain ⟨J,hJ,hDer⟩ := exists_smoothSpatialL2Jets hg (n+2) (fun w _ => hMem w)
    let G (w : List Space) : Trace 1 (HilbertSpatialL2 ℝ) := ContinuousMap.const _ (J w)
    have hG : HasContinuousBoundedSpatialDerivativesTo (T := 1) n (fun _ => g) :=
      hasContinuousBoundedSpatialDerivativesTo_of_sobolevTrace (m := n+2) le_rfl G _
        (fun _ => hg) (fun _ w e hw => hDer w hw e) (fun _ => hJ [] (Nat.zero_le _))
    have hC := (HasContinuousBoundedSpatialDerivativesTo.const (T := 1) (n := n) (1:ℝ)).add hG
      (fun _ => contDiff_const) (fun _ => hg)
    exact hC.inv hMin (fun _ => hc) (fun _ => hPos)
  have hRtop (w : List Space) : MemLp (orderedDerivative w ρ) ⊤ (volume : Measure Space) := by
    obtain ⟨R,_,hR⟩ := hBounded w.length w le_rfl
    let t : Icc (0:ℝ) 1 := ⟨0,le_rfl,zero_le_one⟩
    apply memLp_top_of_bound (contDiffOn_univ.mp
      (orderedDerivative_contDiffOn isOpen_univ w hρ.contDiffOn)).continuous.aestronglyMeasurable ‖R t‖
    exact Eventually.of_forall fun x => (hR t x ▸ (R t).norm_coe_le_norm x)
  have hProd (w : List Space) :
      MemLp (orderedDerivative w (fun x => ρ x • g x)) 2 (volume : Measure Space) := by
    have hTerms (L : List (List Space × List Space)) :
        MemLp (fun x => (L.map fun p => orderedDerivative p.1 ρ x • orderedDerivative p.2 g x).sum)
          2 (volume : Measure Space) := by
      induction L with
      | nil => simpa only [List.map_nil,List.sum_nil] using (MemLp.zero' (p := 2) (μ := (volume : Measure Space)) (ε := ℝ))
      | cons p L ih => exact ((hAll p.2).mul' (hRtop p.1)).add ih
    exact (hTerms (derivativePartitions w)).ae_eq (Eventually.of_forall fun x =>
      (orderedDerivative_smul_eq_partitionSum w hρ hg x).symm)
  have hId : (fun x => (1+g x)⁻¹-1) = fun x => -(ρ x • g x) := by
    funext x
    change (1+g x)⁻¹-1 = -((1+g x)⁻¹*g x)
    field_simp [(hMin.trans_le (hPos x)).ne']
    ring
  intro m
  refine (iteratedFDeriv_memLp_of_coordinateWord m (hρ.sub contDiff_const) ?_).1
  intro w
  rw [hId]
  let N : ℝ →L[ℝ] ℝ := -ContinuousLinearMap.id ℝ ℝ
  change MemLp (orderedDerivative ((List.ofFn w).map axis) (N ∘ (fun x => ρ x • g x))) 2 volume
  exact (hProd ((List.ofFn w).map axis)).neg.ae_eq (Eventually.of_forall fun x =>
    (orderedDerivative_map isOpen_univ _ N (hρ.smul hg).contDiffOn (mem_univ x)).symm)

end ChaplyginBlowup.Acoustic
