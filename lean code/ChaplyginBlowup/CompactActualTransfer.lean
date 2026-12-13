import ChaplyginBlowup.ActualExteriorFlow
import ChaplyginBlowup.CompactFourierApproximation
import ChaplyginBlowup.CompactConstruction

/-! A single radius for the original initial norm, the actual exterior
Cauchy solution and the compact physical solution with the same first peak time. -/

noncomputable section
open Set Filter MeasureTheory Finset
open scoped Topology ContDiff ENNReal
namespace ChaplyginBlowup.Gluing

open Sobolev Acoustic

/-- Join the same reference whose Fourier norm was measured to the exterior
solution of its prescribed cutoff. The exterior exists through the doubled
lifespan and gives the prescribed bound on both physical components. -/
theorem exists_compact_flow_of_actual_reference {s T ζ : ℝ} (hζ : 0 < ζ) (hζ₁ : ζ ≤ 1)
    (u : Flow) (hu : SolvesOn u T) (hEnd : EndpointState u T) (hPeak : OriginBlowup u T)
    (hVort : curl u.trace.v 0 ≠ 0)
    (hv : ContDiff ℝ ∞ u.trace.v) (hr : ContDiff ℝ ∞ (fun x => u.trace.ρ x-1))
    (hv₂ : ∀ j, MemLp (iteratedFDeriv ℝ j u.trace.v) 2 (volume : Measure Space))
    (hr₂ : ∀ j, MemLp (iteratedFDeriv ℝ j (fun x => u.trace.ρ x-1)) 2 (volume : Measure Space))
    (U G : Fin 3 → Sobolev.SpatialL2) (p g : Sobolev.SpatialL2)
    (hU : ∀ i, (U i : Space → ℂ) =ᵐ[volume] fun x => ((u.trace.v x i : ℝ) : ℂ))
    (hG : ∀ i, IsWeightedTransform s (U i) (G i))
    (hp : (p : Space → ℂ) =ᵐ[volume] fun x => ((u.trace.ρ x-1 : ℝ) : ℂ))
    (hg : IsWeightedTransform s p g) :
    ∃ (R : ℝ) (w v : Flow), 8*(1+3*T) < R ∧
      SolvesOn w (2*T) ∧ w.trace = compactExteriorData R u.trace ∧
      (∀ t ∈ Icc 0 (2*T), ∀ x, ‖w.v t x‖+‖(w.ρ t x)⁻¹-1‖ ≤ ζ) ∧
      v = join u w (R/2) ∧ v.trace = compactReferenceData R u.trace ∧ SolvesOn v T ∧
      InitialDataConditions v.trace ∧
      dataSize s v.trace ≤ ENNReal.ofReal (Real.sqrt (∑ i, ‖G i‖^2)+‖g‖+ζ/2) ∧
      v.SobolevRegularity s T ∧ EndpointState v T ∧ OriginBlowup v T ∧
      MaximalFrom v v.trace T ∧ GradientBlowup v T ∧
      (∀ t ∈ Ico 0 T, ∀ x, ‖v.v t x‖ ≤ max ‖u.v t x‖ ζ ∧
        ‖(v.ρ t x)⁻¹-1‖ ≤ max ‖(u.ρ t x)⁻¹-1‖ ζ) ∧
      (∀ t, curl (v.v t) 0 = curl (u.v t) 0) ∧ curl v.trace.v 0 ≠ 0 ∧
      (∀ t x, ‖x‖ < R/2 → v.v t x = u.v t x ∧ v.ρ t x = u.ρ t x) ∧
      ∃ (V K : Fin 3 → Sobolev.SpatialL2) (a b : Sobolev.SpatialL2),
        (∀ i, (V i : Space → ℂ) =ᵐ[volume] fun x => ((v.trace.v x i : ℝ) : ℂ)) ∧
        (∀ i, IsWeightedTransform s (V i) (K i)) ∧
        ((a : Space → ℂ) =ᵐ[volume] fun x => ((v.trace.ρ x-1 : ℝ) : ℂ)) ∧
        IsWeightedTransform s a b ∧ Real.sqrt (∑ i, ‖K i-G i‖^2)+‖b-g‖ < ζ/2 ∧
        dataSize 4 w.trace < ENNReal.ofReal (ζ/2) := by
  have hT := hu.positiveTime
  obtain ⟨V,P,hState,hRange⟩ := hEnd
  have hEnd' : EndpointState u T := ⟨V,P,hState,hRange⟩
  let t₀ : Icc (0:ℝ) T := ⟨0,le_rfl,hT.le⟩
  have hLow (x : Space) : 1/2 ≤ u.trace.ρ x := by
    have h₀ := (hRange t₀ x).2.1
    rw [(hState t₀ hT x).2,sub_add_cancel] at h₀
    exact h₀
  have hApprox := eventually_compact_fourier_approximation hT.le hζ u.trace hv hr hv₂ hr₂ U G p g hU hG hp hg
  have hExt := eventually_exists_actual_exteriorFlow hT hζ u.trace hv hr (by norm_num : (0:ℝ)<1/2) hLow hv₂ hr₂
  obtain ⟨n,hA,w,hw,hTrace,hSmall,_,_⟩ := (hApprox.and hExt).exists
  let R := 8*((n:ℝ)+1)
  obtain ⟨hR,V₁,K₁,a₁,b₁,hV₁,hK₁,ha₁,hb₁,hDiff,hSize,hExtSize⟩ := hA
  let v := join u w (R/2)
  have hExtT (t : ℝ) (ht : t ∈ Ico 0 T) (x : Space) :
      ‖w.v t x‖ ≤ 1 ∧ 1/2 ≤ w.ρ t x ∧ w.ρ t x ≤ 3/2 := by
    obtain ⟨h,hρ⟩ := hSmall t ⟨ht.1,ht.2.le.trans (by linarith only [hT])⟩ x
    exact ⟨(le_add_of_nonneg_right (norm_nonneg _)).trans (h.trans hζ₁),hρ⟩
  obtain ⟨hData,hvSol,hInit,hBound,hReg,hEndV,hBlow⟩ := compact_join_of_exterior
    hu hw (by linarith only [hT]) hEnd' hExtT hR hTrace hVort hPeak hSize
  have hradius : 0 < R/2 := by dsimp only [R]; positivity
  have hCenter (t : ℝ) : curl (v.v t) 0 = curl (u.v t) 0 := by
    have hn : ∀ᶠ y in 𝓝 (0:Space), ‖y‖ < R/2 :=
      continuous_norm.continuousAt.eventually_lt continuousAt_const (by simpa using hradius)
    have he : v.v t =ᶠ[𝓝 (0:Space)] u.v t := hn.mono (fun y hy => if_pos hy)
    simp only [curl,he.fderiv_eq]
  have hVort' : curl v.trace.v 0 ≠ 0 := by
    change curl (v.v 0) 0 ≠ 0
    rw [hCenter 0]
    exact hVort
  refine ⟨R,w,v,hR,hw,hTrace,fun t ht x => (hSmall t ht x).1,rfl,hData,hvSol,hInit,
    hBound,hReg,hEndV,hBlow,maximalFrom_of_originBlowup rfl hvSol hBlow,gradientBlowup_of_origin hvSol hBlow,?_,hCenter,hVort',fun t x hx => ⟨if_pos hx,if_pos hx⟩,
    V₁,K₁,a₁,b₁,?_,hK₁,?_,hb₁,hDiff,?_⟩
  rotate_left
  · rw [hData]
    exact hV₁
  · rw [hData]
    exact ha₁
  · rw [hTrace]
    exact hExtSize
  intro t ht x
  by_cases hx : ‖x‖ < R/2
  · exact ⟨by simpa only [v,join,if_pos hx] using (le_max_left ‖u.v t x‖ ζ),
      by simpa only [v,join,if_pos hx] using (le_max_left ‖(u.ρ t x)⁻¹-1‖ ζ)⟩
  · have h := (hSmall t ⟨ht.1,ht.2.le.trans (by linarith only [hT])⟩ x).1
    exact ⟨by simpa only [v,join,if_neg hx] using
      ((le_add_of_nonneg_right (norm_nonneg _)).trans h).trans (le_max_right ‖u.v t x‖ ζ),
      by simpa only [v,join,if_neg hx] using
      ((le_add_of_nonneg_left (norm_nonneg _)).trans h).trans (le_max_right ‖(u.ρ t x)⁻¹-1‖ ζ)⟩

end ChaplyginBlowup.Gluing
