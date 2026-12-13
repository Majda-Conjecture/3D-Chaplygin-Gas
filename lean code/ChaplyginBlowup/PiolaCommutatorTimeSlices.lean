import ChaplyginBlowup.PiolaCommutatorCoefficientBounds
import ChaplyginBlowup.TimeL2OrderedSpatialProduct

/-! The two multiplier commutators are ordinary pointwise products on
the actual time slices. A two-endpoint spatial estimate therefore
gives an (L^2) time estimate with one high norm in each summand. -/

noncomputable section

open Set Filter MeasureTheory ContinuousLinearMap
open scoped ENNReal

namespace ChaplyginBlowup.Acoustic

open TimeSobolev

set_option maxHeartbeats 12200000 in
theorem piola_multiplierCommutator_timeSlices {T : ℝ} (n : ℕ)
    {C : List Space → SpaceTime → Space →L[ℝ] Space}
    (hC : ∀ l : List Space, l.length ≤ n → MemLp (C l) ∞ (labelSlabMeasure T))
    (u : List Space → spaceFirstL2 T) {l : List Space} (hl : l.length ≤ n) :
    let Q := (slabSpatialSlices T).symm
    ∀ᵐ t ∂timeMeasure T, ∀ᵐ x ∂(volume : Measure Space),
      Q (spatialWeakCommutator (piolaSlabMultiplierTo n hC) u l) t x =
        ((commutatorPartitions l).map (fun p => C p.1 (t,x) (Q (u p.2) t x))).sum := by
  intro Q
  let A := piolaSlabMultiplierTo n hC
  let E := spaceFirstSlabEquiv T
  have hTerm (p : List Space × List Space) (hp : p.1.length ≤ n) :
      ∀ᵐ t ∂timeMeasure T, ∀ᵐ x ∂(volume : Measure Space),
        Q (A p.1 (u p.2)) t x = C p.1 (t,x) (Q (u p.2) t x) := by
    let v := E.symm (u p.2)
    have hV : E v = u p.2 := E.apply_symm_apply _
    have h₁ : Q (A p.1 (u p.2)) = slabL2Slices T (boundedL2Multiplier (hC p.1 hp) v) := by
      rw [← hV]
      change Q ((piolaSlabMultiplierTo n hC p.1) (E v)) = _
      unfold piolaSlabMultiplierTo
      rw [dif_pos hp,spaceFirstSlabMultiplier_apply]
      change (slabSpatialSlices T).symm
        (slabSpatialSlices T (slabL2Slices T (boundedL2Multiplier (hC p.1 hp) v))) = _
      exact (slabSpatialSlices T).symm_apply_apply _
    have h₂ : Q (u p.2) = slabL2Slices T v := by
      rw [← hV]
      exact (slabSpatialSlices T).symm_apply_apply _
    rw [h₁,h₂]
    filter_upwards [slabL2Slices_ae (boundedL2Multiplier (hC p.1 hp) v),
      Measure.ae_ae_of_ae_prod (boundedL2Multiplier_ae (hC p.1 hp) v),slabL2Slices_ae v]
      with t hx hy hz
    filter_upwards [hx,hy,hz] with x hxt hyt hzt
    rw [hxt,hyt,hzt]
  have hSum (s : List (List Space × List Space)) (hs : ∀ p ∈ s, p.1.length ≤ n) :
      ∀ᵐ t ∂timeMeasure T, ∀ᵐ x ∂(volume : Measure Space),
        Q ((s.map (fun p => A p.1 (u p.2))).sum) t x =
          (s.map (fun p => C p.1 (t,x) (Q (u p.2) t x))).sum := by
    induction s with
    | nil =>
      simp only [List.map_nil,List.sum_nil,map_zero]
      filter_upwards [Lp.coeFn_zero SpatialL2 2 (timeMeasure T)] with t ht
      change (0 : TimeL2 T SpatialL2) t = 0 at ht
      rw [ht]
      exact Lp.coeFn_zero Space 2 (volume : Measure Space)
    | cons p s ih =>
      let f := Q (A p.1 (u p.2))
      let g := Q ((s.map (fun j => A j.1 (u j.2))).sum)
      simp only [List.map_cons,List.sum_cons,map_add]
      filter_upwards [hTerm p (hs p List.mem_cons_self),
        ih (fun j hj => hs j (List.mem_cons_of_mem _ hj)),Lp.coeFn_add f g] with t hf hg ht
      change (f+g) t = f t+g t at ht
      change ∀ᵐ x ∂(volume : Measure Space), (f+g) t x =
        C p.1 (t,x) (Q (u p.2) t x)+(s.map (fun j => C j.1 (t,x) (Q (u j.2) t x))).sum
      rw [ht]
      filter_upwards [hf,hg,Lp.coeFn_add (f t) (g t)] with x hfx hgx hsum
      exact hsum.trans (congrArg₂ (· + ·) hfx hgx)
  exact hSum (commutatorPartitions l) (fun p hp => by
    have hLen := derivativePartitions_length (List.mem_filter.mp hp).1
    omega)

theorem norm_spaceFirstL2_le_of_tame_timeSlices {T : ℝ} (d : spaceFirstL2 T)
    (u₀ u₁ : TimeL2 T ℝ) {K A₀ A₁ : ℝ}
    (hK : 0 ≤ K) (hA₀ : 0 ≤ A₀) (hA₁ : 0 ≤ A₁)
    (h₀ : ∀ᵐ t ∂timeMeasure T, 0 ≤ u₀ t) (h₁ : ∀ᵐ t ∂timeMeasure T, 0 ≤ u₁ t)
    (h : ∀ᵐ t ∂timeMeasure T,
      ‖(slabSpatialSlices T).symm d t‖ ≤ K*max (A₁*u₀ t) (A₀*u₁ t)) :
    ‖d‖ ≤ K*(A₁*‖u₀‖+A₀*‖u₁‖) := by
  simpa only [LinearIsometryEquiv.norm_map] using
    norm_timeL2_le_of_tame_timeSlices ((slabSpatialSlices T).symm d) u₀ u₁ hK hA₀ hA₁ h₀ h₁ h

end ChaplyginBlowup.Acoustic
