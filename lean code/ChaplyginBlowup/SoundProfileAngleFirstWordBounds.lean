import ChaplyginBlowup.SoundProfileAngleFirstClosedWord
import ChaplyginBlowup.SoundProfilePhysicalWordReadout

/-! The actual longitudinal angle-first coordinate word has the bounds
of its entry of the physical transverse array on each closed time slice. -/

noncomputable section

open Set MeasureTheory Function
open scoped ContDiff ENNReal

namespace ChaplyginBlowup.Acoustic

open Ray

variable {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E]

set_option maxHeartbeats 6500000 in
theorem closedProfile_angleFirstWord_le_physicalJet {T a R : ℝ} (hT : 0 < T)
    (F : SpaceTime × ℝ → E) (t : Icc (0:ℝ) T) (m k j : ℕ) (l : Fin m → Fin 3) (q H₂ H₀ : ℝ) :
    let I := Icc (0:ℝ) T
    let S := I ×ˢ (univ : Set Space)
    let Ω := S ×ˢ (univ : Set ℝ)
    let F' (z : ℝ × (Space × ℝ)) := F ((z.1,z.2.1),z.2.2)
    let J := profileSlabTimeWordJet transverseLabelAngleAxis q F' k t (m+j)
    let A := orderedDerivativeWithin Ω (List.replicate j ((0,1):SpaceTime × ℝ)) F
    let dirs := ((List.ofFn (axis ∘ l)).map fun d => (0,d))++List.replicate k ((1,0):SpaceTime)
    let out (x : Space × ℝ) := q • orderedDerivativeWithin S dirs (fun z => A (z,x.2)) (t,x.1)
    let ν := (volume : Measure Space).prod ((volume : Measure ℝ).restrict (Ioc 0 (2*Real.pi)))
    let weighted (x : Space × ℝ) := conjugatingWeight a R x.1 • out x
    ContDiffOn ℝ ∞ F Ω → (∀ z ∈ S, Periodic (fun θ => F (z,θ)) (2*Real.pi)) →
    MemLp J 2 (profileCylinderMeasure a R) → lpNorm J 2 (profileCylinderMeasure a R) ≤ H₂ →
    MemLp J ∞ (profileCylinderMeasure 0 R) → lpNorm J ∞ (profileCylinderMeasure 0 R) ≤ H₀ →
    (∀ x β, ‖out (x,β)‖ ≤ H₀) ∧ MemLp weighted 2 ν ∧ lpNorm weighted 2 ν ≤ H₂ := by
  intro I S Ω F' J A dirs out ν weighted hF hPer hJ₂ h₂ hJ₀ h₀
  let d := transverseLabelAngleAxis
  let w : Fin (m+j) → Fin 4 := Fin.append (fun i => (l i).castSucc) (fun _ => Fin.last 3)
  let assoc (z : ℝ × (Space × ℝ)) : SpaceTime × ℝ := ((z.1,z.2.1),z.2.2)
  have hAssoc : ContDiff ℝ ∞ assoc := (contDiff_fst.prodMk (contDiff_fst.comp contDiff_snd)).prodMk
    (contDiff_snd.comp contDiff_snd)
  have hF' : ContDiffOn ℝ ∞ F' (I ×ˢ (univ : Set (Space × ℝ))) :=
    hF.comp hAssoc.contDiffOn (fun _ hz => ⟨⟨hz.1,mem_univ _⟩,mem_univ _⟩)
  have hWords : List.ofFn (d ∘ w) =
      ((List.ofFn (axis ∘ l)).map fun e => (e,0)) ++ List.replicate j ((0,1):Space × ℝ) := by
    have he : d ∘ w = Fin.append (fun i : Fin m => (axis (l i),0)) (fun _ : Fin j => (0,1)) := by
      funext i
      refine Fin.addCases (fun x => ?_) (fun y => ?_) i
      · simp [w,d,transverseLabelAngleAxis,Fin.append_left]
      · simp only [Function.comp_apply,w,Fin.append_right,d,transverseLabelAngleAxis,Fin.lastCases_last]
    rw [he,List.ofFn_fin_append,List.ofFn_const,List.map_ofFn]
    rfl
  have hRead (x : Space × ℝ) : out x =
      q • orderedDerivative (List.ofFn (d ∘ w)) (profileSlabTimeSlice T F' k t) x := by
    rw [hWords]
    exact congrArg (q • ·) (closedProfile_angleFirst_eq_timeSliceWord hT F (List.ofFn (axis ∘ l)) k j t x.1 x.2 hF)
  have h := profile_physicalWord_le_cylinderJet hT F' hF'
    (fun u x => hPer (u,x) ⟨u.property,mem_univ _⟩) t k (m+j) q w H₂ H₀ hJ₂ h₂ hJ₀ h₀
  simpa only [funext hRead,weighted] using h

end ChaplyginBlowup.Acoustic
