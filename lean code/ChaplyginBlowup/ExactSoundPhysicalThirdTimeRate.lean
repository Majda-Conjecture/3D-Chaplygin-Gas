import ChaplyginBlowup.ExactFlowClosedSoundEquation
import ChaplyginBlowup.SeedClosedTimeSpatialJacobianCommutation

/-! The next physical time derivative in the last paragraph of Lemma
5.5, on the same exact solution. Differentiating the actual sound
equation twice uses only the first three time slices of its state. -/

noncomputable section

open Set ContinuousLinearMap
open scoped ContDiff

namespace ChaplyginBlowup.Acoustic

private theorem closed_slice_rate {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    {T : ℝ} {F : SpaceTime → E} (smooth : ContDiffOn ℝ ∞ F (Icc 0 T ×ˢ (univ : Set Space)))
    (t : Icc (0:ℝ) T) (x : Space) :
    HasDerivWithinAt (fun q => F (q,x)) (derivWithin (fun q => F (q,x)) (Icc 0 T) (t:ℝ))
      (Icc 0 T) (t:ℝ) := by
  have p : ContDiffOn ℝ ∞ (fun q => F (q,x)) (Icc 0 T) :=
    smooth.comp (contDiff_id.prodMk contDiff_const).contDiffOn (fun _ hq => ⟨hq,mem_univ x⟩)
  exact ((p.differentiableOn (by simp)) t t.property).hasDerivWithinAt

private theorem closed_slice_spatial_direction_rate
    {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] {T : ℝ} (hT : 0 < T) (e : Space)
    {F : SpaceTime → E} (smooth : ContDiffOn ℝ ∞ F (Icc 0 T ×ˢ (univ : Set Space)))
    (t : Icc (0:ℝ) T) (x : Space) :
    HasDerivWithinAt (fun q => fderiv ℝ (fun y => F (q,y)) x e)
      (fderiv ℝ (fun y => derivWithin (fun q => F (q,y)) (Icc 0 T) (t:ℝ)) x e)
      (Icc 0 T) (t:ℝ) := by
  let I := Icc (0:ℝ) T
  let S := I ×ˢ (univ : Set Space)
  let z : SpaceTime := (t,x)
  let J (p : SpaceTime) := fderiv ℝ (fun y => F (p.1,y)) p.2
  let D (p : SpaceTime) := fderivWithin ℝ F S p (1,0)
  have hz : z ∈ S := ⟨t.property,mem_univ x⟩
  obtain ⟨sJ,commute⟩ := closedSlab_spatialJacobian_time_derivative hT smooth
  have line (y : Space) : HasDerivWithinAt (fun q : ℝ => (q,y)) (1,0) I (t:ℝ) :=
    (hasDerivAt_id (t:ℝ)).hasDerivWithinAt.prodMk (hasDerivWithinAt_const _ _ _)
  have maps (y : Space) : MapsTo (fun q : ℝ => (q,y)) I S := fun _ hq => ⟨hq,mem_univ y⟩
  have read (y : Space) : derivWithin (fun q => F (q,y)) I (t:ℝ) = D (t,y) := by
    have d := (smooth.differentiableOn (by simp) ((t:ℝ),y) ⟨t.property,mem_univ y⟩).hasFDerivWithinAt
    exact (d.comp_hasDerivWithinAt (t:ℝ) (line y) (maps y)).derivWithin (uniqueDiffOn_Icc hT t t.property)
  have theta := ((sJ.differentiableOn (by simp) z hz).hasFDerivWithinAt).comp_hasDerivWithinAt
    (t:ℝ) (line x) (maps x)
  have eq : fderivWithin ℝ J S z (1,0) = fderiv ℝ (fun y => derivWithin (fun q => F (q,y)) I (t:ℝ)) x :=
    (commute z hz).trans (congrArg (fun G : Space → E => fderiv ℝ G x) (funext fun y => (read y).symm))
  rw [eq] at theta
  exact (ContinuousLinearMap.apply ℝ E e).hasFDerivAt.comp_hasDerivWithinAt (t:ℝ) theta

set_option maxHeartbeats 12000000 in
theorem flowSoundField_third_time_rate {T : ℝ} {u : Flow} (solution : SolvesOn u T)
    (smooth : ContDiffOn ℝ ∞ (flowSoundField u) (Icc 0 T ×ˢ (univ : Set Space))) :
    let I := Icc (0:ℝ) T
    let Z₀ := flowSoundField u
    let Z₁ (z : SpaceTime) := derivWithin (fun q => Z₀ (q,z.2)) I z.1
    let Z₂ (z : SpaceTime) := derivWithin (derivWithin (fun q => Z₀ (q,z.2)) I) I z.1
    ∀ (t : I) x,
      let z : SpaceTime := (t,x)
      let K (i : Fin 3) := soundPrincipal (axis i)
      let J (F : SpaceTime → AcousticFibre) (i : Fin 3) := fderiv ℝ (fun y => F (t,y)) x (axis i)
      HasDerivWithinAt (fun q => Z₂ (q,x))
        (∑ i : Fin 3, ((K i (Z₂ z)) (J Z₀ i) + (2:ℝ) • (K i (Z₁ z)) (J Z₁ i) +
          (K i (soundRest+Z₀ z)) (J Z₂ i))) I (t:ℝ) := by
  intro I Z₀ Z₁ Z₂ t x z K J
  let hT := solution.positiveTime
  have rates := flowSoundField_equation_on_closed_slab solution smooth
  obtain ⟨s₁,_⟩ := Seed.closed_slab_first_two_time_derivatives hT smooth
  let D (Z : SpaceTime → AcousticFibre) (q : ℝ) (i : Fin 3) :=
    fderiv ℝ (fun y => Z (q,y)) x (axis i)
  let Q (i : Fin 3) (q : ℝ) := K i (soundRest+Z₀ (q,x))
  let Q₁ (i : Fin 3) (q : ℝ) := K i (Z₁ (q,x))
  let Q₂ (i : Fin 3) (q : ℝ) := K i (Z₂ (q,x))
  let L (i : Fin 3) (q : ℝ) := (Q₁ i q) (D Z₀ q i)+(Q i q) (D Z₁ q i)
  have j₀ (q : I) (i : Fin 3) : HasDerivWithinAt (fun s => D Z₀ s i) (D Z₁ q i) I (q:ℝ) :=
    closed_slice_spatial_direction_rate hT (axis i) smooth q x
  have j₁ (q : I) (i : Fin 3) : HasDerivWithinAt (fun s => D Z₁ s i) (D Z₂ q i) I (q:ℝ) :=
    closed_slice_spatial_direction_rate hT (axis i) s₁ q x
  have q₀ (q : I) (i : Fin 3) : HasDerivWithinAt (Q i) (Q₁ i q) I (q:ℝ) :=
    (K i).hasFDerivAt.comp_hasDerivWithinAt (q:ℝ) ((closed_slice_rate smooth q x).const_add soundRest)
  have q₁ (q : I) (i : Fin 3) : HasDerivWithinAt (Q₁ i) (Q₂ i q) I (q:ℝ) :=
    (K i).hasFDerivAt.comp_hasDerivWithinAt (q:ℝ) (closed_slice_rate s₁ q x)
  have identify (q : I) : Z₂ (q,x) = ∑ i : Fin 3, L i q := by
    have time : HasDerivWithinAt (fun s => ∑ i : Fin 3, (Q i s) (D Z₀ s i))
        (∑ i : Fin 3, L i q) I (q:ℝ) :=
      HasDerivWithinAt.fun_sum (u := Finset.univ) (fun i _ => (q₀ q i).clm_apply (j₀ q i))
    have same (s : ℝ) (hs : s ∈ I) : Z₁ (s,x) = ∑ i : Fin 3, (Q i s) (D Z₀ s i) :=
      (rates ⟨s,hs⟩ x).derivWithin (uniqueDiffOn_Icc hT s hs)
    exact (time.congr_of_mem same q.property).derivWithin (uniqueDiffOn_Icc hT q q.property)
  have hL (i : Fin 3) : HasDerivWithinAt (L i)
      ((Q₂ i t) (D Z₀ t i)+(2:ℝ) • (Q₁ i t) (D Z₁ t i)+(Q i t) (D Z₂ t i)) I (t:ℝ) := by
    apply (((q₁ t i).clm_apply (j₀ t i)).add ((q₀ t i).clm_apply (j₁ t i))).congr_deriv
    simp only [two_smul]
    abel
  exact (HasDerivWithinAt.fun_sum (u := Finset.univ) (fun i _ => hL i)).congr_of_mem
    (f₁ := fun q => Z₂ (q,x)) (fun q hq => identify ⟨q,hq⟩) t.property

end ChaplyginBlowup.Acoustic
