import ChaplyginBlowup.OuterSeedMixedFullCylinderAtTime
import ChaplyginBlowup.SeedPhysicalProfileGrades

/-! Physical time derivatives are taken within the original closed interval.
For their full spatial-angular tensors the pointwise scalar estimate keeps
two Mach factors even when its undifferentiated volume norm keeps one. -/
noncomputable section
open Set MeasureTheory
open scoped ContDiff ENNReal
namespace ChaplyginBlowup.Seed
open Acoustic Angle Sobolev

theorem full_cylinder_time_jet_pointwise {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    {T B : ℝ} (hT : 0 < T) (F : SpaceTime × ℝ → E) (i n : ℕ) (t : Icc (0:ℝ) T) :
    let S := Icc (0:ℝ) T ×ˢ (univ : Set Space)
    let Ω := S ×ˢ (univ : Set ℝ)
    let D := orderedDerivativeWithin Ω (List.replicate i (((1,0):SpaceTime),(0:ℝ))) F
    let slice (y : Space × ℝ) := D ((t,y.1),y.2)
    ContDiffOn ℝ ∞ F Ω →
    (∀ (l : List (Fin 3)) j, l.length+j = n → ∀ y, ‖profileMixedJet T F t i j l y‖ ≤ B) →
    ∀ y, ‖iteratedFDeriv ℝ n slice y‖ ≤ (4:ℝ)^n*B := by
  intro S Ω D slice reg grades
  have hs : UniqueDiffOn ℝ S := (uniqueDiffOn_Icc hT).prod uniqueDiffOn_univ
  have hd : ContDiffOn ℝ ∞ D Ω := orderedDerivativeWithin_contDiffOn (hs.prod uniqueDiffOn_univ) reg _
  have emb : ContDiff ℝ ∞ (fun y : Space × ℝ => (((t:ℝ),y.1),y.2)) :=
    (contDiff_const.prodMk contDiff_fst).prodMk contDiff_snd
  have smooth : ContDiff ℝ ∞ slice := contDiffOn_univ.mp (hd.comp emb.contDiffOn
    (fun y _ => ⟨⟨t.property,mem_univ _⟩,mem_univ _⟩))
  apply initial_fullJet_pointwise_of_mixed_coordinates smooth n
  intro l j len y
  have eq : (fun x => iteratedDeriv j (fun θ => slice (x,θ)) y.2) =
      fun x : Space => orderedDerivativeWithin Ω (List.replicate j ((0,1):SpaceTime × ℝ)) D ((t,x),y.2) :=
    funext fun x => (closedProfile_angleJet_eq_iteratedDeriv hs hd j (z := (t,x)) ⟨t.property,mem_univ _⟩ y.2).symm
  rw [eq]
  exact grades l j len y

theorem CompletedProfileMixedGrades.full_tensors {T X μ : ℝ} {b q : ℕ} {U : SoundProfile}
    (grade : CompletedProfileMixedGrades T X μ b q U) (hT : 0 < T) (t : Icc (0:ℝ) T)
    (i n : ℕ) (hi : i ≤ b) :
    let Ω := (Icc (0:ℝ) T ×ˢ (univ : Set Space)) ×ˢ (univ : Set ℝ)
    let d := List.replicate i (((1,0):SpaceTime),(0:ℝ))
    let v (y : Space × ℝ) := orderedDerivativeWithin Ω d (fun e => (U e).fst) ((t,y.1),y.2)
    let c (y : Space × ℝ) := orderedDerivativeWithin Ω d (fun e => (U e).snd) ((t,y.1),y.2)
    let ν := (volume : Measure Space).prod (volume.restrict (Ioc (0:ℝ) period))
    let size := X^(q*(n+1))*(n.factorial:ℝ)^2
    let vsize := μ^(if i=0 then 1 else 2 : ℕ)*size
    let csize := μ^(if i+n=0 then 1 else 2 : ℕ)*size
    ContDiffOn ℝ ∞ U Ω →
    (∀ y, ‖iteratedFDeriv ℝ n v y‖ ≤ (4:ℝ)^n*vsize) ∧
    (MemLp (iteratedFDeriv ℝ n v) 2 ν ∧
      eLpNorm (iteratedFDeriv ℝ n v) 2 ν ≤ ENNReal.ofReal ((4:ℝ)^n*(Real.sqrt period*vsize))) ∧
    (∀ y, ‖iteratedFDeriv ℝ n c y‖ ≤ (4:ℝ)^n*(μ^2*size)) ∧
    MemLp (iteratedFDeriv ℝ n c) 2 ν ∧
      eLpNorm (iteratedFDeriv ℝ n c) 2 ν ≤ ENNReal.ofReal ((4:ℝ)^n*(Real.sqrt period*csize)) := by
  intro Ω d v c ν size vsize csize reg
  have gv (l : List (Fin 3)) (j : ℕ) (len : l.length+j=n) :
      ProfileMixedBounds (profileMixedJet T (fun e => (U e).fst) t i j l) vsize := by
    simpa only [vsize,size,len] using (grade t i hi j l).1
  have gc (l : List (Fin 3)) (j : ℕ) (len : l.length+j=n) :
      ProfileMixedBounds (profileMixedJet T (fun e => (U e).snd) t i j l) csize := by
    have sum : i+j+l.length = i+n := by omega
    simpa only [csize,size,len,sum] using (grade t i hi j l).2.2
  refine ⟨full_cylinder_time_jet_pointwise hT _ i n t reg.fst (fun l j len => (gv l j len).1),
    full_cylinder_time_jet_of_mixed hT _ i n t reg.fst gv,
    full_cylinder_time_jet_pointwise hT _ i n t reg.snd ?_,
    full_cylinder_time_jet_of_mixed hT _ i n t reg.snd gc⟩
  intro l j len y
  simpa only [size,len] using (grade t i hi j l).2.1 y

end ChaplyginBlowup.Seed
