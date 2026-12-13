import ChaplyginBlowup.SeedAngularMaterialJets
import ChaplyginBlowup.SeedTransportNextTime

/-! The material derivative of the scalar incoming profile is its
ordinary next time derivative plus physical advection. All angle
derivatives fall on the scalar since the drift is independent of angle. -/
noncomputable section
open Set ContinuousLinearMap
open scoped ContDiff
namespace ChaplyginBlowup.Seed
open Acoustic

theorem closed_profile_material_contDiffOn {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E]
    {T : ℝ} (hT : 0 < T) (v : SpaceTime → Space) (U : SpaceTime × ℝ → E) :
    let S := Icc (0:ℝ) T ×ˢ (univ : Set Space)
    let Ω := S ×ˢ (univ : Set ℝ)
    ContDiffOn ℝ ∞ v S → ContDiffOn ℝ ∞ U Ω →
    ContDiffOn ℝ ∞ (fun e : SpaceTime × ℝ => fderivWithin ℝ (fun z => U (z,e.2)) S e.1 (1,v e.1)) Ω := by
  intro S Ω sv sU
  have hs : UniqueDiffOn ℝ S := (uniqueDiffOn_Icc hT).prod uniqueDiffOn_univ
  have ho := hs.prod (uniqueDiffOn_univ (𝕜 := ℝ) (E := ℝ))
  have direction : ContDiffOn ℝ ∞ (fun e : SpaceTime × ℝ => (((1,v e.1):SpaceTime),(0:ℝ))) Ω :=
    (contDiffOn_const.prodMk (sv.comp contDiff_fst.contDiffOn (fun _ he => he.1))).prodMk contDiffOn_const
  apply ((sU.fderivWithin ho (m := ∞) (by simp)).clm_apply direction).congr
  intro e he
  have chain := ((sU.differentiableOn (by simp) e he).hasFDerivWithinAt.comp e.1
    (hasFDerivAt_prodMk_left (𝕜 := ℝ) e.1 e.2).hasFDerivWithinAt
    (show MapsTo (fun y => (y,e.2)) S Ω from fun _ hy => ⟨hy,mem_univ _⟩)).fderivWithin (hs e.1 he.1)
  exact congrArg (fun L : SpaceTime →L[ℝ] E => L (1,v e.1)) chain

theorem closed_profile_material_mixed_grade {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E]
    {T R A B C : ℝ} (hT : 0 < T) (hR : 0 ≤ R) (hA : 0 ≤ A) (hB : 0 ≤ B) (hC : 0 ≤ C)
    (t : Icc (0:ℝ) T) (i j : ℕ) (θ : ℝ) (v : SpaceTime → Space) (U : SpaceTime × ℝ → E) :
    let S := Icc (0:ℝ) T ×ˢ (univ : Set Space)
    let Ω := S ×ˢ (univ : Set ℝ)
    let d (k : ℕ) := List.replicate k ((1,0):SpaceTime)
    let α := List.replicate j ((0,1):SpaceTime × ℝ)
    let p (z : SpaceTime) := orderedDerivativeWithin Ω α U (z,θ)
    let D (e : SpaceTime × ℝ) := fderivWithin ℝ (fun z => U (z,e.2)) S e.1 (1,v e.1)
    let L := ∑ k : Fin 3, ‖(lsmul ℝ ℝ (E := E)).comp (EuclideanSpace.proj k : Space →L[ℝ] ℝ)‖
    ContDiffOn ℝ ∞ v S → ContDiffOn ℝ ∞ U Ω →
    (∀ k ≤ i, SpatialGevreySup (fun x => orderedDerivativeWithin S (d k) v (t,x)) A R) →
    (∀ k ≤ i, SpatialGevreyL2 (fun x => orderedDerivativeWithin S (d k) p (t,x)) B R) →
    SpatialGevreyL2 (fun x => orderedDerivativeWithin S (d (i+1)) p (t,x)) C R →
    SpatialGevreyL2 (fun x => orderedDerivativeWithin S (d i)
      (fun z => orderedDerivativeWithin Ω α D (z,θ)) (t,x))
      (C+(2:ℝ)^i*L*A*(4*R*B)) (2*(4*R)) := by
  intro S Ω d α p D L sv sU gv gu next
  have hs : UniqueDiffOn ℝ S := (uniqueDiffOn_Icc hT).prod uniqueDiffOn_univ
  have ho := hs.prod (uniqueDiffOn_univ (𝕜 := ℝ) (E := ℝ))
  have sp : ContDiffOn ℝ ∞ p S := (orderedDerivativeWithin_contDiffOn ho sU α).comp
    (contDiff_id.prodMk contDiff_const).contDiffOn (fun _ hz => ⟨hz,mem_univ θ⟩)
  have sD := closed_profile_material_contDiffOn hT v U sv sU
  have law := angularJets_material_equation_closed hT v (fun _ => (0 : E →L[ℝ] E)) (k := U) (F := D) j sU sD
    (fun z _ β => by simp only [D,S,zero_apply,zero_add])
  let pt (z : SpaceTime) := fderivWithin ℝ p S z (1,0)
  let adv (z : SpaceTime) := fderiv ℝ (fun x => p (z.1,x)) z.2 (v z)
  have st : ContDiffOn ℝ ∞ pt S := (sp.fderivWithin hs (m := ∞) (by simp)).clm_apply contDiffOn_const
  have sa : ContDiffOn ℝ ∞ adv S := (spatialJacobian_time_jet hT p sp).1.clm_apply sv
  have sum : EqOn (fun z => orderedDerivativeWithin Ω α D (z,θ)) (fun z => pt z+adv z) S := by
    intro z hz
    have eq := law z hz θ
    change fderivWithin ℝ p S z (1,v z) = (0 : E →L[ℝ] E) (p z)+_ at eq
    have dx : fderivWithin ℝ p S z (0,v z) = adv z :=
      (congrArg (fun L : Space →L[ℝ] E => L (v z)) (fderiv_spaceSlice (sp.differentiableOn (by simp)) hz.1 z.2)).symm
    rw [zero_apply,zero_add,show ((1:ℝ),v z) = (1,0)+(0,v z) by simp,map_add,dx] at eq
    exact eq.symm
  have word := funext fun x : Space => orderedDerivativeWithin_congr_eqOn sum (d i)
    (show (t.val,x) ∈ S from ⟨t.property,mem_univ x⟩)
  have turn (x : Space) : orderedDerivativeWithin S (d i) pt (t,x) = orderedDerivativeWithin S (d (i+1)) p (t,x) :=
    orderedDerivativeWithin_slab_directional hT (d i) (1,0) sp (show (t.val,x) ∈ S from ⟨t.property,mem_univ x⟩)
  have gt : SpatialGevreyL2 (fun x => orderedDerivativeWithin S (d i) pt (t,x)) C (2*(4*R)) := by
    simp_rw [turn]
    exact spatialGevreyL2_mono hC hR le_rfl (by linarith) next
  rw [word]
  exact closedWord_add_spatial_grade hT t (d i) pt adv st sa gt (advection_time_grade hT hA hB hR i t v p sv sp gv gu)

end ChaplyginBlowup.Seed
