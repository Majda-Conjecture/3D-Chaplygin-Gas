import ChaplyginBlowup.SeedAngularMaterialJets
import ChaplyginBlowup.SeedTransportNextTime

/-! The incoming material derivative uses one extra ordinary time jet.
After fixing the angle order, the advection estimate loses one spatial
derivative and carries a factor from the background velocity. -/
noncomputable section
open Set ContinuousLinearMap
open scoped ContDiff
namespace ChaplyginBlowup.Seed
open Acoustic

theorem incoming_material_mixed_grade {T R A B μ : ℝ} (hT : 0 < T) (hR : 0 ≤ R)
    (hA : 0 ≤ A) (hB : 0 ≤ B) (hμ : 0 ≤ μ) (t : Icc (0:ℝ) T) (i j : ℕ) (θ : ℝ)
    (v : SpaceTime → Space) (U : SoundProfile) :
    let S := Icc (0:ℝ) T ×ˢ (univ : Set Space)
    let Ω := S ×ˢ (univ : Set ℝ)
    let d (n : ℕ) := List.replicate n ((1,0):SpaceTime)
    let α := List.replicate j ((0,1):SpaceTime × ℝ)
    let p (z : SpaceTime) := orderedDerivativeWithin Ω α (fun e => (U e).fst) (z,θ)
    let D (e : SpaceTime × ℝ) := ((fderivWithin ℝ U Ω e) ((1,v e.1),0)).fst
    let L₁ := ∑ k : Fin 3, ‖(lsmul ℝ ℝ (E := Space)).comp (EuclideanSpace.proj k : Space →L[ℝ] ℝ)‖
    ContDiffOn ℝ ∞ v S → ContDiffOn ℝ ∞ U Ω →
    (∀ k ≤ i, SpatialGevreySup (fun x => orderedDerivativeWithin S (d k) v (t,x)) (A*μ) R) →
    (∀ k ≤ i, SpatialGevreyL2 (fun x => orderedDerivativeWithin S (d k) p (t,x)) (B*μ) R) →
    SpatialGevreyL2 (fun x => orderedDerivativeWithin S (d (i+1)) p (t,x)) (B*μ^2) R →
    SpatialGevreyL2 (fun x => orderedDerivativeWithin S (d i)
      (fun z => orderedDerivativeWithin Ω α D (z,θ)) (t,x))
      ((B+(2:ℝ)^i*L₁*A*(4*R*B))*μ^2) (2*(4*R)) := by
  intro S Ω d α p D L₁ sv sU gv gu next
  have hs : UniqueDiffOn ℝ S := (uniqueDiffOn_Icc hT).prod uniqueDiffOn_univ
  have ho : UniqueDiffOn ℝ Ω := hs.prod uniqueDiffOn_univ
  have sp : ContDiffOn ℝ ∞ p S := (orderedDerivativeWithin_contDiffOn ho sU.fst α).comp
    (contDiff_id.prodMk contDiff_const).contDiffOn (fun _ hz => ⟨hz,mem_univ θ⟩)
  have dir : ContDiffOn ℝ ∞ (fun e : SpaceTime × ℝ => (((1,v e.1):SpaceTime),(0:ℝ))) Ω :=
    (contDiffOn_const.prodMk (sv.comp contDiff_fst.contDiffOn (fun _ he => he.1))).prodMk contDiffOn_const
  have sD : ContDiffOn ℝ ∞ D Ω := ((sU.fderivWithin ho (m := ∞) (by simp)).clm_apply dir).fst
  have law := angularJets_material_equation_closed hT v (fun _ => (0 : Space →L[ℝ] Space)) (F := D)
    j sU.fst sD (by
      intro z hz β
      have h := (sU.differentiableOn (by simp) (z,β) ⟨hz,mem_univ β⟩).hasFDerivWithinAt.comp z
        (hasFDerivAt_prodMk_left (𝕜 := ℝ) z β).hasFDerivWithinAt
        (show MapsTo (fun y => (y,β)) S Ω from fun _ hy => ⟨hy,mem_univ β⟩)
      simpa only [D,Function.comp_apply,comp_apply,coe_fst',inl_apply,zero_apply,zero_add] using
        congrArg (fun A : SpaceTime →L[ℝ] Space => A (1,v z)) (h.fst.fderivWithin (hs z hz)))
  let ut (z : SpaceTime) := fderivWithin ℝ p S z (1,0)
  let adv (z : SpaceTime) := fderiv ℝ (fun x => p (z.1,x)) z.2 (v z)
  have st : ContDiffOn ℝ ∞ ut S := (sp.fderivWithin hs (m := ∞) (by simp)).clm_apply contDiffOn_const
  have sa : ContDiffOn ℝ ∞ adv S := (spatialJacobian_time_jet hT p sp).1.clm_apply sv
  have sum : EqOn (fun z => orderedDerivativeWithin Ω α D (z,θ)) (fun z => ut z+adv z) S := by
    intro z hz
    have eq := law z hz θ
    change fderivWithin ℝ p S z (1,v z) = (0 : Space →L[ℝ] Space) (p z)+_ at eq
    have dx : fderivWithin ℝ p S z (0,v z) = adv z :=
      (congrArg (fun J : Space →L[ℝ] Space => J (v z)) (fderiv_spaceSlice (sp.differentiableOn (by simp)) hz.1 z.2)).symm
    rw [zero_apply,zero_add,show ((1:ℝ),v z) = (1,0)+(0,v z) by simp,map_add,dx] at eq
    exact eq.symm
  have turn (x : Space) : orderedDerivativeWithin S (d i) ut (t,x) =
      orderedDerivativeWithin S (d (i+1)) p (t,x) :=
    orderedDerivativeWithin_slab_directional hT (d i) (1,0) sp (show (t.val,x) ∈ S from ⟨t.property,mem_univ x⟩)
  have gt : SpatialGevreyL2 (fun x => orderedDerivativeWithin S (d i) ut (t,x)) (B*μ^2) (2*(4*R)) := by
    simp_rw [turn]
    exact spatialGevreyL2_mono (by positivity) hR le_rfl (by linarith) next
  have ga := advection_time_grade hT (mul_nonneg hA hμ) (mul_nonneg hB hμ) hR i t v p sv sp gv gu
  have total := closedWord_add_spatial_grade hT t (d i) ut adv st sa gt ga
  have time (x : Space) := orderedDerivativeWithin_congr_eqOn sum (d i)
    (show (t.val,x) ∈ S from ⟨t.property,mem_univ x⟩)
  simp_rw [time]
  have cost : B*μ^2+(2:ℝ)^i*L₁*(A*μ)*(4*R*(B*μ)) = (B+(2:ℝ)^i*L₁*A*(4*R*B))*μ^2 := by ring
  rw [← cost]
  exact total

end ChaplyginBlowup.Seed
