import ChaplyginBlowup.ProfileClosedSlabZeroExtension
import ChaplyginBlowup.AcousticLinearConjugation

/-! Read the true material equation of an oscillatory profile from the
same supported label trace on the original particle flow. -/

noncomputable section

open Set
open scoped ContDiff
namespace ChaplyginBlowup.Ray

open Acoustic

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]

set_option maxHeartbeats 4000000 in
theorem profile_materialRate_of_supportedLabelTrace {T : ℝ} (hT : 0 < T)
    {O K : Set Space} (hO : IsOpen O) (hK : IsClosed K) (hKO : K ⊆ O)
    (X Y v : SpaceTime → Space) (u r : ℝ × (Space × ℝ) → E) :
    let I := Icc (0:ℝ) T
    let S := I ×ˢ (univ : Set Space)
    let Ω := S ×ˢ (univ : Set ℝ)
    let L := O ×ˢ (univ : Set ℝ)
    let U := ((univ : Set ℝ) ×ˢ L).indicator u
    let P (w : SpaceTime × ℝ) := U (w.1.1,(Y w.1,w.2))
    ContDiffOn ℝ ∞ u (I ×ˢ L) → ContDiffOn ℝ ∞ Y S →
    (∀ (t : I) y, HasDerivWithinAt (fun s => X (s,y)) (v (t,X (t,y))) I (t:ℝ)) →
    (∀ (t : I) y, Y (t,X (t,y)) = y) →
    (∀ t ∈ I, ∀ y ∈ O, y ∉ K → ∀ θ, u (t,(y,θ)) = 0) →
    (∀ t ∈ I, ∀ y ∈ O, ∀ θ, HasDerivWithinAt (fun s => u (s,(y,θ))) (r (t,(y,θ))) I t) →
    ContDiffOn ℝ ∞ P Ω ∧
      (∀ t ∈ I, ∀ y ∈ O, ∀ θ, P ((t,X (t,y)),θ) = u (t,(y,θ))) ∧
      (∀ t ∈ I, ∀ y ∉ K, ∀ θ, P ((t,X (t,y)),θ) = 0) ∧
      ∀ t ∈ Ioo 0 T, ∀ y ∈ O, ∀ θ,
        materialDerivative v (fun z => P (z,θ)) (t,X (t,y)) = r (t,(y,θ)) := by
  intro I S Ω L U P hu hY hPath hYX hOff hRate
  obtain ⟨hU,hEq,_,hJets⟩ := profile_zeroExtension_on_closedSlab
    (hO.prod isOpen_univ) (hK.prod isClosed_univ) (prod_mono hKO Subset.rfl) u r hu
    (fun t ht y hy hn => hOff t ht y.1 hy.1 (fun hk => hn ⟨hk,mem_univ _⟩) y.2)
    (fun t ht y hy => hRate t ht y.1 hy.1 y.2)
  let chart (w : SpaceTime × ℝ) : ℝ × (Space × ℝ) := (w.1.1,(Y w.1,w.2))
  have hY' : ContDiffOn ℝ ∞ (fun w : SpaceTime × ℝ => Y w.1) Ω :=
    hY.comp contDiff_fst.contDiffOn (fun _ hw => hw.1)
  have hChart : ContDiffOn ℝ ∞ chart Ω := (contDiff_fst.comp contDiff_fst).contDiffOn.prodMk
    (hY'.prodMk contDiff_snd.contDiffOn)
  have hP : ContDiffOn ℝ ∞ P Ω := hU.comp hChart (fun _ hw => ⟨hw.1.1,mem_univ _⟩)
  have hRead (t : ℝ) (ht : t ∈ I) (y : Space) (hy : y ∈ O) (θ : ℝ) :
      P ((t,X (t,y)),θ) = u (t,(y,θ)) := by
    change U (t,(Y (t,X (t,y)),θ)) = u (t,(y,θ))
    rw [hYX ⟨t,ht⟩ y]
    exact hEq ⟨ht,⟨hy,mem_univ _⟩⟩
  refine ⟨hP,hRead,?_,?_⟩
  · intro t ht y hy θ
    change U (t,(Y (t,X (t,y)),θ)) = 0
    rw [hYX ⟨t,ht⟩ y]
    have h := (hJets 0 t ht).2 (y,θ) (fun hk => hy hk.1)
    simpa only [iteratedDerivWithin_zero] using h
  · intro t ht y hy θ
    let Otime := Ioo (0:ℝ) T ×ˢ (univ : Set Space)
    let z : SpaceTime := (t,X (t,y))
    let path (s : ℝ) : SpaceTime := (s,X (s,y))
    let t' : I := ⟨t,Ioo_subset_Icc_self ht⟩
    have hOtime : IsOpen Otime := isOpen_Ioo.prod isOpen_univ
    have hz : z ∈ Otime := ⟨ht,mem_univ _⟩
    have hSlice : ContDiffOn ℝ ∞ (fun x : SpaceTime => P (x,θ)) Otime := hP.comp
      (contDiff_id.prodMk contDiff_const).contDiffOn (fun _ hx => ⟨⟨Ioo_subset_Icc_self hx.1,mem_univ _⟩,mem_univ _⟩)
    have hDer := (hSlice.differentiableOn (by simp) z hz).differentiableAt (hOtime.mem_nhds hz)
    have hPath' : HasDerivWithinAt path (1,v z) I t :=
      (hasDerivAt_id t).hasDerivWithinAt.prodMk (hPath t' y)
    have hAlong : HasDerivWithinAt (fun s => P (path s,θ))
        (materialDerivative v (fun x => P (x,θ)) z) I t := by
      have hDP : HasFDerivAt (fun x : SpaceTime => P (x,θ))
          (fderiv ℝ (fun x : SpaceTime => P (x,θ)) z) (path t) := hDer.hasFDerivAt
      simpa only [materialDerivative,Function.comp_def] using hDP.comp_hasDerivWithinAt t hPath'
    have hSame : HasDerivWithinAt (fun s => P (path s,θ)) (r (t,(y,θ))) I t :=
      (hRate t t'.property y hy θ).congr (fun s hs => hRead s hs y hy θ) (hRead t t'.property y hy θ)
    have hUnique := uniqueDiffOn_Icc hT t t'.property
    exact (hAlong.derivWithin hUnique).symm.trans (hSame.derivWithin hUnique)

end ChaplyginBlowup.Ray
