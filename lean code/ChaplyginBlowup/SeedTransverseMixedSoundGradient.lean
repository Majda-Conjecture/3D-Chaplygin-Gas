import ChaplyginBlowup.SeedTransverseCancelledField
import ChaplyginBlowup.SeedPreparedTransverseProjectionMixed
import ChaplyginBlowup.SeedClosedJacobianTimeGrades
import ChaplyginBlowup.SeedTransverseSoundGradient

/-! Spatial differentiation in the pressure part of the actual transverse
forcing commutes with the physical time and angular derivatives, including
at the two time faces. The angle amplitude is outside the spatial radius. -/
noncomputable section
open Set ContinuousLinearMap
open scoped ContDiff
namespace ChaplyginBlowup.Seed
open Acoustic

private theorem profile_word_directional {T : ℝ} (hT : 0 < T) {E : Type}
    [NormedAddCommGroup E] [NormedSpace ℝ E] {f : SpaceTime × ℝ → E}
    (l : List (SpaceTime × ℝ)) (a : SpaceTime × ℝ) :
    let Ω := (Icc (0:ℝ) T ×ˢ (univ : Set Space)) ×ˢ (univ : Set ℝ)
    ContDiffOn ℝ ∞ f Ω → EqOn (orderedDerivativeWithin Ω l (orderedDerivativeWithin Ω [a] f))
      (orderedDerivativeWithin Ω (a::l) f) Ω := by
  intro Ω sf
  let O := (Ioo (0:ℝ) T ×ˢ (univ : Set Space)) ×ˢ (univ : Set ℝ)
  have op : IsOpen O := (isOpen_Ioo.prod isOpen_univ).prod isOpen_univ
  have sub : O ⊆ Ω := prod_mono (prod_mono Ioo_subset_Icc_self Subset.rfl) Subset.rfl
  have dense : Ω ⊆ closure O := by
    simp only [Ω,O,closure_prod_eq,closure_Ioo hT.ne,closure_univ,Subset.rfl]
  have hs : UniqueDiffOn ℝ Ω := ((uniqueDiffOn_Icc hT).prod uniqueDiffOn_univ).prod uniqueDiffOn_univ
  apply Set.EqOn.of_subset_closure _ (orderedDerivativeWithin_contDiffOn hs
    (orderedDerivativeWithin_contDiffOn hs sf [a]) l).continuousOn
    (orderedDerivativeWithin_contDiffOn hs sf (a::l)).continuousOn sub dense
  intro e he
  have inner : EqOn (orderedDerivativeWithin Ω [a] f) (directional a f) O :=
    orderedDerivativeWithin_eqOn_open op sub [a] f
  rw [orderedDerivativeWithin_eqOn_open op sub l _ he,orderedDerivative_congr op l inner he,
    orderedDerivative_directional op l a (sf.mono sub) he]
  exact (orderedDerivativeWithin_eqOn_open op sub (a::l) f he).symm

theorem profile_spatial_derivative_word {T : ℝ} (hT : 0 < T) {E : Type}
    [NormedAddCommGroup E] [NormedSpace ℝ E] {f : SpaceTime × ℝ → E}
    (l : List (SpaceTime × ℝ)) :
    let I := Icc (0:ℝ) T
    let Ω := (I ×ˢ (univ : Set Space)) ×ˢ (univ : Set ℝ)
    let J (g : SpaceTime × ℝ → E) (e : SpaceTime × ℝ) := fderiv ℝ (fun x => g ((e.1.1,x),e.2)) e.1.2
    ContDiffOn ℝ ∞ f Ω → EqOn (orderedDerivativeWithin Ω l (J f)) (J (orderedDerivativeWithin Ω l f)) Ω := by
  intro I Ω J sf
  let inc := (inr ℝ ℝ Space).prod (0 : Space →L[ℝ] ℝ)
  have hs : UniqueDiffOn ℝ Ω := ((uniqueDiffOn_Icc hT).prod uniqueDiffOn_univ).prod uniqueDiffOn_univ
  have sj : ContDiffOn ℝ ∞ (J f) Ω := ((sf.fderivWithin hs (m := ∞) (by simp)).clm_comp
    (contDiffOn_const (c := inc))).congr (profile_spatial_fderiv_within (I := I) (sf.differentiableOn (by simp)))
  let u := orderedDerivativeWithin Ω l f
  have su : ContDiffOn ℝ ∞ u Ω := orderedDerivativeWithin_contDiffOn hs sf l
  intro e he
  apply ContinuousLinearMap.ext
  intro a
  let ev := ContinuousLinearMap.apply ℝ E a
  have repr : EqOn (ev ∘ J f) (orderedDerivativeWithin Ω [inc a] f) Ω := by
    intro x hx
    exact congrArg (fun K : Space →L[ℝ] E => K a)
      (profile_spatial_fderiv_within (I := I) (sf.differentiableOn (by simp)) x hx)
  calc
    _ = orderedDerivativeWithin Ω l (ev ∘ J f) e := (orderedDerivativeWithin_map hs sj ev l he).symm
    _ = orderedDerivativeWithin Ω l (orderedDerivativeWithin Ω [inc a] f) e :=
      orderedDerivativeWithin_congr_eqOn repr l he
    _ = orderedDerivativeWithin Ω (inc a::l) f e := profile_word_directional hT l (inc a) sf he
    _ = _ := (congrArg (fun K : Space →L[ℝ] E => K a)
      (profile_spatial_fderiv_within (I := I) (su.differentiableOn (by simp)) e he)).symm

theorem profile_gradient_mixed_word {T : ℝ} (hT : 0 < T) {f : SpaceTime × ℝ → ℝ}
    (i j : ℕ) (θ : ℝ) :
    let S := Icc (0:ℝ) T ×ˢ (univ : Set Space)
    let Ω := S ×ˢ (univ : Set ℝ)
    let d := List.replicate i ((1,0):SpaceTime)
    let α := List.replicate j ((0,1):SpaceTime × ℝ)
    let g (e : SpaceTime × ℝ) := gradient (fun x => f ((e.1.1,x),e.2)) e.1.2
    let u (z : SpaceTime) := orderedDerivativeWithin Ω α f (z,θ)
    ContDiffOn ℝ ∞ f Ω → EqOn (orderedDerivativeWithin S d (fun z => orderedDerivativeWithin Ω α g (z,θ)))
      (fun z => gradient (fun x => orderedDerivativeWithin S d u (z.1,x)) z.2) S := by
  intro S Ω d α g u sf
  let L := (InnerProductSpace.toDual ℝ Space).symm.toContinuousLinearEquiv.toContinuousLinearMap
  let J (e : SpaceTime × ℝ) := fderiv ℝ (fun x => f ((e.1.1,x),e.2)) e.1.2
  let inc := (inr ℝ ℝ Space).prod (0 : Space →L[ℝ] ℝ)
  have hs : UniqueDiffOn ℝ S := (uniqueDiffOn_Icc hT).prod uniqueDiffOn_univ
  have ho := hs.prod (uniqueDiffOn_univ (E := ℝ))
  have sj : ContDiffOn ℝ ∞ J Ω := ((sf.fderivWithin ho (m := ∞) (by simp)).clm_comp
    (contDiffOn_const (c := inc))).congr (profile_spatial_fderiv_within (I := Icc (0:ℝ) T) (sf.differentiableOn (by simp)))
  have su : ContDiffOn ℝ ∞ u S := (orderedDerivativeWithin_contDiffOn ho sf α).comp
    (contDiff_id.prodMk contDiff_const).contDiffOn (fun _ hz => ⟨hz,mem_univ θ⟩)
  let Ju (z : SpaceTime) := fderiv ℝ (fun x => u (z.1,x)) z.2
  have jac := spatialJacobian_time_jet hT u su
  have angle : EqOn (fun z => orderedDerivativeWithin Ω α g (z,θ)) (L ∘ Ju) S := by
    intro z hz
    have here : (z,θ) ∈ Ω := ⟨hz,mem_univ θ⟩
    change orderedDerivativeWithin Ω α (L ∘ J) (z,θ) = L (Ju z)
    exact (orderedDerivativeWithin_map ho sj L α here).trans
      (congrArg (fun J' => L J') (profile_spatial_derivative_word hT α sf here))
  intro z hz
  exact (orderedDerivativeWithin_congr_eqOn angle d hz).trans
    ((orderedDerivativeWithin_map hs jac.1 L d hz).trans (congrArg (fun J' => L J') (jac.2 i hz)))

theorem transverse_sound_product_mixed_grade {T R A B : ℝ} (hT : 0 < T) (hR : 0 ≤ R)
    (hA : 0 ≤ A) (hB : 0 ≤ B) (i j : ℕ) (θ : ℝ) (t : Icc (0:ℝ) T)
    (c : SpaceTime → ℝ) (s : SpaceTime × ℝ → ℝ) :
    let S := Icc (0:ℝ) T ×ˢ (univ : Set Space)
    let Ω := S ×ˢ (univ : Set ℝ)
    let α := List.replicate j ((0,1):SpaceTime × ℝ)
    let d (k : ℕ) := List.replicate k ((1,0):SpaceTime)
    let f (e : SpaceTime × ℝ) := c e.1*s e
    let g (e : SpaceTime × ℝ) := gradient (fun x => f ((e.1.1,x),e.2)) e.1.2
    let u (z : SpaceTime) := orderedDerivativeWithin Ω α s (z,θ)
    let cost := (2:ℝ)^i*(‖lsmul ℝ ℝ (E := ℝ)‖*A*B)
    let basis (p : Fin 3) := (ContinuousLinearMap.id ℝ ℝ).smulRight (axis p)
    ContDiffOn ℝ ∞ c S → ContDiffOn ℝ ∞ s Ω →
    (∀ k ≤ i, SpatialGevreySup (fun x => orderedDerivativeWithin S (d k) c (t,x)) A R) →
    (∀ k ≤ i, SpatialGevreyL2 (fun x => orderedDerivativeWithin S (d k) u (t,x)) B R) →
    SpatialGevreyL2 (fun x => orderedDerivativeWithin S (d i)
      (fun z => orderedDerivativeWithin Ω α g (z,θ)) (t,x))
      (∑ p : Fin 3, ‖basis p‖*(4*(2*R)*cost)) (4*(2*R)) := by
  intro S Ω α d f g u cost basis sc ss gc gu
  have hs : UniqueDiffOn ℝ S := (uniqueDiffOn_Icc hT).prod uniqueDiffOn_univ
  have su : ContDiffOn ℝ ∞ u S := (orderedDerivativeWithin_contDiffOn (hs.prod uniqueDiffOn_univ) ss α).comp
    (contDiff_id.prodMk contDiff_const).contDiffOn (fun _ hz => ⟨hz,mem_univ θ⟩)
  have sf : ContDiffOn ℝ ∞ f Ω := (sc.comp contDiff_fst.contDiffOn (fun _ he => he.1)).mul ss
  let p := lsmul ℝ ℝ (E := ℝ)
  let v (z : SpaceTime) := p (c z) (u z)
  have sv : ContDiffOn ℝ ∞ v S := (p.contDiff.comp_contDiffOn sc).clm_apply su
  have ang : EqOn (fun z => orderedDerivativeWithin Ω α f (z,θ)) v S :=
    fun z hz => closedProfile_angleJet_multiplier hs (p.contDiff.comp_contDiffOn sc) ss j hz θ
  have prod := bilinear_time_uniform_grade p hT hR hA hB i t c u sc su gc gu
  let atTime (x : Space) := orderedDerivativeWithin S (d i) v (t,x)
  have reg : ContDiff ℝ ∞ atTime := contDiffOn_univ.mp ((orderedDerivativeWithin_contDiffOn hs sv (d i)).comp
    (contDiff_const.prodMk contDiff_id).contDiffOn (fun y _ => ⟨t.property,mem_univ y⟩))
  have rep : (fun x : Space => orderedDerivativeWithin S (d i)
      (fun z => orderedDerivativeWithin Ω α g (z,θ)) (t,x)) = gradient atTime := by
    have value := funext fun x : Space => orderedDerivativeWithin_congr_eqOn ang (d i)
      (show (t.val,x) ∈ S from ⟨t.property,mem_univ x⟩)
    funext x
    rw [profile_gradient_mixed_word hT i j θ sf (show (t.val,x) ∈ S from ⟨t.property,mem_univ x⟩)]
    exact congrArg (fun u' => gradient u' x) value
  rw [rep]
  exact prod.spatial_gradient reg (by positivity) (by positivity)

end ChaplyginBlowup.Seed
