import ChaplyginBlowup.SeedTransverseIncomingGeometryMixed
import ChaplyginBlowup.SeedClosedTimeFiniteSum

/-! Addition of the physical terms after taking their mixed derivatives
on the closed cylinder. All four terms refer to the same mean and profiles. -/
noncomputable section
open Set ContinuousLinearMap InnerProductSpace
open scoped ContDiff RealInnerProductSpace
namespace ChaplyginBlowup.Seed
open Acoustic

theorem cancelled_source_second_mixed_sum {T R Ag An Af Am : ℝ} (hT : 0 < T)
    (i j : ℕ) (t : Icc (0:ℝ) T) (θ : ℝ) (W L F : SpaceTime → SoundState)
    (m : SpaceTime → Space) (before : ℕ → SoundProfile) :
    let S := Icc (0:ℝ) T ×ˢ (univ : Set Space)
    let Ω := S ×ˢ (univ : Set ℝ)
    let geo := transverseIncomingGeometry (velocityJacobian (fun z => (W z).fst)) (fun z => (W z).snd) (before 2)
    let integrand (e : SpaceTime × ℝ) := (meanProfileIntegrandWithin S 2 m before e).fst
    let external (e : SpaceTime × ℝ) := (F e.1).fst
    let meanFast (e : SpaceTime × ℝ) := ⟪m e.1,(L e.1).fst⟫_ℝ • ((fderivWithin ℝ (before 1) Ω e) (0,1)).fst
    let α := List.replicate j ((0,1):SpaceTime × ℝ)
    let d := List.replicate i ((1,0):SpaceTime)
    let read (f : SpaceTime × ℝ → Space) (x : Space) := orderedDerivativeWithin S d
      (fun z => orderedDerivativeWithin Ω α f (z,θ)) (t,x)
    ContDiffOn ℝ ∞ W S → ContDiffOn ℝ ∞ L S → ContDiffOn ℝ ∞ F S → ContDiffOn ℝ ∞ m S →
    ContDiffOn ℝ ∞ (before 1) Ω → ContDiffOn ℝ ∞ (before 2) Ω →
    SpatialGevreyL2 (read geo) Ag R → SpatialGevreyL2 (read integrand) An R →
    SpatialGevreyL2 (read external) Af R → SpatialGevreyL2 (read meanFast) Am R →
    SpatialGevreyL2 (read (cancelledTransverseInput S 2 W F L m before)) (Ag+((An+Af)+Am)) R := by
  intro S Ω geo integrand external meanFast α d read sW sL sF sm s1 s2 g n f a
  have hs : UniqueDiffOn ℝ S := (uniqueDiffOn_Icc hT).prod uniqueDiffOn_univ
  have ho : UniqueDiffOn ℝ Ω := hs.prod uniqueDiffOn_univ
  have lift {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E] {A : SpaceTime → E}
      (sa : ContDiffOn ℝ ∞ A S) : ContDiffOn ℝ ∞ (fun e : SpaceTime × ℝ => A e.1) Ω :=
    sa.comp contDiff_fst.contDiffOn (fun _ he => he.1)
  let J := velocityJacobian (fun z => (W z).fst)
  let ad : (Space →L[ℝ] Space) →L[ℝ] (Space →L[ℝ] Space) :=
    (adjoint (𝕜 := ℝ) (E := Space) (F := Space)).toContinuousLinearEquiv.toContinuousLinearMap
  have sj : ContDiffOn ℝ ∞ J S := (spatialJacobian_time_jet hT _ sW.fst).1
  have sg : ContDiffOn ℝ ∞ geo Ω := ((lift (sj.sub (ad.contDiff.comp_contDiffOn sj))).clm_apply s2.fst).sub
    (profile_slice_gradient_contDiffOn hT ((lift sW.snd).mul s2.snd))
  have regular : ∀ k ∈ Finset.Icc 1 2, ContDiffOn ℝ ∞ (before k) Ω := by
    intro k hk
    obtain ⟨lo,hi⟩ := Finset.mem_Icc.mp hk
    rcases (show k=1 ∨ k=2 by omega) with rfl|rfl
    · exact s1
    · exact s2
  have si : ContDiffOn ℝ ∞ integrand Ω := (meanProfileIntegrandWithin_contDiffOn hs (by decide : 1 ≤ 2) sm regular).fst
  have sf : ContDiffOn ℝ ∞ external Ω := lift sF.fst
  have sa : ContDiffOn ℝ ∞ meanFast Ω := (lift (sm.inner ℝ sL.fst)).smul
    (((s1.fderivWithin ho (m := ∞) (by simp)).clm_apply (contDiffOn_const (c := ((0,1):SpaceTime × ℝ)))).fst)
  let slice (U : SpaceTime × ℝ → Space) (z : SpaceTime) := orderedDerivativeWithin Ω α U (z,θ)
  have smooth {U : SpaceTime × ℝ → Space} (sU : ContDiffOn ℝ ∞ U Ω) : ContDiffOn ℝ ∞ (slice U) S :=
    (orderedDerivativeWithin_contDiffOn ho sU α).comp (contDiff_id.prodMk contDiff_const).contDiffOn
      (fun _ hz => ⟨hz,mem_univ θ⟩)
  have add {U V : SpaceTime × ℝ → Space} {A B : ℝ} (sU : ContDiffOn ℝ ∞ U Ω) (sV : ContDiffOn ℝ ∞ V Ω)
      (gU : SpatialGevreyL2 (read U) A R) (gV : SpatialGevreyL2 (read V) B R) :
      SpatialGevreyL2 (read (U+V)) (A+B) R := by
    have eq : EqOn (slice (U+V)) (fun z => slice U z+slice V z) S :=
      fun z hz => orderedDerivativeWithin_add_eq ho sU sV α (show (z,θ) ∈ Ω from ⟨hz,mem_univ θ⟩)
    have word : read (U+V) = fun x => orderedDerivativeWithin S d (fun z => slice U z+slice V z) (t,x) :=
      funext fun x => orderedDerivativeWithin_congr_eqOn eq d (show (t.val,x) ∈ S from ⟨t.property,mem_univ x⟩)
    rw [word]
    exact closedWord_add_spatial_grade hT t d (slice U) (slice V) (smooth sU) (smooth sV) gU gV
  exact add sg ((si.add sf).add sa) g (add (si.add sf) sa (add si sf n f) a)

end ChaplyginBlowup.Seed
