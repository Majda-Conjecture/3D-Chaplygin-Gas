import ChaplyginBlowup.SeedPeriodicKnownForceOnSlab
import ChaplyginBlowup.SeedCompletedStateFixedAngle
import ChaplyginBlowup.SeedTransverseIncomingGeometryMixed
import ChaplyginBlowup.SeedClosedMixedSliceSum

/-! At any layer the original cancelled transverse force is the sum of
the skew and pressure-gradient terms, the lower-order periodic force,
the incoming fast term, the mean force and the mean fast term. -/
noncomputable section
open Set ContinuousLinearMap InnerProductSpace
open scoped ContDiff RealInnerProductSpace
namespace ChaplyginBlowup.Seed
open Acoustic

theorem cancelled_transverse_input_mixed_sum {T R G A B C D : ℝ} (hT : 0 < T) {n : ℕ} (hn : 1 ≤ n)
    (t : Icc (0:ℝ) T) (i j : ℕ) (θ : ℝ) (W L F : SpaceTime → SoundState)
    (m : SpaceTime → Space) (V : ℕ → SoundProfile) :
    let S := Icc (0:ℝ) T ×ˢ (univ : Set Space)
    let Ω := S ×ˢ (univ : Set ℝ)
    let geo := transverseIncomingGeometry (velocityJacobian (fun z => (W z).fst)) (fun z => (W z).snd) (V n)
    let raw (e : SpaceTime × ℝ) := (profileKnownForceWithin S n m V e).fst
    let angle (e : SpaceTime × ℝ) := ((fderivWithin ℝ (V 1) Ω e) (0,1)).fst
    let inc (e : SpaceTime × ℝ) := ⟪m e.1,(V n e).fst⟫_ℝ • angle e
    let extF (e : SpaceTime × ℝ) := (F e.1).fst
    let av (e : SpaceTime × ℝ) := ⟪m e.1,(L e.1).fst⟫_ℝ • angle e
    let read (u : SpaceTime × ℝ → Space) := profileTimeAngleSlice T u t i j θ
    ContDiffOn ℝ ∞ W S → ContDiffOn ℝ ∞ L S → ContDiffOn ℝ ∞ F S → ContDiffOn ℝ ∞ m S →
    (∀ k ∈ Finset.Icc 1 n, ContDiffOn ℝ ∞ (V k) Ω) →
    SpatialGevreyL2 (read geo) G R → SpatialGevreyL2 (read raw) A R →
    SpatialGevreyL2 (read inc) B R → SpatialGevreyL2 (read extF) C R →
    SpatialGevreyL2 (read av) D R →
    SpatialGevreyL2 (read (cancelledTransverseInput S n W F L m V)) (G+((A+B)+C+D)) R := by
  intro S Ω geo raw angle inc extF av read sw sl sf sm reg gg g₀ gi gf ga
  have hs : UniqueDiffOn ℝ S := (uniqueDiffOn_Icc hT).prod uniqueDiffOn_univ
  have ho : UniqueDiffOn ℝ Ω := hs.prod uniqueDiffOn_univ
  have lift {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E] {f : SpaceTime → E}
      (hf : ContDiffOn ℝ ∞ f S) : ContDiffOn ℝ ∞ (fun e : SpaceTime × ℝ => f e.1) Ω :=
    hf.comp contDiff_fst.contDiffOn (fun _ he => he.1)
  have s1 := reg 1 (Finset.mem_Icc.mpr ⟨le_rfl,hn⟩)
  have sn := reg n (Finset.mem_Icc.mpr ⟨hn,le_rfl⟩)
  have sa : ContDiffOn ℝ ∞ angle Ω :=
    ((s1.fderivWithin ho (m := ∞) (by simp)).clm_apply (contDiffOn_const (c := ((0,1):SpaceTime × ℝ)))).fst
  have sraw : ContDiffOn ℝ ∞ raw Ω := (profileKnownForceWithin_contDiffOn hs hn sm reg).fst
  have si : ContDiffOn ℝ ∞ inc Ω := ((lift sm).inner ℝ sn.fst).smul sa
  have sav : ContDiffOn ℝ ∞ av Ω := (lift (sm.inner ℝ sl.fst)).smul sa
  have se : ContDiffOn ℝ ∞ extF Ω := lift sf.fst
  let ad : (Space →L[ℝ] Space) →L[ℝ] (Space →L[ℝ] Space) :=
    (adjoint (𝕜 := ℝ) (E := Space) (F := Space)).toContinuousLinearEquiv.toContinuousLinearMap
  have sj := (spatialJacobian_time_jet hT _ sw.fst).1
  have sg : ContDiffOn ℝ ∞ geo Ω := ((lift (sj.sub (ad.contDiff.comp_contDiffOn sj))).clm_apply sn.fst).sub
    (profile_slice_gradient_contDiffOn hT ((lift sw.snd).mul sn.snd))
  have add {f g : SpaceTime × ℝ → Space} {a b : ℝ} (sf : ContDiffOn ℝ ∞ f Ω) (sg : ContDiffOn ℝ ∞ g Ω)
      (af : SpatialGevreyL2 (read f) a R) (ag : SpatialGevreyL2 (read g) b R) :
      SpatialGevreyL2 (read (f+g)) (a+b) R :=
    (closed_profile_mixed_add_sub hT t (List.replicate i ((1,0):SpaceTime))
      (List.replicate j ((0,1):SpaceTime × ℝ)) θ f g sf sg af ag).1
  exact add sg (((sraw.add si).add se).add sav) gg
    (add ((sraw.add si).add se) sav (add (sraw.add si) se (add sraw si g₀ gi) gf) ga)

end ChaplyginBlowup.Seed
