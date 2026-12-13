import ChaplyginBlowup.RayForcedTransversePaths
import ChaplyginBlowup.RayAmplitudeJointCoefficient
import ChaplyginBlowup.LinearPathLabelJointSmooth
import ChaplyginBlowup.LinearPathUniqueness
import ChaplyginBlowup.ClosedSlabParameterPaths
import ChaplyginBlowup.ClosedSlabSpatialJacobianTime
import ChaplyginBlowup.ParticleMaterialReadout

/-! Solve the transverse profile equation with zero initial data and
read it on the same inverse particle flow. The source and solution
are smooth in space and angle on both time faces. -/

noncomputable section

open Set Filter ContinuousLinearMap InnerProductSpace
open scoped ContDiff RealInnerProductSpace

namespace ChaplyginBlowup.Ray

open Acoustic TimeSobolev Angle

set_option maxHeartbeats 26500000 in
theorem exists_forcedTransverse_eulerian {T p : ℝ} (hT : 0 < T)
    {X Y v m : SpaceTime → Space} {F : SpaceTime × ℝ → Space} {K : Set Space}
    (hK : IsCompact K) :
    let I := Icc (0:ℝ) T
    let S := I ×ˢ (univ : Set Space)
    let Ω := S ×ˢ (univ : Set ℝ)
    let J (z : SpaceTime) := fderiv ℝ (fun x => v (z.1,x)) z.2
    ContDiffOn ℝ ∞ X S → ContDiffOn ℝ ∞ Y S → ContDiffOn ℝ ∞ v S → ContDiffOn ℝ ∞ m S →
    (∀ t x, Y (t,X (t,x)) = x ∧ X (t,Y (t,x)) = x) →
    (∀ t ∈ I, ∀ x, HasDerivWithinAt (fun s => X (s,x)) (v (t,X (t,x))) I t) →
    (∀ z ∈ S, m z ≠ 0 ∧ fderivWithin ℝ m S z (1,v z) = -(J z).adjoint (m z)) →
    ContDiffOn ℝ ∞ F Ω → (∀ z ∈ S, Function.Periodic (fun θ => F (z,θ)) p ∧
      averageOf p (fun θ => F (z,θ)) = 0) →
    (∀ w ∈ Ω, ⟪m w.1,F w⟫_ℝ = 0) →
    (∀ t ∈ I, ∀ x ∉ K, ∀ θ, F ((t,x),θ) = 0) →
    ∃ u : SpaceTime × ℝ → Space, ContDiffOn ℝ ∞ u Ω ∧
      (∀ z ∈ S, Function.Periodic (fun θ => u (z,θ)) p ∧ averageOf p (fun θ => u (z,θ)) = 0) ∧
      (∀ x θ, u ((0,x),θ) = 0) ∧
      (∀ w ∈ Ω, ⟪m w.1,u w⟫ = 0 ∧
        fderivWithin ℝ (fun z => u (z,w.2)) S w.1 (1,v w.1) =
          amplitudeRhs (J w.1) (m w.1) (u w)+F w) ∧
      ∃ K' : Set Space, IsCompact K' ∧ ∀ t ∈ I, ∀ x ∉ K', ∀ θ, u ((t,x),θ) = 0 := by
  intro I S Ω J hX hY hv hm hXY hFlow hMaterial hF hPeriod hOrth hOff
  let P := Space × ℝ
  let S' := I ×ˢ (univ : Set P)
  let M₁ (z : SpaceTime) := (z.1,X z)
  let M₂ (z : ℝ × P) : SpaceTime × ℝ := (M₁ (z.1,z.2.1),z.2.2)
  have hM : ContDiffOn ℝ ∞ M₁ S := contDiff_fst.contDiffOn.prodMk hX
  have hMS : MapsTo M₁ S S := fun _ hz => ⟨hz.1,mem_univ _⟩
  have hM₂ : ContDiffOn ℝ ∞ M₂ S' := (hM.comp
    (contDiff_fst.prodMk (contDiff_fst.comp contDiff_snd)).contDiffOn
      (fun _ hz => ⟨hz.1,mem_univ _⟩)).prodMk (contDiff_snd.comp contDiff_snd).contDiffOn
  have hMO : MapsTo M₂ S' Ω := fun _ hz => ⟨⟨hz.1,mem_univ _⟩,mem_univ _⟩
  have hJ : ContDiffOn ℝ ∞ J S := (closedSlab_spatialJacobian_time_derivative hT hv).1
  let J' := J ∘ M₁
  let m' := m ∘ M₁
  let F' := F ∘ M₂
  have hJ' : ContDiffOn ℝ ∞ J' S := hJ.comp hM hMS
  have hm' : ContDiffOn ℝ ∞ m' S := hm.comp hM hMS
  have hF' : ContDiffOn ℝ ∞ F' S' := hF.comp hM₂ hMO
  let A := closedSlabParameterPath hJ'.continuousOn
  let N := closedSlabParameterPath hm'.continuousOn
  let G := closedSlabParameterPath hF'.continuousOn
  have hA : ContDiff ℝ ∞ A := closedSlabParameterPath_contDiff hT hJ'
  have hN : ContDiff ℝ ∞ N := closedSlabParameterPath_contDiff hT hm'
  have hG : ContDiff ℝ ∞ G := closedSlabParameterPath_contDiff hT hF'
  have hn (a : Space) (t : I) : N a t ≠ 0 := (hMaterial (t,X (t,a)) ⟨t.property,mem_univ _⟩).1
  have hNₜ (a : Space) (t : I) : HasDerivWithinAt (traceExtension hT.le (N a))
      (-((A a t).adjoint (N a t))) I t := by
    let z : SpaceTime := (t,X (t,a))
    have hz : z ∈ S := ⟨t.property,mem_univ _⟩
    have hMap : MapsTo (fun s : ℝ => (s,X (s,a))) I S := fun _ ht => ⟨ht,mem_univ _⟩
    have hd := ((hm.differentiableOn (by simp) z hz).hasFDerivWithinAt).comp_hasDerivWithinAt
      (t:ℝ) ((hasDerivWithinAt_id (t:ℝ) I).prodMk (hFlow t t.property a)) hMap
    change HasDerivWithinAt (fun s : ℝ => m (s,X (s,a)))
      (fderivWithin ℝ m S z (1,v z)) I (t:ℝ) at hd
    rw [(hMaterial z hz).2] at hd
    refine hd.congr_of_mem (fun s hs => ?_) t.property
    rw [traceExtension,projIcc_of_mem hT.le hs]
    rfl
  have hGp (a : Space) : Function.Periodic (fun θ => G (a,θ)) p := by
    intro θ
    apply ContinuousMap.ext
    intro t
    exact (hPeriod (t,X (t,a)) ⟨t.property,mem_univ _⟩).1 θ
  have hMean {g : P → Trace T Space} (hg : Continuous g) (a : Space) (t : I) :
      (averageOf p (fun θ => g (a,θ))) t = averageOf p (fun θ => g (a,θ) t) := by
    let L : Trace T Space →L[ℝ] Space := ContinuousMap.evalCLM ℝ t
    have hc : Continuous (fun θ => g (a,θ)) := hg.comp (continuous_const.prodMk continuous_id)
    change L (averageOf p (fun θ => g (a,θ))) = _
    simp only [averageOf,map_smul]
    exact congrArg (p⁻¹ • ·) (L.intervalIntegral_comp_comm (hc.intervalIntegrable 0 p)).symm
  have hGz (a : Space) : averageOf p (fun θ => G (a,θ)) = 0 := by
    apply ContinuousMap.ext
    intro t
    rw [hMean hG.continuous a t]
    exact (hPeriod (t,X (t,a)) ⟨t.property,mem_univ _⟩).2
  have hGo (a : Space) (θ : ℝ) (t : I) : ⟪N a t,G (a,θ) t⟫_ℝ = 0 :=
    hOrth ((t,X (t,a)),θ) ⟨⟨t.property,mem_univ _⟩,mem_univ _⟩
  obtain ⟨U,hU,hUp,hUz,hU₀,hUoff,hLaw⟩ := exists_forcedTransverse_paths hT.le hA hN hn hNₜ
    G hG hGp hGz hGo
  obtain ⟨B,hB,hBe⟩ := exists_amplitudeCoefficient_paths hA hN hn
  let R (b : P) := B b.1
  have hR : ContDiff ℝ ∞ R := hB.comp contDiff_fst
  have hRel (b : P) : U b = linearPathSolution hT.le (R b) (G b) 0 := by
    refine eq_linearPathSolution_of_hasDerivWithinAt hT.le (R b) (G b) 0 (U b) (hU₀ b) ?_
    intro t
    rw [show R b t (U b t) = _ from hBe b.1 t (U b t)]
    exact (hLaw b.1 b.2 t).2
  let L (z : ℝ × P) := traceExtension hT.le (R z.2) z.1
  have hM₃ : ContDiffOn ℝ ∞ (fun z : ℝ × P => (z.1,z.2.1)) S' :=
    (contDiff_fst.prodMk (contDiff_fst.comp contDiff_snd)).contDiffOn
  have hMap₃ : MapsTo (fun z : ℝ × P => (z.1,z.2.1)) S' S := fun _ h => ⟨h.1,mem_univ _⟩
  have hL : ContDiffOn ℝ ∞ L S' := contDiffOn_of_amplitudeRhs (hJ'.comp hM₃ hMap₃)
    (hm'.comp hM₃ hMap₃) (fun z hz => hMaterial _ ⟨hz.1,mem_univ _⟩ |>.1)
    (fun z hz u => by
      change R z.2 (projIcc 0 T hT.le z.1) u = _
      rw [projIcc_of_mem hT.le hz.1]
      exact hBe z.2.1 ⟨z.1,hz.1⟩ u)
  have hGr : ContDiffOn ℝ ∞ (fun z : ℝ × P => traceExtension hT.le (G z.2) z.1) S' := by
    apply hF'.congr
    intro z hz
    rw [traceExtension,projIcc_of_mem hT.le hz.1]
    rfl
  let Ũ (z : ℝ × P) := traceExtension hT.le (U z.2) z.1
  have hŨ : ContDiffOn ℝ ∞ Ũ S' := by
    have hh := linearPathSolution_labelJet_smoothOn hT (contDiff_const (c := (0:Space))) hR hG hL hGr []
    refine hh.congr ?_
    intro z _
    change traceExtension hT.le (U z.2) z.1 = _
    rw [hRel]
    rfl
  let u (w : SpaceTime × ℝ) := Ũ (w.1.1,(Y w.1,w.2))
  have hu : ContDiffOn ℝ ∞ u Ω := hŨ.comp
    ((contDiff_fst.comp contDiff_fst).contDiffOn.prodMk
      ((hY.comp contDiff_fst.contDiffOn (fun _ h => h.1)).prodMk contDiff_snd.contDiffOn))
    (fun _ h => ⟨h.1.1,mem_univ _⟩)
  have huR (t : I) (x : Space) (θ : ℝ) : u ((t,x),θ) = U (Y (t,x),θ) t := by
    change U (Y (t,x),θ) (projIcc 0 T hT.le (t:ℝ)) = _
    rw [projIcc_of_mem hT.le t.property,Subtype.coe_eta]
  have huX (t : I) (a : Space) (θ : ℝ) : u ((t,X (t,a)),θ) = U (a,θ) t := by
    rw [huR,(hXY t a).1]
  refine ⟨u,hu,?_,?_,?_,?_⟩
  · intro z hz
    let t : I := ⟨z.1,hz.1⟩
    have he : (fun θ => u (z,θ)) = fun θ => U (Y z,θ) t := funext (huR t z.2)
    rw [he]
    exact ⟨fun θ => congrArg (fun a : Trace T Space => a t) (hUp (Y z) θ),
      (hMean hU.continuous (Y z) t).symm.trans (by rw [hUz]; rfl)⟩
  · intro x θ
    exact (huR (leftEndpoint hT.le) x θ).trans (hU₀ _)
  · intro w hw
    let t : I := ⟨w.1.1,hw.1.1⟩
    let a := Y w.1
    have hx : X (t,a) = w.1.2 := (hXY _ _).2
    have ho := (hLaw a w.2 t).1
    change ⟪m (w.1.1,X (t,a)),U (a,w.2) t⟫_ℝ = 0 at ho
    rw [hx,← huR t w.1.2 w.2] at ho
    refine ⟨ho,?_⟩
    let q (z : SpaceTime) := u (z,w.2)
    let D (z : SpaceTime) := amplitudeRhs (J z) (m z) (q z)+F (z,w.2)
    have hq : ContDiffOn ℝ 1 q S := (hu.comp (contDiff_id.prodMk contDiff_const).contDiffOn
      (fun _ h => ⟨h,mem_univ _⟩)).of_le (by simp)
    apply fderivWithin_material_of_particle_readout hT (X := X) (v := v) (A := q) (F := D)
      hq (fun s _ x => ⟨Y (s,x),(hXY s x).2⟩) hFlow _ w.1 hw.1
    intro s hs b
    let s' : I := ⟨s,hs⟩
    have hd := (hLaw b w.2 s').2
    change HasDerivWithinAt (traceExtension hT.le (U (b,w.2)))
      (amplitudeRhs (J (s,X (s,b))) (m (s,X (s,b))) (U (b,w.2) s')+F ((s,X (s,b)),w.2)) I s at hd
    rw [← huX s' b w.2] at hd
    refine hd.congr_of_mem (fun r hr => ?_) hs
    change u ((r,X (r,b)),w.2) = U (b,w.2) (projIcc 0 T hT.le r)
    rw [projIcc_of_mem hT.le hr]
    exact huX ⟨r,hr⟩ b w.2
  · let C := Y '' (I ×ˢ K)
    let K' := X '' (I ×ˢ C)
    have hC : IsCompact C := (isCompact_Icc.prod hK).image_of_continuousOn
      (hY.continuousOn.mono (prod_mono Subset.rfl (subset_univ _)))
    refine ⟨K',(isCompact_Icc.prod hC).image_of_continuousOn
      (hX.continuousOn.mono (prod_mono Subset.rfl (subset_univ _))),?_⟩
    intro t ht x hx θ
    let a := Y (t,x)
    have ha : a ∉ C := fun ha => hx ⟨(t,a),⟨ht,ha⟩,(hXY t x).2⟩
    have hG₀ : G (a,θ) = 0 := by
      apply ContinuousMap.ext
      intro s
      apply hOff s s.property (X (s,a)) _ θ
      intro hs
      exact ha ⟨(s,X (s,a)),⟨s.property,hs⟩,(hXY s a).1⟩
    exact (huR ⟨t,ht⟩ x θ).trans (congrArg (fun P : Trace T Space => P ⟨t,ht⟩) (hUoff _ hG₀))

end ChaplyginBlowup.Ray
