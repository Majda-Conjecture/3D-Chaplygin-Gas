import ChaplyginBlowup.SobolevCompactEvenFourier
import ChaplyginBlowup.SobolevOrderReduction
import ChaplyginBlowup.CompactL2Curve

/-! A smooth perturbation with a common compact support has the full Fourier
Sobolev time regularity in the main theorem. -/

noncomputable section

open Set Filter MeasureTheory FourierTransform
open scoped ContDiff FourierTransform SchwartzMap

namespace ChaplyginBlowup.Sobolev

open Acoustic

set_option maxHeartbeats 3700000 in
theorem timeRegularityOn_of_smooth_support {T s : ℝ} {K : Set Space} (hK : IsCompact K)
    {f : SpaceTime → ℝ} (hf : ContDiffOn ℝ ∞ f (Ico 0 T ×ˢ (univ : Set Space)))
    (hz : ∀ t ∈ Ico 0 T, ∀ x ∉ K, f (t,x) = 0) :
    TimeRegularityOn s (Ico 0 T) (fun t x => f (t,x)) := by
  obtain ⟨n,hn⟩ := exists_nat_gt (s/2)
  have hs : s ≤ 2*(n:ℝ) := by linarith
  apply TimeRegularityOn.of_le hs
  let I := Ico (0:ℝ) T
  let g : SpaceTime → ℂ := Complex.ofRealCLM ∘ f
  have hg : ContDiffOn ℝ ∞ g (I ×ˢ (univ : Set Space)) := Complex.ofRealCLM.contDiff.comp_contDiffOn hf
  have hG : ∀ t ∈ I, ∀ x ∉ K, g (t,x) = 0 := by
    intro t ht x hx
    simp only [g,Function.comp_apply,hz t ht x hx,map_zero]
  obtain ⟨U,_,hU⟩ := exists_contDiffOn_spatialL2_of_smooth_support hK hg hG
  let E := spatialEllipticPower n g
  obtain ⟨hE,hEZ⟩ := spatialEllipticPower_smooth_and_support hg hK.isClosed hG n
  obtain ⟨V,hV,hVrep⟩ := exists_contDiffOn_spatialL2_of_smooth_support hK hE hEZ
  let F := (fourierCLM ℂ SpatialL2).restrictScalars ℝ
  have hFV : ContDiffOn ℝ 1 (fun t => F (V t)) I := F.contDiff.comp_contDiffOn hV
  apply TimeRegularityOn.of_contDiffWeighted U (fun t => F (V t)) hFV
  intro t ht
  refine ⟨hU t ht,?_⟩
  let gt (x : Space) := g (t,x)
  have hgt : ContDiff ℝ ∞ gt := by
    apply contDiffOn_univ.1
    exact hg.comp (contDiff_const.prodMk contDiff_id).contDiffOn (fun _ _ => ⟨ht,trivial⟩)
  have hgtK : HasCompactSupport gt := by
    apply hK.of_isClosed_subset (isClosed_tsupport _)
    refine closure_minimal (fun x hx => ?_) hK.isClosed
    by_contra h
    exact hx (hG t ht x h)
  let a := hgtK.toSchwartzMap hgt
  have ha : ∀ x, a x = g (t,x) := fun _ => rfl
  have hUeq : U t = a.toLp 2 volume := by
    apply Lp.ext
    exact (hU t ht).trans (a.coeFn_toLp 2 volume).symm
  have hVeq : V t = (schwartzEllipticPower n a).toLp 2 volume := by
    apply Lp.ext
    filter_upwards [hVrep t ht,(schwartzEllipticPower n a).coeFn_toLp 2 volume] with x hx hvx
    exact hx.trans ((schwartzEllipticPower_representation n t ha x).symm.trans hvx.symm)
  rw [hUeq,hVeq]
  exact schwartzEllipticPower_ae_weightedTransform n a

theorem flow_sobolev_of_common_compact {u : Flow} {s T : ℝ} (hu : SolvesOn u T)
    {K : Set Space} (hK : IsCompact K)
    (hSupp : ∀ t ∈ Ico 0 T, ∀ x ∉ K, u.v t x = 0 ∧ u.ρ t x = 1) :
    u.SobolevRegularity s T := by
  constructor
  · intro i
    exact timeRegularityOn_of_smooth_support hK
      ((EuclideanSpace.proj i : Space →L[ℝ] ℝ).contDiff.comp_contDiffOn hu.smoothV)
      (fun t ht x hx => by
        change EuclideanSpace.proj i (u.v t x) = 0
        rw [(hSupp t ht x hx).1,map_zero])
  · exact timeRegularityOn_of_smooth_support hK (hu.smoothRho.sub contDiffOn_const)
      (fun t ht x hx => by dsimp; rw [(hSupp t ht x hx).2,sub_self])

end ChaplyginBlowup.Sobolev
