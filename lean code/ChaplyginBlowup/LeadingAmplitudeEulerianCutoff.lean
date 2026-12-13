import ChaplyginBlowup.LeadingProfileClosedAmplitudeRate
import ChaplyginBlowup.RayFromParticleFlow

/-! Advance the original label cutoff through the actual inverse flow.
The resulting Eulerian field satisfies the homogeneous material equation. -/

noncomputable section

open Set Filter ContinuousLinearMap InnerProductSpace
open scoped ContDiff RealInnerProductSpace Topology
namespace ChaplyginBlowup.Acoustic

open Ray

set_option maxHeartbeats 18000000 in
theorem leadingAmplitude_eulerian_cutoff_of_actualRay {T : ℝ} (hT : 0 < T)
    {O K : Set Space} {m₀ : Space} (hO : IsOpen O) (hKO : K ⊆ O)
    (X Y v b : SpaceTime → Space) (χ : Space → ℝ) (u : Space → ℝ → Space)
    (hFlow : ClosedSlabFlowRegularity T X v)
    (hY : ContDiffOn ℝ ∞ Y (Icc 0 T ×ˢ (univ : Set Space)))
    (hχ : ContDiff ℝ ∞ χ) (hSupp : tsupport χ ⊆ K)
    (huSmooth : ContDiffOn ℝ ∞ (fun p : SpaceTime => u p.2 p.1) (Icc 0 T ×ˢ O))
    (hYX : ∀ t ∈ Icc 0 T, ∀ y, Y (t,X (t,y)) = y)
    (hXY : ∀ t ∈ Icc 0 T, ∀ x, X (t,Y (t,x)) = x)
    (hCov : ∀ y ∈ O, ∀ t ∈ Icc 0 T, b (t,X (t,y)) = transportedPhaseCovector X m₀ (t,y))
    (hu : ∀ y ∈ O, ∀ t ∈ Icc 0 T,
      let p := (t,X (t,y))
      ⟪b p,u y t⟫ = 0 ∧ HasDerivWithinAt (u y)
        (amplitudeRhs (velocityJacobian v p) (transportedPhaseCovector X m₀ (t,y)) (u y t))
        (Icc 0 T) t) :
    let a (p : SpaceTime) := χ (Y p) • u (Y p) p.1
    ContDiffOn ℝ ∞ a (Icc 0 T ×ˢ (univ : Set Space)) ∧
    (∀ p ∈ Icc 0 T ×ˢ (univ : Set Space), ⟪b p,a p⟫ = 0) ∧
    (∀ p ∈ Ioo 0 T ×ˢ (univ : Set Space),
      materialDerivative v a p = amplitudeRhs (velocityJacobian v p) (b p) (a p)) ∧
    ∀ t ∈ Icc 0 T, ∀ y ∉ K, a (t,X (t,y)) = 0 := by
  intro a
  let I := Icc (0:ℝ) T
  let S := I ×ˢ (univ : Set Space)
  let U (p : SpaceTime) := χ p.2 • u p.2 p.1
  have hZero (y : Space) (hy : y ∉ tsupport χ) : χ y = 0 :=
    Function.notMem_support.mp fun h => hy (subset_tsupport χ h)
  have hU : ContDiffOn ℝ ∞ U S := by
    have hGood : ContDiffOn ℝ ∞ U (I ×ˢ O) :=
      (hχ.comp contDiff_snd).contDiffOn.smul huSmooth
    intro p hp
    have hAll : ∀ᶠ q in 𝓝[S] p, q ∈ S := self_mem_nhdsWithin
    by_cases hpO : p.2 ∈ O
    · have hNear : ∀ᶠ q in 𝓝 p, q.2 ∈ O :=
        continuous_snd.continuousAt.eventually_mem (hO.mem_nhds hpO)
      have hWithin : I ×ˢ O ∈ 𝓝[S] p :=
        (hAll.and (hNear.filter_mono nhdsWithin_le_nhds)).mono fun _ h => ⟨h.1.1,h.2⟩
      exact (hGood p ⟨hp.1,hpO⟩).mono_of_mem_nhdsWithin hWithin
    · have hOut : p.2 ∉ tsupport χ := fun h => hpO (hKO (hSupp h))
      have hNear : ∀ᶠ q in 𝓝 p, q.2 ∈ (tsupport χ)ᶜ :=
        continuous_snd.continuousAt.eventually_mem ((isClosed_tsupport χ).isOpen_compl.mem_nhds hOut)
      have hEq : U =ᶠ[𝓝[S] p] fun _ => (0 : Space) :=
        (hNear.filter_mono nhdsWithin_le_nhds).mono fun q hq => by
          change χ q.2 • u q.2 q.1 = 0
          rw [hZero q.2 hq,zero_smul]
      exact contDiffWithinAt_const.congr_of_eventuallyEq_of_mem hEq hp
  have hA : ContDiffOn ℝ ∞ a S := hU.comp (contDiff_fst.contDiffOn.prodMk hY) (fun _ hp => ⟨hp.1,mem_univ _⟩)
  have hRead (t : ℝ) (ht : t ∈ I) (y : Space) : a (t,X (t,y)) = χ y • u y t := by
    dsimp only [a]
    rw [hYX t ht y]
  have hAlong (t : I) (y : Space) :
      let p : SpaceTime := (t,X (t,y))
      ⟪b p,a p⟫ = 0 ∧ HasDerivWithinAt (fun s => a (s,X (s,y)))
        (amplitudeRhs (velocityJacobian v p) (b p) (a p)) I (t:ℝ) := by
    intro p
    by_cases hy : y ∈ O
    · have h := hu y hy t t.property
      have hPerp : ⟪b p,a p⟫ = 0 := by
        change ⟪b p,a (t,X (t,y))⟫ = 0
        rw [hRead t t.property y,real_inner_smul_right,h.1,mul_zero]
      refine ⟨hPerp,?_⟩
      have hRate := ((h.2).const_smul (χ y)).congr_of_mem
        (fun s hs => hRead s hs y) t.property
      apply hRate.congr_deriv
      change χ y • amplitudeRhs (velocityJacobian v p) (transportedPhaseCovector X m₀ (t,y)) (u y t) =
        amplitudeRhs (velocityJacobian v p) (b (t,X (t,y))) (a (t,X (t,y)))
      rw [hRead t t.property y,hCov y hy t t.property]
      simp only [amplitudeRhs,map_smul,real_inner_smul_right,smul_add,smul_neg,smul_smul]
      congr 1
      ring
    · have hχy := hZero y (fun h => hy (hKO (hSupp h)))
      have hOn (s : ℝ) (hs : s ∈ I) : a (s,X (s,y)) = (0 : Space) := by
        rw [hRead s hs y,hχy,zero_smul]
      have hAt : a p = 0 := hOn t t.property
      refine ⟨by rw [hAt,inner_zero_right],?_⟩
      rw [hAt]
      have hRate := (hasDerivAt_const (t:ℝ) (0 : Space)).hasDerivWithinAt.congr_of_mem hOn t.property
      simpa [amplitudeRhs] using hRate
  refine ⟨hA,?_,?_,?_⟩
  · rintro ⟨t,x⟩ hp
    have h := (hAlong ⟨t,hp.1⟩ (Y (t,x))).1
    simpa only [hXY t hp.1 x] using h
  · rintro ⟨t,x⟩ hp
    let y := Y (t,x)
    have ht : t ∈ I := Ioo_subset_Icc_self hp.1
    have hIdent : X (t,y) = x := hXY t ht x
    have hS : S ∈ 𝓝 (t,x) := Filter.mem_of_superset ((isOpen_Ioo.prod isOpen_univ).mem_nhds hp)
      (prod_mono Ioo_subset_Icc_self Subset.rfl)
    have hD := ((hA (t,x) ⟨ht,mem_univ x⟩).contDiffAt hS).differentiableAt (by simp)
    have hD' : DifferentiableAt ℝ a (t,X (t,y)) := by rwa [hIdent]
    have hPath : HasDerivWithinAt (fun s => (s,X (s,y))) (1,v (t,x)) I t := by
      rw [← hIdent]
      exact (hasDerivAt_id t).hasDerivWithinAt.prodMk (hFlow.path_rate ⟨t,ht⟩ y)
    have hAt := hD'.hasFDerivAt.comp_hasDerivWithinAt t hPath
    have hAt' := (hAlong ⟨t,ht⟩ y).2
    simp only [hIdent] at hAt'
    rw [hIdent] at hAt
    exact (hAt.derivWithin (uniqueDiffOn_Icc hT t ht)).symm.trans
      (hAt'.derivWithin (uniqueDiffOn_Icc hT t ht))
  · intro t ht y hy
    rw [hRead t ht y,hZero y (fun h => hy (hSupp h)),zero_smul]

end ChaplyginBlowup.Acoustic
