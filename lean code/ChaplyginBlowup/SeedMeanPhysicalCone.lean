import ChaplyginBlowup.SoundMeanTraceSupport
import ChaplyginBlowup.SoundWeightedQuadratic
import ChaplyginBlowup.SoundSlabCorrectionReflection

/-! Finite propagation for the same physical zero-Cauchy mean.
The source and solution use their stated radii, and the speed is
the pointwise sum of the background speed and sound speed. -/

noncomputable section

open Set Filter ContinuousLinearMap
open scoped ContDiff Topology

namespace ChaplyginBlowup.Seed

open Acoustic

set_option maxHeartbeats 7500000 in
theorem seedMean_tsupport_in_moving_sourceCone {T R speed K : ℝ}
    (hT : 0 < T) (hs : 0 ≤ speed) (hK : 0 ≤ K)
    {W L F : SpaceTime → SoundState} :
    let I := Icc (0:ℝ) T
    let S := I ×ˢ (univ : Set Space)
    let O := Ioo (0:ℝ) T ×ˢ (univ : Set Space)
    let E := soundFibreEquiv
    ContDiffOn ℝ ∞ W S → ContDiffOn ℝ ∞ L S →
    EqOn (soundJetLinearizationWithin S W L) F S → (∀ x, L (0,x) = 0) →
    (∀ z ∈ O, ‖(W z).fst‖+|(W z).snd| ≤ speed) →
    (∀ z ∈ O, ∀ i : Fin 3, ‖fderiv ℝ (E ∘ W) z (0,axis i)‖ ≤ K) →
    (∀ t ∈ I, ∀ x : Space, R+speed*t < ‖x‖ → F (t,x) = 0) →
    ∀ t ∈ I, tsupport (fun x => L (t,x)) ⊆ Metric.closedBall 0 (R+speed*t) := by
  intro I S O E hW hL hLaw hInit hSpeed hGrad hF t ht
  let U : SpaceTime → AcousticFibre := E ∘ L
  let Z : SpaceTime → AcousticFibre := E ∘ W
  let G : SpaceTime → AcousticFibre := E ∘ F
  let B (z : SpaceTime) := linearSoundLowerFromSpatialDerivative
    (soundSpatialDifferential (fun i => fderiv ℝ Z z (0,axis i)))
  let M := ‖linearSoundLowerFromSpatialDerivative‖*(3*K)
  have hM : 0 ≤ M := by dsimp only [M]; positivity
  have hO : IsOpen O := isOpen_Ioo.prod isOpen_univ
  have hSub : O ⊆ S := prod_mono Ioo_subset_Icc_self Subset.rfl
  have hS : UniqueDiffOn ℝ S := (uniqueDiffOn_Icc hT).prod uniqueDiffOn_univ
  have hEval (z : SpaceTime) : (Z z).snd = (W z).fst ∧ (Z z).fst = (W z).snd := ⟨rfl,rfl⟩
  have hZero : soundSpatialDifferential (fun _ => (0:AcousticFibre)) = 0 := by
    ext y
    simp only [soundSpatialDifferential_apply,smul_zero,Finset.sum_const_zero,zero_apply]
  have hB (z : SpaceTime) (hz : z ∈ O) : ‖B z‖ ≤ M := by
    let d (i : Fin 3) := fderiv ℝ Z z (0,axis i)
    have hδ : ‖soundSpatialDifferential d‖ ≤ ∑ i, ‖d i‖ := by
      simpa only [hZero,sub_zero] using soundSpatialDifferential_sub_le d (fun _ => 0)
    have hSum : (∑ i, ‖d i‖) ≤ 3*K := by
      calc
        _ ≤ ∑ _i : Fin 3, K := Finset.sum_le_sum (fun i _ => hGrad z hz i)
        _ = _ := by simp
    exact (linearSoundLowerFromSpatialDerivative.le_opNorm _).trans
      (mul_le_mul_of_nonneg_left (hδ.trans hSum) (norm_nonneg _))
  have hEquation (s : ℝ) (hsO : s ∈ Ioo 0 T) (x : Space) :
      fderiv ℝ U (s,x) (1,0) =
        (∑ i, soundPrincipal (axis i) (Z (s,x)) (fderiv ℝ U (s,x) (spatialDirection i)))+
        (B (s,x) (U (s,x))+G (s,x)) := by
    let z : SpaceTime := (s,x)
    have hz : z ∈ O := ⟨hsO,mem_univ x⟩
    have hN : S ∈ 𝓝 z := Filter.mem_of_superset (hO.mem_nhds hz) hSub
    have h :=
      soundLinearizationWithin_eq_fibre_coordinates hS (hW.differentiableOn (by simp))
        (hL.differentiableOn (by simp)) (hSub hz)
    change E (soundJetLinearizationWithin S W L z) =
      fderivWithin ℝ U S z (1,0) -
        ((∑ i : Fin 3, soundPrincipal (axis i) (Z z) (fderivWithin ℝ U S z (0,axis i)))+
         ∑ i : Fin 3, soundPrincipal (axis i) (U z) (fderivWithin ℝ Z S z (0,axis i))) at h
    rw [hLaw (hSub hz),fderivWithin_of_mem_nhds hN,fderivWithin_of_mem_nhds hN] at h
    have hBr : B z (U z) =
        ∑ i : Fin 3, soundPrincipal (axis i) (U z) (fderiv ℝ Z z (0,axis i)) := by
      simp only [B,linearSoundLowerFromSpatialDerivative,ContinuousLinearMap.sum_apply,
        comp_apply,apply_apply,flip_apply,soundSpatialDifferential_axis]
    change fderiv ℝ U z (1,0) =
      (∑ i : Fin 3, soundPrincipal (axis i) (Z z) (fderiv ℝ U z (0,axis i)))+
      (B z (U z)+G z)
    rw [hBr]
    change G z = fderiv ℝ U z (1,0) - _ at h
    rw [← eq_sub_iff_add_eq.mp h]
    abel
  have hUC : ContDiffOn ℝ ∞ U S := E.contDiff.comp_contDiffOn hL
  have hZC : ContDiffOn ℝ ∞ Z S := E.contDiff.comp_contDiffOn hW
  have hCone := tsupport_soundMean_subset_of_source_cone (R := R) (B := B)
    hs hK hM hUC.continuousOn ((hUC.mono hSub).of_le (by simp))
    ((hZC.mono hSub).of_le (by simp)) hEquation
    (fun s hs' x => by rw [(hEval (s,x)).1,(hEval (s,x)).2]; exact hSpeed (s,x) ⟨hs',mem_univ x⟩)
    (fun s hs' x i => hGrad (s,x) ⟨hs',mem_univ x⟩ i)
    (fun s hs' x => hB (s,x) ⟨hs',mem_univ x⟩)
    (fun s hs' x hx => show E (F (s,x)) = 0 by rw [hF s (Ioo_subset_Icc_self hs') x hx,map_zero])
    (fun x _ => show E (L (0,x)) = 0 by rw [hInit x,map_zero]) t ht
  have hSupp : Function.support (fun x => L (t,x)) ⊆ Function.support (fun x => U (t,x)) := by
    intro x hx h
    exact hx (E.map_eq_zero_iff.mp h)
  exact (closure_mono hSupp).trans hCone

theorem seedMean_tsupport_in_sourceCone {T R speed K : ℝ}
    (hT : 0 < T) (hs : 0 ≤ speed) (hK : 0 ≤ K)
    {W L F : SpaceTime → SoundState} :
    let I := Icc (0:ℝ) T
    let S := I ×ˢ (univ : Set Space)
    let O := Ioo (0:ℝ) T ×ˢ (univ : Set Space)
    let E := soundFibreEquiv
    ContDiffOn ℝ ∞ W S → ContDiffOn ℝ ∞ L S →
    EqOn (soundJetLinearizationWithin S W L) F S → (∀ x, L (0,x) = 0) →
    (∀ z ∈ O, ‖(W z).fst‖+|(W z).snd| ≤ speed) →
    (∀ z ∈ O, ∀ i : Fin 3, ‖fderiv ℝ (E ∘ W) z (0,axis i)‖ ≤ K) →
    (∀ t ∈ I, ∀ x : Space, R < ‖x‖ → F (t,x) = 0) →
    ∀ t ∈ I, tsupport (fun x => L (t,x)) ⊆ Metric.closedBall 0 (R+speed*t) := by
  intro I S O E hW hL hLaw hInit hSpeed hGrad hF
  exact seedMean_tsupport_in_moving_sourceCone hT hs hK hW hL hLaw hInit hSpeed hGrad
    (fun t ht x hx => hF t ht x ((le_add_of_nonneg_right (mul_nonneg hs ht.1)).trans_lt hx))

end ChaplyginBlowup.Seed
