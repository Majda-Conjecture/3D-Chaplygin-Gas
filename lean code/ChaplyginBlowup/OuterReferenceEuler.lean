import ChaplyginBlowup.OuterReferenceSoundLimit
import ChaplyginBlowup.SoundWeightedQuadratic

/-! Return from the limiting sound jets to the original positive-density Euler
solution, at the initial time as well as at positive times. -/

noncomputable section

open Set Filter ContinuousLinearMap InnerProductSpace
open scoped ContDiff Topology RealInnerProductSpace

namespace ChaplyginBlowup.Acoustic

open Newtonian

def outerReferenceFlow (U : SpaceTime → AcousticFibre) : Flow where
  v t x := (U (t,x)).snd
  ρ t x := (1+(U (t,x)).fst)⁻¹

private theorem outer_sound_derivative_time (H : List (Fin 3) → AcousticFibre) :
    soundJetDifferential [] H (1,0) =
      ∑ i : Fin 3, soundPrincipal (axis i) (soundRest+H []) (H [i]) := by
  simp [soundJetDifferential,soundPhysicalRHS_nil]

theorem outer_sound_derivative_axis (H : List (Fin 3) → AcousticFibre)
    (l : List (Fin 3)) (i : Fin 3) :
    soundJetDifferential l H (0,axis i) = H (i::l) := by
  simp [soundJetDifferential,soundSpatialDifferential_axis]

/-- The two physical Euler equations for the limit, with the right derivative
at zero. No separate convergence assumption for density derivatives is needed. -/
theorem outerReferenceFlow_solvesOn {T : ℝ} (hT : 0 < T)
    (Z : List (Fin 3) → SpaceTime → AcousticFibre) :
    let A := Ico (0:ℝ) T ×ˢ (univ : Set Space)
    ContDiffOn ℝ ∞ (Z []) A →
    (∀ p ∈ A, HasFDerivWithinAt (Z []) (soundJetDifferential [] (fun w => Z w p)) A p) →
    (∀ p ∈ A, 0 < 1+(Z [] p).fst) → SolvesOn (outerReferenceFlow (Z [])) T := by
  intro A hZ hDer hPos
  let Y (p : SpaceTime) := soundFibreEquiv.symm (soundRest + Z [] p)
  let v := fun t x => (Y (t,x)).1
  let c := fun t x => (Y (t,x)).2
  have hY (p : SpaceTime) : Y p = ((Z [] p).snd,1+(Z [] p).fst) := by
    change (0+(Z [] p).snd,1+(Z [] p).fst) = _
    rw [zero_add]
  have hs : ContDiffOn ℝ ∞ Y A :=
    soundFibreEquiv.symm.contDiff.comp_contDiffOn (contDiffOn_const.add hZ)
  have heq : SoundEquations v c T := by
    intro t ht x
    let p : SpaceTime := (t,x)
    have hp : p ∈ A := ⟨ht,mem_univ _⟩
    let H (w : List (Fin 3)) := Z w p
    let D := soundJetDifferential [] H
    let J := soundFibreEquiv.symm.toContinuousLinearMap.comp D
    have hJ : HasFDerivWithinAt Y J A p :=
      soundFibreEquiv.symm.toContinuousLinearMap.hasFDerivAt.comp_hasFDerivWithinAt p
        ((hDer p hp).const_add soundRest)
    have hSpatial : HasFDerivAt (fun y : Space => Y (t,y)) (J.comp (inr ℝ ℝ Space)) x :=
      hJ.comp_hasFDerivAt x (hasFDerivAt_prodMk_right t x)
        (Eventually.of_forall fun _ => ⟨ht,mem_univ _⟩)
    have hTime : HasDerivWithinAt (fun s : ℝ => Y (s,x)) (J (1,0)) (Ici 0) t := by
      have h := hJ.comp t (hasFDerivAt_prodMk_left t x).hasFDerivWithinAt
        (show MapsTo (fun s : ℝ => (s,x)) (Ico 0 T) A from fun _ h => ⟨h,mem_univ _⟩)
      apply h.hasDerivWithinAt.congr_set
      filter_upwards [Iio_mem_nhds ht.2] with s hs
      exact propext ⟨fun h => h.1,fun h => ⟨h,hs⟩⟩
    have hVTime : derivWithin (fun s => v s x) (Ici 0) t = (J (1,0)).1 :=
      ((fst ℝ Space ℝ).hasFDerivAt.comp_hasDerivWithinAt t hTime).derivWithin (uniqueDiffOn_Ici 0 t ht.1)
    have hCTime : derivWithin (fun s => c s x) (Ici 0) t = (J (1,0)).2 :=
      ((snd ℝ Space ℝ).hasFDerivAt.comp_hasDerivWithinAt t hTime).derivWithin (uniqueDiffOn_Ici 0 t ht.1)
    have hV (e : Space) : fderiv ℝ (v t) x e = (J (0,e)).1 :=
      congrArg (fun L : Space →L[ℝ] Space => L e) hSpatial.fst.fderiv
    have hC (e : Space) : fderiv ℝ (c t) x e = (J (0,e)).2 :=
      congrArg (fun L : Space →L[ℝ] ℝ => L e) hSpatial.snd.fderiv
    have hG : (∑ i : Fin 3, (J (0,axis i)).2 • axis i) = gradient (c t) x := by
      have hCoord (i : Fin 3) : (J (0,axis i)).2 = gradient (c t) x i := by
        rw [← hC,← inner_gradient_left,inner_axis]
      simp_rw [hCoord]
      simpa only [axis,EuclideanSpace.basisFun_repr,EuclideanSpace.basisFun_apply] using
        (EuclideanSpace.basisFun (Fin 3) ℝ).sum_repr (gradient (c t) x)
    have hDiv : (∑ i : Fin 3, (J (0,axis i)).1 i) = divergence (v t) x := by
      simp only [divergence,hV]
    have hZero : soundJetResidual (Y p) J = 0 := by
      apply soundFibreEquiv.injective
      rw [soundJetResidual,map_add,soundSpaceOperator_eq_fibre_principal,map_zero]
      change soundFibreEquiv (soundFibreEquiv.symm (D (1,0)))+
        -(∑ i : Fin 3, soundPrincipal (axis i) (soundFibreEquiv (soundFibreEquiv.symm (soundRest+H [])))
          (soundFibreEquiv (soundFibreEquiv.symm (D (0,axis i))))) = 0
      simp only [ContinuousLinearEquiv.apply_symm_apply,D,outer_sound_derivative_time,
        outer_sound_derivative_axis,add_neg_cancel]
    have h1 := congrArg Prod.fst hZero
    have h2 := congrArg Prod.snd hZero
    change (J (1,0)).1+((J (0,v t x)).1-c t x • ∑ i : Fin 3, (J (0,axis i)).2 • axis i) = 0 at h1
    change (J (1,0)).2+((J (0,v t x)).2-c t x*(∑ i : Fin 3, (J (0,axis i)).1 i)) = 0 at h2
    rw [hG,← add_sub_assoc] at h1
    rw [hDiv,← add_sub_assoc] at h2
    exact ⟨by rw [hCTime,hC]; exact sub_eq_zero.mp h2,
      by rw [hVTime,hV]; exact sub_eq_zero.mp h1⟩
  have hFlow : outerReferenceFlow (Z []) = ⟨v,fun t x => (c t x)⁻¹⟩ := by
    apply congrArg₂ Flow.mk
    · exact funext fun t => funext fun x => (congrArg Prod.fst (hY (t,x))).symm
    · exact funext fun t => funext fun x => congrArg Inv.inv (congrArg Prod.snd (hY (t,x))).symm
  rw [hFlow]
  apply solves_of_soundSpeed (v := v) (c := c) hT hs.fst hs.snd _ heq
  intro t ht x
  change 0 < (Y (t,x)).2
  rw [hY]
  exact hPos (t,x) ⟨ht,mem_univ _⟩

end ChaplyginBlowup.Acoustic
