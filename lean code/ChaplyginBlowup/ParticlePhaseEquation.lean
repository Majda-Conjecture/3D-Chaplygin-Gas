import ChaplyginBlowup.ParticleJointDerivative
import ChaplyginBlowup.LagrangianFlow
import Mathlib.Analysis.Calculus.FDeriv.OfCompLeft

/-! The time and space derivatives of the inverse flow give the
material transport equation for the same affine phase. -/

noncomputable section

open Set Filter ContinuousLinearMap InnerProductSpace
open scoped Topology RealInnerProductSpace

namespace ChaplyginBlowup.Acoustic

def particleTangent (v : Space) (J : Space ≃L[ℝ] Space) :
    SpaceTime ≃L[ℝ] SpaceTime := by
  let pt := fst ℝ ℝ Space
  let px := snd ℝ ℝ Space
  let P := pt.prod (pt.smulRight v+(J : Space →L[ℝ] Space).comp px)
  let Q := pt.prod ((J.symm : Space →L[ℝ] Space).comp (px-pt.smulRight v))
  refine {
    toFun := P
    invFun := Q
    map_add' := P.map_add
    map_smul' := P.map_smul
    continuous_toFun := P.continuous
    continuous_invFun := Q.continuous
    left_inv := ?_
    right_inv := ?_
  }
  · rintro ⟨s,w⟩
    change (s,J.symm (s • v+J w-s • v)) = (s,w)
    rw [add_sub_cancel_left,ContinuousLinearEquiv.symm_apply_apply]
  · rintro ⟨s,w⟩
    change (s,s • v+J (J.symm (w-s • v))) = (s,w)
    rw [ContinuousLinearEquiv.apply_symm_apply]
    congr 1
    abel

theorem particleTangent_forward (v : Space) (J : Space ≃L[ℝ] Space) :
    (particleTangent v J : SpaceTime →L[ℝ] SpaceTime) =
      (fst ℝ ℝ Space).prod ((fst ℝ ℝ Space).smulRight v+
        (J : Space →L[ℝ] Space).comp (snd ℝ ℝ Space)) := rfl

private theorem particleTangent_inverse (v : Space) (J : Space ≃L[ℝ] Space) :
    ((particleTangent v J).symm : SpaceTime →L[ℝ] SpaceTime) =
      (fst ℝ ℝ Space).prod ((J.symm : Space →L[ℝ] Space).comp
        (snd ℝ ℝ Space-(fst ℝ ℝ Space).smulRight v)) := rfl

set_option maxHeartbeats 13000000 in
theorem particlePhase_hasFDerivWithinAt {T : ℝ}
    (X : ℝ → ℝ → Space → Space) (v : ℝ → Space → Space)
    (F : ℝ → Space → Space ≃L[ℝ] Space)
    (hInit : ∀ t a, X t t a = a)
    (hComp : ∀ t s r a, X t s (X s r a) = X t r a)
    (hCont : Continuous (fun z : ℝ × ℝ × Space => X z.1 z.2.1 z.2.2))
    (hv : ContinuousOn (Function.uncurry v) (Icc (0:ℝ) T ×ˢ (univ : Set Space)))
    (hTime : ∀ t ∈ Icc 0 T, ∀ a,
      HasDerivWithinAt (fun s => X s 0 a) (v t (X t 0 a)) (Icc 0 T) t)
    (hSpace : ∀ t ∈ Icc 0 T, ∀ a,
      HasFDerivAt (X t 0) (F t a : Space →L[ℝ] Space) a)
    (m₀ x₀ : Space) {t : ℝ} (ht : t ∈ Icc 0 T) (x : Space) :
    let S := Icc (0:ℝ) T ×ˢ (univ : Set Space)
    let φ (z : SpaceTime) := ⟪m₀,X 0 z.1 z.2-x₀⟫_ℝ
    let J := F t (X 0 t x)
    HasFDerivWithinAt φ ((innerSL ℝ m₀).comp
      ((J.symm : Space →L[ℝ] Space).comp
        (snd ℝ ℝ Space-(fst ℝ ℝ Space).smulRight (v t x)))) S (t,x) := by
  intro S φ J
  let B (z : SpaceTime) : SpaceTime := (z.1,X z.1 0 z.2)
  let Y (z : SpaceTime) : SpaceTime := (z.1,X 0 z.1 z.2)
  let y : SpaceTime := (t,x)
  let a := X 0 t x
  let E := particleTangent (v t x) J
  have hY : Continuous Y := continuous_fst.prodMk (hCont.comp
    (continuous_const.prodMk continuous_id))
  have hB : Continuous B := continuous_fst.prodMk (hCont.comp
    (continuous_fst.prodMk (continuous_const.prodMk continuous_snd)))
  have hMap (z : SpaceTime) (hz : z ∈ S) : B z ∈ S := ⟨hz.1,mem_univ _⟩
  have hMapY (z : SpaceTime) (hz : z ∈ S) : Y z ∈ S := ⟨hz.1,mem_univ _⟩
  have hBY (z : SpaceTime) : B (Y z) = z := by
    obtain ⟨s,b⟩ := z
    change (s,X s 0 (X 0 s b)) = (s,b)
    rw [hComp,hInit]
  have hA : ContinuousOn (fun z : SpaceTime => v z.1 (X z.1 0 z.2)) S :=
    hv.comp hB.continuousOn hMap
  have hRet : X t 0 a = x := (hComp t 0 t x).trans (hInit t x)
  have hAt := hasFDerivWithinAt_of_particlePartials ht hTime hA (hSpace t ht a)
  rw [hRet] at hAt
  have hBD : HasFDerivWithinAt B (E : SpaceTime →L[ℝ] SpaceTime) S (Y y) := by
    rw [show (E : SpaceTime →L[ℝ] SpaceTime) =
      (fst ℝ ℝ Space).prod ((fst ℝ ℝ Space).smulRight (v t x)+
        (F t a : Space →L[ℝ] Space).comp (snd ℝ ℝ Space)) from particleTangent_forward _ _]
    exact (fst ℝ ℝ Space).hasFDerivAt.hasFDerivWithinAt.prodMk hAt
  have hy : y ∈ S := ⟨ht,mem_univ _⟩
  have hYD := HasFDerivWithinAt.of_local_left_inverse
    (hY.continuousWithinAt.tendsto_nhdsWithin hMapY) hBD hy (Eventually.of_forall hBY)
  have hBack := (snd ℝ ℝ Space).hasFDerivAt.comp_hasFDerivWithinAt y hYD
  have hPhase := (innerSL ℝ m₀).hasFDerivAt.comp_hasFDerivWithinAt y (hBack.sub_const x₀)
  rw [show (E.symm : SpaceTime →L[ℝ] SpaceTime) = _ from particleTangent_inverse _ _] at hPhase
  exact hPhase.congr_fderiv (by
    apply ContinuousLinearMap.ext
    intro d
    rfl)

theorem particlePhase_material_derivative {T : ℝ} (hT : 0 < T)
    (X : ℝ → ℝ → Space → Space) (v : ℝ → Space → Space)
    (F : ℝ → Space → Space ≃L[ℝ] Space)
    (hInit : ∀ t a, X t t a = a)
    (hComp : ∀ t s r a, X t s (X s r a) = X t r a)
    (hCont : Continuous (fun z : ℝ × ℝ × Space => X z.1 z.2.1 z.2.2))
    (hv : ContinuousOn (Function.uncurry v) (Icc (0:ℝ) T ×ˢ (univ : Set Space)))
    (hTime : ∀ t ∈ Icc 0 T, ∀ a,
      HasDerivWithinAt (fun s => X s 0 a) (v t (X t 0 a)) (Icc 0 T) t)
    (hSpace : ∀ t ∈ Icc 0 T, ∀ a,
      HasFDerivAt (X t 0) (F t a : Space →L[ℝ] Space) a)
    (m₀ x₀ : Space) {t : ℝ} (ht : t ∈ Icc 0 T) (x : Space) :
    let S := Icc (0:ℝ) T ×ˢ (univ : Set Space)
    let φ (z : SpaceTime) := ⟪m₀,X 0 z.1 z.2-x₀⟫_ℝ
    fderivWithin ℝ φ S (t,x) (1,v t x) = 0 := by
  intro S φ
  have h := particlePhase_hasFDerivWithinAt X v F hInit hComp hCont hv hTime hSpace m₀ x₀ ht x
  have hUniq : UniqueDiffOn ℝ S := (uniqueDiffOn_Icc hT).prod uniqueDiffOn_univ
  rw [h.fderivWithin (hUniq (t,x) ⟨ht,mem_univ _⟩)]
  simp only [comp_apply,sub_apply,coe_fst',coe_snd',smulRight_apply,one_smul,sub_self,map_zero]

end ChaplyginBlowup.Acoustic
