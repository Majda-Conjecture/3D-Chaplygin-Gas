import ChaplyginBlowup.SoundProfileClosedTransverseSpatialSource
import ChaplyginBlowup.SoundProfileSlabRemainder
import ChaplyginBlowup.ClosedSlabOrderedCalculus
import ChaplyginBlowup.LocalSoundProfileMean

/-! Ordered mixed derivatives of the transverse force actually used at
level n, with the same closed remainder and finite profile family. -/

noncomputable section

open Set ContinuousLinearMap InnerProductSpace
open scoped ContDiff Topology

namespace ChaplyginBlowup.Acoustic

open Angle

set_option maxHeartbeats 450000 in
/-- Identify every ordered derivative of the actual projected forcing
with the derivative of its spatial formula. In the nonlinear part the
fast modulation uses the mean plus the longitudinal profile, while the
equation of the mean uses the original longitudinal profile alone. -/
theorem profile_actualTransverseForce_orderedJets_eq_spatialSource {T p : ℝ}
    (hT : 0 < T) (hp : 0 < p) {n : ℕ} (hn : 2 ≤ n) {O : Set Space} (hO : IsOpen O)
    (X Y v m : SpaceTime → Space) (c : SpaceTime → ℝ) (M : SpaceTime → SoundState)
    (ell sigma : SpaceTime × ℝ → ℝ) (V : ℕ → SoundProfile) (R : SoundProfile) :
    let I := Icc (0:ℝ) T
    let S := I ×ˢ (univ : Set Space)
    let J := Ioo (0:ℝ) T ×ˢ (univ : Set Space)
    let Ω := S ×ˢ (univ : Set ℝ)
    let D := I ×ˢ (O ×ˢ (univ : Set ℝ))
    let pull (w : ℝ × (Space × ℝ)) : SpaceTime × ℝ := ((w.1,X (w.1,w.2.1)),w.2.2)
    let Z (z : SpaceTime) : SoundState := (v z,c z)
    let W (w : SpaceTime × ℝ) := M w.1 + V n w
    let G₀ (w : SpaceTime × ℝ) := profileKnownForce n (m w.1) V w +
      (⟪m w.1,(V n w).fst⟫_ℝ • (profileAngleDerivative (V 1) w).fst,0)
    let G := meanProfileIntegrandWithin S n m (Function.update V n W)
    ContDiffOn ℝ ∞ X S → ContinuousOn Y S → ContDiffOn ℝ ∞ v S →
    ContDiffOn ℝ ∞ m S → ContDiffOn ℝ ∞ c S → ContDiffOn ℝ ∞ M S →
    ContDiffOn ℝ ∞ ell Ω → ContDiffOn ℝ ∞ sigma Ω → ContDiffOn ℝ ∞ R Ω →
    (∀ j ∈ Finset.Icc 1 n, ContDiffOn ℝ ∞ (V j) Ω) →
    (∀ z ∈ S, Function.Periodic (fun θ => V 1 (z,θ)) p) →
    (V n = fun w => (ell w • m w.1,sigma w)) →
    (∀ t ∈ I, ∀ x, Y (t,X (t,x)) = x ∧ X (t,Y (t,x)) = x) →
    (∀ t ∈ I, ∀ y ∈ O, m (t,X (t,y)) ≠ 0) →
    (∀ z ∈ J ∩ Y ⁻¹' O, materialDerivative v m z = -(velocityJacobian v z).adjoint (m z)) →
    EqOn R (fun w => profileLinearized Z W w + profileKnownForce n (m w.1) V w +
      (⟪m w.1,(W w).fst⟫_ℝ • (profileAngleDerivative (V 1) w).fst,0)) (J ×ˢ (univ : Set ℝ)) →
    (∀ z ∈ J, soundJetResidual (Z z) (fderiv ℝ M z) + soundSpaceOperator (M z) (fderiv ℝ Z z) =
      -averageOf p (fun θ => G₀ (z,θ))) →
    ∀ ds : List (ℝ × (Space × ℝ)),
      EqOn (orderedDerivativeWithin D ds (fun w => -phaseTransverse (m (pull w).1) (R (pull w)).fst))
        (orderedDerivativeWithin D ds (fun w => -phaseTransverse (m (pull w).1)
          (profileTransverseSpatialInput p v m c ell sigma G (pull w)))) D := by
  intro I S J Ω D pull Z W G₀ G hX hY hv hm hc hM hell hσ hR hV hPer hLong hInv hN hMove hRem hMean ds
  have hn₁ : 1 ≤ n := by omega
  have hFirst : 1 ∈ Finset.Icc 1 n := Finset.mem_Icc.mpr ⟨le_rfl,hn₁⟩
  have hJ : IsOpen J := isOpen_Ioo.prod isOpen_univ
  have hJS : J ⊆ S := prod_mono Ioo_subset_Icc_self Subset.rfl
  have hJΩ : J ×ˢ (univ : Set ℝ) ⊆ Ω := prod_mono hJS Subset.rfl
  let U := Function.update V n W
  have hOlder (i : ℕ) (hi : i < n) : U i = V i := Function.update_of_ne (ne_of_lt hi) _ _
  have hU (i : ℕ) (hi : i ∈ Finset.Icc 1 n) : ContDiffOn ℝ ∞ (U i) Ω := by
    rcases lt_or_eq_of_le (Finset.mem_Icc.mp hi).2 with hi' | he
    · rw [hOlder i hi']; exact hV i hi
    · subst i
      rw [show U n = W from Function.update_self _ _ _]
      exact (hM.comp contDiff_fst.contDiffOn (fun _ hw => hw.1)).add (hV n hi)
  have hUnique : UniqueDiffOn ℝ S := (uniqueDiffOn_Icc hT).prod uniqueDiffOn_univ
  have hG : ContDiffOn ℝ ∞ G Ω := meanProfileIntegrandWithin_contDiffOn hUnique hn₁ hm hU
  have hG₀ : ContDiffOn ℝ ∞ (meanProfileIntegrandWithin S n m V) Ω :=
    meanProfileIntegrandWithin_contDiffOn hUnique hn₁ hm hV
  have hGread (w : SpaceTime × ℝ) (hw : w.1 ∈ J) :
      G w = profileKnownForce n (m w.1) V w +
        (⟪m w.1,(W w).fst⟫_ℝ • (profileAngleDerivative (V 1) w).fst,0) := by
    have hNear : S ∈ 𝓝 w.1 := Filter.mem_of_superset (hJ.mem_nhds hw) hJS
    change meanProfileIntegrandWithin S n m U w = _
    rw [meanProfileIntegrandWithin_eq_open hNear,profileKnownForce_congr hOlder (m w.1) w,
      show U n = W from Function.update_self _ _ _,hOlder 1 (by omega)]
  have hAvg (z : SpaceTime) (hz : z ∈ J) :
      averageOf p (fun θ => G (z,θ)) = averageOf p (fun θ => G₀ (z,θ)) := by
    let L := ⟪m z,(M z).fst⟫_ℝ • (inl ℝ Space ℝ).comp (fst ℝ Space ℝ)
    let A (θ : ℝ) := profileAngleDerivative (V 1) (z,θ)
    have hNear : S ∈ 𝓝 z := Filter.mem_of_superset (hJ.mem_nhds hz) hJS
    have hSlice {F : SoundProfile} (hF : ContinuousOn F (J ×ˢ (univ : Set ℝ))) :
        Continuous (fun θ => F (z,θ)) := continuousOn_univ.mp
      (hF.comp (continuous_const.prodMk continuous_id).continuousOn (fun θ _ => ⟨hz,mem_univ θ⟩))
    have hC₀ : Continuous (fun θ => G₀ (z,θ)) :=
      (hSlice (hG₀.continuousOn.mono hJΩ)).congr
        (fun θ => meanProfileIntegrandWithin_eq_open (V := V) (w := (z,θ)) hNear)
    have hV₁ := (hV 1 hFirst).mono hJΩ
    have hA' : ContDiffOn ℝ ∞ (profileAngleDerivative (V 1)) (J ×ˢ (univ : Set ℝ)) :=
      (hV₁.fderiv_of_isOpen (hJ.prod isOpen_univ) (m := ∞) (by simp)).clm_apply
        (contDiffOn_const (c := ((0,1) : SpaceTime × ℝ)))
    have hA : Continuous A := hSlice hA'.continuousOn
    have hZero := profileAngleDerivative_average_zero_on_open hJ hV₁ hz (hPer z (hJS hz))
    have hSplit (θ : ℝ) : G (z,θ) = G₀ (z,θ) + L (A θ) := by
      have hL : L (A θ) = (⟪m z,(M z).fst⟫_ℝ • (A θ).fst,0) := by
        change ⟪m z,(M z).fst⟫_ℝ • ((A θ).fst,(0:ℝ)) = _
        rw [Prod.smul_mk,smul_zero]
      rw [hGread (z,θ) hz,hL]
      change _ + (⟪m z,(M z+V n (z,θ)).fst⟫_ℝ • (A θ).fst,0) =
        (_ + (⟪m z,(V n (z,θ)).fst⟫_ℝ • (A θ).fst,0)) + _
      rw [Prod.fst_add,inner_add_right,add_smul,add_assoc]
      apply congrArg (profileKnownForce n (m z) V (z,θ) + ·)
      exact Prod.ext (add_comm _ _) (zero_add _).symm
    simp_rw [hSplit]
    unfold averageOf at hZero ⊢
    have hAdd : (∫ θ in 0..p, G₀ (z,θ) + L (A θ)) =
        (∫ θ in 0..p, G₀ (z,θ)) + (∫ θ in 0..p, L (A θ)) :=
      intervalIntegral.integral_add (hC₀.intervalIntegrable 0 p)
        ((L.continuous.comp hA).intervalIntegrable 0 p)
    change p⁻¹ • (∫ θ in 0..p, G₀ (z,θ) + L (A θ)) = p⁻¹ • (∫ θ in 0..p, G₀ (z,θ))
    change p⁻¹ • (∫ θ in 0..p, A θ) = 0 at hZero
    rw [hAdd,smul_add,
      L.intervalIntegral_comp_comm (hA.intervalIntegrable _ _),← map_smul,hZero,map_zero,add_zero]
  let P (w : SpaceTime × ℝ) : SoundState := (ell w • m w.1,sigma w)
  let mean (w : SpaceTime × ℝ) := M w.1
  have hW : W = fun w => mean w + P w :=
    funext fun w => congrArg (M w.1 + ·) (congrFun hLong w)
  have hRem' : EqOn R (fun w => profileLinearized Z W w + G w) (J ×ˢ (univ : Set ℝ)) := by
    intro w hw
    change R w = profileLinearized Z W w + G w
    exact (hRem hw).trans ((add_assoc _ _ _).trans
      (congrArg (profileLinearized Z W w + ·) (hGread w hw.1).symm))
  have hMean' (w : SpaceTime × ℝ) (hw : w.1 ∈ J) :
      profileLinearized Z mean w = -averageOf p (fun θ => G (w.1,θ)) := by
    have hd := (((hM.mono hJS).differentiableOn (by simp)) w.1 hw).differentiableAt (hJ.mem_nhds hw)
    have he : profileLinearized Z mean w =
        soundJetResidual (Z w.1) (fderiv ℝ M w.1) + soundSpaceOperator (M w.1) (fderiv ℝ Z w.1) := by
      have hdf : HasFDerivAt mean ((fderiv ℝ M w.1).comp (fst ℝ SpaceTime ℝ)) w :=
        hd.hasFDerivAt.comp w (fst ℝ SpaceTime ℝ).hasFDerivAt
      have hSlow : profileSlowJet mean w = fderiv ℝ M w.1 := by
        rw [profileSlowJet,hdf.fderiv]
        apply ContinuousLinearMap.ext
        intro d
        rfl
      rw [profileLinearized,hSlow]
    rw [he,hMean w.1 hw,hAvg w.1 hw]
  let J₀ := J ∩ Y ⁻¹' O
  have hJ₀ : J₀ ⊆ J := inter_subset_left
  have hRem₀ := hRem'.mono (prod_mono hJ₀ (Subset.rfl (s := (univ : Set ℝ))))
  rw [hW] at hRem₀
  have he := profile_transverseForce_eq_spatialSource_on_closedLabels hT hp.le hO X Y v m c M ell sigma G R
    hX hY hv hm hc ((hM.differentiableOn (by simp)).mono (hJ₀.trans hJS)) hell hσ hG hR
    (fun t ht x _ => (hInv t ht x).1) (fun t ht x _ => (hInv t ht x).2) hN
    hMove hRem₀ (fun w hw => hMean' w hw.1.1)
  exact orderedDerivativeWithin_congr_eqOn he ds

end ChaplyginBlowup.Acoustic
