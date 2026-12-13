import ChaplyginBlowup.SoundMeanFlux
import ChaplyginBlowup.ShrinkingBallEnergy

/-! Finite propagation for the actual forced mean profile on its acoustic
background. The cone speed is the physical velocity plus sound speed. -/

noncomputable section

open Set ContinuousLinearMap InnerProductSpace
open scoped ContDiff RealInnerProductSpace Topology

namespace ChaplyginBlowup.Acoustic

set_option maxHeartbeats 8900000 in
theorem soundMean_eq_zero_at_of_initial_and_forcing_cone {T R speed K N : ℝ}
    (hT : 0 < T) (hs : 0 ≤ speed) (hR : speed*T < R) (hK : 0 ≤ K) (hN : 0 ≤ N)
    (center : Space) {U Z F : SpaceTime → AcousticFibre} {B : SpaceTime → AcousticFibre →L[ℝ] AcousticFibre}
    (hUc : ContinuousOn U (Icc 0 T ×ˢ (univ : Set Space)))
    (hU : ContDiffOn ℝ 1 U (Ioo 0 T ×ˢ (univ : Set Space)))
    (hZ : ContDiffOn ℝ 1 Z (Ioo 0 T ×ˢ (univ : Set Space)))
    (hEq : ∀ t ∈ Ioo 0 T, ∀ x, fderiv ℝ U (t,x) (1,0) =
      (∑ i, soundPrincipal (axis i) (Z (t,x)) (fderiv ℝ U (t,x) (spatialDirection i)))+
      (B (t,x) (U (t,x))+F (t,x)))
    (hSpeed : ∀ t ∈ Ioo 0 T, ∀ x, ‖(Z (t,x)).snd‖ + |(Z (t,x)).fst| ≤ speed)
    (hDeriv : ∀ t ∈ Ioo 0 T, ∀ x ∈ Metric.closedBall center R, ∀ i,
      ‖fderiv ℝ Z (t,x) (spatialDirection i)‖ ≤ K)
    (hLower : ∀ t ∈ Ioo 0 T, ∀ x ∈ Metric.closedBall center R, ‖B (t,x)‖ ≤ N)
    (hF : ∀ t ∈ Ioo 0 T, ∀ x ∈ Metric.closedBall center (R-speed*t), F (t,x) = 0)
    (hInit : ∀ x ∈ Metric.ball center R, U (0,x) = 0) :
    U (T,center) = 0 := by
  let O := Ioo (0:ℝ) T ×ˢ (univ : Set Space)
  have hO : IsOpen O := isOpen_Ioo.prod isOpen_univ
  let E (z : SpaceTime) := soundDifferenceEnergy (U z).fst (U z).snd
  let J (z : SpaceTime) := soundDifferenceFlux (Z z).snd (Z z).fst (U z).fst (U z).snd
  let W (z : SpaceTime) := ⟪U z,B z (U z)+F z⟫ -
    (∑ i, ⟪U z,soundPrincipal (axis i) (fderiv ℝ Z z (spatialDirection i)) (U z)⟫)/2
  let C := 2*N+∑ i : Fin 3, ‖soundPrincipal (axis i)‖*K
  have hEnergy : E = fun z => ‖U z‖^2/2 := funext (fun z => soundDifferenceEnergy_eq_fibre_norm (U z))
  have hEc : ContinuousOn E (Icc 0 T ×ˢ (univ : Set Space)) := by
    rw [hEnergy]
    exact ((hUc.norm).pow 2).div_const (2:ℝ)
  have hE : ContDiffOn ℝ 1 E O := by
    rw [hEnergy]
    simpa only [div_eq_mul_inv] using (hU.norm_sq (𝕜 := ℝ)).mul (contDiffOn_const (c := (2:ℝ)⁻¹))
  have hFlux : ContDiffOn ℝ 1 J O := by
    have hZ₁ := (WithLp.fstL 2 ℝ ℝ Space).contDiff.comp_contDiffOn hZ
    have hZ₂ := (WithLp.sndL 2 ℝ ℝ Space).contDiff.comp_contDiffOn hZ
    have hU₁ := (WithLp.fstL 2 ℝ ℝ Space).contDiff.comp_contDiffOn hU
    have hU₂ := (WithLp.sndL 2 ℝ ℝ Space).contDiff.comp_contDiffOn hU
    exact (hE.smul hZ₂).sub ((hZ₁.mul hU₁).smul hU₂)
  have hBal (t : ℝ) (ht : t ∈ Ioo 0 T) (x : Space) :
      timePartial E (t,x) = W (t,x)-divergence (fun y => J (t,y)) x := by
    have hz : (t,x) ∈ O := ⟨ht,mem_univ _⟩
    have hUd := (hU.contDiffAt (hO.mem_nhds hz)).differentiableAt one_ne_zero
    have hZd := (hZ.contDiffAt (hO.mem_nhds hz)).differentiableAt one_ne_zero
    have h := soundMean_localEnergy_balance hUd hZd _ (hEq t ht x)
    change timePartial E (t,x) + divergence (fun y => J (t,y)) x = W (t,x) at h
    linarith only [h]
  have hSpeed' (t : ℝ) (ht : t ∈ Ioo 0 T) (x : Space) : ‖J (t,x)‖ ≤ speed*E (t,x) :=
    (norm_soundDifferenceFlux_le _ _ _ _).trans
      (mul_le_mul_of_nonneg_right (hSpeed t ht x) (soundDifferenceEnergy_nonneg _ _))
  have hWork (t : ℝ) (ht : t ∈ Ioo 0 T) (x : Space) (hx : x ∈ Metric.closedBall center (R-speed*t)) :
      W (t,x) ≤ C*E (t,x) := by
    have hx₀ : x ∈ Metric.closedBall center R :=
      Metric.closedBall_subset_closedBall (sub_le_self _ (mul_nonneg hs ht.1.le)) hx
    let u := U (t,x)
    let A (i : Fin 3) := soundPrincipal (axis i) (fderiv ℝ Z (t,x) (spatialDirection i))
    have hl : ⟪u,B (t,x) u⟫ ≤ N*‖u‖^2 := calc
      _ ≤ ‖u‖*‖B (t,x) u‖ := real_inner_le_norm _ _
      _ ≤ ‖u‖*(N*‖u‖) := mul_le_mul_of_nonneg_left
        ((B (t,x)).le_of_opNorm_le (hLower t ht x hx₀) u) (norm_nonneg _)
      _ = _ := by ring
    have hc (i : Fin 3) : -⟪u,A i u⟫ ≤ (‖soundPrincipal (axis i)‖*K)*‖u‖^2 := by
      have hA : ‖A i‖ ≤ ‖soundPrincipal (axis i)‖*K :=
        ((soundPrincipal (axis i)).le_opNorm _).trans
          (mul_le_mul_of_nonneg_left (hDeriv t ht x hx₀ i) (norm_nonneg _))
      calc
        _ ≤ |⟪u,A i u⟫| := neg_le_abs _
        _ ≤ ‖u‖*‖A i u‖ := abs_real_inner_le_norm _ _
        _ ≤ ‖u‖*((‖soundPrincipal (axis i)‖*K)*‖u‖) := mul_le_mul_of_nonneg_left
          ((A i).le_of_opNorm_le hA u) (norm_nonneg _)
        _ = _ := by ring
    have hsum := Finset.sum_le_sum (fun i (_ : i ∈ Finset.univ) => hc i)
    rw [Finset.sum_neg_distrib,← Finset.sum_mul] at hsum
    unfold W
    rw [hF t ht x hx,add_zero,hEnergy]
    change ⟪u,B (t,x) u⟫-(∑ i, ⟪u,A i u⟫)/2 ≤ C*(‖u‖^2/2)
    dsimp only [C]
    linarith only [hl,hsum]
  have hZero (x : Space) (hx : x ∈ Metric.ball center R) : E (0,x) = 0 := by
    rw [hEnergy]
    change ‖U (0,x)‖^2/2 = 0
    rw [hInit x hx,norm_zero]
    norm_num
  have h := Gluing.energy_zero_at_cone_tip_of_local_work hT hs hR center hEc hE hFlux
    (fun t _ x => soundDifferenceEnergy_nonneg (U (t,x)).fst (U (t,x)).snd) hSpeed' hWork hBal hZero
  rw [hEnergy] at h
  apply norm_eq_zero.mp
  apply mul_self_eq_zero.mp
  simpa only [pow_two] using (show ‖U (T,center)‖^2 = 0 by linarith only [h])

theorem soundMean_eq_zero_at_of_initial_and_forcing {T R speed K N : ℝ}
    (hT : 0 < T) (hs : 0 ≤ speed) (hR : speed*T < R) (hK : 0 ≤ K) (hN : 0 ≤ N)
    (center : Space) {U Z F : SpaceTime → AcousticFibre} {B : SpaceTime → AcousticFibre →L[ℝ] AcousticFibre}
    (hUc : ContinuousOn U (Icc 0 T ×ˢ (univ : Set Space)))
    (hU : ContDiffOn ℝ 1 U (Ioo 0 T ×ˢ (univ : Set Space)))
    (hZ : ContDiffOn ℝ 1 Z (Ioo 0 T ×ˢ (univ : Set Space)))
    (hEq : ∀ t ∈ Ioo 0 T, ∀ x, fderiv ℝ U (t,x) (1,0) =
      (∑ i, soundPrincipal (axis i) (Z (t,x)) (fderiv ℝ U (t,x) (spatialDirection i)))+
      (B (t,x) (U (t,x))+F (t,x)))
    (hSpeed : ∀ t ∈ Ioo 0 T, ∀ x, ‖(Z (t,x)).snd‖ + |(Z (t,x)).fst| ≤ speed)
    (hDeriv : ∀ t ∈ Ioo 0 T, ∀ x ∈ Metric.closedBall center R, ∀ i,
      ‖fderiv ℝ Z (t,x) (spatialDirection i)‖ ≤ K)
    (hLower : ∀ t ∈ Ioo 0 T, ∀ x ∈ Metric.closedBall center R, ‖B (t,x)‖ ≤ N)
    (hF : ∀ t ∈ Ioo 0 T, ∀ x ∈ Metric.closedBall center R, F (t,x) = 0)
    (hInit : ∀ x ∈ Metric.ball center R, U (0,x) = 0) :
    U (T,center) = 0 :=
  soundMean_eq_zero_at_of_initial_and_forcing_cone hT hs hR hK hN center hUc hU hZ
    hEq hSpeed hDeriv hLower
    (fun t ht x hx => hF t ht x (Metric.closedBall_subset_closedBall
      (sub_le_self _ (mul_nonneg hs ht.1.le)) hx)) hInit

theorem tsupport_soundMean_subset_of_source_cone {T R speed K N : ℝ}
    (hs : 0 ≤ speed) (hK : 0 ≤ K) (hN : 0 ≤ N)
    {U Z F : SpaceTime → AcousticFibre} {B : SpaceTime → AcousticFibre →L[ℝ] AcousticFibre}
    (hUc : ContinuousOn U (Icc 0 T ×ˢ (univ : Set Space)))
    (hU : ContDiffOn ℝ 1 U (Ioo 0 T ×ˢ (univ : Set Space)))
    (hZ : ContDiffOn ℝ 1 Z (Ioo 0 T ×ˢ (univ : Set Space)))
    (hEq : ∀ t ∈ Ioo 0 T, ∀ x, fderiv ℝ U (t,x) (1,0) =
      (∑ i, soundPrincipal (axis i) (Z (t,x)) (fderiv ℝ U (t,x) (spatialDirection i)))+
      (B (t,x) (U (t,x))+F (t,x)))
    (hSpeed : ∀ t ∈ Ioo 0 T, ∀ x, ‖(Z (t,x)).snd‖ + |(Z (t,x)).fst| ≤ speed)
    (hDeriv : ∀ t ∈ Ioo 0 T, ∀ x i, ‖fderiv ℝ Z (t,x) (spatialDirection i)‖ ≤ K)
    (hLower : ∀ t ∈ Ioo 0 T, ∀ x, ‖B (t,x)‖ ≤ N)
    (hF : ∀ t ∈ Ioo 0 T, ∀ x, R+speed*t < ‖x‖ → F (t,x) = 0)
    (hInit : ∀ x, R < ‖x‖ → U (0,x) = 0) :
    ∀ t ∈ Icc 0 T, tsupport (fun x => U (t,x)) ⊆ Metric.closedBall 0 (R+speed*t) := by
  intro t ht
  apply closure_minimal _ Metric.isClosed_closedBall
  intro x hx
  by_contra hx'
  have hx0 : R+speed*t < ‖x‖ := lt_of_not_ge (by simpa only [Metric.mem_closedBall,dist_zero_right] using hx')
  apply hx
  by_cases ht₀ : t = 0
  · rw [ht₀,mul_zero,add_zero] at hx0
    exact ht₀.symm ▸ hInit x hx0
  have htPos : 0 < t := lt_of_le_of_ne ht.1 (Ne.symm ht₀)
  let r := (speed*t+‖x‖-R)/2
  have hr : speed*t < r := by dsimp only [r]; linarith only [hx0]
  have hOut (s : ℝ) (y : Space) (hy : y ∈ Metric.closedBall x (r-speed*s)) : R+speed*s < ‖y‖ := by
    have hTri : ‖x‖ ≤ ‖y-x‖+‖y‖ := calc
      _ = ‖(x-y)+y‖ := by rw [sub_add_cancel]
      _ ≤ ‖x-y‖+‖y‖ := norm_add_le _ _
      _ = _ := by rw [norm_sub_rev x y]
    have hNear : ‖y-x‖ ≤ r-speed*s := by simpa only [Metric.mem_closedBall,dist_eq_norm] using hy
    dsimp only [r] at hNear
    linarith only [hTri,hNear,hx0]
  have hI : Ioo 0 t ⊆ Ioo 0 T := fun _ h => ⟨h.1,h.2.trans_le ht.2⟩
  have hJ : Icc 0 t ⊆ Icc 0 T := fun _ h => ⟨h.1,h.2.trans ht.2⟩
  exact soundMean_eq_zero_at_of_initial_and_forcing_cone htPos hs hr hK hN x
    (hUc.mono (prod_mono hJ Subset.rfl)) (hU.mono (prod_mono hI Subset.rfl))
    (hZ.mono (prod_mono hI Subset.rfl)) (fun s hs y => hEq s (hI hs) y)
    (fun s hs y => hSpeed s (hI hs) y) (fun s hs y _ i => hDeriv s (hI hs) y i)
    (fun s hs y _ => hLower s (hI hs) y) (fun s hs y hy => hF s (hI hs) y (hOut s y hy))
    (fun y hy => hInit y (by
      have hh : y ∈ Metric.closedBall x (r-speed*0) := by
        simpa only [mul_zero,sub_zero] using (Metric.ball_subset_closedBall hy)
      simpa only [mul_zero,add_zero] using hOut 0 y hh))

theorem tsupport_soundMean_subset_of_uniform_source_support {T R speed K N : ℝ}
    (hs : 0 ≤ speed) (hK : 0 ≤ K) (hN : 0 ≤ N)
    {U Z F : SpaceTime → AcousticFibre} {B : SpaceTime → AcousticFibre →L[ℝ] AcousticFibre}
    (hUc : ContinuousOn U (Icc 0 T ×ˢ (univ : Set Space)))
    (hU : ContDiffOn ℝ 1 U (Ioo 0 T ×ˢ (univ : Set Space)))
    (hZ : ContDiffOn ℝ 1 Z (Ioo 0 T ×ˢ (univ : Set Space)))
    (hEq : ∀ t ∈ Ioo 0 T, ∀ x, fderiv ℝ U (t,x) (1,0) =
      (∑ i, soundPrincipal (axis i) (Z (t,x)) (fderiv ℝ U (t,x) (spatialDirection i)))+
      (B (t,x) (U (t,x))+F (t,x)))
    (hSpeed : ∀ t ∈ Ioo 0 T, ∀ x, ‖(Z (t,x)).snd‖ + |(Z (t,x)).fst| ≤ speed)
    (hDeriv : ∀ t ∈ Ioo 0 T, ∀ x i, ‖fderiv ℝ Z (t,x) (spatialDirection i)‖ ≤ K)
    (hLower : ∀ t ∈ Ioo 0 T, ∀ x, ‖B (t,x)‖ ≤ N)
    (hF : ∀ t ∈ Ioo 0 T, ∀ x, R < ‖x‖ → F (t,x) = 0)
    (hInit : ∀ x, R < ‖x‖ → U (0,x) = 0) :
    ∀ t ∈ Icc 0 T, tsupport (fun x => U (t,x)) ⊆ Metric.closedBall 0 (R+speed*t) :=
  tsupport_soundMean_subset_of_source_cone hs hK hN hUc hU hZ hEq hSpeed hDeriv hLower
    (fun t ht x hx => hF t ht x ((le_add_of_nonneg_right (mul_nonneg hs ht.1.le)).trans_lt hx)) hInit

end ChaplyginBlowup.Acoustic
