import ChaplyginBlowup.SoundProfileForceRegularity
import ChaplyginBlowup.LocalSoundProfileMean

/-! After the mean has been solved, the actual periodic source of
the transverse equation has average zero. The mean contribution
to the fast product is the fixed vector times a full angle derivative. -/

noncomputable section

open Set Filter Finset ContinuousLinearMap InnerProductSpace
open scoped ContDiff RealInnerProductSpace Topology

namespace ChaplyginBlowup.Acoustic

open Angle

set_option maxHeartbeats 20000000 in
theorem profileMeanZeroRemainder_periodic {O : Set SpaceTime} (hO : IsOpen O)
    {n : ℕ} (hn : 2 ≤ n) {p : ℝ} (hp : 0 < p) {Z : SpaceTime → SoundState} {m : SpaceTime → Space}
    {V : ℕ → SoundProfile} {M : SpaceTime → SoundState}
    (hZ : ContDiffOn ℝ ∞ Z O) (hm : ContDiffOn ℝ ∞ m O) :
    let Ω := O ×ˢ (univ : Set ℝ)
    let W (w : SpaceTime × ℝ) := M w.1+V n w
    let G (w : SpaceTime × ℝ) := profileKnownForce n (m w.1) V w+
      (⟪m w.1,(W w).fst⟫_ℝ • (profileAngleDerivative (V 1) w).fst,0)
    let G₀ (w : SpaceTime × ℝ) := profileKnownForce n (m w.1) V w+
      (⟪m w.1,(V n w).fst⟫_ℝ • (profileAngleDerivative (V 1) w).fst,0)
    let F (w : SpaceTime × ℝ) := profileLinearized Z W w+G w
    ContDiffOn ℝ ∞ M O → (∀ j ∈ Finset.Icc 1 n, ContDiffOn ℝ ∞ (V j) Ω) →
    (∀ j ∈ Finset.Icc 1 n, ∀ z ∈ O, Function.Periodic (fun θ => V j (z,θ)) p) →
    (∀ z ∈ O, averageOf p (fun θ => V n (z,θ)) = 0) →
    (∀ z ∈ O, soundJetResidual (Z z) (fderiv ℝ M z)+soundSpaceOperator (M z) (fderiv ℝ Z z) =
      -averageOf p (fun θ => G₀ (z,θ))) →
    ∀ z ∈ O, Function.Periodic (fun θ => F (z,θ)) p ∧ averageOf p (fun θ => F (z,θ)) = 0 := by
  intro Ω W G G₀ F hM hV hVp hZero hMean z hz
  have hLast : n ∈ Finset.Icc 1 n := Finset.mem_Icc.mpr ⟨by omega,le_rfl⟩
  have hFirst : 1 ∈ Finset.Icc 1 n := Finset.mem_Icc.mpr ⟨le_rfl,by omega⟩
  have hW : ContDiffOn ℝ ∞ W Ω :=
    (hM.comp contDiff_fst.contDiffOn (fun w hw => hw.1)).add (hV n hLast)
  have hWp (z : SpaceTime) (hz : z ∈ O) : Function.Periodic (fun θ => W (z,θ)) p :=
    fun θ => congrArg (M z+·) (hVp n hLast z hz θ)
  let U := Function.update V n W
  have hu : U n = W := Function.update_self _ _ _
  have hOlder (j : ℕ) (hj : j < n) : U j = V j := Function.update_of_ne (ne_of_lt hj) _ _
  have hU (j : ℕ) (hj : j ∈ Finset.Icc 1 n) : ContDiffOn ℝ ∞ (U j) Ω := by
    rcases lt_or_eq_of_le (Finset.mem_Icc.mp hj).2 with h | rfl
    · rw [hOlder j h]; exact hV j hj
    · rw [hu]; exact hW
  have hUp (j : ℕ) (hj : j ∈ Finset.Icc 1 n) (z : SpaceTime) (hz : z ∈ O) :
      Function.Periodic (fun θ => U j (z,θ)) p := by
    rcases lt_or_eq_of_le (Finset.mem_Icc.mp hj).2 with h | rfl
    · rw [hOlder j h]; exact hVp j hj z hz
    · rw [hu]; exact hWp z hz
  obtain ⟨hG₀,hF₀,hPer₀⟩ := soundProfileOrderForcing_regular hO (n := n) (p := p) (V := V)
    (S := V n) (by omega) hZ hm hV hVp (hV n hLast) (hVp n hLast)
  obtain ⟨hG,hF,hPer⟩ := soundProfileOrderForcing_regular hO (n := n) (p := p) (V := U)
    (S := W) (by omega) hZ hm hU hUp hW hWp
  have hKnown (w : SpaceTime × ℝ) : profileKnownForce n (m w.1) U w =
      profileKnownForce n (m w.1) V w := profileKnownForce_congr hOlder _ _
  have hGfun : (fun w : SpaceTime × ℝ => profileKnownForce n (m w.1) U w+
      (⟪m w.1,(W w).fst⟫_ℝ • (profileAngleDerivative (U 1) w).fst,0)) = G := by
    funext w
    rw [hKnown,hOlder 1 (by omega)]
  have hGG (w : SpaceTime × ℝ) : profileKnownForce n (m w.1) U w+
      (⟪m w.1,(W w).fst⟫_ℝ • (profileAngleDerivative (U 1) w).fst,0) = G w :=
    congrFun hGfun w
  simp only [hu,hGG] at hF hPer
  have hG' : ContDiffOn ℝ ∞ G Ω := hGfun ▸ hG
  have hSlice {A : SoundProfile} (h : ContDiffOn ℝ ∞ A Ω) : Continuous (fun θ => A (z,θ)) :=
    continuousOn_univ.mp (h.continuousOn.comp (continuous_const.prodMk continuous_id).continuousOn
      (fun t _ => ⟨hz,mem_univ t⟩))
  have hAverage (x : SpaceTime) (hx : x ∈ O) : averageOf p (fun θ => W (x,θ)) = M x := by
    have hPn : Continuous (fun θ => V n (x,θ)) := continuousOn_univ.mp
      ((hV n hLast).continuousOn.comp (continuous_const.prodMk continuous_id).continuousOn
        (fun t _ => ⟨hx,mem_univ t⟩))
    unfold averageOf
    change p⁻¹ • (∫ θ in 0..p, M x+V n (x,θ)) = _
    rw [intervalIntegral.integral_add intervalIntegrable_const (hPn.intervalIntegrable _ _),smul_add,
      intervalIntegral.integral_const,sub_zero,smul_smul,inv_mul_cancel₀ hp.ne',one_smul]
    exact add_eq_left.mpr (hZero x hx)
  let L := ⟪m z,(M z).fst⟫_ℝ • (inl ℝ Space ℝ).comp (fst ℝ Space ℝ)
  let D (θ : ℝ) := profileAngleDerivative (V 1) (z,θ)
  have hD : Continuous D := hSlice
    (((hV 1 hFirst).fderiv_of_isOpen (hO.prod isOpen_univ) (m := ∞) (by simp)).clm_apply contDiffOn_const)
  have hGdecomp (θ : ℝ) : G (z,θ) = G₀ (z,θ)+L (D θ) := by
    have he : L (D θ) = (⟪m z,(M z).fst⟫_ℝ • (D θ).fst,0) := by
      change ⟪m z,(M z).fst⟫_ℝ • ((D θ).fst,(0:ℝ)) = _
      rw [Prod.smul_mk,smul_zero]
    dsimp only [G,G₀,W]
    change _ + (⟪m z,(M z+V n (z,θ)).fst⟫_ℝ • (D θ).fst,0) = _ + L (D θ)
    rw [he,Prod.fst_add,inner_add_right,add_smul,add_assoc]
    apply congrArg (profileKnownForce n (m z) V (z,θ) + ·)
    apply Prod.ext
    · exact add_comm _ _
    · exact zero_add _ |>.symm
  have hGavg : averageOf p (fun θ => G (z,θ)) = averageOf p (fun θ => G₀ (z,θ)) := by
    have he := profileAngleDerivative_average_zero_on_open hO (hV 1 hFirst) hz (hVp 1 hFirst z hz)
    simp_rw [hGdecomp]
    unfold averageOf at he ⊢
    have hAdd : (∫ θ in 0..p, G₀ (z,θ)+L (D θ)) =
        (∫ θ in 0..p, G₀ (z,θ))+(∫ θ in 0..p, L (D θ)) :=
      intervalIntegral.integral_add ((hSlice hG₀).intervalIntegrable 0 p)
        ((L.continuous.comp hD).intervalIntegrable 0 p)
    change p⁻¹ • (∫ θ in 0..p, G₀ (z,θ)+L (D θ)) = p⁻¹ • (∫ θ in 0..p, G₀ (z,θ))
    rw [hAdd,smul_add,L.intervalIntegral_comp_comm (hD.intervalIntegrable _ _),← map_smul,he,map_zero,add_zero]
  have hL : averageOf p (fun θ => profileLinearized Z W (z,θ)) =
      -averageOf p (fun θ => G₀ (z,θ)) := by
    have h := profileLinearized_average_on_open hp.le hO Z hW hz
    have hEq : (fun y => averageOf p (fun θ => W (y,θ))) =ᶠ[𝓝 z] M :=
      Filter.mem_of_superset (hO.mem_nhds hz) hAverage
    rw [hEq.fderiv_eq (𝕜 := ℝ),hAverage z hz,hMean z hz] at h
    exact h
  have hFc : Continuous (fun θ => F (z,θ)) := hSlice (by simpa only [F,G] using hF)
  have hLc : Continuous (fun θ => profileLinearized Z W (z,θ)) := by
    apply (hFc.sub (hSlice hG')).congr
    intro θ
    exact add_sub_cancel_right _ _
  refine ⟨?_,?_⟩
  · have he : (fun θ => profileLinearized Z W (z,θ)+
        (profileKnownForce n (m z) U (z,θ)+
          (⟪m z,(W (z,θ)).fst⟫_ℝ • (profileAngleDerivative (U 1) (z,θ)).fst,0))) =
        fun θ => F (z,θ) :=
      funext fun θ => congrArg (profileLinearized Z W (z,θ) + ·) (hGG (z,θ))
    rw [← he]
    exact hPer z hz
  · change averageOf p (fun θ => profileLinearized Z W (z,θ)+G (z,θ)) = 0
    have hAdd : averageOf p (fun θ => profileLinearized Z W (z,θ)+G (z,θ)) =
        averageOf p (fun θ => profileLinearized Z W (z,θ))+averageOf p (fun θ => G (z,θ)) := by
      unfold averageOf
      rw [intervalIntegral.integral_add (hLc.intervalIntegrable _ _) ((hSlice hG').intervalIntegrable _ _),smul_add]
    rw [hAdd,hL,hGavg,neg_add_cancel]

end ChaplyginBlowup.Acoustic
