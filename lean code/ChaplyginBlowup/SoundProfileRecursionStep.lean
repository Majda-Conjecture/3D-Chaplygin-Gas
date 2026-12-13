import ChaplyginBlowup.SoundProfileStepEquations
import ChaplyginBlowup.SoundProfileMeanAssembly
import ChaplyginBlowup.SoundProfileForceRegularity
import ChaplyginBlowup.SoundProfileMean

/-! Assemble one whole stage of the finite Chaplygin expansion. The
already constructed longitudinal profile stays fixed while the mean
and transverse equations are solved. The next longitudinal profile
then removes the next coefficient of the actual residual. -/

noncomputable section

open Set Finset ContinuousLinearMap InnerProductSpace
open scoped ContDiff RealInnerProductSpace

namespace ChaplyginBlowup.Acoustic

open Angle

private theorem continuous_profileSlice {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    {O : Set SpaceTime} {P : SpaceTime × ℝ → E}
    (hP : ContDiffOn ℝ ∞ P (O ×ˢ (univ : Set ℝ))) {z : SpaceTime} (hz : z ∈ O) :
    Continuous (fun θ => P (z,θ)) :=
  continuousOn_univ.mp (hP.continuousOn.comp (continuous_const.prodMk continuous_id).continuousOn
    (fun θ _ => ⟨hz,mem_univ θ⟩))

set_option maxHeartbeats 7500000 in
/-- The forcing for the mean can be formed before solving for the mean
itself. This is the mean-first order used in the periodic Euler
construction (TorusEuler/EndpointPhysicalMeanSolve.lean). -/
theorem profileOrderMeanForce_eq {O : Set SpaceTime} (hO : IsOpen O)
    {V : SoundProfile} (hV : ContDiffOn ℝ ∞ V (O ×ˢ (univ : Set ℝ)))
    {z : SpaceTime} (hz : z ∈ O) {p : ℝ} (hPer : Function.Periodic (fun θ => V (z,θ)) p)
    (m : Space) (M : SoundState) {Q G : ℝ → SoundState} (hQ : Continuous Q) (hG : Continuous G) :
    let D (θ : ℝ) := profileAngleDerivative V (z,θ)
    averageOf p (fun θ => G θ + ⟪m,(M+Q θ).fst⟫_ℝ • D θ) =
      averageOf p (fun θ => G θ + ⟪m,(Q θ).fst⟫_ℝ • D θ) := by
  intro D
  let vs (θ : ℝ) := V (z,θ)
  have hvs : ContDiff ℝ ∞ vs := contDiffOn_univ.mp
    (hV.comp (contDiff_const.prodMk contDiff_id).contDiffOn (fun θ _ => ⟨hz,mem_univ θ⟩))
  let W : SoundProfile := fun w => vs w.2
  have hW : ContDiff ℝ ∞ W := hvs.comp contDiff_snd
  have hWper : Function.Periodic (fun θ => W (z,θ)) p := hPer
  have hVS (θ : ℝ) : HasDerivAt vs (D θ) θ := by
    have hd := ((hV.contDiffAt ((hO.prod isOpen_univ).mem_nhds
      (show (z,θ) ∈ O ×ˢ (univ : Set ℝ) from ⟨hz,mem_univ θ⟩))).differentiableAt
        (by simp)).hasFDerivAt.comp θ (hasFDerivAt_prodMk_right z θ)
    simpa only [vs,D,Function.comp_def,profileAngleDerivative,comp_apply,inr_apply] using hd.hasDerivAt
  have hWS (θ : ℝ) : HasDerivAt vs (profileAngleDerivative W (z,θ)) θ := by
    have hd := ((hW.differentiable (by simp)) (z,θ)).hasFDerivAt.comp θ
      (hasFDerivAt_prodMk_right z θ)
    simpa only [W,Function.comp_def,profileAngleDerivative,comp_apply,inr_apply] using hd.hasDerivAt
  have he : (fun θ => profileAngleDerivative W (z,θ)) = D :=
    funext fun θ => (hWS θ).deriv.symm.trans (hVS θ).deriv
  have hD : Continuous D := by
    rw [show D = deriv vs from funext fun θ => (hVS θ).deriv.symm]
    exact hvs.continuous_deriv (by simp)
  have hD₀ : averageOf p D = 0 := by
    rw [← he]
    exact profileAngleDerivative_average_zero hW z hWper
  let B (θ : ℝ) := G θ+⟪m,(Q θ).fst⟫_ℝ • D θ
  let A := ⟪m,M.fst⟫_ℝ • ContinuousLinearMap.id ℝ SoundState
  have hInner : Continuous (fun θ : ℝ => ⟪m,(Q θ).fst⟫_ℝ) :=
    (continuous_const : Continuous (fun _ : ℝ => m)).inner hQ.fst
  have hB : Continuous B := hG.add (hInner.smul hD)
  have hA := A.continuous.comp hD
  have hEq (θ : ℝ) : G θ+⟪m,(M+Q θ).fst⟫_ℝ • D θ = B θ+A (D θ) := by
    simp only [B,A,Prod.fst_add,inner_add_right,add_smul,smul_apply,id_apply]
    abel
  simp_rw [hEq]
  have hAsum : averageOf p (fun θ => A (D θ)) = 0 := by
    unfold averageOf at hD₀ ⊢
    rw [A.intervalIntegral_comp_comm (hD.intervalIntegrable 0 p),← map_smul,hD₀,map_zero]
  change averageOf p (fun θ => B θ + A (D θ)) = averageOf p B
  unfold averageOf
  have hAdd : (∫ θ in 0..p, B θ+A (D θ)) = (∫ θ in 0..p, B θ)+(∫ θ in 0..p, A (D θ)) :=
    intervalIntegral.integral_add (hB.intervalIntegrable 0 p) (hA.intervalIntegrable 0 p)
  change p⁻¹ • (∫ θ in 0..p, B θ+A (D θ)) = p⁻¹ • (∫ θ in 0..p, B θ)
  change p⁻¹ • (∫ θ in 0..p, A (D θ)) = 0 at hAsum
  rw [hAdd,smul_add,hAsum,add_zero]

set_option maxHeartbeats 8500000 in
theorem exists_soundProfileRecursion_step
    {O : Set SpaceTime} (hO : IsOpen O) {p : ℝ} (hp : 0 < p)
    {N n : ℕ} (hn : 2 ≤ n) (hN : n < N)
    {Z : SpaceTime → SoundState} {φ : SpaceTime → ℝ} (V : ℕ → SoundProfile)
    {M : SpaceTime → SoundState} {k : SpaceTime × ℝ → Space}
    {a : SpaceTime → Space} {f d : SpaceTime × ℝ → ℝ}
    (hZ : ContDiffOn ℝ ∞ Z O) (hφ : ContDiffOn ℝ ∞ φ O) :
    let Ω := O ×ˢ (univ : Set ℝ)
    let v (z : SpaceTime) := (Z z).fst
    let m := spatialGradient φ
    let K (w : SpaceTime × ℝ) : SoundState := (k w,0)
    let S (w : SpaceTime × ℝ) := M w.1+V n w
    let U := Function.update V n (fun w => V n w+M w.1+K w)
    let G (w : SpaceTime × ℝ) := profileKnownForce n (m w.1) V w+
      (⟪m w.1,(S w).fst⟫ • (d w • a w.1),0)
    let meanForce (w : SpaceTime × ℝ) := profileKnownForce n (m w.1) V w+
      (⟪m w.1,(V n w).fst⟫ • (d w • a w.1),0)
    let F (w : SpaceTime × ℝ) := profileLinearized Z (U n) w+G w
    (∀ j < n, EqOn (soundProfileCoefficient N j Z φ V) 0 Ω) →
    (∀ j ∈ Finset.Icc 1 n, ContDiffOn ℝ ∞ (V j) Ω) →
    (∀ j ∈ Finset.Icc 1 n, ∀ z ∈ O, Function.Periodic (fun θ => V j (z,θ)) p) →
    ContDiffOn ℝ ∞ M O → ContDiffOn ℝ ∞ k Ω →
    (∀ z ∈ O, Function.Periodic (fun θ => K (z,θ)) p) →
    (∀ z ∈ O, materialDerivative v φ z = 0 ∧
      (Z z).snd ≠ 0 ∧ m z ≠ 0 ∧ ⟪m z,a z⟫ = 0) →
    (∀ w ∈ Ω, V 1 w = (f w • a w.1,0) ∧
       profileAngleDerivative (V 1) w = (d w • a w.1,0)) →
    (∀ w ∈ Ω, ⟪m w.1,k w⟫ = 0) →
    (∀ z ∈ O, averageOf p (fun θ => V n (z,θ)) = 0 ∧ averageOf p (fun θ => K (z,θ)) = 0) →
    (∀ z ∈ O, soundJetResidual (Z z) (fderiv ℝ M z)+
      soundSpaceOperator (M z) (fderiv ℝ Z z) = -averageOf p (fun θ => meanForce (z,θ))) →
    (∀ w ∈ Ω, materialDerivative v (fun y => k (y,w.2)) w.1 =
      Ray.amplitudeRhs (velocityJacobian v w.1) (m w.1) (k w) -
      phaseTransverse (m w.1) (profileLinearized Z S w+G w).fst) →
    (∀ z ∈ O, Function.Periodic (fun θ => F (z,θ)) p ∧
      averageOf p (fun θ => F (z,θ)) = 0) ∧
    ∃ W : SoundProfile, ContDiffOn ℝ ∞ W Ω ∧
      EqOn W (fun w => -phaseAcousticInverse (Z w.1).snd (m w.1)
        (normalizedPrimitive p (fun θ => F (w.1,θ)) w.2)) Ω ∧
      (∀ z ∈ O, Function.Periodic (fun θ => W (z,θ)) p ∧ averageOf p (fun θ => W (z,θ)) = 0) ∧
      (∀ z ∈ O, (∀ θ, F (z,θ) = F (z,0)) → ∀ θ, W (z,θ) = 0) ∧
      let U' := Function.update U (n+1) W
      (∀ j < n, U' j = V j) ∧ U' n = U n ∧ U' (n+1) = W ∧
      (∀ j ∈ Finset.Icc 1 (n+1), ContDiffOn ℝ ∞ (U' j) Ω ∧
        ∀ z ∈ O, Function.Periodic (fun θ => U' j (z,θ)) p) ∧
      ∀ j ≤ n, EqOn (soundProfileCoefficient N j Z φ U') 0 Ω := by
  intro Ω v m K S U G meanForce F hCancel hV hVp hM hk hKp hGeo hLead hOrth hZero hMean hTrans
  have hΩ : IsOpen Ω := hO.prod isOpen_univ
  have hM' : ContDiffOn ℝ ∞ (fun w : SpaceTime × ℝ => M w.1) Ω :=
    hM.comp contDiff_fst.contDiffOn (fun _ hw => hw.1)
  have hLast : n ∈ Finset.Icc 1 n := Finset.mem_Icc.mpr ⟨by omega,le_rfl⟩
  have hP := hV n hLast
  have hKnown : ContDiffOn ℝ ∞ (fun w : SpaceTime × ℝ => profileKnownForce n (m w.1) V w) Ω := by
    obtain ⟨h,_,_⟩ := soundProfileOrderForcing_regular hO (n := n) (p := p)
      (Z := Z) (m := m) (V := V) (S := fun _ => (0 : SoundState)) (by omega)
      hZ (spatialGradient_contDiffOn hO hφ) hV hVp contDiffOn_const (fun _ _ _ => rfl)
    simpa only [Prod.fst_zero,inner_zero_right,zero_smul,
      show ((0:Space),(0:ℝ)) = (0:SoundState) from rfl,add_zero] using h
  have hForceMean (z : SpaceTime) (hz : z ∈ O) :
      averageOf p (fun θ => G (z,θ)) = averageOf p (fun θ => meanForce (z,θ)) := by
    have hOne : 1 ∈ Finset.Icc 1 n := Finset.mem_Icc.mpr ⟨le_rfl,by omega⟩
    have hAngle (θ : ℝ) : profileAngleDerivative (V 1) (z,θ) = (d (z,θ) • a z,0) :=
      (hLead (z,θ) ⟨hz,mem_univ θ⟩).2
    have h := profileOrderMeanForce_eq hO (hV 1 hOne) hz (hVp 1 hOne z hz)
      (m z) (M z) (continuous_profileSlice hP hz) (continuous_profileSlice hKnown hz)
    dsimp only at h
    simp only [hAngle,Prod.smul_mk,smul_zero] at h
    exact h
  have hS : ContDiffOn ℝ ∞ S Ω := hM'.add hP
  have hK : ContDiffOn ℝ ∞ K Ω := hk.prodMk contDiffOn_const
  have hU0 : U n = (fun w => V n w+M w.1+K w) := Function.update_self _ _ _
  have hU : U n = (fun w => S w+K w) := by
    rw [hU0]
    funext w
    simp only [S,add_comm (V n w) (M w.1)]
  have hOld (j : ℕ) (hj : j < n) : U j = V j :=
    Function.update_of_ne (ne_of_lt hj) _ _
  have hForce (w : SpaceTime × ℝ) :
      profileKnownForce n (m w.1) U w = profileKnownForce n (m w.1) V w :=
    profileKnownForce_congr hOld _ _
  have hSmooth (j : ℕ) (hj : j ∈ Finset.Icc 1 n) : ContDiffOn ℝ ∞ (U j) Ω := by
    rcases lt_or_eq_of_le (Finset.mem_Icc.mp hj).2 with hj' | rfl
    · rw [hOld j hj']
      exact hV j hj
    · rw [hU]
      exact hS.add hK
  have hSp (z : SpaceTime) (hz : z ∈ O) : Function.Periodic (fun θ => S (z,θ)) p :=
    fun θ => congrArg (M z+·) (hVp n hLast z hz θ)
  have hUp (j : ℕ) (hj : j ∈ Finset.Icc 1 n) (z : SpaceTime) (hz : z ∈ O) :
      Function.Periodic (fun θ => U j (z,θ)) p := by
    rcases lt_or_eq_of_le (Finset.mem_Icc.mp hj).2 with hj' | rfl
    · rw [hOld j hj']
      exact hVp j hj z hz
    · rw [hU]
      exact fun θ => congrArg₂ (· + ·) (hSp z hz θ) (hKp z hz θ)
  let G₀ (w : SpaceTime × ℝ) := profileKnownForce n (m w.1) U w+
    (⟪m w.1,(S w).fst⟫ • (profileAngleDerivative (U 1) w).fst,0)
  have hCG : EqOn G₀ G Ω := by
    intro w hw
    dsimp only [G₀,G]
    rw [hForce,hOld 1 (by omega),(hLead w hw).2]
  obtain ⟨hG₀,hF₀,hFp⟩ := soundProfileOrderForcing_regular hO (n := n) (p := p)
    (Z := Z) (m := m) (V := U) (S := S) (by omega) hZ (spatialGradient_contDiffOn hO hφ)
    hSmooth hUp hS hSp
  have hEqF : EqOn F (fun w => profileLinearized Z (U n) w+G₀ w) Ω := by
    intro w hw
    change profileLinearized Z (U n) w+G w = profileLinearized Z (U n) w+G₀ w
    rw [hCG hw]
  have hF : ContDiffOn ℝ ∞ F Ω := hF₀.congr hEqF
  have hPer (z : SpaceTime) (hz : z ∈ O) :
      Function.Periodic (fun θ => F (z,θ)) p ∧ Continuous (fun θ => G (z,θ)) := by
    refine ⟨?_,continuous_profileSlice (hG₀.congr hCG.symm) hz⟩
    intro θ
    change F (z,θ+p) = F (z,θ)
    rw [hEqF (show (z,θ+p) ∈ Ω from ⟨hz,mem_univ (θ+p)⟩),
      hEqF (show (z,θ) ∈ Ω from ⟨hz,mem_univ θ⟩)]
    exact hFp z hz θ
  have hAvg (z : SpaceTime) (hz : z ∈ O) : averageOf p (fun θ => U n (z,θ)) = M z := by
    have hPz := continuous_profileSlice hP hz
    have hKz := continuous_profileSlice hK hz
    obtain ⟨hP₀,hK₀⟩ := hZero z hz
    rw [hU0,averageOf]
    have hC : Continuous (fun θ : ℝ => V n (z,θ)+M z) := hPz.add continuous_const
    have hAdd : (∫ θ in 0..p, V n (z,θ)+M z+K (z,θ)) =
        (∫ θ in 0..p, V n (z,θ)+M z)+(∫ θ in 0..p, K (z,θ)) :=
      intervalIntegral.integral_add (hC.intervalIntegrable 0 p) (hKz.intervalIntegrable 0 p)
    have hAdd' : (∫ θ in 0..p, V n (z,θ)+M z) =
        (∫ θ in 0..p, V n (z,θ))+(∫ _ in 0..p, M z) :=
      intervalIntegral.integral_add (hPz.intervalIntegrable 0 p) intervalIntegrable_const
    change p⁻¹ • (∫ θ in 0..p, V n (z,θ)+M z+K (z,θ)) = _
    rw [hAdd,hAdd',smul_add,smul_add]
    change (averageOf p (fun θ => V n (z,θ))+p⁻¹ • (∫ _ in 0..p, M z))+
      averageOf p (fun θ => K (z,θ)) = _
    rw [hP₀,hK₀,zero_add,add_zero,intervalIntegral.integral_const,sub_zero,smul_smul,
      inv_mul_cancel₀ hp.ne',one_smul]
  have hLower (j : ℕ) (hj : j < n) : EqOn (soundProfileCoefficient N j Z φ U) 0 Ω := by
    intro w hw
    by_cases h : j+1 < n
    · rw [soundProfileCoefficient_congr_prefix (fun i hi => hOld i (hi.trans_lt h))]
      exact hCancel j hj hw
    have he : j+1 = n := by omega
    have hKperp (θ : ℝ) : soundExchange (m w.1) (K (w.1,θ)) = 0 := by
      have h := hOrth (w.1,θ) ⟨hw.1,mem_univ θ⟩
      simp [K,soundExchange,h]
    have hdφ := (hφ.contDiffAt (hO.mem_nhds hw.1)).differentiableAt (by simp)
    have hdP := (hP.contDiffAt (hΩ.mem_nhds hw)).differentiableAt (by simp)
    have hdM := (hM.contDiffAt (hO.mem_nhds hw.1)).differentiableAt (by simp)
    have hdK := (hK.contDiffAt (hΩ.mem_nhds hw)).differentiableAt (by simp)
    have hFill := soundProfileCoefficient_add_mean_transverse (N := N) (k := j) (by omega)
      (hj.trans hN) hdφ (hGeo w.1 hw.1).1 V M K (by simpa only [he] using hdP) hdM hdK hKperp
    dsimp only at hFill
    rw [he] at hFill
    exact hFill.trans (hCancel j hj hw)
  let G' (w : SpaceTime × ℝ) := profileKnownForce n (m w.1) U w+
    (⟪m w.1,(S w).fst⟫ • (d w • a w.1),0)
  have hG' : G' = G := funext fun w => by dsimp only [G',G]; rw [hForce]
  obtain ⟨hZeroF,W,hW,hFormula,hWperiod,hWzero,hStep,hNext⟩ := exists_soundProfileOrder_completion hO hp hn hN
    (V := U) (M := M) (P₀ := V n) (k := k) (a := a) (f := f) (d := d) hZ hφ
    hU hS hk hGeo (by rw [hOld 1 (by omega)]; exact hLead) hOrth hAvg
    (by change ContDiffOn ℝ ∞ (fun w => profileLinearized Z (U n) w + G' w) Ω
        rw [hG']; exact hF)
    (by change ∀ z ∈ O, Function.Periodic (fun θ => profileLinearized Z (U n) (z,θ)+G' (z,θ)) p
        rw [hG']; exact fun z hz => (hPer z hz).1)
    (by change ∀ z ∈ O, Continuous (fun θ => G' (z,θ))
        rw [hG']; exact fun z hz => (hPer z hz).2)
    (by change ∀ z ∈ O, soundJetResidual (Z z) (fderiv ℝ M z)+
          soundSpaceOperator (M z) (fderiv ℝ Z z) = -averageOf p (fun θ => G' (z,θ))
        rw [hG']
        intro z hz
        rw [hForceMean z hz]
        exact hMean z hz)
    (by change ∀ w ∈ Ω, materialDerivative v (fun y => k (y,w.2)) w.1 =
          Ray.amplitudeRhs (velocityJacobian v w.1) (m w.1) (k w) -
          phaseTransverse (m w.1) (profileLinearized Z S w+G' w).fst
        rw [hG']; exact hTrans)
  refine ⟨?_,W,hW,?_,hWperiod,?_,fun j hj => ?_,?_,Function.update_self _ _ _,?_,fun j hj => ?_⟩
  · intro z hz
    refine ⟨(hPer z hz).1,?_⟩
    have h := hZeroF z hz
    change averageOf p (fun θ => profileLinearized Z (U n) (z,θ)+G' (z,θ)) = 0 at h
    rw [hG'] at h
    exact h
  · intro w hw
    have hForm := hFormula hw
    change W w = -phaseAcousticInverse (Z w.1).snd (m w.1)
      (normalizedPrimitive p (fun θ => profileLinearized Z (U n) (w.1,θ)+G' (w.1,θ)) w.2) at hForm
    rw [hG'] at hForm
    exact hForm
  · intro z hz hConst
    apply hWzero z hz
    intro θ
    change profileLinearized Z (U n) (z,θ)+G' (z,θ) =
      profileLinearized Z (U n) (z,0)+G' (z,0)
    rw [hG']
    exact hConst θ
  · rw [Function.update_of_ne (by omega : j ≠ n+1),hOld j hj]
  · exact Function.update_of_ne (by omega : n ≠ n+1) _ _
  · intro j hj
    by_cases h : j = n+1
    · subst j
      rw [Function.update_self]
      exact ⟨hW,fun z hz => (hWperiod z hz).1⟩
    · rw [Function.update_of_ne h]
      obtain ⟨h₁,h₂⟩ := Finset.mem_Icc.mp hj
      have hJn : j ∈ Finset.Icc 1 n := Finset.mem_Icc.mpr ⟨h₁,by omega⟩
      exact ⟨hSmooth j hJn,hUp j hJn⟩
  · rcases lt_or_eq_of_le hj with h | rfl
    · rw [hStep j h]
      exact hLower j h
    · exact hNext

end ChaplyginBlowup.Acoustic
