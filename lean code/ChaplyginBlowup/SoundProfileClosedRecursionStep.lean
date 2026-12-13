import ChaplyginBlowup.SoundProfileTransverseClosedStep
import ChaplyginBlowup.SoundProfileRecursionStep
import ChaplyginBlowup.SoundProfileLocalCoefficient
import ChaplyginBlowup.SoundLongitudinalClosedProperties

/-! The next longitudinal profile is built from the same mean and
transverse solution on the closed slab. The finite expansion agrees
with the coefficient cancellation on the open slab. -/

noncomputable section

open Set Filter Finset InnerProductSpace ContinuousLinearMap
open scoped ContDiff RealInnerProductSpace Topology

namespace ChaplyginBlowup.Acoustic

open Angle Ray

/-- The two remainders in one step of the closed profile construction.
The transverse forcing uses the mean and incoming longitudinal profile.
The next longitudinal primitive also uses the selected transverse solution. -/
def ClosedProfileStepEquations (T p : ℝ) (n : ℕ) (Z M : SpaceTime → SoundState)
    (m : SpaceTime → Space) (V : ℕ → SoundProfile) (κ : SpaceTime × ℝ → Space)
    (P : SoundProfile) (K K' : Set Space) : Prop :=
  let I := Icc (0:ℝ) T
  let S := I ×ˢ (univ : Set Space)
  let Oθ := (Ioo (0:ℝ) T ×ˢ (univ : Set Space)) ×ˢ (univ : Set ℝ)
  let Ω := S ×ˢ (univ : Set ℝ)
  let v (z : SpaceTime) := (Z z).fst
  let W (w : SpaceTime × ℝ) := M w.1+V n w
  let U (w : SpaceTime × ℝ) := V n w+M w.1+(κ w,0)
  let remainder (A : SoundProfile) (w : SpaceTime × ℝ) :=
    profileLinearized Z A w+profileKnownForce n (m w.1) V w+
      (⟪m w.1,(W w).fst⟫_ℝ • (profileAngleDerivative (V 1) w).fst,0)
  ContDiffOn ℝ ∞ κ Ω ∧ (∀ t ∈ I, ∀ x ∉ K', ∀ θ, κ ((t,x),θ) = 0) ∧ ∃ Rt Rl : SoundProfile,
    ContDiffOn ℝ ∞ Rt Ω ∧ ContDiffOn ℝ ∞ Rl Ω ∧
    EqOn Rt (remainder W) Oθ ∧ EqOn Rl (remainder U) Oθ ∧
    (∀ z ∈ S, Function.Periodic (fun θ => Rt (z,θ)) p ∧ averageOf p (fun θ => Rt (z,θ)) = 0) ∧
    (∀ z ∈ S, Function.Periodic (fun θ => Rl (z,θ)) p ∧ averageOf p (fun θ => Rl (z,θ)) = 0) ∧
    (∀ t ∈ I, ∀ x ∉ K, ∀ θ, Rt ((t,x),θ) = 0) ∧
    (∀ t ∈ I, ∀ x ∉ K', ∀ θ, Rl ((t,x),θ) = 0) ∧
    (∀ w ∈ Ω, fderivWithin ℝ (fun z => κ (z,w.2)) S w.1 (1,v w.1) =
      amplitudeRhs (velocityJacobian v w.1) (m w.1) (κ w) - phaseTransverse (m w.1) (Rt w).fst) ∧
    ∀ w ∈ Ω, P w = -phaseAcousticInverse (Z w.1).snd (m w.1)
      (normalizedPrimitive p (fun θ => Rl (w.1,θ)) w.2)

set_option maxHeartbeats 34500000 in
theorem exists_soundProfile_closedRecursionStep_with_equations {T p : ℝ} (hT : 0 < T) (hp : 0 < p)
    {N n : ℕ} (hn : 2 ≤ n) (hnN : n < N)
    {Z M : SpaceTime → SoundState} {φ : SpaceTime → ℝ} {X Y m a : SpaceTime → Space}
    {f : ℝ → ℝ} {V : ℕ → SoundProfile} {K : Set Space} (hK : IsCompact K) :
    let I := Icc (0:ℝ) T
    let S := I ×ˢ (univ : Set Space)
    let O := Ioo (0:ℝ) T ×ˢ (univ : Set Space)
    let Ω := S ×ˢ (univ : Set ℝ)
    let Oθ := O ×ˢ (univ : Set ℝ)
    let v (z : SpaceTime) := (Z z).fst
    let F₀ (w : SpaceTime × ℝ) := profileKnownForce n (m w.1) V w+
      (⟪m w.1,(V n w).fst⟫_ℝ • (profileAngleDerivative (V 1) w).fst,0)
    ContDiffOn ℝ ∞ Z S → ContDiffOn ℝ ∞ φ S → ContDiffOn ℝ ∞ M S → ContDiffOn ℝ ∞ m S →
    (∀ z ∈ S, (Z z).snd ≠ 0 ∧ m z ≠ 0 ∧
      fderivWithin ℝ m S z (1,v z) = -(velocityJacobian v z).adjoint (m z)) →
    (∀ z ∈ O, materialDerivative v φ z = 0 ∧ m z = spatialGradient φ z ∧ ⟪m z,a z⟫_ℝ = 0) →
    ContDiffOn ℝ ∞ X S → ContDiffOn ℝ ∞ Y S →
    (∀ t x, Y (t,X (t,x)) = x ∧ X (t,Y (t,x)) = x) →
    (∀ t ∈ I, ∀ x, HasDerivWithinAt (fun s => X (s,x)) (v (t,X (t,x))) I t) →
    (∀ j < n, EqOn (soundProfileCoefficient N j Z φ V) 0 Oθ) →
    (∀ j ∈ Finset.Icc 1 n, ContDiffOn ℝ ∞ (V j) Ω ∧
      ∀ z ∈ S, Function.Periodic (fun θ => V j (z,θ)) p) →
    (∀ z ∈ S, averageOf p (fun θ => V n (z,θ)) = 0) →
    (∀ w ∈ Oθ, V 1 w = (f w.2 • a w.1,0) ∧
      profileAngleDerivative (V 1) w = (deriv f w.2 • a w.1,0)) →
    (∀ j ∈ Finset.Icc 1 n, ∀ t ∈ I, ∀ x ∉ K, ∀ θ, V j ((t,x),θ) = 0) →
    (∀ t ∈ I, ∀ x ∉ K, M (t,x) = 0) →
    EqOn (soundJetLinearizationWithin S Z M) (fun z => -averageOf p (fun θ => F₀ (z,θ))) O →
    ∃ (κ : SpaceTime × ℝ → Space) (P : SoundProfile) (K' : Set Space),
      IsCompact K' ∧ ClosedProfileStepEquations T p n Z M m V κ P K K' ∧
      let W (w : SpaceTime × ℝ) := V n w+M w.1+(κ w,0)
      let U := Function.update (Function.update V n W) (n+1) P
      (∀ x θ, κ ((0,x),θ) = 0) ∧
      (∀ w ∈ Ω, ⟪m w.1,κ w⟫_ℝ = 0) ∧
      (∀ z ∈ S, averageOf p (fun θ => P (z,θ)) = 0) ∧
      (∀ j ∈ Finset.Icc 1 (n+1), ContDiffOn ℝ ∞ (U j) Ω ∧
        (∀ z ∈ S, Function.Periodic (fun θ => U j (z,θ)) p) ∧
        ∀ t ∈ I, ∀ x ∉ K', ∀ θ, U j ((t,x),θ) = 0) ∧
      (∀ L c : ℝ, (∀ t ∈ I, ∀ x, ‖v (t,x)‖ ≤ c) →
        (∀ j ∈ Finset.Icc 1 n, ∀ t ∈ I, ∀ x, L+c*t < ‖x‖ → ∀ θ, V j ((t,x),θ) = 0) →
        (∀ t ∈ I, ∀ x, L+c*t < ‖x‖ → M (t,x) = 0) →
        ∀ j ∈ Finset.Icc 1 (n+1), ∀ t ∈ I, ∀ x, L+c*t < ‖x‖ → ∀ θ, U j ((t,x),θ) = 0) ∧
      ∀ j ≤ n, EqOn (soundProfileCoefficient N j Z φ U) 0 Oθ := by
  intro I S O Ω Oθ v F₀ hZ hφ hM hm hGeo hφm hX hY hXY hXdot hCancel hV hV₀ hLead hVS hMS hMean
  have hO : IsOpen O := isOpen_Ioo.prod isOpen_univ
  have hOpenθ : IsOpen Oθ := hO.prod isOpen_univ
  have hOS : O ⊆ S := prod_mono Ioo_subset_Icc_self Subset.rfl
  have hSub : Oθ ⊆ Ω := prod_mono hOS Subset.rfl
  have hmEq (z : SpaceTime) (hz : z ∈ O) : m z = spatialGradient φ z := (hφm z hz).2.1
  have hLast : n ∈ Finset.Icc 1 n := Finset.mem_Icc.mpr ⟨by omega,le_rfl⟩
  obtain ⟨κ,hκ,hκp,hκ₀,hκorth,hκlaw,hκCone,hClosedTrans,Kκ,hKκ,hκS⟩ :=
    exists_transverseProfile_with_closed_material_source hT hp hn hK hZ hM hm
      (fun z hz => (hGeo z hz).2) hX hY hXY hXdot hV hV₀ hVS hMS hMean
  have hG (z : SpaceTime) (hz : z ∈ O) :
      materialDerivative v φ z = 0 ∧ (Z z).snd ≠ 0 ∧ spatialGradient φ z ≠ 0 ∧
      ⟪spatialGradient φ z,a z⟫_ℝ = 0 := by
    rw [← hmEq z hz]
    exact ⟨(hφm z hz).1,(hGeo z (hOS hz)).1,(hGeo z (hOS hz)).2.1,(hφm z hz).2.2⟩
  have hMeanOpen (z : SpaceTime) (hz : z ∈ O) :
      soundJetResidual (Z z) (fderiv ℝ M z)+soundSpaceOperator (M z) (fderiv ℝ Z z) =
        -averageOf p (fun θ => profileKnownForce n (spatialGradient φ z) V (z,θ)+
          (⟪spatialGradient φ z,(V n (z,θ)).fst⟫_ℝ • (deriv f θ • a z),0)) := by
    have hs : S ∈ 𝓝 z := Filter.mem_of_superset (hO.mem_nhds hz) hOS
    have he (θ : ℝ) : F₀ (z,θ) = profileKnownForce n (spatialGradient φ z) V (z,θ)+
        (⟪spatialGradient φ z,(V n (z,θ)).fst⟫_ℝ • (deriv f θ • a z),0) := by
      simp only [F₀,hmEq z hz,(hLead (z,θ) ⟨hz,mem_univ θ⟩).2]
    have h := hMean hz
    unfold soundJetLinearizationWithin at h
    simpa only [fderivWithin_of_mem_nhds hs,he] using h
  let U := Function.update V n (fun w => V n w+M w.1+(κ w,0))
  let W (w : SpaceTime × ℝ) := M w.1+V n w
  have hUₙ : U n = fun w => V n w+M w.1+(κ w,0) := Function.update_self _ _ _
  have hTransOpen (w : SpaceTime × ℝ) (hw : w ∈ Oθ) :
      materialDerivative v (fun z => κ (z,w.2)) w.1 =
        amplitudeRhs (velocityJacobian v w.1) (spatialGradient φ w.1) (κ w)-
          phaseTransverse (spatialGradient φ w.1)
            (profileLinearized Z W w+(profileKnownForce n (spatialGradient φ w.1) V w+
              (⟪spatialGradient φ w.1,(W w).fst⟫_ℝ • (deriv f w.2 • a w.1),0))).fst := by
    rw [← hmEq w.1 hw.1]
    simpa only [add_assoc,(hLead w hw).2] using hκlaw w hw
  have hκprodZero (z : SpaceTime) (hz : z ∈ O) :
      averageOf p (fun θ => (κ (z,θ),(0:ℝ))) = 0 := by
    have hc : Continuous (fun θ => κ (z,θ)) := continuousOn_univ.mp
      (hκ.continuousOn.comp (continuous_const.prodMk continuous_id).continuousOn
        (fun _ _ => ⟨hOS hz,mem_univ _⟩))
    unfold averageOf
    change p⁻¹ • (∫ θ in 0..p, (inl ℝ Space ℝ) (κ (z,θ))) = 0
    rw [(inl ℝ Space ℝ).intervalIntegral_comp_comm (hc.intervalIntegrable 0 p),← map_smul]
    exact ((congrArg (inl ℝ Space ℝ) (hκp z (hOS hz)).2).trans (map_zero _))
  obtain ⟨hRopen,Q,_,hQ,_,_,_,_,_,_,hCancel'⟩ :=
    exists_soundProfileRecursion_step hO hp hn hnN V (M := M) (k := κ) (a := a)
      (f := fun w => f w.2) (d := fun w => deriv f w.2) (hZ.mono hOS) (hφ.mono hOS)
      hCancel (fun j hj => ((hV j hj).1).mono hSub) (fun j hj z hz => (hV j hj).2 z (hOS hz))
      (hM.mono hOS) (hκ.mono hSub)
      (fun z hz θ => congrArg (fun k : Space => (k,(0:ℝ))) ((hκp z (hOS hz)).1 θ))
      hG hLead (fun w hw => by rw [← hmEq w.1 hw.1]; exact hκorth w (hSub hw))
      (fun z hz => ⟨hV₀ z (hOS hz),hκprodZero z hz⟩) hMeanOpen hTransOpen
  · let C := K ∪ Kκ
    have hC : IsCompact C := hK.union hKκ
    have hW : ContDiffOn ℝ ∞ W Ω :=
      (hM.comp contDiff_fst.contDiffOn (fun _ h => h.1)).add (hV n hLast).1
    have hU : ContDiffOn ℝ ∞ (U n) Ω := by
      rw [hUₙ]
      exact ((hV n hLast).1.add (hM.comp contDiff_fst.contDiffOn (fun _ h => h.1))).add
        (hκ.prodMk contDiffOn_const)
    have hVSC (j : ℕ) (hj : j ∈ Finset.Icc 1 n) (t : ℝ) (ht : t ∈ I)
        (x : Space) (hx : x ∉ C) (θ : ℝ) : V j ((t,x),θ) = 0 :=
      hVS j hj t ht x (fun h => hx (Or.inl h)) θ
    have hFields (t : ℝ) (ht : t ∈ I) (x : Space) (hx : x ∉ C) (θ : ℝ) :
        U n ((t,x),θ) = 0 ∧ W ((t,x),θ) = 0 := by
      have hMv := hMS t ht x (fun h => hx (Or.inl h))
      have hKv := hκS t ht x (fun h => hx (Or.inr h)) θ
      constructor <;> simp only [hUₙ,W,hVSC n hLast t ht x hx θ,hMv,hKv,add_zero,zero_add] <;> rfl
    let R₀ (w : SpaceTime × ℝ) :=
      profileLinearized Z (U n) w+profileKnownForce n (m w.1) V w+
        (⟪m w.1,(W w).fst⟫_ℝ • (profileAngleDerivative (V 1) w).fst,0)
    let R₁ (w : SpaceTime × ℝ) :=
      profileLinearized Z (U n) w+(profileKnownForce n (spatialGradient φ w.1) V w+
        (⟪spatialGradient φ w.1,(W w).fst⟫_ℝ • (deriv f w.2 • a w.1),0))
    have hRe : EqOn R₀ R₁ Oθ := by
      intro w hw
      simp only [R₀,R₁,add_assoc,hmEq w.1 hw.1,(hLead w hw).2]
    have hP₀ (z : SpaceTime) (hz : z ∈ O) : Function.Periodic (fun θ => R₀ (z,θ)) p ∧
        averageOf p (fun θ => R₀ (z,θ)) = 0 := by
      have he : (fun θ => R₀ (z,θ)) = fun θ => R₁ (z,θ) := funext fun θ => hRe ⟨hz,mem_univ θ⟩
      rw [he]
      exact hRopen z hz
    obtain ⟨R,hR,hRE,hRP,hRS⟩ := exists_closedProfileSlabRemainder_with_commonSupport hT hp.le
      (show 1 ≤ n by omega) hC.isClosed hZ hm (fun j hj => (hV j hj).1) hU hW hP₀ hVSC hFields
    let P (w : SpaceTime × ℝ) := -phaseAcousticInverse (Z w.1).snd (m w.1)
      (normalizedPrimitive p (fun θ => R (w.1,θ)) w.2)
    obtain ⟨hP,hPP,hPS⟩ := closedLongitudinalProfile_properties hT hp hZ.snd hm
      (fun z hz => (hGeo z hz).1) (fun z hz => (hGeo z hz).2.1) hR hRP hRS
    have hPQ : EqOn P Q Oθ := by
      intro w hw
      have hB : (fun θ => R (w.1,θ)) = fun θ => R₁ (w.1,θ) := by
        funext θ
        have hwθ : (w.1,θ) ∈ Oθ := ⟨hw.1,mem_univ θ⟩
        exact (hRE hwθ).trans (hRe hwθ)
      have hQw := hQ hw
      change Q w = -phaseAcousticInverse (Z w.1).snd (spatialGradient φ w.1)
        (normalizedPrimitive p (fun θ => R₁ (w.1,θ)) w.2) at hQw
      change -phaseAcousticInverse (Z w.1).snd (m w.1)
        (normalizedPrimitive p (fun θ => R (w.1,θ)) w.2) = Q w
      rw [hmEq w.1 hw.1,hB,← hQw]
    obtain ⟨Rt,hRt,hRtOpen,hRtPer,hRtOff,hRate⟩ := hClosedTrans
    have hStepEq : ClosedProfileStepEquations T p n Z M m V κ P K C := by
      refine ⟨hκ,(fun t ht x hx θ => hκS t ht x (fun h => hx (Or.inr h)) θ),
        Rt,R,hRt,hR,hRtOpen,?_,hRtPer,hRP,
        hRtOff,hRS,hRate,fun _ _ => rfl⟩
      simpa only [R₀,hUₙ] using hRE
    refine ⟨κ,P,C,hC,hStepEq,hκ₀,hκorth,(fun z hz => (hPP z hz).2),?_,?_,?_⟩
    · intro j hj
      change ContDiffOn ℝ ∞ ((Function.update U (n+1) P) j) Ω ∧ _
      by_cases hnext : j = n+1
      · subst j
        rw [Function.update_self]
        exact ⟨hP,(fun z hz => (hPP z hz).1),hPS⟩
      rw [Function.update_of_ne hnext]
      by_cases hcurrent : j = n
      · subst j
        refine ⟨hU,?_,fun t ht x hx θ => (hFields t ht x hx θ).1⟩
        intro z hz θ
        rw [hUₙ]
        change V n (z,θ+p)+M z+(κ (z,θ+p),(0:ℝ)) = V n (z,θ)+M z+(κ (z,θ),(0:ℝ))
        have hVp : V n (z,θ+p) = V n (z,θ) := (hV n hLast).2 z hz θ
        have hκper : κ (z,θ+p) = κ (z,θ) := (hκp z hz).1 θ
        rw [hVp,hκper]
      rw [show U j = V j from Function.update_of_ne hcurrent _ _]
      have hj' : j ∈ Finset.Icc 1 n := Finset.mem_Icc.mpr
        ⟨(Finset.mem_Icc.mp hj).1,by have h := (Finset.mem_Icc.mp hj).2; omega⟩
      exact ⟨(hV j hj').1,(hV j hj').2,hVSC j hj'⟩
    · intro L c hc hvCone hmCone
      have hkCone := hκCone L c hc hvCone hmCone
      have hCurrent (t : ℝ) (ht : t ∈ I) (x : Space) (hx : L+c*t < ‖x‖) (θ : ℝ) :
          U n ((t,x),θ) = 0 ∧ W ((t,x),θ) = 0 := by
        have hMv := hmCone t ht x hx
        have hKv := hkCone t ht x hx θ
        constructor <;> simp only [hUₙ,W,hvCone n hLast t ht x hx θ,hMv,hKv,add_zero,zero_add] <;> rfl
      have hRc := closedProfileRemainder_zero_outside_cone (W := U n) (U := W) (V := V)
        hT hR.continuousOn hRE hvCone hCurrent
      intro j hj t ht x hx θ
      change (Function.update U (n+1) P) j ((t,x),θ) = 0
      by_cases hNext : j = n+1
      · subst j
        rw [Function.update_self]
        have hSlice : (fun α => R ((t,x),α)) = fun _ => (0:SoundState) :=
          funext (hRc t ht x hx)
        change -phaseAcousticInverse (Z (t,x)).snd (m (t,x))
          (normalizedPrimitive p (fun α => R ((t,x),α)) θ) = 0
        rw [hSlice]
        simp only [normalizedPrimitive,averageOf,intervalIntegral.integral_zero,smul_zero,sub_zero]
        rw [show phaseAcousticInverse (Z (t,x)).snd (m (t,x)) 0 = 0 from by
          apply Prod.ext <;> simp only [phaseAcousticInverse,Prod.fst_zero,Prod.snd_zero,
            neg_zero,zero_div,zero_smul,inner_zero_right],neg_zero]
      rw [Function.update_of_ne hNext]
      by_cases hCur : j = n
      · subst j
        exact (hCurrent t ht x hx θ).1
      rw [show U j = V j from Function.update_of_ne hCur _ _]
      obtain ⟨hj₁,hj₂⟩ := Finset.mem_Icc.mp hj
      exact hvCone j (Finset.mem_Icc.mpr ⟨hj₁,by omega⟩) t ht x hx θ
    · intro j hj
      change EqOn (soundProfileCoefficient N j Z φ (Function.update U (n+1) P)) 0 Oθ
      have hLocal : EqOn (soundProfileCoefficient N j Z φ (Function.update U (n+1) P))
          (soundProfileCoefficient N j Z φ (Function.update U (n+1) Q)) Oθ :=
        soundProfileCoefficient_eqOn_congr_prefix hOpenθ (fun i _ => by
          by_cases hi : i = n+1
          · subst i
            simpa only [Function.update_self] using hPQ
          · simp only [Function.update_of_ne hi]
            exact fun _ _ => rfl)
      exact hLocal.trans (hCancel' j hj)

set_option maxHeartbeats 34500000 in
theorem exists_soundProfile_closedRecursionStep_with_cone {T p : ℝ} (hT : 0 < T) (hp : 0 < p)
    {N n : ℕ} (hn : 2 ≤ n) (hnN : n < N)
    {Z M : SpaceTime → SoundState} {φ : SpaceTime → ℝ} {X Y m a : SpaceTime → Space}
    {f : ℝ → ℝ} {V : ℕ → SoundProfile} {K : Set Space} (hK : IsCompact K) :
    let I := Icc (0:ℝ) T
    let S := I ×ˢ (univ : Set Space)
    let O := Ioo (0:ℝ) T ×ˢ (univ : Set Space)
    let Ω := S ×ˢ (univ : Set ℝ)
    let Oθ := O ×ˢ (univ : Set ℝ)
    let v (z : SpaceTime) := (Z z).fst
    let F₀ (w : SpaceTime × ℝ) := profileKnownForce n (m w.1) V w+
      (⟪m w.1,(V n w).fst⟫_ℝ • (profileAngleDerivative (V 1) w).fst,0)
    ContDiffOn ℝ ∞ Z S → ContDiffOn ℝ ∞ φ S → ContDiffOn ℝ ∞ M S → ContDiffOn ℝ ∞ m S →
    (∀ z ∈ S, (Z z).snd ≠ 0 ∧ m z ≠ 0 ∧
      fderivWithin ℝ m S z (1,v z) = -(velocityJacobian v z).adjoint (m z)) →
    (∀ z ∈ O, materialDerivative v φ z = 0 ∧ m z = spatialGradient φ z ∧ ⟪m z,a z⟫_ℝ = 0) →
    ContDiffOn ℝ ∞ X S → ContDiffOn ℝ ∞ Y S →
    (∀ t x, Y (t,X (t,x)) = x ∧ X (t,Y (t,x)) = x) →
    (∀ t ∈ I, ∀ x, HasDerivWithinAt (fun s => X (s,x)) (v (t,X (t,x))) I t) →
    (∀ j < n, EqOn (soundProfileCoefficient N j Z φ V) 0 Oθ) →
    (∀ j ∈ Finset.Icc 1 n, ContDiffOn ℝ ∞ (V j) Ω ∧
      ∀ z ∈ S, Function.Periodic (fun θ => V j (z,θ)) p) →
    (∀ z ∈ S, averageOf p (fun θ => V n (z,θ)) = 0) →
    (∀ w ∈ Oθ, V 1 w = (f w.2 • a w.1,0) ∧
      profileAngleDerivative (V 1) w = (deriv f w.2 • a w.1,0)) →
    (∀ j ∈ Finset.Icc 1 n, ∀ t ∈ I, ∀ x ∉ K, ∀ θ, V j ((t,x),θ) = 0) →
    (∀ t ∈ I, ∀ x ∉ K, M (t,x) = 0) →
    EqOn (soundJetLinearizationWithin S Z M) (fun z => -averageOf p (fun θ => F₀ (z,θ))) O →
    ∃ (κ : SpaceTime × ℝ → Space) (P : SoundProfile) (K' : Set Space),
      IsCompact K' ∧
      let W (w : SpaceTime × ℝ) := V n w+M w.1+(κ w,0)
      let U := Function.update (Function.update V n W) (n+1) P
      (∀ x θ, κ ((0,x),θ) = 0) ∧
      (∀ w ∈ Ω, ⟪m w.1,κ w⟫_ℝ = 0) ∧
      (∀ z ∈ S, averageOf p (fun θ => P (z,θ)) = 0) ∧
      (∀ j ∈ Finset.Icc 1 (n+1), ContDiffOn ℝ ∞ (U j) Ω ∧
        (∀ z ∈ S, Function.Periodic (fun θ => U j (z,θ)) p) ∧
        ∀ t ∈ I, ∀ x ∉ K', ∀ θ, U j ((t,x),θ) = 0) ∧
      (∀ L c : ℝ, (∀ t ∈ I, ∀ x, ‖v (t,x)‖ ≤ c) →
        (∀ j ∈ Finset.Icc 1 n, ∀ t ∈ I, ∀ x, L+c*t < ‖x‖ → ∀ θ, V j ((t,x),θ) = 0) →
        (∀ t ∈ I, ∀ x, L+c*t < ‖x‖ → M (t,x) = 0) →
        ∀ j ∈ Finset.Icc 1 (n+1), ∀ t ∈ I, ∀ x, L+c*t < ‖x‖ → ∀ θ, U j ((t,x),θ) = 0) ∧
      ∀ j ≤ n, EqOn (soundProfileCoefficient N j Z φ U) 0 Oθ := by
  intro I S O Ω Oθ v F₀ hZ hφ hM hm hGeo hφm hX hY hXY hXdot hCancel hV hV₀ hLead hVS hMS hMean
  obtain ⟨κ,P,K',hK',_,hs⟩ := exists_soundProfile_closedRecursionStep_with_equations
    hT hp hn hnN hK hZ hφ hM hm hGeo hφm hX hY hXY hXdot hCancel hV hV₀ hLead hVS hMS hMean
  exact ⟨κ,P,K',hK',hs⟩

set_option maxHeartbeats 34500000 in
theorem exists_soundProfile_closedRecursionStep {T p : ℝ} (hT : 0 < T) (hp : 0 < p)
    {N n : ℕ} (hn : 2 ≤ n) (hnN : n < N)
    {Z M : SpaceTime → SoundState} {φ : SpaceTime → ℝ} {X Y m a : SpaceTime → Space}
    {f : ℝ → ℝ} {V : ℕ → SoundProfile} {K : Set Space} (hK : IsCompact K) :
    let I := Icc (0:ℝ) T
    let S := I ×ˢ (univ : Set Space)
    let O := Ioo (0:ℝ) T ×ˢ (univ : Set Space)
    let Ω := S ×ˢ (univ : Set ℝ)
    let Oθ := O ×ˢ (univ : Set ℝ)
    let v (z : SpaceTime) := (Z z).fst
    let F₀ (w : SpaceTime × ℝ) := profileKnownForce n (m w.1) V w+
      (⟪m w.1,(V n w).fst⟫_ℝ • (profileAngleDerivative (V 1) w).fst,0)
    ContDiffOn ℝ ∞ Z S → ContDiffOn ℝ ∞ φ S → ContDiffOn ℝ ∞ M S → ContDiffOn ℝ ∞ m S →
    (∀ z ∈ S, (Z z).snd ≠ 0 ∧ m z ≠ 0 ∧
      fderivWithin ℝ m S z (1,v z) = -(velocityJacobian v z).adjoint (m z)) →
    (∀ z ∈ O, materialDerivative v φ z = 0 ∧ m z = spatialGradient φ z ∧ ⟪m z,a z⟫_ℝ = 0) →
    ContDiffOn ℝ ∞ X S → ContDiffOn ℝ ∞ Y S →
    (∀ t x, Y (t,X (t,x)) = x ∧ X (t,Y (t,x)) = x) →
    (∀ t ∈ I, ∀ x, HasDerivWithinAt (fun s => X (s,x)) (v (t,X (t,x))) I t) →
    (∀ j < n, EqOn (soundProfileCoefficient N j Z φ V) 0 Oθ) →
    (∀ j ∈ Finset.Icc 1 n, ContDiffOn ℝ ∞ (V j) Ω ∧
      ∀ z ∈ S, Function.Periodic (fun θ => V j (z,θ)) p) →
    (∀ z ∈ S, averageOf p (fun θ => V n (z,θ)) = 0) →
    (∀ w ∈ Oθ, V 1 w = (f w.2 • a w.1,0) ∧
      profileAngleDerivative (V 1) w = (deriv f w.2 • a w.1,0)) →
    (∀ j ∈ Finset.Icc 1 n, ∀ t ∈ I, ∀ x ∉ K, ∀ θ, V j ((t,x),θ) = 0) →
    (∀ t ∈ I, ∀ x ∉ K, M (t,x) = 0) →
    EqOn (soundJetLinearizationWithin S Z M) (fun z => -averageOf p (fun θ => F₀ (z,θ))) O →
    ∃ (κ : SpaceTime × ℝ → Space) (P : SoundProfile) (K' : Set Space),
      IsCompact K' ∧
      let W (w : SpaceTime × ℝ) := V n w+M w.1+(κ w,0)
      let U := Function.update (Function.update V n W) (n+1) P
      (∀ x θ, κ ((0,x),θ) = 0) ∧
      (∀ w ∈ Ω, ⟪m w.1,κ w⟫_ℝ = 0) ∧
      (∀ z ∈ S, averageOf p (fun θ => P (z,θ)) = 0) ∧
      (∀ j ∈ Finset.Icc 1 (n+1), ContDiffOn ℝ ∞ (U j) Ω ∧
        (∀ z ∈ S, Function.Periodic (fun θ => U j (z,θ)) p) ∧
        ∀ t ∈ I, ∀ x ∉ K', ∀ θ, U j ((t,x),θ) = 0) ∧
      ∀ j ≤ n, EqOn (soundProfileCoefficient N j Z φ U) 0 Oθ := by
  intro I S O Ω Oθ v F₀ hZ hφ hM hm hGeo hφm hX hY hXY hXdot hCancel hV hV₀ hLead hVS hMS hMean
  obtain ⟨κ,P,K',hK',hInit,hOrth,hAvg,hStep,_,hCancel'⟩ := exists_soundProfile_closedRecursionStep_with_cone
    hT hp hn hnN hK hZ hφ hM hm hGeo hφm hX hY hXY hXdot hCancel hV hV₀ hLead hVS hMS hMean
  exact ⟨κ,P,K',hK',hInit,hOrth,hAvg,hStep,hCancel'⟩

end ChaplyginBlowup.Acoustic
