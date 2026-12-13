import ChaplyginBlowup.PreparedPacketNewtonFromPhaseSum
import ChaplyginBlowup.PreparedPacketClosedCurvatureReserve
import ChaplyginBlowup.OuterPhysicalFirstJetOfMixedProfile

/-! Read the fixed-order inputs to the general Newton neighborhood from
the full profiles and the physical residual of their closed phase sum. -/

noncomputable section

open Set MeasureTheory InnerProductSpace
open scoped ContDiff ENNReal NNReal RealInnerProductSpace

namespace ChaplyginBlowup.Acoustic

open TimeSobolev Seed

/-- The first mixed words of the final profiles give the joint derivative
cap used by the lifted flow, including at both time endpoints. -/
theorem preparedPacket_profileBound_of_mixed_jets
    {T : ℝ} {N : ℕ} (V : ℕ → SoundProfile) (B₁ B₃ : ℝ≥0) :
    let I := Icc (0:ℝ) T
    let Ω := (I ×ˢ (univ : Set Space)) ×ˢ (univ : Set ℝ)
    (∀ j ∈ Finset.Icc 1 N, DifferentiableOn ℝ (V j) Ω) →
    (∀ j ∈ Finset.Icc 1 N, ∀ (t : I) (i k : ℕ) (l : List (Fin 3)),
      i+k+l.length ≤ 1 → ∀ y, ‖profileMixedJet T (V j) t i k l y‖ ≤
        (if j ≤ 2 then B₁ else B₃ : ℝ≥0)) →
    ∀ j ∈ Finset.Icc 1 N, ∀ z ∈ Ω,
      let C := if j ≤ 2 then 5*B₁ else 5*B₃
      ‖V j z‖ ≤ (C:ℝ) ∧ ‖fderivWithin ℝ (V j) Ω z‖ ≤ (C:ℝ) := by
  intro I Ω hDiff hJets j hj z hz C
  let B : ℝ≥0 := if j ≤ 2 then B₁ else B₃
  obtain ⟨hVal,hDeriv⟩ := physical_first_jet_of_mixed_profile (X := 1) le_rfl B.coe_nonneg 0
    (hDiff j hj) (fun t i k l h y => by
      have hm : l.length+k = 0 ∨ l.length+k = 1 := by omega
      rcases hm with hm | hm <;>
        simpa only [Nat.zero_mul,pow_zero,hm,Nat.factorial_zero,Nat.factorial_one,Nat.cast_one,
          one_pow,mul_one,B] using (hJets j hj t i k l h y)) z hz
  have hC : (C:ℝ) = 5*(B:ℝ) := by
    by_cases h : j ≤ 2 <;> simp [C,B,h]
  rw [hC]
  have hVal' : ‖V j z‖ ≤ (B:ℝ) := by simpa only [pow_zero,mul_one] using hVal
  exact ⟨hVal'.trans (le_mul_of_one_le_left B.coe_nonneg (by norm_num)),
    by simpa only [Nat.zero_mul,pow_zero,mul_one] using hDeriv⟩

/-- The closed Eulerian time slice and its coordinate words give the
input to `preparedPacket_profileBound_of_mixed_jets`. Time is differentiated
within the original interval; space and angle are unrestricted. -/
theorem preparedPacket_profileBound_of_closed_words
    {T : ℝ} (hT : 0 < T) {N : ℕ} (V : ℕ → SoundProfile) (B₁ B₃ : ℝ≥0) :
    let I := Icc (0:ℝ) T
    let Ω := (I ×ˢ (univ : Set Space)) ×ˢ (univ : Set ℝ)
    let slice (j i : ℕ) (t : I) (y : Space × ℝ) :=
      iteratedDerivWithin i (fun s => V j ((s,y.1),y.2)) I t
    (∀ j ∈ Finset.Icc 1 N, ContDiffOn ℝ ∞ (V j) Ω) →
    (∀ j ∈ Finset.Icc 1 N, ∀ (t : I) (y : Space × ℝ),
      let B := if j ≤ 2 then B₁ else B₃
      ‖slice j 0 t y‖ ≤ (B:ℝ) ∧ ‖slice j 1 t y‖ ≤ (B:ℝ) ∧
      ‖orderedDerivative [(0,1)] (slice j 0 t) y‖ ≤ (B:ℝ) ∧
      ∀ a : Fin 3, ‖orderedDerivative [(axis a,0)] (slice j 0 t) y‖ ≤ (B:ℝ)) →
    ∀ j ∈ Finset.Icc 1 N, ∀ z ∈ Ω,
      let C := if j ≤ 2 then 5*B₁ else 5*B₃
      ‖V j z‖ ≤ (C:ℝ) ∧ ‖fderivWithin ℝ (V j) Ω z‖ ≤ (C:ℝ) := by
  intro I Ω slice hV hWords
  apply preparedPacket_profileBound_of_mixed_jets V B₁ B₃
    (fun j hj => (hV j hj).differentiableOn (by simp))
  intro j hj t i k l h y
  let z : SpaceTime × ℝ := ((t,y.1),y.2)
  have hz : z ∈ Ω := ⟨⟨t.property,mem_univ _⟩,mem_univ _⟩
  let F (w : Space × ℝ) := V j ((t,w.1),w.2)
  have hF : Differentiable ℝ F := by
    have hEmbed : ContDiff ℝ ∞ (fun w : Space × ℝ => (((t:ℝ),w.1),w.2)) :=
      (contDiff_const.prodMk contDiff_fst).prodMk contDiff_snd
    exact (contDiffOn_univ.mp ((hV j hj).comp hEmbed.contDiffOn
      (fun _ _ => ⟨⟨t.property,mem_univ _⟩,mem_univ _⟩))).differentiable (by simp)
  obtain ⟨hValue,hTime,hAngle,hSpace⟩ := hWords j hj t y
  cases i with
  | zero =>
    cases k with
    | zero =>
      cases l with
      | nil =>
        change ‖V j z‖ ≤ _
        simpa only [slice,iteratedDerivWithin_zero] using hValue
      | cons a l =>
        have hl : l = [] := by
          apply List.length_eq_zero_iff.mp
          simp only [Nat.zero_add,List.length_cons] at h
          omega
        subst l
        have hAxis := (hF y).hasFDerivAt.comp y.1
          (hasFDerivAt_prodMk_left (𝕜 := ℝ) y.1 y.2)
        change ‖fderiv ℝ (F ∘ fun x => (x,y.2)) y.1 (axis a)‖ ≤ _
        rw [hAxis.fderiv]
        simpa only [slice,iteratedDerivWithin_zero,orderedDerivative,directional,ContinuousLinearMap.comp_apply,
          ContinuousLinearMap.inl_apply] using hSpace a
    | succ k =>
      have hk : k = 0 := by omega
      have hl : l = [] := List.length_eq_zero_iff.mp (by omega)
      subst k
      subst l
      have hAngleEq :=
        closedProfile_angleJet_eq_iteratedDeriv ((uniqueDiffOn_Icc hT).prod uniqueDiffOn_univ)
          (hV j hj) 1 (z := ((t:ℝ),y.1)) ⟨t.property,mem_univ _⟩ y.2
      have hAxis := (hF y).hasFDerivAt.comp y.2
        (hasFDerivAt_prodMk_right (𝕜 := ℝ) y.1 y.2)
      change ‖orderedDerivativeWithin ((Icc (0:ℝ) T ×ˢ (univ : Set Space)) ×ˢ (univ : Set ℝ))
        (List.replicate 1 (0,1)) (V j) (((t:ℝ),y.1),y.2)‖ ≤ _
      rw [hAngleEq,iteratedDeriv_one,← fderiv_apply_one_eq_deriv]
      change ‖fderiv ℝ (F ∘ fun θ => (y.1,θ)) y.2 1‖ ≤ _
      rw [hAxis.fderiv]
      simpa only [slice,iteratedDerivWithin_zero,orderedDerivative,directional,ContinuousLinearMap.comp_apply,
        ContinuousLinearMap.inr_apply] using hAngle
  | succ i =>
    have hi : i = 0 := by omega
    have hk : k = 0 := by omega
    have hl : l = [] := List.length_eq_zero_iff.mp (by omega)
    subst i
    subst k
    subst l
    have hEmbed := (hasFDerivAt_prodMk_left (𝕜 := ℝ) (t:ℝ) y.1).prodMk
      (hasFDerivAt_const (𝕜 := ℝ) y.2 (t:ℝ))
    have hMap : MapsTo (fun s : ℝ => ((s,y.1),y.2)) I Ω :=
      fun _ hs => ⟨⟨hs,mem_univ _⟩,mem_univ _⟩
    have hD := (((hV j hj).differentiableOn (by simp) z hz).hasFDerivWithinAt.comp
      (t:ℝ) hEmbed.hasFDerivWithinAt hMap).hasDerivWithinAt
    have hEq := hD.derivWithin (uniqueDiffOn_Icc hT t t.property)
    dsimp only [slice] at hTime
    rw [iteratedDerivWithin_one] at hTime
    change ‖derivWithin (V j ∘ fun s : ℝ => ((s,y.1),y.2)) I t‖ ≤ _ at hTime
    rw [hEq] at hTime
    exact hTime

set_option maxRecDepth 6000 in
set_option maxHeartbeats 10000000 in
/-- The physical mass and signed curvature inputs for Newton are computed
from the residual of the same closed representatives. The scalar costs
`freq⁻ᴺ` and only the momentum derivative pays one frequency. -/
theorem PreparedPacketNewtonMargins.of_closed_residual
    {T freq P₀ ε η Y Gcap K e B Cmass Cmom Kparent Kleading Cremainder : ℝ}
    (hT : 0 < T) (hf : 1 ≤ freq) (hP₀ : 2 ≤ P₀) (hη : 0 < η) (hη₈ : η < 1/8)
    (hK : 0 ≤ K) (he : 0 < e) (hKcap : K ≤ Y) (heCap : e⁻¹ ≤ Y)
    (hmass : 0 ≤ Cmass) (hmom : 0 ≤ Cmom)
    (hKp : 0 ≤ Kparent) (hKl : 0 ≤ Kleading) (hKr : 0 ≤ Cremainder)
    (N : ℕ) (v : SpaceTime → Space) (c φ : SpaceTime → ℝ) (Q : SoundProfile)
    (hc : ContDiff ℝ 2 c) (hv : ContDiff ℝ 2 v)
    (Pc : ClosedBackgroundSobolevPath hT c 1) (Pv : ClosedBackgroundSobolevPath hT v 0)
    (speed jacobian jacobianLipschitz : ℝ≥0) (D : ℝ → ℝ) :
    let I := Icc (0:ℝ) T
    let S := I ×ˢ (univ : Set Space)
    let ρ (z : SpaceTime) := (c z)⁻¹
    let M := (freq⁻¹)^N*(Cmass/(1/2))
    let E := (freq⁻¹)^N*(freq*(max 1 B*Cmom))
    let H := Kparent+Kleading+Cremainder*(freq⁻¹+(freq⁻¹)^2)
    (∀ (t : I) x, let z : SpaceTime := (t,x)
      (1/2:ℝ)+e ≤ c z ∧ c z ≤ 2-e ∧ ‖v z‖+(1+(1/2:ℝ))*e ≤ (1/2:ℝ)*c z ∧
        ‖fderiv ℝ c z‖ ≤ K ∧ ‖fderiv ℝ v z‖ ≤ K ∧ ‖fderiv ℝ (velocityJacobian v) z‖ ≤ K) →
    (∀ t ∈ I, ∀ x, ‖v (t,x)‖ ≤ speed ∧ ‖velocityJacobian v (t,x)‖ ≤ jacobian) →
    (speed:ℝ)+1 ≤ P₀ → (jacobian:ℝ)+1 ≤ P₀ → M+1 ≤ P₀ → M ≤ K →
    (∀ t ∈ I, LipschitzWith jacobianLipschitz (fun x => velocityJacobian v (t,x))) →
    T*(jacobianLipschitz:ℝ)*Gcap^4 ≤ Y →
    ContDiffOn ℝ ∞ φ S → ContDiffOn ℝ ∞ Q (S ×ˢ (univ : Set ℝ)) →
    EqOn (soundResidual v c) (fun z => (freq⁻¹)^N • Q (phaseGraph freq φ z)) S →
    (∀ (t : I) x, ‖fderiv ℝ (fun y : Space => φ (t,y)) x‖ ≤ B) →
    (∀ (t : I) (y : Space × ℝ), |(Q ((t,y.1),y.2)).snd| ≤ Cmass) →
    (∀ (t : I) (y : Space × ℝ),
      ‖fderiv ℝ (fun w : Space × ℝ => (Q ((t,w.1),w.2)).fst) y‖ ≤ Cmom) →
    (∀ (t : I) (x q : Space),
      ⟪velocityJacobian (spatialGradient (chaplyginEnthalpy ρ)) (t,x) q,q⟫ ≤ H*‖q‖^2) →
    Kparent*T^2/Real.pi^2 ≤ 1-4*η → Kleading*T^2/Real.pi^2 ≤ η/2 →
    (Cremainder*(freq⁻¹+(freq⁻¹)^2))*T^2/Real.pi^2 ≤ η/4 →
    T*M ≤ η → (M*(jacobian:ℝ)+E)*T^2/Real.pi^2 ≤ η/4 →
    Measurable D → AntitoneOn D (Ioi 0) → (∀ r, 0 ≤ D r) →
    (∀ t ∈ Ioo 0 T, ∀ x i, newtonFirstOrderCoefficients c v (t,x) i ≤ D ‖x‖) →
    (let σ := (volume : Measure ℝ).restrict (Ioi 0)
     eLpNorm D 1 σ+(ENNReal.ofReal T)^(3/4:ℝ)*eLpNorm D 4 σ ≤ ENNReal.ofReal (3*ε/4)) →
    Nonempty (PreparedPacketNewtonMargins T P₀ ε η Y Gcap c v) := by
  intro I S ρ M E H hState hVelocity hSpeed hJac hMass₀ hMassK hLip hFlow hφ hQ hResidual
    hPhase hScalar hMomentum hHessian hParent hLeading hTail hMass hError hMeas hMono hNonneg hCover hRadial
  have hHalf : (0:ℝ) < 1/2 := by norm_num
  have hcState (z : SpaceTime) (hz : z ∈ S) : (1/2:ℝ) ≤ c z ∧ c z ∈ Icc P₀⁻¹ P₀ := by
    have h := hState ⟨z.1,hz.1⟩ z.2
    have hLower : (1/2:ℝ) ≤ c z := by linarith only [he,h.1]
    have hPpos : 0 < P₀ := (show (0:ℝ) < 2 by norm_num).trans_le hP₀
    have hInv : P₀⁻¹ ≤ (1/2:ℝ) := by
      rw [one_div]
      exact (inv_le_inv₀ hPpos (by norm_num : (0:ℝ) < 2)).2 hP₀
    exact ⟨hLower,hInv.trans hLower,by linarith only [hP₀,he,h.2.1]⟩
  have hCaps := preparedPacket_physical_residual_caps hf hHalf hmass hmom N v c φ Q
    (hc.of_le (by norm_num)) (fun z hz => (hcState z hz).1) hφ hQ hResidual hPhase hScalar hMomentum
  obtain ⟨_,_,_,_,hCurv₀,hSigned,hIntegral,hCurvature,_,_⟩ :=
    preparedPacket_signed_reserve_of_physical_residual hT hf hP₀ hHalf hη hη₈ hmass hmom
      jacobian.coe_nonneg hKp hKl hKr N v c φ Q hc hv Pc Pv hcState hφ hQ hResidual
      hPhase hScalar hMomentum (fun t x => (hVelocity t t.property x).2) hHessian
      hParent hLeading hTail hMass hError
  refine
    ⟨{
      K := K, e := e, M := M, Q := H+(M*(jacobian:ℝ)+E), D := D
      speed := speed, jacobian := jacobian, jacobianLipschitz := jacobianLipschitz
      K0 := hK, e0 := he, Q0 := hCurv₀, Kcap := hKcap, eCap := heCap
      timeMass := hMass, timeCurvature := hCurvature
      state := ?_, firstOrder := ?_, massIntegral := hIntegral, signedCurvature := hSigned
      measurableEnvelope := hMeas, decreasingEnvelope := hMono, nonnegativeEnvelope := hNonneg
      radialCover := hCover, radialBudget := hRadial, velocityCaps := hVelocity
      jacobianBound := hLip, secondFlowCap := hFlow }⟩
  · intro t x
    obtain ⟨hlo,hhi,hsub,hDc,hDv,hDjac⟩ := hState t x
    exact ⟨hlo,hhi,hsub,hDc,hDv,hDjac,(hCaps t x).1.trans hMassK⟩
  · intro t x
    obtain ⟨hv,hj⟩ := hVelocity t t.property x
    exact ⟨(add_le_add hv le_rfl).trans hSpeed,(add_le_add hj le_rfl).trans hJac,
      (add_le_add (hCaps t x).1 le_rfl).trans hMass₀⟩

end ChaplyginBlowup.Acoustic
