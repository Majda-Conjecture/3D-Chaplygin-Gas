import ChaplyginBlowup.ProfileGeometryTotalJetReadout
import ChaplyginBlowup.ProfileTransverseTotalCoefficients

/-! The form and the finite time budgets of the Gram coefficients are
obtained from the differential of the actual forward and inverse flow. -/

noncomputable section

open Set Finset ContinuousLinearMap
open scoped ContDiff

namespace ChaplyginBlowup.Ray

open Acoustic DerivativeWeight Variational

variable {E : Type} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [CompleteSpace E]

set_option maxHeartbeats 9000000 in
theorem profile_gramCoefficients_totalJetBound_of_actualFlow
    {T a r H L : ℝ} (hT : 0 < T) (X Y v : SpaceTime → Space) (R : E →ₗᵢ[ℝ] Space) (N : ℕ)
    (ha : 0 ≤ a) (hr : 0 < r) (hH : 0 ≤ H) (hL : 0 ≤ L) :
    let I := Icc (0:ℝ) T
    let S := I ×ˢ (univ : Set Space)
    let F := velocityJacobian X
    let G := velocityJacobian Y ∘ flowLift X
    let V := v ∘ flowLift X
    let K (k : ℕ) := H*profileTimeFactor L k
    ContDiffOn ℝ ∞ X S → ContDiffOn ℝ ∞ Y S → ContDiffOn ℝ ∞ v S →
    (∀ (t : I) x, HasDerivWithinAt (fun u => X (u,x)) (v (t,X (t,x))) I (t:ℝ)) →
    (∀ (t : I) x, Y (t,X (t,x)) = x) → (∀ (t : I) x, X (t,Y (t,x)) = x) →
    ProfileTotalJetBound T F N 0 a r K → ProfileTotalJetBound T G N 0 a r K →
    ProfileTotalJetBound T V N 0 a r K →
    let Q (z : SpaceTime) := (F z).comp R.toContinuousLinearMap
    let Q₁ (z : SpaceTime) := (velocityJacobian v (flowLift X z)).comp (Q z)
    let P (z : SpaceTime) := (Ring.inverse (gramOperator (Q z))).comp (Q z).adjoint
    let B (z : SpaceTime) := -(2:ℝ) • (P z).comp (Q₁ z)
    let A (z : SpaceTime) : Space × ℝ := (G z (V z),0)
    let Hq := ‖R.toContinuousLinearMap‖*H
    let Kf := 1+H
    let radius := 2*r*(1+3*Kf^2*Hq^2)
    let Ci := 2*Kf^2
    let Lp := max L (1+9*Ci*(6*Hq^2*((N:ℝ)+1)))
    let Qcap (k : ℕ) := Hq*profileTimeFactor Lp k
    let Icap (k : ℕ) := Ci*profileTimeFactor Lp k
    let Pcap (k : ℕ) := ∑ j ∈ range (k+1), 3*(Icap j*Qcap (k-j))
    let Bcap (k : ℕ) := 2*(∑ j ∈ range (k+1), 3*(Pcap j*Qcap (k-j)))
    ContDiffOn ℝ ∞ Q S ∧ ContDiffOn ℝ ∞ Q₁ S ∧ ContDiffOn ℝ ∞ P S ∧ ContDiffOn ℝ ∞ B S ∧ ContDiffOn ℝ ∞ A S ∧
    (∀ (t : I) x, HasDerivWithinAt (fun u => Q (u,x)) (Q₁ (t,x)) I (t:ℝ)) ∧
    (∀ z ∈ S, ∀ u, ‖u‖ ≤ Kf*‖Q z u‖) ∧
    ProfileTotalJetBound T Q N 0 a r (fun k => Hq*profileTimeFactor L k) ∧
    ProfileTotalJetBound T Q₁ N 1 a r (fun k => Hq*profileTimeFactor L k) ∧
    ProfileTotalJetBound T P N 0 a radius Pcap ∧ ProfileTotalJetBound T B N 1 a radius Bcap ∧
    ProfileTotalJetBound T A N 0 a r (fun k => 3*H*H*((k:ℝ)+1)*profileTimeFactor L k) := by
  intro I S F G V K hX hY hv hPath hYX hXY hFJet hGJet hVJet Q Q₁ P B A Hq Kf radius Ci Lp Qcap Icap Pcap Bcap
  obtain ⟨hV,hF,hG,hFlow⟩ := profile_lagrangianFlowDifferentials hT X Y v hX hY hv hPath hYX hXY
  let J := (compL ℝ E Space Space).flip R.toContinuousLinearMap
  have hQ : ContDiffOn ℝ ∞ Q S := J.contDiff.comp_contDiffOn hF
  have hXlift : ContDiffOn ℝ ∞ (flowLift X) S := contDiff_fst.contDiffOn.prodMk hX
  have hVel : ContDiffOn ℝ ∞ (velocityJacobian v ∘ flowLift X) S :=
    ((profile_timeJet_spatialSliceDerivative hT isOpen_univ hv 0).1).comp hXlift
      (fun _ hz => ⟨hz.1,mem_univ _⟩)
  have hQ₁ : ContDiffOn ℝ ∞ Q₁ S := hVel.clm_comp hQ
  have hA : ContDiffOn ℝ ∞ A S := (inl ℝ Space ℝ).contDiff.comp_contDiffOn (hG.clm_apply hV)
  have hRate (t : I) (x : Space) : HasDerivWithinAt (fun u => Q (u,x)) (Q₁ (t,x)) I (t:ℝ) := by
    obtain ⟨_,hGF,hM,hDeriv,_⟩ := hFlow t x
    have he : velocityJacobian v (flowLift X (t,x))*F (t,x) = velocityJacobian V (t,x) := by
      rw [hM,mul_assoc,hGF,mul_one]
    have h := J.hasFDerivAt.comp_hasDerivWithinAt (t:ℝ) hDeriv
    change HasDerivWithinAt (fun u => Q (u,x)) (J (velocityJacobian V (t,x))) I (t:ℝ) at h
    rw [← he] at h
    exact h
  have hFiber (z : SpaceTime) (hz : z ∈ S) (u : E) : ‖u‖ ≤ Kf*‖Q z u‖ := by
    obtain ⟨t,x⟩ := z
    let t' : I := ⟨t,hz.1⟩
    have hG0 : ‖G (t,x)‖ ≤ H := by
      simpa [profileSlabTimeSlice,weight,profileTimeFactor,K] using hGJet t' 0 (Nat.zero_le N) x 0
    have he : G (t,x) (Q (t,x) u) = R u :=
      congrArg (fun C : Space →L[ℝ] Space => C (R u)) (hFlow t' x).2.1
    rw [← R.norm_map u,← he]
    exact ((G (t,x)).le_opNorm _).trans (mul_le_mul_of_nonneg_right
      (hG0.trans (le_add_of_nonneg_left zero_le_one)) (norm_nonneg _))
  obtain ⟨hQb,hQ₁b,hAb⟩ := profile_geometry_totalJetBudgets_of_flowData hT X Y v R.toContinuousLinearMap
    N ha hr.le hH hL hX hY hv hPath hYX hXY hFJet hGJet hVJet
  have hK (k : ℕ) : 0 ≤ K k := mul_nonneg hH (profileTimeFactor_nonneg hL k)
  have hHq : 0 ≤ Hq := mul_nonneg (norm_nonneg _) hH
  have hKf : 0 < Kf := by dsimp only [Kf]; positivity
  have hCoeff (k : ℕ) : ‖R.toContinuousLinearMap‖*K k = Hq*profileTimeFactor L k := by
    dsimp only [K,Hq]
    ring
  have hQ' : ProfileTotalJetBound T Q N 0 a r (fun k => Hq*profileTimeFactor L k) := by
    intro t k hk x m
    exact (hQb t k hk x m).trans_eq (congrArg (· * weight (m+k+0) a r) (hCoeff k))
  have hQ₁' : ProfileTotalJetBound T Q₁ N 1 a r (fun k => Hq*profileTimeFactor L k) := by
    intro t k hk x m
    exact (hQ₁b t k hk x m).trans_eq (congrArg (· * weight (m+k+1) a r) (hCoeff k))
  obtain ⟨hP,hB,_,hPb,hBb,_⟩ := profile_transverseCoefficients_totalJetBound hT Q Q₁ V K
    ha hr hHq hL hKf hK hQ hQ₁ hV hRate hFiber hQ' hQ₁' hVJet
  exact ⟨hQ,hQ₁,hP,hB,hA,hRate,hFiber,hQ',hQ₁',hPb,hBb,hAb⟩

end ChaplyginBlowup.Ray
