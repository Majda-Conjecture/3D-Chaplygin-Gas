import ChaplyginBlowup.ProfileLagrangianSoundRates
import ChaplyginBlowup.ProfileTotalJetRates
import ChaplyginBlowup.ProfileTotalJetTimeFactors

/-! The same original background satisfies a total-order estimate.
The exponent and radius stay at their initial spatial values. -/

noncomputable section

open Set ContinuousLinearMap
open scoped ContDiff
namespace ChaplyginBlowup.Ray

open Acoustic DerivativeWeight VectorPotential

private theorem totalJets_bilinear_timeFactor {D E F G : Type*} [NormedAddCommGroup D] [NormedSpace ℝ D]
    [NormedAddCommGroup E] [NormedSpace ℝ E] [NormedAddCommGroup F] [NormedSpace ℝ F]
    [NormedAddCommGroup G] [NormedSpace ℝ G]
    {T a r L C₁ C₂ : ℝ} (hT : 0 < T) {N p q : ℕ} (s : ℕ) {u : ℝ × D → E} {v : ℝ × D → F}
    (B : E →L[ℝ] F →L[ℝ] G) (hB : ‖B‖ ≤ 1) (ha : 0 ≤ a) (hr : 0 ≤ r)
    (hL : 0 ≤ L) (hC₁ : 0 ≤ C₁) (hC₂ : 0 ≤ C₂)
    (hU : ContDiffOn ℝ ∞ u (Icc (0:ℝ) T ×ˢ (univ : Set D)))
    (hV : ContDiffOn ℝ ∞ v (Icc (0:ℝ) T ×ˢ (univ : Set D)))
    (hu : ProfileTotalJetBound T u N p a r (fun k => C₁*profileTimeFactor L k))
    (hv : ProfileTotalJetBound T v N q a r (fun k => C₂*((k:ℝ)+1)^s*profileTimeFactor L k)) :
    ProfileTotalJetBound T (fun z => B (u z) (v z)) N (p+q) a r
      (fun k => 3*C₁*C₂*((k:ℝ)+1)^(s+1)*profileTimeFactor L k) := by
  have h₁ (k : ℕ) : 0 ≤ C₁*profileTimeFactor L k := mul_nonneg hC₁ (profileTimeFactor_nonneg hL k)
  have h₂ (k : ℕ) : 0 ≤ C₂*((k:ℝ)+1)^s*profileTimeFactor L k :=
    mul_nonneg (by positivity) (profileTimeFactor_nonneg hL k)
  exact (ProfileTotalJetBound.bilinear hT B hB ha hr h₁ h₂ hU hV hu hv).mono_budget hr
    fun k _ => sum_profileTimeFactors_mul_le hL hC₁ hC₂ k s

set_option maxHeartbeats 3600000 in
theorem profile_lagrangianTotalBudgets {T a r H : ℝ} (hT : 0 < T)
    (X Y v : SpaceTime → Space) (c : SpaceTime → ℝ) (ha : 0 ≤ a) (hr : 0 ≤ r) (hH : 0 ≤ H) :
    let I := Icc (0:ℝ) T
    let S := I ×ˢ (univ : Set Space)
    ContDiffOn ℝ ∞ X S → ContDiffOn ℝ ∞ Y S → ContDiffOn ℝ ∞ v S → ContDiffOn ℝ ∞ c S →
    (∀ (t : I) x, HasDerivWithinAt (fun s => X (s,x)) (v (t,X (t,x))) I (t:ℝ)) →
    (∀ (t : I) x, Y (t,X (t,x)) = x) → (∀ (t : I) x, X (t,Y (t,x)) = x) →
    EqOn (soundResidual v c) 0 (Ioo (0:ℝ) T ×ˢ (univ : Set Space)) →
    let F := velocityJacobian X
    let G := velocityJacobian Y ∘ flowLift X
    let V := v ∘ flowLift X
    let C := c ∘ flowLift X
    ProfileMixedJetBound T F 0 a r H → ProfileMixedJetBound T G 0 a r H →
    ProfileMixedJetBound T V 0 a r H → ProfileMixedJetBound T C 0 a r H →
    let Grad := (InnerProductSpace.toDual ℝ Space).symm.toContinuousLinearEquiv.toContinuousLinearMap
    let L := 1+9*H^2*(1+‖Grad‖+‖coordinateTrace‖)
    let B (k : ℕ) := H*profileTimeFactor L k
    ∀ N, ProfileTotalJetBound T F N 0 a r B ∧ ProfileTotalJetBound T G N 0 a r B ∧
      ProfileTotalJetBound T V N 0 a r B ∧ ProfileTotalJetBound T C N 0 a r B := by
  intro I S hX hY hv hc hPath hYX hXY hSound F G V C hF₀ hG₀ hV₀ hC₀ Grad L B
  obtain ⟨hV,hF,hG,hFlowRates⟩ := profile_lagrangianFlowDifferentials hT X Y v hX hY hv hPath hYX hXY
  obtain ⟨hC,hSoundRates⟩ := profile_lagrangianSoundRates hT X Y v c hX hY hv hc hPath hYX hXY hSound
  let DV := velocityJacobian V
  let DC (z : SpaceTime) := fderiv ℝ (fun y => C (z.1,y)) z.2
  have hDV : ContDiffOn ℝ ∞ DV S := (profile_timeJet_spatialSliceDerivative hT isOpen_univ hV 0).1
  have hDC : ContDiffOn ℝ ∞ DC S := (profile_timeJet_spatialSliceDerivative hT isOpen_univ hC 0).1
  have hDVG : ContDiffOn ℝ ∞ (fun z => DV z*G z) S := hDV.clm_comp hG
  have hDCG : ContDiffOn ℝ ∞ (fun z => (DC z).comp (G z)) S := hDC.clm_comp hG
  have hGDVG : ContDiffOn ℝ ∞ (fun z => G z*(DV z*G z)) S := hG.clm_comp hDVG
  let MB := compL ℝ Space Space Space
  let CB := compL ℝ Space Space ℝ
  let SB := (lsmul ℝ ℝ : ℝ →L[ℝ] Space →L[ℝ] Space)
  have hSB : ‖SB‖ ≤ 1 := SB.opNorm_le_bound zero_le_one fun x =>
    (opNorm_lsmul_apply_le (𝕜 := ℝ) (E := Space) x).trans_eq (one_mul _).symm
  have hL₁ : 1 ≤ L := le_add_of_nonneg_right (by positivity)
  have hL := zero_le_one.trans hL₁
  have hB₀ : B 0 = H := by simp [B,profileTimeFactor]
  have hBudget (C₀ : ℝ) (hC₀ : C₀ ≤ H*L) (k : ℕ) :
      C₀*((k:ℝ)+1)^2*profileTimeFactor L k ≤ B (k+1) := by
    change _ ≤ H*profileTimeFactor L (k+1)
    rw [profileTimeFactor_succ]
    calc
      _ ≤ (H*L)*((k:ℝ)+1)^2*profileTimeFactor L k := mul_le_mul_of_nonneg_right
        (mul_le_mul_of_nonneg_right hC₀ (sq_nonneg _)) (profileTimeFactor_nonneg hL k)
      _ = _ := by ring
  have hGain (U : ℝ) (hU : U ≤ 1+‖Grad‖+‖coordinateTrace‖) : 9*H^3*U ≤ H*L := by
    calc
      _ = H*(9*H^2*U) := by ring
      _ ≤ H*(9*H^2*(1+‖Grad‖+‖coordinateTrace‖)) :=
        mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left hU (by positivity)) hH
      _ ≤ _ := mul_le_mul_of_nonneg_left (le_add_of_nonneg_left zero_le_one) hH
  have hFront (k : ℕ) : B k ≤ B (k+1) := by
    have hK : 1 ≤ ((k:ℝ)+1)^2 := one_le_pow₀ (le_add_of_nonneg_left (Nat.cast_nonneg _))
    exact (mul_le_mul_of_nonneg_right (le_mul_of_one_le_right hH hK) (profileTimeFactor_nonneg hL k)).trans
      (hBudget H (le_mul_of_one_le_right hH hL₁) k)
  have hZeroF := hF₀.total_zero hB₀
  have hZeroG := hG₀.total_zero hB₀
  have hZeroV := hV₀.total_zero hB₀
  have hZeroC := hC₀.total_zero hB₀
  intro N
  induction N with
  | zero => exact ⟨hZeroF,hZeroG,hZeroV,hZeroC⟩
  | succ j ih =>
    obtain ⟨_,hGj,hVj,hCj⟩ := ih
    have hDVj : ProfileTotalJetBound T DV j 1 a r B := hVj.spatialDifferential hT hV
    have hDCj : ProfileTotalJetBound T DC j 1 a r B := hCj.spatialDifferential hT hC
    have h0 {A : Type} [NormedAddCommGroup A] [NormedSpace ℝ A] {u : SpaceTime → A} {p : ℕ}
        (h : ProfileTotalJetBound T u j p a r B) :
        ProfileTotalJetBound T u j p a r (fun k => H*((k:ℝ)+1)^0*profileTimeFactor L k) := by
      simpa only [pow_zero,mul_one,B] using h
    have hM := totalJets_bilinear_timeFactor hT 0 MB (norm_compL_le ℝ Space Space Space)
      ha hr hL hH hH hDV hG hDVj (h0 hGj)
    have hR := totalJets_bilinear_timeFactor hT 0 CB (norm_compL_le ℝ Space Space ℝ)
      ha hr hL hH hH hDC hG hDCj (h0 hGj)
    have hRG := totalJets_bilinear_timeFactor hT 1 MB (norm_compL_le ℝ Space Space Space)
      ha hr hL hH (by positivity : 0 ≤ 3*H*H) hG hDVG hGj hM
    have hRiesz := hR.map hT Grad hDCG
    have hTrace := hM.map hT coordinateTrace hDVG
    have hV₁ : ProfileTotalJetBound T (Grad ∘ fun z => (DC z).comp (G z)) j 1 a r
        (fun k => (‖Grad‖*(3*H*H))*((k:ℝ)+1)^1*profileTimeFactor L k) := by
      exact hRiesz.mono_budget hr fun k _ => le_of_eq (by ring)
    have hC₁ : ProfileTotalJetBound T (coordinateTrace ∘ fun z => DV z * G z) j 1 a r
        (fun k => (‖coordinateTrace‖*(3*H*H))*((k:ℝ)+1)^1*profileTimeFactor L k) := by
      exact hTrace.mono_budget hr fun k _ => le_of_eq (by ring)
    have hRV := totalJets_bilinear_timeFactor hT 1 SB hSB ha hr hL hH
      (by positivity : 0 ≤ ‖Grad‖*(3*H*H)) hC (Grad.contDiff.comp_contDiffOn hDCG) hCj hV₁
    have hRC := totalJets_bilinear_timeFactor hT 1 (ContinuousLinearMap.mul ℝ ℝ) (opNorm_mul_le ℝ ℝ)
      ha hr hL hH (by positivity : 0 ≤ ‖coordinateTrace‖*(3*H*H)) hC
      (coordinateTrace.contDiff.comp_contDiffOn hDVG) hCj hC₁
    have hNeg := hRG.map hT (-ContinuousLinearMap.id ℝ (Space →L[ℝ] Space)) hGDVG
    have hN : ‖(-ContinuousLinearMap.id ℝ (Space →L[ℝ] Space))‖ ≤ 1 :=
      (norm_neg (ContinuousLinearMap.id ℝ (Space →L[ℝ] Space))).le.trans norm_id_le
    have hC_G : 3*H*(3*H*H) ≤ H*L := by
      have hh : (1:ℝ) ≤ 1+‖Grad‖+‖coordinateTrace‖ := by
        linarith only [norm_nonneg Grad,norm_nonneg coordinateTrace]
      have he : 3*H*(3*H*H) = 9*H^3*1 := by ring
      rw [he]
      exact hGain 1 hh
    have hC_V : 3*H*(‖Grad‖*(3*H*H)) ≤ H*L := by
      have hh : ‖Grad‖ ≤ 1+‖Grad‖+‖coordinateTrace‖ := by linarith only [norm_nonneg coordinateTrace]
      convert hGain ‖Grad‖ hh using 1 <;> ring
    have hC_C : 3*H*(‖coordinateTrace‖*(3*H*H)) ≤ H*L := by
      have hh : ‖coordinateTrace‖ ≤ 1+‖Grad‖+‖coordinateTrace‖ := by linarith only [norm_nonneg Grad]
      convert hGain ‖coordinateTrace‖ hh using 1 <;> ring
    refine ⟨profileTotalJetBound_succ_of_rate hT (fun t x => (hFlowRates t x).2.2.2.1) hZeroF
      (hDVj.mono_budget hr fun k _ => hFront k),?_,?_,?_⟩
    · have hgRate (t : I) (x : Space) : HasDerivWithinAt (fun s => G (s,x))
          ((-ContinuousLinearMap.id ℝ (Space →L[ℝ] Space)) (G (t,x)*(DV (t,x)*G (t,x)))) I (t:ℝ) := by
        simpa only [neg_apply,id_apply,mul_assoc] using (hFlowRates t x).2.2.2.2
      refine profileTotalJetBound_succ_of_rate hT
        (v := (-ContinuousLinearMap.id ℝ (Space →L[ℝ] Space)) ∘ fun z => G z*(DV z*G z)) hgRate hZeroG ?_
      apply hNeg.mono_budget hr
      intro k _
      have hκ := profileTimeFactor_nonneg hL k
      exact (mul_le_of_le_one_left (by positivity) hN).trans (hBudget _ hC_G k)
    · exact profileTotalJetBound_succ_of_rate hT (fun t x => (hSoundRates t x).1) hZeroV
        (hRV.mono_budget hr fun k _ => hBudget _ hC_V k)
    · exact profileTotalJetBound_succ_of_rate hT (fun t x => (hSoundRates t x).2) hZeroC
        (hRC.mono_budget hr fun k _ => hBudget _ hC_C k)

end ChaplyginBlowup.Ray
