import ChaplyginBlowup.PreparedPacketFirstOrderFromResidual
import ChaplyginBlowup.SoundProfileNewtonResidualCaps

/-! The original relative mass and momentum derivative retain the
distinct powers from the same normalized physical phase graph. -/

noncomputable section

open Set ContinuousLinearMap
open scoped ContDiff

namespace ChaplyginBlowup.Acoustic

set_option maxHeartbeats 11500000 in
theorem preparedPacket_normalizedPhysicalResidual_caps
    {T freq d B Cmass Cmom : ℝ} (hf : 1 ≤ freq) (hd : 0 < d) (hMom : 0 ≤ Cmom)
    (N : ℕ) (v : SpaceTime → Space) (c φ : SpaceTime → ℝ) (Q : SoundProfile)
    (hc : ContDiff ℝ 1 c) :
    let I := Icc (0:ℝ) T
    let S := I ×ˢ (univ : Set Space)
    let ρ (z : SpaceTime) := (c z)⁻¹
    (∀ z ∈ S, d ≤ c z) → ContDiffOn ℝ ∞ φ S → ContDiffOn ℝ ∞ Q (S ×ˢ (univ : Set ℝ)) →
    EqOn (soundResidual v c) (fun z => (freq⁻¹)^N • Q (phaseGraph freq φ z)) S →
    (∀ (t : I) x, ‖fderiv ℝ (fun y : Space => φ (t,y)) x‖ ≤ B) →
    (∀ (t : I) (y : Space × ℝ), |(Q ((t,y.1),y.2)).snd| ≤ Cmass) →
    (∀ (t : I) (y : Space × ℝ), ‖fderiv ℝ (fun w : Space × ℝ => (Q ((t,w.1),w.2)).fst) y‖ ≤ Cmom) →
    ∀ (t : I) x,
      |relativeMassResidual ρ v (t,x)| ≤ (freq⁻¹)^N*(Cmass/d) ∧
      ‖velocityJacobian (momentumResidual ρ v) (t,x)‖ ≤ (freq⁻¹)^N*(freq*(max 1 B*Cmom)) := by
  intro I S ρ hLower hφ hQ hResidual hPhase hMass hMomentum t x
  have hf₀ := zero_lt_one.trans_le hf
  have hAt (y : Space) : ((t:ℝ),y) ∈ S := ⟨t.property,mem_univ y⟩
  let θ (y : Space) : Space × ℝ := (y,freq*φ (t,y))
  let E (y : Space × ℝ) : Space := (Q ((t,y.1),y.2)).fst
  have hIdentity (y : Space) : momentumResidual ρ v (t,y) = (freq⁻¹)^N • E (θ y) := by
    rw [momentumResidual_inv_sound_eq_soundResidual_fst (hc.differentiable one_ne_zero (t,y))]
    exact congrArg Prod.fst (hResidual (hAt y))
  refine ⟨abs_relativeMassResidual_le_of_normalized_soundResidual hd (hLower _ (hAt x)) hf₀
    (hResidual (hAt x)) (hMass t (θ x)),?_⟩
  have hφ₀ : ContDiff ℝ ∞ (fun y : Space => φ (t,y)) := contDiffOn_univ.mp
    (hφ.comp (contDiff_const.prodMk contDiff_id).contDiffOn (fun y _ => hAt y))
  have hE : ContDiff ℝ ∞ E := contDiffOn_univ.mp (hQ.fst.comp
    (((contDiff_const.prodMk contDiff_fst).prodMk contDiff_snd).contDiffOn)
    (fun y _ => ⟨hAt y.1,mem_univ _⟩))
  let J := (ContinuousLinearMap.id ℝ Space).prod (freq • fderiv ℝ (fun y : Space => φ (t,y)) x)
  have hθ : HasFDerivAt θ J x :=
    (hasFDerivAt_id x).prodMk ((hφ₀.differentiable (by simp) x).hasFDerivAt.const_smul freq)
  have hJ : ‖J‖ ≤ freq*max 1 B := by
    rw [show ‖J‖ = _ from opNorm_prod ..]
    apply max_le
    · exact norm_id_le.trans (one_le_mul_of_one_le_of_one_le hf (le_max_left _ _))
    · rw [norm_smul,Real.norm_of_nonneg hf₀.le]
      exact mul_le_mul_of_nonneg_left ((hPhase t x).trans (le_max_right _ _)) hf₀.le
  have hDeriv := (((hE.differentiable (by simp) (θ x)).hasFDerivAt.comp x hθ).const_smul ((freq⁻¹)^N))
  have hν : 0 ≤ (freq⁻¹)^N := pow_nonneg (inv_nonneg.mpr hf₀.le) _
  change ‖fderiv ℝ (fun y => momentumResidual ρ v (t,y)) x‖ ≤ _
  rw [funext hIdentity]
  change ‖fderiv ℝ (((freq⁻¹)^N) • (E ∘ θ)) x‖ ≤ _
  rw [hDeriv.fderiv,norm_smul,Real.norm_of_nonneg hν]
  apply mul_le_mul_of_nonneg_left _ hν
  exact (((fderiv ℝ E (θ x)).opNorm_comp_le J).trans
    (mul_le_mul (hMomentum t (θ x)) hJ (norm_nonneg _) hMom)).trans_eq (by ring)

end ChaplyginBlowup.Acoustic
