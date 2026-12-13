import ChaplyginBlowup.ProfileTransverseFrameTotalInputs
import ChaplyginBlowup.ProfileTotalJetLinearAlgebra
import ChaplyginBlowup.AcousticWeightedForces
import ChaplyginBlowup.ProfileOrderedFDerivNorm
import ChaplyginBlowup.ProfileMixedWordBilinearWeight

/-! The skew term of the transverse source uses the original velocity
Jacobian, the phase normal, and the longitudinal scalar polarization.
Only the Jacobian costs a derivative. -/

noncomputable section

open Set Finset MeasureTheory ContinuousLinearMap
open scoped ContDiff ENNReal

namespace ChaplyginBlowup.Acoustic

open Ray DerivativeWeight

private def skewLinear : (Space →L[ℝ] Space) →L[ℝ] (Space →L[ℝ] Space) :=
  let adj : (Space →L[ℝ] Space) →L[ℝ] (Space →L[ℝ] Space) :=
    (ContinuousLinearMap.adjoint (𝕜 := ℝ) (E := Space) (F := Space)).toLinearIsometry.toContinuousLinearMap
  ContinuousLinearMap.id ℝ (Space →L[ℝ] Space) - adj

private theorem norm_skewLinear_le : ‖skewLinear‖ ≤ 2 := by
  apply skewLinear.opNorm_le_bound (by norm_num)
  intro A
  change ‖A-A.adjoint‖ ≤ 2*‖A‖
  exact (norm_sub_le _ _).trans_eq (by rw [(ContinuousLinearMap.adjoint (𝕜 := ℝ)).norm_map, two_mul])

private theorem velocitySkew_totalJetInput {T a r : ℝ} (hT : 0 < T) {v : SpaceTime → Space}
    {N o : ℕ} {H : ℕ → ℝ} (hr : 0 ≤ r) (hH : ∀ j, 0 ≤ H j)
    (hv : ContDiffOn ℝ ∞ v (Icc 0 T ×ˢ (univ : Set Space)))
    (hV : ProfileTotalJetBound T v N o a r H) :
    ContDiffOn ℝ ∞ (velocitySkew v) (Icc 0 T ×ˢ (univ : Set Space)) ∧
      ProfileTotalJetBound T (velocitySkew v) N (o+1) a r (fun j => 2*H j) := by
  change ContDiffOn ℝ ∞ (skewLinear ∘ velocityJacobian v) (Icc 0 T ×ˢ (univ : Set Space)) ∧
    ProfileTotalJetBound T (skewLinear ∘ velocityJacobian v) N (o+1) a r (fun j => 2*H j)
  have hJac := (profile_timeJet_spatialSliceDerivative hT isOpen_univ hv 0).1
  have hJacB : ProfileTotalJetBound T (velocityJacobian v) N (o+1) a r H :=
    ProfileTotalJetBound.spatialDifferential hT hv hV
  exact ⟨skewLinear.contDiff.comp_contDiffOn hJac, (ProfileTotalJetBound.map hT skewLinear hJac hJacB).mono_budget hr
    (fun j _ => mul_le_mul_of_nonneg_right norm_skewLinear_le (hH j))⟩

set_option maxHeartbeats 900000 in
theorem profile_transverseSkew_totalJetBound {T a r : ℝ} (hT : 0 < T)
    (v m : SpaceTime → Space) (ell : ℝ × (Space × ℝ) → ℝ) (N ov om oe : ℕ)
    (Hv Hm He : ℕ → ℝ) (ha : 0 ≤ a) (hr : 0 ≤ r)
    (hHv : ∀ j, 0 ≤ Hv j) (hHm : ∀ j, 0 ≤ Hm j) (hHe : ∀ j, 0 ≤ He j) :
    let S := Icc (0:ℝ) T ×ˢ (univ : Set Space)
    let Ω := Icc (0:ℝ) T ×ˢ (univ : Set (Space × ℝ))
    let K (j : ℕ) := ∑ i ∈ range (j+1), 3*(2*Hv i*Hm (j-i))
    let B (j : ℕ) := ∑ i ∈ range (j+1), 3*(He i*K (j-i))
    let term (z : ℝ × (Space × ℝ)) := ell z • velocitySkew v (z.1,z.2.1) (m (z.1,z.2.1))
    ContDiffOn ℝ ∞ v S → ContDiffOn ℝ ∞ m S → ContDiffOn ℝ ∞ ell Ω →
    ProfileTotalJetBound T v N ov a r Hv → ProfileTotalJetBound T m N om a r Hm →
    ProfileTotalJetBound T ell N oe a r He →
    ContDiffOn ℝ ∞ term Ω ∧ ProfileTotalJetBound T term N (oe+(ov+1+om)) a r B := by
  intro S Ω K B term hv hm hell hV hM hEll
  let u (z : SpaceTime) := velocitySkew v z (m z)
  let lift (z : ℝ × (Space × ℝ)) : SpaceTime := (z.1,z.2.1)
  let U := u ∘ lift
  obtain ⟨hSkew,hSkewB⟩ := velocitySkew_totalJetInput hT hr hHv hv hV
  have hu : ContDiffOn ℝ ∞ u S := hSkew.clm_apply hm
  have huB : ProfileTotalJetBound T u N (ov+1+om) a r K :=
    ProfileTotalJetBound.clm_apply hT ha hr (fun j => mul_nonneg (by norm_num) (hHv j)) hHm hSkew hm hSkewB hM
  have hUb : ProfileTotalJetBound T U N (ov+1+om) a r K :=
    ProfileTotalJetBound.labelAngleFDerivLift hT hu huB
  have hLift : ContDiff ℝ ∞ lift := contDiff_fst.prodMk (contDiff_fst.comp contDiff_snd)
  have hU : ContDiffOn ℝ ∞ U Ω := hu.comp hLift.contDiffOn (fun _ hz => ⟨hz.1,mem_univ _⟩)
  let A : ℝ →L[ℝ] Space →L[ℝ] Space := lsmul ℝ ℝ
  have hA : ‖A‖ ≤ 1 := A.opNorm_le_bound zero_le_one fun x => by
    rw [one_mul]
    exact (A x).opNorm_le_bound (norm_nonneg _) fun y => by
      change ‖x • y‖ ≤ ‖x‖*‖y‖
      rw [norm_smul]
  have hK (j : ℕ) : 0 ≤ K j := sum_nonneg (fun i _ => by
    have := hHv i
    have := hHm (j-i)
    positivity)
  have hTerm : term = fun z => A (ell z) (U z) := rfl
  rw [hTerm]
  exact ⟨(A.contDiff.comp_contDiffOn hell).clm_apply hU,
    ProfileTotalJetBound.bilinear hT A hA ha hr hHe hK hell hU hEll hUb⟩

set_option maxHeartbeats 4200000 in
theorem profile_transverseSkew_measuredMixedWord_le_totalWeight {T a r : ℝ} (hT : 0 < T)
    {μ : Measure (Space × ℝ)} {p : ℝ≥0∞} (hp : 1 ≤ p)
    (v m : SpaceTime → Space) (ell : ℝ × (Space × ℝ) → ℝ) (t : Icc (0:ℝ) T)
    (k l ov om oe : ℕ) (q : ℝ) (Hv Hm He : ℕ → ℝ) (ha : 0 ≤ a) (hr : 0 ≤ r)
    (hHv : ∀ j, 0 ≤ Hv j) (hHm : ∀ j, 0 ≤ Hm j) (hHe : ∀ j, 0 ≤ He j) :
    let S := Icc (0:ℝ) T ×ˢ (univ : Set Space)
    let Ω := Icc (0:ℝ) T ×ˢ (univ : Set (Space × ℝ))
    let d := transverseLabelAngleAxis
    let K (j : ℕ) := ∑ i ∈ range (j+1), 3*(2*Hv i*Hm (j-i))
    let term (z : ℝ × (Space × ℝ)) := ell z • velocitySkew v (z.1,z.2.1) (m (z.1,z.2.1))
    ContDiffOn ℝ ∞ v S → ContDiffOn ℝ ∞ m S → ContDiffOn ℝ ∞ ell Ω →
    ProfileTotalJetBound T v k ov a r Hv → ProfileTotalJetBound T m k om a r Hm →
    (∀ j ≤ k, ∀ s ≤ l, let J := profileSlabTimeWordJet d q ell j t s
      MemLp J p μ ∧ lpNorm J p μ ≤ He j*weight (s+j+oe) a (2*r)) →
    let J := profileSlabTimeWordJet d q term k t l
    ContDiffOn ℝ ∞ term Ω ∧ MemLp J p μ ∧ lpNorm J p μ ≤
      (∑ j ∈ range (k+1), 3*K j*He (k-j))*weight (l+k+(ov+1+om)+oe) a (2*r) := by
  intro S Ω d K term hv hm hell hV hM hEll J
  let u (z : SpaceTime) := velocitySkew v z (m z)
  let lift (z : ℝ × (Space × ℝ)) : SpaceTime := (z.1,z.2.1)
  let U := u ∘ lift
  obtain ⟨hSkew,hSkewB⟩ := velocitySkew_totalJetInput hT hr hHv hv hV
  have hu : ContDiffOn ℝ ∞ u S := hSkew.clm_apply hm
  have huB : ProfileTotalJetBound T u k (ov+1+om) a r K :=
    ProfileTotalJetBound.clm_apply hT ha hr (fun j => mul_nonneg (by norm_num) (hHv j)) hHm hSkew hm hSkewB hM
  have hUb : ProfileTotalJetBound T U k (ov+1+om) a r K :=
    ProfileTotalJetBound.labelAngleFDerivLift hT hu huB
  have hLift : ContDiff ℝ ∞ lift := contDiff_fst.prodMk (contDiff_fst.comp contDiff_snd)
  have hU : ContDiffOn ℝ ∞ U Ω := hu.comp hLift.contDiffOn (fun _ hz => ⟨hz.1,mem_univ _⟩)
  let B : Space →L[ℝ] ℝ →L[ℝ] Space := (lsmul ℝ ℝ : ℝ →L[ℝ] Space →L[ℝ] Space).flip
  have hB : ‖B‖ ≤ 1 := B.opNorm_le_bound zero_le_one fun x => by
    rw [one_mul]
    exact (B x).opNorm_le_bound (norm_nonneg _) fun y => by
      change ‖y • x‖ ≤ ‖x‖*‖y‖
      rw [norm_smul,mul_comm]
  have hK (j : ℕ) : 0 ≤ K j := sum_nonneg (fun i _ => by
    have := hHv i
    have := hHm (j-i)
    positivity)
  have hCoeff (j : ℕ) (hj : j ≤ k) (s : ℕ) (_ : s ≤ l) (x : Space × ℝ) :
      ‖orderedWordJet d (profileSlabTimeSlice T U j t) x s‖ ≤ K j*weight (s+j+(ov+1+om)) a (2*r) := by
    let n := s+j+(ov+1+om)
    have h := norm_labelAngle_jet_le_iteratedFDeriv (profileSlabTimeSlice_contDiff hT hU j t) x s
    have hPow : (2:ℝ)^s ≤ 2^n := pow_le_pow_right₀ (by norm_num) (by dsimp only [n]; omega)
    refine (h.trans (mul_le_mul_of_nonneg_left (hUb t j hj x s) (by positivity))).trans ?_
    change (2:ℝ)^s*(K j*weight n a r) ≤ K j*weight n a (2*r)
    refine (mul_le_mul_of_nonneg_right hPow (by have := hK j; unfold weight; positivity)).trans_eq ?_
    simp only [weight,mul_pow]
    ring
  have hTerm : term = fun z => B (U z) (ell z) := rfl
  obtain ⟨hLp,hCap⟩ := memLp_and_lpNorm_profileSlabTimeWordJet_bilinear_le_totalWeight
    hT hp d B U ell t l k (ov+1+om) oe q ha (by positivity : 0 ≤ 2*r) K He
    hU hell (fun j _ => hK j) (fun j _ => hHe j) hCoeff hEll
  rw [hTerm]
  refine ⟨(B.contDiff.comp_contDiffOn hU).clm_apply hell,hLp,hCap.trans ?_⟩
  apply mul_le_mul_of_nonneg_right _ (by unfold weight; positivity)
  apply sum_le_sum
  intro j _
  exact mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left
    (mul_le_of_le_one_left (hK j) hB) (by norm_num)) (hHe (k-j))

end ChaplyginBlowup.Acoustic
