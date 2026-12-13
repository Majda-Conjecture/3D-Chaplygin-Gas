import ChaplyginBlowup.ProfileGeometryTotalJetReadout
import ChaplyginBlowup.ProfileFrameGramFiber

/-! The transported frame and its actual rate supply the mixed input
on the label-angle cylinder, with the lower bound from the same inverse flow. -/

noncomputable section

open Set ContinuousLinearMap
open scoped ContDiff
namespace ChaplyginBlowup.Ray

open Acoustic DerivativeWeight

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [CompleteSpace E]

theorem ProfileTotalJetBound.labelAngleFDerivLift {W : Type*} [NormedAddCommGroup W] [NormedSpace ℝ W]
    {T a r : ℝ} {u : SpaceTime → W} {N p : ℕ} {H : ℕ → ℝ}
    (hT : 0 < T) (hu : ContDiffOn ℝ ∞ u (Icc (0:ℝ) T ×ˢ (univ : Set Space)))
    (h : ProfileTotalJetBound T u N p a r H) :
    ProfileTotalJetBound T (fun z : ℝ × (Space × ℝ) => u (z.1,z.2.1)) N p a r H := by
  intro t k hk x m
  let f := profileSlabTimeSlice T u k t
  have hf := profileSlabTimeSlice_contDiff hT hu k t
  obtain ⟨_,hD⟩ := norm_iteratedFDerivWithin_labelAngleLift_le isOpen_univ f hf.contDiffOn
  have hSet : Prod.fst ⁻¹' (univ : Set Space) = (univ : Set (Space × ℝ)) := preimage_univ
  rw [hSet] at hD
  have hFB := hD x (mem_univ x) m
  simp only [iteratedFDerivWithin_univ] at hFB
  exact hFB.trans (h t k hk x.1 m)

set_option maxHeartbeats 1600000 in
theorem profile_transverseFrame_totalJetInputs_of_flowData {T a r H L : ℝ} (hT : 0 < T)
    (X Y v : SpaceTime → Space) (R : E →ₗᵢ[ℝ] Space) (N : ℕ)
    (ha : 0 ≤ a) (hr : 0 ≤ r) (hH : 0 ≤ H) (hL : 0 ≤ L) :
    let I := Icc (0:ℝ) T
    let S := I ×ˢ (univ : Set Space)
    let F := velocityJacobian X
    let G := velocityJacobian Y ∘ flowLift X
    let V := v ∘ flowLift X
    let B (k : ℕ) := H*profileTimeFactor L k
    ContDiffOn ℝ ∞ X S → ContDiffOn ℝ ∞ Y S → ContDiffOn ℝ ∞ v S →
    (∀ (t : I) x, HasDerivWithinAt (fun s => X (s,x)) (v (t,X (t,x))) I (t:ℝ)) →
    (∀ (t : I) x, Y (t,X (t,x)) = x) → (∀ (t : I) x, X (t,Y (t,x)) = x) →
    ProfileTotalJetBound T F N 0 a r B → ProfileTotalJetBound T G N 0 a r B →
    ProfileTotalJetBound T V N 0 a r B →
    let Ω := I ×ˢ (univ : Set (Space × ℝ))
    let Q (z : ℝ × (Space × ℝ)) := (F (z.1,z.2.1)).comp R.toContinuousLinearMap
    let Q₁ (z : ℝ × (Space × ℝ)) := (velocityJacobian v (flowLift X (z.1,z.2.1))).comp (Q z)
    ContDiffOn ℝ ∞ Q Ω ∧ ContDiffOn ℝ ∞ Q₁ Ω ∧
    (∀ (t : I) (y : Space × ℝ), HasDerivWithinAt (fun s => Q (s,y)) (Q₁ (t,y)) I (t:ℝ)) ∧
    (∀ (z : ℝ × (Space × ℝ)) (_ : z ∈ Ω) (u : E), ‖u‖ ≤ (max 1 H)*‖Q z u‖) ∧
    ProfileTotalJetBound T Q N 0 a r B ∧ ProfileTotalJetBound T Q₁ N 1 a r B := by
  intro I S F G V B hX hY hv hPath hYX hXY hFj hGj hVj Ω Q Q₁
  obtain ⟨hV,hF,_,hRates⟩ := profile_lagrangianFlowDifferentials hT X Y v hX hY hv hPath hYX hXY
  obtain ⟨hRawQ,hRawQ₁,_⟩ := profile_geometry_totalJetBudgets_of_flowData hT X Y v R.toContinuousLinearMap
    N ha hr hH hL hX hY hv hPath hYX hXY hFj hGj hVj
  have hG₀ : ProfileMixedJetBound T G 0 a r H := by
    intro t k hk x m
    obtain rfl := Nat.eq_zero_of_le_zero hk
    simpa only [Nat.add_zero,B,profileTimeFactor,Nat.factorial_zero,Nat.cast_one,pow_zero,one_pow,one_mul,mul_one]
      using hGj t 0 (Nat.zero_le N) x m
  have hFull := profile_transverseFrame_gramBound_of_inverseFlow hT X Y v R hX hY hv hPath hYX hXY hG₀
  have hNorm : ‖R.toContinuousLinearMap‖ ≤ 1 := R.toContinuousLinearMap.opNorm_le_bound zero_le_one fun w => by
    change ‖R w‖ ≤ 1*‖w‖
    rw [R.norm_map,one_mul]
  let J := (compL ℝ E Space Space).flip R.toContinuousLinearMap
  let Qraw := J ∘ F
  let M := velocityJacobian v ∘ flowLift X
  let Qraw₁ (z : SpaceTime) := (M z).comp (Qraw z)
  have hSq : ContDiffOn ℝ ∞ Qraw S := J.contDiff.comp_contDiffOn hF
  have hLift : ContDiffOn ℝ ∞ (flowLift X) S := contDiff_fst.contDiffOn.prodMk hX
  have hMap : MapsTo (flowLift X) S S := fun _ hz => ⟨hz.1,mem_univ _⟩
  have hM : ContDiffOn ℝ ∞ M S := (profile_timeJet_spatialSliceDerivative hT isOpen_univ hv 0).1.comp hLift hMap
  have hSq₁ : ContDiffOn ℝ ∞ Qraw₁ S := hM.clm_comp hSq
  let lift (z : ℝ × (Space × ℝ)) : SpaceTime := (z.1,z.2.1)
  have hLft : ContDiff ℝ ∞ lift := contDiff_fst.prodMk (contDiff_fst.comp contDiff_snd)
  have hMapS : MapsTo lift Ω S := fun _ hz => ⟨hz.1,mem_univ _⟩
  have hRate (t : I) (y : Space × ℝ) : HasDerivWithinAt (fun s => Q (s,y)) (Q₁ (t,y)) I (t:ℝ) := by
    obtain ⟨_,hGF,hF₀,hD,_⟩ := hRates t y.1
    have hEq : velocityJacobian V (t,y.1) = M (t,y.1)*F (t,y.1) := by
      change _ = velocityJacobian v (flowLift X (t,y.1))*velocityJacobian X (t,y.1)
      rw [hF₀,mul_assoc,hGF,mul_one]
    rw [hEq] at hD
    exact J.hasFDerivAt.comp_hasDerivWithinAt (t:ℝ) hD
  have hFiber (z : ℝ × (Space × ℝ)) (hz : z ∈ Ω) (w : E) : ‖w‖ ≤ (max 1 H)*‖Q z w‖ :=
    (hFull ⟨z.1,hz.1⟩ z.2.1).1 w
  have hB (k : ℕ) : 0 ≤ B k := mul_nonneg hH (profileTimeFactor_nonneg hL k)
  have hQb : ProfileTotalJetBound T Qraw N 0 a r B :=
    hRawQ.mono_budget hr fun k _ => mul_le_of_le_one_left (hB k) hNorm
  have hQ₁b : ProfileTotalJetBound T Qraw₁ N 1 a r B :=
    hRawQ₁.mono_budget hr fun k _ => mul_le_of_le_one_left (hB k) hNorm
  have hQeq : Q = fun z : ℝ × (Space × ℝ) => Qraw (z.1,z.2.1) := rfl
  have hQ₁eq : Q₁ = fun z : ℝ × (Space × ℝ) => Qraw₁ (z.1,z.2.1) := rfl
  refine ⟨?_,?_,hRate,hFiber,?_,?_⟩
  · rw [hQeq]
    exact hSq.comp hLft.contDiffOn hMapS
  · rw [hQ₁eq]
    exact hSq₁.comp hLft.contDiffOn hMapS
  · rw [hQeq]
    exact ProfileTotalJetBound.labelAngleFDerivLift (u := Qraw) hT hSq hQb
  · rw [hQ₁eq]
    exact ProfileTotalJetBound.labelAngleFDerivLift (u := Qraw₁) hT hSq₁ hQ₁b

end ChaplyginBlowup.Ray
