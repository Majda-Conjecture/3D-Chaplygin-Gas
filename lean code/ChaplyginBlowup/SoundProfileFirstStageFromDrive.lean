import ChaplyginBlowup.SoundProfileFirstLongitudinalTime
import ChaplyginBlowup.SoundProfileFirstFamilyFromClosedDrive
import ChaplyginBlowup.SoundProfileStageInputWidening
import ChaplyginBlowup.SoundProfileVelocityFibreBudget
import ChaplyginBlowup.SoundProfileLongitudinalCoefficients

/-! Initialize the finite profile recursion from the actual leading
transverse wave and the same acoustic primitive in both proofs. -/

noncomputable section

open Set MeasureTheory ContinuousLinearMap InnerProductSpace
open scoped ContDiff ENNReal RealInnerProductSpace

namespace ChaplyginBlowup.Acoustic

open Angle Ray DerivativeWeight

set_option maxHeartbeats 34000000 in
theorem exists_actualFirstProfileStage_with_cost_of_leadingWords :
    ∃ Cs : ℝ, 0 < Cs ∧
    ∀ {T w R A r θ H d C B : ℝ} {N : ℕ}
      (_ : 0 < T) (_ : 0 ≤ A) (_ : 1 ≤ r) (_ : 0 < θ) (_ : θ ≤ 1)
      (_ : 0 ≤ H) (_ : 0 < d) (_ : 0 ≤ C) (_ : 0 ≤ B)
      {K : Set Space} (_ : IsCompact K) {X Y v b : SpaceTime → Space} (c : SpaceTime → ℝ)
      {m₀ : Space} (_ : m₀ ≠ 0) (_ : ClosedSlabFlowRegularity T X v) (FlowCost : ℕ → ℝ)
      (_ : FlowCost 0 ≤ H)
      (a : SpaceTime → Space) (f : ℝ → ℝ) (_ : ContDiff ℝ ∞ f)
      (_ : Function.Periodic f (2*Real.pi)) (_ : averageOf (2*Real.pi) f = 0)
      (Cz K₂ K₀ : ℕ → ℝ) (amp : Icc (0:ℝ) T → ℝ)
      (φ : SpaceTime → ℝ) {Ntot : ℕ} (_ : 1 < Ntot),
    let A' := A+θ*(1+A)
    let I := Icc (0:ℝ) T
    let S := I ×ˢ (univ : Set Space)
    let Ω := S ×ˢ (univ : Set ℝ)
    let p := 2*Real.pi
    let Z (z : SpaceTime) : SoundState := (v z,c z)
    let κ (z : SpaceTime × ℝ) := f z.2 • a z.1
    let R' (z : SpaceTime × ℝ) :=
      profileAcousticPhaseProjection (b z.1) (closedProfileAcousticTransverseInput T Z κ z)
    let P (z : SpaceTime × ℝ) := longitudinalProfile p (c z.1) (b z.1) (fun β => R' (z.1,β)) z.2
    (∀ t, 0 < amp t) →
    ProfileTotalJetBound T (velocityJacobian X) N 0 A' r FlowCost →
    ProfileTotalJetBound T c N 0 A' r (fun _ => C) → ProfileTotalJetBound T b N 0 A' r (fun _ => B) →
    ContinuousOn Y S → ContDiffOn ℝ ∞ v S → ContDiffOn ℝ ∞ c S → ContDiffOn ℝ ∞ b S → ContDiffOn ℝ ∞ a S →
    (∀ t : I, ∀ x, X (t,Y (t,x)) = x) →
    (∀ t : I, ∀ y ∉ K, a (t,X (t,y)) = 0) →
    (∀ t : I, ∀ y ∈ K, b (t,X (t,y)) = transportedPhaseCovector X m₀ (t,y)) →
    (∀ t : I, ∀ y ∈ K, d ≤ |c (t,X (t,y))|) →
    (∀ j ≤ N, 0 ≤ Cz j ∧ 0 ≤ K₂ j ∧ 0 ≤ K₀ j) →
    (∀ (t : I) j, j ≤ N → ∀ m x, ‖orderedWordJet transverseLabelAngleAxis
      (profileSlabTimeSlice T (profileSoundFibre (Z ∘ Prod.fst)) j t) x m‖ ≤ Cz j*weight (m+j) A r) →
    (∀ (t : I) j, j ≤ N → ∀ m,
      let J := profileSlabTimeWordJet transverseLabelAngleAxis (amp t)⁻¹
        (fun z => κ ((z.1,z.2.1),z.2.2)) j t m
      MemLp J 2 (profileCylinderMeasure w R) ∧ lpNorm J 2 (profileCylinderMeasure w R) ≤ K₂ j*weight (m+j) A r ∧
      MemLp J ∞ (profileCylinderMeasure 0 R) ∧ lpNorm J ∞ (profileCylinderMeasure 0 R) ≤ K₀ j*weight (m+j) A r) →
    let Ω₀ := (Ioo (0:ℝ) T ×ˢ (univ : Set Space)) ×ˢ (univ : Set ℝ)
    let K₁ (z : SpaceTime × ℝ) : SoundState := (κ z,0)
    let Jo (U : SoundProfile) (t : I) (j m : ℕ) :=
      profileSlabTimeWordJet transverseLabelAngleAxis (amp t)⁻¹ (profileSoundFibre U) j t m
    ContDiffOn ℝ ∞ φ S → EqOn b (spatialGradient φ) (Ioo (0:ℝ) T ×ˢ univ) →
    (∀ z ∈ S, c z ≠ 0 ∧ b z ≠ 0) →
    (∀ z ∈ Ioo (0:ℝ) T ×ˢ univ, materialDerivative v φ z = 0 ∧ ⟪b z,a z⟫ = 0) →
    (∀ z ∈ Ioo (0:ℝ) T ×ˢ univ,
      materialDerivative v a z = Ray.amplitudeRhs (velocityJacobian v z) (b z) (a z)) →
    (∀ (t : I) y, Y (t,X (t,y)) = y) →
    let budget := closedLongitudinalStepArrayBudget Cs A r θ H d C B
      (closedFirstAcousticDriveWordCap N Cz K₂) (closedFirstAcousticDriveWordCap N Cz K₀) m₀
    ∃ (V : ℕ → SoundProfile) (ell σ : SpaceTime × ℝ → ℝ) (DP rP : ℝ),
      let radius := max r rP
      DP = budget.1 ∧ rP = budget.2 ∧ 0 ≤ DP ∧ 1 ≤ rP ∧ V 1 = K₁ ∧ V 2 = P ∧
      ContDiffOn ℝ ∞ ell Ω ∧ ContDiffOn ℝ ∞ σ Ω ∧ V 2 = (fun z => (ell z • b z.1,σ z)) ∧
      (∀ i ∈ Finset.Icc 1 2, ContDiffOn ℝ ∞ (V i) Ω ∧
        (∀ z ∈ S, Function.Periodic (fun β => V i (z,β)) p ∧ averageOf p (fun β => V i (z,β)) = 0) ∧
        (∀ (t : I) y, y ∉ K → ∀ β, V i ((t,X (t,y)),β) = 0)) ∧
      (∀ w ∈ Ω₀, profileAngleDerivative (V 1) w = (deriv f w.2 • a w.1,0)) ∧
      (∀ j < 2, EqOn (soundProfileCoefficient Ntot j Z φ V) 0 Ω₀) ∧
      ∀ (t : I) j, j ≤ N → ∀ m,
        let J₁ := Jo (V 1) t j m
        let J₂ := Jo (V 2) t j m
        MemLp J₁ 2 (profileCylinderMeasure w R) ∧ lpNorm J₁ 2 (profileCylinderMeasure w R) ≤
          (max (K₂ j) (K₀ j))*weight (m+j) A' radius ∧
        MemLp J₁ ∞ (profileCylinderMeasure 0 R) ∧ lpNorm J₁ ∞ (profileCylinderMeasure 0 R) ≤
          (max (K₂ j) (K₀ j))*weight (m+j) A' radius ∧
        MemLp J₂ 2 (profileCylinderMeasure w R) ∧ lpNorm J₂ 2 (profileCylinderMeasure w R) ≤ DP*weight (m+j) A' radius ∧
        MemLp J₂ ∞ (profileCylinderMeasure 0 R) ∧ lpNorm J₂ ∞ (profileCylinderMeasure 0 R) ≤ DP*weight (m+j) A' radius := by
  obtain ⟨Cs,hCs,hBuild⟩ := exists_closedFirstLongitudinal_arrays_with_cost_of_leadingWords
  refine ⟨Cs,hCs,?_⟩
  intro T w R A r θ H d C B N hT hA hr hθ hθ₁ hH hd hC hB K hK X Y v b c m₀ hm₀ hFlow FlowCost hFlowCost
    a f hf hPer hf₀ Cz K₂ K₀ amp φ Ntot hNtot A' I S Ω p Z κ R' P hamp hDX hCJ hBJ hY hv hc hb ha hInv hSupp hPhase hSpeed
    hCosts hZWords hκWords Ω₀ K₁ Jo hφ hGrad hNz hTrans hAmpRate hForward budget
  obtain ⟨DP,rP,hCost,hrCost,hDP,hrP,hP,hPSupp,hPang,_,hPWord⟩ := hBuild hT hA hr hθ hθ₁ hH hd hC hB hK c hm₀ hFlow FlowCost hFlowCost
    a f hf hPer hf₀ Cz K₂ K₀ amp hamp hDX hCJ hBJ hY hv hc hb ha hInv hSupp hPhase hSpeed hCosts hZWords hκWords
  have hp : 0 < p := by dsimp only [p]; positivity
  obtain ⟨V,hV₁,hV₂,hDθ,hCancel₀,hCancel₁⟩ := firstProfileCoefficients_zero_of_closedDrive
    hT hp hNtot v c φ b a f hf hPer hf₀ hv hc hφ hb ha hGrad hNz hTrans hAmpRate
  obtain ⟨hEll,hSig,hPpolar⟩ := longitudinalProfile_closedCoefficients (p := p) b c R' hb (fun z hz => (hNz z hz).2) hP
  have hκ : ContDiffOn ℝ ∞ κ Ω :=
    ((hf.comp contDiff_snd).contDiffOn).smul (ha.comp contDiff_fst.contDiffOn (fun _ h => h.1))
  have hK₁ : ContDiffOn ℝ ∞ K₁ Ω := hκ.prodMk contDiffOn_const
  have hKAng (z : SpaceTime) : Function.Periodic (fun β => K₁ (z,β)) p ∧ averageOf p (fun β => K₁ (z,β)) = 0 := by
    refine ⟨fun β => congrArg (fun u : ℝ => (u • a z, (0:ℝ))) (hPer β),?_⟩
    let L := (inl ℝ Space ℝ).comp ((ContinuousLinearMap.id ℝ ℝ).smulRight (a z))
    change averageOf p (fun β => L (f β)) = 0
    unfold averageOf
    rw [L.intervalIntegral_comp_comm (hf.continuous.intervalIntegrable _ _),← map_smul]
    change L (averageOf p f) = 0
    rw [hf₀,map_zero]
  refine ⟨V,_,_,DP,rP,hCost,hrCost,hDP,hrP,hV₁,hV₂,hEll,hSig,hV₂.trans hPpolar,?_,hDθ,?_,?_⟩
  · intro i hi
    have h : i=1 ∨ i=2 := by have := Finset.mem_Icc.mp hi; omega
    rcases h with rfl|rfl
    · rw [hV₁]
      refine ⟨hK₁,fun z _ => hKAng z,?_⟩
      intro t y hy β
      change (f β • a (t,X (t,y)),(0:ℝ)) = 0
      rw [hSupp t y hy,smul_zero]
      rfl
    · rw [hV₂]
      refine ⟨hP,hPang,?_⟩
      intro t y hy β
      exact hPSupp _ ⟨⟨t.property,mem_univ _⟩,mem_univ _⟩ (by rw [hForward t y]; exact hy)
  · intro j hj
    have h : j=0 ∨ j=1 := by omega
    rcases h with rfl|rfl
    · exact hCancel₀
    · exact hCancel₁
  · intro t j hj m
    obtain ⟨hκ₂,hbκ₂,hκ₀,hbκ₀⟩ := hκWords t j hj m
    obtain ⟨hK₂,hbK₂⟩ := memLp_soundVelocityProfileWord_le hT κ t j m (amp t)⁻¹ hκ hκ₂
    obtain ⟨hK₀,hbK₀⟩ := memLp_soundVelocityProfileWord_le hT κ t j m (amp t)⁻¹ hκ hκ₀
    obtain ⟨p₂,hp₂,p₀,hp₀⟩ := hPWord t j hj m
    have hAA' : A ≤ A' := le_add_of_nonneg_right (by positivity : 0 ≤ θ*(1+A))
    have hJ₁ := weight_le_of_parameters hAA' (zero_le_one.trans hr) (le_max_left r rP) (m+j)
    have hJ₂ := weight_le_of_parameters (le_refl A') (zero_le_one.trans hrP) (le_max_right r rP) (m+j)
    have hW : 0 ≤ weight (m+j) A' (max r rP) := by unfold weight; positivity
    have hK₂' := (mul_le_mul_of_nonneg_left hJ₁ (hCosts j hj).2.1).trans
      (mul_le_mul_of_nonneg_right (le_max_left (K₂ j) (K₀ j)) hW)
    have hK₀' := (mul_le_mul_of_nonneg_left hJ₁ (hCosts j hj).2.2).trans
      (mul_le_mul_of_nonneg_right (le_max_right (K₂ j) (K₀ j)) hW)
    simp only [hV₁,hV₂]
    exact ⟨hK₂,hbK₂.trans (hbκ₂.trans hK₂'),hK₀,hbK₀.trans (hbκ₀.trans hK₀'),p₂,
      hp₂.trans (mul_le_mul_of_nonneg_left hJ₂ hDP),p₀,hp₀.trans (mul_le_mul_of_nonneg_left hJ₂ hDP)⟩

set_option maxHeartbeats 34000000 in
theorem exists_actualFirstProfileStage_of_leadingWords :
    ∃ Cs : ℝ, 0 < Cs ∧
    ∀ {T w R A r θ H d C B : ℝ} {N : ℕ}
      (_ : 0 < T) (_ : 0 ≤ A) (_ : 1 ≤ r) (_ : 0 < θ) (_ : θ ≤ 1)
      (_ : 0 ≤ H) (_ : 0 < d) (_ : 0 ≤ C) (_ : 0 ≤ B)
      {K : Set Space} (_ : IsCompact K) {X Y v b : SpaceTime → Space} (c : SpaceTime → ℝ)
      {m₀ : Space} (_ : m₀ ≠ 0) (_ : ClosedSlabFlowRegularity T X v) (FlowCost : ℕ → ℝ)
      (_ : FlowCost 0 ≤ H)
      (a : SpaceTime → Space) (f : ℝ → ℝ) (_ : ContDiff ℝ ∞ f)
      (_ : Function.Periodic f (2*Real.pi)) (_ : averageOf (2*Real.pi) f = 0)
      (Cz K₂ K₀ : ℕ → ℝ) (amp : Icc (0:ℝ) T → ℝ)
      (φ : SpaceTime → ℝ) {Ntot : ℕ} (_ : 1 < Ntot),
    let A' := A+θ*(1+A)
    let I := Icc (0:ℝ) T
    let S := I ×ˢ (univ : Set Space)
    let Ω := S ×ˢ (univ : Set ℝ)
    let p := 2*Real.pi
    let Z (z : SpaceTime) : SoundState := (v z,c z)
    let κ (z : SpaceTime × ℝ) := f z.2 • a z.1
    let R' (z : SpaceTime × ℝ) :=
      profileAcousticPhaseProjection (b z.1) (closedProfileAcousticTransverseInput T Z κ z)
    let P (z : SpaceTime × ℝ) := longitudinalProfile p (c z.1) (b z.1) (fun β => R' (z.1,β)) z.2
    (∀ t, 0 < amp t) →
    ProfileTotalJetBound T (velocityJacobian X) N 0 A' r FlowCost →
    ProfileTotalJetBound T c N 0 A' r (fun _ => C) → ProfileTotalJetBound T b N 0 A' r (fun _ => B) →
    ContinuousOn Y S → ContDiffOn ℝ ∞ v S → ContDiffOn ℝ ∞ c S → ContDiffOn ℝ ∞ b S → ContDiffOn ℝ ∞ a S →
    (∀ t : I, ∀ x, X (t,Y (t,x)) = x) →
    (∀ t : I, ∀ y ∉ K, a (t,X (t,y)) = 0) →
    (∀ t : I, ∀ y ∈ K, b (t,X (t,y)) = transportedPhaseCovector X m₀ (t,y)) →
    (∀ t : I, ∀ y ∈ K, d ≤ |c (t,X (t,y))|) →
    (∀ j ≤ N, 0 ≤ Cz j ∧ 0 ≤ K₂ j ∧ 0 ≤ K₀ j) →
    (∀ (t : I) j, j ≤ N → ∀ m x, ‖orderedWordJet transverseLabelAngleAxis
      (profileSlabTimeSlice T (profileSoundFibre (Z ∘ Prod.fst)) j t) x m‖ ≤ Cz j*weight (m+j) A r) →
    (∀ (t : I) j, j ≤ N → ∀ m,
      let J := profileSlabTimeWordJet transverseLabelAngleAxis (amp t)⁻¹
        (fun z => κ ((z.1,z.2.1),z.2.2)) j t m
      MemLp J 2 (profileCylinderMeasure w R) ∧ lpNorm J 2 (profileCylinderMeasure w R) ≤ K₂ j*weight (m+j) A r ∧
      MemLp J ∞ (profileCylinderMeasure 0 R) ∧ lpNorm J ∞ (profileCylinderMeasure 0 R) ≤ K₀ j*weight (m+j) A r) →
    let Ω₀ := (Ioo (0:ℝ) T ×ˢ (univ : Set Space)) ×ˢ (univ : Set ℝ)
    let K₁ (z : SpaceTime × ℝ) : SoundState := (κ z,0)
    let Jo (U : SoundProfile) (t : I) (j m : ℕ) :=
      profileSlabTimeWordJet transverseLabelAngleAxis (amp t)⁻¹ (profileSoundFibre U) j t m
    ContDiffOn ℝ ∞ φ S → EqOn b (spatialGradient φ) (Ioo (0:ℝ) T ×ˢ univ) →
    (∀ z ∈ S, c z ≠ 0 ∧ b z ≠ 0) →
    (∀ z ∈ Ioo (0:ℝ) T ×ˢ univ, materialDerivative v φ z = 0 ∧ ⟪b z,a z⟫ = 0) →
    (∀ z ∈ Ioo (0:ℝ) T ×ˢ univ,
      materialDerivative v a z = Ray.amplitudeRhs (velocityJacobian v z) (b z) (a z)) →
    (∀ (t : I) y, Y (t,X (t,y)) = y) →
    ∃ (V : ℕ → SoundProfile) (ell σ : SpaceTime × ℝ → ℝ) (DP rP : ℝ),
      let radius := max r rP
      0 ≤ DP ∧ 1 ≤ rP ∧ V 1 = K₁ ∧ V 2 = P ∧
      ContDiffOn ℝ ∞ ell Ω ∧ ContDiffOn ℝ ∞ σ Ω ∧ V 2 = (fun z => (ell z • b z.1,σ z)) ∧
      (∀ i ∈ Finset.Icc 1 2, ContDiffOn ℝ ∞ (V i) Ω ∧
        (∀ z ∈ S, Function.Periodic (fun β => V i (z,β)) p ∧ averageOf p (fun β => V i (z,β)) = 0) ∧
        (∀ (t : I) y, y ∉ K → ∀ β, V i ((t,X (t,y)),β) = 0)) ∧
      (∀ w ∈ Ω₀, profileAngleDerivative (V 1) w = (deriv f w.2 • a w.1,0)) ∧
      (∀ j < 2, EqOn (soundProfileCoefficient Ntot j Z φ V) 0 Ω₀) ∧
      ∀ (t : I) j, j ≤ N → ∀ m,
        let J₁ := Jo (V 1) t j m
        let J₂ := Jo (V 2) t j m
        MemLp J₁ 2 (profileCylinderMeasure w R) ∧ lpNorm J₁ 2 (profileCylinderMeasure w R) ≤
          (max (K₂ j) (K₀ j))*weight (m+j) A' radius ∧
        MemLp J₁ ∞ (profileCylinderMeasure 0 R) ∧ lpNorm J₁ ∞ (profileCylinderMeasure 0 R) ≤
          (max (K₂ j) (K₀ j))*weight (m+j) A' radius ∧
        MemLp J₂ 2 (profileCylinderMeasure w R) ∧ lpNorm J₂ 2 (profileCylinderMeasure w R) ≤ DP*weight (m+j) A' radius ∧
        MemLp J₂ ∞ (profileCylinderMeasure 0 R) ∧ lpNorm J₂ ∞ (profileCylinderMeasure 0 R) ≤ DP*weight (m+j) A' radius := by
  obtain ⟨Cs,hCs,hBuild⟩ := exists_actualFirstProfileStage_with_cost_of_leadingWords
  refine ⟨Cs,hCs,?_⟩
  intro T w R A r θ H d C B N hT hA hr hθ hθ₁ hH hd hC hB K hK X Y v b c m₀ hm₀ hFlow FlowCost hFlowCost
    a f hf hPer hf₀ Cz K₂ K₀ amp φ Ntot hNtot A' I S Ω p Z κ R' P hamp hDX hCJ hBJ hY hv hc hb ha hInv hSupp hPhase hSpeed
    hCosts hZWords hκWords Ω₀ K₁ Jo hφ hGrad hNz hTrans hAmpRate hForward
  obtain ⟨V,ell,σ,DP,rP,_,_,hData⟩ :=
    hBuild hT hA hr hθ hθ₁ hH hd hC hB hK c hm₀ hFlow FlowCost hFlowCost
      a f hf hPer hf₀ Cz K₂ K₀ amp φ hNtot hamp hDX hCJ hBJ hY hv hc hb ha hInv hSupp hPhase hSpeed
      hCosts hZWords hκWords hφ hGrad hNz hTrans hAmpRate hForward
  exact ⟨V,ell,σ,DP,rP,hData⟩

end ChaplyginBlowup.Acoustic
