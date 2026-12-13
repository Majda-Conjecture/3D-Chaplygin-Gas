import ChaplyginBlowup.SoundProfileFirstAcousticSupport
import ChaplyginBlowup.SoundProfileLongitudinalFromActualInput

/-! The actual second profile has closed mixed estimates using the
same time grades of the leading amplitude. The retained extra
derivative before the angular inverse is purely spatial. -/

noncomputable section

open Set MeasureTheory ContinuousLinearMap
open scoped ContDiff ENNReal

namespace ChaplyginBlowup.Acoustic

open Angle Ray DerivativeWeight

/-- The accumulation of the first actual acoustic input over its finite
time grades. The fixed spatial shift is paid in the longitudinal step. -/
def closedFirstAcousticDriveWordCap (N : ℕ) (Cz H : ℕ → ℝ) : ℝ :=
  ∑ j ∈ Finset.range (N+1), 54*∑ i ∈ Finset.range (j+1), Cz i*H (j-i)

set_option maxHeartbeats 18000000 in
theorem exists_closedFirstLongitudinal_arrays_with_cost_of_leadingWords :
    ∃ Cs : ℝ, 0 < Cs ∧
    ∀ {T w R A r θ H d C B : ℝ} {N : ℕ}
      (hT : 0 < T) (hA : 0 ≤ A) (hr : 1 ≤ r) (hθ : 0 < θ) (hθ₁ : θ ≤ 1)
      (hH : 0 ≤ H) (hd : 0 < d) (hC : 0 ≤ C) (hB : 0 ≤ B)
      {K : Set Space} (hK : IsCompact K) {X Y v b : SpaceTime → Space} (c : SpaceTime → ℝ)
      {m₀ : Space} (hm₀ : m₀ ≠ 0) (hFlow : ClosedSlabFlowRegularity T X v) (FlowCost : ℕ → ℝ)
      (hFlowCost : FlowCost 0 ≤ H)
      (a : SpaceTime → Space) (f : ℝ → ℝ) (hf : ContDiff ℝ ∞ f)
      (hPer : Function.Periodic f (2*Real.pi)) (hf₀ : averageOf (2*Real.pi) f = 0)
      (Cz K₂ K₀ : ℕ → ℝ) (amp : Icc (0:ℝ) T → ℝ),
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
    let cost := closedLongitudinalStepArrayBudget Cs A r θ H d C B
      (closedFirstAcousticDriveWordCap N Cz K₂) (closedFirstAcousticDriveWordCap N Cz K₀) m₀
    ∃ D rP : ℝ, D = cost.1 ∧ rP = cost.2 ∧ 0 ≤ D ∧ 1 ≤ rP ∧ ContDiffOn ℝ ∞ P Ω ∧
      (∀ z ∈ Ω, Y z.1 ∉ K → P z = 0) ∧
      (∀ z ∈ S, Function.Periodic (fun β => P (z,β)) p ∧ averageOf p (fun β => P (z,β)) = 0) ∧
      (∀ z ∈ S, ∀ β, P (z,β) = -(normalizedPrimitive p f β) •
        phaseAcousticInverse (c z) (b z) (closedFirstAcousticDrive v c b a z)) ∧
      ∀ (t : I) j, j ≤ N → ∀ m,
        let J := profileSlabTimeWordJet transverseLabelAngleAxis (amp t)⁻¹ (profileSoundFibre P) j t m
        MemLp J 2 (profileCylinderMeasure w R) ∧ lpNorm J 2 (profileCylinderMeasure w R) ≤ D*weight (m+j) A' rP ∧
        MemLp J ∞ (profileCylinderMeasure 0 R) ∧ lpNorm J ∞ (profileCylinderMeasure 0 R) ≤ D*weight (m+j) A' rP := by
  have quantitative := exists_actualLongitudinalProfile_arrays_with_cost_of_closed_step
  rcases quantitative with ⟨Cs,hCs,hLong⟩
  refine ⟨Cs,hCs,?_⟩
  intro T w R A r θ H d C B N hT hA hr hθ hθ₁ hH hd hC hB K hK X Y v b c m₀ hm₀ hFlow FlowCost hFlowCost
    a f hf hPer hf₀ Cz K₂ K₀ amp A' I S Ω p Z κ R' P hamp hDX hCJ hBJ hY hv hc hb ha hInv hSupp hPhase hSpeed
    hCosts hZWords hκWords bounds
  let M : ℕ → SpaceTime → SoundState := fun _ => 0
  let U : ℕ → SoundProfile := fun _ => 0
  let F := closedProfileAcousticTransverseInput T Z κ
  let cost (K : ℕ → ℝ) (j : ℕ) := 54*∑ i ∈ Finset.range (j+1), Cz i*K (j-i)
  let cap (K : ℕ → ℝ) := closedFirstAcousticDriveWordCap N Cz K
  have hr₀ : 0 ≤ r := zero_le_one.trans hr
  have hκ : ContDiffOn ℝ ∞ κ Ω :=
    ((hf.comp contDiff_snd).contDiffOn).smul (ha.comp contDiff_fst.contDiffOn (fun _ h => h.1))
  have hZero (z : SpaceTime × ℝ) (hz : z ∈ Ω) (h : Y z.1 ∉ K) : κ z = 0 := by
    rcases z with ⟨⟨s,x⟩,β⟩
    let t : I := ⟨s,hz.1.1⟩
    have he := hSupp t (Y (s,x)) h
    rw [hInv t x] at he
    change f β • a (s,x) = 0
    rw [he,smul_zero]
  have hκPer (z : SpaceTime) (_ : z ∈ S) : Function.Periodic (fun β => κ (z,β)) p :=
    fun β => congrArg (· • a z) (hPer β)
  obtain ⟨hOff,hMean⟩ := closedFirstAcousticProjection_support_and_mean hK.isClosed X Y v c b a f hf hPer hf₀
    hY hv hc ha hInv hSupp
  have hCost {H : ℕ → ℝ} (hH : ∀ l ≤ N, 0 ≤ H l) {j : ℕ} (hj : j ≤ N) : 0 ≤ cost H j := by
    apply mul_nonneg (by norm_num)
    apply Finset.sum_nonneg
    intro i hi
    have hi' := Nat.le_of_lt_succ (Finset.mem_range.mp hi)
    exact mul_nonneg (hCosts i (hi'.trans hj)).1 (hH (j-i) ((Nat.sub_le _ _).trans hj))
  have hK₂ (j : ℕ) (hj : j ≤ N) := (hCosts j hj).2.1
  have hK₀ (j : ℕ) (hj : j ≤ N) := (hCosts j hj).2.2
  have hCap {H : ℕ → ℝ} (hH : ∀ l ≤ N, 0 ≤ H l) : 0 ≤ cap H :=
    Finset.sum_nonneg fun _ hj => hCost hH (Nat.le_of_lt_succ (Finset.mem_range.mp hj))
  have hArray {μ : Measure (Space × ℝ)} {p' : ℝ≥0∞} (hp' : 1 ≤ p') {H : ℕ → ℝ}
      (hH : ∀ j ≤ N, 0 ≤ H j)
      (hκ' : ∀ (t : I) (j : ℕ), j ≤ N → ∀ (m : ℕ),
        let J := profileSlabTimeWordJet transverseLabelAngleAxis (amp t)⁻¹
          (fun z : ℝ × (Space × ℝ) => κ ((z.1,z.2.1),z.2.2)) j t m
        MemLp J p' μ ∧ lpNorm J p' μ ≤ H j*weight (m+j) A r) (t : I) (j : ℕ) (hj : j ≤ N) (m : ℕ) :
      let J := profileSlabTimeWordJet transverseLabelAngleAxis (amp t)⁻¹ (profileSoundFibre F) j t m
      ContDiffOn ℝ ∞ (profileSoundFibre F) (I ×ˢ (univ : Set (Space × ℝ))) ∧
      MemLp J p' μ ∧ lpNorm J p' μ ≤ cap H*weight (m+j+1) A r := by
    have h := closedProfileAcousticTransverseInput_mixedWord_le_totalWeight hT hp' Z κ t m j 0 (amp t)⁻¹ hA hr₀ Cz H
      (hv.prodMk hc) hκ (fun i hi => (hCosts i (hi.trans hj)).1) (fun i hi => hH i (hi.trans hj))
      (fun i hi l _ x => hZWords t i (hi.trans hj) l x)
      (fun i hi l _ => by simpa only [Nat.add_zero] using hκ' t i (hi.trans hj) l)
    have hSmall : cost H j ≤ cap H :=
      Finset.single_le_sum (f := cost H) (fun _ hi => hCost hH (Nat.le_of_lt_succ (Finset.mem_range.mp hi)))
        (Finset.mem_range.mpr (Nat.lt_succ_of_le hj))
    exact ⟨h.1,h.2.1,(by simpa only [Nat.add_zero] using h.2.2 :
      lpNorm (profileSlabTimeWordJet transverseLabelAngleAxis (amp t)⁻¹ (profileSoundFibre F) j t m) p' μ ≤
        cost H j*weight (m+j+1) A r).trans (mul_le_mul_of_nonneg_right hSmall (by unfold weight; positivity))⟩
  have h2 := hArray (μ := profileCylinderMeasure w R) (by norm_num : (1:ℝ≥0∞) ≤ 2) hK₂
    (fun t j hj m => ⟨(hκWords t j hj m).1,(hκWords t j hj m).2.1⟩)
  have h0 := hArray (μ := profileCylinderMeasure 0 R) (le_top : (1:ℝ≥0∞) ≤ ⊤) hK₀
    (fun t j hj m => (hκWords t j hj m).2.2)
  have hF : ContDiffOn ℝ ∞ F Ω := by
    let t₀ : I := ⟨0,le_rfl,hT.le⟩
    let L (z : SpaceTime × ℝ) : ℝ × (Space × ℝ) := (z.1.1,(z.1.2,z.2))
    have hL : ContDiff ℝ ∞ L := (contDiff_fst.comp contDiff_fst).prodMk
      ((contDiff_snd.comp contDiff_fst).prodMk contDiff_snd)
    exact soundFibreEquiv.symm.contDiff.comp_contDiffOn
      ((h2 t₀ 0 (Nat.zero_le _) 0).1.comp hL.contDiffOn (fun _ h => ⟨h.1.1,mem_univ _⟩))
  have hFRead : closedProfileAcousticInput T p 1 Z b M U κ = F :=
    closedProfileAcousticInput_first_eq_transverse T p Z b M κ
  have hEarlier : ∀ i ∈ Finset.Icc 1 (1-1), ContDiffOn ℝ ∞ (M i) S ∧ ContDiffOn ℝ ∞ (U i) Ω :=
    fun _ _ => ⟨contDiffOn_const,contDiffOn_const⟩
  have out := hLong (a := w) (R := R) (H₂ := cap K₂) (H₀ := cap K₀) hT (n := 1) le_rfl hA hr hθ hθ₁ hH hd hC hB
      (hCap hK₂) (hCap hK₀) hK c hm₀ hFlow FlowCost hFlowCost M U κ R' amp hamp hDX hCJ hBJ hY hv hc hb hκ
      (hFRead.symm ▸ hF) hInv hPhase hSpeed hEarlier (fun _ _ _ _ _ => rfl) hκPer
      (fun _ _ _ _ _ => rfl) hZero hOff hMean
      (by
        intro t y hy β
        have h := closedProfileAcousticTransverseInput_eq_closedSlice v c κ hv hc hκ t (X (t,y)) β
        dsimp only
        simp only [U,closedProfileKnownForcing_first_zero,closedProfileSlowLinearization_zero,Pi.zero_apply,
          averageOf,intervalIntegral.integral_zero,smul_zero,sub_zero,zero_add]
        change (phaseLongitudinal (b (t,X (t,y))) (F ((t,X (t,y)),β)).fst = _) ∧ (F ((t,X (t,y)),β)).snd = _
        rw [show F ((t,X (t,y)),β) = _ from h,map_smul]
        constructor
        · rw [show (0:SoundState).fst = 0 from rfl,map_zero,zero_add]
        · exact (zero_add _).symm)
      (by
        intro t j hj m
        rw [hFRead]
        exact ⟨(h2 t j hj m).2.1,(h2 t j hj m).2.2,(h0 t j hj m).2.1,(h0 t j hj m).2.2⟩)
  rcases out with ⟨D,rP,hDc,hrc,hD,hrP,hP,hPSupp,hPMean,hPWords⟩
  exact ⟨D,rP,hDc,hrc,hD,hrP,hP,hPSupp,hPMean,
    closedFirstLongitudinalProfile_eq_angularPrimitive v c b a f hf hv hc ha,hPWords⟩

set_option maxHeartbeats 18000000 in
theorem exists_closedFirstLongitudinal_arrays_of_leadingWords :
    ∃ Cs : ℝ, 0 < Cs ∧
    ∀ {T w R A r θ H d C B : ℝ} {N : ℕ}
      (hT : 0 < T) (hA : 0 ≤ A) (hr : 1 ≤ r) (hθ : 0 < θ) (hθ₁ : θ ≤ 1)
      (hH : 0 ≤ H) (hd : 0 < d) (hC : 0 ≤ C) (hB : 0 ≤ B)
      {K : Set Space} (hK : IsCompact K) {X Y v b : SpaceTime → Space} (c : SpaceTime → ℝ)
      {m₀ : Space} (hm₀ : m₀ ≠ 0) (hFlow : ClosedSlabFlowRegularity T X v) (FlowCost : ℕ → ℝ)
      (hFlowCost : FlowCost 0 ≤ H)
      (a : SpaceTime → Space) (f : ℝ → ℝ) (hf : ContDiff ℝ ∞ f)
      (hPer : Function.Periodic f (2*Real.pi)) (hf₀ : averageOf (2*Real.pi) f = 0)
      (Cz K₂ K₀ : ℕ → ℝ) (amp : Icc (0:ℝ) T → ℝ),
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
    ∃ D rP : ℝ, 0 ≤ D ∧ 1 ≤ rP ∧ ContDiffOn ℝ ∞ P Ω ∧
      (∀ z ∈ Ω, Y z.1 ∉ K → P z = 0) ∧
      (∀ z ∈ S, Function.Periodic (fun β => P (z,β)) p ∧ averageOf p (fun β => P (z,β)) = 0) ∧
      (∀ z ∈ S, ∀ β, P (z,β) = -(normalizedPrimitive p f β) •
        phaseAcousticInverse (c z) (b z) (closedFirstAcousticDrive v c b a z)) ∧
      ∀ (t : I) j, j ≤ N → ∀ m,
        let J := profileSlabTimeWordJet transverseLabelAngleAxis (amp t)⁻¹ (profileSoundFibre P) j t m
        MemLp J 2 (profileCylinderMeasure w R) ∧ lpNorm J 2 (profileCylinderMeasure w R) ≤ D*weight (m+j) A' rP ∧
        MemLp J ∞ (profileCylinderMeasure 0 R) ∧ lpNorm J ∞ (profileCylinderMeasure 0 R) ≤ D*weight (m+j) A' rP := by
  have result := exists_closedFirstLongitudinal_arrays_with_cost_of_leadingWords
  rcases result with ⟨Cs,hCs,solve⟩
  refine ⟨Cs,hCs,?_⟩
  intro T w R A r θ H d C B N hT hA hr hθ hθ₁ hH hd hC hB K hK X Y v b c m₀ hm₀ hFlow FlowCost hFlowCost
    a f hf hPer hf₀ Cz K₂ K₀ amp A' I S Ω p Z κ R' P hamp hDX hCJ hBJ hY hv hc hb ha hInv hSupp hPhase hSpeed
    hCosts hZWords hκWords
  have out := solve (w := w) (R := R) (N := N) hT hA hr hθ hθ₁ hH hd hC hB hK c hm₀ hFlow FlowCost
    hFlowCost a f hf hPer hf₀ Cz K₂ K₀ amp hamp hDX hCJ hBJ hY hv hc hb ha hInv hSupp hPhase hSpeed
    hCosts hZWords hκWords
  rcases out with ⟨D,rP,_,_,hData⟩
  exact ⟨D,rP,hData⟩

end ChaplyginBlowup.Acoustic
