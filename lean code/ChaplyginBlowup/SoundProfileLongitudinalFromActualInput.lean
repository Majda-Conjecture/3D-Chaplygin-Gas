import ChaplyginBlowup.SoundProfileActualAcousticProjectionBudget
import ChaplyginBlowup.SoundProfileLongitudinalPhysicalArrayStep
import ChaplyginBlowup.SoundProfileCoefficientSubwordReadout

/-! The actual acoustic input of a recursion step gives the prescribed
next longitudinal wave. Absorb the slow/spatial derivative in the
input before reading its angular primitive, and keep the same
post-differentiation normalization and physical radius. -/

noncomputable section

open Set Function MeasureTheory ContinuousLinearMap InnerProductSpace
open scoped ContDiff ENNReal RealInnerProductSpace

namespace ChaplyginBlowup.Acoustic

open Angle Ray DerivativeWeight

/-- The two constants in the closed longitudinal estimate. The first
component is the prefactor and the second is the spatial radius. -/
def closedLongitudinalStepArrayBudget (Cs A r θ H d C B H₂ H₀ : ℝ)
    (m₀ : Space) : ℝ × ℝ :=
  let p := 2*Real.pi
  let E := r*Real.exp (Cs*(1+A)*2^16*(θ⁻¹)^15)
  let δ := (‖m₀‖/(1+H))^2
  let Q := 3*‖(lsmul ℝ ℝ : ℝ →L[ℝ] ℝ →L[ℝ] ℝ)‖*
    (3*‖(innerSL ℝ (E := Space) : Space →L[ℝ] Space →L[ℝ] ℝ)‖*B*B)
  let Dp := 3*‖(lsmul ℝ ℝ : ℝ →L[ℝ] Space →L[ℝ] Space)‖*δ⁻¹*B
  let Cproj := 3*(1+3*Dp*B)*‖soundFibreEquiv.symm.toContinuousLinearMap‖
  let s := max ((1+3*δ⁻¹*Q)*r) r
  let B₂ := Cproj*(H₂*E)
  let B₀ := Cproj*(H₀*E)
  let δ' := d*δ
  let Dslow := 3*‖(lsmul ℝ ℝ : ℝ →L[ℝ] Space →L[ℝ] Space)‖*(δ')⁻¹*B
  let r' := max ((1+3*(δ')⁻¹*(3*‖(lsmul ℝ ℝ : ℝ →L[ℝ] ℝ →L[ℝ] ℝ)‖*
    C*(3*‖(innerSL ℝ (E := Space) : Space →L[ℝ] Space →L[ℝ] ℝ)‖*B*B)))*r) s
  (‖soundFibreEquiv.toContinuousLinearMap‖*(3*max 1 (2*p)*Dslow*(max B₂ B₀)),4*r')

set_option maxHeartbeats 21500000 in
theorem exists_actualLongitudinalProfile_arrays_with_cost_of_closed_step :
    ∃ Cs : ℝ, 0 < Cs ∧
    ∀ {T a R A r θ H d C B H₂ H₀ : ℝ} {n N : ℕ} (hT : 0 < T) (hn : 1 ≤ n)
      (hA : 0 ≤ A) (hr : 1 ≤ r) (hθ : 0 < θ) (hθ₁ : θ ≤ 1)
      (hH : 0 ≤ H) (hd : 0 < d) (hC : 0 ≤ C) (hB : 0 ≤ B) (h₂ : 0 ≤ H₂) (h₀ : 0 ≤ H₀)
      {K : Set Space} (hK : IsCompact K) {X Y v b : SpaceTime → Space} (c : SpaceTime → ℝ)
      {m₀ : Space} (hm₀ : m₀ ≠ 0) (hFlow : ClosedSlabFlowRegularity T X v) (Tbound : ℕ → ℝ)
      (hTbound : Tbound 0 ≤ H)
      (M : ℕ → SpaceTime → SoundState) (U : ℕ → SoundProfile) (κ : SpaceTime × ℝ → Space)
      (R' : SoundProfile) (amp : Icc (0:ℝ) T → ℝ),
    let A' := A+θ*(1+A)
    let I := Icc (0:ℝ) T
    let S := I ×ˢ (univ : Set Space)
    let Ω := S ×ˢ (univ : Set ℝ)
    let p := 2*Real.pi
    let Z (z : SpaceTime) : SoundState := (v z,c z)
    let F := closedProfileAcousticInput T p n Z b M U κ
    let V (i : ℕ) (z : SpaceTime × ℝ) := M i z.1+U i z
    let G := closedProfileKnownForcing T n b (Function.update V n (U n))
    let read (z : SpaceTime × ℝ) := closedProfileSlowLinearization T Z (U n) z+
      (G z-averageOf p (fun β => G (z.1,β)))
    let P (z : SpaceTime × ℝ) := longitudinalProfile p (c z.1) (b z.1) (fun β => R' (z.1,β)) z.2
    (∀ t, 0 < amp t) →
    ProfileTotalJetBound T (velocityJacobian X) N 0 A' r Tbound →
    ProfileTotalJetBound T c N 0 A' r (fun _ => C) → ProfileTotalJetBound T b N 0 A' r (fun _ => B) →
    ContinuousOn Y S → ContDiffOn ℝ ∞ v S → ContDiffOn ℝ ∞ c S → ContDiffOn ℝ ∞ b S →
    ContDiffOn ℝ ∞ κ Ω → ContDiffOn ℝ ∞ F Ω →
    (∀ t : I, ∀ x, X (t,Y (t,x)) = x) →
    (∀ t : I, ∀ y ∈ K, b (t,X (t,y)) = transportedPhaseCovector X m₀ (t,y)) →
    (∀ t : I, ∀ y ∈ K, d ≤ |c (t,X (t,y))|) →
    (∀ i ∈ Finset.Icc 1 (n-1), ContDiffOn ℝ ∞ (M i) S ∧ ContDiffOn ℝ ∞ (U i) Ω) →
    (∀ i ∈ Finset.Icc 1 n, ∀ z ∈ S, Periodic (fun β => U i (z,β)) p) →
    (∀ z ∈ S, Periodic (fun β => κ (z,β)) p) →
    (∀ i ∈ Finset.Icc 1 n, ∀ z ∈ Ω, Y z.1 ∉ K → U i z = 0) →
    (∀ z ∈ Ω, Y z.1 ∉ K → κ z = 0) → (∀ z ∈ Ω, Y z.1 ∉ K → R' z = 0) →
    (∀ z ∈ S, Periodic (fun β => R' (z,β)) p ∧ averageOf p (fun β => R' (z,β)) = 0) →
    (∀ t : I, ∀ y ∈ K, ∀ β, let z : SpaceTime := (t,X (t,y))
      (R' (z,β)).fst = phaseLongitudinal (b z) (read (z,β)).fst+
        (2:ℝ) • phaseLongitudinal (b z) (velocityJacobian v z (κ (z,β))) ∧
      (R' (z,β)).snd = (read (z,β)).snd+
        (fderiv ℝ (fun x => c (t,x)) z.2 (κ (z,β))-c z*spatialDivergence (fun x => κ (x,β)) z)) →
    (∀ (t : I) k, k ≤ N → ∀ m,
      let J := profileSlabTimeWordJet transverseLabelAngleAxis (amp t)⁻¹ (profileSoundFibre F) k t m
      MemLp J 2 (profileCylinderMeasure a R) ∧ lpNorm J 2 (profileCylinderMeasure a R) ≤ H₂*weight (m+k+1) A r ∧
      MemLp J ∞ (profileCylinderMeasure 0 R) ∧ lpNorm J ∞ (profileCylinderMeasure 0 R) ≤ H₀*weight (m+k+1) A r) →
    let cost := closedLongitudinalStepArrayBudget Cs A r θ H d C B H₂ H₀ m₀
    ∃ D rP : ℝ, D = cost.1 ∧ rP = cost.2 ∧ 0 ≤ D ∧ 1 ≤ rP ∧ ContDiffOn ℝ ∞ P Ω ∧
      (∀ z ∈ Ω, Y z.1 ∉ K → P z = 0) ∧
      (∀ z ∈ S, Periodic (fun β => P (z,β)) p ∧ averageOf p (fun β => P (z,β)) = 0) ∧
      ∀ (t : I) k, k ≤ N → ∀ m,
        let J := profileSlabTimeWordJet transverseLabelAngleAxis (amp t)⁻¹ (profileSoundFibre P) k t m
        MemLp J 2 (profileCylinderMeasure a R) ∧ lpNorm J 2 (profileCylinderMeasure a R) ≤ D*weight (m+k) A' rP ∧
        MemLp J ∞ (profileCylinderMeasure 0 R) ∧ lpNorm J ∞ (profileCylinderMeasure 0 R) ≤ D*weight (m+k) A' rP := by
  obtain ⟨Cs,hCs,hShift⟩ := lemma_3_4
  refine ⟨Cs,hCs,?_⟩
  intro T a R A r θ H d C B H₂ H₀ n N hT hn hA hr hθ hθ₁ hH hd hC hB h₂ h₀ K hK X Y v b c m₀ hm₀ hFlow
    Tbound hTbound M U κ R' amp A' I S Ω p Z F V G read P hamp hDX hCJ hBJ hY hv hc hb hκ hF hInv hPhase
    hSpeed hEarlier hpU hpκ hoU hoκ hoR hRper hRead hInput cost
  let E := r*Real.exp (Cs*(1+A)*2^16*(θ⁻¹)^15)
  have hE : 0 ≤ E := by dsimp only [E]; have := zero_le_one.trans hr; positivity
  have hA' : 0 ≤ A' := by dsimp only [A']; positivity
  let δ := (‖m₀‖/(1+H))^2
  let Q := 3*‖(lsmul ℝ ℝ : ℝ →L[ℝ] ℝ →L[ℝ] ℝ)‖*
    (3*‖(innerSL ℝ (E := Space) : Space →L[ℝ] Space →L[ℝ] ℝ)‖*B*B)
  let Dp := 3*‖(lsmul ℝ ℝ : ℝ →L[ℝ] Space →L[ℝ] Space)‖*δ⁻¹*B
  let Cproj := 3*(1+3*Dp*B)*‖soundFibreEquiv.symm.toContinuousLinearMap‖
  let s := max ((1+3*δ⁻¹*Q)*r) r
  let B₂ := Cproj*(H₂*E)
  let B₀ := Cproj*(H₀*E)
  have hr₀ : 0 ≤ r := zero_le_one.trans hr
  have hCproj : 0 ≤ Cproj := by dsimp only [Cproj,Dp,δ]; positivity
  have hB₂ : 0 ≤ B₂ := by dsimp only [B₂]; positivity
  let δ' := d*δ
  let Dslow := 3*‖(lsmul ℝ ℝ : ℝ →L[ℝ] Space →L[ℝ] Space)‖*(δ')⁻¹*B
  let r' := max ((1+3*(δ')⁻¹*(3*‖(lsmul ℝ ℝ : ℝ →L[ℝ] ℝ →L[ℝ] ℝ)‖*
    C*(3*‖(innerSL ℝ (E := Space) : Space →L[ℝ] Space →L[ℝ] ℝ)‖*B*B)))*r) s
  let D := ‖soundFibreEquiv.toContinuousLinearMap‖*(3*max 1 (2*p)*Dslow*(max B₂ B₀))
  have hD : 0 ≤ D := by
    have hMax : 0 ≤ max B₂ B₀ := hB₂.trans (le_max_left _ _)
    dsimp only [D,Dslow,δ',δ,p]
    positivity
  have hr' : 1 ≤ 4*r' := by
    have h : r ≤ r' := (le_max_right _ _ : r ≤ s).trans (le_max_right _ _)
    linarith only [hr,h]
  have hp (t : I) (k : ℕ) (hk : k ≤ N) (m : ℕ) :
      let J := profileSlabTimeWordJet transverseLabelAngleAxis (amp t)⁻¹ (profileSoundFibre P) k t m
      ContDiffOn ℝ ∞ P Ω ∧ (∀ z ∈ Ω, Y z.1 ∉ K → P z = 0) ∧
      (∀ z ∈ S, Periodic (fun β => P (z,β)) p ∧ averageOf p (fun β => P (z,β)) = 0) ∧
      MemLp J 2 (profileCylinderMeasure a R) ∧ lpNorm J 2 (profileCylinderMeasure a R) ≤ D*weight (m+k) A' (4*r') ∧
      MemLp J ∞ (profileCylinderMeasure 0 R) ∧ lpNorm J ∞ (profileCylinderMeasure 0 R) ≤ D*weight (m+k) A' (4*r') := by
    have hPay (l : ℕ) : weight (l+1) A r ≤ E*weight l A' r := by
      have h := (hShift l 1 A 0 r θ hA le_rfl hr hθ hθ₁).1
      simpa only [E,A',zero_mul,Real.exp_zero,one_mul,add_zero,pow_one,Nat.cast_one,one_add_one_eq_two] using h
    have hBudget (i : ℕ) (hi : i ≤ k) (l : ℕ) :
        let J := profileSlabTimeWordJet transverseLabelAngleAxis (amp t)⁻¹ (profileSoundFibre F) i t l
        MemLp J 2 (profileCylinderMeasure a R) ∧ lpNorm J 2 (profileCylinderMeasure a R) ≤ (H₂*E)*weight (l+i) A' r ∧
        MemLp J ∞ (profileCylinderMeasure 0 R) ∧ lpNorm J ∞ (profileCylinderMeasure 0 R) ≤ (H₀*E)*weight (l+i) A' r := by
      have h := hInput t i (hi.trans hk) l
      refine ⟨h.1,h.2.1.trans ?_,h.2.2.1,h.2.2.2.trans ?_⟩
      · simpa only [mul_assoc] using mul_le_mul_of_nonneg_left (hPay (l+i)) h₂
      · simpa only [mul_assoc] using mul_le_mul_of_nonneg_left (hPay (l+i)) h₀
    have hInput₂ : 0 ≤ H₂*E := mul_nonneg h₂ hE
    have hInput₀ : 0 ≤ H₀*E := mul_nonneg h₀ hE
    have h := actualLongitudinalProfile_closed_arrays_of_remainder (a := a) (R := R) (s := s)
      (B₀ := B₀) (v := v) (b := b) (N := N) hT hA' hr ((zero_le_one.trans hr).trans (le_max_right _ _))
      hH hd hC hB (hamp t) hB₂ hK c hm₀ hFlow Tbound hTbound hDX R' t k m
      hY hb hc hInv hPhase hSpeed (by
        have hR := closedProfileAcousticRemainder_flow_coordinateWord_bounds (a := a) (R := R)
          hT hn hA' hr₀ hr₀ hH hB (hamp t) hInput₂ hInput₀ hK.isClosed c hm₀ hFlow Tbound hTbound hDX M U κ R'
          t 0 k 0 Fin.elim0 hY hb hv hc hκ hF hPhase hInv hEarlier hpU hpκ hoU hoκ hoR
          (fun t ht => hRead ⟨t,ht⟩)
          (fun x _ u hu => closedProfile_coefficient_subword_of_totalJetBound hT hr₀ hk b
            (fun _ => B) (fun _ _ => le_rfl) t x Fin.elim0 hb hBJ u hu)
          (fun k' hk' m' _ => by simpa only [Nat.add_zero] using hBudget k' hk' m')
        exact hR.1)
      hoR hRper (by
        intro h j l _
        have hWordsC (x : Space) := closedProfile_coefficient_subword_of_totalJetBound hT hr₀ hk c
          (fun _ => C) (fun _ _ => le_rfl) t x l hc hCJ
        have hWordsB (x : Space) := closedProfile_coefficient_subword_of_totalJetBound hT hr₀ hk b
          (fun _ => B) (fun _ _ => le_rfl) t x l hb hBJ
        have hR := closedProfileAcousticRemainder_flow_coordinateWord_bounds (a := a) (R := R)
          hT hn hA' hr₀ hr₀ hH hB (hamp t) hInput₂ hInput₀ hK.isClosed c hm₀ hFlow Tbound hTbound hDX
          M U κ R' t h k (j-1) l hY hb hv hc hκ hF hPhase hInv hEarlier hpU hpκ hoU hoκ hoR
          (fun t ht => hRead ⟨t,ht⟩)
          (fun x _ u hu => hWordsB x u hu) (fun i hi l' _ => by
            simpa only [show l'+(j-1)+i = l'+i+(j-1) by omega] using hBudget i hi (l'+(j-1)))
        exact ⟨fun x _ u hu => ⟨hWordsC x u hu,hWordsB x u hu⟩, hR.2.2⟩)
    exact ⟨h.1,h.2.1,h.2.2.1,h.2.2.2.2.2⟩
  have hBase := hp ⟨0,le_rfl,hT.le⟩ 0 (Nat.zero_le N) 0
  exact ⟨D,4*r',rfl,rfl,hD,hr',hBase.1,hBase.2.1,hBase.2.2.1,fun t k hk m => (hp t k hk m).2.2.2⟩

set_option maxHeartbeats 21500000 in
theorem exists_actualLongitudinalProfile_arrays_of_closed_step :
    ∃ Cs : ℝ, 0 < Cs ∧
    ∀ {T a R A r θ H d C B H₂ H₀ : ℝ} {n N : ℕ} (hT : 0 < T) (hn : 1 ≤ n)
      (hA : 0 ≤ A) (hr : 1 ≤ r) (hθ : 0 < θ) (hθ₁ : θ ≤ 1)
      (hH : 0 ≤ H) (hd : 0 < d) (hC : 0 ≤ C) (hB : 0 ≤ B) (h₂ : 0 ≤ H₂) (h₀ : 0 ≤ H₀)
      {K : Set Space} (hK : IsCompact K) {X Y v b : SpaceTime → Space} (c : SpaceTime → ℝ)
      {m₀ : Space} (hm₀ : m₀ ≠ 0) (hFlow : ClosedSlabFlowRegularity T X v) (Tbound : ℕ → ℝ)
      (hTbound : Tbound 0 ≤ H)
      (M : ℕ → SpaceTime → SoundState) (U : ℕ → SoundProfile) (κ : SpaceTime × ℝ → Space)
      (R' : SoundProfile) (amp : Icc (0:ℝ) T → ℝ),
    let A' := A+θ*(1+A)
    let I := Icc (0:ℝ) T
    let S := I ×ˢ (univ : Set Space)
    let Ω := S ×ˢ (univ : Set ℝ)
    let p := 2*Real.pi
    let Z (z : SpaceTime) : SoundState := (v z,c z)
    let F := closedProfileAcousticInput T p n Z b M U κ
    let V (i : ℕ) (z : SpaceTime × ℝ) := M i z.1+U i z
    let G := closedProfileKnownForcing T n b (Function.update V n (U n))
    let read (z : SpaceTime × ℝ) := closedProfileSlowLinearization T Z (U n) z+
      (G z-averageOf p (fun β => G (z.1,β)))
    let P (z : SpaceTime × ℝ) := longitudinalProfile p (c z.1) (b z.1) (fun β => R' (z.1,β)) z.2
    (∀ t, 0 < amp t) →
    ProfileTotalJetBound T (velocityJacobian X) N 0 A' r Tbound →
    ProfileTotalJetBound T c N 0 A' r (fun _ => C) → ProfileTotalJetBound T b N 0 A' r (fun _ => B) →
    ContinuousOn Y S → ContDiffOn ℝ ∞ v S → ContDiffOn ℝ ∞ c S → ContDiffOn ℝ ∞ b S →
    ContDiffOn ℝ ∞ κ Ω → ContDiffOn ℝ ∞ F Ω →
    (∀ t : I, ∀ x, X (t,Y (t,x)) = x) →
    (∀ t : I, ∀ y ∈ K, b (t,X (t,y)) = transportedPhaseCovector X m₀ (t,y)) →
    (∀ t : I, ∀ y ∈ K, d ≤ |c (t,X (t,y))|) →
    (∀ i ∈ Finset.Icc 1 (n-1), ContDiffOn ℝ ∞ (M i) S ∧ ContDiffOn ℝ ∞ (U i) Ω) →
    (∀ i ∈ Finset.Icc 1 n, ∀ z ∈ S, Periodic (fun β => U i (z,β)) p) →
    (∀ z ∈ S, Periodic (fun β => κ (z,β)) p) →
    (∀ i ∈ Finset.Icc 1 n, ∀ z ∈ Ω, Y z.1 ∉ K → U i z = 0) →
    (∀ z ∈ Ω, Y z.1 ∉ K → κ z = 0) → (∀ z ∈ Ω, Y z.1 ∉ K → R' z = 0) →
    (∀ z ∈ S, Periodic (fun β => R' (z,β)) p ∧ averageOf p (fun β => R' (z,β)) = 0) →
    (∀ t : I, ∀ y ∈ K, ∀ β, let z : SpaceTime := (t,X (t,y))
      (R' (z,β)).fst = phaseLongitudinal (b z) (read (z,β)).fst+
        (2:ℝ) • phaseLongitudinal (b z) (velocityJacobian v z (κ (z,β))) ∧
      (R' (z,β)).snd = (read (z,β)).snd+
        (fderiv ℝ (fun x => c (t,x)) z.2 (κ (z,β))-c z*spatialDivergence (fun x => κ (x,β)) z)) →
    (∀ (t : I) k, k ≤ N → ∀ m,
      let J := profileSlabTimeWordJet transverseLabelAngleAxis (amp t)⁻¹ (profileSoundFibre F) k t m
      MemLp J 2 (profileCylinderMeasure a R) ∧ lpNorm J 2 (profileCylinderMeasure a R) ≤ H₂*weight (m+k+1) A r ∧
      MemLp J ∞ (profileCylinderMeasure 0 R) ∧ lpNorm J ∞ (profileCylinderMeasure 0 R) ≤ H₀*weight (m+k+1) A r) →
    ∃ D rP : ℝ, 0 ≤ D ∧ 1 ≤ rP ∧ ContDiffOn ℝ ∞ P Ω ∧
      (∀ z ∈ Ω, Y z.1 ∉ K → P z = 0) ∧
      (∀ z ∈ S, Periodic (fun β => P (z,β)) p ∧ averageOf p (fun β => P (z,β)) = 0) ∧
      ∀ (t : I) k, k ≤ N → ∀ m,
        let J := profileSlabTimeWordJet transverseLabelAngleAxis (amp t)⁻¹ (profileSoundFibre P) k t m
        MemLp J 2 (profileCylinderMeasure a R) ∧ lpNorm J 2 (profileCylinderMeasure a R) ≤ D*weight (m+k) A' rP ∧
        MemLp J ∞ (profileCylinderMeasure 0 R) ∧ lpNorm J ∞ (profileCylinderMeasure 0 R) ≤ D*weight (m+k) A' rP := by
  have result := exists_actualLongitudinalProfile_arrays_with_cost_of_closed_step
  rcases result with ⟨Cs,hCs,solve⟩
  refine ⟨Cs,hCs,?_⟩
  intro T a R A r θ H d C B H₂ H₀ n N hT hn hA hr hθ hθ₁ hH hd hC hB h₂ h₀ K hK X Y v b c m₀ hm₀ hFlow
    Tbound hTbound M U κ R' amp A' I S Ω p Z F V G read P hamp hDX hCJ hBJ hY hv hc hb hκ hF hInv hPhase
    hSpeed hEarlier hpU hpκ hoU hoκ hoR hRper hRead hInput
  have out := solve (a := a) (R := R) (N := N) hT hn hA hr hθ hθ₁ hH hd hC hB h₂ h₀ hK c hm₀ hFlow
    Tbound hTbound M U κ R' amp hamp hDX hCJ hBJ hY hv hc hb hκ hF hInv hPhase
    hSpeed hEarlier hpU hpκ hoU hoκ hoR hRper hRead hInput
  rcases out with ⟨D,rP,_,_,hData⟩
  exact ⟨D,rP,hData⟩

end ChaplyginBlowup.Acoustic
