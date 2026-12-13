import ChaplyginBlowup.SoundLinearizedJetReflection
import ChaplyginBlowup.SoundProfileMean
import ChaplyginBlowup.ProfileAngularPrimitive
import Mathlib.MeasureTheory.Integral.IntervalIntegral.Periodic

/-!
The angular recurrence uses the reflection of the physical state together
with reversal of the phase variable. The first-jet argument follows
Alpöge--Buckmaster, EulerBlowup/S4/Iteration.lean at d0124689230b58b4f86e7b90ac59de06404b3b6b.
The recurrence order follows OpenAI, Euler/PacketJoinedSourceProfiles.lean
at f9e8bc5b38b6e212696e8a30e3e91517af887bbd.
-/

noncomputable section

open Set Filter Finset ContinuousLinearMap InnerProductSpace
open scoped ContDiff Topology RealInnerProductSpace

namespace ChaplyginBlowup.Acoustic

open Angle

def soundProfileInputReflect : SpaceTime × ℝ →L[ℝ] SpaceTime × ℝ :=
  (soundSpaceReflect.comp (fst ℝ SpaceTime ℝ)).prod (-snd ℝ SpaceTime ℝ)

@[simp] theorem soundProfileInputReflect_apply (w : SpaceTime × ℝ) :
    soundProfileInputReflect w = (soundSpaceReflect w.1,-w.2) := rfl

set_option maxHeartbeats 7000000 in
theorem soundProfileJets_reflect {O : Set SpaceTime} (hO : IsOpen O)
    (hR : MapsTo soundSpaceReflect O O) {V : SoundProfile}
    (hV : DifferentiableOn ℝ V (O ×ˢ (univ : Set ℝ)))
    (hParity : ∀ w ∈ O ×ˢ (univ : Set ℝ), V (soundProfileInputReflect w) = soundStateReflect (V w))
    {w : SpaceTime × ℝ} (hw : w ∈ O ×ˢ (univ : Set ℝ)) :
    profileSlowJet V (soundProfileInputReflect w) = soundJetReflect (profileSlowJet V w) ∧
      profileAngleDerivative V (soundProfileInputReflect w) = -soundStateReflect (profileAngleDerivative V w) := by
  let S := O ×ˢ (univ : Set ℝ)
  let I := soundProfileInputReflect
  have hS : IsOpen S := hO.prod isOpen_univ
  have hMap : MapsTo I S S := fun u hu => ⟨hR hu.1,mem_univ _⟩
  have hInv (u : SpaceTime × ℝ) : I (I u) = u := by
    rcases u with ⟨⟨t,x⟩,θ⟩
    simp [I]
  have hEq : (fun u => soundStateReflect (V (I u))) =ᶠ[𝓝 (I w)] V := by
    filter_upwards [hS.mem_nhds (hMap hw)] with u hu
    have he := hParity (I u) (hMap hu)
    rw [show soundProfileInputReflect (I u) = u from hInv u] at he
    exact he.symm
  have hd : HasFDerivAt V (fderiv ℝ V w) (I (I w)) := by
    rw [hInv]
    exact ((hV w hw).differentiableAt (hS.mem_nhds hw)).hasFDerivAt
  have hDer := soundStateReflect.hasFDerivAt.comp (I w)
    (hd.comp (I w) I.hasFDerivAt)
  have he : fderiv ℝ V (I w) = soundStateReflect.comp ((fderiv ℝ V w).comp I) :=
    (hDer.congr_of_eventuallyEq hEq.symm).fderiv
  constructor
  · change (fderiv ℝ V (I w)).comp (inl ℝ SpaceTime ℝ) = _
    rw [he]
    apply ContinuousLinearMap.ext
    intro z
    simp [soundJetReflect,profileSlowJet,I]
  · have hsign : I ((0:SpaceTime),(1:ℝ)) = -((0:SpaceTime),(1:ℝ)) := by
      simp [I]
    change (fderiv ℝ V (I w)) (0,1) = -soundStateReflect ((fderiv ℝ V w) (0,1))
    rw [he,comp_apply,comp_apply,hsign,map_neg,map_neg]

private theorem soundFastProfileProduct_reflect (m : Space) (U W : SoundState) :
    profileFastProduct m (soundStateReflect U) (-soundStateReflect W) =
      soundStateReflect (profileFastProduct m U W) := by
  have hExchange : soundExchange m (-soundStateReflect W) = soundStateReflect (soundExchange m W) := by
    apply Prod.ext <;> simp [soundExchange,neg_smul]
  rw [profileFastProduct,profileFastProduct,hExchange,map_sub,map_smul,map_smul]
  simp only [soundStateReflect_apply,inner_neg_right,neg_smul,smul_neg,neg_neg]

set_option maxHeartbeats 12000000 in
theorem soundProfileKnownForce_reflect {O : Set SpaceTime} (hO : IsOpen O)
    (hR : MapsTo soundSpaceReflect O O) (n : ℕ) (m : Space) (V : ℕ → SoundProfile)
    (hV : ∀ j < n, DifferentiableOn ℝ (V j) (O ×ˢ (univ : Set ℝ)))
    (hParity : ∀ j < n, ∀ w ∈ O ×ˢ (univ : Set ℝ),
      V j (soundProfileInputReflect w) = soundStateReflect (V j w))
    {w : SpaceTime × ℝ} (hw : w ∈ O ×ˢ (univ : Set ℝ)) :
    profileKnownForce n m V (soundProfileInputReflect w) = soundStateReflect (profileKnownForce n m V w) := by
  have hPair {a b : ℕ} {ij : ℕ × ℕ} (hi : ij ∈ profileLevelPairs a (n-1) b) (ha : 1 ≤ a) :
      ij.1 < n ∧ ij.2 < n := by
    simp only [profileLevelPairs,mem_filter,mem_product,Finset.mem_Icc] at hi
    omega
  unfold profileKnownForce
  rw [map_add,map_sum,map_sum]
  apply congrArg₂ (·+·)
  · apply sum_congr rfl
    intro ij hij
    obtain ⟨hi,hj⟩ := hPair hij le_rfl
    rw [hParity _ hi w hw,(soundProfileJets_reflect hO hR (hV _ hj) (hParity _ hj) hw).1,
      soundSpaceOperator_reflect]
  · apply sum_congr rfl
    intro ij hij
    obtain ⟨hi,hj⟩ := hPair hij (show (1:ℕ) ≤ 2 by decide)
    rw [hParity _ hi w hw,(soundProfileJets_reflect hO hR (hV _ hj) (hParity _ hj) hw).2,
      soundFastProfileProduct_reflect]

set_option maxHeartbeats 6900000 in
theorem soundProfileLinearized_reflect {O : Set SpaceTime} (hO : IsOpen O)
    (hR : MapsTo soundSpaceReflect O O) {Z : SpaceTime → SoundState} {V : SoundProfile}
    (hZ : DifferentiableOn ℝ Z O) (hV : DifferentiableOn ℝ V (O ×ˢ (univ : Set ℝ)))
    (hZParity : ∀ z ∈ O, Z (soundSpaceReflect z) = soundStateReflect (Z z))
    (hVParity : ∀ w ∈ O ×ˢ (univ : Set ℝ),
      V (soundProfileInputReflect w) = soundStateReflect (V w))
    {w : SpaceTime × ℝ} (hw : w ∈ O ×ˢ (univ : Set ℝ)) :
    profileLinearized Z V (soundProfileInputReflect w) = soundStateReflect (profileLinearized Z V w) := by
  let z := w.1
  let z' := soundSpaceReflect z
  have hz : z ∈ O := hw.1
  have hz' : z' ∈ O := hR hz
  have hInv (x : SpaceTime) : soundSpaceReflect (soundSpaceReflect x) = x := by
    rcases x with ⟨t,y⟩
    simp
  have he : reflectSoundCorrection Z =ᶠ[𝓝 z'] Z := by
    filter_upwards [hO.mem_nhds hz'] with x hx
    have h := hZParity (soundSpaceReflect x) (hR hx)
    rw [hInv] at h
    exact h.symm
  have hZ'd : DifferentiableAt ℝ Z (soundSpaceReflect z') := by
    rw [hInv]
    exact (hZ z hz).differentiableAt (hO.mem_nhds hz)
  have hDz : fderiv ℝ Z z' = soundJetReflect (fderiv ℝ Z z) := by
    rw [← he.fderiv_eq (𝕜 := ℝ),fderiv_reflectSoundCorrection hZ'd,hInv]
  unfold profileLinearized
  change soundJetResidual (Z z') (profileSlowJet V (soundProfileInputReflect w))+
    soundSpaceOperator (V (soundProfileInputReflect w)) (fderiv ℝ Z z') =
      soundStateReflect (soundJetResidual (Z z) (profileSlowJet V w)+soundSpaceOperator (V w) (fderiv ℝ Z z))
  rw [hDz,hZParity z hz,hVParity w hw,(soundProfileJets_reflect hO hR hV hVParity hw).1,
    soundJetResidual_reflect,soundSpaceOperator_reflect,map_add]

set_option maxHeartbeats 8200000 in
theorem soundProfileRemainder_reflect {O : Set SpaceTime} (hO : IsOpen O)
    (hR : MapsTo soundSpaceReflect O O) {n : ℕ} (hn : 2 ≤ n)
    {Z : SpaceTime → SoundState} {m : SpaceTime → Space}
    {V : ℕ → SoundProfile} {W U : SoundProfile}
    (hZ : DifferentiableOn ℝ Z O) (hV : ∀ j < n, DifferentiableOn ℝ (V j) (O ×ˢ (univ : Set ℝ)))
    (hW : DifferentiableOn ℝ W (O ×ˢ (univ : Set ℝ)))
    (hZParity : ∀ z ∈ O, Z (soundSpaceReflect z) = soundStateReflect (Z z))
    (hmParity : ∀ z ∈ O, m (soundSpaceReflect z) = m z)
    (hVParity : ∀ j < n, ∀ w ∈ O ×ˢ (univ : Set ℝ),
      V j (soundProfileInputReflect w) = soundStateReflect (V j w))
    (hWParity : ∀ w ∈ O ×ˢ (univ : Set ℝ), W (soundProfileInputReflect w) = soundStateReflect (W w))
    (hUParity : ∀ w ∈ O ×ˢ (univ : Set ℝ), U (soundProfileInputReflect w) = soundStateReflect (U w)) :
    let F (w : SpaceTime × ℝ) := profileLinearized Z W w+profileKnownForce n (m w.1) V w+
      (⟪m w.1,(U w).fst⟫_ℝ • (profileAngleDerivative (V 1) w).fst,0)
    ∀ w ∈ O ×ˢ (univ : Set ℝ), F (soundProfileInputReflect w) = soundStateReflect (F w) := by
  intro F w hw
  have hM : m (soundProfileInputReflect w).1 = m w.1 := hmParity w.1 hw.1
  have hn₁ : 1 < n := by omega
  have hA := (soundProfileJets_reflect hO hR (hV 1 hn₁) (hVParity 1 hn₁) hw).2
  dsimp only [F]
  rw [hM,soundProfileLinearized_reflect hO hR hZ hW hZParity hWParity hw,
    soundProfileKnownForce_reflect hO hR n (m w.1) V hV hVParity hw,
    hUParity w hw,hA,map_add,map_add]
  simp only [soundStateReflect_apply,Prod.fst_neg,neg_neg,
    inner_neg_right,neg_smul]

theorem averageOf_reflected_angle {E F : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [CompleteSpace E]
    [NormedAddCommGroup F] [NormedSpace ℝ F] [CompleteSpace F] {p : ℝ} {f : ℝ → E}
    (L : E →L[ℝ] F) (hf : Continuous f) (hPer : Function.Periodic f p) :
    averageOf p (fun θ => L (f (-θ))) = L (averageOf p f) := by
  have hI := hPer.intervalIntegral_add_eq (-p) 0
  rw [neg_add_cancel,zero_add] at hI
  have hNeg : Continuous (fun t : ℝ => f (-t)) := hf.comp continuous_neg
  have hComm : (∫ t in 0..p, L (f (-t))) = L (∫ t in 0..p, f (-t)) :=
    L.intervalIntegral_comp_comm (hNeg.intervalIntegrable 0 p)
  unfold averageOf
  rw [map_smul,hComm,intervalIntegral.integral_comp_neg,neg_zero,hI]

set_option maxHeartbeats 6100000 in
theorem normalizedPrimitive_reflected_angle {E F : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [CompleteSpace E]
    [NormedAddCommGroup F] [NormedSpace ℝ F] [CompleteSpace F] {p : ℝ}
    (hp : 0 < p) {f : ℝ → E} (L : E →L[ℝ] F)
    (hf : Continuous f) (hPer : Function.Periodic f p) (hZero : averageOf p f = 0) (θ : ℝ) :
    normalizedPrimitive p (fun s => L (f (-s))) θ = -L (normalizedPrimitive p f (-θ)) := by
  let r (s : ℝ) := ∫ u in 0..s, f u
  have hr : Continuous r := continuous_iff_continuousAt.mpr fun s =>
    ((hf.integral_hasStrictDerivAt 0 s).hasDerivAt).continuousAt
  have hrP : Function.Periodic r p := by
    intro s
    have h := normalizedPrimitive_periodic hp hf hPer hZero s
    change r (s+p)-averageOf p r = r s-averageOf p r at h
    simpa only [sub_add_cancel] using congrArg (fun v => v+averageOf p r) h
  have hR (s : ℝ) : (∫ t in 0..s, L (f (-t))) = (-L) (r (-s)) := by
    have hNeg : Continuous (fun t : ℝ => f (-t)) := hf.comp continuous_neg
    have hComm : (∫ t in 0..s, L (f (-t))) = L (∫ t in 0..s, f (-t)) :=
      L.intervalIntegral_comp_comm (hNeg.intervalIntegrable 0 s)
    rw [hComm,intervalIntegral.integral_comp_neg,neg_zero,
      intervalIntegral.integral_symm (a := 0) (b := -s),map_neg,neg_apply] <;> rfl
  unfold normalizedPrimitive
  simp_rw [hR]
  rw [averageOf_reflected_angle (-L) hr hrP,← map_sub,neg_apply] <;> rfl

theorem phaseAcousticInverse_reflect_angle (c : ℝ) (m : Space) (U : SoundState) :
    phaseAcousticInverse c m (-soundStateReflect U) = soundStateReflect (phaseAcousticInverse c m U) := by
  apply Prod.ext <;> simp [phaseAcousticInverse,neg_smul,neg_div]

theorem angularMean_reflect {p : ℝ} {F : SoundProfile} {z : SpaceTime}
    (hF : Continuous (fun θ => F (z,θ))) (hPer : Function.Periodic (fun θ => F (z,θ)) p)
    (hSym : ∀ θ, F (soundSpaceReflect z,-θ) = soundStateReflect (F (z,θ))) :
    averageOf p (fun θ => F (soundSpaceReflect z,θ)) =
      soundStateReflect (averageOf p (fun θ => F (z,θ))) := by
  have h : (fun θ => F (soundSpaceReflect z,θ)) = fun θ => soundStateReflect (F (z,-θ)) :=
    funext fun θ => by simpa only [neg_neg] using hSym (-θ)
  rw [h]
  exact averageOf_reflected_angle soundStateReflect hF hPer

theorem longitudinalPrimitive_reflect {p : ℝ} (hp : 0 < p)
    {c : SpaceTime → ℝ} {m : SpaceTime → Space} {F : SoundProfile} {z : SpaceTime}
    (hc : c (soundSpaceReflect z) = c z) (hm : m (soundSpaceReflect z) = m z)
    (hF : Continuous (fun θ => F (z,θ))) (hPer : Function.Periodic (fun θ => F (z,θ)) p)
    (hZero : averageOf p (fun θ => F (z,θ)) = 0)
    (hSym : ∀ θ, F (soundSpaceReflect z,-θ) = soundStateReflect (F (z,θ))) :
    let W (z : SpaceTime) (θ : ℝ) := -phaseAcousticInverse (c z) (m z)
      (normalizedPrimitive p (fun t => F (z,t)) θ)
    ∀ θ, W (soundSpaceReflect z) (-θ) = soundStateReflect (W z θ) := by
  intro W θ
  have he : (fun t => F (soundSpaceReflect z,t)) = fun t => soundStateReflect (F (z,-t)) :=
    funext fun t => by simpa only [neg_neg] using hSym (-t)
  dsimp only [W]
  rw [hc,hm,he,normalizedPrimitive_reflected_angle hp soundStateReflect hF hPer hZero,
    neg_neg,phaseAcousticInverse_reflect_angle,map_neg]

theorem finiteSoundPhaseGraph_reflect {O : Set SpaceTime} (N : ℕ) (freq : ℝ)
    {Z : SpaceTime → SoundState} {φ : SpaceTime → ℝ} {V : ℕ → SoundProfile}
    (hZ : ∀ z ∈ O, Z (soundSpaceReflect z) = soundStateReflect (Z z))
    (hφ : ∀ z ∈ O, φ (soundSpaceReflect z) = -φ z)
    (hV : ∀ j ∈ Finset.Icc 1 N, ∀ w ∈ O ×ˢ (univ : Set ℝ),
      V j (soundProfileInputReflect w) = soundStateReflect (V j w)) :
    let A (z : SpaceTime) := Z z+∑ j ∈ Finset.Icc 1 N, (freq⁻¹)^j • V j (phaseGraph freq φ z)
    ∀ z ∈ O, A (soundSpaceReflect z) = soundStateReflect (A z) := by
  intro A z hz
  have hG : phaseGraph freq φ (soundSpaceReflect z) = soundProfileInputReflect (phaseGraph freq φ z) := by
    simp only [phaseGraph,soundProfileInputReflect_apply,hφ z hz,mul_neg]
  dsimp only [A]
  rw [hZ z hz,hG,map_add,map_sum]
  congr 1
  apply sum_congr rfl
  intro j hj
  rw [hV j hj _ ⟨hz,mem_univ _⟩,map_smul]

end ChaplyginBlowup.Acoustic
