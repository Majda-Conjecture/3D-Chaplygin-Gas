import ChaplyginBlowup.SoundProfileActualLongitudinalWordBudget
import ChaplyginBlowup.SoundProfileClosedWordArrayBudget

/-! The actual longitudinal primitive returns to the physical array
interface of the next recursion stage, on the original closed slab. -/

noncomputable section

open Set MeasureTheory ContinuousLinearMap InnerProductSpace
open scoped ContDiff ENNReal RealInnerProductSpace

namespace ChaplyginBlowup.Acoustic

open Angle Ray DerivativeWeight

private theorem longitudinalWeight_order_mono {A r : ℝ} (hA : 0 ≤ A) (hr : 1 ≤ r)
    {m n : ℕ} (hmn : m ≤ n) : weight m A r ≤ weight n A r := by
  have he : (m:ℝ) ≤ n := by exact_mod_cast hmn
  have hf : (m.factorial:ℝ) ≤ n.factorial := by exact_mod_cast Nat.factorial_le hmn
  have hp : r^m ≤ r^n := pow_le_pow_right₀ hr hmn
  have hq : (m.factorial:ℝ)^2 ≤ (n.factorial:ℝ)^2 := pow_le_pow_left₀ (by positivity) hf 2
  have hE : Real.exp (A*(m:ℝ)^16) ≤ Real.exp (A*(n:ℝ)^16) :=
    Real.exp_le_exp.mpr (mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (by positivity) he 16) hA)
  unfold weight
  exact mul_le_mul (mul_le_mul hp hq (by positivity) (by positivity)) hE (by positivity) (by positivity)

set_option maxHeartbeats 13500000 in
theorem actualLongitudinalProfile_closed_arrays_of_remainder
    {T a R A r s H d C M amp B₂ B₀ : ℝ} {N : ℕ} (hT : 0 < T)
    (hA : 0 ≤ A) (hr : 1 ≤ r) (hs : 0 ≤ s) (hH : 0 ≤ H) (hd : 0 < d)
    (hC : 0 ≤ C) (hM : 0 ≤ M) (ha : 0 < amp) (h₂ : 0 ≤ B₂)
    {K : Set Space} (hK : IsCompact K) {X Y v b : SpaceTime → Space} (c : SpaceTime → ℝ)
    {m₀ : Space} (hm₀ : m₀ ≠ 0) (hFlow : ClosedSlabFlowRegularity T X v) (B : ℕ → ℝ) (hB : B 0 ≤ H)
    (hDX : ProfileTotalJetBound T (velocityJacobian X) N 0 A r B)
    (R' : SoundProfile) (t : Icc (0:ℝ) T) (k m : ℕ) :
    let p := 2*Real.pi
    let I := Icc (0:ℝ) T
    let S := I ×ˢ (univ : Set Space)
    let Ω := S ×ˢ (univ : Set ℝ)
    let ν := (volume : Measure Space).prod ((volume : Measure ℝ).restrict (Ioc 0 p))
    let P (e : SpaceTime × ℝ) := longitudinalProfile p (c e.1) (b e.1) (fun θ => R' (e.1,θ)) e.2
    let δ := d*(‖m₀‖/(1+H))^2
    let V := 3*‖(innerSL ℝ (E := Space) : Space →L[ℝ] Space →L[ℝ] ℝ)‖*M*M
    let Q := 3*‖(lsmul ℝ ℝ : ℝ →L[ℝ] ℝ →L[ℝ] ℝ)‖*C*V
    let r' := max ((1+3*δ⁻¹*Q)*r) s
    let D := 3*‖(lsmul ℝ ℝ : ℝ →L[ℝ] Space →L[ℝ] Space)‖*δ⁻¹*M
    let C' := (3*max 1 (2*p)*D*(max B₂ B₀))
    let budget := (‖soundFibreEquiv.toContinuousLinearMap‖*C')*weight (m+k) A (4*r')
    ContinuousOn Y S → ContDiffOn ℝ ∞ b S → ContDiffOn ℝ ∞ c S →
    (∀ t : I, ∀ x, X (t,Y (t,x)) = x) →
    (∀ t : I, ∀ y ∈ K, b (t,X (t,y)) = transportedPhaseCovector X m₀ (t,y)) →
    (∀ t : I, ∀ y ∈ K, d ≤ |c (t,X (t,y))|) →
    ContDiffOn ℝ ∞ R' Ω → (∀ z ∈ Ω, Y z.1 ∉ K → R' z = 0) →
    (∀ z ∈ S, Function.Periodic (fun θ => R' (z,θ)) p ∧ averageOf p (fun θ => R' (z,θ)) = 0) →
    (∀ h j (l : Fin h → Fin 3), h+j = m →
      let dirs := ((List.ofFn (axis ∘ l)).map fun d => (0,d))++List.replicate k ((1,0):SpaceTime)
      (∀ x, Y (t,x) ∈ K → ∀ u : List SpaceTime, u.Sublist dirs →
        ‖orderedDerivativeWithin S u c (t,x)‖ ≤ C*weight u.length A r ∧
        ‖orderedDerivativeWithin S u b (t,x)‖ ≤ M*weight u.length A r) ∧
      (∀ u : List SpaceTime, u.Sublist dirs → let F := closedProfileAngleWord t u (j-1) R'
        (∀ y, ‖F y‖ ≤ amp*(B₀*weight (u.length+(j-1)) A s)) ∧
        eLpNorm (fun y : Space × ℝ => conjugatingWeight a R y.1 • F y) 2 ν ≤ ENNReal.ofReal (amp*(B₂*weight (u.length+(j-1)) A s)))) →
    let J := profileSlabTimeWordJet transverseLabelAngleAxis amp⁻¹ (profileSoundFibre P) k t m
    ContDiffOn ℝ ∞ P Ω ∧ (∀ z ∈ Ω, Y z.1 ∉ K → P z = 0) ∧
    (∀ z ∈ S, Function.Periodic (fun θ => P (z,θ)) p ∧ averageOf p (fun θ => P (z,θ)) = 0) ∧
    (∀ z ∈ S, ∀ θ, HasDerivAt (fun β => P (z,β)) (-phaseAcousticInverse (c z) (b z) (R' (z,θ))) θ) ∧
    (∀ z ∈ S, ∀ θ, (∃ a : ℝ, (R' (z,θ)).fst = a • b z) →
      (-c z) • soundExchange (b z) (deriv (fun β => P (z,β)) θ)+R' (z,θ) = 0) ∧
    MemLp J 2 (profileCylinderMeasure a R) ∧ lpNorm J 2 (profileCylinderMeasure a R) ≤ budget ∧
    MemLp J ∞ (profileCylinderMeasure 0 R) ∧ lpNorm J ∞ (profileCylinderMeasure 0 R) ≤ budget := by
  intro p I S Ω ν P δ V Q r' D C' budget hY hb hc hInv hPhase hSpeed hR hOff hAngle hWords J
  have hp : 0 < p := mul_pos (by norm_num) Real.pi_pos
  obtain ⟨hδ,hSize⟩ := closedProfile_acousticSymbol_lower_of_flow hm₀ hH hd hFlow B hB hDX hPhase hSpeed
  have hnz (s : ℝ) (ht : s ∈ I) (y : Space) (hy : y ∈ K) : c (s,X (s,y)) ≠ 0 ∧ b (s,X (s,y)) ≠ 0 := by
    have hPos : 0 < |c (s,X (s,y))| * ‖b (s,X (s,y))‖^2 := hδ.trans_le (hSize ⟨s,ht⟩ y hy)
    constructor <;> intro e <;> simp [e] at hPos
  obtain ⟨hP,hPoff,hPAng,hPRate,hPEqn⟩ := longitudinal_primitive_on_moving_support hT hp hK X Y b c R'
    hFlow.continuous_position hb hc (fun s hs x => hInv ⟨s,hs⟩ x) hnz hR hOff hAngle
  have hAs : (fun e : SpaceTime × ℝ => -phaseAcousticInverse (c e.1) (b e.1)
      (normalizedPrimitive p (fun θ => R' (e.1,θ)) e.2)) = P :=
    funext fun e => (longitudinalProfile_eq p (c e.1) (b e.1) (fun θ => R' (e.1,θ)) e.2).symm
  rw [hAs] at hP
  have hSlice (z : SpaceTime) : (fun θ => P (z,θ)) =
      fun θ => -phaseAcousticInverse (c z) (b z) (normalizedPrimitive p (fun β => R' (z,β)) θ) :=
    funext fun θ => (congrFun hAs (z,θ)).symm
  have hδ' : 0 < δ := hδ
  have hQ : 0 ≤ Q := by dsimp only [Q,V]; positivity
  have hR' : 1 ≤ r' := hr.trans ((le_mul_of_one_le_left (zero_le_one.trans hr)
    (le_add_of_nonneg_right (by positivity : 0 ≤ 3*δ⁻¹*Q))).trans (le_max_left _ _))
  have hC' : 0 ≤ C' := by
    have hMax : 0 ≤ max B₂ B₀ := h₂.trans (le_max_left _ _)
    dsimp only [C',D]
    positivity
  let cap := C'*weight (m+k) A r'
  have hcap : 0 ≤ cap := by dsimp only [cap]; unfold weight; positivity
  have hBounds := closedProfile_normalized_array_bounds_of_longitudinal_words (a := a) (R := R)
    hT ha hcap hcap P t k m hP (fun h j l hm => by
      let dirs := ((List.ofFn (axis ∘ l)).map fun d => (0,d))++List.replicate k ((1,0):SpaceTime)
      obtain ⟨hCoef,hInput⟩ := hWords h j l hm
      have hBound := actualLongitudinalProfile_closed_word_of_remainder hT hp hK c hm₀ hH hd hFlow B hB hDX
        hA (zero_le_one.trans hr) hs hC hM ha h₂ R' t dirs j (conjugatingWeight a R)
        (conjugatingWeight_contDiff a R).continuous hFlow.continuous_position hY hb hc hInv hPhase hSpeed
        hR hOff hAngle hCoef hInput
      have hLen : dirs.length = h+k := by simp [dirs]
      have hOrd : dirs.length+(j-1) ≤ m+k := by rw [hLen]; omega
      have hLe := mul_le_mul_of_nonneg_left (longitudinalWeight_order_mono hA hR' hOrd) hC'
      exact ⟨fun y => (hBound.1 y).trans hLe,(hBound.2.trans
        (ENNReal.ofReal_le_ofReal (mul_le_mul_of_nonneg_left hLe ha.le)))⟩)
  have hAbsorb : ((4:ℝ)^m*‖soundFibreEquiv.toContinuousLinearMap‖)*cap ≤ budget := by
    have h4 : (4:ℝ)^m ≤ 4^(m+k) := pow_le_pow_right₀ (by norm_num) (Nat.le_add_right _ _)
    calc
      _ ≤ ((4:ℝ)^(m+k)*‖soundFibreEquiv.toContinuousLinearMap‖)*cap :=
        mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right h4 (norm_nonneg _)) hcap
      _ = _ := by dsimp only [budget,cap]; simp only [weight,mul_pow]; ring
  refine ⟨hP,fun z hz hne => (congrFun hAs z).symm.trans (hPoff z hz hne),?_,?_,?_,
    hBounds.1,hBounds.2.1.trans hAbsorb,hBounds.2.2.1,hBounds.2.2.2.trans hAbsorb⟩
  · intro z hz
    rw [hSlice]
    exact hPAng z hz
  · intro z hz θ
    rw [hSlice]
    exact hPRate z hz θ
  · intro z hz θ hPar
    rw [hSlice]
    exact hPEqn z hz θ hPar

end ChaplyginBlowup.Acoustic
