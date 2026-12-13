import ChaplyginBlowup.SeedCommonStateFlowDerivativeClass
import ChaplyginBlowup.OuterActualFlowDerivativeEnvelope

/-! Propagate the common derivative envelope of a corrected physical
layer. The numerical payment is eq:round7-outer-actual-class-update. -/

noncomputable section

open Set MeasureTheory
open scoped ContDiff

namespace ChaplyginBlowup.Seed

open Acoustic DerivativeWeight

theorem WeightedSpatialJets.outer_layer_envelope
    {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    {a R A r H y L C : ℝ} {U : Space → E}
    (data : WeightedSpatialJets a R A r H U)
    (hy : 1 ≤ y) (hL : 16*(1+C) ≤ L) (hSchedule : L ≤ y^(1/8:ℝ))
    (hC : 0 ≤ C) (hH : 1 ≤ H) (hr : 1 ≤ r) (hA : 0 ≤ A)
    (cost : Real.log H+Real.log r+A ≤ C*(1+y^(3/4:ℝ))) (m : ℕ) :
    let J := iteratedFDeriv ℝ m U
    let ν := densityMeasure fun x => conjugatingWeight a R x^2
    let bound := (m.factorial:ℝ)^2*Real.exp (2*y^(7/8:ℝ)*(1+(m:ℝ)^16))
    MemLp J 2 ν ∧ lpNorm J 2 ν ≤ bound ∧ ∀ x, conjugatingWeight a R x*‖J x‖ ≤ bound := by
  obtain ⟨mem,size,pt⟩ := data m
  have pay := outer_stage_weight_of_logarithmic_class hy hL hSchedule hC hH hr hA cost m
  exact ⟨mem,size.trans pay,fun x => (pt x).trans pay⟩

set_option maxHeartbeats 4500000 in
/-- After Newton correction, the full flow estimates give a single
logarithmic class for the same corrected state and its physical maps. -/
theorem exists_closed_outer_state_flow_logarithmic_class :
    ∃ C₀ : ℝ, 0 < C₀ ∧
    ∀ {T a R B Bflow speed K Lfreq C : ℝ} {f : Flow},
    0 < T → 0 ≤ a → a ≤ 3/2 → max 1 T ≤ R → 0 ≤ speed → speed ≤ 1 →
    1 ≤ K → Real.log K ≤ Bflow → 0 ≤ Lfreq → 0 ≤ C →
    max 0 B+max 0 Bflow+Real.log (1+T) ≤ C*(1+Lfreq) →
    WeightedSeedStateClass f T a R B →
    ContDiffOn ℝ ∞ (fun z : SpaceTime => (f.v z.1 z.2,(f.ρ z.1 z.2)⁻¹))
      (Icc 0 T ×ˢ (univ : Set Space)) →
    (∀ (t : Icc (0:ℝ) T) x, ‖f.v t x‖ ≤ speed) →
    ∀ Φ : ℝ → Space ≃ₜ Space, (∀ x, Φ 0 x = x) →
    let I := Icc (0:ℝ) T
    let Q := I ×ˢ (univ : Set Space)
    let X (z : SpaceTime) := Φ z.1 z.2
    let Y (z : SpaceTime) := (Φ z.1).symm z.2
    ClosedSlabFlowRegularity T X (Function.uncurry f.v) →
    ContDiffOn ℝ ∞ X Q → ContDiffOn ℝ ∞ Y Q →
    (∀ (t : I) x, ‖velocityJacobian X (t,x)‖ ≤ K ∧ ‖inverseFlowJacobian X (t,x)‖ ≤ K) →
    ∃ H r A : ℝ, 1 ≤ H ∧ 1 ≤ r ∧ 0 ≤ A ∧
      Real.log H+Real.log r+A ≤ C₀*(1+C)*(1+Lfreq) ∧
      SeedFlowSpatialTimeJets T a R A r H Φ ∧
      ∀ (i : Fin 3) (t : I), WeightedSpatialJets a R A r H
        (fun x => iteratedDerivWithin i.val (fun s => flowSoundField f (s,x)) I (t:ℝ)) := by
  obtain ⟨c,hc,flow⟩ := exists_full_particle_flow_derivative_class
  let D := max 1 ‖spatialMatrixAction‖*max 1 ‖spatialOperatorEntries‖
  let D₀ := 14+Real.log D
  let C₀ := c*D₀+1
  have hD : 1 ≤ D := one_le_mul_of_one_le_of_one_le (le_max_left _ _) (le_max_left _ _)
  have hD₀ : 1 ≤ D₀ := by dsimp only [D₀]; linarith only [Real.log_nonneg hD]
  have hC₀ : 0 < C₀ := by dsimp only [C₀]; positivity
  refine ⟨C₀,hC₀,?_⟩
  intro T a R B Bflow speed K Lfreq C f hT ha hu hR hs hsOne hK hKB hFreq hC
    data state smooth limit Φ start I Q X Y regular smoothX smoothY low
  have r₁ : 1 ≤ R := (le_max_left _ _).trans hR
  have rT : T ≤ R := (le_max_right _ _).trans hR
  have rp : 0 < R := zero_lt_one.trans_le r₁
  have haHalf : 0 ≤ a := ha
  have hratio : speed*T/R ≤ 1 :=
    (div_le_one rp).mpr ((mul_le_of_le_one_left hT.le hsOne).trans rT)
  have hbase : 0 < 1+speed*T/R := by
    exact lt_of_lt_of_le zero_lt_one
      (le_add_of_nonneg_right (div_nonneg (mul_nonneg hs hT.le) rp.le))
  have hlog : Real.log ((1+speed*T/R)^a) ≤ 3 := by
    rw [Real.log_rpow hbase]
    have h₂ : Real.log (1+speed*T/R) ≤ 2 :=
      (Real.log_le_sub_one_of_pos hbase).trans (by linarith only [hratio])
    exact (mul_le_mul_of_nonneg_left h₂ haHalf).trans (by linarith only [hu])
  obtain ⟨H,r,A,hH,hr,hA,fee,jets⟩ :=
    flow hT ha hu r₁ hs hK hKB state smooth limit Φ start regular smoothX smoothY low
  obtain ⟨Hs,rs,As,hHs,hrs,hAs,total,jetsS,physical⟩ :=
    exists_common_seed_state_flow_derivative_class hT state smooth Φ hH hr hA jets
  have hFee : Real.log H+Real.log r+A ≤ c*(D₀+C*(1+Lfreq)) := by
    apply fee.trans
    apply mul_le_mul_of_nonneg_left _ hc.le
    dsimp only [D₀]
    linarith only [data,hlog]
  have hB : B ≤ C*(1+Lfreq) := by
    linarith only [data,le_max_right (0:ℝ) B,le_max_left (0:ℝ) Bflow,
      Real.log_nonneg (le_add_of_nonneg_right hT.le : 1 ≤ 1+T)]
  have hCfreq : 0 ≤ C*(1+Lfreq) := by positivity
  have hMajor : D₀+C*(1+Lfreq) ≤ D₀*((1+C)*(1+Lfreq)) := by
    have hPay := le_mul_of_one_le_left hCfreq hD₀
    have hBase := mul_nonneg (zero_le_one.trans hD₀) hFreq
    nlinarith only [hPay,hBase]
  have hCpart : C*(1+Lfreq) ≤ (1+C)*(1+Lfreq) :=
    mul_le_mul_of_nonneg_right (le_add_of_nonneg_left zero_le_one) (by positivity)
  refine ⟨Hs,rs,As,hHs,hrs,hAs,total.trans ?_,jetsS,physical⟩
  calc
    _ ≤ C*(1+Lfreq)+c*(D₀+C*(1+Lfreq)) := add_le_add hB hFee
    _ ≤ (1+C)*(1+Lfreq)+c*(D₀*((1+C)*(1+Lfreq))) :=
      add_le_add hCpart (mul_le_mul_of_nonneg_left hMajor hc.le)
    _ = _ := by dsimp only [C₀]; ring

end ChaplyginBlowup.Seed
