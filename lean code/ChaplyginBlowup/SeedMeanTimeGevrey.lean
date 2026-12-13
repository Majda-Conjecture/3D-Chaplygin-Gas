import ChaplyginBlowup.SeedMeanScaledSourceBound
import ChaplyginBlowup.SlabStrongGevreyBound

/-! Gevrey control of the actual rescaled time derivative of the
zero-initial-data seed mean. A fixed reduction in radius pays for the
first differentiated coefficient source. -/

noncomputable section

open Set Finset

namespace ChaplyginBlowup.SymmetricSlabCoefficients

open Acoustic Seed TimeSobolev

variable {K : Type*} [NormedAddCommGroup K] [InnerProductSpace ℝ K] [CompleteSpace K]

local notation "L²" => HilbertSpatialL2 K
local notation "Word" => List (Fin 3)

set_option maxHeartbeats 12200000 in
theorem seed_mean_timeGevrey_le {T r μ κ B₀ G M₀ : ℝ}
    (S : SymmetricSlabCoefficients T K) (hT : 0 ≤ T) (hr : 0 < r) (hμ : 0 < μ)
    (hκ : 0 ≤ κ) (hB₀ : 0 ≤ B₀) (hG : 0 ≤ G) (hM₀ : 0 ≤ M₀)
    (A : ℝ → Fin 3 → List Space → L² →L[ℝ] L²)
    (B : ℝ → List Space → L² →L[ℝ] L²)
    (hAc : ∀ i (l : Word), ContinuousOn (fun t => A t i (l.map axis)) (Icc 0 T))
    (hBc : ∀ l : Word, ContinuousOn (fun t => B t (l.map axis)) (Icc 0 T))
    (hA₀ : ∀ t i, A t i [] = S.principalOperator t i) (hB₁ : ∀ t, B t [] = S.lower t)
    (hA : ∀ t ∈ Icc 0 T, ∀ i j e, ∀ {w v}, IsSpatialWeakDerivative e w v →
      IsSpatialWeakDerivative e (A t i j w) (A t i j v + A t i (e::j) w))
    (hB : ∀ t ∈ Icc 0 T, ∀ j e, ∀ {w v}, IsSpatialWeakDerivative e w v →
      IsSpatialWeakDerivative e (B t j w) (B t j v + B t (e::j) w))
    (Ad : Fin 3 → Word → Trace T (L² →L[ℝ] L²)) (Bd : Word → Trace T (L² →L[ℝ] L²))
    (F Fd U : Word → Trace T L²)
    (hU₀ : ∀ l, U l (leftEndpoint hT) = 0)
    (hUW : ∀ t l i, IsSpatialWeakDerivative (axis i) (U l t) (U (i::l) t))
    (hFW : ∀ t l i, IsSpatialWeakDerivative (axis i) (F l t) (F (i::l) t))
    (hFdw : ∀ t l i, IsSpatialWeakDerivative (axis i) (Fd l t) (Fd (i::l) t))
    (hAdw : ∀ t i j d {u u' : L²}, IsSpatialWeakDerivative (axis d) u u' →
      IsSpatialWeakDerivative (axis d) (Ad i j t u) (Ad i (d::j) t u + Ad i j t u'))
    (hBdw : ∀ t j d {u u' : L²}, IsSpatialWeakDerivative (axis d) u u' →
      IsSpatialWeakDerivative (axis d) (Bd j t u) (Bd (d::j) t u + Bd j t u'))
    (hFdt : ∀ t : Icc (0:ℝ) T, HasDerivWithinAt (traceExtension hT (F []))
      (Fd [] t) (Icc 0 T) t)
    (hUt : ∀ t : Icc (0:ℝ) T, HasDerivWithinAt (traceExtension hT (U []))
      ((∑ i, S.principalOperator t i (U [i] t)) + S.lower t (U [] t) + F [] t) (Icc 0 T) t) :
    let AP (i : Fin 3) (l : Word) : Trace T (L² →L[ℝ] L²) :=
      ⟨fun t => A t i (l.map axis),continuousOn_iff_continuous_restrict.mp (hAc i l)⟩
    let BP (l : Word) : Trace T (L² →L[ℝ] L²) :=
      ⟨fun t => B t (l.map axis),continuousOn_iff_continuous_restrict.mp (hBc l)⟩
    let radius (t : ℝ) := r*Real.exp (-κ*t)
    let ρ (t : ℝ) := (r/4)*Real.exp (-κ*t)
    let D (l : Word) := μ⁻¹ • slabLinearJetRhs AP BP F U l
    (∀ i (t : Icc (0:ℝ) T), HasDerivWithinAt (traceExtension hT (AP i []))
      (Ad i [] t) (Icc 0 T) t) →
    (∀ t : Icc (0:ℝ) T, HasDerivWithinAt (traceExtension hT (BP []))
      (Bd [] t) (Icc 0 T) t) →
    (∀ N, seedWordPartial (r/4) N (fun l => μ⁻¹ • F l (leftEndpoint hT)) ≤ M₀) →
    (∀ N (t : Icc (0:ℝ) T),
      (∑ i, (ρ t)⁻¹*∑ m ∈ range (N+1), seedGevreyWeight (ρ t) m *
        (if m = 0 then 0 else coordinateWordSum (fun l : Word => ‖A t i (l.map axis)‖) m)) ≤ κ ∧
      seedWordPartial (ρ t) N (fun l => B t (l.map axis)) ≤ B₀ ∧
      ∃ a b f : ℝ, 0 ≤ a ∧ 0 ≤ b ∧
        (∀ i, seedWordPartial (ρ t) N (fun l => Ad i l t) ≤ a) ∧
        seedWordPartial (ρ t) N (fun l => Bd l t) ≤ b ∧
        seedWordPartial (ρ t) N (fun l => Fd l t) ≤ f ∧
        μ⁻¹*((a/(radius t)+b)*seedWordPartial (radius t) (N+1) (fun l => U l t)+f) ≤ G) →
    (∀ l (t : Icc (0:ℝ) T), HasDerivWithinAt (traceExtension hT (U l))
      (μ • D l t) (Icc 0 T) t) ∧
      ∀ N (t : Icc (0:ℝ) T), seedWordPartial (ρ t) N (fun l => D l t) ≤
        (M₀+G*(t:ℝ))*Real.exp ((S.energyGrowth+B₀)*(t:ℝ)) := by
  intro AP BP radius ρ D hAd hBd hInitial hBudget
  let R (l : Word) := μ⁻¹ • slabLinearJetRhs Ad Bd Fd U l
  have hAw : ∀ t i j d {u v : L²}, IsSpatialWeakDerivative (axis d) u v →
      IsSpatialWeakDerivative (axis d) (AP i j t u) (AP i (d::j) t u + AP i j t v) := by
    intro t i j d u v hv
    change IsSpatialWeakDerivative (axis d) (A t i (j.map axis) u)
      (A t i (axis d::j.map axis) u + A t i (j.map axis) v)
    rw [add_comm]
    exact
      hA t t.property i (j.map axis) (axis d) hv
  have hBw : ∀ t j d {u v : L²}, IsSpatialWeakDerivative (axis d) u v →
      IsSpatialWeakDerivative (axis d) (BP j t u) (BP (d::j) t u + BP j t v) := by
    intro t j d u v hv
    change IsSpatialWeakDerivative (axis d) (B t (j.map axis) u)
      (B t (axis d::j.map axis) u + B t (j.map axis) v)
    rw [add_comm]
    exact
      hB t t.property (j.map axis) (axis d) hv
  have hU' := hasDerivWithinAt_slabLinearJets hT AP BP F U hAw hBw hFW hUW (fun t => by
    simpa only [AP,BP,ContinuousMap.coe_mk,List.map_nil,hA₀,hB₁] using hUt t)
  have hMixed (l : Word) (i : Fin 3) (t : Icc (0:ℝ) T) :=
    slabLinearJetRhs_weakDerivative AP BP F U hAw hBw hFW hUW t l i
  obtain ⟨_,hD₀,hDWeak,hDt⟩ := slabLinear_scaled_time_equation (μ := μ) hT AP Ad BP Bd F Fd U
    hU₀ hAd hBd hFdt hU' hMixed
  have hRw (t : Icc (0:ℝ) T) (l : Word) (i : Fin 3) :
      IsSpatialWeakDerivative (axis i) (R l t) (R (i::l) t) := by
    intro φ
    have hw := slabLinearJetRhs_weakDerivative Ad Bd Fd U hAdw hBdw hFdw hUW t l i φ
    simp only [R,ContinuousMap.smul_apply,real_inner_smul_left,hw,mul_neg]
  have hForce (N : ℕ) (t : Icc (0:ℝ) T) : seedWordPartial (ρ t) N (fun l => R l t) ≤ G := by
    have he : (radius t)/4 = ρ t := by dsimp only [radius,ρ]; ring
    obtain ⟨a,b,f,ha,hb,hA',hB',hF',hG'⟩ := (hBudget N t).2.2
    rw [← he] at hA' hB' hF' ⊢
    simpa only [R,ContinuousMap.smul_apply] using
      (seedWordPartial_scaled_mean_source (mul_pos hr (Real.exp_pos _)) hμ N t
        Ad Bd Fd U ha hb hA' hB' hF').trans hG'
  refine ⟨?_,S.strongTrace_gevrey_le hT (div_pos hr (by norm_num)) hκ hB₀ hG hM₀
    A B hA₀ hB₁ hA hB D R hDWeak hRw ?_ ?_
      (fun N t => ⟨(hBudget N t).1,(hBudget N t).2.1,hForce N t⟩)⟩
  · intro l t
    apply (hU' l t).congr_deriv
    simp only [D,ContinuousMap.smul_apply,smul_smul,mul_inv_cancel₀ hμ.ne',one_smul]
  · intro t
    have hAt := hDt t
    change HasDerivWithinAt (traceExtension hT (D []))
      ((∑ i, A t i [] (D [i] t)) + B t [] (D [] t) + R [] t) (Icc 0 T) t at hAt
    simpa only [hA₀,hB₁] using hAt
  · intro N
    have hInitialD (l : Word) : D l (leftEndpoint hT) = μ⁻¹ • F l (leftEndpoint hT) := hD₀ l
    simpa only [hInitialD] using hInitial N

end ChaplyginBlowup.SymmetricSlabCoefficients
