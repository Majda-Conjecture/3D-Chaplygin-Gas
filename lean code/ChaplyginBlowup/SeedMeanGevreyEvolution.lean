import ChaplyginBlowup.SeedMeanSlowTime
import ChaplyginBlowup.SeedMeanTimeGevrey

/-! Propagate the zero-data mean and its actual time derivative on the
same closed slab. The input coefficient and source budgets expose their
Mach factors; the positive common radius is independent of Mach. -/

noncomputable section

open Set Finset

namespace ChaplyginBlowup.SymmetricSlabCoefficients

open Seed TimeSobolev Acoustic

local notation "H" => HilbertSpatialL2 AcousticFibre
local notation "Op" => (H →L[ℝ] H)
local notation "Word" => List (Fin 3)

set_option maxHeartbeats 13000000 in
theorem exists_seedMean_gevreyEvolution {T τ μ r k B₀ C a b f g : ℝ}
    (S : SymmetricSlabCoefficients T AcousticFibre) (hT : 0 ≤ T) (hμ : 0 < μ)
    (hτ : μ*T ≤ τ) (hr : 0 < r) (hk : 0 ≤ k) (hB₀ : 0 ≤ B₀)
    (hC : 0 ≤ C) (ha : 0 ≤ a) (hb : 0 ≤ b) (hf : 0 ≤ f) (hg : 0 ≤ g)
    (hGrowth : S.energyGrowth+B₀*μ ≤ C*μ)
    (A : ℝ → Fin 3 → List Space → Op) (B : ℝ → List Space → Op)
    (hAc : ∀ i (l : Word), ContinuousOn (fun t => A t i (l.map axis)) (Icc 0 T))
    (hBc : ∀ l : Word, ContinuousOn (fun t => B t (l.map axis)) (Icc 0 T))
    (hA₀ : ∀ t i, A t i [] = S.principalOperator t i) (hB₁ : ∀ t, B t [] = S.lower t)
    (hA : ∀ t ∈ Icc 0 T, ∀ i j e, ∀ {w v}, IsSpatialWeakDerivative e w v →
      IsSpatialWeakDerivative e (A t i j w) (A t i j v + A t i (e::j) w))
    (hB : ∀ t ∈ Icc 0 T, ∀ j e, ∀ {w v}, IsSpatialWeakDerivative e w v →
      IsSpatialWeakDerivative e (B t j w) (B t j v + B t (e::j) w))
    (Ad : Fin 3 → Word → Trace T Op) (Bd : Word → Trace T Op)
    (F Fd : Word → Trace T H)
    (hFW : ∀ t l i, IsSpatialWeakDerivative (axis i) (F l t) (F (i::l) t))
    (hFdw : ∀ t l i, IsSpatialWeakDerivative (axis i) (Fd l t) (Fd (i::l) t))
    (hAdw : ∀ t i j d {u u' : H}, IsSpatialWeakDerivative (axis d) u u' →
      IsSpatialWeakDerivative (axis d) (Ad i j t u) (Ad i (d::j) t u + Ad i j t u'))
    (hBdw : ∀ t j d {u u' : H}, IsSpatialWeakDerivative (axis d) u u' →
      IsSpatialWeakDerivative (axis d) (Bd j t u) (Bd (d::j) t u + Bd j t u'))
    (hFdt : ∀ t : Icc (0:ℝ) T, HasDerivWithinAt (traceExtension hT (F []))
      (Fd [] t) (Icc 0 T) t)
    (hAd : ∀ i (t : Icc (0:ℝ) T), HasDerivWithinAt (fun s => A s i [])
      (Ad i [] t) (Icc 0 T) t)
    (hBd : ∀ t : Icc (0:ℝ) T, HasDerivWithinAt (fun s => B s [])
      (Bd [] t) (Icc 0 T) t)
    (hBudget : ∀ {s : ℝ}, 0 < s → s ≤ r → ∀ N (t : Icc (0:ℝ) T),
      (∑ i, s⁻¹*∑ m ∈ range (N+1), seedGevreyWeight s m*
        (if m=0 then 0 else coordinateWordSum (fun l : Word => ‖A t i (l.map axis)‖) m)) ≤ k*μ ∧
      seedWordPartial s N (fun l => B t (l.map axis)) ≤ B₀*μ ∧
      (∀ i, seedWordPartial s N (fun l => Ad i l t) ≤ a*μ^2) ∧
      seedWordPartial s N (fun l => Bd l t) ≤ b*μ^2 ∧
      seedWordPartial s N (fun l => F l t) ≤ g*μ^2 ∧
      seedWordPartial s N (fun l => Fd l t) ≤ f*μ^3) :
    let I := Icc (0:ℝ) T
    let r₀ := r*Real.exp (-k*τ)
    let M := g*τ*Real.exp (C*τ)
    let G := (a/r₀+b)*M+f
    ∃ U D : Word → Trace T H,
      (∀ l, U l (leftEndpoint hT) = 0) ∧
      (∀ t l i, IsSpatialWeakDerivative (axis i) (U l t) (U (i::l) t)) ∧
      (∀ t l i, IsSpatialWeakDerivative (axis i) (D l t) (D (i::l) t)) ∧
      (∀ l (t : I), HasDerivWithinAt (traceExtension hT (U l)) (D l t) I t) ∧
      (∀ t : I, D [] t = (∑ i, S.principalOperator t i (U [i] t))+S.lower t (U [] t)+F [] t) ∧
      ∀ N (t : I),
        seedWordPartial (r₀/4) N (fun l => U l t) ≤ M*μ ∧
        seedWordPartial (r₀/4) N (fun l => D l t) ≤ ((g+G*τ)*Real.exp (C*τ))*μ^2 := by
  intro I r₀ M G
  have hτ₀ : 0 ≤ τ := (mul_nonneg hμ.le hT).trans hτ
  have hr₀ : 0 < r₀ := mul_pos hr (Real.exp_pos _)
  have hM : 0 ≤ M := mul_nonneg (mul_nonneg hg hτ₀) (Real.exp_nonneg _)
  have hG : 0 ≤ G := add_nonneg (mul_nonneg (add_nonneg (div_nonneg ha hr₀.le) hb) hM) hf
  let ρ (t : ℝ) := r*Real.exp (-(k*μ)*t)
  let s (t : ℝ) := (r/4)*Real.exp (-(k*μ)*t)
  have hρ (t : I) : 0 < ρ t := mul_pos hr (Real.exp_pos _)
  have hρr (t : I) : ρ t ≤ r := by
    apply mul_le_of_le_one_right hr.le
    exact Real.exp_le_one_iff.mpr (mul_nonpos_of_nonpos_of_nonneg (neg_nonpos.mpr (mul_nonneg hk hμ.le)) t.property.1)
  have hsEq (t : ℝ) : s t = ρ t/4 := by dsimp only [s,ρ]; ring
  have hs (t : I) : 0 < s t := mul_pos (div_pos hr (by norm_num)) (Real.exp_pos _)
  have hsr (t : I) : s t ≤ r := by
    rw [hsEq]
    exact (div_le_self (hρ t).le (by norm_num)).trans (hρr t)
  obtain ⟨U,hU₀,hUW,hUt,hU⟩ := S.exists_seedMean_slowTime_of_source hT hμ hτ hr hk hB₀ hg hC
    hGrowth A B hA₀ hB₁ hA hB F hFW (fun N t => by
      have h := hBudget (hρ t) (hρr t) N t
      exact ⟨h.1,h.2.1,h.2.2.2.2.1⟩)
  let AP (i : Fin 3) (l : Word) : Trace T Op :=
    ⟨fun t => A t i (l.map axis), continuousOn_iff_continuous_restrict.mp (hAc i l)⟩
  let BP (l : Word) : Trace T Op :=
    ⟨fun t => B t (l.map axis), continuousOn_iff_continuous_restrict.mp (hBc l)⟩
  have hA' (i : Fin 3) (t : I) : HasDerivWithinAt (traceExtension hT (AP i []))
      (Ad i [] t) I t := by
    refine (hAd i t).congr_of_mem (fun y hy => ?_) t.property
    simp only [traceExtension,AP,ContinuousMap.coe_mk,projIcc_of_mem hT hy,List.map_nil]
  have hB' (t : I) : HasDerivWithinAt (traceExtension hT (BP []))
      (Bd [] t) I t := by
    refine (hBd t).congr_of_mem (fun y hy => ?_) t.property
    simp only [traceExtension,BP,ContinuousMap.coe_mk,projIcc_of_mem hT hy,List.map_nil]
  have hIC (N : ℕ) : seedWordPartial (r/4) N (fun l => μ⁻¹ • F l (leftEndpoint hT)) ≤ g*μ := by
    rw [seedWordPartial_const_smul,abs_of_pos (inv_pos.mpr hμ)]
    have h := (hBudget (s := r/4) (div_pos hr (by norm_num)) (div_le_self hr.le (by norm_num)) N
      (leftEndpoint hT)).2.2.2.2.1
    exact (mul_le_mul_of_nonneg_left h (inv_nonneg.mpr hμ.le)).trans_eq (by
      field_simp [hμ.ne'] <;> ring)
  have hTame (N : ℕ) (t : I) :
      (∑ i, (s t)⁻¹*∑ m ∈ range (N+1), seedGevreyWeight (s t) m*
        (if m=0 then 0 else coordinateWordSum (fun l : Word => ‖A t i (l.map axis)‖) m)) ≤ k*μ ∧
      seedWordPartial (s t) N (fun l => B t (l.map axis)) ≤ B₀*μ ∧
      ∃ p q d : ℝ, 0 ≤ p ∧ 0 ≤ q ∧
        (∀ i, seedWordPartial (s t) N (fun l => Ad i l t) ≤ p) ∧
        seedWordPartial (s t) N (fun l => Bd l t) ≤ q ∧
        seedWordPartial (s t) N (fun l => Fd l t) ≤ d ∧
        μ⁻¹*((p/(ρ t)+q)*seedWordPartial (ρ t) (N+1) (fun l => U l t)+d) ≤ G*μ^2 := by
    obtain ⟨hp,hq,hda,hdb,_,hdf⟩ := hBudget (hs t) (hsr t) N t
    exact ⟨hp,hq,a*μ^2,b*μ^2,f*μ^3,mul_nonneg ha (sq_nonneg _),mul_nonneg hb (sq_nonneg _),
      hda,hdb,hdf,shiftedMeanSource_mach_le hr₀ (hU (N+1) t).1 hμ ha hb hM (hU (N+1) t).2⟩
  obtain ⟨hDt,hD⟩ := S.seed_mean_timeGevrey_le hT hr hμ (mul_nonneg hk hμ.le)
    (mul_nonneg hB₀ hμ.le) (mul_nonneg hG (sq_nonneg _)) (mul_nonneg hg hμ.le)
    A B hAc hBc hA₀ hB₁ hA hB Ad Bd F Fd U hU₀ hUW hFW hFdw hAdw hBdw hFdt hUt hA' hB' hIC hTame
  let D := slabLinearJetRhs AP BP F U
  have hSame (l : Word) (t : I) : μ • ((μ⁻¹ • D l : Trace T H) t) = D l t := by
    simp only [ContinuousMap.smul_apply,smul_smul,mul_inv_cancel₀ hμ.ne',one_smul]
  refine ⟨U,D,hU₀,hUW,?_,?_,?_,?_⟩
  · intro t l i
    apply slabLinearJetRhs_weakDerivative AP BP F U _ _ hFW hUW t l i
    · intro t i j d u v hv
      change IsSpatialWeakDerivative (axis d) (A t i (j.map axis) u)
        (A t i (axis d::j.map axis) u + A t i (j.map axis) v)
      rw [add_comm]
      exact hA t t.property i (j.map axis) (axis d) hv
    · intro t j d u v hv
      change IsSpatialWeakDerivative (axis d) (B t (j.map axis) u)
        (B t (axis d::j.map axis) u + B t (j.map axis) v)
      rw [add_comm]
      exact hB t t.property (j.map axis) (axis d) hv
  · intro l t
    exact (hDt l t).congr_deriv (hSame l t)
  · intro t
    simp only [D,slabLinearJetRhs_nil,AP,BP,ContinuousMap.coe_mk,List.map_nil,hA₀,hB₁]
  · intro N t
    have hFloor : r₀/4 ≤ s t := by rw [hsEq]; exact div_le_div_of_nonneg_right (hU N t).1 (by norm_num)
    have hTime : μ*(t:ℝ) ≤ τ := (mul_le_mul_of_nonneg_left t.property.2 hμ.le).trans hτ
    refine ⟨(seedWordPartial_mono_radius (div_nonneg hr₀.le (by norm_num))
      ((div_le_self hr₀.le (by norm_num)).trans (hU N t).1) N _).trans (hU N t).2,?_⟩
    have hBound := (hD N t).trans
      (mean_slowTime_mach_bound hμ t.property.1 hTime hg hG hC hGrowth)
    have hRe : seedWordPartial (s t) N (fun l => D l t) =
        μ*seedWordPartial (s t) N (fun l => (μ⁻¹ • D l : Trace T H) t) := by
      calc
        _ = seedWordPartial (s t) N (fun l => μ • ((μ⁻¹ • D l : Trace T H) t)) := by simp only [hSame]
        _ = _ := by rw [seedWordPartial_const_smul,abs_of_pos hμ]
    exact ((seedWordPartial_mono_radius (div_nonneg hr₀.le (by norm_num)) hFloor N _).trans_eq hRe).trans
      ((mul_le_mul_of_nonneg_left hBound hμ.le).trans_eq (by ring))

end ChaplyginBlowup.SymmetricSlabCoefficients
