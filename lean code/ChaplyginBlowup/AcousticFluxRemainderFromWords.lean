import ChaplyginBlowup.AcousticFluxRemainderTimeBound
import ChaplyginBlowup.SmoothSpatialL2Jets

/-! Supply the lower flux estimate with the coordinate words of its
actual coefficient and the joint representatives of the field. -/

noncomputable section
open Set Filter MeasureTheory
open scoped ContDiff ENNReal
namespace ChaplyginBlowup.Acoustic

open TimeSobolev

set_option maxHeartbeats 1800000 in
/-- Realize the actual smooth scalar coefficient as a finite weak jet,
retaining the separate fixed-low and current-order coordinate bounds. -/
theorem exists_smoothScalarCoefficient_weakWords_with_bounds
    {f : Space → ℝ} (hf : ContDiff ℝ ∞ f) {b m : ℕ} (hb : b ≤ m) {A₀ A₁ : ℝ}
    (hLow : ∀ w : List (Fin 3), w.length ≤ b → lpNorm (orderedDerivative (w.map axis) f) 2 volume ≤ A₀)
    (hHigh : ∀ w : List (Fin 3), w.length ≤ m →
      MemLp (orderedDerivative (w.map axis) f) 2 (volume : Measure Space) ∧
        lpNorm (orderedDerivative (w.map axis) f) 2 volume ≤ A₁) :
    ∃ A : List Space → HilbertSpatialL2 ℝ,
      (∀ l, l.length ≤ m → (A l : Space → ℝ) =ᵐ[volume] orderedDerivative l f) ∧
      HasSpatialWeakDerivativesTo m A ∧
      (∀ k ≤ b, spatialWordMaximum A k ≤ A₀) ∧
      (∀ k ≤ m, spatialWordMaximum A k ≤ A₁) := by
  obtain ⟨A,hA,hAd⟩ := exists_smoothSpatialL2Jets hf m (fun w hw => (hHigh w hw).1)
  have hNorm (w : List (Fin 3)) (hw : w.length ≤ m) :
      ‖A (w.map axis)‖ = lpNorm (orderedDerivative (w.map axis) f) 2 volume := by
    have hl : (w.map axis).length ≤ m := by simpa only [List.length_map] using hw
    rw [Lp.norm_def,eLpNorm_congr_ae (hA _ hl),toReal_eLpNorm (hHigh w hw).1.1]
  refine ⟨A,hA,fun l d hl => hAd l hl d,?_,?_⟩
  · intro k hk
    apply Finset.sup'_le
    intro w _
    have hLen : (List.ofFn w).length ≤ b := by simpa only [List.length_ofFn] using hk
    rw [hNorm _ (hLen.trans hb)]
    exact hLow _ hLen
  · intro k hk
    apply Finset.sup'_le
    intro w _
    have hLen : (List.ofFn w).length ≤ m := by simpa only [List.length_ofFn] using hk
    rw [hNorm _ hLen]
    exact (hHigh _ hLen).2

set_option maxHeartbeats 1800000 in
/-- Bound one component of the actual flux remainder using the smooth
coefficient's shifted coordinate words and the lower field words. -/
theorem exists_weakFluxDerivativeRemainder_L2_bound_of_contDiffOne_words :
    ∃ C : ℝ, 0 < C ∧
    ∀ {T A₀ A₁ : ℝ} (hT : 0 ≤ T) {n b : ℕ} (hb : 5 ≤ b) (hbn : b ≤ n)
      (J : Fin (n+1) → Fin 3) (d : Fin 3) (a : SpaceTime → ℝ) (aFar : ℝ)
      (u : List Space → SpaceTime → ℝ) (U : List Space → TimeL2 T (HilbertSpatialL2 ℝ)),
    let τ := timeMeasure T
    let μ := τ.prod (volume : Measure Space)
    let R := weakFluxDerivativeRemainder J (axis d) a u
    (∀ k : List Space, k.length ≤ n+2 → ContDiffOn ℝ 1
      (orderedDerivative (k.map fun d => ((0,d) : SpaceTime)) a) (Prod.fst ⁻¹' Ioo 0 T)) →
    (∀ t : Icc (0:ℝ) T, ContDiff ℝ ∞ (fun x => a (t,x))) →
    HasTimeL2SpatialWeakDerivativesTo n U →
    (∀ᵐ t ∂τ, ∀ l : List (Fin 3), l.length ≤ n →
      (U (l.map axis) t : Space → ℝ) =ᵐ[volume] fun x => u (l.map axis) (t,x)) →
    (∀ l : List (Fin 3), l.length ≤ n → AEStronglyMeasurable (u (l.map axis)) μ) →
    0 < A₀ → 0 ≤ A₁ →
    (∀ t : Icc (0:ℝ) T, let F (w : List (Fin 3)) :=
        orderedDerivative (w.map axis) (fun x => a (t,x)-aFar)
      (∀ w, w.length ≤ b → lpNorm (F w) 2 volume ≤ A₀) ∧
      ∀ w, w.length ≤ n+2 → MemLp (F w) 2 (volume : Measure Space) ∧ lpNorm (F w) 2 volume ≤ A₁) →
    MemLp R 2 μ ∧ lpNorm R 2 μ ≤ (2:ℝ)^(n+2)*C*
      (A₁*‖timeSpatialWordControl U b‖+A₀*‖timeSpatialWordControl U n‖) := by
  obtain ⟨C,hC,hR⟩ := exists_weakFluxDerivativeRemainder_L2_bound_of_finite_coefficients
  refine ⟨C,hC,?_⟩
  intro T A₀ A₁ hT n b hb hbn J d a aFar u U τ μ R ha haS hU hRep hMeas hA₀ hA₁ hWords
  let I := Icc (0:ℝ) T
  let p := projIcc 0 T hT
  let F (t : I) (x : Space) := a (t,x)-aFar
  have hSmooth (t : I) : ContDiff ℝ ∞ (F t) := (haS t).sub contDiff_const
  choose A hA hAd hLow hHigh using fun t : I => exists_smoothScalarCoefficient_weakWords_with_bounds
    (hSmooth t) (hbn.trans (Nat.le_add_right n 2)) (hWords t).1 (hWords t).2
  refine hR hb hbn J d a aFar u U (fun t => A (p t))
    (fun k hk => (ha k hk.le).differentiableOn (by norm_num))
    (fun t ht => haS ⟨t,Ioo_subset_Icc_self ht⟩) hU hRep
    (weakFluxDerivativeRemainder_aestronglyMeasurable_of_continuous_words J d
      (fun k hk => (ha k hk).continuousOn) u hMeas) hA₀ hA₁ ?_
  have hTime : ∀ᵐ t ∂τ, t ∈ Ioo (0:ℝ) T := by
    change ∀ᵐ t ∂timeMeasure T, t ∈ Ioo (0:ℝ) T
    rw [timeMeasure,← restrict_Ioo_eq_restrict_Ioc]
    exact ae_restrict_mem measurableSet_Ioo
  filter_upwards [hTime] with t ht
  let s : I := ⟨t,Ioo_subset_Icc_self ht⟩
  have hs : p t = s := projIcc_of_mem hT s.property
  rw [hs]
  exact ⟨hA s,hAd s,hLow s,hHigh s⟩


theorem exists_weakFluxDerivativeRemainder_L2_bound_of_words :
    ∃ C : ℝ, 0 < C ∧
    ∀ {T A₀ A₁ : ℝ} (hT : 0 ≤ T) {n b : ℕ} (hb : 5 ≤ b) (hbn : b ≤ n)
      (J : Fin (n+1) → Fin 3) (d : Fin 3) (a : SpaceTime → ℝ) (aFar : ℝ)
      (u : List Space → SpaceTime → ℝ) (U : List Space → TimeL2 T (HilbertSpatialL2 ℝ)),
    let τ := timeMeasure T
    let μ := τ.prod (volume : Measure Space)
    let R := weakFluxDerivativeRemainder J (axis d) a u
    ContDiffOn ℝ ∞ a (Prod.fst ⁻¹' Ioo 0 T) →
    (∀ t : Icc (0:ℝ) T, ContDiff ℝ ∞ (fun x => a (t,x))) →
    HasTimeL2SpatialWeakDerivativesTo n U →
    (∀ᵐ t ∂τ, ∀ l : List (Fin 3), l.length ≤ n →
      (U (l.map axis) t : Space → ℝ) =ᵐ[volume] fun x => u (l.map axis) (t,x)) →
    (∀ l : List (Fin 3), l.length ≤ n → AEStronglyMeasurable (u (l.map axis)) μ) →
    0 < A₀ → 0 ≤ A₁ →
    (∀ t : Icc (0:ℝ) T, let F (w : List (Fin 3)) :=
        orderedDerivative (w.map axis) (fun x => a (t,x)-aFar)
      (∀ w, w.length ≤ b → lpNorm (F w) 2 volume ≤ A₀) ∧
      ∀ w, w.length ≤ n+2 → MemLp (F w) 2 (volume : Measure Space) ∧ lpNorm (F w) 2 volume ≤ A₁) →
    MemLp R 2 μ ∧ lpNorm R 2 μ ≤ (2:ℝ)^(n+2)*C*
      (A₁*‖timeSpatialWordControl U b‖+A₀*‖timeSpatialWordControl U n‖) := by
  obtain ⟨C,hC,hBound⟩ := exists_weakFluxDerivativeRemainder_L2_bound_of_contDiffOne_words
  refine ⟨C,hC,?_⟩
  intro T A₀ A₁ hT n b hb hbn J d a aFar u U τ μ R ha
  exact hBound hT hb hbn J d a aFar u U (fun k _ =>
    (orderedDerivative_contDiffOn (isOpen_Ioo.preimage continuous_fst) _ ha).of_le (by simp))

end ChaplyginBlowup.Acoustic
