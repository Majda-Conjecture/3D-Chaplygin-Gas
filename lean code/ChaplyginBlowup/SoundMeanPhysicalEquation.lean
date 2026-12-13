import ChaplyginBlowup.SoundMeanEnergy
import ChaplyginBlowup.SoundSlabPhysicalJetRecovery

/-! The zero-data Hilbert solution satisfies the same physical equation
everywhere on the closed slab, including its one-sided time derivatives. -/

noncomputable section

open Set Filter Finset MeasureTheory ContinuousLinearMap
open scoped ContDiff BoundedContinuousFunction RealInnerProductSpace

namespace ChaplyginBlowup.Acoustic

open TimeSobolev

local notation "H" => HilbertSpatialL2 AcousticFibre
local notation "Cᵇ" => (Space →ᵇ AcousticFibre)
local notation "Word" => List (Fin 3)

set_option maxHeartbeats 7200000 in
theorem exists_soundMean_physicalEquation {T : ℝ} (hT : 0 ≤ T)
    (S : SymmetricSlabCoefficients T AcousticFibre)
    (X : ℝ → Space → AcousticFibre) (hX : ∀ t, ContDiff ℝ 1 (X t))
    (hA : ∀ t i x, S.principal t i x = soundPrincipal (axis i) (X t x))
    (hB : ∀ t (u : H), (S.lower t u : Space → AcousticFibre) =ᵐ[volume]
      fun x => linearSoundLowerFromSpatialDerivative (fderiv ℝ (X t) x) (u x))
    (V D : Word → Trace T H) (F : Trace T H) (f : Trace T Cᵇ)
    (hF : ∀ t, (F t : Space → AcousticFibre) =ᵐ[volume] f t)
    (hStart : V [] (leftEndpoint hT) = 0)
    (hV : ∀ t l i, IsSpatialWeakDerivative (axis i) (V l t) (V (i::l) t))
    (hD : ∀ t l i, IsSpatialWeakDerivative (axis i) (D l t) (D (i::l) t))
    (hDt : ∀ l (t : Icc (0:ℝ) T), HasDerivWithinAt (traceExtension hT (V l))
      (D l t) (Icc 0 T) t)
    (hEq : ∀ t : Icc (0:ℝ) T, D [] t =
      (∑ i, S.principalOperator t i (V [i] t))+S.lower t (V [] t)+F t) :
    let I := Icc (0:ℝ) T
    ∃ Z W : Word → Trace T Cᵇ,
      (∀ l t, (V l t : Space → AcousticFibre) =ᵐ[volume] Z l t) ∧
      (∀ l t, (D l t : Space → AcousticFibre) =ᵐ[volume] W l t) ∧
      (∀ l t x, HasFDerivAt (Z l t : Space → AcousticFibre)
        (soundSpatialDifferential (fun i => Z (i::l) t x)) x) ∧
      (∀ l t x, HasFDerivAt (W l t : Space → AcousticFibre)
        (soundSpatialDifferential (fun i => W (i::l) t x)) x) ∧
      (∀ l (t : I), HasDerivWithinAt (traceExtension hT (Z l)) (W l t) I t) ∧
      (∀ x, Z [] (leftEndpoint hT) x = 0) ∧
      ∀ (t : I) (x : Space),
        W [] t x = (∑ i, soundPrincipal (axis i) (X t x) (Z [i] t x)) +
          linearSoundLowerFromSpatialDerivative (fderiv ℝ (X t) x) (Z [] t x)+f t x := by
  intro I
  obtain ⟨Z,W,hZ,hW,hZx,hWx,hWt⟩ := exists_soundSlab_physicalTimeJets hT V D hV hD hDt
  refine ⟨Z,W,hZ,hW,hZx,hWx,hWt,?_,?_⟩
  · intro x
    have h := hZ [] (leftEndpoint hT)
    rw [hStart] at h
    exact congrFun (Measure.eq_of_ae_eq (h.symm.trans (Lp.coeFn_zero AcousticFibre 2 volume))
      (Z [] (leftEndpoint hT)).continuous continuous_const) x
  · intro t x
    let P (i : Fin 3) := S.principalOperator t i (V [i] t)
    let p (i : Fin 3) (y : Space) := soundPrincipal (axis i) (X t y) (Z [i] t y)
    let Q := S.lower t (V [] t)
    let q (y : Space) := linearSoundLowerFromSpatialDerivative (fderiv ℝ (X t) y) (Z [] t y)
    have hP (i : Fin 3) : (P i : Space → AcousticFibre) =ᵐ[volume] p i := by
      have h := spatialCoefficientL2_ae (S.principalMemLp t i) (V [i] t)
      filter_upwards [h,hZ [i] t] with y hy hzy
      change (P i) y = S.principal t i y (V [i] t y) at hy
      change (P i) y = p i y
      rw [hy,hA,hzy]
    have hPs (s : Finset (Fin 3)) : ((∑ i ∈ s, P i) : H) =ᵐ[volume] fun y => ∑ i ∈ s, p i y := by
      induction s using Finset.induction_on with
      | empty =>
        simp only [Finset.sum_empty]
        exact Lp.coeFn_zero AcousticFibre 2 volume
      | insert i s hi ih =>
        simp only [Finset.sum_insert hi]
        filter_upwards [Lp.coeFn_add (P i) (∑ j ∈ s, P j),hP i,ih] with y hy h₁ h₂
        exact hy.trans (congrArg₂ (·+·) h₁ h₂)
    have hQ : (Q : Space → AcousticFibre) =ᵐ[volume] q := by
      filter_upwards [hB t (V [] t),hZ [] t] with y hy hzy
      exact hy.trans (congrArg (linearSoundLowerFromSpatialDerivative (fderiv ℝ (X t) y)) hzy)
    have hAe : (W [] t : Space → AcousticFibre) =ᵐ[volume]
        fun y => (∑ i, p i y)+q y+f t y := by
      have he : D [] t = (∑ i, P i)+Q+F t := hEq t
      have hDS := hW [] t
      rw [he] at hDS
      filter_upwards [hDS,Lp.coeFn_add ((∑ i, P i)+Q) (F t),Lp.coeFn_add (∑ i, P i) Q,
        hPs univ,hQ,hF t] with y h₁ h₂ h₃ h₄ h₅ h₆
      rw [← h₁,h₂,Pi.add_apply,h₃,Pi.add_apply,h₄,h₅,h₆]
    have hp (i : Fin 3) : Continuous (p i) :=
      ((soundPrincipal (axis i)).continuous.comp (hX t).continuous).clm_apply (Z [i] t).continuous
    have hq : Continuous q :=
      (linearSoundLowerFromSpatialDerivative.continuous.comp ((hX t).continuous_fderiv one_ne_zero)).clm_apply
        (Z [] t).continuous
    exact congrFun (Measure.eq_of_ae_eq hAe (W [] t).continuous
      (((continuous_finsetSum _ fun i _ => hp i).add hq).add (f t).continuous)) x

end ChaplyginBlowup.Acoustic
