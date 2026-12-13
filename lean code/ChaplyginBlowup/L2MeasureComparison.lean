import Mathlib.MeasureTheory.Function.LpSpace.Basic
import Mathlib.MeasureTheory.Function.LpSeminorm.CompareExp
import Mathlib.Analysis.SpecialFunctions.Pow.NNReal
import Mathlib.Analysis.Normed.Operator.NormedSpace

/-! The same square-integrable representative belongs to either space
when one measure is bounded by a constant times the other. -/

noncomputable section

open Filter MeasureTheory ContinuousLinearMap
open scoped ENNReal

namespace ChaplyginBlowup

set_option maxHeartbeats 1000000 in
theorem exists_L2_measureComparison {A E : Type*} [MeasurableSpace A]
    [NormedAddCommGroup E] [NormedSpace ℝ E] {μ ν : Measure A} {C : ℝ}
    (hC : 0 ≤ C) (hμν : ν ≤ ENNReal.ofReal C • μ) :
    ∃ J : Lp E 2 μ →L[ℝ] Lp E 2 ν, ‖J‖ ≤ Real.sqrt C ∧
      ∀ f : Lp E 2 μ, (J f : A → E) =ᵐ[ν] f := by
  have hAC : ν ≪ μ := Measure.absolutelyContinuous_of_le_smul hμν
  have hL (f : Lp E 2 μ) : MemLp (f : A → E) 2 ν :=
    ((Lp.memLp f).smul_measure ENNReal.ofReal_ne_top).mono_measure hμν
  let map (f : Lp E 2 μ) := (hL f).toLp f
  have hRep (f : Lp E 2 μ) : (map f : A → E) =ᵐ[ν] f := (hL f).coeFn_toLp
  have hSub (f g : Lp E 2 μ) : map (f-g) = map f-map g := by
    apply Lp.ext
    filter_upwards [hRep (f-g),hRep f,hRep g,Lp.coeFn_sub (map f) (map g),
      hAC.ae_le (Lp.coeFn_sub f g)] with x hfg hf hg hMap hDifference
    change map (f-g) x = (map f-map g) x
    rw [hfg,hMap,hDifference,Pi.sub_apply,Pi.sub_apply,hf,hg]
  let addMap : Lp E 2 μ →+ Lp E 2 ν := AddMonoidHom.ofMapSub map hSub
  have hBound (f : Lp E 2 μ) : ‖addMap f‖ ≤ Real.sqrt C*‖f‖ := by
    change ‖map f‖ ≤ _
    apply (ENNReal.ofReal_le_ofReal_iff (by positivity)).mp
    rw [ofReal_norm,ENNReal.ofReal_mul (Real.sqrt_nonneg _),ofReal_norm, Lp.enorm_toLp (hL f),
      Lp.enorm_def]
    calc
      _ ≤ eLpNorm (f : A → E) 2 (ENNReal.ofReal C • μ) := eLpNorm_mono_measure _ hμν
      _ = _ := by
        rw [eLpNorm_smul_measure_of_ne_top (by norm_num),smul_eq_mul,Real.sqrt_eq_rpow,
          ENNReal.ofReal_rpow_of_nonneg hC (by norm_num)]
        norm_num
  let J := addMap.toRealLinearMap (AddMonoidHomClass.continuous_of_bound addMap (Real.sqrt C) hBound)
  exact ⟨J,opNorm_le_bound _ (Real.sqrt_nonneg _) hBound,hRep⟩

end ChaplyginBlowup
