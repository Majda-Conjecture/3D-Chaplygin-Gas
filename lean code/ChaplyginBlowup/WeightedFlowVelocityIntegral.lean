import ChaplyginBlowup.WeightedPhysicalSobolevFlowInput
import ChaplyginBlowup.SoundProfileMeanInverseBaseBudget

/-! Bound the velocity integrals of the complete weighted flow at their
actual derivative orders using the same physical Sobolev trace. -/

noncomputable section

open Set Filter MeasureTheory Finset
open scoped ContDiff

namespace ChaplyginBlowup.Acoustic

open TimeSobolev DerivativeWeight

set_option maxHeartbeats 9000000 in
theorem completeFlow_velocityIntegral_le_of_soundTrace
    {T a R H A K : ℝ} (hT : 0 < T) (ha : 0 ≤ a) (ha' : a ≤ (3:ℝ)/2) (hR : 1 ≤ R)
    (hH : 0 ≤ H) (hA : 0 ≤ A) (hK : 1 ≤ K) (r : ℕ)
    (v : SpaceTime → Space) (U : List Space → Trace T EnergySpace)
    (u : Icc (0:ℝ) T → Space → AcousticFibre) (hu : ∀ t, Continuous (u t))
    (hU : ∀ n t, HasSpatialWeakDerivativesTo n (fun l => U l t))
    (hRep : ∀ t, (U [] t : Space → AcousticFibre) =ᵐ[volume] fun x => conjugatingWeight a R x • u t x)
    (hVel : ∀ (t : Icc (0:ℝ) T) x, (u t x).snd = v (t,x))
    (hSob : ∀ n, ‖spatialSobolevTraceSize U n‖ ≤ H*weight n A K) :
    let I := Icc (0:ℝ) T
    let μ := densityMeasure fun x => (conjugatingWeight a R x)^2
    let L := WithLp.sndL 2 ℝ ℝ Space
    let M (n : ℕ) := (3:ℝ)^n*((2:ℝ)^(n+4*(n+1)^3)*((2:ℝ)^n*(‖L‖*(H*weight n A K))))
    let D (t : ℝ) := ∑ j : Fin r, lpNorm (iteratedFDeriv ℝ (j.val+1) (fun x => v (t,x))) 2 μ
    (∫ t in I, D t) ≤ T*((r:ℝ)*M r) := by
  intro I μ L M D
  have hM (n : ℕ) : 0 ≤ M n := by dsimp only [M]; unfold weight; positivity
  have hMono (j k : ℕ) (hj : j ≤ k) : M j ≤ M k := by
    have hThree := pow_le_pow_right₀ (by norm_num : (1:ℝ) ≤ 3) hj
    have hTwo := pow_le_pow_right₀ (by norm_num : (1:ℝ) ≤ 2) hj
    have hDeg : j+4*(j+1)^3 ≤ k+4*(k+1)^3 := by gcongr
    have hPow := pow_le_pow_right₀ (by norm_num : (1:ℝ) ≤ 2) hDeg
    have hWt := weight_mono_order hA hK hj
    dsimp only [M]
    gcongr <;> unfold weight <;> positivity
  have hCap (t : ℝ) (ht : t ∈ I) : D t ≤ (r:ℝ)*M r := by
    let s : I := ⟨t,ht⟩
    have hvread : (fun x => L (u s x)) = fun x => v (t,x) := funext (hVel s)
    have hOne (j : Fin r) : lpNorm (iteratedFDeriv ℝ (j.val+1) (fun x => v (t,x))) 2 μ ≤ M r := by
      obtain ⟨_,hNorm⟩ := weightedPhysicalJetBounds_of_projectedSoundTrace ha ha' hR L U hU u hu hRep (j.val+1) s
      rw [hvread] at hNorm
      have hj : j.val+1 ≤ r := j.isLt
      apply le_trans hNorm (le_trans ?_ (hMono _ _ hj))
      dsimp only [M]
      have hh := hSob (j.val+1)
      gcongr
    calc
      _ ≤ ∑ _j : Fin r, M r := sum_le_sum fun j _ => hOne j
      _ = _ := by simp only [sum_const,card_univ,Fintype.card_fin,nsmul_eq_mul]
  have hf : 0 ≤ᵐ[volume.restrict I] D := Eventually.of_forall fun t => sum_nonneg (fun _ _ => lpNorm_nonneg)
  have hg : Integrable (fun _ : ℝ => (r:ℝ)*M r) (volume.restrict I) :=
    integrableOn_const isCompact_Icc.measure_ne_top
  have hAE : D ≤ᵐ[volume.restrict I] fun _ : ℝ => (r:ℝ)*M r :=
    (ae_restrict_iff' measurableSet_Icc).mpr (Eventually.of_forall hCap)
  refine (integral_mono_of_nonneg hf hg hAE).trans_eq ?_
  rw [setIntegral_const,Real.volume_real_Icc_of_le hT.le,sub_zero,smul_eq_mul]

end ChaplyginBlowup.Acoustic
