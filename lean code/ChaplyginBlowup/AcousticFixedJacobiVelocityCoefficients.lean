import ChaplyginBlowup.AcousticPhysicalCoefficientNorms
import ChaplyginBlowup.SmoothBackgroundSobolevTrace
import ChaplyginBlowup.SpatialCoefficientSupBound
import ChaplyginBlowup.SpatialCoefficientTraceAlgebra

/-! The fixed-order material commutators use the actual velocity through
`n+3` bounded spatial derivatives, supplied by the original background. -/

noncomputable section

open Set Filter Finset MeasureTheory ContinuousLinearMap
open scoped ContDiff ENNReal

namespace ChaplyginBlowup.Acoustic

open TimeSobolev

set_option maxHeartbeats 15000000 in
theorem exists_fixedJacobiVelocityCoefficient_bounds (b a₀ : ℕ) :
    ∃ d : ℕ, ∀ {T P : ℝ}, 2 ≤ P → ∀ {n : ℕ}, n < b →
    ∀ {c : SpaceTime → ℝ} {v : SpaceTime → Space},
    let I := Icc (0:ℝ) T
    (∀ t : I, ContDiff ℝ ∞ (fun x => c (t,x))) →
    (∀ t : I, ContDiff ℝ ∞ (fun x => v (t,x))) →
    ∀ (Bg : List Space → Trace T EnergySpace),
    (∀ t, HasSpatialWeakDerivativesTo (b+4) (fun l => Bg l t)) →
    (∀ t, (Bg [] t : Space → AcousticFibre) =ᵐ[volume] fun x => energyPairMap (c (t,x)-1,v (t,x))) →
    (3:ℝ)^(b+3)*‖spatialSobolevTraceSize Bg (b+4)‖ ≤ P^a₀ →
    let V (t : I) (j : Fin 3) (x : Space) := (v (t,x) j : ℂ)
    (∀ t j, ContDiff ℝ ∞ (V t j)) ∧
    (∀ j, HasContinuousBoundedSpatialDerivativesTo (n+3) (fun t => V t j)) ∧
    ∀ j (w : List (Fin 3)), w.length ≤ n+3 → ∀ t x, ‖orderedDerivative (w.map axis) (V t j) x‖ ≤ P^d := by
  obtain ⟨C,hC,hSup⟩ := exists_twoDerivative_spatialCoefficient_sup_bound (E := ℂ)
  obtain ⟨k,hk⟩ := pow_unbounded_of_one_lt (36*C) (by norm_num : (1:ℝ)<2)
  refine ⟨k+a₀,?_⟩
  intro T P hP n hn c v I hc hv Bg hBg hBg₀ hLow V
  let L (j : Fin 3) : AcousticFibre →L[ℝ] ℂ :=
    Complex.ofRealCLM.comp ((EuclideanSpace.proj j).comp (WithLp.sndL 2 ℝ ℝ Space))
  have hL (j : Fin 3) : ‖L j‖ ≤ 1 := by
    apply (L j).opNorm_le_bound zero_le_one
    intro z
    change ‖(z.snd j:ℂ)‖ ≤ 1*‖z‖
    simpa only [Complex.norm_real,one_mul] using
      (PiLp.norm_apply_le z.snd j).trans (WithLp.norm_snd_le (p := 2) (α := ℝ) (β := Space) z)
  let H (t : I) (x : Space) := energyPairMap (c (t,x)-1,v (t,x))
  have hH (t : I) : ContDiff ℝ ∞ (H t) :=
    energyPairMap.contDiff.comp (((hc t).sub contDiff_const).prodMk (hv t))
  have hV (t : I) (j : Fin 3) : ContDiff ℝ ∞ (V t j) := (L j).contDiff.comp (hH t)
  have hCJ : HasContinuousBoundedSpatialDerivativesTo (n+3) H :=
    hasContinuousBoundedSpatialDerivativesTo_of_sobolevTrace (by omega) Bg H hH hBg hBg₀
  let N := (3:ℝ)^(b+4)*‖spatialSobolevTraceSize Bg (b+4)‖
  have hN : 0 ≤ N := by dsimp only [N]; positivity
  have hNP : N ≤ 3*P^a₀ := calc
    N = 3*((3:ℝ)^(b+3)*‖spatialSobolevTraceSize Bg (b+4)‖) := by
      dsimp only [N]
      rw [show b+4 = b+3+1 by omega,pow_succ]
      ring
    _ ≤ _ := mul_le_mul_of_nonneg_left hLow (by norm_num)
  have hWord (j : Fin 3) (t : I) (l : List (Fin 3)) (hl : l.length ≤ b+4) :
      let q := orderedDerivative (l.map axis) (V t j)
      MemLp q 2 (volume : Measure Space) ∧ lpNorm q 2 volume ≤ N := by
    have h := iteratedFDeriv_lpNorm_le_of_smoothSpatialSobolevTrace hl (L j) Bg H hH hBg hBg₀ t
    have h₁ := orderedCoordinate_norm_le_iterated (hV t j) l h.1
    refine ⟨h₁.1,h₁.2.trans (h.2.trans ?_)⟩
    exact mul_le_mul (pow_le_pow_right₀ (by norm_num) hl)
      ((mul_le_mul_of_nonneg_right (hL j) (norm_nonneg (spatialSobolevTraceSize Bg (b+4)))).trans_eq (one_mul _))
      (by positivity) (by positivity)
  refine ⟨hV,fun j => hCJ.map (L j) hH,?_⟩
  intro j w hw t x
  let f := orderedDerivative (w.map axis) (V t j)
  have hf : ContDiff ℝ ∞ f :=
    contDiffOn_univ.mp (orderedDerivative_contDiffOn isOpen_univ (w.map axis) (hV t j).contDiffOn)
  have hInner (l : List (Fin 3)) (hl : l.length ≤ 2) :
      MemLp (Sobolev.coordinateJet f l) 2 (volume : Measure Space) ∧
        lpNorm (Sobolev.coordinateJet f l) 2 volume ≤ N := by
    rw [Sobolev.coordinateJet,← orderedDerivative_append_eq,← List.map_append]
    exact hWord j t (l++w) (by simp only [List.length_append]; omega)
  have h := hSup hf (hInner [] (by simp)).1 (fun i => (hInner [i] (by simp)).1)
    (fun i => (hInner [i,i] (by simp)).1) x
  have h₀ : lpNorm f 2 volume ≤ N := (hInner [] (by simp)).2
  calc
    ‖f x‖ ≤ C*∑ i : Fin 3, (lpNorm f 2 volume+2*lpNorm (Sobolev.coordinateJet f [i]) 2 volume+
        lpNorm (Sobolev.coordinateJet f [i,i]) 2 volume) := h
    _ ≤ C*∑ _i : Fin 3, (N+2*N+N) := mul_le_mul_of_nonneg_left
      (Finset.sum_le_sum fun i _ => add_le_add (add_le_add h₀
        (mul_le_mul_of_nonneg_left (hInner [i] (by simp)).2 (by norm_num))) (hInner [i,i] (by simp)).2) hC.le
    _ = 12*C*N := by simp only [sum_const,card_univ,Fintype.card_fin,nsmul_eq_mul]; ring
    _ ≤ 12*C*(3*P^a₀) := mul_le_mul_of_nonneg_left hNP (by positivity)
    _ = (36*C)*P^a₀ := by ring
    _ ≤ P^k*P^a₀ := mul_le_mul_of_nonneg_right (hk.le.trans (pow_le_pow_left₀ zero_le_two hP k))
      (pow_nonneg (zero_le_two.trans hP) _)
    _ = _ := (pow_add _ _ _).symm

end ChaplyginBlowup.Acoustic
