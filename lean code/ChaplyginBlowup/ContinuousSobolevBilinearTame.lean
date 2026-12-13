import ChaplyginBlowup.WeakSobolevTameLeibnizSum
import ChaplyginBlowup.AcousticFiniteProducts
import ChaplyginBlowup.PhysicalVectorSobolevTraceNorm
import ChaplyginBlowup.SoundConservativeSpatialTraceRate
import ChaplyginBlowup.CoherentSpatialTraceJets

/-! Quantitative Sobolev bounds for the actual continuous product trace.
The two endpoint estimates retain one high factor in every Leibniz term. -/

noncomputable section

open Set Filter MeasureTheory ContinuousLinearMap
open scoped ContDiff ENNReal
namespace ChaplyginBlowup.Acoustic

open TimeSobolev

variable {K L : Type*}
  [NormedAddCommGroup K] [InnerProductSpace ℝ K] [CompleteSpace K]
  [NormedAddCommGroup L] [InnerProductSpace ℝ L] [CompleteSpace L]

set_option maxHeartbeats 29000000 in
theorem exists_continuousSobolevBilinear_tame_bound :
    ∃ C : ℝ, 0 < C ∧
      ∀ {T : ℝ} (_hT : 0 ≤ T) {n b mA mU : ℕ}, 3 ≤ b → b ≤ mU → mU ≤ mA →
      ∀ (tailA tailU : List (Fin 3)), n+tailA.length+tailU.length ≤ mU →
      ∀ (a : Icc (0:ℝ) T → Space → K) (A : List Space → Trace T (HilbertSpatialL2 K))
        (U W : List Space → Trace T (HilbertSpatialL2 L)),
      (∀ t, ContDiff ℝ ∞ (a t)) →
      (∀ t, HasSpatialWeakDerivativesTo mA (fun w => A w t)) →
      (∀ t, HasSpatialWeakDerivativesTo mU (fun w => U w t)) →
      (∀ t, HasSpatialWeakDerivativesTo n (fun w => W w t)) →
      (∀ t, (A [] t : Space → K) =ᵐ[volume] a t) →
      ∀ {A₀ U₀ A₁ U₁ : ℝ}, 0 < A₀ → 0 < U₀ →
      (∀ t k, k ≤ b → spatialWordMaximum (fun w => A w t) k ≤ A₀) →
      (∀ t k, k ≤ b → spatialWordMaximum (fun w => U w t) k ≤ U₀) →
      (∀ t k, k ≤ mA → spatialWordMaximum (fun w => A w t) k ≤ A₁) →
      (∀ t k, k ≤ mU → spatialWordMaximum (fun w => U w t) k ≤ U₁) →
      ∀ (P : K →L[ℝ] L →L[ℝ] L),
      let Q (t : Icc (0:ℝ) T) (x : Space) := P (orderedDerivative (tailA.map axis) (a t) x)
      HasContinuousBoundedSpatialDerivativesTo n Q →
      (∀ t, (W [] t : Space → L) =ᵐ[volume] fun x => Q t x (U (tailU.map axis) t x)) →
      ‖spatialSobolevTraceSize W n‖ ≤ (2:ℝ)^(2*n)*C*‖P‖*max (A₁*U₀) (A₀*U₁) := by
  obtain ⟨C,hC,hTame⟩ := exists_tame_spatialLeibnizSum_bound (K := K) (L := L) (E := L)
  refine ⟨C,hC,?_⟩
  intro T hT n b mA mU hb hbU hUA tailA tailU hCount a A U W ha hA hU hW hA₀
    A₀ U₀ A₁ U₁ hApos hUpos hAL hUL hAH hUH P Q hQ hW₀
  let I := Icc (0:ℝ) T
  let B := C*‖P‖*max (A₁*U₀) (A₀*U₁)
  have hA₁ : 0 ≤ A₁ := (spatialWordMaximum_nonneg (fun w => A w (leftEndpoint hT)) 0).trans
    (hAH (leftEndpoint hT) 0 (Nat.zero_le _))
  have hB : 0 ≤ B := mul_nonneg (mul_nonneg hC.le P.opNorm_nonneg)
    ((mul_nonneg hA₁ hUpos.le).trans (le_max_left _ _))
  have hSmooth (t : I) (w : List Space) : ContDiff ℝ ∞ (orderedDerivative w (a t)) :=
    contDiffOn_univ.mp (orderedDerivative_contDiffOn isOpen_univ w (ha t).contDiffOn)
  have hQc (t : I) : ContDiff ℝ ∞ (Q t) := P.contDiff.comp (hSmooth t (tailA.map axis))
  let U' (l : List Space) := U (l++tailU.map axis)
  have hU' (t : I) : HasSpatialWeakDerivativesTo n (fun l => U' l t) := by
    intro w e hw
    have hlen : (w++tailU.map axis).length < mU := by
      simp only [List.length_append,List.length_map]
      omega
    exact hU t (w++tailU.map axis) e hlen
  obtain ⟨M,hM,hMul⟩ := exists_finite_spatialMultiplierTrace Q hQc hQ
  obtain ⟨V,hV,hV₀,hVeq⟩ := exists_trace_spatialJets_of_multiplierTrace Q M hM hMul U' hU'
  have hEq (t : I) (w : List Space) (hw : w.length ≤ n) : W w t = V w t := by
    have he : W [] t = V [] t := Lp.ext ((hW₀ t).trans (hV₀ t).symm)
    exact (hW t).eq_of_base (hV t) he w hw hw
  have hWord (w : List (Fin 3)) (hw : w.length ≤ n) :
      ‖W (w.map axis)‖ ≤ (2:ℝ)^n*B := by
    apply (ContinuousMap.norm_le _ (by positivity)).mpr
    intro t
    rw [hEq t (w.map axis) (by simpa only [List.length_map] using hw),hVeq]
    let N (p : List (Fin 3) × List (Fin 3)) := M (p.1.map axis) t (U' (p.2.map axis) t)
    have hN (p : List (Fin 3) × List (Fin 3)) (hp : p ∈ derivativePartitions w) :
        (N p : Space → L) =ᵐ[volume] fun x =>
          P (orderedDerivative ((p.1++tailA).map axis) (a t) x) (U ((p.2++tailU).map axis) t x) := by
      have hLen := derivativePartitions_length hp
      have h₁ : (p.1.map axis).length ≤ n := by simp only [List.length_map]; omega
      filter_upwards [hM _ h₁ t (U' (p.2.map axis) t)] with x hx
      have hmap := orderedDerivative_map isOpen_univ (p.1.map axis) P
        (hSmooth t (tailA.map axis)).contDiffOn (mem_univ x)
      change orderedDerivative (p.1.map axis) (Q t) x =
        P (orderedDerivative (p.1.map axis) (orderedDerivative (tailA.map axis) (a t)) x) at hmap
      change N p x = _
      rw [hx,hmap,List.map_append,orderedDerivative_append_eq,List.map_append]
    have hTerm := hTame (fun l => orderedDerivative l (a t)) (fun l => A l t) (fun l => U l t)
      (hSmooth t) (fun _ _ _ => rfl) hb hbU hUA
      (fun l hl => (hA t).ae_eq_orderedDerivative_of_smoothBase (ha t) (hA₀ t) l hl)
      (hA t) (hU t) hApos hUpos (hAL t) (hUL t) (hAH t) (hUH t) w tailA tailU (by omega) P N hN
    have hBound : ‖orderedJetProduct (fun l => M l t) (fun l => U' l t) (w.map axis)‖ ≤ (2:ℝ)^w.length*B := by
      simpa only [orderedJetProduct,derivativePartitions_map,List.map_map,Function.comp_def,N,B] using hTerm
    exact hBound.trans (mul_le_mul_of_nonneg_right (pow_le_pow_right₀ (by norm_num) hw) hB)
  have hOut := spatialSobolevTraceSize_le_of_wordBounds n W (by positivity : 0 ≤ (2:ℝ)^n*B)
    (fun k hk w => hWord (List.ofFn w) (by simpa only [List.length_ofFn] using hk))
  refine hOut.trans_eq ?_
  rw [show 2*n = n+n by omega,pow_add]
  dsimp only [B]
  ring

end ChaplyginBlowup.Acoustic
