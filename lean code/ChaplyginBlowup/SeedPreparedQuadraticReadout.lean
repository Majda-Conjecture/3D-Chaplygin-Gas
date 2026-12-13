import ChaplyginBlowup.SeedBaseQuadraticDerivatives
import ChaplyginBlowup.SeedGevreySobolevTrace
import ChaplyginBlowup.SoundGradientDivergenceTrace
import ChaplyginBlowup.SoundTimeSpatialJets
import ChaplyginBlowup.SoundSpatialSupremum
import ChaplyginBlowup.Endpoint

/-! The same prepared solution gives the quadratic gradient and divergence
bounds, including the endpoint of the closed time interval. -/

noncomputable section

open Set Filter Finset MeasureTheory
open scoped BoundedContinuousFunction ContDiff

namespace ChaplyginBlowup.Seed

open Acoustic TimeSobolev

private theorem trace_norm_bound_on_closedSlab {E : Type*} [NormedAddCommGroup E]
    {T a : ℝ} (hT : 0 < T) (F : Trace T (Lp E 2 (volume : Measure Space)))
    (hF : ∀ t : Icc (0:ℝ) T, (t:ℝ) < T → ‖F t‖ ≤ a) :
    ∀ t : Icc (0:ℝ) T, ‖F t‖ ≤ a := by
  intro t
  have ht := EndpointState.dense_before_end hT t
  exact closure_minimal (fun s hs => hF s hs) (isClosed_le F.continuous.norm continuous_const) ht

set_option maxHeartbeats 13000000 in
theorem exists_preparedAcoustic_closedQuadratic (b q : ℕ) {r M A a μ₀ : ℝ}
    (hr : 0 < r) (hM : 0 < M) (hA : 0 < A) (ha : 0 < a) (hμ₀ : 0 < μ₀) :
    ∃ K : ℝ, 0 < K ∧ ∀ {T μ : ℝ} (hT : 0 < T), 0 < μ → μ ≤ μ₀ →
      ∀ (v : ℝ → Space → Space) (c : ℝ → Space → ℝ), SoundEquations v c T →
      let I := Icc (0:ℝ) T
      ∀ (Z : List (Fin 3) → Trace T (Space →ᵇ AcousticFibre))
        (V D : List (Fin 3) → Trace T (HilbertSpatialL2 AcousticFibre)),
        (∀ t : I, ∀ x, v t x = (Z [] t x).snd ∧ c t x = 1+(Z [] t x).fst ∧ a ≤ c t x) →
        (∀ l t x, HasFDerivAt (Z l t : Space → AcousticFibre)
          (soundSpatialDifferential (fun i => Z (i::l) t x)) x) →
        (∀ l t, (V l t : Space → AcousticFibre) =ᵐ[volume] Z l t) →
        (∀ l t, (D l t : Space → AcousticFibre) =ᵐ[volume]
          fun x => soundPhysicalRHS l (fun j => Z j t x)) →
        (∀ l, ∃ F : I → (Space →ᵇ AcousticFibre),
          (∀ t x, F t x = soundPhysicalRHS l (fun j => Z j t x)) ∧
          ∀ t : I, HasDerivWithinAt (traceExtension hT.le (Z l)) (F t) I t) →
        (∀ t N, gevreyPartialNorm b N r (fun l => V l t) ≤ M*μ ∧
          gevreyPartialNorm b N r (fun l => D l t) ≤ A*μ^2) →
        ∃ (G : List (Fin 3) → Trace T (HilbertSpatialL2 Space))
          (Q : List (Fin 3) → Trace T (HilbertSpatialL2 ℝ)),
          (∀ l t, (G l t : Space → Space) =ᵐ[volume] orderedDerivative (l.map axis) (gradient (c t))) ∧
          (∀ l t, (Q l t : Space → ℝ) =ᵐ[volume] orderedDerivative (l.map axis) (divergence (v t))) ∧
          ∀ l : List (Fin 3), l.length ≤ q → ‖G l‖ ≤ K*μ^2 ∧ ‖Q l‖ ≤ K*μ^2 := by
  obtain ⟨L,hL,hWord⟩ := exists_gevrey_coordinateWord_uniform b (q+2) hr
  obtain ⟨B,hB,hEmbed⟩ := exists_smooth_soundField_bound_of_jets (fun (i : Fin 3) l => i::l)
  let m₀ := L*M
  let m₁ := L*A
  let m₂ := 12*B*m₀
  have h₀ : 0 ≤ m₀ := mul_nonneg hL.le hM.le
  have h₁ : 0 ≤ m₁ := mul_nonneg hL.le hA.le
  have h₂ : 0 ≤ m₂ := mul_nonneg (mul_nonneg (by norm_num) hB.le) h₀
  obtain ⟨K,hK,hRate⟩ := exists_soundPrepared_spatialQuadraticRates q ha hμ₀ h₂ h₀ h₁
  refine ⟨K,hK,?_⟩
  intro T μ hT hμ hμB v c hEq I Z V D hState hSpace hV hD hTime hGevrey
  choose F hF hFt using hTime
  have hVF (l : List (Fin 3)) (hl : l.length ≤ q+2) (t : I) : ‖V l t‖ ≤ m₀*μ :=
    (hWord (mul_nonneg hM.le hμ.le) _ (fun N => (hGevrey t N).1) l hl).trans_eq (by dsimp only [m₀]; ring)
  have hDF (l : List (Fin 3)) (hl : l.length ≤ q+2) (t : I) : ‖D l t‖ ≤ m₁*μ^2 :=
    (hWord (mul_nonneg hA.le (sq_nonneg μ)) _ (fun N => (hGevrey t N).2) l hl).trans_eq (by dsimp only [m₁]; ring)
  have hPoint (l : List (Fin 3)) (hl : l.length ≤ q) (t : I) (x : Space) : ‖Z l t x‖ ≤ m₂*μ := by
    have hSpatial (j : List (Fin 3)) (i : Fin 3) (y : Space) :
        fderiv ℝ (Z j t : Space → AcousticFibre) y (axis i) = Z (i::j) t y := by
      rw [(hSpace j t y).fderiv,soundSpatialDifferential_axis]
    have h := hEmbed (fun j => (Z j t : Space → AcousticFibre))
      (fun j => soundSpatialJets_contDiff _ (fun k y => hSpace k t y) j)
      hSpatial (fun j => V j t) (fun j => hV j t) l x
    refine h.trans ?_
    have hTerms (i : Fin 3) : ‖V l t‖ + 2*‖V (i::l) t‖ + ‖V (i::i::l) t‖ ≤ 4*(m₀*μ) := by
      have hZero := hVF l (by omega) t
      have hOne := hVF (i::l) (by simpa only [List.length_cons] using Nat.succ_le_succ (hl.trans (Nat.le_succ q))) t
      have hTwo := hVF (i::i::l) (by simpa only [List.length_cons] using Nat.succ_le_succ (Nat.succ_le_succ hl)) t
      linarith only [hZero,hOne,hTwo]
    exact (mul_le_mul_of_nonneg_left (Finset.sum_le_sum fun i _ => hTerms i) hB.le).trans_eq (by
      simp only [sum_const,card_univ,Fintype.card_fin,nsmul_eq_mul,Nat.cast_ofNat,m₂]
      ring)
  obtain ⟨G,Q,hG,hQ⟩ := exists_soundGradientDivergence_traces Z V hSpace hV
    (fun t => c t) (fun t => v t) (fun t x => ⟨(hState t x).2.1,(hState t x).1⟩)
  have hRates (l : List (Fin 3)) (hl : l.length ≤ q) (t : I) (ht : (t:ℝ) < T) :
      ‖G l t‖ ≤ K*μ^2 ∧ ‖Q l t‖ ≤ K*μ^2 := by
    let s : ℝ := t
    have hs : s ∈ Ico 0 T := ⟨t.property.1,ht⟩
    let P := WithLp.fstL 2 ℝ ℝ Space
    let R := WithLp.sndL 2 ℝ ℝ Space
    have hDer (x : Space) : derivWithin (fun t => v t x) (Ici 0) s = (F [] t x).snd ∧
        derivWithin (fun t => c t x) (Ici 0) s = (F [] t x).fst := by
      exact ⟨soundTrace_projected_rightDerivative hT (Z []) (F []) (hFt []) R v 0
          (fun a x => by simpa only [zero_add,WithLp.sndL_apply,R] using (hState a x).1) hs x,
        soundTrace_projected_rightDerivative hT (Z []) (F []) (hFt []) P c 1
          (fun a x => (hState a x).2.1) hs x⟩
    have hRate' := hRate hμ hμB hs v c hEq (fun x => (hState t x).2.2)
      (fun l x => Z l t x) (fun l x => F l t x) (fun l => V l t) (fun l => D l t)
      (fun l x => hSpace l t x) (fun l x => hasFDerivAt_soundTimeJet_spatial hT Z F hSpace hFt l t x)
      (fun l => hV l t) (fun l => (hD l t).trans (Eventually.of_forall fun x => (hF l t x).symm))
      (fun x => ⟨(hState t x).1,(hState t x).2.1⟩) hDer
      (fun l hl x => hPoint l hl t x) (fun l hl => hVF l (by omega) t) (fun l hl => hDF l (by omega) t) l hl
    have hGn : ‖G l t‖ = lpNorm (orderedDerivative (l.map axis) (gradient (c s))) 2 volume := by
      rw [Lp.norm_def,eLpNorm_congr_ae (hG l t),toReal_eLpNorm hRate'.1.1.1]
    have hQn : ‖Q l t‖ = lpNorm (orderedDerivative (l.map axis) (divergence (v s))) 2 volume := by
      rw [Lp.norm_def,eLpNorm_congr_ae (hQ l t),toReal_eLpNorm hRate'.2.1.1]
    exact ⟨hGn.trans_le hRate'.1.2,hQn.trans_le hRate'.2.2⟩
  refine ⟨G,Q,hG,hQ,fun l hl => ?_⟩
  have hKμ : 0 ≤ K*μ^2 := mul_nonneg hK.le (sq_nonneg μ)
  exact ⟨(ContinuousMap.norm_le _ hKμ).mpr (trace_norm_bound_on_closedSlab hT (G l)
      (fun t ht => (hRates l hl t ht).1)),
    (ContinuousMap.norm_le _ hKμ).mpr (trace_norm_bound_on_closedSlab hT (Q l)
      (fun t ht => (hRates l hl t ht).2))⟩

end ChaplyginBlowup.Seed
