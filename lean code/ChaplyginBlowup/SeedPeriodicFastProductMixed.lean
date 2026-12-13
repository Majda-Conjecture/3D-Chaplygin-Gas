import ChaplyginBlowup.SeedPeriodicProductOperatorNorm
import ChaplyginBlowup.SeedTransverseMixedAdvection
import ChaplyginBlowup.SeedScalarRemainderCoefficientGrades

/-! Bound a whole fast product before averaging. All angle derivatives
fall on the two periodic fields. The phase normal enters as a
space-time multiplier after the bilinear estimate. -/
noncomputable section
open Set ContinuousLinearMap
open scoped ContDiff
namespace ChaplyginBlowup.Seed
open Acoustic

private theorem smooth_bilinear_pair {E F G : Type} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [NormedAddCommGroup F] [NormedSpace ℝ F] [NormedAddCommGroup G] [NormedSpace ℝ G]
    (P : E →L[ℝ] F →L[ℝ] G) {s : Set (SpaceTime × ℝ)} {u : SpaceTime × ℝ → E}
    {v : SpaceTime × ℝ → F} (su : ContDiffOn ℝ ∞ u s) (sv : ContDiffOn ℝ ∞ v s) :
    ContDiffOn ℝ ∞ (fun x => P (u x) (v x)) s :=
  (P.contDiff.comp_contDiffOn su).clm_apply sv

set_option synthInstance.maxSize 512 in
set_option maxHeartbeats 1200000 in
theorem periodic_fast_product_mixed {T R D M A B : ℝ} (hT : 0 < T) (hR : 0 ≤ R)
    (hD : 0 ≤ D) (hM : 0 ≤ M) (hA : 0 ≤ A) (hB : 0 ≤ B)
    (t : Icc (0:ℝ) T) (i j : ℕ) (θ : ℝ) (m : SpaceTime → Space) (U V : SoundProfile) :
    let S := Icc (0:ℝ) T ×ˢ (univ : Set Space)
    let Ω := S ×ˢ (univ : Set ℝ)
    let d (k : ℕ) := List.replicate k ((1,0):SpaceTime)
    let α (k : ℕ) := List.replicate k ((0,1):SpaceTime × ℝ)
    let W (k : ℕ) := D^k*(k.factorial:ℝ)^2
    let price := 3*((2:ℝ)^i*periodicFastProductNorm*A*B)
    ContDiffOn ℝ ∞ m S → ContDiffOn ℝ ∞ U Ω → ContDiffOn ℝ ∞ V Ω →
    (∀ k ≤ i, SpatialGevreySup (fun x => orderedDerivativeWithin S (d k) m (t,x)) M R) →
    (∀ n ≤ j, ∀ k ≤ i, SpatialGevreySup (fun x => orderedDerivativeWithin S (d k)
       (fun z => orderedDerivativeWithin Ω (α n) U (z,θ)) (t,x)) (A*W n) R) →
    (∀ n ≤ j, ∀ k ≤ i, SpatialGevreyL2 (fun x => orderedDerivativeWithin S (d k)
       (fun z => orderedDerivativeWithin Ω (α n) V (z,θ)) (t,x)) (B*W n) R) →
    SpatialGevreyL2 (fun x => orderedDerivativeWithin S (d i)
      (fun z => orderedDerivativeWithin Ω (α j) (fun e => profileFastProduct (m e.1) (U e) (V e)) (z,θ)) (t,x))
      ((2:ℝ)^i*(periodicEvaluationNorm*M*(price*W j))) (2*(2*R)) := by
  intro S Ω d α W price sm su sv gm gu gv
  let ev : Space →L[ℝ] (Space →L[ℝ] SoundState) →L[ℝ] SoundState := ContinuousLinearMap.apply ℝ SoundState
  let Q (e : SpaceTime × ℝ) : Space →L[ℝ] SoundState := periodicFastProductForm (U e) (V e)
  have sq : ContDiffOn ℝ ∞ Q Ω :=
    smooth_bilinear_pair (E := SoundState) (F := SoundState) (G := Space →L[ℝ] SoundState) periodicFastProductForm su sv
  have w₀ : 0 ≤ W j := mul_nonneg (pow_nonneg hD _) (sq_nonneg _)
  have op₀ := periodicFastProductNorm_nonneg
  have p₀ : 0 ≤ price := by dsimp only [price]; positivity
  have radius : R ≤ 2*R := by linarith only [hR]
  have localBound (k : ℕ) (hk : k ≤ i) : SpatialGevreyL2 (fun x => orderedDerivativeWithin S (d k)
      (fun z => orderedDerivativeWithin Ω (α j) Q (z,θ)) (t,x)) (price*W j) (2*R) := by
    have product := uniform_angular_time_product periodicFastProductForm hT hR hD hA hB k j t θ U V su sv
      (fun n hn l hl => gu n hn l (hl.trans hk)) (fun n hn l hl => gv n hn l (hl.trans hk))
    have pow : (2:ℝ)^k ≤ (2:ℝ)^i := pow_le_pow_right₀ (by norm_num) hk
    apply spatialGevreyL2_mono (by positivity) (by positivity) _ le_rfl product
    apply mul_le_mul_of_nonneg_right _ w₀
    change 3*((2:ℝ)^k*periodicFastProductNorm*A*B) ≤ 3*((2:ℝ)^i*periodicFastProductNorm*A*B)
    gcongr
  have result := profile_coefficient_mixed_time_grade (E := Space) (F := Space →L[ℝ] SoundState) (G := SoundState) ev hT (mul_nonneg (by norm_num : (0:ℝ) ≤ 2) hR)
    hM (mul_nonneg p₀ w₀) (μ := 1) zero_le_one le_rfl 0 0 i j t θ m Q sm sq
    (fun k hk => by simpa only [one_pow,mul_one] using spatialGevreySup_mono hM hR le_rfl radius (gm k hk))
    (fun k hk => by simpa only [one_pow,mul_one] using localBound k hk)
  simpa only [S,Ω,d,α,ev,Q,periodicEvaluationNorm,ContinuousLinearMap.apply_apply,periodicFastProductForm_apply,one_pow,mul_one] using result

end ChaplyginBlowup.Seed
