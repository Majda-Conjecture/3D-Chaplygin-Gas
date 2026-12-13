import ChaplyginBlowup.SeedPreparedVelocityAllTimeSup
import ChaplyginBlowup.SeedPreparedNormalAllTime
import ChaplyginBlowup.SeedPhaseProjectionAllTime

/-! All prescribed Eulerian time derivatives of the coefficient in the
actual transverse transport equation retain the small velocity-Jacobian factor. -/
noncomputable section
open Set ContinuousLinearMap
open scoped ContDiff
namespace ChaplyginBlowup.Seed
open Acoustic
local notation "Op" => (Space →L[ℝ] Space)

set_option synthInstance.maxSize 256 in
set_option maxHeartbeats 4600000 in
theorem PreparedFiniteSeedHistory.ray_coefficient_time_grades (n : ℕ)
    {speed A Q At Qt B R P r M Mt : ℝ} (hB : 0 ≤ B) (hR : 0 < R) (hP : 1 ≤ P)
    (hr : 0 < r) (hM : 0 < M) (hMt : 0 < Mt) :
    ∃ H D : ℝ, 0 < H ∧ 0 < D ∧ ∀ {X τ μ : ℝ}, 0 < τ → 0 < μ → μ ≤ 1 →
      ∀ {N : ℕ} {w : Flow} {φ : SpaceTime → ℝ} {m a : SpaceTime → Space} {P₂ : SoundProfile}
        {V : ℕ → SoundProfile} {K : Set Space},
      PreparedFiniteSeedHistory X τ μ speed A Q At Qt B R P r M Mt N w φ m a P₂ V K →
      let T := τ/μ
      let S := Icc (0:ℝ) T ×ˢ (univ : Set Space)
      let v (z : SpaceTime) := w.v z.1 z.2
      let L (z : SpaceTime) := rayAmplitudeCoefficient (velocityJacobian v z) (m z)
      let d (j : ℕ) := List.replicate j ((1,0):SpaceTime)
      ContDiffOn ℝ ∞ L S ∧ ∀ (t : Icc (0:ℝ) T) j, j ≤ n →
        SpatialGevreySup (fun x => orderedDerivativeWithin S (d j) L (t,x)) (H*μ) D ∧
        SpatialGevreySup (fun x => orderedDerivativeWithin S (d j) v (t,x)) (H*μ) D := by
  letI : NormedAddCommGroup Op := ContinuousLinearMap.toNormedAddCommGroup
  letI : NormedSpace ℝ Op := ContinuousLinearMap.toNormedSpace
  letI : NormedAddCommGroup (Op →L[ℝ] Op) := ContinuousLinearMap.toNormedAddCommGroup
  letI : NormedSpace ℝ (Op →L[ℝ] Op) := ContinuousLinearMap.toNormedSpace
  obtain ⟨H₀,R₀,hH₀,hR₀,gm⟩ := PreparedFiniteSeedHistory.normal_time_grades n
    (speed := speed) (A := A) (Q := Q) (At := At) (Qt := Qt) (P := P) hB hR hr hM hMt
  obtain ⟨V₀,Rv,hV,hRv,gv⟩ := PreparedFiniteSeedHistory.velocity_time_sup_grades n
    (speed := speed) (A := A) (Q := Q) (At := At) (Qt := Qt) (B := B) (R := R) (P := P) hr hM hMt
  obtain ⟨Hp,Rp,hHp,hRp,gp⟩ := exists_phaseLongitudinal_time_grades n hH₀.le hR₀ hP
  let inner := (2:ℝ) • compL ℝ Space Space Space
  let D := max Rp (4*Rv)
  let AJ := 12*Rv*V₀
  let G := (2:ℝ)^n*(‖inner‖*Hp*AJ)
  let H := 1+G+AJ+V₀
  have hD : 0 < D := hRp.trans_le (le_max_left _ _)
  have hJ : 0 ≤ AJ := by dsimp only [AJ]; positivity
  have hG : 0 ≤ G := mul_nonneg (by positivity) (mul_nonneg (mul_nonneg (norm_nonneg inner) hHp.le) hJ)
  have hH : 0 < H := by dsimp only [H]; linarith
  refine ⟨H,2*D,hH,by positivity,?_⟩
  intro X τ μ hτ hμ hu N w φ m a P₂ V K data T S v L d
  have normal := gm hτ hμ hu data
  have velocity := gv hτ hμ hu data
  obtain ⟨_,_,_,_,_,_,hW,_,hm,_,_,_,_,_,_,_,_,_,_,_,_,range,_⟩ := data
  have hT : 0 < T := div_pos hτ hμ
  let q := phaseLongitudinal ∘ m
  let J := velocityJacobian v
  let f (z : SpaceTime) := inner (q z) (J z)
  obtain ⟨hq,bound⟩ := gp hT hμ.le hu m hm range
  have hj : ContDiffOn ℝ ∞ J S := (spatialJacobian_time_jet hT v hW.fst).1
  have hf : ContDiffOn ℝ ∞ f S := (inner.contDiff.comp_contDiffOn hq).clm_apply hj
  have eq : L = fun z => f z-J z := by funext z; rfl
  rw [eq]
  refine ⟨hf.sub hj,?_⟩
  intro t j jn
  have mov (i) (hi : i ≤ n) : SpatialGevreySup
      (fun x => orderedDerivativeWithin S (d i) v (t,x)) (V₀*μ) Rv := by
    have e := velocity t i hi
    have small : μ^(if i = 0 then 1 else 2 : ℕ) ≤ μ := by
      split <;> simp only [pow_one,pow_two] <;> nlinarith only [mul_nonneg hμ.le (sub_nonneg.mpr hu)]
    exact spatialGevreySup_mono (by positivity) hRv.le (mul_le_mul_of_nonneg_left small hV.le) le_rfl e
  have jac (i) (hi : i ≤ n) : SpatialGevreySup
      (fun x => orderedDerivativeWithin S (d i) J (t,x)) (AJ*μ) D :=
    spatialGevreySup_mono (by positivity) (by positivity) (mul_assoc _ _ _).symm.le (le_max_right _ _)
      (spatialJacobian_time_sup_grade hT (mul_nonneg hV.le hμ.le) hRv.le i t v hW.fst (mov i hi))
  have pr (i) (hi : i ≤ n) : SpatialGevreySup (fun x => orderedDerivativeWithin S (d i) q (t,x)) Hp D := by
    have e := bound t (normal t) i hi
    have small : μ^(if i = 0 then 0 else 1 : ℕ) ≤ 1 := by split <;> simp [hu]
    exact spatialGevreySup_mono (by positivity) hRp.le
      ((mul_le_mul_of_nonneg_left small hHp.le).trans_eq (mul_one _)) (le_max_left _ _) e
  have ge := bilinear_time_uniform_sup inner hT hD.le hHp.le (mul_nonneg hJ hμ.le) j t q J hq hj
    (fun i hi => pr i (hi.trans jn)) (fun i hi => jac i (hi.trans jn))
  have gn : (2:ℝ)^j*(‖inner‖*Hp*(AJ*μ)) ≤ G*μ := by
    have cmp := mul_le_mul_of_nonneg_right (pow_le_pow_right₀ (by norm_num : (1:ℝ) ≤ 2) jn)
      (mul_nonneg (mul_nonneg (norm_nonneg inner) hHp.le) (mul_nonneg hJ hμ.le))
    dsimp only [G]; exact cmp.trans_eq (by ring)
  have radius : D ≤ 2*D := by linarith
  have fe : SpatialGevreySup (fun x => orderedDerivativeWithin S (d j) f (t,x)) (G*μ) (2*D) :=
    spatialGevreySup_mono (by positivity) (by positivity) gn le_rfl ge
  have je := spatialGevreySup_mono (mul_nonneg hJ hμ.le) hD.le le_rfl radius (jac j jn)
  have leH : G+AJ ≤ H := by dsimp only [H]; linarith
  have vH : V₀ ≤ H := by dsimp only [H]; linarith
  have RvD : Rv ≤ D := (show Rv ≤ 4*Rv by linarith).trans (le_max_right _ _)
  exact ⟨spatialGevreySup_mono (add_nonneg (mul_nonneg hG hμ.le) (mul_nonneg hJ hμ.le)) (by positivity)
    ((add_mul G AJ μ).symm.le.trans (mul_le_mul_of_nonneg_right leH hμ.le)) le_rfl
    (closedWord_sub_spatial_sup hT t (d j) f J hf hj fe je),
    spatialGevreySup_mono (mul_nonneg hV.le hμ.le) hRv.le (mul_le_mul_of_nonneg_right vH hμ.le)
      (RvD.trans radius) (mov j jn)⟩

end ChaplyginBlowup.Seed
