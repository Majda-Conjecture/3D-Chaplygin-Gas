import ChaplyginBlowup.OuterSeedFirstRayTimeTensorClass
import ChaplyginBlowup.DerivativeWeightClosedTime
import ChaplyginBlowup.SeedRayCoefficientGevrey
import ChaplyginBlowup.SeedClosedJacobianTimeGrades

/-! The coefficient in the first transverse amplitude equation, through
its first Eulerian time derivative, on the same physical ray. -/

noncomputable section

open Set ContinuousLinearMap InnerProductSpace
open scoped ContDiff RealInnerProductSpace

namespace ChaplyginBlowup.Seed

open Acoustic DerivativeWeight

local notation "n₀" => EulerPacketCrossProduct.cross (axis 0) (axis 1)
local notation "Op" => Space →L[ℝ] Space

/-- One spatial derivative class for the actual amplitude coefficient
and parent velocity, through their first closed time rates. -/
def FirstOuterRayCoefficientTimeClass {μ S ℓ K : ℝ} {v : SpaceTime → Space}
    (ray : FirstOuterRayPhysicalFlow μ S ℓ K v) (budget : ℝ) : Prop :=
  let Y (z : SpaceTime) := (ray.maps z.1).symm z.2
  let m (z : SpaceTime) := (velocityJacobian Y z).adjoint n₀
  let B (z : SpaceTime) := rayAmplitudeCoefficient (velocityJacobian v z) (m z)
  ∃ H r A : ℝ, 1 ≤ H ∧ 1 ≤ r ∧ 0 ≤ A ∧ Real.log H+Real.log r+A ≤ budget ∧
    ClosedTimeTensorBounds (S/μ) H A r B ∧ ClosedTimeTensorBounds (S/μ) H A r v

theorem FirstOuterRayCoefficientTimeClass.mono_budget {μ S ℓ K a b : ℝ} {v : SpaceTime → Space}
    {ray : FirstOuterRayPhysicalFlow μ S ℓ K v} (h : FirstOuterRayCoefficientTimeClass ray a) (hab : a ≤ b) :
    FirstOuterRayCoefficientTimeClass ray b := by
  rcases h with ⟨H,r,A,hH,hr,hA,hLog,hB,hv⟩
  exact ⟨H,r,A,hH,hr,hA,hLog.trans hab,hB,hv⟩

set_option synthInstance.maxSize 256 in
set_option maxHeartbeats 19500000 in
/-- Use the actual nonvanishing normal and the two physical time grades
of the same parent. Products preserve the common spatial radius, and
the reciprocal uses the distortion of this same ray. -/
theorem exists_first_ray_coefficient_time_class :
    ∃ C : ℝ, 0 < C ∧
    ∀ {μ S ℓ K b : ℝ} {v : SpaceTime → Space} (ray : FirstOuterRayPhysicalFlow μ S ℓ K v),
      1 ≤ K → FirstOuterRayVelocityNormalTimeClass ray b →
      FirstOuterRayCoefficientTimeClass ray (C*(1+Real.log K+b)) := by
  let : NormedAddCommGroup Op := ContinuousLinearMap.toNormedAddCommGroup
  let : NormedSpace ℝ Op := ContinuousLinearMap.toNormedSpace
  let : NormedAddCommGroup (Space →L[ℝ] Op) := ContinuousLinearMap.toNormedAddCommGroup
  let : NormedSpace ℝ (Space →L[ℝ] Op) := ContinuousLinearMap.toNormedSpace
  let : NormedAddCommGroup (Op →L[ℝ] Op) := ContinuousLinearMap.toNormedAddCommGroup
  let : NormedSpace ℝ (Op →L[ℝ] Op) := ContinuousLinearMap.toNormedSpace
  rcases lemma_3_4 with ⟨Cshift,hCshift,shift⟩
  let c := Cshift*(2:ℝ)^16
  let dot := innerSL ℝ (E := Space)
  let tens : Space →L[ℝ] Space →L[ℝ] Op := (smulRightL ℝ Space Space).comp dot
  let scale := lsmul ℝ ℝ (E := Op)
  let comp := (2:ℝ) • compL ℝ Space Space Space
  let C₀ := 1+6*‖dot‖+6*‖tens‖
  let C₁ := 1+9*‖ContinuousLinearMap.mul ℝ ℝ‖^2
  let C₂ := 1+6*‖scale‖
  let C₃ := 1+6*‖comp‖
  let c₀ := Real.log C₃+Real.log C₂+Real.log C₁+3*Real.log C₀+Real.log 3+c+2
  let budget := c₀+c+12
  have hC₀ : 1 ≤ C₀ := by dsimp only [C₀]; linarith [norm_nonneg dot,norm_nonneg tens]
  have hC₁ : 1 ≤ C₁ := by dsimp only [C₁]; linarith [sq_nonneg ‖ContinuousLinearMap.mul ℝ ℝ‖]
  have hC₂ : 1 ≤ C₂ := by dsimp only [C₂]; linarith [norm_nonneg scale]
  have hC₃ : 1 ≤ C₃ := by dsimp only [C₃]; linarith [norm_nonneg comp]
  have hc : 0 < c := by dsimp only [c]; positivity
  have h₀ := Real.log_nonneg hC₀
  have h₁ := Real.log_nonneg hC₁
  have h₂ := Real.log_nonneg hC₂
  have h₃ := Real.log_nonneg hC₃
  have hlog3 := Real.log_nonneg (by norm_num : (1:ℝ) ≤ 3)
  have hc₀ : 0 ≤ c₀ := by dsimp only [c₀]; positivity
  refine ⟨budget,by dsimp only [budget]; positivity,?_⟩
  intro μ S ℓ K b v ray hK data
  rcases data with ⟨H,r,A,hH,hr,hA,hLog,hV,hM⟩
  let T := S/μ
  let I := Icc (0:ℝ) T
  let Ω := I ×ˢ (univ : Set Space)
  let Y (z : SpaceTime) := (ray.maps z.1).symm z.2
  let m (z : SpaceTime) := (velocityJacobian Y z).adjoint n₀
  let J := velocityJacobian v
  let d (j : ℕ) := List.replicate j ((1,0):SpaceTime)
  let f (z : SpaceTime) := dot (m z) (m z)
  let g (z : SpaceTime) := tens (m z) (m z)
  let P := K^2
  let A' := A+(1+A)
  let Hs := C₀*H^2
  let Hj := H*r*Real.exp (c*(1+A))
  let M := C₁*P^2*Hs
  let R := r*(P*Hs+2)*Real.exp A'
  let Hp := C₂*M*Hs
  let B := C₃*Hp*Hj
  have hm : ContDiffOn ℝ ∞ m Ω := ray.phase_normal_eulerian_rate.1
  have hT : 0 < T := ray.time_pos
  have hP : 1 ≤ P := one_le_pow₀ hK
  have hH₀ := zero_le_one.trans hH
  have hr₀ := zero_le_one.trans hr
  have hA' : 0 ≤ A' := by dsimp only [A']; positivity
  have hAA' : A ≤ A' := le_add_of_nonneg_right (by positivity)
  have hHs : 1 ≤ Hs := one_le_mul_of_one_le_of_one_le hC₀ (one_le_pow₀ hH)
  have hM₁ : 1 ≤ M := one_le_mul_of_one_le_of_one_le
    (one_le_mul_of_one_le_of_one_le hC₁ (one_le_pow₀ hP)) hHs
  have hHp : 1 ≤ Hp := one_le_mul_of_one_le_of_one_le (one_le_mul_of_one_le_of_one_le hC₂ hM₁) hHs
  have hExp : 1 ≤ Real.exp (c*(1+A)) := Real.one_le_exp (by positivity)
  have hHj : 1 ≤ Hj := one_le_mul_of_one_le_of_one_le (one_le_mul_of_one_le_of_one_le hH hr) hExp
  have hHHj : H ≤ Hj := (le_mul_of_one_le_right hH₀ hr).trans
    (le_mul_of_one_le_right (by positivity) hExp)
  have hB : 1 ≤ B := one_le_mul_of_one_le_of_one_le (one_le_mul_of_one_le_of_one_le hC₃ hHp) hHj
  have hP₀ := zero_le_one.trans hP
  have hHs₀ := zero_le_one.trans hHs
  have hPH : 1 ≤ P*Hs := one_le_mul_of_one_le_of_one_le hP hHs
  have hrR : r ≤ R := by
    dsimp only [R]
    rw [mul_assoc]
    exact le_mul_of_one_le_right hr₀
      (one_le_mul_of_one_le_of_one_le (by linarith only [hPH]) (Real.one_le_exp hA'))
  have hR := hr.trans hrR
  have hmb : ClosedTimeTensorBounds T H A' r m :=
    (show ClosedTimeTensorBounds T H A r m from ⟨hm,hM⟩).mono hH₀ hr₀ le_rfl hAA' le_rfl
  have hvb : ClosedTimeTensorBounds T H A r v := ⟨ray.smooth_velocity,fun j hj => hV j (hj.trans (by decide))⟩
  have hf₀ : 6*‖dot‖*H*H ≤ Hs := by
    calc
      _ = (6*‖dot‖)*H^2 := by ring
      _ ≤ _ := mul_le_mul_of_nonneg_right (by dsimp only [C₀]; linarith [norm_nonneg tens]) (sq_nonneg _)
  have hg₀ : 6*‖tens‖*H*H ≤ Hs := by
    calc
      _ = (6*‖tens‖)*H^2 := by ring
      _ ≤ _ := mul_le_mul_of_nonneg_right (by dsimp only [C₀]; linarith [norm_nonneg dot]) (sq_nonneg _)
  have hf := (ClosedTimeTensorBounds.bilinear hT dot hH₀ hH₀ hA' hr₀ hmb hmb).mono
    (by positivity) hr₀ hf₀ le_rfl le_rfl
  have hg := (ClosedTimeTensorBounds.bilinear hT tens hH₀ hH₀ hA' hr₀ hmb hmb).mono
    (by positivity) hr₀ hg₀ le_rfl hrR
  have hfn (z : SpaceTime) : f z = ‖m z‖^2 := by
    simp only [f,dot,innerSL_apply_apply,real_inner_self_eq_norm_sq]
  have hi₀ := ClosedTimeTensorBounds.inv hT hHs₀ hA' hr₀ hP (f := f) hf
    (fun z hz => (hfn z).symm ▸ (ray.closed_phase_normal_sq_range (zero_lt_one.trans_le hK) z hz).1)
  have hInv : ClosedTimeTensorBounds T M A' R (fun z => (f z)⁻¹) := by
    apply hi₀.mono (by positivity) (zero_le_one.trans hR) _ le_rfl le_rfl
    dsimp only [M,C₁]
    have hPH' : P ≤ P^2*Hs := by
      rw [pow_two,mul_assoc]
      exact le_mul_of_one_le_right hP₀ hPH
    nlinarith only [hPH']
  have hProj : ClosedTimeTensorBounds T Hp A' R (phaseLongitudinal ∘ m) := by
    have eq : phaseLongitudinal ∘ m = fun z => scale (f z)⁻¹ (g z) := by
      funext z
      apply ContinuousLinearMap.ext
      intro y
      change phaseLongitudinal (m z) y = (f z)⁻¹ • (⟪m z,y⟫_ℝ • m z)
      rw [hfn,phaseLongitudinal]
      rfl
    rw [eq]
    apply (ClosedTimeTensorBounds.bilinear hT scale (zero_le_one.trans hM₁) hHs₀ hA'
      (zero_le_one.trans hR) hInv hg).mono (by positivity) (zero_le_one.trans hR) _ le_rfl le_rfl
    dsimp only [Hp,C₂]
    nlinarith only [mul_nonneg (zero_le_one.trans hM₁) hHs₀]
  have jac := spatialJacobian_time_jet hT v ray.smooth_velocity
  have hJ : ClosedTimeTensorBounds T Hj A' r J := by
    refine ⟨jac.1,?_⟩
    intro j hj n t x
    have eq : (fun y => orderedDerivativeWithin Ω (d j) J (t,y)) =
        fderiv ℝ (fun y => orderedDerivativeWithin Ω (d j) v (t,y)) :=
      funext fun y => jac.2 j (show (↑t,y) ∈ Ω from ⟨t.property,mem_univ y⟩)
    change ‖iteratedFDeriv ℝ n (fun y => orderedDerivativeWithin Ω (d j) J (t,y)) x‖ ≤ _
    rw [eq,norm_iteratedFDeriv_fderiv]
    have h := (shift n 1 A 0 r 1 hA le_rfl hr zero_lt_one le_rfl).1
    have hexp : Cshift*(1+A)*(2:ℝ)^16 = c*(1+A) := by dsimp only [c]; ring
    have pay : weight (n+1) A r ≤ (r*Real.exp (c*(1+A)))*weight n A' r := by
      simpa only [Nat.cast_one,one_add_one_eq_two,one_mul,pow_one,inv_one,one_pow,mul_one,
        add_zero,zero_mul,Real.exp_zero,hexp,A'] using h
    exact (hvb.bound j hj (n+1) t x).trans
      ((mul_le_mul_of_nonneg_left pay hH₀).trans_eq (by dsimp only [Hj]; ring))
  have hJR := hJ.mono (zero_le_one.trans hHj) hr₀ le_rfl le_rfl hrR
  have hBR := (ClosedTimeTensorBounds.bilinear hT comp (zero_le_one.trans hHp) (zero_le_one.trans hHj) hA'
    (zero_le_one.trans hR) hProj hJR).sub hT hJR
  have hBJ : Hj ≤ B := (le_mul_of_one_le_left (zero_le_one.trans hHj)
    (one_le_mul_of_one_le_of_one_le hC₃ hHp))
  have hBcap : 6*‖comp‖*Hp*Hj+Hj ≤ B := by
    dsimp only [B,C₃]
    have hp : Hj ≤ Hp*Hj := le_mul_of_one_le_left (zero_le_one.trans hHj) hHp
    linarith only [hp]
  have hBclass : ClosedTimeTensorBounds T B A' R (fun z => rayAmplitudeCoefficient (J z) (m z)) := by
    exact hBR.mono (by positivity) (zero_le_one.trans hR) hBcap le_rfl le_rfl
  have hVclass : ClosedTimeTensorBounds T B A' R v := hvb.mono hH₀ hr₀ (hHHj.trans hBJ) hAA' hrR
  have hPlog : Real.log P = 2*Real.log K := by dsimp only [P]; rw [Real.log_pow]; norm_num
  have logCs : Real.log Hs = Real.log C₀+2*Real.log H := by
    dsimp only [Hs]
    rw [Real.log_mul (zero_lt_one.trans_le hC₀).ne' (by positivity),Real.log_pow]
    norm_num
  have logM : Real.log M = Real.log C₁+4*Real.log K+Real.log Hs := by
    dsimp only [M]
    rw [Real.log_mul (by positivity) (zero_lt_one.trans_le hHs).ne',
      Real.log_mul (zero_lt_one.trans_le hC₁).ne' (by positivity),Real.log_pow,hPlog]
    norm_num
    ring
  have logHp : Real.log Hp = Real.log C₂+Real.log M+Real.log Hs := by
    dsimp only [Hp]
    rw [Real.log_mul (by positivity) (zero_lt_one.trans_le hHs).ne',
      Real.log_mul (zero_lt_one.trans_le hC₂).ne' (zero_lt_one.trans_le hM₁).ne']
  have logHj : Real.log Hj = Real.log H+Real.log r+c*(1+A) := by
    dsimp only [Hj]
    rw [Real.log_mul (by positivity) (Real.exp_pos _).ne',Real.log_mul (zero_lt_one.trans_le hH).ne'
      (zero_lt_one.trans_le hr).ne',Real.log_exp]
  have logB : Real.log B = Real.log C₃+Real.log Hp+Real.log Hj := by
    dsimp only [B]
    rw [Real.log_mul (by positivity) (zero_lt_one.trans_le hHj).ne',
      Real.log_mul (zero_lt_one.trans_le hC₃).ne' (zero_lt_one.trans_le hHp).ne']
  have logR : Real.log R ≤ Real.log r+Real.log 3+2*Real.log K+Real.log Hs+A' := by
    dsimp only [R]
    rw [Real.log_mul (by positivity) (Real.exp_pos _).ne',Real.log_exp,
      Real.log_mul (zero_lt_one.trans_le hr).ne' (by positivity)]
    have h := Real.log_le_log (by positivity : 0 < P*Hs+2) (show P*Hs+2 ≤ 3*(P*Hs) by linarith only [hPH])
    rw [Real.log_mul (by norm_num) (by positivity),Real.log_mul (zero_lt_one.trans_le hP).ne'
      (zero_lt_one.trans_le hHs).ne',hPlog] at h
    linarith only [h]
  refine ⟨B,R,A',hB,hR,hA',?_,hBclass,hVclass⟩
  have hlogH := Real.log_nonneg hH
  have hlogr := Real.log_nonneg hr
  have hlogK := Real.log_nonneg hK
  have hb : 0 ≤ b := (by positivity : 0 ≤ Real.log H+Real.log r+A).trans hLog
  calc
    _ ≤ c₀+6*Real.log K+7*Real.log H+2*Real.log r+(c+4)*A := by
      rw [logB,logHp,logM,logHj]
      rw [logCs] at logR ⊢
      dsimp only [c₀,A'] at logR ⊢
      linarith only [logR]
    _ ≤ c₀+6*Real.log K+(c+12)*(Real.log H+Real.log r+A) := by
      nlinarith only [hlogH,hlogr,hA,mul_nonneg hc.le hlogH,mul_nonneg hc.le hlogr]
    _ ≤ c₀+6*Real.log K+(c+12)*b :=
      add_le_add_right (mul_le_mul_of_nonneg_left hLog (show 0 ≤ c+12 by positivity)) _
    _ ≤ _ := by
      dsimp only [budget]
      nlinarith only [hc.le,hlogK,mul_nonneg hc.le hlogK,mul_nonneg hc₀ hlogK,mul_nonneg hc₀ hb]

end ChaplyginBlowup.Seed
