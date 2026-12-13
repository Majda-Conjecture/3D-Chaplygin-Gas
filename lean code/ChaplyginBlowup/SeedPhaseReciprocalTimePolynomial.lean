import ChaplyginBlowup.SeedReciprocalNormalTimeGrade
import ChaplyginBlowup.SeedGevreyParameterPolynomial

/-! Uniform parameter cost for the first time derivative of the reciprocal
phase normal. The normal rate is derived from transport on the same slab. -/
noncomputable section
open Set ContinuousLinearMap InnerProductSpace
open scoped ContDiff RealInnerProductSpace
namespace ChaplyginBlowup.Seed
open Acoustic
local notation "Op" => (Space →L[ℝ] Space)

set_option maxHeartbeats 10000000 in
theorem exists_phaseReciprocal_time_polynomial :
    ∃ C : ℝ, ∃ d : ℕ, 0 < C ∧ ∀ x ≥ 1, ∀ {T t μ : ℝ}, 0 < T → t ∈ Icc 0 T → 0 ≤ μ →
      ∀ (φ : SpaceTime → ℝ) (m v : SpaceTime → Space),
        let S := Icc (0:ℝ) T ×ˢ (univ : Set Space)
        let b (z : SpaceTime) := (‖m z‖^2)⁻¹ • m z
        ContDiffOn ℝ ∞ φ S → ContDiffOn ℝ ∞ m S → ContDiffOn ℝ ∞ v S →
        (∀ z ∈ S, m z = gradient (fun a => φ (z.1,a)) z.2 ∧ fderivWithin ℝ φ S z (1,v z) = 0) →
        (∀ z ∈ S, ‖m z‖^2 ∈ Icc x⁻¹ x) →
        SpatialGevreySup (fun a => v (t,a)) (x*μ) x → SpatialGevreySup (fun a => m (t,a)) x x →
        SpatialGevreySup (fun a => b (t,a)) (C*x^d) (C*x^d) ∧
        SpatialGevreySup (fun a => fderivWithin ℝ b S (t,a) (1,0)) ((C*x^d)*μ) (C*x^d) := by
  let A : Op →L[ℝ] Op := -(adjoint (𝕜 := ℝ) (E := Space) (F := Space)).toContinuousLinearEquiv.toContinuousLinearMap
  let P := ContinuousLinearMap.id ℝ Op
  let I := innerSL ℝ (E := Space)
  let L := lsmul ℝ ℝ (E := Space)
  let X : Polynomial ℝ := Polynomial.X
  let Y := 8*X + Polynomial.C ‖P‖*(Polynomial.C ‖A‖+1)*(12*X)*X*X
  let r := 2*Y+3*(2*Y)*((Polynomial.C ‖I‖*Y*Y)*(3*Y)+2)
  let B := Polynomial.C ‖L‖*Y^3*Y
  let K := Polynomial.C ‖L‖*Y^3*(Y+Polynomial.C ‖L‖*(2*(Polynomial.C ‖I‖*Y*Y))*B)
  let M := B+K+8*r
  obtain ⟨C,hC,hBound⟩ := exists_seedPolynomial_powerBound M
  refine ⟨C,M.natDegree,hC,?_⟩
  intro x hx T t μ hT ht hμ φ m v S b hφ hm hv hGeo hN hvG hmG
  let y := Y.eval x
  let V := ‖P‖*(‖A‖+1)*(12*x)*x*x
  have hx₀ := zero_le_one.trans hx
  have hV : 0 ≤ V := by dsimp only [V]; positivity
  have hy : y = 8*x+V := by simp [y,V,Y,X]
  have h8 : 8*x ≤ y := hy ▸ le_add_of_nonneg_right hV
  have hxy : x ≤ y := (by linarith : x ≤ 8*x).trans h8
  have hVy : V ≤ y := hy ▸ le_add_of_nonneg_left (by positivity)
  have hy₁ := hx.trans hxy
  have hy₀ := zero_lt_one.trans_le hy₁
  have hmt := seedPhaseNormal_time_spatialGrade hT ht hμ hx₀ hx₀ hx₀ hφ hv hm hGeo hvG hmG
  have hNew (z : SpaceTime) (hz : z ∈ S) : ‖m z‖^2 ∈ Icc y⁻¹ y :=
    ⟨(inv_anti₀ (zero_lt_one.trans_le hx) hxy).trans (hN z hz).1,(hN z hz).2.trans hxy⟩
  obtain ⟨hb,htb⟩ := firstAcoustic_reciprocalNormal_time_spatialGrade hT ht hy₀.le hy₀ hy₁ hμ hm hNew
    (spatialGevreySup_mono hx₀ hx₀ hxy hxy hmG)
    (spatialGevreySup_mono (mul_nonneg hV hμ) (by positivity) (mul_le_mul_of_nonneg_right hVy hμ) h8 hmt)
  let r₀ := max (2*y) (3*(2*y)*((‖I‖*y*y)*(3*y)+2))
  have hR : 0 ≤ r₀ := (by positivity : 0 ≤ 2*y).trans (le_max_left _ _)
  have hR' : r₀ ≤ r.eval x := by
    change max _ _ ≤ _
    simp only [r,Polynomial.eval_add,Polynomial.eval_mul,Polynomial.eval_ofNat,Polynomial.eval_C]
    exact max_le (le_add_of_nonneg_right (by change 0 ≤ 3*(2*y)*((‖I‖*y*y)*(3*y)+2); positivity))
      (le_add_of_nonneg_left (by change 0 ≤ 2*y; positivity))
  have hb₀ : 0 ≤ B.eval x := by
    change 0 ≤ (Polynomial.C ‖L‖*Y^3*Y).eval x
    simp only [Polynomial.eval_mul,Polynomial.eval_C,Polynomial.eval_pow]
    change 0 ≤ ‖L‖*y^3*y
    positivity
  have hk₀ : 0 ≤ K.eval x := by
    simp only [K,Polynomial.eval_mul,Polynomial.eval_C,Polynomial.eval_add,Polynomial.eval_ofNat,Polynomial.eval_pow]
    change 0 ≤ ‖L‖*y^3*(y+‖L‖*(2*(‖I‖*y*y))*B.eval x)
    positivity
  have hAll : B.eval x+K.eval x+8*r.eval x ≤ C*x^M.natDegree := by
    simpa only [M,Polynomial.eval_add,Polynomial.eval_mul,Polynomial.eval_ofNat] using hBound x hx
  have hr₂ : 2*r₀ ≤ C*x^M.natDegree := by linarith
  have hr₈ : 8*r₀ ≤ C*x^M.natDegree := by linarith
  have hB : B.eval x ≤ C*x^M.natDegree := by linarith
  have hK : K.eval x ≤ C*x^M.natDegree := by linarith
  simp only [K,B,Polynomial.eval_mul,Polynomial.eval_C,Polynomial.eval_add,Polynomial.eval_ofNat,
    Polynomial.eval_pow] at hB hK
  exact ⟨spatialGevreySup_mono (by positivity) (mul_nonneg (by norm_num) hR) hB hr₂ hb,
    spatialGevreySup_mono (by positivity) (mul_nonneg (by norm_num) hR)
      (mul_le_mul_of_nonneg_right hK hμ) hr₈ htb⟩
end ChaplyginBlowup.Seed
