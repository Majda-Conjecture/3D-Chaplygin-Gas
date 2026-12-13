import ChaplyginBlowup.SeedTransverseVelocityProducts
import ChaplyginBlowup.SeedTransverseSoundGradient

/-! One spatial Gevrey budget for the five second transverse force fields.
The common polynomial depends on the spatial input size. Its coefficients
are independent of the Mach number and of the chosen finite profile. -/
noncomputable section
open Set Finset ContinuousLinearMap InnerProductSpace
open scoped ContDiff RealInnerProductSpace
namespace ChaplyginBlowup.Seed
open Acoustic
local notation "Op" => (Space →L[ℝ] Space)

def secondTransverseSpatialFields (J : Space → Op) (a m u l F : Space → Space)
    (c s : Space → ℝ) : Fin 5 → Space → Space :=
  ![fun x => (J x-(J x).adjoint) (u x) - gradient (fun y => c y*s y) x,
    fun x => fderiv ℝ a x (a x), fun x => ⟪m x,l x⟫_ℝ • a x,
    fun x => ⟪m x,u x⟫_ℝ • a x, F]

set_option maxHeartbeats 12000000 in
theorem exists_secondTransverse_spatialFields_grade :
    ∃ K : ℝ, 1 ≤ K ∧ ∀ y ≥ 1, ∀ {μ : ℝ}, 0 ≤ μ →
      ∀ {J : Space → Op} {a m u l F : Space → Space} {c s : Space → ℝ},
        ContDiff ℝ ∞ J → ContDiff ℝ ∞ a → ContDiff ℝ ∞ m → ContDiff ℝ ∞ u →
        ContDiff ℝ ∞ l → ContDiff ℝ ∞ F → ContDiff ℝ ∞ c → ContDiff ℝ ∞ s →
        SpatialGevreySup J (y*μ) y → SpatialGevreySup a (y*μ) y →
        SpatialGevreySup m y y → SpatialGevreySup c y y →
        SpatialGevreyL2 a (y*μ) y → SpatialGevreyL2 u (y*μ) y → SpatialGevreyL2 l (y*μ) y →
        SpatialGevreyL2 s (y*μ^2) y → SpatialGevreyL2 F (y*μ^2) y →
        ∀ i : Fin 5, ContDiff ℝ ∞ (secondTransverseSpatialFields J a m u l F c s i) ∧
          SpatialGevreyL2 (secondTransverseSpatialFields J a m u l F c s i) (K*y^3*μ^2) (8*y) := by
  let adj : Op →L[ℝ] Op := (ContinuousLinearMap.adjoint (𝕜 := ℝ) (E := Space) (F := Space)).toContinuousLinearEquiv.toContinuousLinearMap
  let I := ContinuousLinearMap.id ℝ Op
  let U := (lsmul ℝ ℝ (E := Space)).flip
  let B := innerSL ℝ (E := Space)
  let M := lsmul ℝ ℝ (E := ℝ)
  let P (i : Fin 3) := (ContinuousLinearMap.id ℝ ℝ).smulRight (axis i)
  let skew := I-adj
  let A := ‖I‖*‖skew‖
  let G := ∑ i, ‖P i‖*(8*‖M‖)
  let K := 1+A+G+12*‖I‖+‖U‖*‖B‖
  have hA : 0 ≤ A := mul_nonneg (norm_nonneg I) (norm_nonneg skew)
  have hG : 0 ≤ G := Finset.sum_nonneg (fun i _ => by positivity)
  have hUB := mul_nonneg (norm_nonneg U) (norm_nonneg B)
  have hK : 1 ≤ K := by dsimp only [K]; linarith only [hA,hG,norm_nonneg I,hUB]
  refine ⟨K,hK,?_⟩
  intro y hy μ hμ J a m u l F c s hJ ha hm hu hl hF hc hs hJG haS hmS hcS haG huG hlG hsG hFG i
  have hy₀ := zero_le_one.trans hy
  let r := 8*y
  have h23 : y^2 ≤ y^3 := pow_le_pow_right₀ hy (by decide)
  have h13 : y ≤ y^3 := by simpa only [pow_one] using pow_le_pow_right₀ hy (by decide : 1 ≤ 3)
  have lift {v : Space → Space} {A R k : ℝ} (h : SpatialGevreyL2 v (A*μ^2) R)
      (hA₀ : 0 ≤ A) (hR : 0 ≤ R) (hRr : R ≤ r) (hk : k ≤ K) (hAk : A ≤ k*y^3) :
      SpatialGevreyL2 v (K*y^3*μ^2) r :=
    spatialGevreyL2_mono (mul_nonneg hA₀ (sq_nonneg μ)) hR
      (mul_le_mul_of_nonneg_right (hAk.trans (mul_le_mul_of_nonneg_right hk (pow_nonneg hy₀ _))) (sq_nonneg μ))
      hRr h
  fin_cases i
  · have hSk := transverse_skewJacobian_grade hJ hu hy₀ hy₀ hy₀ hμ hJG huG
    have hGr := transverse_soundProduct_gradient_grade hc hs hy₀ hy₀ hy₀ hcS hsG
    have eGr : (∑ i : Fin 3, ‖P i‖*(4*(2*y)*(‖M‖*y*y))) = G*y^3 := by
      dsimp only [G]
      rw [Finset.sum_mul]
      apply Finset.sum_congr rfl
      intro n _
      ring
    change SpatialGevreyL2 _ ((∑ i : Fin 3, ‖P i‖*(4*(2*y)*(‖M‖*y*y)))*μ^2) (4*(2*y)) at hGr
    rw [eGr,show 4*(2*y) = r by dsimp only [r]; ring] at hGr
    have hGradS := smooth_gradient (hc.mul hs)
    have hSkS := (hJ.sub (adj.contDiff.comp hJ)).clm_apply hu
    have hSk' := spatialGevreyL2_mono (by positivity) (by positivity) le_rfl
      (show 2*y ≤ r by dsimp only [r]; linarith) hSk
    have hSum := hSk'.add hSkS hGradS.neg (hGr.neg hGradS)
    refine ⟨hSkS.sub hGradS,?_⟩
    change SpatialGevreyL2 (fun x => (J x-(J x).adjoint) (u x) - gradient (fun z => c z*s z) x) _ _
    rw [show (fun x => (J x-(J x).adjoint) (u x)-gradient (fun z => c z*s z) x) =
        (fun x => (J x-(J x).adjoint) (u x)+ -gradient (fun z => c z*s z) x) by rfl]
    change SpatialGevreyL2 _ ((A*y*y)*μ^2+(G*y^3)*μ^2) r at hSum
    rw [← add_mul] at hSum
    apply lift hSum (by positivity) (by dsimp [r]; positivity) le_rfl (k := A+G) (by dsimp only [K]; linarith only [norm_nonneg I,hUB])
    rw [add_mul,show A*y*y = A*y^2 by ring]
    exact add_le_add (mul_le_mul_of_nonneg_left h23 hA) (le_refl _)
  · refine ⟨(ha.fderiv_right (m := ∞) (by simp)).clm_apply ha,?_⟩
    apply lift (transverse_selfAdvection_grade ha hy₀ hy₀ hy₀ hμ haS haG) (by positivity) (by positivity)
      (by dsimp only [r]; linarith) (k := 12*‖I‖) (by dsimp only [K]; linarith only [hA,hG,hUB])
    dsimp only [I]
    exact le_of_eq (by ring)
  · refine ⟨(hm.inner ℝ hl).smul ha,?_⟩
    apply lift (transverse_fastVelocity_grade hm ha hl hy₀ hy₀ hy₀ hy₀ hμ hmS haS hlG)
      (by positivity) (by positivity) (by dsimp only [r]; linarith) (k := ‖U‖*‖B‖)
      (by dsimp only [K]; linarith only [hA,hG,norm_nonneg I])
    exact le_of_eq (by dsimp only [U,B]; ring)
  · refine ⟨(hm.inner ℝ hu).smul ha,?_⟩
    apply lift (transverse_fastVelocity_grade hm ha hu hy₀ hy₀ hy₀ hy₀ hμ hmS haS huG)
      (by positivity) (by positivity) (by dsimp only [r]; linarith) (k := ‖U‖*‖B‖)
      (by dsimp only [K]; linarith only [hA,hG,norm_nonneg I])
    exact le_of_eq (by dsimp only [U,B]; ring)
  · exact ⟨hF,lift hFG hy₀ hy₀ (by dsimp only [r]; linarith) hK (by simpa using h13)⟩

end ChaplyginBlowup.Seed
