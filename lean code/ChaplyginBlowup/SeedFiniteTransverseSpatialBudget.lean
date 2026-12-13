import ChaplyginBlowup.SeedSecondTransverseSpatialFields
import ChaplyginBlowup.SeedTransverseProjectionSpatialAction

/-! Spatial estimate for the transverse forcing at any seed layer.
The angle is fixed. The field H is the actual mean integrand before
averaging, and F is its negative angular mean in the recursion. -/
noncomputable section
open Set Finset ContinuousLinearMap InnerProductSpace
open scoped ContDiff RealInnerProductSpace
namespace ChaplyginBlowup.Seed
open Acoustic
local notation "Op" => (Space →L[ℝ] Space)

theorem parallel_skew_apply {m u : Space} (hm : m ≠ 0) (hu : ∃ a : ℝ, u = a • m) (J : Op) :
    (⟪m,u⟫_ℝ/‖m‖^2) • (J-J.adjoint) m = (J-J.adjoint) u := by
  obtain ⟨a,rfl⟩ := hu
  rw [real_inner_smul_right,real_inner_self_eq_norm_sq,mul_div_cancel_right₀ _ (pow_ne_zero _ (norm_ne_zero_iff.mpr hm)),map_smul]

theorem exists_finite_transverse_spatial_budget {B R P : ℝ} (hB : 0 ≤ B) (hR : 0 < R) (hP : 1 ≤ P) :
    ∃ C D : ℝ, 0 < C ∧ 1 ≤ D ∧ ∀ {y μ : ℝ}, D ≤ y → 0 ≤ μ →
      ∀ (J : Space → Op) (m u l a H F : Space → Space) (c s : Space → ℝ),
      ContDiff ℝ ∞ J → ContDiff ℝ ∞ m → ContDiff ℝ ∞ u → ContDiff ℝ ∞ l → ContDiff ℝ ∞ a →
      ContDiff ℝ ∞ H → ContDiff ℝ ∞ F → ContDiff ℝ ∞ c → ContDiff ℝ ∞ s →
      (∀ x, ‖m x‖^2 ∈ Icc P⁻¹ P) → (∀ x, ∃ b : ℝ, u x = b • m x) →
      SpatialGevreySup m B R → SpatialGevreySup J (y*μ) y → SpatialGevreySup c y y →
      SpatialGevreySup a (y*μ) y → SpatialGevreyL2 a (y*μ) y →
      SpatialGevreyL2 u (y*μ) y → SpatialGevreyL2 l (y*μ) y → SpatialGevreyL2 s (y*μ^2) y →
      SpatialGevreyL2 H (y*μ^2) y → SpatialGevreyL2 F (y*μ^2) y →
      SpatialGevreyL2 (fun x => phaseTransverse (m x)
        ((⟪m x,u x⟫_ℝ/‖m x‖^2) • (J x-(J x).adjoint) (m x)-gradient (fun q => c q*s q) x+
          (H x+F x+⟪m x,l x⟫_ℝ • a x))) (C*y^3*μ^2) (2*(8*y)) := by
  obtain ⟨K,hK,fields⟩ := exists_secondTransverse_spatialFields_grade
  obtain ⟨A,Q,hA,hQ,project⟩ := exists_phaseTransverse_spatial_action hB hR hP
  let D := max (max 1 Q) (max B R)
  have hD : 1 ≤ D := (le_max_left 1 Q).trans (le_max_left _ _)
  have hK₀ := zero_le_one.trans hK
  refine ⟨1+A*(4*K),D,by positivity,hD,?_⟩
  intro y μ hDy hμ J m u l a H F c s hJ hm hu hl ha hH hF hc hs range par gm gJ gc ga ga₂ gu gl gs gH gF
  have hy := hD.trans hDy
  have hy₀ := zero_le_one.trans hy
  have by' : B ≤ y := (le_max_left B R).trans ((le_max_right _ _).trans hDy)
  have ry : R ≤ y := (le_max_right B R).trans ((le_max_right _ _).trans hDy)
  have qy : Q ≤ y := (le_max_right 1 Q).trans ((le_max_left _ _).trans hDy)
  let amp := K*y^3*μ^2
  let r := 8*y
  let g (x : Space) := (J x-(J x).adjoint) (u x)-gradient (fun z => c z*s z) x
  let f (x : Space) := ⟪m x,l x⟫_ℝ • a x
  have bound := fields y hy hμ hJ ha hm hu hl hF hc hs gJ ga
    (spatialGevreySup_mono hB hR.le by' ry gm) gc ga₂ gu gl gs gF
  have geom : ContDiff ℝ ∞ g ∧ SpatialGevreyL2 g amp r := bound 0
  have fast : ContDiff ℝ ∞ f ∧ SpatialGevreyL2 f amp r := bound 2
  have avg : SpatialGevreyL2 F amp r := (bound 4).2
  have yr : y ≤ r := by dsimp only [r]; linarith
  have ypow : y ≤ y^3 := by simpa only [pow_one] using pow_le_pow_right₀ hy (by decide : 1 ≤ 3)
  have lift : y ≤ K*y^3 := ypow.trans (le_mul_of_one_le_left (pow_nonneg hy₀ _) hK)
  have raw := spatialGevreyL2_mono (mul_nonneg hy₀ (sq_nonneg μ)) hy₀
    (mul_le_mul_of_nonneg_right lift (sq_nonneg μ)) yr gH
  have combined := geom.2.add geom.1 ((hH.add hF).add fast.1)
    ((raw.add hH hF avg).add (hH.add hF) fast.1 fast.2)
  have proj := project (show 0 ≤ amp+(amp+amp+amp) by dsimp [amp]; positivity) (qy.trans yr)
    hm (geom.1.add ((hH.add hF).add fast.1)) range gm combined
  have mne (x : Space) : m x ≠ 0 := by
    intro ez
    have pos := (inv_pos.mpr (zero_lt_one.trans_le hP)).trans_le (range x).1
    simpa [ez] using pos
  simp_rw [parallel_skew_apply (mne _) (par _)]
  apply spatialGevreyL2_mono (by dsimp only [amp]; positivity) (by dsimp only [r]; positivity) _ le_rfl proj
  dsimp only [amp]
  calc
    _ = A*(4*K)*y^3*μ^2 := by ring
    _ ≤ (1+A*(4*K))*y^3*μ^2 := by gcongr <;> linarith

end ChaplyginBlowup.Seed
