import ChaplyginBlowup.SobolevCutoffLimit
import ChaplyginBlowup.AcousticLocalization
import Mathlib.MeasureTheory.Function.LpSpace.Complete

/-! A smooth potential whose gradient and radial quotient lie in L² is itself the L⁶ representative of its homogeneous Sobolev class. -/
noncomputable section

open Filter MeasureTheory Set
open scoped ENNReal ContDiff Topology

namespace ChaplyginBlowup.Acoustic
open Helmholtz

/-- The radial quantity rules out a constant at spatial infinity. No independent
L⁶ hypothesis is needed for the uncut potential. -/
theorem smooth_canonical_of_radial {ψ : Space → ℝ} (hψ : ContDiff ℝ ∞ ψ)
    (hq : MemLp (gradient ψ) 2 volume)
    (hr : MemLp (fun x => ψ x / ‖x‖) 2 volume) :
    ∃ g : gradientSpace (volume : Measure Space),
      gradient ψ =ᵐ[volume] g.val ∧ ψ =ᵐ[volume] potentialOf g := by
  let R (n : ℕ) : ℝ := (n : ℝ) + 1
  have hR (n : ℕ) : 0 < R n := by dsimp [R]; positivity
  let φ (n : ℕ) : ScalarTest :=
    ⟨fun x => outerCutoff (R n) x * ψ x, (outerCutoff_smooth _).mul hψ,
      (outerCutoff_compact (hR n)).mul_right, fun _ _ => trivial⟩
  let U : Variables Unit := ⟨0, fun z => gradient ψ z.2, fun z => ψ z.2⟩
  have he (n : ℕ) (x : Space) :
      ‖gradient (φ n) x - gradient ψ x‖ = U.cutError (R n) ((),x) := by
    have hd := gradient_product ((outerCutoff_smooth (R n)).differentiable (by simp) x)
      (hψ.differentiable (by simp) x)
    change ‖gradient (fun y => outerCutoff (R n) y * ψ y) x - gradient ψ x‖ = _
    rw [hd]
    simp [Variables.cutError, Variables.spatialCut, U]
  let M (x : Space) : ℝ := ‖gradient ψ x‖ + ‖ψ x / ‖x‖‖
  have hM : MemLp M 2 volume := hq.norm.add hr.norm
  have hs (x : Space) : U.size ((),x) ≤ M x := by
    change Real.sqrt (0 ^ 2 + ‖gradient ψ x‖ ^ 2 + (ψ x / ‖x‖) ^ 2) ≤ M x
    apply Real.sqrt_le_iff.mpr
    refine ⟨by dsimp [M]; positivity, ?_⟩
    dsimp [M]
    nlinarith only [sq_abs (ψ x / ‖x‖), mul_nonneg (norm_nonneg (gradient ψ x)) (abs_nonneg (ψ x / ‖x‖))]
  obtain ⟨K,hK,hb⟩ := Variables.cutError_bound
  let D : Space → ℝ := K • M
  have hD : MemLp D 2 volume := hM.const_smul K
  have hdiff : Tendsto (fun n => eLpNorm (gradient (φ n) - gradient ψ) 2 volume) atTop (𝓝 0) := by
    refine l2_vanish_dominated (D := D) ?_ hD.2.ne ?_ ?_
    · intro n
      exact ((smooth_gradient (φ n).contDiff).continuous.sub (smooth_gradient hψ).continuous).aestronglyMeasurable
    · intro n
      apply Eventually.of_forall
      intro x
      change ‖gradient (φ n) x - gradient ψ x‖ ≤ ‖K * M x‖
      have hMx : 0 ≤ M x := by dsimp [M]; positivity
      rw [Real.norm_of_nonneg (mul_nonneg hK.le hMx), he n x]
      exact (le_abs_self _).trans ((hb U _ (hR n) ((),x)).trans
        (mul_le_mul_of_nonneg_left (hs x) hK.le))
    · apply Eventually.of_forall
      intro x
      filter_upwards [Variables.cutError_eventually U ((),x)] with n hn
      change gradient (φ n) x - gradient ψ x = 0
      exact norm_eq_zero.mp ((he n x).trans hn)
  let Q := hq.toLp (gradient ψ)
  let Qs (n : ℕ) := testGradient volume (φ n)
  have hQ : Tendsto Qs atTop (𝓝 Q) := by
    apply (Lp.tendsto_Lp_iff_tendsto_eLpNorm Qs _ hq).mpr
    apply hdiff.congr
    intro n
    exact eLpNorm_congr_ae ((testGradient_ae volume (φ n)).symm.sub EventuallyEq.rfl)
  have hm (n : ℕ) : Qs n ∈ gradientSpace (volume : Measure Space) := by
    apply (Submodule.span ℝ (testGradients volume)).le_topologicalClosure
    exact Submodule.subset_span ⟨φ n, (φ n).contDiff, (φ n).hasCompactSupport, testGradient_ae volume (φ n)⟩
  have hclosed : IsClosed (gradientSpace (volume : Measure Space) : Set (Fields (volume : Measure Space))) :=
    isClosed_closure
  let g : gradientSpace (volume : Measure Space) := ⟨Q, hclosed.mem_of_tendsto hQ (Eventually.of_forall hm)⟩
  let gs (n : ℕ) : gradientSpace (volume : Measure Space) := ⟨Qs n, hm n⟩
  have hgs : Tendsto gs atTop (𝓝 g) := tendsto_subtype_rng.mpr hQ
  have hEq (n : ℕ) : potentialOf (gs n) = testValue (φ n) := by
    apply (unique_potential volume 1 (by simp) (hm n)).unique (potentialOf_mem (gs n))
    exact (testValue.prod (testGradient volume)).range.le_topologicalClosure ⟨φ n, rfl⟩
  have hpot : Tendsto (fun n => testValue (φ n)) atTop (𝓝 (potentialOf g)) := by
    simpa only [Function.comp_def, hEq] using (potentialOf_continuous.tendsto g).comp hgs
  obtain ⟨k,hk,hk'⟩ := (tendstoInMeasure_of_tendsto_Lp hpot).exists_seq_tendsto_ae
  have ha : ∀ᵐ x ∂volume, ∀ n, testValue (φ n) x = φ n x := by
    rw [ae_all_iff]
    intro n
    exact ((φ n).continuous.memLp_of_hasCompactSupport (p := 6) (φ n).hasCompactSupport).coeFn_toLp
  refine ⟨g,hq.coeFn_toLp.symm,?_⟩
  filter_upwards [ha,hk'] with x hax hx
  have hφ : ∀ᶠ n : ℕ in atTop, φ n x = ψ x := by
    filter_upwards [outerCutoff_exhausts x] with n hn
    change outerCutoff (R n) x * ψ x = ψ x
    rw [hn.1,one_mul]
  have hconst : (fun n : ℕ => testValue (φ (k n)) x) =ᶠ[atTop] (fun _ => ψ x) :=
    (hk.tendsto_atTop.eventually hφ).mono (fun n hn => (hax (k n)).trans hn)
  exact tendsto_nhds_unique (tendsto_const_nhds.congr' hconst.symm) hx

end ChaplyginBlowup.Acoustic
