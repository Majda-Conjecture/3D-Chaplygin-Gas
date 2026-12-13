import ChaplyginBlowup.SpatialCoefficientTraceAlgebra
import ChaplyginBlowup.PhysicalJacobiCoercivityData
import ChaplyginBlowup.FiniteSpatialSobolevContinuousTrace

/-! The physical and relative velocity Jacobians on the closed slab
give the integrated low-order bounds used for the trial flow. -/

noncomputable section

open Set Filter MeasureTheory
open scoped BoundedContinuousFunction ContDiff ENNReal
namespace ChaplyginBlowup.Acoustic
open TimeSobolev

private theorem lpNorm_top_eq_boundedContinuousFunction_norm
    {E : Type*} [NormedAddCommGroup E] (f : Space →ᵇ E) :
    lpNorm (f : Space → E) ⊤ volume = ‖f‖ := by
  have hPoint : ∀ᵐ x ∂(volume : Measure Space), ‖f x‖ ≤ ‖f‖ :=
    Eventually.of_forall f.norm_coe_le_norm
  have hf := memLp_top_of_bound f.continuous.aestronglyMeasurable ‖f‖ hPoint
  have hBound : eLpNorm (f : Space → E) ⊤ volume ≤ ENNReal.ofReal ‖f‖ :=
    eLpNormEssSup_le_of_ae_bound hPoint
  refine le_antisymm ?_ ?_
  · simpa only [toReal_eLpNorm hf.1,ENNReal.toReal_ofReal (norm_nonneg _)] using
      ENNReal.toReal_mono ENNReal.ofReal_ne_top hBound
  · let M := lpNorm (f : Space → E) ⊤ volume
    apply (BoundedContinuousFunction.norm_le lpNorm_nonneg).mpr
    have hAe : (fun x => max ‖f x‖ M) =ᵐ[(volume : Measure Space)] fun _ => M :=
      (ae_le_lpNorm_exponent_top hf).mono fun _ hx => max_eq_right hx
    have hAll := Measure.eq_of_ae_eq hAe (f.continuous.norm.max continuous_const) continuous_const
    exact fun x => (le_max_left _ _).trans (congrFun hAll x).le

/-- The spatial essential supremum of the actual residual is a closed
time path. Its construction uses only two spatial derivatives. -/
theorem massResidual_slice_lpNorm_of_finiteTrace {T : ℝ}
    (c : SpaceTime → ℝ) (v : SpaceTime → Space)
    (Γ : List Space → Trace T (HilbertSpatialL2 ℝ))
    (hΓ : ∀ t, HasSpatialWeakDerivativesTo 2 (fun l => Γ l t))
    (hRep : ∀ (t : Icc (0:ℝ) T), (Γ [] t : Space → ℝ) =ᵐ[volume]
      fun x => relativeMassResidual (fun z => (c z)⁻¹) v (t,x)) :
    let g := relativeMassResidual (fun z => (c z)⁻¹) v
    (∀ t ∈ Icc 0 T, MemLp (fun x => g (t,x)) ⊤ (volume : Measure Space)) ∧
      ContinuousOn (fun t => lpNorm (fun x => g (t,x)) ⊤ (volume : Measure Space)) (Icc 0 T) := by
  intro g
  let I := Icc (0:ℝ) T
  let μ : Measure Space := volume
  obtain ⟨B,hB⟩ := exists_finiteSobolev_boundedSpatialTrace 2 Γ hΓ
  have hAE (t : I) : (B [] t : Space → ℝ) =ᵐ[μ] fun x => g (t,x) :=
    (hB [] (by simp) t).symm.trans (hRep t)
  have hBm (t : I) : MemLp (B [] t : Space → ℝ) ⊤ μ :=
    memLp_top_of_bound (B [] t).continuous.aestronglyMeasurable ‖B [] t‖
      (Eventually.of_forall (B [] t).norm_coe_le_norm)
  have hMem (t : I) : MemLp (fun x => g (t,x)) ⊤ μ := (memLp_congr_ae (hAE t)).mp (hBm t)
  have hNorm (t : I) : lpNorm (fun x => g (t,x)) ⊤ μ = ‖B [] t‖ := by
    rw [← toReal_eLpNorm (hMem t).1,← eLpNorm_congr_ae (hAE t),toReal_eLpNorm (hBm t).1]
    exact lpNorm_top_eq_boundedContinuousFunction_norm (B [] t)
  exact ⟨fun t ht => hMem ⟨t,ht⟩,continuousOn_iff_continuous_domRestrict.mpr
    ((B []).continuous.norm.congr fun t => (hNorm t).symm)⟩

theorem velocityJacobian_slice_lpNorm_continuous {T : ℝ} (v : SpaceTime → Space)
    (hv : ∀ t : Icc (0:ℝ) T, ContDiff ℝ ∞ (fun x => v (t,x)))
    (hTrace : HasContinuousBoundedSpatialDerivativesTo 1 (fun (t : Icc (0:ℝ) T) x => v (t,x))) :
    ContinuousOn (fun t => lpNorm (fun x => velocityJacobian v (t,x)) ⊤ (volume : Measure Space))
      (Icc 0 T) := by
  obtain ⟨F,hF,hRep⟩ := hTrace.fderiv hv [] (by simp)
  have hNorm (t : Icc (0:ℝ) T) :
      lpNorm (fun x => velocityJacobian v (t,x)) ⊤ (volume : Measure Space) = ‖F t‖ := by
    have hEq : (F t : Space → Space →L[ℝ] Space) = fun x => velocityJacobian v (t,x) :=
      funext (hRep t)
    rw [← hEq]
    exact lpNorm_top_eq_boundedContinuousFunction_norm (F t)
  apply continuousOn_iff_continuous_domRestrict.mpr
  exact hF.norm.congr fun t => (hNorm t).symm

theorem integral_velocityJacobian_le_of_uniform_bound {T A : ℝ} (hT : 0 ≤ T) (hA : 0 ≤ A)
    (v : SpaceTime → Space)
    (hv : ∀ t : Icc (0:ℝ) T, ContDiff ℝ ∞ (fun x => v (t,x)))
    (hTrace : HasContinuousBoundedSpatialDerivativesTo 1 (fun (t : Icc (0:ℝ) T) x => v (t,x)))
    (hBound : ∀ (t : Icc (0:ℝ) T) x, ‖velocityJacobian v (t,x)‖ ≤ A) :
    (∫ t in 0..T, lpNorm (fun x => velocityJacobian v (t,x)) ⊤ (volume : Measure Space)) ≤ T*A := by
  let M (t : ℝ) := lpNorm (fun x => velocityJacobian v (t,x)) ⊤ (volume : Measure Space)
  have hM : IntervalIntegrable M volume 0 T :=
    (velocityJacobian_slice_lpNorm_continuous v hv hTrace).intervalIntegrable_of_Icc hT
  obtain ⟨F,_,hF⟩ := hTrace.fderiv hv [] (by simp)
  have hLe (t : ℝ) (ht : t ∈ Icc 0 T) : M t ≤ A := by
    let s : Icc (0:ℝ) T := ⟨t,ht⟩
    have hEq : (F s : Space → Space →L[ℝ] Space) = fun x => velocityJacobian v (t,x) :=
      funext (hF s)
    change lpNorm (fun x => velocityJacobian v (t,x)) ⊤ (volume : Measure Space) ≤ A
    rw [← hEq,lpNorm_top_eq_boundedContinuousFunction_norm]
    apply (BoundedContinuousFunction.norm_le hA).mpr
    intro x
    change ‖(F s : Space → Space →L[ℝ] Space) x‖ ≤ A
    rw [hEq]
    exact hBound s x
  calc
    _ ≤ ∫ _ in 0..T, A := intervalIntegral.integral_mono_on hT hM intervalIntegrable_const hLe
    _ = _ := by rw [intervalIntegral.integral_const,sub_zero,smul_eq_mul]

theorem integral_velocityJacobian_add_le {T δ : ℝ} (hT : 0 ≤ T)
    (v w : SpaceTime → Space)
    (hv : ∀ t : Icc (0:ℝ) T, ContDiff ℝ ∞ (fun x => v (t,x)))
    (hw : ∀ t : Icc (0:ℝ) T, ContDiff ℝ ∞ (fun x => w (t,x)))
    (hVtr : HasContinuousBoundedSpatialDerivativesTo 1 (fun (t : Icc (0:ℝ) T) x => v (t,x)))
    (hWtr : HasContinuousBoundedSpatialDerivativesTo 1 (fun (t : Icc (0:ℝ) T) x => w (t,x)))
    (hδ : ∀ (t : Icc (0:ℝ) T) x, ‖velocityJacobian w (t,x)‖ ≤ δ) :
    (∫ t in 0..T, lpNorm (fun x => velocityJacobian (v+w) (t,x)) ⊤ (volume : Measure Space)) ≤
      (∫ t in 0..T, lpNorm (fun x => velocityJacobian v (t,x)) ⊤ (volume : Measure Space))+T*δ := by
  let I := Icc (0:ℝ) T
  let μ : Measure Space := volume
  let M (u : SpaceTime → Space) (t : ℝ) := lpNorm (fun x => velocityJacobian u (t,x)) ⊤ μ
  have hδ₀ : 0 ≤ δ := (norm_nonneg _).trans (hδ ⟨0,le_rfl,hT⟩ 0)
  have hV : IntervalIntegrable (M v) volume 0 T :=
    (velocityJacobian_slice_lpNorm_continuous v hv hVtr).intervalIntegrable_of_Icc hT
  have hVW : IntervalIntegrable (M (v+w)) volume 0 T :=
    (velocityJacobian_slice_lpNorm_continuous (v+w) (fun t => (hv t).add (hw t))
    (hVtr.add hWtr hv hw)).intervalIntegrable_of_Icc hT
  obtain ⟨F,_,hF⟩ := hVtr.fderiv hv [] (by simp)
  have hPoint (t : ℝ) (ht : t ∈ I) : M (v+w) t ≤ M v t+δ := by
    let s : I := ⟨t,ht⟩
    let f (x : Space) := velocityJacobian v (t,x)
    let g (x : Space) := velocityJacobian w (t,x)
    have hEq : (F s : Space → Space →L[ℝ] Space) = f := funext (hF s)
    have hf : MemLp f ⊤ μ := hEq ▸ memLp_top_of_bound
      (F s).continuous.aestronglyMeasurable ‖F s‖ (Eventually.of_forall (F s).norm_coe_le_norm)
    have hgc : Continuous g := (hw s).continuous_fderiv (by simp)
    have hgb : ∀ᵐ x ∂μ, ‖g x‖ ≤ δ := Eventually.of_forall (hδ s)
    have hg := memLp_top_of_bound hgc.aestronglyMeasurable δ hgb
    have hG : lpNorm g ⊤ μ ≤ δ := by
      have hEss : eLpNorm g ⊤ μ ≤ ENNReal.ofReal δ := eLpNormEssSup_le_of_ae_bound hgb
      rw [← toReal_eLpNorm hg.1]
      simpa only [ENNReal.toReal_ofReal hδ₀] using ENNReal.toReal_mono ENNReal.ofReal_ne_top hEss
    have hSum : (fun x => velocityJacobian (v+w) (t,x)) = f+g := by
      funext x
      change fderiv ℝ (fun y => v (t,y)+w (t,y)) x = f x+g x
      exact ((hv s).differentiable (by simp) x).hasFDerivAt.add
        ((hw s).differentiable (by simp) x).hasFDerivAt |>.fderiv
    change lpNorm (fun x => velocityJacobian (v+w) (t,x)) ⊤ μ ≤ lpNorm f ⊤ μ+δ
    rw [hSum]
    exact (lpNorm_add_le hf (by norm_num)).trans (add_le_add le_rfl hG)
  change (∫ t in 0..T, M (v+w) t) ≤ (∫ t in 0..T, M v t)+T*δ
  calc
    _ ≤ ∫ t in 0..T, M v t+δ :=
      intervalIntegral.integral_mono_on hT hVW (hV.add intervalIntegrable_const) hPoint
    _ = _ := by
      rw [intervalIntegral.integral_add hV intervalIntegrable_const,intervalIntegral.integral_const,
        sub_zero,smul_eq_mul]

end ChaplyginBlowup.Acoustic
