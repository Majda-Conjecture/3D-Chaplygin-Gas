import ChaplyginBlowup.ManuscriptNewtonGeometryVariationBounds
import ChaplyginBlowup.ManuscriptNewtonCoercivityVariation

/-! The signed curvature and the mass integral keep the prepared
coercivity margin under the actual second-order perturbation. -/

noncomputable section

open Set MeasureTheory
open scoped ContDiff RealInnerProductSpace
namespace ChaplyginBlowup.Acoustic

theorem norm_fderiv_velocityJacobian_le_spatial_and_mixed
    {w : SpaceTime → Space} (hw : ContDiff ℝ 2 w) (t : ℝ) (x : Space) :
    ‖fderiv ℝ (velocityJacobian w) (t,x)‖ ≤
      ‖velocityJacobian (directional (1,0) w) (t,x)‖+
      ‖iteratedFDeriv ℝ 2 (fun y => w (t,y)) x‖ := by
  let J := velocityJacobian w
  let z : SpaceTime := (t,x)
  let D := fderiv ℝ J z
  let B := fderiv ℝ (fun y => J (t,y)) x
  let A := velocityJacobian (directional (1,0) w) z
  have hJ : DifferentiableAt ℝ J z :=
    ((velocityJacobian_contDiffOn_one_of_two isOpen_univ hw.contDiffOn).contDiffAt
      (isOpen_univ.mem_nhds (mem_univ z))).differentiableAt one_ne_zero
  have hDA : D (1,0) = A :=
    (hasDerivAt_timeSlice (z := z) hJ).unique
      (velocityJacobian_timeDerivative_of_contDiffTwo isOpen_univ hw.contDiffOn (mem_univ z))
  have hDB : B = D.comp (ContinuousLinearMap.inr ℝ ℝ Space) :=
    (hJ.hasFDerivAt.comp x (hasFDerivAt_prodMk_right t x)).fderiv
  have hB : ‖B‖ = ‖iteratedFDeriv ℝ 2 (fun y => w (t,y)) x‖ := by
    change ‖fderiv ℝ (fderiv ℝ (fun y => w (t,y))) x‖ = _
    rw [← norm_iteratedFDeriv_one, norm_iteratedFDeriv_fderiv]
  change ‖D‖ ≤ ‖A‖+_
  rw [← hB]
  apply ContinuousLinearMap.opNorm_le_bound _ (by positivity)
  intro p
  have hp : p = p.1 • ((1,0) : SpaceTime)+(0,p.2) := by ext <;> simp
  have h : D p = p.1 • A+B p.2 := by
    conv_lhs => rw [hp,map_add,map_smul,hDA]
    rw [hDB]
    rfl
  rw [h,add_mul]
  exact (norm_add_le _ _).trans (add_le_add
    (by
      rw [norm_smul]
      exact (mul_le_mul_of_nonneg_right (norm_fst_le p) (norm_nonneg A)).trans_eq (mul_comm _ _))
    ((B.le_opNorm p.2).trans (mul_le_mul_of_nonneg_left (norm_snd_le p) (norm_nonneg B))))

theorem norm_jacobiCurvature_invSound_add_sub_le_of_trialCaps
    {c s : SpaceTime → ℝ} {v w : SpaceTime → Space} {z : SpaceTime} {K V H δ : ℝ}
    (hv : ContDiff ℝ 2 v) (hw : ContDiff ℝ 2 w) (hc : ContDiff ℝ 2 c) (hs : ContDiff ℝ 2 s)
    (hC₀ : c z ≠ 0) (hC₁ : (c+s) z ≠ 0) (hδ : 0 ≤ δ) (hδ₁ : δ ≤ 1)
    (hV : ‖(v+w) z‖ ≤ V) (hH : 0 ≤ H) (hK : ‖velocityJacobian v z‖ ≤ K)
    (hK₁ : ‖fderiv ℝ (velocityJacobian v) z‖ ≤ K)
    (hW : ‖w z‖ ≤ δ) (hJ : ‖velocityJacobian w z‖ ≤ δ)
    (hJ₁ : ‖fderiv ℝ (velocityJacobian w) z‖ ≤ δ) :
    let γ := relativeMassResidual (fun y => (c y)⁻¹) v z
    let Γ := relativeMassResidual (fun y => ((c+s) y)⁻¹) (v+w) z
    |γ| ≤ K → |Γ-γ| ≤ H*δ →
    ‖jacobiCurvature (fun y => ((c+s) y)⁻¹) (v+w) z-jacobiCurvature (fun y => (c y)⁻¹) v z‖ ≤
      (H*(K+1)+4*K+V+2)*δ := by
  intro γ Γ hγ hΓ
  have hK₀ := (norm_nonneg _).trans hK
  have hV₀ := (norm_nonneg _).trans hV
  have hJet : ‖materialDerivative (v+w) (velocityJacobian w) z‖ ≤ δ*(1+V) := by
    let D := fderiv ℝ (velocityJacobian w) z
    have hProd : ‖((1,(v+w) z) : SpaceTime)‖ ≤ 1+V := by
      rw [Prod.norm_def,norm_one]
      exact max_le (by linarith only [hV₀]) (by linarith only [hV])
    exact (D.le_opNorm _).trans (mul_le_mul hJ₁ hProd (norm_nonneg _) hδ)
  have hJsmall := hJ.trans hδ₁
  have hSquare : ‖velocityJacobian w z‖^2 ≤ δ := by
    rw [pow_two]
    exact (mul_le_mul hJ hJsmall (norm_nonneg _) hδ).trans_eq (mul_one _)
  calc
    _ ≤ |Γ-γ| * (‖velocityJacobian v z‖+‖velocityJacobian w z‖)+
        |γ| * ‖velocityJacobian w z‖+‖materialDerivative (v+w) (velocityJacobian w) z‖+
        ‖fderiv ℝ (velocityJacobian v) z‖*‖w z‖+
        ‖velocityJacobian v z‖*‖velocityJacobian w z‖+
        ‖velocityJacobian w z‖*‖velocityJacobian v z‖+‖velocityJacobian w z‖^2 :=
      norm_jacobiCurvature_invSound_add_sub_le hv hw hc hs hC₀ hC₁
    _ ≤ H*δ*(K+1)+K*δ+δ*(1+V)+K*δ+K*δ+δ*K+δ := by
      gcongr
    _ = _ := by ring

theorem preparedNewtonTrial_coercivity_margin_of_small_differences
    {T η K δΓ δQ : ℝ} (hT : 0 ≤ T) (hη : 0 < η) (hη' : η < 1/8)
    (hK : 0 ≤ K) (hQ : 0 ≤ δQ)
    (c₀ c : SpaceTime → ℝ) (v₀ v : SpaceTime → Space)
    (hM : ManuscriptNewtonTrialLowGeometry.massIntegral T c₀ v₀ ≤ η/2)
    (hMdiff : T*δΓ ≤ η/2) (hQbase : K*T^2/Real.pi^2 ≤ 1-4*η)
    (hQdiff : δQ*T^2/Real.pi^2 ≤ η) :
    let ρ₀ (z : SpaceTime) := (c₀ z)⁻¹
    let ρ (z : SpaceTime) := (c z)⁻¹
    let g₀ := relativeMassResidual ρ₀ v₀
    let g := relativeMassResidual ρ v
    let L₀ (t : ℝ) := lpNorm (fun x => g₀ (t,x)) ⊤ (volume : Measure Space)
    let L (t : ℝ) := lpNorm (fun x => g (t,x)) ⊤ (volume : Measure Space)
    (∀ t ∈ Icc 0 T, MemLp (fun x => g₀ (t,x)) ⊤ (volume : Measure Space)) →
    (∀ t ∈ Icc 0 T, MemLp (fun x => g (t,x)) ⊤ (volume : Measure Space)) →
    IntervalIntegrable L₀ volume 0 T → IntervalIntegrable L volume 0 T →
    (∀ t ∈ Icc 0 T, ∀ x, |g (t,x)-g₀ (t,x)| ≤ δΓ) →
    (∀ᵐ z ∂slabVolume T, ∀ q : Space, ⟪effectiveJacobiCurvature ρ₀ v₀ z q,q⟫ ≤ K*‖q‖^2) →
    (∀ᵐ z ∂slabVolume T, ‖jacobiCurvature ρ v z-jacobiCurvature ρ₀ v₀ z‖ ≤ δQ) →
    let M := ManuscriptNewtonTrialLowGeometry.massIntegral T c v
    M ≤ η ∧
    (∀ᵐ z ∂slabVolume T, ∀ q : Space, ⟪effectiveJacobiCurvature ρ v z q,q⟫ ≤ (K+δQ)*‖q‖^2) ∧
    2*η ≤ 1-((K+δQ)*T^2/Real.pi^2)*Real.exp M ∧ (T/Real.pi)*Real.exp (M/2) ≤ T := by
  intro ρ₀ ρ g₀ g L₀ L hL₀ hL hL₀i hLi hΔ hBase hΔQ M
  have hMass := abs_massIntegral_sub_le hT c₀ c v₀ v hL₀ hL hL₀i hLi hΔ
  have hMdiff' : M-ManuscriptNewtonTrialLowGeometry.massIntegral T c₀ v₀ ≤ η/2 :=
    (le_abs_self _).trans (hMass.trans hMdiff)
  have hMassFinal : M ≤ η := by linarith only [hM,hMdiff']
  have hRes : (K+δQ)*T^2/Real.pi^2 ≤ 1-3*η := by
    rw [add_mul,add_div]
    linarith only [hQbase,hQdiff]
  exact ⟨hMassFinal,preparedNewtonTrial_coercivity_margin hT hη hη' hK hQ
    c₀ c v₀ v hMassFinal hRes hBase hΔQ⟩

end ChaplyginBlowup.Acoustic
