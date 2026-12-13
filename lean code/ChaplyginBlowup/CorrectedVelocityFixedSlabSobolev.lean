import ChaplyginBlowup.MassProjectionFixedSlab
import ChaplyginBlowup.PiolaFixedSlabProduct
import ChaplyginBlowup.CorrectedMaterialMatrixAction
import ChaplyginBlowup.CorrectedMaterialSobolevSum

/-! Estimate the right hand side of the corrected material equation at a
fixed order, using the actual mass projection and the three actual matrices. -/

noncomputable section

open Set Filter MeasureTheory ContinuousLinearMap
open scoped ContDiff ENNReal RealInnerProductSpace

namespace ChaplyginBlowup.Acoustic

open TimeSobolev Helmholtz

set_option maxHeartbeats 15000000 in
theorem exists_fixed_correctedVelocity_materialSobolev
    {T κ d B Bmat a R : ℝ} {m n : ℕ} (hn : 4 ≤ n) (hm : m+2 ≤ n)
    (hκ : 0 < κ) (hd : 0 ≤ d) (hB : 0 ≤ B) (hBmat : 0 ≤ Bmat)
    (v : SpaceTime → Space) (ρ γ : SpaceTime → ℝ)
    (hρ : ∀ t ∈ Ioo 0 T, ContDiff ℝ ∞ (fun x => ρ (t,x)))
    (hRange : ∀ t ∈ Ioo 0 T, ∀ x, κ ≤ ρ (t,x) ∧ ρ (t,x) ≤ d)
    (hDensity : ∀ t ∈ Ioo 0 T, ∀ l : List Space, l.length ≤ m →
      MemLp (orderedDerivative l (densityOperator (fun x => ρ (t,x)))) ∞ (volume : Measure Space))
    (hDiff : ∀ t ∈ Ioo 0 T, ∀ l : List Space, l.length < m →
      let A := orderedDerivative l (densityOperator (fun x => ρ (t,x)))
      ContDiff ℝ 1 A ∧ ∃ D : ℝ, 0 ≤ D ∧ ∀ x, ‖fderiv ℝ A x‖ ≤ D)
    (hCap : ∀ t ∈ Ioo 0 T, ∀ I : List (Fin 3), I ≠ [] → I.length ≤ m →
      ∀ᵐ x ∂volume, ‖orderedDerivative (I.map axis) (densityOperator (fun y => ρ (t,y))) x‖ ≤ B)
    (Q : MassSlabL2 T ρ →L[ℝ] MassSlabL2 T ρ) (hQ : IsSliceSolenoidalProjection ρ Q)
    (hA : MemLp (velocityJacobian v) ∞ (slabMassMeasure T ρ))
    (hW : MemLp (fun y => ⟪v y,conjugatingLogGradient a R y.2⟫ •
      (1 : Space →L[ℝ] Space)) ∞ (slabMassMeasure T ρ))
    (hγ : MemLp (fun y => γ y/2) ∞ (slabMassMeasure T ρ))
    (K : CorrectedVelocityMatrix → List Space → SpaceTime → Space →L[ℝ] Space)
    (hK : ∀ k, FinitePiolaSpatialCoefficients T n (K k))
    (hKeq : ∀ k z, z ∈ (slabInterior T : Set SpaceTime) → K k [] z = k.field a R v γ z)
    (hKcap : ∀ k (I : List (Fin 3)), I.length ≤ m → ∀ᵐ z ∂labelSlabMeasure T, ‖K k (I.map axis) z‖ ≤ Bmat) :
    let μ := slabMassMeasure T ρ
    let A := operatorFieldOnL2 μ (hA.toLp _)
    let W := operatorFieldOnL2 μ (hW.toLp _)
    let S : ℝ →L[ℝ] Space →L[ℝ] Space := lsmul ℝ ℝ
    let D := operatorFieldOnL2 μ ((S.comp_memLp' hγ).toLp _)
    let Cp := (2:ℝ)^m*(1+(1+(2:ℝ)^m*B/κ)^m*((κ+d)/κ))*(3:ℝ)^(m+1)
    let Cm := (2:ℝ)^m*(1+(2:ℝ)^m)*Bmat
    let E := 2*max ((2:ℝ)^m) (max Cp Cm)
    ∃ N : MassSlabL2 T ρ →L[ℝ] TimeL2 T SpatialL2,
      (∀ f, ∀ᵐ t ∂timeMeasure T, ∀ᵐ x ∂volume, N f t x = f (t,x)) ∧
      (∀ f, IsPhysicalSlabProjection ρ false (N f) (N (Q f))) ∧
      ∀ (g₀ g₁ u : MassSlabL2 T ρ) {L : ℝ}, 0 ≤ L →
      HasSlabSobolevBounds m m (N g₀) L L → HasSlabSobolevBounds m m (N g₁) L L →
      HasSlabSobolevBounds m m (N u) L L →
      let z := u-Q g₁
      let H := (A-D-D) z
      let F := Q (g₀-A.adjoint (g₁-Q g₁)-(A-W) (z+Q g₁))+(H-Q H)
      HasSlabSobolevBounds m m (N z) (E^2*L) (E^2*L) ∧
        HasSlabSobolevBounds m m (N F) (E^8*L) (E^8*L) := by
  intro μ A W S D Cp Cm E
  obtain ⟨N,hN,hProj⟩ := exists_massSlab_projection_readout hκ
    (fun t ht => ⟨(hρ t ht).continuous,hRange t ht⟩) Q hQ
  have hLo : ∀ᵐ y ∂slabVolume T, κ ≤ ρ y :=
    (ae_restrict_mem (slabInterior T).isOpen.measurableSet).mono fun y hy => (hRange y.1 hy.1 y.2).1
  have hAC := Measure.absolutelyContinuous_of_le_smul (slabVolume_le_massMeasure hκ hLo)
  have hActs := correctedMaterial_matrix_action_ae (γ := γ) a R v hAC N hN hA hW hγ
  let I := slabSpatialSlices T
  have hEpow : 2*(2:ℝ)^m ≤ E := mul_le_mul_of_nonneg_left (le_max_left _ _) (by norm_num)
  have hE₁ : 1 ≤ E := (show (1:ℝ) ≤ 2*(2:ℝ)^m by
    have hTwo : 1 ≤ (2:ℝ)^m := one_le_pow₀ (by norm_num)
    linarith only [hTwo]).trans hEpow
  have hCp : Cp ≤ E/2 := by
    have h : Cp ≤ max ((2:ℝ)^m) (max Cp Cm) := (le_max_left Cp Cm).trans (le_max_right _ _)
    dsimp only [E]
    linarith only [h]
  have hCm : Cm ≤ E/2 := by
    have h : Cm ≤ max ((2:ℝ)^m) (max Cp Cm) := (le_max_right Cp Cm).trans (le_max_right _ _)
    dsimp only [E]
    linarith only [h]
  have hProjStep (f : MassSlabL2 T ρ) {l h : ℝ} (hf : HasSlabSobolevBounds m m (N f) l h)
      (grad : Bool) :
      HasSlabSobolevBounds m m (if grad then N (f-Q f) else N (Q f)) ((E/2)*l) ((E/2)*h) := by
    obtain ⟨V,hV₀,hV,hVlo,hVhi⟩ := hf
    have hPr : IsPhysicalSlabProjection ρ grad (I.symm (V [])) (if grad then N (f-Q f) else N (Q f)) := by
      rw [hV₀,I.symm_apply_apply]
      cases grad with
      | false => exact (hProj f).1
      | true => exact (hProj f).2
    obtain ⟨U,hU₀,hU,hUnorm⟩ :=
      exists_massProjection_fixedSlabSobolev hκ hd hB ρ hρ hRange hDensity hDiff hCap V hV _ grad hPr
    have hBound {s : ℝ} (hs : labelTimeSobolevNorm V m ≤ s) :
        labelTimeSobolevNorm U m ≤ (E/2)*s :=
      hUnorm.trans (mul_le_mul hCp hs (labelTimeSobolevNorm_nonneg _ _) (by positivity))
    exact ⟨U,hU₀,hU,hBound hVlo,hBound hVhi⟩
  have hMatrixStep (f : MassSlabL2 T ρ) {l h : ℝ} (hf : HasSlabSobolevBounds m m (N f) l h)
      (k : CorrectedVelocityMatrix) :
      let M := match k with
        | .transposeJacobian => A.adjoint
        | .weightDrift => A-W
        | .massResidual => A-D-D
      HasSlabSobolevBounds m m (N (M f)) ((E/2)*l) ((E/2)*h) := by
    intro M
    obtain ⟨V,hV₀,hV,hVlo,hVhi⟩ := hf
    let Z := piolaOrderedProduct (K k) V
    obtain ⟨hZ,hRep,hZn⟩ := (hK k).fixedSlabProduct hn hm hBmat (hKcap k) V hV
    have hZ₀ : Z [] = I (N (M f)) := by
      apply I.symm.injective
      rw [I.symm_apply_apply]
      apply Lp.ext
      filter_upwards [hRep,hActs f k,ae_timeInterior T] with t ht ha hi
      apply Lp.ext
      filter_upwards [ht,ha] with x hx hax
      rw [hx,hKeq k (t,x) ⟨hi,mem_univ x⟩,hV₀,I.symm_apply_apply]
      exact hax.symm
    have hBound {s : ℝ} (hs : labelTimeSobolevNorm V m ≤ s) :
        labelTimeSobolevNorm Z m ≤ (E/2)*s :=
      hZn.trans (mul_le_mul hCm hs (labelTimeSobolevNorm_nonneg _ _) (by positivity))
    exact ⟨Z,hZ₀,hZ,hBound hVlo,hBound hVhi⟩
  refine ⟨N,hN,fun f => (hProj f).1,?_⟩
  intro g₀ g₁ u L hL h₀ h₁ hu z H F
  have hEL : L ≤ E*L := le_mul_of_one_le_left hL hE₁
  have hLE : (E/2)*L ≤ E*L :=
    mul_le_mul_of_nonneg_right (by linarith only [hE₁]) hL
  have hQ₁ : HasSlabSobolevBounds m m (N (Q g₁)) (E*L) (E*L) :=
    (hProjStep g₁ h₁ false).mono hLE hLE
  have hZbound : (2:ℝ)^m*(E*L+E*L) ≤ E^2*L := calc
    _ = (2*(2:ℝ)^m)*(E*L) := by ring
    _ ≤ E*(E*L) := mul_le_mul_of_nonneg_right hEpow (mul_nonneg (zero_le_one.trans hE₁) hL)
    _ = _ := by ring
  have hz : HasSlabSobolevBounds m m (N z) (E^2*L) (E^2*L) := by
    simpa only [z,map_sub] using ((hu.mono hEL hEL).sub hQ₁).mono hZbound hZbound
  refine ⟨hz,?_⟩
  have hLz : 0 ≤ E^2*L := mul_nonneg (sq_nonneg E) hL
  have hzSrc : L ≤ E^2*L := le_mul_of_one_le_left hL (one_le_pow₀ hE₁)
  have hDouble {f : TimeL2 T SpatialL2} {l h : ℝ} (hf : HasSlabSobolevBounds m m f l h) :
      (E/2)*l ≤ E*l := by
    obtain ⟨V,_,_,hV,_⟩ := hf
    exact mul_le_mul_of_nonneg_right (by linarith only [hE₁])
      ((labelTimeSobolevNorm_nonneg V m).trans hV)
  have h := correctedMaterial_combine_slab_bounds N Q A.adjoint (A-W) (A-D-D)
    hLz hLz (B := 0) le_rfl hE₁ le_rfl hEpow hEpow
    (fun f _ _ hf => by
      simpa only [zero_mul,add_zero,Bool.false_eq_true,if_false,if_true] using
        And.intro ((hProjStep f hf false).mono (hDouble hf) le_rfl)
          ((hProjStep f hf true).mono (hDouble hf) le_rfl))
    (fun f _ _ hf M hM => by
      simp only [List.mem_cons,List.not_mem_nil,or_false] at hM
      rcases hM with rfl|rfl|rfl
      · simpa only [zero_mul,add_zero] using
          (hMatrixStep f hf .transposeJacobian).mono (hDouble hf) le_rfl
      · simpa only [zero_mul,add_zero] using
          (hMatrixStep f hf .weightDrift).mono (hDouble hf) le_rfl
      · simpa only [zero_mul,add_zero] using
          (hMatrixStep f hf .massResidual).mono (hDouble hf) le_rfl)
    g₀ g₁ z (h₀.mono hzSrc hzSrc) (h₁.mono hzSrc hzSrc) hz
  simpa only [F,H,zero_mul,add_zero,← mul_assoc,← pow_add] using h

end ChaplyginBlowup.Acoustic
