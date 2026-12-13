import ChaplyginBlowup.PiolaContinuousSourceTimeNorm
import ChaplyginBlowup.CorrectedMaterialSobolevSum
import ChaplyginBlowup.JacobiMassSlabReadout

/-! Use the actual G₀ and G₁ with the density-to-volume map of the
same Jacobi equation. For G₁ retain the continuous trace as well. -/
noncomputable section
open Set Filter MeasureTheory ContinuousLinearMap
namespace ChaplyginBlowup.Acoustic
open TimeSobolev Helmholtz

theorem massSlab_readout_eq_of_spatial_representative {T : ℝ} {ρ : SpaceTime → ℝ}
    {g : MassSlabL2 T ρ} {Y Z : TimeL2 T SpatialL2}
    (hY : ∀ᵐ t ∂timeMeasure T, ∀ᵐ x ∂(volume : Measure Space), Y t x = g (t,x))
    (hZ : ∀ᵐ t ∂timeMeasure T, ∀ᵐ x ∂(volume : Measure Space), Z t x = g (t,x)) : Y = Z := by
  apply Lp.ext
  filter_upwards [hY,hZ] with t ht ht'
  apply Lp.ext
  filter_upwards [ht,ht'] with x hy hz
  exact hy.trans hz.symm

set_option maxHeartbeats 2600000 in
theorem physicalDoubleSource_slabBounds {T : ℝ} (hT : 0 ≤ T) {b m : ℕ} (hbm : b ≤ m)
    {ρ : SpaceTime → ℝ} (N : MassSlabL2 T ρ →L[ℝ] TimeL2 T SpatialL2)
    (hN : ∀ g, ∀ᵐ t ∂timeMeasure T, ∀ᵐ x ∂(volume : Measure Space), N g t x = g (t,x))
    (g₀ g₁ : MassSlabL2 T ρ) (A : List Space → spaceFirstL2 T) (S : List Space → Trace T SpatialL2)
    (hA : HasSpatialWeakDerivativesTo m A)
    (hA₀ : ∀ᵐ t ∂timeMeasure T, ∀ᵐ x ∂(volume : Measure Space), (slabSpatialSlices T).symm (A []) t x = g₀ (t,x))
    (hS : ∀ t, HasSpatialWeakDerivativesTo m (fun l => S l t))
    (hS₀ : ∀ᵐ t ∂timeMeasure T, ∀ᵐ x ∂(volume : Measure Space), traceExtension hT (S []) t x = g₁ (t,x)) :
    traceToLp hT (S []) = N g₁ ∧
    HasSlabSobolevBounds b m (N g₀) (labelTimeSobolevNorm A b) (labelTimeSobolevNorm A m) ∧
    HasSlabSobolevBounds b m (N g₁)
      ((2:ℝ)^b*(Real.sqrt T*‖spatialSobolevTraceSize S b‖))
      ((2:ℝ)^m*(Real.sqrt T*‖spatialSobolevTraceSize S m‖)) := by
  have hSrep : ∀ᵐ t ∂timeMeasure T, ∀ᵐ x ∂(volume : Measure Space), traceToLp hT (S []) t x = g₁ (t,x) := by
    filter_upwards [traceToLp_ae hT (S []),hS₀] with t ht hs
    rw [ht]
    exact hs
  have hEq := massSlab_readout_eq_of_spatial_representative (g := g₁) (Y := traceToLp hT (S []))
    (Z := N g₁) hSrep (hN g₁)
  have hBase := massSlab_readout_eq_of_spatial_representative (g := g₀)
    (Y := (slabSpatialSlices T).symm (A [])) (Z := N g₀) hA₀ (hN g₀)
  have hAeq : A [] = slabSpatialSlices T (N g₀) := by
    rw [← hBase,LinearIsometryEquiv.apply_symm_apply]
  have hLo := timeSobolev_bound_of_continuousPhysicalSource hT b S
    (fun t l i hl => hS t l i (hl.trans_le hbm))
  obtain ⟨hTop,_,hh⟩ := timeSobolev_bound_of_continuousPhysicalSource hT m S hS
  exact ⟨hEq,⟨A,hAeq,hA,le_rfl,le_rfl⟩,
    ⟨fun l => slabSpatialSlices T (traceToLp hT (S l)),congrArg (slabSpatialSlices T) hEq,hTop,hLo.2.2,hh⟩⟩

set_option maxHeartbeats 3000000 in
theorem physicalDoubleSource_slabBounds_of_source_sizes {T P L H : ℝ}
    (hT : 0 < T) (hP : 2 ≤ P) (hL : 0 ≤ L) (hH : 0 ≤ H) {b m a : ℕ} (hbm : b ≤ m)
    {ρ : SpaceTime → ℝ} (N : MassSlabL2 T ρ →L[ℝ] TimeL2 T SpatialL2)
    (hN : ∀ g, ∀ᵐ t ∂timeMeasure T, ∀ᵐ x ∂(volume : Measure Space), N g t x = g (t,x))
    (g₀ g₁ u : MassSlabL2 T ρ) (A V : List Space → spaceFirstL2 T) (S : List Space → Trace T SpatialL2)
    (hA : HasSpatialWeakDerivativesTo m A) (hV : HasSpatialWeakDerivativesTo m V)
    (hA₀ : ∀ᵐ t ∂timeMeasure T, ∀ᵐ x ∂(volume : Measure Space), (slabSpatialSlices T).symm (A []) t x = g₀ (t,x))
    (hV₀ : ∀ᵐ t ∂timeMeasure T, ∀ᵐ x ∂(volume : Measure Space), (slabSpatialSlices T).symm (V []) t x = u (t,x))
    (hS : ∀ t, HasSpatialWeakDerivativesTo m (fun l => S l t))
    (hS₀ : ∀ᵐ t ∂timeMeasure T, ∀ᵐ x ∂(volume : Measure Space), traceExtension hT.le (S []) t x = g₁ (t,x)) :
    let X := ((m:ℝ)+1)^3*Real.log ((m:ℝ)+2)
    let C (i : ℕ) := P^(i*(m+1))*Real.exp ((i:ℝ)*X)
    let a' := b+2*a+2
    Real.sqrt T ≤ P^a →
    labelTimeSobolevNorm A b ≤ P^a*L → labelTimeSobolevNorm A m ≤ C a*H →
    labelTimeSobolevNorm V b ≤ P^a*L → labelTimeSobolevNorm V m ≤ C a*H →
    ‖spatialSobolevTraceSize S b‖ ≤ P^a*L → ‖spatialSobolevTraceSize S m‖ ≤ C a*H →
    traceToLp hT.le (S []) = N g₁ ∧
      HasSlabSobolevBounds b m (N g₀) (P^a'*L) (C a'*H) ∧
      HasSlabSobolevBounds b m (N g₁) (P^a'*L) (C a'*H) ∧
      HasSlabSobolevBounds b m (N u) (P^a'*L) (C a'*H) := by
  intro X C a' hTime ha₀ ha₁ hv₀ hv₁ hs₀ hs₁
  obtain ⟨hEq,hg₀,hg₁⟩ := physicalDoubleSource_slabBounds hT.le hbm N hN g₀ g₁ A S hA hA₀ hS hS₀
  have he := massSlab_readout_eq_of_spatial_representative (g := u) (Y := (slabSpatialSlices T).symm (V []))
    (Z := N u) hV₀ (hN u)
  have hv : V [] = slabSpatialSlices T (N u) := by rw [← he,LinearIsometryEquiv.apply_symm_apply]
  let F := P^(m+1)*Real.exp X
  have hx : 0 ≤ X := mul_nonneg (by positivity) (Real.log_nonneg (by linarith only [Nat.cast_nonneg (α := ℝ) m]))
  have hP₁ := one_le_two.trans hP
  have hP₀ := zero_le_two.trans hP
  have hPF : P^(m+1) ≤ F := le_mul_of_one_le_right (by positivity) (Real.one_le_exp hx)
  have hP' : P ≤ F :=
    (by simpa only [pow_one] using pow_le_pow_right₀ hP₁ (show 1 ≤ m+1 by omega) : P ≤ P^(m+1)).trans hPF
  have hF₁ := hP₁.trans hP'
  have hE (j : ℕ) : F^j = C j := by
    dsimp only [F,C]
    rw [mul_pow,←pow_mul,←Real.exp_nat_mul,Nat.mul_comm (m+1) j]
  have haa : a ≤ a' := by dsimp only [a']; omega
  have hLow := mul_le_mul_of_nonneg_right (pow_le_pow_right₀ hP₁ haa) hL
  have hW : C a ≤ C a' := by
    rw [←hE,←hE]
    exact pow_le_pow_right₀ hF₁ haa
  have hHigh := mul_le_mul_of_nonneg_right hW hH
  have hSL : (2:ℝ)^b*(Real.sqrt T*‖spatialSobolevTraceSize S b‖) ≤ P^a'*L := calc
    _ ≤ P^b*(P^a*(P^a*L)) := mul_le_mul (pow_le_pow_left₀ zero_le_two hP _)
      (mul_le_mul hTime hs₀ (norm_nonneg _) (by positivity)) (by positivity) (by positivity)
    _ = P^(b+a+a)*L := by simp only [pow_add]; ring
    _ ≤ _ := mul_le_mul_of_nonneg_right (pow_le_pow_right₀ hP₁ (by dsimp only [a']; omega)) hL
  have h₂ := (pow_le_pow_left₀ zero_le_two hP m).trans ((pow_le_pow_right₀ hP₁ (Nat.le_succ m)).trans hPF)
  have hSH : (2:ℝ)^m*(Real.sqrt T*‖spatialSobolevTraceSize S m‖) ≤ C a'*H := calc
    _ ≤ F*(F^a*(F^a*H)) := mul_le_mul h₂ (mul_le_mul
      (hTime.trans (pow_le_pow_left₀ hP₀ hP' _)) (by rw [hE]; exact hs₁)
      (norm_nonneg _) (by positivity)) (by positivity) (zero_le_one.trans hF₁)
    _ = F^(a+a+1)*H := by rw [pow_succ',pow_add]; ring
    _ ≤ _ := by rw [←hE]; exact mul_le_mul_of_nonneg_right (pow_le_pow_right₀ hF₁ (by dsimp only [a']; omega)) hH
  exact ⟨hEq,hg₀.mono (ha₀.trans hLow) (ha₁.trans hHigh),hg₁.mono hSL hSH,
    ⟨V,hv,hV,hv₀.trans hLow,hv₁.trans hHigh⟩⟩

end ChaplyginBlowup.Acoustic
