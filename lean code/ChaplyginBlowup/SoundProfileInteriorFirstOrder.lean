import ChaplyginBlowup.SoundProfileActualPacketFirstOrder
import ChaplyginBlowup.PreparedPacketExteriorCoefficients
import ChaplyginBlowup.PreparedPacketFirstOrderFromResidual

/-! The interior Newton coefficients use the actual first wave, the
higher profiles, and the mass residual of the same candidate. -/

noncomputable section

open Set Filter ContinuousLinearMap
open scoped ContDiff Topology RealInnerProductSpace

namespace ChaplyginBlowup.Acoustic

open DerivativeWeight

/-- For the actual transported phase, the time component costs only
the velocity value times the physical spatial normal. -/
theorem norm_fderiv_phase_le_of_materialDerivative_eq_zero
    {φ : SpaceTime → ℝ} {v : SpaceTime → Space} {z : SpaceTime}
    (hφ : DifferentiableAt ℝ φ z) (hTransport : materialDerivative v φ z = 0) :
    ‖fderiv ℝ φ z‖ ≤ (1+‖v z‖)*‖spatialGradient φ z‖ := by
  let D := fderiv ℝ φ z
  have h₀ : D (1,v z) = 0 := hTransport
  apply opNorm_le_bound _ (by positivity)
  intro d
  have hSplit : d = d.1 • ((1,v z) : SpaceTime)+(0,d.2-d.1 • v z) := by
    ext <;> simp
  have hEq : D d = ⟪spatialGradient φ z,d.2-d.1 • v z⟫ := by
    calc
      D d = D (d.1 • ((1,v z) : SpaceTime)+(0,d.2-d.1 • v z)) := congrArg D hSplit
      _ = D (0,d.2-d.1 • v z) := by rw [map_add,map_smul,h₀,smul_zero,zero_add]
      _ = _ := (spatialGradient_inner hφ _).symm
  have hBound : ‖d.2-d.1 • v z‖ ≤ (1+‖v z‖)*‖d‖ := by
    calc
      _ ≤ ‖d.2‖+‖d.1‖*‖v z‖ := by rw [← norm_smul]; exact norm_sub_le _ _
      _ ≤ ‖d‖+‖d‖*‖v z‖ := add_le_add (norm_snd_le d) (mul_le_mul_of_nonneg_right (norm_fst_le d) (norm_nonneg _))
      _ = _ := by ring
  rw [hEq]
  exact (norm_inner_le_norm (𝕜 := ℝ) _ _).trans ((mul_le_mul_of_nonneg_left hBound (norm_nonneg _)).trans_eq (by ring))

set_option maxHeartbeats 11500000 in
theorem ClosedSoundProfilePrefix.firstOrderCoefficients_of_completedPacket
    {T w R Peak freq Dₐ Dφ F Dγ : ℝ} {N : ℕ} (hN : 2 ≤ N)
    {X normal a v : SpaceTime → Space} {K : Set Space} {c φ : SpaceTime → ℝ}
    {f : ℝ → ℝ} {amp : Icc (0:ℝ) T → ℝ}
    (P : ClosedSoundProfilePrefix T w R N N X normal K (fun z => (v z,c z)) φ amp (fun z => (f z.2 • a z.1,0)))
    (hT : 0 < T) (hf : 1 ≤ freq) (hPeak : 0 ≤ Peak) (hAmp : ∀ t, 0 < amp t ∧ amp t ≤ Peak)
    (t : ℝ) (ht : t ∈ Ioo 0 T) (x : Space) (c₁ : SpaceTime → ℝ) (v₁ : SpaceTime → Space) :
    let z : SpaceTime := (t,x)
    let S := Icc (0:ℝ) T ×ˢ (univ : Set Space)
    let Bword := 1+∑ i ∈ Finset.Icc 1 N, ∑ j ∈ Finset.range 4, (P.meanCap i j+Peak*P.oscillationCap i j)
    let Bflow := ‖soundFibreEquiv.symm.toContinuousLinearMap‖*Bword*weight 1 P.A P.r
    let C := ((Finset.Icc 2 N).card:ℝ)*Bflow
    let U (q : SpaceTime) := ∑ i ∈ Finset.Icc 1 N, (freq⁻¹)^i •
      (P.mean i q+P.oscillation i (phaseGraph freq φ q))
    EqOn (fun q => (v₁ q,c₁ q)) (fun q => (v q,c q)+U q) S →
    DifferentiableAt ℝ a z → DifferentiableAt ℝ φ z → DifferentiableAt ℝ f (freq*φ z) →
    ‖fderiv ℝ a z‖ ≤ Dₐ → ‖fderiv ℝ φ z‖ ≤ Dφ → |f (freq*φ z)| ≤ F →
    DifferentiableAt ℝ c z → DifferentiableAt ℝ v z →
    |relativeMassResidual (fun q => (c₁ q)⁻¹) v₁ z-relativeMassResidual (fun q => (c q)⁻¹) v z| ≤ Dγ →
    ‖newtonFirstOrderCoefficients c₁ v₁ z-newtonFirstOrderCoefficients c v z‖ ≤
      2*(|deriv f (freq*φ z)| * ‖a z‖*‖fderiv ℝ φ z‖)+(2*(F*Dₐ)+15*C*(1+Dφ))*freq⁻¹+Dγ := by
  intro z S Bword Bflow C U hRep ha hφ hFdiff hDₐ hDφ hF hc hv hγ
  let s (q : SpaceTime) := (U q).snd
  let u (q : SpaceTime) := (U q).fst
  have hOpen : IsOpen (Ioo (0:ℝ) T ×ˢ (univ : Set Space)) := isOpen_Ioo.prod isOpen_univ
  have hSlab : S ∈ 𝓝 z := Filter.mem_of_superset (hOpen.mem_nhds (show z ∈ _ from ⟨ht,mem_univ x⟩))
    (prod_mono Ioo_subset_Icc_self Subset.rfl)
  have hNear : (fun q => (v₁ q,c₁ q)) =ᶠ[𝓝 z] (fun q => (v q,c q)+U q) := by
    filter_upwards [hSlab] with q hq
    exact hRep hq
  have hSound : c₁ =ᶠ[𝓝 z] c+s := hNear.fun_comp Prod.snd
  have hVel : v₁ =ᶠ[𝓝 z] v+u := hNear.fun_comp Prod.fst
  have hInv : (fun q => (c₁ q)⁻¹) =ᶠ[𝓝 z] (fun q => ((c+s) q)⁻¹) := hSound.fun_comp (fun b => b⁻¹)
  have hLift : Tendsto (fun y : Space => (t,y)) (𝓝 x) (𝓝 z) :=
    (continuous_const.prodMk continuous_id).continuousAt
  have hVelX : (fun y : Space => v₁ (z.1,y)) =ᶠ[𝓝 z.2] (fun y : Space => (v+u) (z.1,y)) :=
    hVel.comp_tendsto hLift
  have hDiv : spatialDivergence v₁ z = spatialDivergence (v+u) z := by
    unfold spatialDivergence divergence
    rw [hVelX.fderiv_eq]
  have hMass : relativeMassResidual (fun q => (c₁ q)⁻¹) v₁ z =
      relativeMassResidual (fun q => ((c+s) q)⁻¹) (v+u) z := by
    unfold relativeMassResidual materialDerivative
    simp only [hDiv,hInv.fderiv_eq,hSound.eq_of_nhds,hVel.eq_of_nhds]
  rw [hMass] at hγ
  obtain ⟨hu,hs,_,_,hDu,hDs⟩ := P.actualPacket_firstOrder hN hT hf hPeak hAmp t ht x
    ha hφ hFdiff le_rfl hDₐ le_rfl hF le_rfl
  have hC : 0 ≤ C := mul_nonneg (Nat.cast_nonneg _) (P.preparedLevelReadouts hT hPeak hAmp).2.1
  have hFreq := inv_nonneg.mpr (zero_le_one.trans hf)
  have hHigher : (5*C)*(1+‖fderiv ℝ φ z‖)*freq⁻¹ ≤ (5*C)*(1+Dφ)*freq⁻¹ :=
    mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left (add_le_add le_rfl hDφ) (by positivity)) hFreq
  rw [newtonFirstOrderCoefficients_eq_of_eventuallyEq hSound hVel]
  let fast := |deriv f (freq*φ z)| * ‖a z‖*‖fderiv ℝ φ z‖
  let H₀ := (5*C)*(1+‖fderiv ℝ φ z‖)*freq⁻¹
  let H₁ := (5*C)*(1+Dφ)*freq⁻¹
  let slow := F*Dₐ*freq⁻¹
  change ‖fderiv ℝ u z‖ ≤ slow+fast+H₀ at hDu
  change ‖fderiv ℝ s z‖ ≤ H₀ at hDs
  calc
    _ ≤ H₀+2*(slow+fast+H₀)+Dγ := newtonFirstOrderCoefficients_add_sub_le_of_massResidual hc hs hv hu hDs hDu hγ
    _ ≤ H₁+2*(slow+fast+H₁)+Dγ := add_le_add (add_le_add hHigher
      (mul_le_mul_of_nonneg_left (add_le_add le_rfl hHigher) zero_le_two)) le_rfl
    _ = _ := by dsimp only [H₁,slow,fast]; ring

end ChaplyginBlowup.Acoustic
