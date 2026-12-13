import ChaplyginBlowup.SoundProfileActualPacketFirstOrder
import ChaplyginBlowup.ClosedBackgroundCoefficientAgreement

/-! Preserve the fixed physical first-velocity bound on the same
candidate, including the one-sided time faces of the packet. -/

noncomputable section

open Set Filter ContinuousLinearMap
open scoped ContDiff Topology

namespace ChaplyginBlowup.Acoustic

open DerivativeWeight

private theorem closedVelocityJacobian_le_of_split {T Jold Jinc : ℝ} (hT : 0 < T)
    (v₁ v inc : SpaceTime → Space) (hv₁ : ContDiff ℝ 2 v₁)
    (hRep : EqOn v₁ (v+inc) (Icc (0:ℝ) T ×ˢ univ))
    (hOld : ∀ z ∈ Ioo (0:ℝ) T ×ˢ (univ : Set Space), ‖velocityJacobian v z‖ ≤ Jold)
    (hInc : ∀ z ∈ Ioo (0:ℝ) T ×ˢ (univ : Set Space),
      DifferentiableAt ℝ v z ∧ DifferentiableAt ℝ inc z ∧ ‖fderiv ℝ inc z‖ ≤ Jinc) :
    ∀ z ∈ Icc (0:ℝ) T ×ˢ (univ : Set Space), ‖velocityJacobian v₁ z‖ ≤ Jold+Jinc := by
  let S := Icc (0:ℝ) T ×ˢ (univ : Set Space)
  let O := Ioo (0:ℝ) T ×ˢ (univ : Set Space)
  have hV := (velocityJacobian_contDiffOn_one_of_two isOpen_univ hv₁.contDiffOn).continuousOn
  have hClosed : IsClosed {z : SpaceTime | ‖velocityJacobian v₁ z‖ ≤ Jold+Jinc} :=
    isClosed_le (continuousOn_univ.mp hV).norm continuous_const
  suffices h : O ⊆ {z : SpaceTime | ‖velocityJacobian v₁ z‖ ≤ Jold+Jinc} by
    have hCl : S ⊆ closure O := by simp only [S,O,closure_prod_eq,closure_Ioo hT.ne,closure_univ,Subset.rfl]
    exact hCl.trans (closure_minimal h hClosed)
  rintro ⟨t,x⟩ hz
  rcases hInc (t,x) hz with ⟨hDv,hDu,hNorm⟩
  let embed (y : Space) : SpaceTime := (t,y)
  have hEmbed : HasFDerivAt embed (inr ℝ ℝ Space) x := hasFDerivAt_prodMk_right t x
  have hV' : DifferentiableAt ℝ (v ∘ embed) x := hDv.comp x hEmbed.differentiableAt
  have hU' : DifferentiableAt ℝ (inc ∘ embed) x := hDu.comp x hEmbed.differentiableAt
  have hFun : v₁ ∘ embed = (v ∘ embed)+(inc ∘ embed) := funext fun y =>
    hRep ⟨Ioo_subset_Icc_self hz.1,mem_univ y⟩
  have hJac : ‖fderiv ℝ (v ∘ embed) x‖ ≤ Jold := hOld (t,x) hz
  have hIncJac : ‖fderiv ℝ (inc ∘ embed) x‖ ≤ Jinc := by
    rw [(hDu.hasFDerivAt.comp x hEmbed).fderiv]
    exact ((opNorm_comp_le _ _).trans (mul_le_of_le_one_right (norm_nonneg _) (norm_inr_le_one ℝ ℝ Space))).trans hNorm
  change ‖fderiv ℝ (v₁ ∘ embed) x‖ ≤ Jold+Jinc
  rw [hFun,fderiv_add hV' hU']
  exact (norm_add_le _ _).trans (add_le_add hJac hIncJac)

set_option maxHeartbeats 13500000 in
theorem ClosedSoundProfilePrefix.closedVelocityJacobian_le
    {T w R Peak freq Dₐ Dφ F Pfast Jold : ℝ} {N : ℕ} (hN : 2 ≤ N)
    {X normal a v : SpaceTime → Space} {K : Set Space} {c φ : SpaceTime → ℝ}
    {f : ℝ → ℝ} {amp : Icc (0:ℝ) T → ℝ}
    (P : ClosedSoundProfilePrefix T w R N N X normal K (fun z => (v z,c z)) φ amp (fun z => (f z.2 • a z.1,0)))
    (hT : 0 < T) (hf : 1 ≤ freq) (hPeak : 0 ≤ Peak) (hAmp : ∀ t, 0 < amp t ∧ amp t ≤ Peak)
    (v₁ : SpaceTime → Space) (hv₁ : ContDiff ℝ 2 v₁) :
    let S := Icc (0:ℝ) T ×ˢ (univ : Set Space)
    let O := Ioo (0:ℝ) T ×ˢ (univ : Set Space)
    let Bword := 1+∑ i ∈ Finset.Icc 1 N, ∑ j ∈ Finset.range 4, (P.meanCap i j+Peak*P.oscillationCap i j)
    let Bflow := ‖soundFibreEquiv.symm.toContinuousLinearMap‖*Bword*weight 1 P.A P.r
    let C := ((Finset.Icc 2 N).card:ℝ)*Bflow
    let U (z : SpaceTime) : SoundState := (v z,c z)+∑ i ∈ Finset.Icc 1 N, (freq⁻¹)^i •
      (P.mean i z+P.oscillation i (phaseGraph freq φ z))
    EqOn v₁ (Prod.fst ∘ U) S →
    (∀ z ∈ O, DifferentiableAt ℝ v z ∧ ‖velocityJacobian v z‖ ≤ Jold) →
    (∀ z ∈ O, DifferentiableAt ℝ a z ∧ DifferentiableAt ℝ φ z ∧ DifferentiableAt ℝ f (freq*φ z) ∧
      ‖fderiv ℝ a z‖ ≤ Dₐ ∧ ‖fderiv ℝ φ z‖ ≤ Dφ ∧ |f (freq*φ z)| ≤ F ∧
      |deriv f (freq*φ z)| * ‖a z‖*‖fderiv ℝ φ z‖ ≤ Pfast) →
    ∀ z ∈ S, ‖velocityJacobian v₁ z‖ ≤ Jold+Pfast+(F*Dₐ+(5*C)*(1+Dφ))*freq⁻¹ := by
  intro S O Bword Bflow C U hRep hv hWave
  let u (q : SpaceTime) := (∑ i ∈ Finset.Icc 1 N, (freq⁻¹)^i •
      (P.mean i q+P.oscillation i (phaseGraph freq φ q))).fst
  let Jinc := Pfast+(F*Dₐ+(5*C)*(1+Dφ))*freq⁻¹
  have hRep' : EqOn v₁ (v+u) S := fun _ hz => hRep hz
  have hEq : Jold+Jinc = Jold+Pfast+(F*Dₐ+(5*C)*(1+Dφ))*freq⁻¹ := by dsimp only [Jinc]; ring
  rw [← hEq]
  apply closedVelocityJacobian_le_of_split hT v₁ v u hv₁ hRep' (fun z hz => (hv z hz).2)
  rintro ⟨t,x⟩ hz
  let z : SpaceTime := (t,x)
  obtain ⟨ha,hφ,hf',hDa,hDphi,hF,hFast⟩ := hWave z hz
  obtain ⟨hu,_,_,_,hDu,_⟩ := P.actualPacket_firstOrder hN hT hf hPeak hAmp t hz.1 x
    ha hφ hf' le_rfl hDa le_rfl hF le_rfl
  have hC : 0 ≤ C := mul_nonneg (Nat.cast_nonneg _) (P.preparedLevelReadouts hT hPeak hAmp).2.1
  have hSlow : (5*C)*(1+‖fderiv ℝ φ z‖)*freq⁻¹ ≤ (5*C)*(1+Dφ)*freq⁻¹ := mul_le_mul_of_nonneg_right
    (mul_le_mul_of_nonneg_left (add_le_add le_rfl hDphi) (show 0 ≤ 5*C by positivity))
    (inv_nonneg.mpr (zero_le_one.trans hf))
  refine ⟨(hv z hz).1,hu,?_⟩
  calc
    _ ≤ F*Dₐ*freq⁻¹+Pfast+(5*C)*(1+Dφ)*freq⁻¹ :=
      hDu.trans (add_le_add (add_le_add le_rfl hFast) hSlow)
    _ = _ := by dsimp only [Jinc]; ring

end ChaplyginBlowup.Acoustic
