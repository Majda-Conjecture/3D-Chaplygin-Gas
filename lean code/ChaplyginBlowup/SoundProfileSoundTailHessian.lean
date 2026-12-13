import ChaplyginBlowup.SoundProfileSoundTailDerivatives
import ChaplyginBlowup.SoundProfilePreparedSoundSplit

/-! Read the value, gradient and Hessian of the true slower part of the
same completed profile on a closed-window spatial slice. -/

noncomputable section

open ContinuousLinearMap InnerProductSpace Set
open scoped ContDiff

namespace ChaplyginBlowup.Acoustic

theorem norm_fderiv_gradient_le_iteratedFDeriv (f : Space → ℝ)
    (hf : ContDiff ℝ ∞ f) (x : Space) :
    ‖fderiv ℝ (gradient f) x‖ ≤ ‖iteratedFDeriv ℝ 2 f x‖ := by
  let L := (toDual ℝ Space).symm
  have hSmooth : ContDiff ℝ ∞ (fderiv ℝ f) := hf.fderiv_right (by simp)
  have hd := (hSmooth.differentiable (by simp) x).hasFDerivAt
  have h := (L.toContinuousLinearMap.hasFDerivAt.comp x hd).fderiv
  change fderiv ℝ (gradient f) x = _ at h
  have hNorm : ‖fderiv ℝ (fderiv ℝ f) x‖ = ‖iteratedFDeriv ℝ 2 f x‖ := by
    rw [← norm_iteratedFDeriv_one, norm_iteratedFDeriv_fderiv]
  rw [h,← hNorm]
  let D : Space →L[ℝ] (Space →L[ℝ] ℝ) := fderiv ℝ (fderiv ℝ f) x
  refine opNorm_le_bound (L.toContinuousLinearMap.comp D) (norm_nonneg D) ?_
  intro u
  change ‖L (D u)‖ ≤ ‖D‖*‖u‖
  rw [L.norm_map]
  exact D.le_opNorm u

set_option maxHeartbeats 16000000 in
theorem ClosedSoundProfilePrefix.phaseGraph_soundTail_physical_bounds
    {T w R : ℝ} {N : ℕ} (hN : 2 ≤ N) {X normal : SpaceTime → Space} {K : Set Space}
    {old : SpaceTime → SoundState} {φ : SpaceTime → ℝ} {amp : Icc (0:ℝ) T → ℝ} {lead : SoundProfile}
    (P : ClosedSoundProfilePrefix T w R N N X normal K old φ amp lead)
    {freq C D M₀ M₁ M₂ : ℝ} (hf : 1 ≤ freq) (hD : 0 ≤ D) (hC : 0 ≤ C)
    (t : Icc (0:ℝ) T) (x : Space) :
    let φ₀ (y : Space) := φ (t,y)
    let z₂ (y : Space) := (P.mean 2 (t,y)).snd
    let V (n : ℕ) (z : Space × ℝ) := (P.mean n (t,z.1)+P.oscillation n ((t,z.1),z.2)).snd
    let r (y : Space) := (freq^2)⁻¹*z₂ y+∑ j ∈ Finset.Icc 3 N, (freq⁻¹)^j*V j (y,freq*φ₀ y)
    let J := (Finset.Icc 3 N).card
    ContDiff ℝ ∞ φ₀ →
    (∀ i, 1 ≤ i → i ≤ 2 → ‖iteratedFDeriv ℝ i (fun y => (y,φ₀ y)) x‖ ≤ D^i) →
    (∀ j ∈ Finset.Icc 3 N, ∀ i ≤ 2, ‖iteratedFDeriv ℝ i (V j) (x,freq*φ₀ x)‖ ≤ C) →
    |z₂ x| ≤ M₀ → ‖gradient z₂ x‖ ≤ M₁ → ‖iteratedFDeriv ℝ 2 z₂ x‖ ≤ M₂ →
    ContDiff ℝ ∞ r ∧ |r x| ≤ (M₀+(J:ℝ)*C)*(freq^2)⁻¹ ∧
      ‖gradient r x‖ ≤ (M₁+(J:ℝ)*C*D)*(freq^2)⁻¹ ∧
      ‖fderiv ℝ (gradient r) x‖ ≤ M₂*(freq^2)⁻¹+(J:ℝ)*2*C*D^2*freq⁻¹ := by
  intro φ₀ z₂ V r J hφ hφJ hVJ hM₀ hM₁ hM₂
  let S := Icc (0:ℝ) T ×ˢ (univ : Set Space)
  let Ω := S ×ˢ (univ : Set ℝ)
  have hSlice {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E] (W : SpaceTime → E)
      (hW : ContDiffOn ℝ ∞ W S) : ContDiff ℝ ∞ (fun y : Space => W (t,y)) := by
    apply contDiffOn_univ.mp
    exact hW.comp (contDiff_const.prodMk contDiff_id).contDiffOn
      (fun _ _ => ⟨t.property,mem_univ _⟩)
  have hMean (j : ℕ) (hj : j ∈ Finset.Icc 2 N) : ContDiffOn ℝ ∞ (P.mean j) S := by
    by_cases hTop : j=N
    · rw [hTop,P.mean_incoming_zero]
      exact contDiffOn_const
    · obtain ⟨hj₁,hj₂⟩ := Finset.mem_Icc.mp hj
      exact P.mean_smooth _ (Finset.mem_Icc.mpr ⟨by omega,by omega⟩)
  have hz : ContDiff ℝ ∞ z₂ := (hSlice (P.mean 2) (hMean 2 (Finset.mem_Icc.mpr ⟨le_rfl,hN⟩))).snd
  have hV (j : ℕ) (hj : j ∈ Finset.Icc 3 N) : ContDiff ℝ ∞ (V j) := by
    obtain ⟨hj₁,hj₂⟩ := Finset.mem_Icc.mp hj
    have hM := hSlice (P.mean j) (hMean j (Finset.mem_Icc.mpr ⟨by omega,hj₂⟩))
    have hFam : ContDiff ℝ ∞ (fun z : Space × ℝ => P.oscillation j ((t,z.1),z.2)) := by
      apply contDiffOn_univ.mp
      refine (P.oscillation_smooth j (Finset.mem_Icc.mpr ⟨by omega,hj₂⟩)).comp
        (((contDiff_const.prodMk contDiff_fst).prodMk contDiff_snd).contDiffOn) ?_
      exact fun _ _ => ⟨⟨t.property,mem_univ _⟩,mem_univ _⟩
    exact ((hM.comp contDiff_fst).add hFam).snd
  have hValue (g : Space → ℝ) : ‖iteratedFDeriv ℝ 0 g x‖ = |g x| := by
    rw [norm_iteratedFDeriv_zero,Real.norm_eq_abs]
  have hGrad (g : Space → ℝ) : ‖iteratedFDeriv ℝ 1 g x‖ = ‖gradient g x‖ := by
    rw [norm_iteratedFDeriv_one,← toDual_gradient]
    exact (toDual ℝ Space).norm_map _
  have hJets (j : ℕ) (hj : j ≤ 2) (K : ℝ) (hK : ‖iteratedFDeriv ℝ j z₂ x‖ ≤ K) :
      ContDiff ℝ ∞ r ∧ ‖iteratedFDeriv ℝ j r x‖ ≤ (freq^2)⁻¹*K+
        (J:ℝ)*((j.factorial:ℝ)*C*D^j)*(freq^j*(freq^3)⁻¹) :=
    phaseGraph_soundTail_derivatives_le hf hD N j x z₂ φ₀ V hφ hz hV
      (fun i hi hij => hφJ i hi (hij.trans hj)) (fun i hi l hl => hVJ i hi l (hl.trans hj)) hK
  obtain ⟨hr,h₀⟩ := hJets 0 (by decide) M₀ ((hValue z₂).trans_le hM₀)
  have h₁ := (hJets 1 (by decide) M₁ ((hGrad z₂).trans_le hM₁)).2
  have h₂ := (norm_fderiv_gradient_le_iteratedFDeriv r hr x).trans (hJets 2 le_rfl M₂ hM₂).2
  have hf₀ := zero_lt_one.trans_le hf
  have hPow (j : ℕ) (hj : j ≤ 3) : freq^j*(freq^3)⁻¹ = (freq^(3-j))⁻¹ := by
    field_simp [hf₀.ne']
    rw [← pow_add,Nat.add_sub_of_le hj]
  have hInv : (freq^3)⁻¹ ≤ (freq^2)⁻¹ :=
    inv_anti₀ (by positivity) (pow_le_pow_right₀ hf (by decide : 2 ≤ 3))
  rw [hValue,hPow 0 (by decide)] at h₀
  rw [hGrad,hPow 1 (by decide)] at h₁
  rw [hPow 2 (by decide)] at h₂
  norm_num only [Nat.factorial, Nat.cast_one, Nat.cast_ofNat, Nat.reduceSub, pow_zero, pow_one, one_mul, mul_one] at h₀ h₁ h₂
  refine ⟨hr,?_,h₁.trans_eq (by ring),h₂.trans_eq (by ring)⟩
  have hPos : 0 ≤ (J:ℝ)*C := by positivity
  exact (h₀.trans (add_le_add le_rfl (mul_le_mul_of_nonneg_left hInv hPos))).trans_eq (by ring)

end ChaplyginBlowup.Acoustic
