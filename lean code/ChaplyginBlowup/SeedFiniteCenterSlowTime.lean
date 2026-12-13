import ChaplyginBlowup.SeedCenterProfileJetTime

/-! Slow-time derivative of the actual sum of all higher profiles at the
centre. The derivative of the angle is absent since the phase there is
identically zero. Both boundary times are included. -/
noncomputable section

open Set ContinuousLinearMap
open scoped ContDiff RealInnerProductSpace

namespace ChaplyginBlowup.Seed
open Acoustic

private theorem tail_norm {freq b : ℝ} (hf : 1 ≤ freq)
    (N : ℕ) (d : ℕ → Space × ℝ →L[ℝ] Space) (G : Space →L[ℝ] Space × ℝ) (hg : ‖G‖ ≤ freq*b) :
    ‖∑ j ∈ Finset.Icc 2 N, (freq⁻¹)^j • (d j).comp G‖ ≤
      freq⁻¹*b*∑ j ∈ Finset.Icc 2 N, ‖d j‖ := by
  have hp := zero_lt_one.trans_le hf
  have hi := (inv_pos.mpr hp).le
  refine (norm_sum_le _ _).trans ?_
  rw [Finset.mul_sum]
  apply Finset.sum_le_sum
  intro j hj
  have hj' := pow_le_pow_of_le_one hi (inv_le_one_of_one_le₀ hf) (Finset.mem_Icc.mp hj).1
  rw [norm_smul,Real.norm_of_nonneg (pow_nonneg hi j)]
  calc
    _ ≤ (freq⁻¹)^2*(‖d j‖*(freq*b)) := mul_le_mul hj' (((d j).opNorm_comp_le _).trans
      (mul_le_mul_of_nonneg_left hg (norm_nonneg _))) (norm_nonneg _) (sq_nonneg _)
    _ = _ := by field_simp

set_option backward.isDefEq.respectTransparency false in
theorem PreparedFiniteSeedHistory.center_tail_slow_time
    {X τ μ speed A Q At Qt B R P r M Mt freq : ℝ} {N : ℕ}
    {w : Flow} {φ : SpaceTime → ℝ} {m a : SpaceTime → Space}
    {P₂ : SoundProfile} {V : ℕ → SoundProfile} {K : Set Space}
    (data : PreparedFiniteSeedHistory X τ μ speed A Q At Qt B R P r M Mt N w φ m a P₂ V K)
    (hτ : 0 < τ) (hμ : 0 < μ) (hf : 1 ≤ freq) :
    let T := τ/μ
    let I := Icc (0:ℝ) T
    let S := I ×ˢ (univ : Set Space)
    let Ω := S ×ˢ (univ : Set ℝ)
    let u (j : ℕ) (z : SpaceTime × ℝ) := (V j z).fst
    let ut (j : ℕ) (z : SpaceTime × ℝ) := fderivWithin ℝ (u j) Ω z ((1,0),0)
    let d (j : ℕ) (t : ℝ) := fderiv ℝ (fun y : Space × ℝ => u j ((t,y.1),y.2)) (0,0)
    let dt (j : ℕ) (t : ℝ) := fderiv ℝ (fun y : Space × ℝ => ut j ((t,y.1),y.2)) (0,0)
    let mt (t : ℝ) := fderivWithin ℝ m S (t,0) (1,0)
    let G (t : ℝ) := (ContinuousLinearMap.id ℝ Space).prod (freq • innerSL ℝ (m (t,0)))
    let Gt (t : ℝ) := (0 : Space →L[ℝ] Space).prod (freq • innerSL ℝ (mt t))
    let E (s : ℝ) := μ⁻¹ • ∑ j ∈ Finset.Icc 2 N, (freq⁻¹)^j • (d j (s/μ)).comp (G (s/μ))
    ∀ s ∈ Icc 0 τ, let t := s/μ
      let Ed := (μ⁻¹)^2 • ∑ j ∈ Finset.Icc 2 N,
        (freq⁻¹)^j • ((dt j t).comp (G t)+(d j t).comp (Gt t))
      HasDerivWithinAt E Ed (Icc 0 τ) s ∧
        ‖Ed‖ ≤ (μ⁻¹)^2*(freq⁻¹*(1+‖m (t,0)‖)*(∑ j ∈ Finset.Icc 2 N, ‖dt j t‖)+
          freq⁻¹*‖mt t‖*(∑ j ∈ Finset.Icc 2 N, ‖d j t‖)) := by
  intro T I S Ω u ut d dt mt G Gt E s hs t Ed
  obtain ⟨_,_,_,_,_,_,_,_,sm,_,_,_,_,_,_,_,_,_,_,_,_,_,_,_,_,_,profiles,_⟩ := data
  have hT : 0 < T := div_pos hτ hμ
  have hp := zero_lt_one.trans_le hf
  have maps : MapsTo (fun p : ℝ => p/μ) (Icc 0 τ) I := fun _ hu =>
    ⟨div_nonneg hu.1 hμ.le,div_le_div_of_nonneg_right hu.2 hμ.le⟩
  have ht : t ∈ I := maps hs
  have line : HasDerivWithinAt (fun p : ℝ => (p,(0:Space))) (1,0) I t :=
    (hasDerivWithinAt_id t I).prodMk (hasDerivWithinAt_const t I (0:Space))
  have hm : HasDerivWithinAt (fun y => m (y,0)) (mt t) I t := by
    have deriv := (sm.differentiableOn (by simp) (t,0) ⟨ht,mem_univ _⟩).hasFDerivWithinAt
    have slab : MapsTo (fun y : ℝ => (y,(0:Space))) I S := fun _ hy => ⟨hy,mem_univ _⟩
    exact deriv.comp_hasDerivWithinAt t line slab
  have hn := ((innerSL ℝ (E := Space)).hasFDerivAt.comp_hasDerivWithinAt t hm).const_smul freq
  have hg : HasDerivWithinAt G (Gt t) I t :=
    (prodL ℝ (𝕜 := ℝ) (E := Space) (F := Space) (G := ℝ)).hasFDerivAt.comp_hasDerivWithinAt t
      ((hasDerivWithinAt_const t I (ContinuousLinearMap.id ℝ Space)).prodMk hn)
  have derivative (j : ℕ) (hj : j ∈ Finset.Icc 2 N) :
      HasDerivWithinAt (fun y => (freq⁻¹)^j • (d j y).comp (G y))
        ((freq⁻¹)^j • ((dt j t).comp (G t)+(d j t).comp (Gt t))) I t := by
    have hj' : j ∈ Finset.Icc 1 N := Finset.mem_Icc.mpr
      ⟨(by decide : 1 ≤ 2).trans (Finset.mem_Icc.mp hj).1,(Finset.mem_Icc.mp hj).2⟩
    have dj := center_profile_jet_time hT (u j) (profiles j hj').1.fst t ht
    exact (dj.clm_comp hg).const_smul ((freq⁻¹)^j)
  have slow : HasDerivWithinAt (fun p : ℝ => p/μ) μ⁻¹ (Icc 0 τ) s := by
    simpa only [id_eq,one_div] using ((hasDerivAt_id s).div_const μ).hasDerivWithinAt (s := Icc 0 τ)
  have total := (((HasDerivWithinAt.fun_sum derivative).scomp s slow maps).const_smul μ⁻¹)
  refine ⟨?_,?_⟩
  · simpa only [E,Ed,t,Pi.smul_def,Function.comp_def,smul_smul,pow_two] using total
  · have hG : ‖G t‖ ≤ freq*(1+‖m (t,0)‖) := by
      dsimp only [G]
      rw [ContinuousLinearMap.opNorm_prod]
      apply norm_prod_le_iff.mpr
      constructor
      · rw [ContinuousLinearMap.norm_id]
        exact one_le_mul_of_one_le_of_one_le hf (by linarith only [norm_nonneg (m (t,0))])
      · rw [norm_smul,Real.norm_of_nonneg hp.le,innerSL_apply_norm]
        exact mul_le_mul_of_nonneg_left (by linarith) hp.le
    have hGt : ‖Gt t‖ ≤ freq*‖mt t‖ := by
      dsimp only [Gt]
      rw [ContinuousLinearMap.opNorm_prod]
      apply norm_prod_le_iff.mpr
      simp only [norm_zero,norm_smul,Real.norm_of_nonneg hp.le,innerSL_apply_norm,le_refl,and_true]
      exact mul_nonneg hp.le (norm_nonneg _)
    have a₁ := tail_norm hf N (fun j => dt j t) (G t) hG
    have a₂ := tail_norm hf N (fun j => d j t) (Gt t) hGt
    dsimp only [Ed]
    rw [norm_smul,Real.norm_of_nonneg (sq_nonneg _)]
    simp_rw [smul_add,Finset.sum_add_distrib]
    exact mul_le_mul_of_nonneg_left ((norm_add_le _ _).trans (add_le_add a₁ a₂)) (sq_nonneg _)

end ChaplyginBlowup.Seed
