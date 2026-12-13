import ChaplyginBlowup.SeedPreparedFiniteHistoryData
import Mathlib.Order.Interval.Finset.SuccPred

/-! At the centre the first angular derivative contributes once, and the
remaining finite velocity profiles carry a full inverse frequency, as in
the supplement just after `eq:round7-seed-scales`. -/
noncomputable section

open Set ContinuousLinearMap
open scoped ContDiff RealInnerProductSpace

namespace ChaplyginBlowup.Seed
open Acoustic

private theorem leading_center_derivative {ν freq : ℝ} (hν : 0 < ν) (hν₁ : ν ≤ 1)
    (hf : freq ≠ 0) {φ : Space → ℝ} {a : Space → Space} {J : Space →L[ℝ] ℝ}
    (hφ : HasFDerivAt φ J 0) (h0 : φ 0 = 0) (ha : DifferentiableAt ℝ a 0) :
    HasFDerivAt (fun x => freq⁻¹ • (Angle.profile ν (freq*φ x) • a x))
      (ν⁻¹ • J.smulRight (a 0)) 0 := by
  have slope : HasDerivAt (Angle.profile ν) ν⁻¹ 0 := by
    have g := Angle.profile_hasDerivAt hν hν₁ 0
    simpa only [g.deriv.symm.trans (Angle.profile_slope_zero hν hν₁)] using g
  have hphase : HasFDerivAt (fun x => freq*φ x) (freq • J) 0 := hφ.const_smul freq
  have inner := slope.comp_hasFDerivAt_of_eq (0:Space) hphase (by rw [h0,mul_zero])
  have product := (inner.smul ha.hasFDerivAt).const_smul freq⁻¹
  apply product.congr_fderiv
  apply ContinuousLinearMap.ext
  intro y
  simp only [Function.comp_apply,h0,mul_zero,Angle.profile_at_zero,zero_smul,zero_add,
    smul_apply,smulRight_apply,smul_eq_mul,smul_smul]
  congr 1
  field_simp

private theorem finite_center_error_norm {N : ℕ} {freq : ℝ} (hf : 1 ≤ freq)
    (m : Space) (d : ℕ → Space × ℝ →L[ℝ] Space) :
    let G := (ContinuousLinearMap.id ℝ Space).prod (freq • innerSL ℝ m)
    ‖∑ j ∈ Finset.Icc 2 N, (freq⁻¹)^j • (d j).comp G‖ ≤
      freq⁻¹*(1+‖m‖)*∑ j ∈ Finset.Icc 2 N, ‖d j‖ := by
  intro G
  have hp : 0 < freq := zero_lt_one.trans_le hf
  have hi := (inv_pos.mpr hp).le
  have hj := inv_le_one_of_one_le₀ hf
  have hG : ‖G‖ ≤ freq*(1+‖m‖) := by
    rw [ContinuousLinearMap.opNorm_prod]
    apply norm_prod_le_iff.mpr
    constructor
    · rw [ContinuousLinearMap.norm_id]
      exact one_le_mul_of_one_le_of_one_le hf (by linarith only [norm_nonneg m])
    · rw [norm_smul,Real.norm_of_nonneg hp.le]
      have hm : ‖innerSL ℝ m‖ ≤ ‖m‖ := (innerSL ℝ m).opNorm_le_bound (norm_nonneg _) fun y =>
        abs_real_inner_le_norm m y
      exact mul_le_mul_of_nonneg_left (hm.trans (by linarith)) hp.le
  refine (norm_sum_le _ _).trans ?_
  rw [Finset.mul_sum]
  apply Finset.sum_le_sum
  intro j hj'
  have hn := pow_le_pow_of_le_one hi hj (Finset.mem_Icc.mp hj').1
  rw [norm_smul,Real.norm_of_nonneg (pow_nonneg hi _)]
  calc
    _ ≤ (freq⁻¹)^2 * (‖d j‖*(freq*(1+‖m‖))) :=
      mul_le_mul hn (((d j).opNorm_comp_le G).trans
        (mul_le_mul_of_nonneg_left hG (norm_nonneg _))) (norm_nonneg _) (sq_nonneg _)
    _ = _ := by field_simp

set_option backward.isDefEq.respectTransparency false in
/-- The error is the actual sum of derivatives at phase zero of the selected
profiles of order at least two. This applies also at both time endpoints. -/
theorem PreparedFiniteSeedHistory.center_gradient
    {X τ μ speed A Q At Qt B R P r M Mt freq : ℝ} {N : ℕ}
    {w : Flow} {φ : SpaceTime → ℝ} {m a : SpaceTime → Space}
    {P₂ : SoundProfile} {V : ℕ → SoundProfile} {K : Set Space}
    (data : PreparedFiniteSeedHistory X τ μ speed A Q At Qt B R P r M Mt N w φ m a P₂ V K)
    (hX : 2 ≤ X) (hN : 1 ≤ N) (hf : 1 ≤ freq) (t : ℝ) (ht : t ∈ Icc 0 (τ/μ)) :
    let W (z : SpaceTime) : SoundState := (w.v z.1 z.2,(w.ρ z.1 z.2)⁻¹)
    let U (z : SpaceTime) := W z + ∑ j ∈ Finset.Icc 1 N, (freq⁻¹)^j • V j (phaseGraph freq φ z)
    let d (j : ℕ) := fderiv ℝ (fun p : Space × ℝ => (V j ((t,p.1),p.2)).fst) (0,0)
    let n := innerSL ℝ (m (t,0))
    let G := (ContinuousLinearMap.id ℝ Space).prod (freq • n)
    let E := ∑ j ∈ Finset.Icc 2 N, (freq⁻¹)^j • (d j).comp G
    fderiv ℝ (fun x => (U (t,x)).fst) 0 =
        fderiv ℝ (w.v t) 0 + (angularWidth X)⁻¹ • n.smulRight (a (t,0)) + E ∧
      ‖E‖ ≤ freq⁻¹*(1+‖m (t,0)‖)*∑ j ∈ Finset.Icc 2 N, ‖d j‖ := by
  intro W U d n G E
  obtain ⟨_,_,_,_,_,_,smoothW,smoothφ,_,smoothA,_,_,geometry,_,phase0,_,_,_,one,_,_,_,_,_,_,
    _,profiles,_⟩ := data
  let S := Icc (0:ℝ) (τ/μ) ×ˢ (univ : Set Space)
  have slice {F : Type} [NormedAddCommGroup F] [NormedSpace ℝ F] {g : SpaceTime → F}
      (hg : ContDiffOn ℝ ∞ g S) : ContDiff ℝ ∞ (fun x => g (t,x)) :=
    contDiffOn_univ.mp (hg.comp (contDiff_const.prodMk contDiff_id).contDiffOn
      (fun x _ => ⟨ht,mem_univ x⟩))
  have hφ : HasFDerivAt (fun x => φ (t,x)) n 0 := by
    have hd := ((slice smoothφ).differentiable (by simp) (0:Space)).hasFDerivAt
    have hn : fderiv ℝ (fun x => φ (t,x)) 0 = n := by
      apply ContinuousLinearMap.ext
      intro y
      rw [show n y = inner ℝ (m (t,0)) y from rfl,
        (geometry (t,0) ⟨ht,mem_univ _⟩).1,inner_gradient_left]
    rwa [hn] at hd
  let F (j : ℕ) (x : Space) := (freq⁻¹)^j • (V j (phaseGraph freq φ (t,x))).fst
  have hp := zero_lt_one.trans_le hf
  have hX₁ := (by norm_num : (1:ℝ) ≤ 2).trans hX
  have first : HasFDerivAt (F 1) ((angularWidth X)⁻¹ • n.smulRight (a (t,0))) 0 := by
    simpa only [F,one,phaseGraph,pow_one] using leading_center_derivative
      (ν := angularWidth X) (freq := freq) (φ := fun x => φ (t,x)) (a := fun x => a (t,x))
      (inv_pos.mpr (pow_pos (zero_lt_one.trans_le hX₁) 1010))
      (inv_le_one_of_one_le₀ (one_le_pow₀ hX₁)) hp.ne' hφ (phase0 t ht)
      ((slice smoothA).differentiable (by simp) (0:Space))
  have hg : HasFDerivAt (fun x : Space => (x,freq*φ (t,x))) G 0 :=
    (hasFDerivAt_id _).prodMk (hφ.const_smul freq)
  have term (j : ℕ) (hj : j ∈ Finset.Icc 2 N) :
      HasFDerivAt (F j) ((freq⁻¹)^j • (d j).comp G) 0 := by
    have hj' : j ∈ Finset.Icc 1 N := Finset.mem_Icc.mpr
      ⟨(by decide : 1 ≤ 2).trans (Finset.mem_Icc.mp hj).1,(Finset.mem_Icc.mp hj).2⟩
    let q (y : Space × ℝ) := (V j ((t,y.1),y.2)).fst
    have hmap : ContDiff ℝ ∞ (fun y : Space × ℝ => ((t,y.1),y.2)) :=
      (contDiff_const.prodMk contDiff_fst).prodMk contDiff_snd
    have smooth : ContDiff ℝ ∞ q := (contDiffOn_univ.mp ((profiles j hj').1.comp hmap.contDiffOn
      (fun y _ => ⟨⟨ht,mem_univ _⟩,mem_univ _⟩))).fst
    have hq : HasFDerivAt q (d j) (0,0) := (smooth.differentiable (by simp) _).hasFDerivAt
    have atGraph : HasFDerivAt q (d j) ((0:Space),freq*φ (t,0)) := by
      simpa only [phase0 t ht,mul_zero] using hq
    have pull := atGraph.comp 0 hg
    simpa only [F,q,phaseGraph,Pi.smul_def,Function.comp_def] using pull.const_smul ((freq⁻¹)^j)
  have base : DifferentiableAt ℝ (w.v t) 0 :=
    (slice smoothW).fst.differentiable (by simp) _
  have split : (fun x => (U (t,x)).fst) = fun x => w.v t x + F 1 x + ∑ j ∈ Finset.Icc 2 N, F j x := by
    funext x
    have hs : Finset.Icc 1 N = insert 1 (Finset.Icc 2 N) := (Finset.insert_Icc_succ_left_eq_Icc hN).symm
    simp only [U,W,Prod.fst_add,Prod.fst_sum,Prod.smul_fst,hs,Finset.sum_insert
      (by simp : (1:ℕ) ∉ Finset.Icc 2 N),F,add_assoc]
  refine ⟨?_,finite_center_error_norm hf (m (t,0)) d⟩
  rw [split]
  exact ((base.hasFDerivAt.add first).add (HasFDerivAt.fun_sum term)).fderiv

end ChaplyginBlowup.Seed
