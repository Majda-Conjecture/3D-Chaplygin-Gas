import ChaplyginBlowup.OuterSeedClosedOriginalFields
import ChaplyginBlowup.SoundBackgroundOffShellResidual

/-! The differentiated momentum residual of the actual closed seed, including
both time faces, is the first spatial derivative of the same cylinder
remainder. Each derivative through the moving angle costs one frequency. -/
noncomputable section
open Set ContinuousLinearMap InnerProductSpace
open scoped ContDiff
namespace ChaplyginBlowup.Seed
open Acoustic

theorem PreparedFiniteSeedHistory.closed_sound_residual_on_representative
    {X τ μ speed A Q At Qt B R P r M Mt freq : ℝ} {N : ℕ}
    {w : Flow} {φ : SpaceTime → ℝ} {m a : SpaceTime → Space}
    {P₂ : SoundProfile} {V : ℕ → SoundProfile} {K : Set Space}
    (hist : PreparedFiniteSeedHistory X τ μ speed A Q At Qt B R P r M Mt N w φ m a P₂ V K)
    (ht : 0 < τ) (hm : 0 < μ) (hf : 0 < freq) :
    let T := τ/μ
    let S := Icc (0:ℝ) T ×ˢ (univ : Set Space)
    let W (z : SpaceTime) : SoundState := (w.v z.1 z.2,(w.ρ z.1 z.2)⁻¹)
    let U (z : SpaceTime) := W z+∑ j ∈ Finset.Icc 1 N, (freq⁻¹)^j • V j (phaseGraph freq φ z)
    ∀ (G : SpaceTime → SoundState), ContDiff ℝ 2 G → EqOn G U S → ∀ z ∈ S,
      soundResidual (fun p => (G p).fst) (fun p => (G p).snd) z =
        (freq⁻¹)^N • normalizedProfileRemainderWithin S N freq⁻¹ W φ V (phaseGraph freq φ z) := by
  intro T S W U G sG agree z hz
  have unique : UniqueDiffOn ℝ S := (uniqueDiffOn_Icc (div_pos ht hm)).prod uniqueDiffOn_univ
  obtain ⟨_,_,_,_,_,_,_,eq⟩ := hist.closed_weighted_finite_fields ht hm hf 0 1
  have diff := sG.differentiable (by norm_num) z
  have derivative : fderivWithin ℝ U S z = fderiv ℝ G z :=
    (fderivWithin_congr' agree.symm hz).trans (diff.hasFDerivAt.hasFDerivWithinAt.fderivWithin (unique z hz))
  have pde := eq z hz
  change soundJetResidual (U z) (fderivWithin ℝ U S z) = _ at pde
  rw [← agree hz,derivative] at pde
  have real : soundJetResidual (G z) (fderiv ℝ G z) = soundResidual (fun p => (G p).fst) (fun p => (G p).snd) z :=
    soundJetResidual_eq_soundResidual diff.fst diff.snd
  exact real.symm.trans pde

theorem PreparedFiniteSeedHistory.closed_momentum_jacobian_from_coefficients
    {X τ μ speed A Q At Qt B R P r M Mt freq : ℝ} {N : ℕ}
    {w : Flow} {φ : SpaceTime → ℝ} {m a : SpaceTime → Space}
    {P₂ : SoundProfile} {V : ℕ → SoundProfile} {K : Set Space}
    (hist : PreparedFiniteSeedHistory X τ μ speed A Q At Qt B R P r M Mt N w φ m a P₂ V K)
    (ht : 0 < τ) (hm : 0 < μ) (hf : 1 ≤ freq) :
    let T := τ/μ
    let S := Icc (0:ℝ) T ×ˢ (univ : Set Space)
    let W (z : SpaceTime) : SoundState := (w.v z.1 z.2,(w.ρ z.1 z.2)⁻¹)
    let U (z : SpaceTime) := W z+∑ j ∈ Finset.Icc 1 N, (freq⁻¹)^j • V j (phaseGraph freq φ z)
    ∀ (G : SpaceTime → SoundState), ContDiff ℝ 2 G → EqOn G U S →
    ∀ (t : Icc (0:ℝ) T) (x : Space),
      let E (k : ℕ) (y : Space × ℝ) := (soundProfileCoefficientWithin S N k W φ V ((t,y.1),y.2)).fst
      let Γ (y : Space) := (y,freq*φ (t,y))
      let D := velocityJacobian (momentumResidual (fun z => (G z).snd⁻¹) (fun z => (G z).fst)) (t,x)
      D = (freq⁻¹)^N • fderiv ℝ
        (fun y => ∑ k ∈ Finset.Icc N (2*N), (freq⁻¹)^(k-N) • E k (Γ y)) x ∧
      ‖D‖ ≤ (freq⁻¹)^N*(freq*max 1 B)*
        (∑ k ∈ Finset.Icc N (2*N), (freq⁻¹)^(k-N)*‖fderiv ℝ (E k) (Γ x)‖) := by
  intro T S W U G sG agree t x E Γ D
  have positive := zero_lt_one.trans_le hf
  have tp : 0 < T := div_pos ht hm
  have unique : UniqueDiffOn ℝ S := (uniqueDiffOn_Icc tp).prod uniqueDiffOn_univ
  have data := hist
  obtain ⟨_,_,_,_,_,_,sW,sp,_,_,_,_,geo,_,_,_,_,_,_,_,_,_,ng,_,_,_,reg,_⟩ := data
  have zmem (y : Space) : ((t:ℝ),y) ∈ S := ⟨t.property,mem_univ _⟩
  have diff := sG.differentiable (by norm_num)
  have mom (y : Space) : momentumResidual (fun z => (G z).snd⁻¹) (fun z => (G z).fst) (t,y) =
      (freq⁻¹)^N • ∑ k ∈ Finset.Icc N (2*N), (freq⁻¹)^(k-N) • E k (Γ y) := by
    let z : SpaceTime := (t,y)
    have hz := zmem y
    have pde := hist.closed_sound_residual_on_representative ht hm positive G sG agree z hz
    rw [momentumResidual_inv_sound_eq_soundResidual_fst (diff z).snd]
    simpa only [normalizedProfileRemainderWithin,Prod.smul_fst,Prod.fst_sum,E,Γ,phaseGraph,z] using congrArg Prod.fst pde
  let d (k : ℕ) := (freq⁻¹)^(k-N)
  let J := (ContinuousLinearMap.id ℝ Space).prod (freq • fderiv ℝ (fun y : Space => φ (t,y)) x)
  have sphase : ContDiff ℝ ∞ (fun y : Space => φ (t,y)) := contDiffOn_univ.mp
    (sp.comp (contDiff_const.prodMk contDiff_id).contDiffOn (fun y _ => zmem y))
  have ephase : HasFDerivAt Γ J x := (hasFDerivAt_id x).prodMk ((sphase.differentiable (by simp) x).hasFDerivAt.const_smul freq)
  have phiB : ‖fderiv ℝ (fun y : Space => φ (t,y)) x‖ ≤ B := by
    rw [← (toDual ℝ Space).symm.norm_map]
    change ‖gradient (fun y : Space => φ (t,y)) x‖ ≤ B
    rw [← (geo _ (zmem x)).1]
    simpa [orderedDerivative] using (ng t).1 [] x
  have boundJ : ‖J‖ ≤ freq*max 1 B := by
    rw [show ‖J‖ = _ from opNorm_prod ..]
    apply max_le
    · exact norm_id_le.trans (one_le_mul_of_one_le_of_one_le hf (le_max_left _ _))
    · rw [norm_smul,Real.norm_of_nonneg positive.le]
      exact mul_le_mul_of_nonneg_left (phiB.trans (le_max_right _ _)) positive.le
  have sm (k : ℕ) : ContDiff ℝ ∞ (E k) := contDiffOn_univ.mp
    ((soundProfileCoefficientWithin_contDiffOn unique N k sW sp (fun j hj => (reg j hj).1)).fst.comp
      (((contDiff_const.prodMk contDiff_fst).prodMk contDiff_snd).contDiffOn)
      (fun y _ => ⟨zmem y.1,mem_univ _⟩))
  let S₁ := Finset.Icc N (2*N)
  let v (y : Space) := ∑ k ∈ S₁, d k • E k (Γ y)
  let K₁ (k : ℕ) := d k • (fderiv ℝ (E k) (Γ x)).comp J
  have dk₀ (k : ℕ) : 0 ≤ d k := pow_nonneg (inv_nonneg.mpr positive.le) _
  have der : HasFDerivAt v (∑ k ∈ S₁, K₁ k) x := HasFDerivAt.fun_sum (fun k _ =>
    (((sm k).differentiable (by simp) _).hasFDerivAt.comp x ephase).const_smul (d k))
  have read : D = (freq⁻¹)^N • fderiv ℝ v x := by
    change fderiv ℝ (fun y => momentumResidual _ _ (t,y)) x = _
    rw [funext mom]
    exact (der.const_smul ((freq⁻¹)^N)).fderiv.trans (by rw [der.fderiv])
  refine ⟨read,?_⟩
  rw [read,der.fderiv,norm_smul,Real.norm_of_nonneg (pow_nonneg (inv_nonneg.mpr positive.le) _),mul_assoc]
  apply mul_le_mul_of_nonneg_left _ (pow_nonneg (inv_nonneg.mpr positive.le) _)
  rw [Finset.mul_sum]
  apply (norm_sum_le _ _).trans (Finset.sum_le_sum (fun k _ => ?_))
  dsimp only [K₁]
  rw [norm_smul,Real.norm_of_nonneg (dk₀ k)]
  exact (mul_le_mul_of_nonneg_left (((fderiv ℝ (E k) (Γ x)).opNorm_comp_le J).trans
    (mul_le_mul_of_nonneg_left boundJ (norm_nonneg _))) (dk₀ k)).trans_eq (by dsimp only [d]; ring)

end ChaplyginBlowup.Seed
