import ChaplyginBlowup.SoundSymmetricEvolution
import ChaplyginBlowup.RadialPowerEnvelope
import ChaplyginBlowup.CoordinateDerivativeTensors

/-! Read the physical spatial gradient of the same Newton correction
from its weighted first coordinate words. -/

noncomputable section

open Set Finset ContinuousLinearMap
namespace ChaplyginBlowup.Acoustic

/-- The weighted one-letter correction estimates control the actual
sound-speed and velocity gradients on the entire closed slab. -/
theorem preparedPacket_correctionGradient_le_radialEnvelope
    {T a R k : ℝ} (ha : 0 ≤ a) (hR : 0 < R) (hk : 0 ≤ k)
    (ζ : Icc (0:ℝ) T → Space → AcousticFibre)
    (hDiff : ∀ t, Differentiable ℝ (ζ t))
    {vA vNew : SpaceTime → Space} {cA cNew : SpaceTime → ℝ}
    (hField : ∀ (t : Icc (0:ℝ) T) x,
      (ζ t x).fst = cNew (t,x)-cA (t,x) ∧
      (ζ t x).snd = vNew (t,x)-vA (t,x))
    (hWord : ∀ i : Fin 3, ∀ (t : Icc (0:ℝ) T) x,
      conjugatingWeight a R x*‖orderedDerivative [axis i] (ζ t) x‖ ≤ k) :
    ∀ (t : Icc (0:ℝ) T) x,
      ‖fderiv ℝ (fun y => cNew (t,y)-cA (t,y)) x‖+
        ‖fderiv ℝ (fun y => vNew (t,y)-vA (t,y)) x‖ ≤
        (6*k)*radialPowerEnvelope a R ‖x‖ := by
  let Fst : AcousticFibre →L[ℝ] ℝ := WithLp.fstL 2 ℝ ℝ Space
  let Snd : AcousticFibre →L[ℝ] Space := WithLp.sndL 2 ℝ ℝ Space
  have hFst : ‖Fst‖ ≤ 1 := by
    apply opNorm_le_bound _ zero_le_one
    intro u
    simpa only [Fst,WithLp.fstL_apply,one_mul] using WithLp.norm_fst_le (p := 2) (α := ℝ) (β := Space) u
  have hSnd : ‖Snd‖ ≤ 1 := by
    apply opNorm_le_bound _ zero_le_one
    intro u
    simpa only [Snd,WithLp.sndL_apply,one_mul] using WithLp.norm_snd_le (p := 2) (α := ℝ) (β := Space) u
  intro t x
  let w := conjugatingWeight a R x
  let L := fderiv ℝ (ζ t) x
  have hw : 0 < w := conjugatingWeight_pos a R x
  have hkw : 0 ≤ k/w := div_nonneg hk hw.le
  have hAxis (i : Fin 3) : ‖L (axis i)‖ ≤ k/w := by
    have h := hWord i t x
    change w*‖L (axis i)‖ ≤ k at h
    exact (le_div_iff₀ hw).mpr (by simpa only [mul_comm] using h)
  have hL : ‖L‖ ≤ 3*(k/w) := by
    apply opNorm_le_bound _ (mul_nonneg (by norm_num) hkw)
    intro e
    have hCoords : (∑ i : Fin 3, e i • axis i) = e := by
      simpa only [axis,EuclideanSpace.basisFun_repr,EuclideanSpace.basisFun_apply] using
        (EuclideanSpace.basisFun (Fin 3) ℝ).sum_repr e
    have hApply : L e = ∑ i : Fin 3, e i • L (axis i) := calc
      _ = L (∑ i : Fin 3, e i • axis i) := congrArg L hCoords.symm
      _ = _ := by simp only [map_sum,map_smul]
    calc
      _ ≤ ∑ i : Fin 3, ‖e i‖*‖L (axis i)‖ := by
        rw [hApply]
        simpa only [norm_smul] using norm_sum_le Finset.univ (fun i : Fin 3 => e i • L (axis i))
      _ ≤ ∑ _i : Fin 3, ‖e‖*(k/w) :=
        Finset.sum_le_sum fun i _ => mul_le_mul (PiLp.norm_apply_le e i) (hAxis i) (norm_nonneg _) (norm_nonneg _)
      _ = _ := by simp only [Finset.sum_const,Finset.card_univ,Fintype.card_fin,nsmul_eq_mul,Nat.cast_ofNat]; ring
  have hC : (fun y => cNew (t,y)-cA (t,y)) = Fst ∘ ζ t := by
    funext y
    exact (hField t y).1.symm
  have hV : (fun y => vNew (t,y)-vA (t,y)) = Snd ∘ ζ t := by
    funext y
    exact (hField t y).2.symm
  rw [hC,hV,(Fst.hasFDerivAt.comp x (hDiff t x).hasFDerivAt).fderiv,
    (Snd.hasFDerivAt.comp x (hDiff t x).hasFDerivAt).fderiv]
  calc
    _ ≤ ‖Fst‖*‖L‖+‖Snd‖*‖L‖ := add_le_add (opNorm_comp_le _ _) (opNorm_comp_le _ _)
    _ ≤ 1*(3*(k/w))+1*(3*(k/w)) := add_le_add
      (mul_le_mul hFst hL (norm_nonneg _) zero_le_one) (mul_le_mul hSnd hL (norm_nonneg _) zero_le_one)
    _ = (6*k)*w⁻¹ := by rw [div_eq_mul_inv]; ring
    _ ≤ _ := mul_le_mul_of_nonneg_left (inverse_conjugatingWeight_le_radialPowerEnvelope ha hR x)
      (mul_nonneg (by norm_num) hk)

open MeasureTheory in
/-- Add the correction tail to the radial increment of the actual
approximate field. This retains both physical gradient differences
and the correction's exact contribution to the radial integral. -/
theorem preparedPacket_correctedGradient_radialEnvelope
    {T a R k : ℝ} (ha : 1 < a) (hR : 0 < R) (hk : 0 ≤ k)
    (ζ : Icc (0:ℝ) T → Space → AcousticFibre) (hDiff : ∀ t, Differentiable ℝ (ζ t))
    {vOld vA vNew : SpaceTime → Space} {cOld cA cNew : SpaceTime → ℝ}
    (hField : ∀ (t : Icc (0:ℝ) T) x,
      (ζ t x).fst = cNew (t,x)-cA (t,x) ∧
      (ζ t x).snd = vNew (t,x)-vA (t,x))
    (hWord : ∀ i : Fin 3, ∀ (t : Icc (0:ℝ) T) x,
      conjugatingWeight a R x*‖orderedDerivative [axis i] (ζ t) x‖ ≤ k)
    (B : ℝ → ℝ) (hB : Measurable B) (hB₀ : ∀ r, 0 ≤ B r) (hBM : AntitoneOn B (Ioi 0))
    (hI : IntegrableOn B (Ioi 0))
    (hApprox : ∀ (t : Icc (0:ℝ) T),
      Differentiable ℝ (fun y => cA (t,y)-cOld (t,y)) ∧
      Differentiable ℝ (fun y => vA (t,y)-vOld (t,y)) ∧
      ∀ x, ‖fderiv ℝ (fun y => cA (t,y)-cOld (t,y)) x‖+
        ‖fderiv ℝ (fun y => vA (t,y)-vOld (t,y)) x‖ ≤ B ‖x‖) :
    let envelope (r : ℝ) := B r+(6*k)*radialPowerEnvelope a R r
    Measurable envelope ∧ AntitoneOn envelope (Ioi 0) ∧ (∀ r, 0 ≤ envelope r) ∧
    IntegrableOn envelope (Ioi 0) ∧
    (∫ r in Ioi (0:ℝ), envelope r) = (∫ r in Ioi (0:ℝ), B r)+(6*k)*(R*(1+(a-1)⁻¹)) ∧
    ∀ (t : Icc (0:ℝ) T) x,
      ‖fderiv ℝ (fun y => cNew (t,y)-cOld (t,y)) x‖+
        ‖fderiv ℝ (fun y => vNew (t,y)-vOld (t,y)) x‖ ≤ envelope ‖x‖ := by
  intro envelope
  let tail := radialPowerEnvelope a R
  have ha₀ := zero_le_one.trans ha.le
  have hTail := radialPowerEnvelope_continuous a R
  have hTail₀ (r : ℝ) : 0 ≤ tail r := (radialPowerEnvelope_pos a R r).le
  have hK : 0 ≤ 6*k := mul_nonneg (by norm_num) hk
  have hTailIntegral : IntegrableOn tail (Ioi 0) ∧ (∫ r in Ioi (0:ℝ), tail r) = R*(1+(a-1)⁻¹) := by
    have h := radialPowerEnvelope_moment (a := a) (p := 1) hR (by simpa only [mul_one] using ha)
    simpa only [tail,Real.rpow_one,mul_one] using h
  have hCorr := preparedPacket_correctionGradient_le_radialEnvelope ha₀ hR hk ζ hDiff hField hWord
  have hTailSix : IntegrableOn (fun r => (6*k)*tail r) (Ioi 0) := hTailIntegral.1.const_mul _
  refine ⟨hB.add (measurable_const.mul hTail.measurable),?_,
    fun r => add_nonneg (hB₀ r) (mul_nonneg hK (hTail₀ r)),hI.add hTailSix,?_,?_⟩
  · intro x hx y hy hxy
    exact add_le_add (hBM hx hy hxy)
      (mul_le_mul_of_nonneg_left (radialPowerEnvelope_antitone ha₀ hR hxy) hK)
  · change (∫ r in Ioi (0:ℝ), B r+(6*k)*tail r) = _
    rw [integral_add hI hTailSix,integral_const_mul,hTailIntegral.2]
  · intro t x
    let Fst : AcousticFibre →L[ℝ] ℝ := WithLp.fstL 2 ℝ ℝ Space
    let Snd : AcousticFibre →L[ℝ] Space := WithLp.sndL 2 ℝ ℝ Space
    let dc (y : Space) := cNew (t,y)-cA (t,y)
    let dv (y : Space) := vNew (t,y)-vA (t,y)
    let ac (y : Space) := cA (t,y)-cOld (t,y)
    let av (y : Space) := vA (t,y)-vOld (t,y)
    have hc : Differentiable ℝ dc := by
      rw [show dc = Fst ∘ ζ t from funext fun y => (hField t y).1.symm]
      exact Fst.differentiable.comp (hDiff t)
    have hv : Differentiable ℝ dv := by
      rw [show dv = Snd ∘ ζ t from funext fun y => (hField t y).2.symm]
      exact Snd.differentiable.comp (hDiff t)
    rw [show (fun y => cNew (t,y)-cOld (t,y)) = dc+ac by funext y; dsimp [dc,ac]; abel,
      show (fun y => vNew (t,y)-vOld (t,y)) = dv+av by funext y; dsimp [dv,av]; abel,
      fderiv_add (hc x) ((hApprox t).1 x),fderiv_add (hv x) ((hApprox t).2.1 x)]
    calc
      _ ≤ (‖fderiv ℝ dc x‖+‖fderiv ℝ ac x‖)+(‖fderiv ℝ dv x‖+‖fderiv ℝ av x‖) :=
        add_le_add (norm_add_le _ _) (norm_add_le _ _)
      _ = (‖fderiv ℝ ac x‖+‖fderiv ℝ av x‖)+(‖fderiv ℝ dc x‖+‖fderiv ℝ dv x‖) := by ring
      _ ≤ _ := add_le_add ((hApprox t).2.2 x) (hCorr t x)

end ChaplyginBlowup.Acoustic
