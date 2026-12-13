import ChaplyginBlowup.WeakSobolevWordSupremum
import ChaplyginBlowup.TimeSobolevTrace
import ChaplyginBlowup.SpatialWeakCommutator

/-! Strong time continuity for the high-coefficient terms of a spatial
Leibniz expansion. The coefficient uses a true spatial L² trace. -/

noncomputable section

open Set Filter Finset MeasureTheory ContinuousLinearMap
open scoped ENNReal Topology

namespace ChaplyginBlowup.Acoustic

open TimeSobolev

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [CompleteSpace E]

local notation "μ" => (volume : Measure Space)
local notation "L²" => HilbertSpatialL2 E
local notation "OpL²" => Lp (E →L[ℝ] E) 2 (volume : Measure Space)

private theorem exists_operatorLp_apply_of_ae_sup
    (A : OpL²) (u : L²) {B : ℝ} (hB : 0 ≤ B) (hu : ∀ᵐ x ∂μ, ‖u x‖ ≤ B) :
    ∃ p : L², (∀ᵐ x ∂μ, p x = A x (u x)) ∧ ‖p‖ ≤ B*‖A‖ := by
  let f (x : Space) := A x (u x)
  let g := B • fun x : Space => ‖A x‖
  have hF : AEStronglyMeasurable f μ :=
    (show Continuous (fun w : (E →L[ℝ] E) × E => w.1 w.2) from
      continuous_fst.clm_apply continuous_snd).comp_aestronglyMeasurable
      ((Lp.aestronglyMeasurable A).prodMk (Lp.aestronglyMeasurable u))
  have hG : MemLp g 2 μ := (Lp.memLp A).norm.const_smul B
  have hPoint : ∀ᵐ x ∂μ, ‖f x‖ ≤ ‖g x‖ := hu.mono fun x hx =>
    (((A x).le_opNorm (u x)).trans
      (mul_le_mul_of_nonneg_left hx (norm_nonneg _))).trans
      (by change ‖A x‖*B ≤ |B*‖A x‖|; rw [abs_of_nonneg (mul_nonneg hB (norm_nonneg _)),mul_comm])
  have hMem : MemLp f 2 μ := hG.of_le hF hPoint
  refine ⟨hMem.toLp f,MemLp.coeFn_toLp hMem,?_⟩
  rw [Lp.norm_toLp]
  have hLp : lpNorm g 2 μ = B*‖A‖ := by
    change lpNorm (B • fun x : Space => ‖A x‖) 2 μ = _
    rw [lpNorm_const_smul]
    change ‖B‖*lpNorm (fun x : Space => ‖A x‖) 2 μ = _
    rw [Real.norm_of_nonneg hB,lpNorm_norm (Lp.aestronglyMeasurable A),← toReal_eLpNorm (Lp.aestronglyMeasurable A)]
    rfl
  exact (ENNReal.toReal_mono hG.eLpNorm_ne_top (eLpNorm_mono_ae hPoint)).trans_eq
    ((toReal_eLpNorm hG.1).trans hLp)

set_option maxHeartbeats 9600000 in
theorem exists_spatialTrace_product_of_L2_coefficient
    {T : ℝ} {m : ℕ} (A : Trace T OpL²) (U : List Space → Trace T L²)
    (hU : ∀ t, HasSpatialWeakDerivativesTo m (fun l => U l t))
    (l : List Space) (hl : l.length+2 ≤ m) :
    ∃ W : Trace T L², ∀ t, ∀ᵐ x ∂μ, W t x = A t x (U l t x) := by
  obtain ⟨C,hC,hSup⟩ := exists_weakHilbert_wordEssSupBound (K := E)
  let K (u : List Space → L²) := C*∑ i : Fin 3, (‖u l‖+2*‖u (axis i::l)‖+‖u (axis i::axis i::l)‖)
  have hK₀ (u : List Space → L²) : 0 ≤ K u := by dsimp only [K]; positivity
  have hS (u : List Space → L²) (h : HasSpatialWeakDerivativesTo m u) :
      ∀ᵐ x ∂μ, ‖u l x‖ ≤ K u := (hSup u m (fun l hl e => h l e hl) l hl).1
  let Uat (t : Icc (0:ℝ) T) (l : List Space) := U l t
  let B (t : Icc (0:ℝ) T) := K (Uat t)
  choose W hW hWnorm using fun (t : Icc (0:ℝ) T) =>
    exists_operatorLp_apply_of_ae_sup (A t) (U l t) (hK₀ (Uat t)) (hS (Uat t) (hU t))
  have hCont : Continuous W := by
    apply continuous_iff_continuousAt.mpr
    intro s
    let Diff (t : Icc (0:ℝ) T) (l : List Space) := U l t-U l s
    let D (t : Icc (0:ℝ) T) := K (Diff t)
    have hDiff (t : Icc (0:ℝ) T) : HasSpatialWeakDerivativesTo m (Diff t) :=
      fun l e hl => (hU t l e hl).sub (hU s l e hl)
    have hBd (t : Icc (0:ℝ) T) :
        ‖W t-W s‖ ≤ B t*‖A t-A s‖ + D t*‖A s‖ := by
      obtain ⟨P,hP,hPn⟩ := exists_operatorLp_apply_of_ae_sup
        (A t-A s) (U l t) (hK₀ (Uat t)) (hS (Uat t) (hU t))
      obtain ⟨Q,hQ,hQn⟩ := exists_operatorLp_apply_of_ae_sup
        (A s) (Diff t l) (hK₀ (Diff t)) (hS (Diff t) (hDiff t))
      have hSplit : W t-W s = P+Q := by
        apply Lp.ext
        filter_upwards [hW t,hW s,hP,hQ,Lp.coeFn_sub (W t) (W s),Lp.coeFn_add P Q,
          Lp.coeFn_sub (A t) (A s),Lp.coeFn_sub (U l t) (U l s)] with x hwt hws hp hq hw hr ha hu
        change (W t-W s) x = W t x-W s x at hw
        change (P+Q) x = P x+Q x at hr
        change (A t-A s) x = A t x-A s x at ha
        change Diff t l x = U l t x-U l s x at hu
        rw [hw,hr,hwt,hws,hp,hq,ha,hu,sub_apply,map_sub]
        abel
      rw [hSplit]
      exact (norm_add_le P Q).trans (add_le_add hPn hQn)
    have hMajor : Continuous (fun t : Icc (0:ℝ) T => B t*‖A t-A s‖+D t*‖A s‖) := by
      dsimp only [B,D,K,Uat,Diff]
      fun_prop
    have hZero : B s*‖A s-A s‖+D s*‖A s‖ = 0 := by simp [D,K,Diff]
    have hLimit : Tendsto (fun t : Icc (0:ℝ) T => B t*‖A t-A s‖+D t*‖A s‖) (𝓝 s) (𝓝 0) := by
      have h := hMajor.continuousAt (x := s)
      simpa only [ContinuousAt,hZero] using h
    apply tendsto_iff_norm_sub_tendsto_zero.mpr
    exact squeeze_zero' (Eventually.of_forall fun _ => norm_nonneg _) (Eventually.of_forall hBd) hLimit
  exact ⟨⟨W,hCont⟩,hW⟩

end ChaplyginBlowup.Acoustic
