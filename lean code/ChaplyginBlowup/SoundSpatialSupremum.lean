import ChaplyginBlowup.LocalSobolevTwo
import ChaplyginBlowup.AcousticSymmetricCoefficient
import ChaplyginBlowup.SpatialWeakDerivative

/-! Bound a smooth acoustic jet by its two genuine spatial derivatives
in the ordinary spatial Hilbert space. -/

noncomputable section

open Filter MeasureTheory ContinuousLinearMap InnerProductSpace
open scoped ContDiff ENNReal

namespace ChaplyginBlowup.Acoustic

open VectorPotential Sobolev

local notation "L²" => HilbertSpatialL2 AcousticFibre

private theorem fibre_norm_le_scalar_sum (z : AcousticFibre) :
    ‖z‖ ≤ ‖z.fst‖+∑ i : Fin 3, ‖z.snd i‖ := by
  have hV : ‖z.snd‖ ≤ ∑ i : Fin 3, ‖z.snd i‖ := by
    have he : (∑ i : Fin 3, z.snd i • axis i) = z.snd := by
      simpa only [axis,EuclideanSpace.basisFun_repr,EuclideanSpace.basisFun_apply] using
        (EuclideanSpace.basisFun (Fin 3) ℝ).sum_repr z.snd
    nth_rw 1 [← he]
    refine (norm_sum_le _ _).trans_eq ?_
    apply Finset.sum_congr rfl
    intro i _
    rw [norm_smul,show ‖axis i‖ = 1 by simp [axis],mul_one]
  apply le_trans _ (add_le_add le_rfl hV)
  rw [WithLp.prod_norm_eq_of_L2]
  exact (Real.sqrt_le_iff.mpr ⟨by positivity,by
    nlinarith only [mul_nonneg (norm_nonneg z.fst) (norm_nonneg z.snd)]⟩)

theorem projectedAcousticField_memLp_bound {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    {f : Space → AcousticFibre} (v : L²)
    (hv : (v : Space → AcousticFibre) =ᵐ[volume] f)
    (P : AcousticFibre →L[ℝ] E) (hP : ‖P‖ ≤ 1) :
    let F := P ∘ f
    MemLp F 2 (volume : Measure Space) ∧ lpNorm F 2 (volume : Measure Space) ≤ ‖v‖ := by
  intro F
  have hF : F =ᵐ[(volume : Measure Space)] fun x => P (v x) :=
    hv.symm.mono fun x hx => congrArg P hx
  have hS : MemLp F 2 (volume : Measure Space) :=
    (memLp_congr_ae hF).mpr (P.comp_memLp' (Lp.memLp v))
  refine ⟨hS,?_⟩
  rw [← toReal_eLpNorm hS.1,eLpNorm_congr_ae hF,Lp.norm_def]
  apply ENNReal.toReal_mono (Lp.memLp v).2.ne
  apply eLpNorm_mono_ae
  exact Eventually.of_forall fun x =>
    ((P.le_of_opNorm_le hP (v x)).trans_eq (one_mul _))

set_option maxHeartbeats 8300000 in
theorem exists_smooth_soundField_bound_of_jets {J : Type*} (next : Fin 3 → J → J) :
    ∃ C : ℝ, 0 < C ∧ ∀ (f : J → Space → AcousticFibre),
      (∀ l, ContDiff ℝ ∞ (f l)) →
      (∀ l (i : Fin 3) x, fderiv ℝ (f l) x (axis i) = f (next i l) x) →
      ∀ (u : J → L²), (∀ l, (u l : Space → AcousticFibre) =ᵐ[volume] f l) →
      ∀ l x, ‖f l x‖ ≤
        C*∑ i : Fin 3, (‖u l‖+2*‖u (next i l)‖+‖u (next i (next i l))‖) := by
  obtain ⟨C,hC,hSob⟩ := exists_scalar_sup_bound_of_two_derivatives
  refine ⟨4*C,by positivity,?_⟩
  intro f hSmooth hDer u hu l x
  let E := ∑ i : Fin 3, (‖u l‖+2*‖u (next i l)‖+‖u (next i (next i l))‖)
  have hScalar (P : AcousticFibre →L[ℝ] ℝ) (hP : ‖P‖ ≤ 1) :
      ‖P (f l x)‖ ≤ C*E := by
    let F (j : J) := P ∘ f j
    have hS (j : J) : ContDiff ℝ ∞ (F j) := P.contDiff.comp (hSmooth j)
    have hd (j : J) (i : Fin 3) :
        partialDerivative (F j) i = F (next i j) := by
      funext y
      have hV : DifferentiableAt ℝ (f j) y := (hSmooth j).differentiable (by simp) y
      have h := (P.hasFDerivAt.comp y hV.hasFDerivAt).fderiv
      unfold partialDerivative
      rw [show fderiv ℝ (F j) y = P.comp (fderiv ℝ (f j) y) from h,comp_apply]
      change P ((fderiv ℝ (f j) y) (axis i)) = P (f (next i j) y)
      rw [hDer]
    have hL (j : J) := projectedAcousticField_memLp_bound (u j) (hu j) P hP
    have h₁ (i : Fin 3) : MemLp (partialDerivative (F l) i) 2 volume := by
      rw [hd]
      exact (hL _).1
    have h₂ (i : Fin 3) : MemLp (partialDerivative (partialDerivative (F l) i) i) 2 volume := by
      rw [hd,hd]
      exact (hL _).1
    refine (hSob (F l) (hS l) (hL l).1 h₁ h₂ x).trans ?_
    apply mul_le_mul_of_nonneg_left _ hC.le
    apply Finset.sum_le_sum
    intro i _
    rw [hd,hd]
    exact add_le_add (add_le_add (hL l).2 (mul_le_mul_of_nonneg_left (hL (next i l)).2
      (by norm_num))) (hL (next i (next i l))).2
  let P := WithLp.fstL 2 ℝ ℝ Space
  let Q (i : Fin 3) := (EuclideanSpace.proj i : Space →L[ℝ] ℝ).comp (WithLp.sndL 2 ℝ ℝ Space)
  have hP : ‖P‖ ≤ 1 := opNorm_le_bound _ zero_le_one fun v => by
    simpa only [P,WithLp.fstL_apply,one_mul] using
      WithLp.norm_fst_le (p := 2) (α := ℝ) (β := Space) v
  have hQ (i : Fin 3) : ‖Q i‖ ≤ 1 := opNorm_le_bound _ zero_le_one fun v => by
    change ‖v.snd i‖ ≤ 1*‖v‖
    rw [one_mul]
    exact (PiLp.norm_apply_le v.snd i).trans (WithLp.norm_snd_le (p := 2) (α := ℝ) (β := Space) v)
  let v := f l x
  change ‖v‖ ≤ (4*C)*E
  calc
    _ ≤ ‖P v‖+∑ i : Fin 3, ‖Q i v‖ := fibre_norm_le_scalar_sum v
    _ ≤ C*E+∑ _i : Fin 3, C*E :=
      add_le_add (hScalar P hP) (Finset.sum_le_sum fun i _ => hScalar (Q i) (hQ i))
    _ = _ := by simp only [Finset.sum_const,Finset.card_univ,Fintype.card_fin,nsmul_eq_mul,Nat.cast_ofNat]; ring

end ChaplyginBlowup.Acoustic
