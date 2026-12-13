import ChaplyginBlowup.Equation
import Mathlib.Analysis.Calculus.ContDiff.Comp
import Mathlib.Analysis.Calculus.ContDiff.Operations
import Mathlib.Analysis.Calculus.Deriv.Inv
import Mathlib.Tactic

/-! Equivalence of the density and sound speed formulations at positive density, using right time derivatives and spatial gradients and divergences. -/
noncomputable section
open Set Filter
open scoped Topology ContDiff

namespace ChaplyginBlowup

theorem divergence_scalar_velocity {ρ : Space → ℝ} {v : Space → Space} {x : Space}
    (hρ : DifferentiableAt ℝ ρ x) (hv : DifferentiableAt ℝ v x) :
    divergence (fun y => ρ y • v y) x = ρ x * divergence v x + fderiv ℝ ρ x (v x) := by
  have hexp : (∑ i : Fin 3, v x i • axis i) = v x := by
    simpa [axis] using (EuclideanSpace.basisFun (Fin 3) ℝ).sum_repr (v x)
  have hcon : fderiv ℝ ρ x (v x) = ∑ i : Fin 3, (fderiv ℝ ρ x (axis i)) * v x i := by
    conv_lhs => rw [← hexp]
    simp [map_sum, map_smul, smul_eq_mul, mul_comm]
  rw [hcon]
  simp only [divergence, fderiv_fun_smul hρ hv, add_apply,
    smul_apply, ContinuousLinearMap.smulRight_apply, PiLp.add_apply,
    PiLp.smul_apply, smul_eq_mul, Finset.sum_add_distrib, Finset.mul_sum]

private theorem continuity_equivalence {ρ : ℝ → Space → ℝ} {v : Space → Space} {t : ℝ} {x : Space}
    (hn : ρ t x ≠ 0) (hrt : DifferentiableWithinAt ℝ (fun a => ρ a x) (Ici 0) t)
    (hr : DifferentiableAt ℝ (ρ t) x) (hv : DifferentiableAt ℝ v x) :
    (derivWithin (fun a => ρ a x) (Ici 0) t + divergence (fun y => ρ t y • v y) x = 0) ↔
      (derivWithin (fun a => (ρ a x)⁻¹) (Ici 0) t +
        fderiv ℝ (fun y => (ρ t y)⁻¹) x (v x) = (ρ t x)⁻¹ * divergence v x) := by
  have hd : fderiv ℝ (fun y => (ρ t y)⁻¹) x = -((ρ t x)^2)⁻¹ • fderiv ℝ (ρ t) x :=
    ((hasDerivAt_inv hn).comp_hasFDerivAt x hr.hasFDerivAt).fderiv
  rw [divergence_scalar_velocity hr hv, derivWithin_fun_inv' hrt hn, hd,
    smul_apply, smul_eq_mul]
  field_simp [hn]
  constructor <;> intro h <;> linarith

theorem pressure_gradient_identity {ρ : Space → ℝ} {x : Space}
    (hn : ρ x ≠ 0) (hr : DifferentiableAt ℝ ρ x) :
    (ρ x)⁻¹ • gradient (fun y => (ρ y)⁻¹) x = -(((ρ x)⁻¹ ^ 3) • gradient ρ x) := by
  have hd : fderiv ℝ (fun y => (ρ y)⁻¹) x = -((ρ x)^2)⁻¹ • fderiv ℝ ρ x :=
    ((hasDerivAt_inv hn).comp_hasFDerivAt x hr.hasFDerivAt).fderiv
  unfold gradient
  rw [hd, map_smul, smul_smul, ← neg_smul]
  congr 1
  field_simp

/-- The continuity and momentum equations in the sound speed variable hold pointwise on [0, T). -/
def SoundEquations (v : ℝ → Space → Space) (c : ℝ → Space → ℝ) (T : ℝ) : Prop :=
  ∀ t ∈ Ico 0 T, ∀ x,
    (derivWithin (fun a => c a x) (Ici 0) t + fderiv ℝ (c t) x (v t x) = c t x * divergence (v t) x) ∧
    (derivWithin (fun a => v a x) (Ici 0) t + fderiv ℝ (v t) x (v t x) = c t x • gradient (c t) x)

theorem solves_iff_sound_equations {u : Flow} {T : ℝ} (hT : 0 < T)
    (hv : ContDiffOn ℝ ∞ (Function.uncurry u.v) (Ico 0 T ×ˢ (univ : Set Space)))
    (hr : ContDiffOn ℝ ∞ (Function.uncurry u.ρ) (Ico 0 T ×ˢ (univ : Set Space)))
    (hρ : ∀ t ∈ Ico 0 T, ∀ x, 0 < u.ρ t x) :
    SolvesOn u T ↔ SoundEquations u.v (fun t x => (u.ρ t x)⁻¹) T := by
  have hdiff (t : ℝ) (ht : t ∈ Ico 0 T) (x : Space) :
      DifferentiableAt ℝ (u.v t) x ∧ DifferentiableAt ℝ (u.ρ t) x ∧
      DifferentiableWithinAt ℝ (fun a => u.ρ a x) (Ici 0) t := by
    have he : ContDiff ℝ ∞ (fun y : Space => (t,y)) := contDiff_const.prodMk contDiff_id
    have hm : ∀ y : Space, (t,y) ∈ Ico 0 T ×ˢ (univ : Set Space) := fun _ => ⟨ht,trivial⟩
    refine ⟨((hv.comp_contDiff he hm).differentiable (by simp)) x,
      ((hr.comp_contDiff he hm).differentiable (by simp)) x, ?_⟩
    have ht' : ContDiffOn ℝ ∞ (fun a => u.ρ a x) (Ico 0 T) :=
      hr.comp (contDiff_id.prodMk contDiff_const).contDiffOn (fun a ha => ⟨ha,trivial⟩)
    have hi : Iio T ∈ 𝓝 t := isOpen_Iio.mem_nhds ht.2
    have hloc : Ico 0 T ∈ 𝓝[Ici 0] t := by
      filter_upwards [self_mem_nhdsWithin, mem_nhdsWithin_of_mem_nhds hi] with a h₀ h₁
      exact ⟨h₀,h₁⟩
    exact (ht'.differentiableOn (by simp) t ht).mono_of_mem_nhdsWithin hloc
  have hm (t : ℝ) (ht : t ∈ Ico 0 T) (x : Space) :=
    continuity_equivalence (v := u.v t) (hρ t ht x).ne' (hdiff t ht x).2.2
      (hdiff t ht x).2.1 (hdiff t ht x).1
  have hp (t : ℝ) (ht : t ∈ Ico 0 T) (x : Space) :=
    pressure_gradient_identity (hρ t ht x).ne' (hdiff t ht x).2.1
  constructor
  · intro hu t ht x
    refine ⟨(hm t ht x).mp (hu.mass t ht x), ?_⟩
    rw [hp t ht x]
    exact eq_neg_of_add_eq_zero_left (hu.momentum t ht x)
  · intro hc
    refine ⟨hT,hv,hr,hρ,fun t ht x => (hm t ht x).mpr (hc t ht x).1, ?_⟩
    intro t ht x
    have h := (hc t ht x).2
    rw [hp t ht x] at h
    rw [h, neg_add_cancel]

/-- Recover a solution in the density variable from a smooth solution with positive sound speed. -/
theorem solves_of_soundSpeed {v : ℝ → Space → Space} {c : ℝ → Space → ℝ} {T : ℝ}
    (hT : 0 < T) (hv : ContDiffOn ℝ ∞ (Function.uncurry v) (Ico 0 T ×ˢ (univ : Set Space)))
    (hc : ContDiffOn ℝ ∞ (Function.uncurry c) (Ico 0 T ×ˢ (univ : Set Space)))
    (hpos : ∀ t ∈ Ico 0 T, ∀ x, 0 < c t x) (heq : SoundEquations v c T) :
    SolvesOn ⟨v, fun t x => (c t x)⁻¹⟩ T := by
  let u : Flow := ⟨v, fun t x => (c t x)⁻¹⟩
  apply (solves_iff_sound_equations (u := u) hT hv
    (hc.inv (fun p hp => (hpos p.1 hp.1 p.2).ne')) (fun t ht x => inv_pos.mpr (hpos t ht x))).mpr
  simpa only [u, inv_inv] using heq

end ChaplyginBlowup
