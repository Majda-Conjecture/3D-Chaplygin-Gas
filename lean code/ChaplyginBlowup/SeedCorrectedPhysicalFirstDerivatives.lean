import ChaplyginBlowup.SeedClosedNewtonSolution
import ChaplyginBlowup.LagrangianFlow
import ChaplyginBlowup.CoordinateDerivativeTensors

/-! The radial feedback uses the velocity and sound projections of the
same weighted jet. The time identity is local on the open time slab;
the spatial identities use every time in the closed interval. -/
noncomputable section
open Set Filter ContinuousLinearMap
open scoped ContDiff Topology
namespace ChaplyginBlowup.Seed
open Acoustic TimeSobolev

private theorem weighted_opNorm_of_axes {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    (L : Space →L[ℝ] E) {χ err : ℝ} (hχ : 0 ≤ χ)
    (bound : ∀ i : Fin 3, χ * ‖L (axis i)‖ ≤ err) : χ*‖L‖ ≤ 3*err := calc
  _ ≤ χ * ∑ i : Fin 3, ‖L (axis i)‖ := mul_le_mul_of_nonneg_left (opNorm_le_sum_axis L) hχ
  _ = ∑ i : Fin 3, χ * ‖L (axis i)‖ := Finset.mul_sum ..
  _ ≤ ∑ _i : Fin 3, err := Finset.sum_le_sum (fun i _ => bound i)
  _ = 3*err := by rw [Fin.sum_univ_three]; ring

theorem ClosedSeedNewtonSolution.first_physical_jet_errors {T aw R err : ℝ} {q : ℕ}
    {U : SpaceTime → SoundState} (seed : ClosedSeedNewtonSolution U T aw R err q)
    (hq : 1 ≤ q) (sm : ContDiffOn ℝ ∞ U (Icc 0 T ×ˢ (univ : Set Space))) :
    let v := Function.uncurry seed.flow.v
    let c (p : SpaceTime) := (seed.flow.ρ p.1 p.2)⁻¹
    let va (p : SpaceTime) := (U p).fst
    let ca (p : SpaceTime) := (U p).snd
    (∀ (t : Icc (0:ℝ) T) x,
      conjugatingWeight aw R x * ‖velocityJacobian v (t,x)-velocityJacobian va (t,x)‖ ≤ 3*err ∧
      conjugatingWeight aw R x * ‖fderiv ℝ (fun y => c (t,y)) x-fderiv ℝ (fun y => ca (t,y)) x‖ ≤ 3*err) ∧
    (∀ t ∈ Ioo (0:ℝ) T, ∀ x,
      conjugatingWeight aw R x * ‖fderiv ℝ v (t,x) (1,0)-fderiv ℝ va (t,x) (1,0)‖ ≤ err ∧
      conjugatingWeight aw R x * |timePartial c (t,x)-timePartial ca (t,x)| ≤ err) := by
  intro v c va ca
  let Z (p : SpaceTime) : SoundState := (v p,c p)
  have smooth : ContDiffOn ℝ ∞ Z (Icc 0 T ×ˢ (univ : Set Space)) := seed.closedSmooth
  constructor
  · intro t x
    have slice (F : SpaceTime → SoundState) (h : ContDiffOn ℝ ∞ F (Icc 0 T ×ˢ (univ : Set Space))) :
        DifferentiableAt ℝ (fun y => F (t,y)) x :=
      (h.comp_contDiff (contDiff_const.prodMk contDiff_id) (fun y => ⟨t.property,mem_univ y⟩)).differentiable (by simp) x
    let vz (y : Space) := v (t,y)
    let va₀ (y : Space) := va (t,y)
    let cz (y : Space) := c (t,y)
    let ca₀ (y : Space) := ca (t,y)
    have z := slice Z smooth
    have a := slice U sm
    let F := seed.jet 0 t
    have rep : F = fun y => soundFibreEquiv (Z (t,y)-U (t,y)) := funext (seed.physicalError t)
    have df : DifferentiableAt ℝ F x := by
      rw [rep]
      exact soundFibreEquiv.differentiableAt.comp x (z.sub a)
    have dv : fderiv ℝ vz x-fderiv ℝ va₀ x =
        (WithLp.sndL 2 ℝ ℝ Space).comp (fderiv ℝ F x) := by
      have eq : (fun y => vz y-va₀ y) = (WithLp.sndL 2 ℝ ℝ Space) ∘ F := by rw [rep]; rfl
      rw [← fderiv_fun_sub z.fst a.fst,eq]
      exact ((WithLp.sndL 2 ℝ ℝ Space).hasFDerivAt.comp x df.hasFDerivAt).fderiv
    have dc : fderiv ℝ cz x-fderiv ℝ ca₀ x =
        (WithLp.fstL 2 ℝ ℝ Space).comp (fderiv ℝ F x) := by
      have eq : (fun y => cz y-ca₀ y) = (WithLp.fstL 2 ℝ ℝ Space) ∘ F := by rw [rep]; rfl
      rw [← fderiv_fun_sub z.snd a.snd,eq]
      exact ((WithLp.fstL 2 ℝ ℝ Space).hasFDerivAt.comp x df.hasFDerivAt).fderiv
    have hχ := (conjugatingWeight_pos aw R x).le
    have axisBound (i : Fin 3) : conjugatingWeight aw R x*‖fderiv ℝ F x (axis i)‖ ≤ err :=
      seed.weightedPointwise 0 [i] (by simpa only [List.length_cons,List.length_nil] using hq) t x
    constructor
    · change conjugatingWeight aw R x * ‖fderiv ℝ vz x-fderiv ℝ va₀ x‖ ≤ _
      rw [dv]
      exact weighted_opNorm_of_axes _ hχ (fun i => (mul_le_mul_of_nonneg_left
        (WithLp.norm_snd_le (p := 2) (α := ℝ) (β := Space) _) hχ).trans (axisBound i))
    · change conjugatingWeight aw R x * ‖fderiv ℝ cz x-fderiv ℝ ca₀ x‖ ≤ _
      rw [dc]
      exact weighted_opNorm_of_axes _ hχ (fun i => (mul_le_mul_of_nonneg_left
        (WithLp.norm_fst_le (p := 2) (α := ℝ) (β := Space) _) hχ).trans (axisBound i))
  · intro t ht x
    have nc : Icc (0:ℝ) T ×ˢ (univ : Set Space) ∈ 𝓝 (t,x) :=
      Filter.mem_of_superset ((isOpen_Ioo.prod isOpen_univ).mem_nhds
        (show (t,x) ∈ Ioo (0:ℝ) T ×ˢ (univ : Set Space) from ⟨ht,mem_univ x⟩))
        (prod_mono Ioo_subset_Icc_self Subset.rfl)
    have z := (smooth.contDiffAt nc).differentiableAt (by simp)
    have a := (sm.contDiffAt nc).differentiableAt (by simp)
    let J := seed.jet 1 t x
    have localEq : (fun s => soundFibreEquiv (Z (s,x)-U (s,x))) =ᶠ[𝓝 t] (fun s => seed.jet 0 s x) := by
      filter_upwards [isOpen_Ioo.mem_nhds ht] with s hs
      exact (seed.physicalError ⟨s,⟨hs.1.le,hs.2.le⟩⟩ x).symm
    have dz : HasDerivAt (fun s => soundFibreEquiv (Z (s,x)-U (s,x))) J t :=
      (seed.timeDerivative 0 t x).congr_of_eventuallyEq localEq
    have same : J = soundFibreEquiv (directional (1,0) Z (t,x)-directional (1,0) U (t,x)) :=
      dz.unique (soundFibreEquiv.toContinuousLinearMap.hasFDerivAt.comp_hasDerivAt t
        ((hasDerivAt_timeSlice z).sub (hasDerivAt_timeSlice a)))
    have vd : fderiv ℝ v (t,x) (1,0)-fderiv ℝ va (t,x) (1,0) = J.snd := by
      rw [same]
      change fderiv ℝ v (t,x) (1,0)-fderiv ℝ va (t,x) (1,0) = (fderiv ℝ Z (t,x) (1,0)).fst-(fderiv ℝ U (t,x) (1,0)).fst
      rw [show fderiv ℝ v (t,x) = (fst ℝ Space ℝ).comp (fderiv ℝ Z (t,x)) from z.hasFDerivAt.fst.fderiv,
        show fderiv ℝ va (t,x) = (fst ℝ Space ℝ).comp (fderiv ℝ U (t,x)) from a.hasFDerivAt.fst.fderiv]
      rfl
    have cd : timePartial c (t,x)-timePartial ca (t,x) = J.fst := by
      rw [same]
      change fderiv ℝ c (t,x) (1,0)-fderiv ℝ ca (t,x) (1,0) = (fderiv ℝ Z (t,x) (1,0)).snd-(fderiv ℝ U (t,x) (1,0)).snd
      rw [show fderiv ℝ c (t,x) = (snd ℝ Space ℝ).comp (fderiv ℝ Z (t,x)) from z.hasFDerivAt.snd.fderiv,
        show fderiv ℝ ca (t,x) = (snd ℝ Space ℝ).comp (fderiv ℝ U (t,x)) from a.hasFDerivAt.snd.fderiv]
      rfl
    have hj : conjugatingWeight aw R x * ‖J‖ ≤ err :=
      seed.weightedPointwise 1 [] (Nat.zero_le _) ⟨t,⟨ht.1.le,ht.2.le⟩⟩ x
    have hχ := (conjugatingWeight_pos aw R x).le
    rw [vd,cd,← Real.norm_eq_abs]
    exact ⟨(mul_le_mul_of_nonneg_left (WithLp.norm_snd_le (p := 2) (α := ℝ) (β := Space) J) hχ).trans hj,
      (mul_le_mul_of_nonneg_left (WithLp.norm_fst_le (p := 2) (α := ℝ) (β := Space) J) hχ).trans hj⟩

end ChaplyginBlowup.Seed
