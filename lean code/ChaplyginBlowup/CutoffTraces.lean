import ChaplyginBlowup.SobolevCutoffLimit

/-! For each homogeneous Sobolev representative, the cutoff fields converge strongly in the energy norm at every time, including both endpoints. -/
noncomputable section
open Set MeasureTheory Filter
open scoped ENNReal Topology
namespace ChaplyginBlowup.Acoustic.Variables
open ChaplyginBlowup.Helmholtz

theorem kinetic_le_components {ι : Type*} (U : Variables ι) (z : ι × Space) :
    U.kinetic z ≤ |U.p z| + ‖U.q z‖ := by
  apply Real.sqrt_le_iff.mpr
  refine ⟨add_nonneg (abs_nonneg _) (norm_nonneg _),?_⟩
  nlinarith only [sq_abs (U.p z),mul_nonneg (abs_nonneg (U.p z)) (norm_nonneg (U.q z))]

private theorem size_le_components {ι : Type*} (U : Variables ι) (z : ι × Space) :
    U.size z ≤ |U.p z| + ‖U.q z‖ + |U.radial z| := by
  apply Real.sqrt_le_iff.mpr
  refine ⟨by positivity,?_⟩
  change (U.p z)^2+‖U.q z‖^2+(U.radial z)^2 ≤ _
  nlinarith only [sq_abs (U.p z),sq_abs (U.radial z),
    mul_nonneg (abs_nonneg (U.p z)) (norm_nonneg (U.q z)),
    mul_nonneg (abs_nonneg (U.p z)) (abs_nonneg (U.radial z)),
    mul_nonneg (norm_nonneg (U.q z)) (abs_nonneg (U.radial z))]

theorem spatialCut_eventually_size {ι : Type*} (U : Variables ι) (z : ι × Space) :
    ∀ᶠ n : ℕ in atTop, (U.spatialCut ((n:ℝ)+1)).size z = U.size z := by
  filter_upwards [outerCutoff_exhausts z.2] with n hn
  simp [size,spatialCut,hn.1,hn.2]

/-- This is a statement about each specified trace, with no exceptional times.
The input assumptions give the actual L² scalar and the canonical L⁶ potential. -/
theorem spatialCut_trace {ι : Type*} (U : Variables ι) (t : ι) (hp : MemLp (fun x => U.p (t,x)) 2 volume)
    {g : gradientSpace (volume : Measure Space)} (hq : (fun x => U.q (t,x)) =ᵐ[volume] g.val)
    (hu : (fun x => U.potential (t,x)) =ᵐ[volume] potentialOf g) :
    Tendsto (fun n : ℕ => eLpNorm (fun x => U.cutError ((n:ℝ)+1) (t,x)) 2 volume) atTop (𝓝 0) ∧
    Tendsto (fun n : ℕ => eLpNorm (fun x => (U.spatialCut ((n:ℝ)+1)).kinetic (t,x)) 2 volume) atTop
      (𝓝 (eLpNorm (fun x => U.kinetic (t,x)) 2 volume)) := by
  have mq := (memLp_congr_ae hq).mpr (Lp.memLp g.val)
  have mu := (memLp_congr_ae hu).mpr (Lp.memLp (potentialOf g))
  have hr' : (fun x => U.radial (t,x)) =ᵐ[volume] fun x => potentialOf g x / ‖x‖ := by
    filter_upwards [hu] with x hx
    exact congrArg (fun y : ℝ => y/‖x‖) hx
  have hr := hr'.trans (radialPotential_ae g).symm
  have mr := (memLp_congr_ae hr).mpr (Lp.memLp (radialPotential g))
  let W (x : Space) := |U.p (t,x)| + ‖U.q (t,x)‖ + |U.radial (t,x)|
  have mW : MemLp W 2 volume := (hp.norm.add mq.norm).add mr.norm
  obtain ⟨K,hK,hb⟩ := cutError_bound
  let D := (K+1) • W
  have mD : MemLp D 2 volume := mW.const_smul _
  have wpos (x : Space) : 0 ≤ W x := by dsimp [W]; positivity
  have dnorm (x : Space) : ‖D x‖ = K*W x+W x := by
    change ‖(K+1)*W x‖ = _
    rw [Real.norm_of_nonneg (mul_nonneg (by positivity) (wpos x))]
    ring
  have ebd (n : ℕ) (x : Space) : ‖U.cutError ((n:ℝ)+1) (t,x)‖ ≤ K*W x :=
    (hb U _ (by positivity) _).trans (mul_le_mul_of_nonneg_left (size_le_components U _) hK.le)
  have meas (R : ℝ) : AEStronglyMeasurable (fun x => (U.spatialCut R).p (t,x)) volume ∧
      AEStronglyMeasurable (fun x => (U.spatialCut R).q (t,x)) volume :=
    ⟨(outerCutoff_smooth R).continuous.aestronglyMeasurable.mul hp.1,
      ((outerCutoff_smooth R).continuous.aestronglyMeasurable.smul mq.1).add
        (mu.1.smul (smooth_gradient (outerCutoff_smooth R)).continuous.aestronglyMeasurable)⟩
  constructor
  · apply l2_vanish_dominated (D := D) _ mD.2.ne _ (Eventually.of_forall (fun x => cutError_eventually U (t,x)))
    · intro n
      obtain ⟨mp,mq'⟩ := meas ((n:ℝ)+1)
      exact ((mp.sub hp.1).norm).add (mq'.sub mq.1).norm
    · exact fun n => Eventually.of_forall (fun x => by rw [dnorm]; linarith only [ebd n x,wpos x])
  · apply l2_tendsto_dominated (D := D) _ mD.2.ne _ _
    · intro n
      obtain ⟨mp,mq'⟩ := meas ((n:ℝ)+1)
      exact ((mp.aemeasurable.pow_const 2).add (mq'.norm.aemeasurable.pow_const 2)).sqrt.aestronglyMeasurable
    · intro n
      apply Eventually.of_forall
      intro x
      let S := U.spatialCut ((n:ℝ)+1)
      have hp' : |S.p (t,x)| ≤ |S.p (t,x)-U.p (t,x)| + |U.p (t,x)| := by
        simpa only [sub_add_cancel] using abs_add_le (S.p (t,x)-U.p (t,x)) (U.p (t,x))
      have hq' : ‖S.q (t,x)‖ ≤ ‖S.q (t,x)-U.q (t,x)‖ + ‖U.q (t,x)‖ := by
        simpa only [sub_add_cancel] using norm_add_le (S.q (t,x)-U.q (t,x)) (U.q (t,x))
      have he := ebd n x
      rw [Real.norm_of_nonneg (show 0 ≤ U.cutError ((n:ℝ)+1) (t,x) from add_nonneg (abs_nonneg _) (norm_nonneg _))] at he
      change |S.p (t,x)-U.p (t,x)| + ‖S.q (t,x)-U.q (t,x)‖ ≤ K*W x at he
      rw [Real.norm_of_nonneg (show 0 ≤ S.kinetic (t,x) from Real.sqrt_nonneg _),dnorm]
      have hW : |U.p (t,x)|+‖U.q (t,x)‖ ≤ W x := le_add_of_nonneg_right (abs_nonneg _)
      linarith only [kinetic_le_components S (t,x),hp',hq',he,hW]
    · apply Eventually.of_forall
      intro x
      filter_upwards [outerCutoff_exhausts x] with n hn
      simp [kinetic,spatialCut,hn.1,hn.2]

end ChaplyginBlowup.Acoustic.Variables
