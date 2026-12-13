import ChaplyginBlowup.SeedClosedTimeRepresentativesFromState
import ChaplyginBlowup.SeedWeightedVelocitySpatialJets

/-! The first line of `eq:flow-time-chain` on the closed seed interval.
The time derivative uses the physical interval, including both endpoints.
At spatial order zero the transport product places its Jacobian in weighted
L² and its velocity in the original uniform speed bound. -/

noncomputable section
open Set Filter MeasureTheory ContinuousLinearMap
open scoped ContDiff ENNReal
namespace ChaplyginBlowup.Seed
open Acoustic

def seedMaterialAcceleration (T : ℝ) (f : Flow) (t : ℝ) (x : Space) : Space :=
  derivWithin (fun s => f.v s x) (Icc 0 T) t + fderiv ℝ (f.v t) x (f.v t x)

private theorem velocity_rate_along_particle {f : Flow} {T : ℝ} (hT : 0 < T)
    (smooth : ContDiffOn ℝ ∞ (Function.uncurry f.v) (Icc 0 T ×ˢ (univ : Set Space)))
    {X : ℝ → Space} (t : Icc (0:ℝ) T)
    (ode : HasDerivWithinAt X (f.v t (X t)) (Icc 0 T) (t:ℝ)) :
    HasDerivWithinAt (fun s => f.v s (X s)) (seedMaterialAcceleration T f t (X t)) (Icc 0 T) (t:ℝ) := by
  let I := Icc (0:ℝ) T
  let S := I ×ˢ (univ : Set Space)
  let x := X t
  let D := fderivWithin ℝ (Function.uncurry f.v) S (t,x)
  have hd : HasFDerivWithinAt (Function.uncurry f.v) D S (t,x) :=
    ((smooth.differentiableOn (by simp)) (t,x) ⟨t.property,mem_univ _⟩).hasFDerivWithinAt
  have path : HasDerivWithinAt (fun s : ℝ => (s,X s)) (1,f.v t x) I (t:ℝ) :=
    (hasDerivAt_id (t:ℝ)).hasDerivWithinAt.prodMk ode
  have moving := hd.comp_hasDerivWithinAt (t:ℝ) path
    (show MapsTo (fun s : ℝ => (s,X s)) I S from fun s hs => ⟨hs,mem_univ _⟩)
  have fixedPath : HasDerivWithinAt (fun s : ℝ => (s,x)) (1,0) I (t:ℝ) :=
    (hasDerivAt_id (t:ℝ)).hasDerivWithinAt.prodMk (hasDerivWithinAt_const _ _ _)
  have fixed := HasFDerivWithinAt.comp_hasDerivWithinAt
    (l := Function.uncurry f.v) (l' := D) (f := fun s : ℝ => (s,x)) (t:ℝ) hd fixedPath
    (show MapsTo (fun s : ℝ => (s,x)) I S from fun _ hs => ⟨hs,mem_univ x⟩)
  have timeRate : derivWithin (fun s => f.v s x) I (t:ℝ) = D (1,0) := by
    change derivWithin ((Function.uncurry f.v) ∘ (fun s : ℝ => (s,x))) I (t:ℝ) = D (1,0)
    exact fixed.derivWithin (uniqueDiffOn_Icc hT t t.property)
  have spacePath : HasFDerivWithinAt (fun y : Space => ((t:ℝ),y))
      (inr ℝ ℝ Space) univ x := (hasFDerivAt_prodMk_right (t:ℝ) x).hasFDerivWithinAt
  have spatial := hasFDerivWithinAt_univ.mp (hd.comp x spacePath (fun y _ => ⟨t.property,mem_univ y⟩))
  have spaceRate : fderiv ℝ (f.v t) x (f.v t x) = D (0,f.v t x) :=
    congrArg (fun L : Space →L[ℝ] Space => L (f.v t x)) spatial.fderiv
  apply moving.congr_deriv
  change D (1,f.v t x) = derivWithin (fun s => f.v s x) I (t:ℝ) + fderiv ℝ (f.v t) x (f.v t x)
  rw [timeRate,spaceRate,show ((1,f.v t x) : SpaceTime) = (1,0)+(0,f.v t x) by simp,map_add]

theorem seed_particle_second_derivative {f : Flow} {T : ℝ} (hT : 0 < T)
    (smooth : ContDiffOn ℝ ∞ (Function.uncurry f.v) (Icc 0 T ×ˢ (univ : Set Space)))
    {X : ℝ → Space} (ode : ∀ t : Icc (0:ℝ) T,
      HasDerivWithinAt X (f.v t (X t)) (Icc 0 T) (t:ℝ)) (t : Icc (0:ℝ) T) :
    HasDerivWithinAt (derivWithin X (Icc 0 T)) (seedMaterialAcceleration T f t (X t)) (Icc 0 T) (t:ℝ) ∧
      derivWithin (derivWithin X (Icc 0 T)) (Icc 0 T) (t:ℝ) = seedMaterialAcceleration T f t (X t) := by
  have first (s : ℝ) (hs : s ∈ Icc 0 T) : derivWithin X (Icc 0 T) s = f.v s (X s) :=
    (ode ⟨s,hs⟩).derivWithin (uniqueDiffOn_Icc hT s hs)
  have second := (velocity_rate_along_particle hT smooth t (ode t)).congr_of_mem first t.property
  exact ⟨second,second.derivWithin (uniqueDiffOn_Icc hT t t.property)⟩

theorem WeightedSeedStateClass.material_acceleration {T aw R B speed : ℝ} {f : Flow}
    (hT : 0 < T) (hs : 0 ≤ speed) (state : WeightedSeedStateClass f T aw R B)
    (smooth : ContDiffOn ℝ ∞ (fun z : SpaceTime => (f.v z.1 z.2,(f.ρ z.1 z.2)⁻¹))
      (Icc 0 T ×ˢ (univ : Set Space)))
    (bound : ∀ (t : Icc (0:ℝ) T) x, ‖f.v t x‖ ≤ speed) (t : Icc (0:ℝ) T) :
    let ν := densityMeasure fun x => conjugatingWeight aw R x^2
    let a := seedMaterialAcceleration T f t
    let cap := (1+speed)*Real.exp B
    MemLp a 2 ν ∧ lpNorm a 2 ν ≤ cap ∧ ∀ x, conjugatingWeight aw R x*‖a x‖ ≤ cap := by
  intro ν a cap
  obtain ⟨ζ,H,K,A,_,rates,jetSmooth,ids,oneH,oneK,pa,price,jets⟩ :=
    state.closed_time_representatives hT smooth
  obtain ⟨Hv,Kv,Av,hHv,hKv,_,pricev,vWords⟩ := state.velocity_spatial_jets smooth
  let D₀ := iteratedFDeriv ℝ 0 (ζ 1 t)
  let D₁ := iteratedFDeriv ℝ 1 (f.v t)
  let L := WithLp.sndL 2 ℝ ℝ Space
  have pt (x : Space) : derivWithin (fun s => f.v s x) (Icc 0 T) (t:ℝ) = L (ζ 1 t x) := by
    have h := L.hasFDerivAt.comp_hasDerivAt (t:ℝ) (rates 0 (t:ℝ) x)
    exact (h.hasDerivWithinAt.congr_of_mem (fun s hs' =>
      (congrArg L (ids ⟨s,hs'⟩ x).1).symm) t.property).derivWithin (uniqueDiffOn_Icc hT t t.property)
  have timeSmooth : ContDiff ℝ ∞ (ζ 1 t) := (jetSmooth 1).comp_contDiff
    (contDiff_const.prodMk contDiff_id) (fun x : Space => ⟨t.property,mem_univ x⟩)
  have vSmooth : ContDiff ℝ ∞ (f.v t) := smooth.fst.comp_contDiff
    (contDiff_const.prodMk contDiff_id) (fun x : Space => ⟨t.property,mem_univ x⟩)
  have continuousA : Continuous a := by
    have eq : a = fun x => L (ζ 1 t x)+fderiv ℝ (f.v t) x (f.v t x) :=
      funext fun x => congrArg (·+fderiv ℝ (f.v t) x (f.v t x)) (pt x)
    rw [eq]
    exact (L.continuous.comp timeSmooth.continuous).add
      ((vSmooth.continuous_fderiv (by simp)).clm_apply vSmooth.continuous)
  have major (x : Space) : ‖a x‖ ≤ ‖D₀ x‖+speed*‖D₁ x‖ := by
    change ‖derivWithin (fun s => f.v s x) (Icc 0 T) (t:ℝ) + _‖ ≤ _
    rw [pt]
    apply (norm_add_le _ _).trans (add_le_add ?_ ?_)
    · rw [show D₀ = iteratedFDeriv ℝ 0 (ζ 1 t) from rfl,norm_iteratedFDeriv_zero]
      exact WithLp.norm_snd_le (p := 2) (α := ℝ) (β := Space) (ζ 1 t x)
    · simp only [D₁,norm_iteratedFDeriv_one]
      rw [mul_comm speed]
      exact ((fderiv ℝ (f.v t) x).le_opNorm _).trans
        (mul_le_mul_of_nonneg_left (bound t x) (norm_nonneg _))
  have hH : H ≤ Real.exp B := calc
    _ = Real.exp (Real.log H) := (Real.exp_log (zero_lt_one.trans_le oneH)).symm
    _ ≤ _ := Real.exp_le_exp.mpr (by linarith [Real.log_nonneg oneK])
  have hHK : Hv*Kv*Real.exp Av ≤ Real.exp B := by
    have ph := zero_lt_one.trans_le hHv
    have pk := zero_lt_one.trans_le hKv
    have hc : Real.log (Hv*Kv*Real.exp Av) ≤ B := by
      simpa only [Real.log_mul (mul_pos ph pk).ne' (Real.exp_pos _).ne',Real.log_mul ph.ne' pk.ne',
        Real.log_exp] using pricev
    simpa only [Real.exp_log (mul_pos (mul_pos ph pk) (Real.exp_pos Av))] using Real.exp_le_exp.mpr hc
  have h₀ : MemLp D₀ 2 ν ∧ lpNorm D₀ 2 ν ≤ H ∧ ∀ x, conjugatingWeight aw R x*‖D₀ x‖ ≤ H := by
    simpa [D₀,ν] using jets 1 0 t
  have h₁ : MemLp D₁ 2 ν ∧ lpNorm D₁ 2 ν ≤ Hv*Kv*Real.exp Av ∧
      ∀ x, conjugatingWeight aw R x*‖D₁ x‖ ≤ Hv*Kv*Real.exp Av := by
    simpa [D₁,ν] using vWords 1 t
  let F := (fun x => ‖D₀ x‖) + speed • (fun x => ‖D₁ x‖)
  have memF : MemLp F 2 ν := h₀.1.norm.add (h₁.1.norm.const_smul speed)
  have mp (x : Space) : ‖a x‖ ≤ F x := major x
  have size : H+speed*(Hv*Kv*Real.exp Av) ≤ cap := by
    simpa only [cap,add_mul,one_mul] using add_le_add hH (mul_le_mul_of_nonneg_left hHK hs)
  refine ⟨memF.mono' continuousA.aestronglyMeasurable (Eventually.of_forall mp),?_,?_⟩
  · apply (lpNorm_mono_real memF mp).trans
    apply (lpNorm_add_le h₀.1.norm (by norm_num : (1:ℝ≥0∞) ≤ 2)).trans
    rw [lpNorm_const_smul,coe_nnnorm,Real.norm_of_nonneg hs,lpNorm_norm h₀.1.1,lpNorm_norm h₁.1.1]
    exact (add_le_add h₀.2.1 (mul_le_mul_of_nonneg_left h₁.2.1 hs)).trans size
  · intro x
    calc
      _ ≤ conjugatingWeight aw R x*(‖D₀ x‖+speed*‖D₁ x‖) :=
        mul_le_mul_of_nonneg_left (major x) (conjugatingWeight_pos aw R x).le
      _ = conjugatingWeight aw R x*‖D₀ x‖+speed*(conjugatingWeight aw R x*‖D₁ x‖) := by ring
      _ ≤ _ := (add_le_add (h₀.2.2 x) (mul_le_mul_of_nonneg_left (h₁.2.2 x) hs)).trans size

end ChaplyginBlowup.Seed
