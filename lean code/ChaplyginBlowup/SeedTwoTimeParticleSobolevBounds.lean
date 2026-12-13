import ChaplyginBlowup.SeedParticleJacobianFromNewtonBudget
import ChaplyginBlowup.SeedContinuousBoundedVelocityWords
import ChaplyginBlowup.SeedWeightedVelocitySpatialJets
import ChaplyginBlowup.SeedVelocityIntegralAtGrade
import ChaplyginBlowup.ClosedSlabCompleteFlowTameBound
import ChaplyginBlowup.ClosedFlowZeroDisplacementBound
import ChaplyginBlowup.ClosedPhysicalParticleFlowPaths

/-! The flow and inverse use the two time directions of the same evolution.
The high-order estimate keeps the transport integral of the actual
velocity; its constants use the distortion of the corrected graph. -/
noncomputable section
open Set Filter MeasureTheory Finset ContinuousLinearMap
open scoped ContDiff ENNReal
namespace ChaplyginBlowup.Seed
open Acoustic TimeSobolev EulerContinuousTimeIntegral

set_option maxRecDepth 6500 in
set_option maxHeartbeats 22000000 in
theorem seed_particle_displacements_on_closed_history {T aw R B logBound speed : ℝ} {f : Flow}
    (ht : 0 < T) (ha : 0 ≤ aw) (hr : 0 < R) (sp : 0 ≤ speed)
    (state : WeightedSeedStateClass f T aw R B)
    (smooth : ContDiffOn ℝ ∞ (fun z : SpaceTime => (f.v z.1 z.2,(f.ρ z.1 z.2)⁻¹))
      (Icc 0 T ×ˢ (univ : Set Space)))
    (cap : ∀ (t : Icc (0:ℝ) T) x, ‖f.v t x‖ ≤ speed)
    (budget : HasSeedFlowDistortion f T logBound) :
    let I := Icc (0:ℝ) T
    let ν := densityMeasure fun x => (conjugatingWeight aw R x)^2
    ∃ (Φ : ℝ → Space ≃ₜ Space) (K L H Kv A : ℝ),
      let X (z : SpaceTime) := Φ z.1 z.2
      let Y (s t : I) (x : Space) := Φ t ((Φ s).symm x)
      let J := ((1+speed*T/R)^(2*aw)*(6*K^6))^(1/2:ℝ)
      (∀ x, Φ 0 x = x) ∧
      (∀ (t : I) x, HasDerivWithinAt (fun u => Φ u x) (f.v t (Φ t x)) I (t:ℝ)) ∧
      (∀ Ψ : ℝ → Space ≃ₜ Space, (∀ x, Ψ 0 x = x) →
        (∀ (t : I) x, HasDerivWithinAt (fun u => Ψ u x) (f.v t (Ψ t x)) I (t:ℝ)) → EqOn Ψ Φ I) ∧
      1 ≤ K ∧ Real.log K ≤ logBound ∧ 1 ≤ L ∧ Real.log L ≤ B ∧
      1 ≤ H ∧ 1 ≤ Kv ∧ 0 ≤ A ∧ Real.log H+Real.log Kv+A ≤ B ∧
      (∀ z ∈ I ×ˢ (univ : Set Space), ‖velocityJacobian X z‖ ≤ K ∧ ‖inverseFlowJacobian X z‖ ≤ K) ∧
      (∀ s t : I, MemLp (fun x => Y s t x-x) 2 ν ∧
        lpNorm (fun x => Y s t x-x) 2 ν ≤ |(t:ℝ)-(s:ℝ)| * (J*H)) ∧
      ∀ r : ℕ, 2 ≤ r →
        let m := r-1
        let C₀ := (max 1 ‖spatialMatrixAction‖*(3:ℝ)^m)*max 1 ‖spatialOperatorEntries‖
        let E := (1+T)*L*C₀^(r+1)*(2*(m:ℝ)+|aw|/R)^((m:ℝ)^2/2)
        let N := Fintype.card (Σ j : Fin r, {c : OrderedFinpartition (j.val+1) // 2 ≤ c.length})
        let D (u : ℝ) := ∑ j : Fin r, lpNorm (iteratedFDeriv ℝ (j.val+1) (f.v u)) 2 ν
        IntegrableOn D I ∧ ∀ (j : Fin r) (s t : I),
          let Z := iteratedFDeriv ℝ (j.val+1) (fun x => Y s t x-x)
          MemLp Z 2 ν ∧ lpNorm Z 2 ν ≤ (2*((N:ℝ)+1)*E)^r*J*(1+K^2)^(2*r)*
            (T*((r:ℝ)*(H*DerivativeWeight.weight r A Kv))) := by
  intro I ν
  obtain ⟨Φ,sx,sy,start,ode,units,_,unique⟩ := exists_smooth_particles_on_corrected_state ht ha sp state smooth.fst cap
  have words := WeightedSeedStateClass.continuous_bounded_velocity_words ht ha state smooth
  obtain ⟨K,K₁,logK,jac,_⟩ := seed_jacobians_of_same_newton_velocity ha state smooth.fst budget Φ sx sy start ode
  obtain ⟨L,L₁,logL,gradientBound⟩ := state.velocity_jacobian ha
  obtain ⟨H,Kv,A,oneH,oneKv,signA,price,vel⟩ := state.velocity_spatial_jets smooth
  let X (z : SpaceTime) := Φ z.1 z.2
  let V (s : I) (x : Space) := (Φ s).symm x
  let v := Function.uncurry f.v
  have hvs (t : I) : ContDiff ℝ ∞ (f.v t) := smooth.fst.comp_contDiff
    (contDiff_const.prodMk contDiff_id) (fun x : Space => ⟨t.property,mem_univ x⟩)
  have hvInv (t : I) : ContDiff ℝ ∞ (V t) :=
    contDiffOn_univ.mp (sy.comp (contDiff_const.prodMk contDiff_id).contDiffOn (fun _ _ => ⟨t.property,mem_univ _⟩))
  obtain ⟨field,path,pathSmooth,equation,read,integralEq⟩ :=
    exists_particle_paths_of_closed_flow (v := v) (X := X) ht.le (zero_le_one.trans L₁)
      (fun t h => ode ⟨t,h⟩) start hvs words gradientBound
  have reg := closedSlabFlowRegularity_of_particlePaths ht field pathSmooth read equation integralEq units
  have forward (z : SpaceTime) (hz : z ∈ I ×ˢ (univ : Set Space)) := (jac ⟨z.1,hz.1⟩ z.2).1
  have inverse (z : SpaceTime) (hz : z ∈ I ×ˢ (univ : Set Space)) := (jac ⟨z.1,hz.1⟩ z.2).2
  have xy (s : I) (x : Space) : X (s,V s x)=x := (Φ s).apply_symm_apply x
  have yx (s : I) (x : Space) : V s (X (s,x))=x := (Φ s).symm_apply_apply x
  let M (i : ℕ) := H*Kv^i*((i.factorial:ℝ)^2)*Real.exp (A*(i:ℝ)^16)
  have non (i : ℕ) : 0 ≤ M i := by
    dsimp only [M]
    have ph := zero_le_one.trans oneH
    have pk := zero_le_one.trans oneKv
    positivity
  have lowest (t : I) : MemLp (f.v t) 2 ν ∧ lpNorm (f.v t) 2 ν ≤ H := by
    obtain ⟨mem,bound,_⟩ := vel 0 t
    have eq (x : Space) : ‖f.v t x‖ = ‖iteratedFDeriv ℝ 0 (f.v t) x‖ := norm_iteratedFDeriv_zero.symm
    have mf := mem.of_le (hvs t).continuous.aestronglyMeasurable (Eventually.of_forall (fun x => (eq x).le))
    refine ⟨mf,?_⟩
    have l := (lpNorm_mono_real mem.norm (fun x => (eq x).le)).trans_eq (lpNorm_norm mem.1 2)
    exact l.trans (by simpa using bound)
  refine ⟨Φ,K,L,H,Kv,A,start,ode,unique,K₁,logK,L₁,logL,oneH,oneKv,signA,price,
    fun z hz => jac ⟨z.1,hz.1⟩ z.2,?_,?_⟩
  · exact completeFlow_zeroDisplacement_weightedBound_of_closedPath ht reg field pathSmooth equation read integralEq
      K₁ forward inverse V hvInv xy yx ha hr sp (zero_le_one.trans oneH) cap lowest
  · intro r hr'
    have disp := completeFlow_weightedDisplacement_of_closedPath ht reg field pathSmooth equation read integralEq
      K₁ forward inverse V hvInv xy yx ha hr L₁ sp cap gradientBound hr' M non
      (fun i _ t => ⟨(vel i t).1,(vel i t).2.1⟩)
    let F (i : ℕ) (u : ℝ) := lpNorm (iteratedFDeriv ℝ i (f.v u)) 2 ν
    letI : SigmaFinite ν := by dsimp only [ν,densityMeasure]; infer_instance
    letI : IsFiniteMeasure ((volume : Measure ℝ).restrict I) :=
      isFiniteMeasure_restrict.mpr isCompact_Icc.measure_ne_top
    have integ (i : ℕ) (_hi : i ≤ r) : IntegrableOn (F i) I :=
      integrable_lpNorm_slice (memLp_of_uniform_spatial_slices_on_slab ν
        (continuousOn_spatialJets_of_timeField ht.le field equation i)
        (fun t => ⟨(vel i t).1,(vel i t).2.1⟩))
    obtain ⟨mD,pay⟩ := velocity_word_sum_integral_at_grade r ht.le (zero_le_one.trans oneH) oneKv signA F integ
      (fun i _ t ht' => by simpa only [F,DerivativeWeight.weight,mul_assoc] using (vel i ⟨t,ht'⟩).2.1)
    refine ⟨mD,fun j s t => ⟨(disp j s t).1,(disp j s t).2.trans ?_⟩⟩
    exact mul_le_mul_of_nonneg_left pay (by
      have positiveK := zero_le_one.trans K₁
      have positiveL := zero_le_one.trans L₁
      have positiveT := ht.le
      have positiveR := hr.le
      positivity)

end ChaplyginBlowup.Seed
