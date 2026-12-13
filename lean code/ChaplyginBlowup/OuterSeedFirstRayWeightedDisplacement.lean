import ChaplyginBlowup.OuterSeedFirstRayPhysicalFlow
import ChaplyginBlowup.ClosedSlabCompleteFlowTameBound
import ChaplyginBlowup.SeedContinuousBoundedVelocityWords
import ChaplyginBlowup.DerivativeWeight

/-! Use the chosen exact seed state for weighted estimates of the actual
forward and backward flows on the first packet's closed physical window. -/

noncomputable section

open Set Finset MeasureTheory ContinuousLinearMap
open scoped ContDiff ENNReal

namespace ChaplyginBlowup.Seed

open Acoustic TimeSobolev EulerContinuousTimeIntegral DerivativeWeight

/-- The counted weighted displacement cost evaluated on the parent
velocity's spatial derivative class at order `r`. -/
def parentWeightedDisplacementCost (T K aw R H rv A : ℝ) (r : ℕ) : ℝ :=
  let L := max 1 (H*weight 1 A rv)
  let C := (1+H*T/R)^(2*aw)*(6*K^6)
  let m := r-1
  let C₀ := (max 1 ‖spatialMatrixAction‖*(3:ℝ)^m)*max 1 ‖spatialOperatorEntries‖
  let C₁ := 2*(m:ℝ)+|aw|/R
  let E := (1+T)*L*C₀^(r+1)*C₁^((m:ℝ)^2/2)
  let N := Fintype.card (Σ j : Fin r, {c : OrderedFinpartition (j.val+1) // 2 ≤ c.length})
  (2*((N:ℝ)+1)*E)^r*C^(1/2:ℝ)*(1+K^2)^(2*r)*(T*(r:ℝ)*(H*weight r A rv))

private theorem spatial_weight_le_of_order_le {n m : ℕ} (hn : n ≤ m) {A r : ℝ}
    (hA : 0 ≤ A) (hr : 1 ≤ r) : weight n A r ≤ weight m A r := by
  have hPow : r^n ≤ r^m := pow_le_pow_right₀ hr hn
  have hFac : (n.factorial:ℝ) ≤ m.factorial := by exact_mod_cast Nat.factorial_le hn
  have hExp : Real.exp (A*(n:ℝ)^16) ≤ Real.exp (A*(m:ℝ)^16) :=
    Real.exp_le_exp.mpr (mul_le_mul_of_nonneg_left
      (pow_le_pow_left₀ (Nat.cast_nonneg _) (Nat.cast_le.mpr hn) _) hA)
  unfold weight
  exact mul_le_mul (mul_le_mul hPow (pow_le_pow_left₀ (Nat.cast_nonneg _) hFac 2)
    (sq_nonneg _) (pow_nonneg (zero_le_one.trans hr) _)) hExp (Real.exp_nonneg _) (by positivity)

set_option synthInstance.maxHeartbeats 550000 in
set_option maxRecDepth 7500 in
set_option maxHeartbeats 19000000 in
/-- The all-order weighted displacement estimate applies to the very
same particle maps as the first ray. Choosing either endpoint time zero
reads off the original forward or physical inverse displacement. -/
theorem FirstOuterRayPhysicalFlow.weighted_displacement_of_seed_state
    {μ S ℓ K aw R budget : ℝ} {f : Flow}
    (ray : FirstOuterRayPhysicalFlow μ S ℓ K (fun z => f.v z.1 z.2))
    (hK : 1 ≤ K) (haw : 0 ≤ aw) (hR : 0 < R) :
    let T := S/μ
    let I := Icc (0:ℝ) T
    let Ω := I ×ˢ (univ : Set Space)
    let ν := densityMeasure fun x => (conjugatingWeight aw R x)^2
    WeightedSeedStateClass f T aw R budget →
    ContDiffOn ℝ ∞ (fun z : SpaceTime => (f.v z.1 z.2,(f.ρ z.1 z.2)⁻¹)) Ω →
    ∃ H rv A : ℝ, 1 ≤ H ∧ 1 ≤ rv ∧ 0 ≤ A ∧ Real.log H+Real.log rv+A ≤ budget ∧
      ∀ (r : ℕ), 2 ≤ r →
        ∀ (j : Fin r) (s t : I),
          let Z := iteratedFDeriv ℝ (j.val+1) (fun x => ray.maps t ((ray.maps s).symm x)-x)
          MemLp Z 2 ν ∧ lpNorm Z 2 ν ≤ parentWeightedDisplacementCost T K aw R H rv A r := by
  classical
  intro T I Ω ν state sm
  let v (z : SpaceTime) := f.v z.1 z.2
  let X (z : SpaceTime) := ray.maps z.1 z.2
  let Y (t : I) : Space → Space := (ray.maps t).symm
  have hT : 0 < T := ray.time_pos
  obtain ⟨H,rv,A,hH,hrv,hA,hCost,hV⟩ := state.physical_velocity_time_jets hT sm
  refine ⟨H,rv,A,hH,hrv,hA,hCost,?_⟩
  intro r hr
  let L := max 1 (H*weight 1 A rv)
  let C := (1+H*T/R)^(2*aw)*(6*K^6)
  let J := C^(1/2:ℝ)
  let Q := 1+K^2
  let m := r-1
  let C₀ := (max 1 ‖spatialMatrixAction‖*(3:ℝ)^m)*max 1 ‖spatialOperatorEntries‖
  let C₁ := 2*(m:ℝ)+|aw|/R
  let E := (1+T)*L*C₀^(r+1)*C₁^((m:ℝ)^2/2)
  let N := Fintype.card (Σ j : Fin r, {c : OrderedFinpartition (j.val+1) // 2 ≤ c.length})
  let M (j : ℕ) := H*weight j A rv
  have hM (j : ℕ) : 0 ≤ M j := by dsimp only [M,weight]; positivity
  have hMmono {j k : ℕ} (hj : j ≤ k) : M j ≤ M k :=
    mul_le_mul_of_nonneg_left (spatial_weight_le_of_order_le hj hA hrv) (zero_le_one.trans hH)
  have hVelo (j : ℕ) (t : I) :
      let Z := iteratedFDeriv ℝ j (fun x => v (t,x))
      MemLp Z 2 ν ∧ lpNorm Z 2 ν ≤ M j ∧
        ∀ x, conjugatingWeight aw R x*‖Z x‖ ≤ M j := by
    simpa only [Fin.val_zero,iteratedDerivWithin_zero,M,weight,v,ν,mul_assoc] using hV 0 j t
  have hw (x : Space) : 1 ≤ conjugatingWeight aw R x := by
    unfold conjugatingWeight
    exact Real.one_le_rpow (le_add_of_nonneg_right (by positivity)) (by positivity)
  have hPoint (j : ℕ) (t : I) (x : Space) :
      ‖iteratedFDeriv ℝ j (fun y => v (t,y)) x‖ ≤ M j :=
    (le_mul_of_one_le_left (norm_nonneg _) (hw x)).trans ((hVelo j t).2.2 x)
  have hSpeed (t : I) (x : Space) : ‖v (t,x)‖ ≤ H := by
    simpa only [norm_iteratedFDeriv_zero,M,weight,pow_zero,mul_one,Nat.factorial_zero,Nat.cast_one,
      Nat.cast_zero,zero_pow (by decide : (16:ℕ) ≠ 0),mul_zero,Real.exp_zero,one_pow] using hPoint 0 t x
  have hL : 1 ≤ L := le_max_left _ _
  have hGrad (t : I) (x : Space) : ‖velocityJacobian v (t,x)‖ ≤ L := by
    have h := (hPoint 1 t x).trans (le_max_right 1 (M 1))
    change ‖fderiv ℝ (fun y => v (t,y)) x‖ ≤ max 1 (M 1)
    simpa only [norm_iteratedFDeriv_one] using h
  have hv (t : I) : ContDiff ℝ ∞ (fun x => v (t,x)) :=
    sm.fst.comp_contDiff (contDiff_const.prodMk contDiff_id) (fun x => ⟨t.property,mem_univ x⟩)
  obtain ⟨Afield,path,hPath,hField,hPathRead,hPathEq⟩ := exists_particle_paths_of_closed_flow
    (X := X) (v := v) hT.le (zero_le_one.trans hL)
    (fun t ht x => ray.regular.path_rate ⟨t,ht⟩ x) ray.initial hv
    (state.continuous_bounded_velocity_words hT haw sm) hGrad
  have hYS (t : I) : ContDiff ℝ ∞ (Y t) := ray.smooth_inverse.comp_contDiff
    (contDiff_const.prodMk contDiff_id) (fun x => ⟨t.property,mem_univ x⟩)
  have hXY (t : I) (x : Space) : X (t,Y t x) = x := (ray.maps t).apply_symm_apply x
  have hYX (t : I) (x : Space) : Y t (X (t,x)) = x := (ray.maps t).symm_apply_apply x
  have hDX (z : SpaceTime) (hz : z ∈ Ω) : ‖velocityJacobian X z‖ ≤ K :=
    (ray.distortion ⟨z.1,hz.1⟩ z.2).1
  have hIX (z : SpaceTime) (hz : z ∈ Ω) : ‖inverseFlowJacobian X z‖ ≤ K :=
    (ray.distortion ⟨z.1,hz.1⟩ z.2).2
  let D (u : ℝ) := ∑ l : Fin r, lpNorm (iteratedFDeriv ℝ (l.val+1) (fun x => v (u,x))) 2 ν
  let _ : IsFiniteMeasure ((volume : Measure ℝ).restrict I) := isFiniteMeasure_restrict.mpr isCompact_Icc.measure_ne_top
  have hInt : IntegrableOn D I := integrable_finsetSum (Finset.univ : Finset (Fin r)) (fun l _ =>
    integrable_lpNorm_slice (memLp_of_uniform_spatial_slices_on_slab ν
      (continuousOn_spatialJets_of_timeField hT.le Afield hField (l.val+1))
      (fun t => ⟨(hVelo (l.val+1) t).1,(hVelo (l.val+1) t).2.1⟩)))
  have hIntegral : (∫ u in I, D u) ≤ T*(r:ℝ)*M r := by
    calc
      _ ≤ ∫ _ in I, (r:ℝ)*M r := setIntegral_mono_on hInt
        (integrableOn_const isCompact_Icc.measure_ne_top) measurableSet_Icc (fun t ht => by
          calc
            _ ≤ ∑ _l : Fin r, M r := Finset.sum_le_sum (fun l _ =>
              ((hVelo (l.val+1) ⟨t,ht⟩).2.1).trans (hMmono (Nat.succ_le_of_lt l.isLt)))
            _ = _ := by simp)
      _ = _ := by
        rw [setIntegral_const,smul_eq_mul,Measure.real_def,Real.volume_Icc,
          ENNReal.toReal_ofReal (sub_nonneg.mpr hT.le),sub_zero,mul_assoc]
  have hBound := completeFlow_weightedDisplacement_of_closedPath hT ray.regular
    Afield hPath hField hPathRead hPathEq hK hDX hIX Y hYS hXY hYX
    haw hR hL (zero_le_one.trans hH) hSpeed hGrad hr M hM
    (fun j _ t => ⟨(hVelo j t).1,(hVelo j t).2.1⟩)
  intro j s t
  obtain ⟨hMem,hNorm⟩ := hBound j s t
  let factor := (2*((N:ℝ)+1)*E)^r*J*Q^(2*r)
  have hFactor : 0 ≤ factor := by dsimp only [factor,E,C₀,C₁,J,C,Q,L]; positivity
  exact ⟨hMem,hNorm.trans (mul_le_mul_of_nonneg_left hIntegral hFactor)⟩

end ChaplyginBlowup.Seed
