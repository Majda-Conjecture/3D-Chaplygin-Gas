import ChaplyginBlowup.FixedProjectionContinuousJets
import ChaplyginBlowup.TimeSubspaceProjection
import ChaplyginBlowup.TimeBackwardIntegral

/-! Recover the continuous representative of the original kinetic
trajectory. The two-endpoint constraint leaves a single constant in the
projected momentum. The time-dependent solution uses the fixed-space
coercivity comparison from TorusEuler/ProjectedHilbertInverse.lean, at
revision fd3a1588967810b9abe42a1dcf46ee662d6434e2. -/

noncomputable section

open Set Filter MeasureTheory ContinuousLinearMap
open scoped Interval RealInnerProductSpace

namespace ChaplyginBlowup.Acoustic

open TimeSobolev Variational

set_option maxHeartbeats 4200000 in
/-- The time-backward integral has this continuous representative. -/
theorem traceToLp_sub_primitiveTrace {T : ℝ} (hT : 0 ≤ T) (f : TimeL2 T SpatialL2) :
    traceToLp hT (ContinuousMap.const _ (totalTimeIntegral hT f)-primitiveTrace hT f) =
      timeBackwardIntegral hT f := by
  let c := totalTimeIntegral hT f
  let R : Trace T SpatialL2 := ContinuousMap.const _ c
  have hConst : traceToLp hT R = timeConstant T c := by
    apply Lp.ext
    filter_upwards [traceToLp_ae hT R,timeConstant_ae c] with t ht hc
    exact ht.trans hc.symm
  change traceToLp hT (R-primitiveTrace hT f) =
    timeConstant T c-traceToLp hT (primitiveTrace hT f)
  exact ((traceToLp hT).map_sub R (primitiveTrace hT f)).trans
    (congrArg (fun u : TimeL2 T SpatialL2 => u-traceToLp hT (primitiveTrace hT f)) hConst)

set_option maxHeartbeats 6800000 in
/-- The actual backward primitive maps time L² to the continuous trace
with a square-root interval factor. -/
theorem norm_backwardIntegral_trace_le {T : ℝ} (hT : 0 ≤ T) (f : TimeL2 T SpatialL2) :
    ‖ContinuousMap.const _ (totalTimeIntegral hT f)-primitiveTrace hT f‖ ≤ Real.sqrt T*‖f‖ := by
  let R : Trace T SpatialL2 := ContinuousMap.const _ (totalTimeIntegral hT f)-primitiveTrace hT f
  apply (ContinuousMap.norm_le R (by positivity)).mpr
  intro t
  have : IsFiniteMeasure (timeMeasure T) := ⟨by simp [timeMeasure,Real.volume_Ioc]⟩
  have hf : Integrable (f : ℝ → SpatialL2) (timeMeasure T) :=
    memLp_one_iff_integrable.mp ((Lp.memLp f).mono_exponent (by norm_num))
  have hf' : IntegrableOn (f : ℝ → SpatialL2) (Ioc 0 T) volume := hf
  have h₀ := (intervalIntegrable_iff_integrableOn_Ioc_of_le t.property.1).mpr
    (hf'.mono_set (Ioc_subset_Ioc le_rfl t.property.2))
  have h₁ := (intervalIntegrable_iff_integrableOn_Ioc_of_le t.property.2).mpr
    (hf'.mono_set (Ioc_subset_Ioc t.property.1 le_rfl))
  change ‖totalTimeIntegral hT f-primitiveTrace hT f t‖ ≤ _
  rw [totalTimeIntegral_apply,primitiveTrace_apply,← intervalIntegral.integral_add_adjacent_intervals h₀ h₁,
    add_sub_cancel_left]
  exact (norm_intervalIntegral_le t.property.1 t.property.2 le_rfl f).trans
    (mul_le_mul_of_nonneg_right (Real.sqrt_le_sqrt (sub_le_self _ t.property.1)) (norm_nonneg f))

set_option maxHeartbeats 4200000 in
/-- The solenoidal component left over by the zero-mean projection is
constant in time, with its value fixed by the original momentum. -/
theorem pointwiseProjection_eq_timeConstant_of_meanZero {T : ℝ} (hT : 0 < T)
    (v : TimeL2 T SpatialL2)
    (hv : (meanZeroTimeSubspace hT.le PiolaSolenoidal).starProjection v = 0) :
    pointwiseTimeProjection PiolaSolenoidal T v =
      timeConstant T (T⁻¹ • totalTimeIntegral hT.le (pointwiseTimeProjection PiolaSolenoidal T v)) := by
  let q := pointwiseTimeProjection PiolaSolenoidal T v
  have h := congrArg (fun M : TimeL2 T SpatialL2 →L[ℝ] TimeL2 T SpatialL2 => M v)
    (meanZeroTimeSubspace_projection hT PiolaSolenoidal)
  have hz : timeMeanZeroProjection hT.le q = 0 := h.symm.trans hv
  change q-timeConstant T (T⁻¹ • totalTimeIntegral hT.le q) = 0 at hz
  exact sub_eq_zero.mp hz

set_option maxHeartbeats 8500000 in
/-- Solve the projected kinetic equation at each time, then identify
the continuous trajectory with the given solution in the original L². -/
theorem exists_piolaKineticTimeTrace {T κ : ℝ} (hT : 0 < T) (hκ : 0 < κ)
    (A : ℝ → SpatialL2 →L[ℝ] SpatialL2) (hA : ContinuousOn A (Icc 0 T))
    (hCo : ∀ t ∈ Icc 0 T, ∀ v ∈ PiolaSolenoidal, κ*‖v‖^2 ≤ ⟪A t v,v⟫)
    {y z : TimeL2 T SpatialL2} (hy : y ∈ meanZeroTimeSubspace hT.le PiolaSolenoidal)
    (hz : (z : ℝ → SpatialL2) =ᵐ[timeMeasure T] fun t => A t (y t))
    (F : Trace T SpatialL2)
    (he : (meanZeroTimeSubspace hT.le PiolaSolenoidal).starProjection z =
      (meanZeroTimeSubspace hT.le PiolaSolenoidal).starProjection (traceToLp hT.le F)) :
    ∃ Y : Trace T SpatialL2, traceToLp hT.le Y = y ∧ (∀ t, Y t ∈ PiolaSolenoidal) ∧
      (κ*‖Y‖ ≤ ‖F‖ + (T⁻¹*Real.sqrt T)*‖z-traceToLp hT.le F‖) ∧
      ∀ t, κ*‖Y t‖ ≤ ‖F t‖ + (T⁻¹*Real.sqrt T)*‖z-traceToLp hT.le F‖ := by
  let P := PiolaSolenoidal
  let Q := pointwiseTimeProjection P T
  let W := meanZeroTimeSubspace hT.le P
  let R := traceToLp hT.le F
  let c := T⁻¹ • totalTimeIntegral hT.le (Q (z-R))
  have h0 : W.starProjection (z-R) = 0 := by
    rw [map_sub,he,sub_self]
  have hc : Q (z-R) = timeConstant T c :=
    pointwiseProjection_eq_timeConstant_of_meanZero hT (z-R) h0
  have hP (x : TimeL2 T SpatialL2) :
      (Q x : ℝ → SpatialL2) =ᵐ[timeMeasure T] fun t => P.starProjection (x t) :=
    P.starProjection.coeFn_compLpL (μ := timeMeasure T) x
  have hDiff : (Q (z-R) : ℝ → SpatialL2) =ᵐ[timeMeasure T] fun _ => c :=
    hc ▸ timeConstant_ae c
  have hcP : c ∈ P := by
    have hcp := (hP (z-R)).symm.trans hDiff
    have hne : timeMeasure T ≠ 0 := by
      intro h
      have hp : (timeMeasure T) univ = ENNReal.ofReal T := by simp [timeMeasure, Real.volume_Ioc]
      rw [h] at hp
      simp only [Measure.coe_zero,Pi.zero_apply] at hp
      exact (ENNReal.ofReal_pos.mpr hT).ne' hp.symm
    let : (ae (timeMeasure T)).NeBot := ae_neBot.mpr hne
    obtain ⟨t,ht⟩ := hcp.exists
    have hct : P.starProjection ((z-R) t) = c := ht
    rw [← hct]
    exact P.starProjection_apply_mem ((z-R) t)
  let I := Icc (0:ℝ) T
  let source (t : I) := F t+c
  have hs : Continuous source := F.continuous.add continuous_const
  have hY (t : I) := exists_fixedProjection_solution P (A t) hκ (hCo t t.property) (source t)
  choose Y hEq hNorm hUnique using hY
  have hYCont : Continuous (fun t : I => (Y t : SpatialL2)) := by
    have h2 := fixedProjection_spatialJets_continuous (K := Space) 0 P
      (fun (t : I) (_ : List Space) => A t) (fun t _ => source t)
      (fun t _ => (Y t : SpatialL2))
      (fun _ _ => hA.domRestrict) (fun _ _ => hs) hκ (fun t => hCo t t.property)
      (fun t l hl => by
        have hnil : l = [] := List.length_eq_zero_iff.mp (Nat.le_zero.mp hl)
        subst l
        simp only [spatialWeakCommutator_nil,sub_zero]
        exact ⟨(Y t).property,hEq t⟩)
    exact h2 [] (by simp)
  let Z : Trace T SpatialL2 := ⟨fun t => Y t, hYCont⟩
  have hcNorm : ‖c‖ ≤ (T⁻¹*Real.sqrt T)*‖z-R‖ := by
    let x := Q (z-R)
    have hI : ‖totalTimeIntegral hT.le x‖ ≤ Real.sqrt T*‖x‖ := by
      rw [totalTimeIntegral_apply]
      simpa only [sub_zero] using norm_intervalIntegral_le le_rfl hT.le le_rfl x
    have hPnorm : ‖x‖ ≤ ‖z-R‖ := by
      change ‖pointwiseTimeProjection P T (z-R)‖ ≤ _
      rw [pointwiseTimeProjection_eq_starProjection]
      exact (timeSubspace P T).norm_starProjection_apply_le _
    change ‖T⁻¹ • totalTimeIntegral hT.le x‖ ≤ _
    rw [norm_smul,Real.norm_of_nonneg (inv_nonneg.mpr hT.le)]
    rw [mul_assoc]
    exact mul_le_mul_of_nonneg_left (hI.trans
      (mul_le_mul_of_nonneg_left hPnorm (Real.sqrt_nonneg T))) (inv_nonneg.mpr hT.le)
  have hPoint (t : I) : κ*‖Z t‖ ≤ ‖F t‖+(T⁻¹*Real.sqrt T)*‖z-R‖ :=
    (hNorm t).trans ((P.norm_starProjection_apply_le _).trans
      ((norm_add_le (F t) c).trans (add_le_add le_rfl hcNorm)))
  have hZbound : κ*‖Z‖ ≤ ‖F‖+(T⁻¹*Real.sqrt T)*‖z-R‖ := by
    have hDiv : ‖Z‖ ≤ (‖F‖+(T⁻¹*Real.sqrt T)*‖z-R‖)/κ := by
      apply (ContinuousMap.norm_le Z (by positivity)).mpr
      intro t
      apply (le_div_iff₀ hκ).2
      rw [mul_comm]
      exact (hPoint t).trans (add_le_add (F.norm_coe_le_norm t) le_rfl)
    rw [mul_comm]
    exact (le_div_iff₀ hκ).mp hDiv
  refine ⟨Z,?_,fun t => (Y t).property,hZbound,hPoint⟩
  apply Lp.ext
  filter_upwards [traceToLp_ae hT.le Z, traceToLp_ae hT.le F, hz,
    (mem_timeSubspace_iff P y).mp hy.2,hDiff,hP (z-R),Lp.coeFn_sub z R,
    ae_restrict_mem measurableSet_Ioc] with t hZ hF hAz hyP hC hPr hSub ht
  let s : I := ⟨t,Ioc_subset_Icc_self ht⟩
  have hEndpoint : projIcc 0 T hT.le t = s := projIcc_of_mem hT.le s.property
  have hx : P.starProjection (A t (y t)) = P.starProjection (source s) := by
    have hProj := hPr.symm.trans hC
    change P.starProjection ((z-R) t) = c at hProj
    change (z-R) t = z t-R t at hSub
    change R t = F (projIcc 0 T hT.le t) at hF
    rw [hSub,hAz,hF,hEndpoint,map_sub] at hProj
    change P.starProjection (A t (y t)) = P.starProjection (F s+c)
    rw [map_add,Submodule.starProjection_eq_self_iff.mpr hcP]
    calc
      _ = (P.starProjection (A t (y t))-P.starProjection (F s))+P.starProjection (F s) :=
        (sub_add_cancel _ _).symm
      _ = _ := by rw [hProj,add_comm]
  have hSame : (⟨y t,hyP⟩ : P) = Y s := hUnique s ⟨y t,hyP⟩ hx
  change traceToLp hT.le Z t = y t
  change traceToLp hT.le Z t = Z (projIcc 0 T hT.le t) at hZ
  rw [hZ,hEndpoint]
  exact (congrArg (fun w : P => (w : SpatialL2)) hSame).symm

theorem piolaKineticTrace_eq_of_toLp_eq {T : ℝ} (hT : 0 < T)
    {X Y : Trace T SpatialL2}
    (h : traceToLp hT.le X = traceToLp hT.le Y) : X = Y := by
  have hx := traceToLp_ae hT.le X
  rw [h] at hx
  have hae : traceExtension hT.le X =ᵐ[(volume : Measure ℝ).restrict (Icc 0 T)]
      traceExtension hT.le Y := by
    rw [← restrict_Ioc_eq_restrict_Icc]
    exact hx.symm.trans (traceToLp_ae hT.le Y)
  have he := Measure.eqOn_Icc_of_ae_eq (volume : Measure ℝ) hT.ne hae
    (X.continuous.comp continuous_projIcc).continuousOn
    (Y.continuous.comp continuous_projIcc).continuousOn
  apply ContinuousMap.ext
  intro t
  simpa only [traceExtension,projIcc_of_mem _ t.property,Subtype.eta] using he t.property

set_option maxHeartbeats 8500000 in
theorem piolaKineticTrace_norm_le {T κ : ℝ} (hT : 0 < T) (hκ : 0 < κ)
    (A : ℝ → SpatialL2 →L[ℝ] SpatialL2) (hA : ContinuousOn A (Icc 0 T))
    (hCo : ∀ t ∈ Icc 0 T, ∀ v ∈ PiolaSolenoidal, κ*‖v‖^2 ≤ ⟪A t v,v⟫)
    {y z : TimeL2 T SpatialL2} (hy : y ∈ meanZeroTimeSubspace hT.le PiolaSolenoidal)
    (hz : (z : ℝ → SpatialL2) =ᵐ[timeMeasure T] fun t => A t (y t))
    (F Y : Trace T SpatialL2) (hY : traceToLp hT.le Y = y)
    (he : (meanZeroTimeSubspace hT.le PiolaSolenoidal).starProjection z =
      (meanZeroTimeSubspace hT.le PiolaSolenoidal).starProjection (traceToLp hT.le F)) :
    κ*‖Y‖ ≤ 2*‖F‖+(T⁻¹*Real.sqrt T)*‖z‖ := by
  obtain ⟨X,hX,_,hBound,_⟩ := exists_piolaKineticTimeTrace hT hκ A hA hCo hy hz F he
  have hXY : X = Y := piolaKineticTrace_eq_of_toLp_eq hT (hX.trans hY.symm)
  rw [hXY] at hBound
  have hTrace : ‖traceToLp (E := SpatialL2) hT.le‖ ≤ Real.sqrt T := by
    unfold traceToLp
    exact LinearMap.mkContinuous_norm_le _ (Real.sqrt_nonneg _) _
  have hL := (traceToLp hT.le).le_of_opNorm_le hTrace F
  have hC : 0 ≤ T⁻¹*Real.sqrt T := mul_nonneg (inv_nonneg.mpr hT.le) (Real.sqrt_nonneg _)
  have hMul : (T⁻¹*Real.sqrt T)*Real.sqrt T = 1 := by
    rw [mul_assoc,← pow_two,Real.sq_sqrt hT.le,inv_mul_cancel₀ hT.ne']
  calc
    κ*‖Y‖ ≤ ‖F‖+(T⁻¹*Real.sqrt T)*‖z-traceToLp hT.le F‖ := hBound
    _ ≤ ‖F‖+(T⁻¹*Real.sqrt T)*(‖z‖+Real.sqrt T*‖F‖) := by
      have hs : ‖z-traceToLp hT.le F‖ ≤ ‖z‖+Real.sqrt T*‖F‖ :=
        (norm_sub_le z (traceToLp hT.le F)).trans (add_le_add le_rfl hL)
      exact add_le_add le_rfl (mul_le_mul_of_nonneg_left hs hC)
    _ = _ := by rw [mul_add,← mul_assoc (T⁻¹*Real.sqrt T) (Real.sqrt T) ‖F‖,hMul,one_mul]; ring

end ChaplyginBlowup.Acoustic
