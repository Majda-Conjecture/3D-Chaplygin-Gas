import ChaplyginBlowup.AcousticDriveSolution
import ChaplyginBlowup.AcousticDriveLinearTrace
import ChaplyginBlowup.AcousticCanonicalSymmetricTrace

/-! The acoustic drive solver with the actual pressure feedback, zero
initial trace, and both original weak acoustic equations. -/

noncomputable section

open Set Filter MeasureTheory
open scoped ContDiff ENNReal NNReal RealInnerProductSpace

namespace ChaplyginBlowup.Acoustic

open TimeSobolev Helmholtz

set_option maxHeartbeats 13000000 in
theorem exists_acousticDriveSolution_with_symmetricTrace_of_contDiffOne {T : ℝ} (hT : 0 < T)
    (c : ℝ → Space → ℝ) (v : ℝ → Space → Space)
    (hc : ∀ t, ContDiff ℝ 1 (c t)) (hv : ∀ t, ContDiff ℝ 1 (v t))
    (hCc : ContDiffOn ℝ 1 (Function.uncurry c) (Ioo 0 T ×ˢ (univ : Set Space)))
    (hVc : ContDiffOn ℝ 1 (Function.uncurry v) (Ioo 0 T ×ˢ (univ : Set Space)))
    (hCm : Measurable (Function.uncurry c)) (hVm : Measurable (Function.uncurry v))
    {c₀ : ℝ} (hc₀ : 0 < c₀) (hMin : ∀ t x, c₀ ≤ c t x)
    {C V Kc Kv : ℝ≥0}
    (hC : ∀ t x, |c t x| ≤ C) (hV : ∀ t x, ‖v t x‖ ≤ V)
    (hKc : ∀ t x, ‖fderiv ℝ (c t) x‖ ≤ Kc) (hKv : ∀ t x, ‖fderiv ℝ (v t) x‖ ≤ Kv)
    {Lc Lv Ldc Ldv : ℝ≥0}
    (hLc : ∀ t ∈ Icc 0 T, ∀ s ∈ Icc 0 T, ∀ x, |c t x-c s x| ≤ Lc*dist t s)
    (hLv : ∀ t ∈ Icc 0 T, ∀ s ∈ Icc 0 T, ∀ x, ‖v t x-v s x‖ ≤ Lv*dist t s)
    (hLdc : ∀ t ∈ Icc 0 T, ∀ s ∈ Icc 0 T, ∀ x,
      ‖fderiv ℝ (c t) x-fderiv ℝ (c s) x‖ ≤ Ldc*dist t s)
    (hLdv : ∀ t ∈ Icc 0 T, ∀ s ∈ Icc 0 T, ∀ x,
      ‖fderiv ℝ (v t) x-fderiv ℝ (v s) x‖ ≤ Ldv*dist t s)
    (hSmall : ∀ t, ∀ᵐ x ∂(volume : Measure Space), |relativeDensity (fun y => (c t y)⁻¹) x| ≤ 1/2)
    {f : SpaceTime → ℝ} {J : SpaceTime → Space}
    (hf : MemLp f 2 ((timeMeasure T).prod (volume : Measure Space)))
    (hJ : MemLp J 2 ((timeMeasure T).prod (volume : Measure Space))) :
    let τ := timeMeasure T
    let ρ (t : ℝ) (x : Space) := (c t x)⁻¹
    let Ω (t : ℝ) (x : Space) := velocitySkew (Function.uncurry v) (t,x)
    let hρ (t : ℝ) : AEMeasurable (ρ t) volume :=
      (((hc t).continuous.measurable).inv).aemeasurable
    let a (t : ℝ) := densityCoefficient (ρ t) (hρ t) (hSmall t)
    let hΩ (t : ℝ) : MemLp (Ω t) ⊤ (volume : Measure Space) :=
      acousticSkew_memLp (v := v) (K := Kv) t (hv t) (hKv t)
    let Ω' (t : ℝ) := spatialCoefficientL2 (hΩ t)
    let R (t : ℝ) := acousticMassFeedback (a t) (Ω' t)
    let S := physicalAcousticSlab (T := T) c v hc hv hC hV hKc hKv hLc hLv hLdc hLdv
    ∃ (Y : AcousticDriveSolution T hT (Function.uncurry c) (Function.uncurry v) f J)
      (W : Trace T EnergySpace) (F G : TimeL2 T EnergySpace)
      (hR : ContinuousOn R (Icc 0 T)),
      W (leftEndpoint hT.le) = 0 ∧ S.IsWeakEvolution ⊤ 0 G (traceToLp hT.le W) ∧
      G = F+boundedL2Multiplier (memLp_top_of_timeContinuousOn hR) (traceToLp hT.le W) ∧
      (∀ t : Icc (0:ℝ) T, (Y.energyTrace t : Space → AcousticFibre) =ᵐ[volume] fun x =>
        energyPairMap (((c t x)^2)⁻¹*(W t x).fst,(W t x).snd)) ∧
      (∀ᵐ t ∂τ, ∀ᵐ x ∂(volume : Measure Space), G t x =
        energyPairMap ((c t x)^2*Y.source.p (t,x),Y.source.q (t,x))) ∧
      ∃ (fs : TimeL2 T ScalarL2) (Js : TimeL2 T SpatialL2),
        (∀ᵐ t ∂τ, (fun x => f (t,x)) =ᵐ[volume] fs t) ∧
        (∀ᵐ t ∂τ, (fun x => J (t,x)) =ᵐ[volume] Js t) ∧
        ∀ᵐ t ∂τ, acousticScalarL2 (F t) = fs t ∧
          ∃ g : gradientSpace (volume : Measure Space), acousticVectorL2 (F t) = g.val ∧
            SolvesMassEquation (ρ t) (Js t) (potentialOf g,g.val) := by
  intro τ ρ Ω hρ a hΩ Ω' R S
  have hρ₀ (t : ℝ) : 0 < ρ t 0 := inv_pos.mpr (hc₀.trans_le (hMin t 0))
  have ha : ContinuousOn a (Icc 0 T) :=
    densityCoefficient_inv_sound_continuousOn (c := c) (T := T) (L := Lc)
      hc₀ C.coe_nonneg hC hMin hρ hSmall hLc
  have hΩ' : ContinuousOn Ω' (Icc 0 T) := (acousticSkew_lipschitzOn hΩ hLdv).continuousOn
  have hR : ContinuousOn R (Icc 0 T) := acousticMassFeedback_continuousOn ha hΩ'
  have hRW (t : ℝ) (_ : t ∈ Icc 0 T) (y : EnergySpace) (_ : y ∈ AcousticGradientConstraint) :
      R t y ∈ AcousticGradientConstraint := acousticMassFeedback_mem (a t) (Ω' t) y
  let fs := productL2Slices (μ := τ) (ν := (volume : Measure Space)) (hf.toLp f)
  let Js := productL2Slices (μ := τ) (ν := (volume : Measure Space)) (hJ.toLp J)
  have hfs : ∀ᵐ t ∂τ, (fun x => f (t,x)) =ᵐ[volume] fs t := by
    filter_upwards [productL2Slices_ae (hf.toLp f),Measure.ae_ae_eq_curry_of_prod hf.coeFn_toLp] with t h₁ h₂
    filter_upwards [h₁,h₂] with x hx hy
    change fs t x = hf.toLp f (t,x) at hx
    change hf.toLp f (t,x) = f (t,x) at hy
    exact (hx.trans hy).symm
  have hJs : ∀ᵐ t ∂τ, (fun x => J (t,x)) =ᵐ[volume] Js t := by
    filter_upwards [productL2Slices_ae (hJ.toLp J),Measure.ae_ae_eq_curry_of_prod hJ.coeFn_toLp] with t h₁ h₂
    filter_upwards [h₁,h₂] with x hx hy
    change Js t x = hJ.toLp J (t,x) at hx
    change hJ.toLp J (t,x) = J (t,x) at hy
    exact (hx.trans hy).symm
  obtain ⟨F,hF,hFm⟩ := exists_acousticMassForce (ρ := ρ) hρ₀ hρ hSmall ha fs Js
  have hSolve := exists_originalAcoustic_zeroTrace_with_symmetricTrace_of_contDiffOne hT c v hc hv hCc hVc hCm hVm
    hc₀ hMin hC hV hKc hKv hLc hLv hLdc hLdv F hF R hR hRW
  rcases hSolve with ⟨U,H,E,W,G,hG,hU,hH,hU₂,hH₂,hHp,hHq,hE₀,hER,hUR,hP,hΨ,hW₀,hWeak,hEW⟩
  have h := acousticMassFeedback_identification hT (ρ := ρ) hρ₀ hρ hSmall (Ω := Ω) hΩ R hR
    (fun _ => rfl) W F G fs Js (f₀ := f) (c := Function.uncurry c) (J₀ := J)
    hfs hJs hFm hG U H hH hUR hf.1 hCm.aemeasurable hHp hHq
  let P := (productL2Slices (E := AcousticFibre) (μ := τ) (ν := (volume : Measure Space))).symm G
  have hGP : ∀ᵐ t ∂τ, ∀ᵐ x ∂(volume : Measure Space), G t x =
      energyPairMap ((c t x)^2*H.p (t,x),H.q (t,x)) := by
    filter_upwards [joint_representative_ae G] with t ht
    filter_upwards [ht] with x hx
    rw [hHp,hHq]
    change G t x = energyPairMap
      ((c t x)^2*(((c t x)^2)⁻¹*(P (t,x)).fst),(P (t,x)).snd)
    rw [show G t x = P (t,x) from hx,← mul_assoc,
      mul_inv_cancel₀ (pow_ne_zero 2 (hc₀.trans_le (hMin t x)).ne'),one_mul]
    exact (WithLp.toLp_ofLp 2 (P (t,x))).symm
  exact ⟨⟨U,H,E,hU,hH,hU₂,hH₂,hE₀,hER,h.1,h.2,hP,hΨ⟩,
    W,F,G,hR,hW₀,hWeak,hG,hEW,hGP,fs,Js,hfs,hJs,hFm⟩

theorem exists_acousticDriveSolution_with_symmetricTrace {T : ℝ} (hT : 0 < T)
    (c : ℝ → Space → ℝ) (v : ℝ → Space → Space)
    (hc : ∀ t, ContDiff ℝ 1 (c t)) (hv : ∀ t, ContDiff ℝ 1 (v t))
    (hCc : ContDiffOn ℝ ∞ (Function.uncurry c) (Ioo 0 T ×ˢ (univ : Set Space)))
    (hVc : ContDiffOn ℝ ∞ (Function.uncurry v) (Ioo 0 T ×ˢ (univ : Set Space)))
    (hCm : Measurable (Function.uncurry c)) (hVm : Measurable (Function.uncurry v))
    {c₀ : ℝ} (hc₀ : 0 < c₀) (hMin : ∀ t x, c₀ ≤ c t x)
    {C V Kc Kv : ℝ≥0}
    (hC : ∀ t x, |c t x| ≤ C) (hV : ∀ t x, ‖v t x‖ ≤ V)
    (hKc : ∀ t x, ‖fderiv ℝ (c t) x‖ ≤ Kc) (hKv : ∀ t x, ‖fderiv ℝ (v t) x‖ ≤ Kv)
    {Lc Lv Ldc Ldv : ℝ≥0}
    (hLc : ∀ t ∈ Icc 0 T, ∀ s ∈ Icc 0 T, ∀ x, |c t x-c s x| ≤ Lc*dist t s)
    (hLv : ∀ t ∈ Icc 0 T, ∀ s ∈ Icc 0 T, ∀ x, ‖v t x-v s x‖ ≤ Lv*dist t s)
    (hLdc : ∀ t ∈ Icc 0 T, ∀ s ∈ Icc 0 T, ∀ x,
      ‖fderiv ℝ (c t) x-fderiv ℝ (c s) x‖ ≤ Ldc*dist t s)
    (hLdv : ∀ t ∈ Icc 0 T, ∀ s ∈ Icc 0 T, ∀ x,
      ‖fderiv ℝ (v t) x-fderiv ℝ (v s) x‖ ≤ Ldv*dist t s)
    (hSmall : ∀ t, ∀ᵐ x ∂(volume : Measure Space), |relativeDensity (fun y => (c t y)⁻¹) x| ≤ 1/2)
    {f : SpaceTime → ℝ} {J : SpaceTime → Space}
    (hf : MemLp f 2 ((timeMeasure T).prod (volume : Measure Space)))
    (hJ : MemLp J 2 ((timeMeasure T).prod (volume : Measure Space))) :
    let τ := timeMeasure T
    let ρ (t : ℝ) (x : Space) := (c t x)⁻¹
    let Ω (t : ℝ) (x : Space) := velocitySkew (Function.uncurry v) (t,x)
    let hρ (t : ℝ) : AEMeasurable (ρ t) volume :=
      (((hc t).continuous.measurable).inv).aemeasurable
    let a (t : ℝ) := densityCoefficient (ρ t) (hρ t) (hSmall t)
    let hΩ (t : ℝ) : MemLp (Ω t) ⊤ (volume : Measure Space) :=
      acousticSkew_memLp (v := v) (K := Kv) t (hv t) (hKv t)
    let Ω' (t : ℝ) := spatialCoefficientL2 (hΩ t)
    let R (t : ℝ) := acousticMassFeedback (a t) (Ω' t)
    let S := physicalAcousticSlab (T := T) c v hc hv hC hV hKc hKv hLc hLv hLdc hLdv
    ∃ (Y : AcousticDriveSolution T hT (Function.uncurry c) (Function.uncurry v) f J)
      (W : Trace T EnergySpace) (F G : TimeL2 T EnergySpace)
      (hR : ContinuousOn R (Icc 0 T)),
      W (leftEndpoint hT.le) = 0 ∧ S.IsWeakEvolution ⊤ 0 G (traceToLp hT.le W) ∧
      G = F+boundedL2Multiplier (memLp_top_of_timeContinuousOn hR) (traceToLp hT.le W) ∧
      (∀ t : Icc (0:ℝ) T, (Y.energyTrace t : Space → AcousticFibre) =ᵐ[volume] fun x =>
        energyPairMap (((c t x)^2)⁻¹*(W t x).fst,(W t x).snd)) ∧
      (∀ᵐ t ∂τ, ∀ᵐ x ∂(volume : Measure Space), G t x =
        energyPairMap ((c t x)^2*Y.source.p (t,x),Y.source.q (t,x))) ∧
      ∃ (fs : TimeL2 T ScalarL2) (Js : TimeL2 T SpatialL2),
        (∀ᵐ t ∂τ, (fun x => f (t,x)) =ᵐ[volume] fs t) ∧
        (∀ᵐ t ∂τ, (fun x => J (t,x)) =ᵐ[volume] Js t) ∧
        ∀ᵐ t ∂τ, acousticScalarL2 (F t) = fs t ∧
          ∃ g : gradientSpace (volume : Measure Space), acousticVectorL2 (F t) = g.val ∧
            SolvesMassEquation (ρ t) (Js t) (potentialOf g,g.val) :=
  exists_acousticDriveSolution_with_symmetricTrace_of_contDiffOne hT c v hc hv
    (hCc.of_le (by simp)) (hVc.of_le (by simp)) hCm hVm hc₀ hMin
    hC hV hKc hKv hLc hLv hLdc hLdv hSmall hf hJ

theorem AcousticDriveSolution.energyTrace_eq_of_homogeneous {T : ℝ} {hT : 0 < T}
    {c f : SpaceTime → ℝ} {v J : SpaceTime → Space}
    (hρ₀ : ∀ t, 0 < (c (t,0))⁻¹)
    (hρ : ∀ t, AEMeasurable (fun x => (c (t,x))⁻¹) volume)
    (hSmall : ∀ t, ∀ᵐ x ∂(volume : Measure Space),
      |relativeDensity (fun y => (c (t,y))⁻¹) x| ≤ 1/2)
    (hZero : ∀ Z : AcousticDriveSolution T hT c v 0 0, Z.energyTrace = 0)
    (Y Z : AcousticDriveSolution T hT c v f J) : Y.energyTrace = Z.energyTrace := by
  let D := Y.sub hρ₀ hρ hSmall Z
  let D₀ := D.congr_rhs (f' := 0) (J' := 0) (by rw [sub_self]) (by rw [sub_self])
  have h : Y.energyTrace-Z.energyTrace = 0 := hZero D₀
  exact sub_eq_zero.mp h

set_option maxHeartbeats 9600000 in
theorem AcousticDriveSolution.source_pair_ae_eq_of_energyTrace_eq {T : ℝ} {hT : 0 < T}
    {c f : SpaceTime → ℝ} {v J : SpaceTime → Space}
    (hρ₀ : ∀ t, 0 < (c (t,0))⁻¹)
    (hρ : ∀ t, AEMeasurable (fun x => (c (t,x))⁻¹) volume)
    (hSmall : ∀ t, ∀ᵐ x ∂(volume : Measure Space),
      |relativeDensity (fun y => (c (t,y))⁻¹) x| ≤ 1/2)
    (Y Z : AcousticDriveSolution T hT c v f J) (hEq : Y.energyTrace = Z.energyTrace) :
    Y.source.p =ᵐ[(timeMeasure T).prod volume] Z.source.p ∧
      Y.source.q =ᵐ[(timeMeasure T).prod volume] Z.source.q := by
  have hState : Y.state.kineticPair =ᵐ[(timeMeasure T).prod volume] Z.state.kineticPair := by
    apply ae_eq_of_timeSlices Y.state_l2.1 Z.state_l2.1
    filter_upwards [ae_restrict_mem (μ := (volume : Measure ℝ)) measurableSet_Ioc] with t ht
    let s : Icc (0:ℝ) T := ⟨t,Ioc_subset_Icc_self ht⟩
    exact (Y.trace_rep s).trans ((hEq.symm ▸ Z.trace_rep s).symm)
  have hRaw : (fun z => J z-velocitySkew v z (Y.state.q z)) =ᵐ[(timeMeasure T).prod volume]
      fun z => J z-velocitySkew v z (Z.state.q z) :=
    hState.mono fun z hz => congrArg (fun x : AcousticFibre => J z-velocitySkew v z x.snd) hz
  exact ⟨Y.scalar_source.trans Z.scalar_source.symm,
    (Y.vector_source.congr_raw hRaw).gradient_ae_eq hρ₀ hρ hSmall Z.vector_source
      Y.source_sobolev.q_meas Z.source_sobolev.q_meas⟩

set_option maxHeartbeats 7200000 in
/-- The symmetric trajectory and forcing represent any solution of the
same ordinary acoustic drive equation, by its uniqueness estimate. -/
theorem AcousticDriveSolution.symmetricTrace_congr_of_same_drive {T : ℝ} {hT : 0 < T}
    {c f : SpaceTime → ℝ} {v J : SpaceTime → Space}
    (hρ₀ : ∀ t, 0 < (c (t,0))⁻¹)
    (hρ : ∀ t, AEMeasurable (fun x => (c (t,x))⁻¹) volume)
    (hSmall : ∀ t, ∀ᵐ x ∂(volume : Measure Space),
      |relativeDensity (fun y => (c (t,y))⁻¹) x| ≤ 1/2)
    (hZero : ∀ Z : AcousticDriveSolution T hT c v 0 0, Z.energyTrace = 0)
    (Y Z : AcousticDriveSolution T hT c v f J)
    (W : Trace T EnergySpace) (G : TimeL2 T EnergySpace)
    (hW : ∀ t : Icc (0:ℝ) T, (Z.energyTrace t : Space → AcousticFibre) =ᵐ[volume] fun x =>
      energyPairMap (((c (t,x))^2)⁻¹*(W t x).fst,(W t x).snd))
    (hG : ∀ᵐ t ∂timeMeasure T, ∀ᵐ x ∂(volume : Measure Space), G t x =
      energyPairMap ((c (t,x))^2*Z.source.p (t,x),Z.source.q (t,x))) :
    (∀ t : Icc (0:ℝ) T, (Y.energyTrace t : Space → AcousticFibre) =ᵐ[volume] fun x =>
      energyPairMap (((c (t,x))^2)⁻¹*(W t x).fst,(W t x).snd)) ∧
    (∀ᵐ t ∂timeMeasure T, ∀ᵐ x ∂(volume : Measure Space), G t x =
      energyPairMap ((c (t,x))^2*Y.source.p (t,x),Y.source.q (t,x))) := by
  have hEq := AcousticDriveSolution.energyTrace_eq_of_homogeneous hρ₀ hρ hSmall hZero Y Z
  obtain ⟨hP,hQ⟩ := AcousticDriveSolution.source_pair_ae_eq_of_energyTrace_eq hρ₀ hρ hSmall Y Z hEq
  refine ⟨?_,?_⟩
  · intro t
    rw [hEq]
    exact hW t
  ·
    filter_upwards [hG,Measure.ae_ae_of_ae_prod hP,Measure.ae_ae_of_ae_prod hQ] with t ht hp hq
    filter_upwards [ht,hp,hq] with x hx hpx hqx
    rw [hx,hpx,hqx]

set_option maxHeartbeats 9600000 in
theorem AcousticDriveSolution.symmetricTrace_ae {T : ℝ} {hT : 0 < T}
    {c f : SpaceTime → ℝ} {v J : SpaceTime → Space}
    (Y : AcousticDriveSolution T hT c v f J) (W : Trace T EnergySpace)
    (hC : ∀ (t : Icc (0:ℝ) T) x, c (t,x) ≠ 0)
    (hW : ∀ t : Icc (0:ℝ) T, (Y.energyTrace t : Space → AcousticFibre) =ᵐ[volume] fun x =>
      energyPairMap (((c (t,x))^2)⁻¹*(W t x).fst,(W t x).snd)) :
    ∀ᵐ t ∂timeMeasure T, ∀ᵐ x ∂(volume : Measure Space), traceToLp hT.le W t x =
      energyPairMap (c (t,x)^2*Y.state.p (t,x),Y.state.q (t,x)) := by
  filter_upwards [traceToLp_ae hT.le W,
    ae_restrict_mem (μ := (volume : Measure ℝ)) measurableSet_Ioc] with t ht hI
  let s : Icc (0:ℝ) T := ⟨t,Ioc_subset_Icc_self hI⟩
  change traceToLp hT.le W t = W (projIcc 0 T hT.le t) at ht
  rw [projIcc_of_mem hT.le s.property] at ht
  rw [ht]
  filter_upwards [(Y.trace_rep s).trans (hW s)] with x hx
  have hp : Y.state.p (t,x) = ((c (t,x))^2)⁻¹*(W s x).fst :=
    congrArg (fun y : AcousticFibre => y.fst) hx
  have hq : Y.state.q (t,x) = (W s x).snd := congrArg (fun y : AcousticFibre => y.snd) hx
  apply WithLp.ofLp_injective 2
  apply Prod.ext
  · change (W s x).fst = c (t,x)^2*Y.state.p (t,x)
    rw [hp,← mul_assoc,mul_inv_cancel₀ (pow_ne_zero 2 (hC s x)),one_mul]
  · exact hq.symm

end ChaplyginBlowup.Acoustic
