import ChaplyginBlowup.AcousticKineticRescaling
import ChaplyginBlowup.AcousticMassCauchy
import ChaplyginBlowup.AcousticPotentialWeakBalance
import ChaplyginBlowup.AcousticOriginalPotential
import ChaplyginBlowup.AcousticWeakBalanceCongr

/-! The original acoustic Cauchy solution and its actual continuous energy
trace, in the variables required by the slab local energy estimate. -/

noncomputable section

open Set Filter MeasureTheory ContinuousLinearMap InnerProductSpace
open scoped ContDiff ENNReal NNReal RealInnerProductSpace Topology

namespace ChaplyginBlowup.Acoustic

open TimeSobolev Helmholtz

set_option maxHeartbeats 13500000 in
theorem exists_originalAcoustic_zeroTrace_with_symmetricTrace_of_contDiffOne {T : ℝ} (hT : 0 < T)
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
    (f : TimeL2 T EnergySpace) (hf : f ∈ timeSubspace AcousticGradientConstraint T)
    (R : ℝ → EnergySpace →L[ℝ] EnergySpace) (hR : ContinuousOn R (Icc 0 T))
    (hRW : ∀ t ∈ Icc 0 T, ∀ y ∈ AcousticGradientConstraint, R t y ∈ AcousticGradientConstraint) :
    let c' : SpaceTime → ℝ := Function.uncurry c
    let v' : SpaceTime → Space := Function.uncurry v
    let γ := fun z => spatialDivergence v' z-materialDerivative v' c' z/c' z
    let e := productL2Slices (E := AcousticFibre) (μ := timeMeasure T) (ν := (volume : Measure Space))
    ∃ (U H : Variables ℝ) (E W : Trace T EnergySpace) (G : TimeL2 T EnergySpace),
      let F := e.symm G
      G = f + boundedL2Multiplier (memLp_top_of_timeContinuousOn hR) (traceToLp hT.le W) ∧
      U.Sobolev (timeMeasure T) ∧ H.Sobolev (timeMeasure T) ∧
      MemLp U.kineticPair 2 ((timeMeasure T).prod volume) ∧
      MemLp H.kineticPair 2 ((timeMeasure T).prod volume) ∧
      H.p = (fun z => (c' z^2)⁻¹ * (F z).fst) ∧ H.q = (fun z => (F z).snd) ∧
      E (leftEndpoint hT.le) = 0 ∧
      (∀ t : Icc (0:ℝ) T, (fun x => U.kineticPair (t,x)) =ᵐ[volume] E t) ∧
      (∀ t : Icc (0:ℝ) T, (fun x => U.q (t,x)) =ᵐ[volume] acousticVectorL2 (W t)) ∧
      WeakBalanceOn (Ioo 0 T) U.p (fun z => vectorFlux (c' z) (v' z) (U.q z) (U.p z))
        (fun z => H.p z+2*γ z*U.p z) ∧
      WeakBalanceOn (Ioo 0 T) U.potential 0
        (fun z => scalarFlux (c' z) (v' z) (U.q z) (U.p z)+H.potential z) ∧
      W (leftEndpoint hT.le) = 0 ∧
      (physicalAcousticSlab (T := T) c v hc hv hC hV hKc hKv hLc hLv hLdc hLdv).IsWeakEvolution
        ⊤ 0 G (traceToLp hT.le W) ∧
      ∀ t : Icc (0:ℝ) T, (E t : Space → AcousticFibre) =ᵐ[volume] fun x =>
        energyPairMap (((c t x)^2)⁻¹*(W t x).fst,(W t x).snd) := by
  intro c' v' γ e
  obtain ⟨W,ψ,A,B,G,h₀,hG,hGW,hEq,hW,hψ,hB,hBg,hA,hPrim⟩ :=
    exists_physicalAcousticPotential_flux hT c v hc hv hC hV hKc hKv hLc hLv hLdc hLdv f hf
      R hR hRW AcousticGradientConstraint.zero_mem
  let F := e.symm G
  obtain ⟨E,hE⟩ := exists_kineticEnergy_trace hT.le W hc₀ (fun t => (hc t).continuous) hMin hC hLc
  let μ := (timeMeasure T).prod (volume : Measure Space)
  let Y := e.symm (traceToLp hT.le W)
  obtain ⟨Z,hZ,hTrace⟩ := exists_joint_energyTrace_representative hT.le W
  have hZm : AEStronglyMeasurable Z μ := (Lp.aestronglyMeasurable Y).congr hZ.symm
  let V₀ := (gradientSpace (volume : Measure Space)).orthogonalProjectionOnto
  let g (t : ℝ) := V₀ (acousticVectorL2 (traceExtension hT.le W t))
  let gF (t : ℝ) := V₀ (acousticVectorL2 (G t))
  have hgC : Continuous g :=
    V₀.continuous.comp (acousticVectorL2.continuous.comp (W.continuous.comp continuous_projIcc))
  have hg : ∀ t, (g t).val = acousticVectorL2 (traceExtension hT.le W t) :=
    fun t => (gradientSpace (volume : Measure Space)).starProjection_eq_self_iff.2
      ((mem_acousticGradientConstraint_iff _).1 (hW (projIcc 0 T hT.le t)))
  have hgF : ∀ᵐ t ∂timeMeasure T, (gF t).val = acousticVectorL2 (G t) := by
    filter_upwards [(mem_timeSubspace_iff AcousticGradientConstraint G).1 hGW] with t ht
    exact (gradientSpace (volume : Measure Space)).starProjection_eq_self_iff.2
      ((mem_acousticGradientConstraint_iff _).1 ht)
  obtain ⟨P,hPm,hP⟩ := exists_joint_potentialOf (timeMeasure T) hgC.aestronglyMeasurable
  obtain ⟨β,hβm,hβ⟩ := exists_joint_potentialOf (timeMeasure T)
    (V₀.continuous.comp_aestronglyMeasurable (acousticVectorL2.continuous.comp_aestronglyMeasurable
      (Lp.aestronglyMeasurable G)))
  let U : Variables ℝ := ⟨fun z => (c' z^2)⁻¹*(Z z).fst,fun z => (Z z).snd,P⟩
  let H : Variables ℝ := ⟨fun z => (c' z^2)⁻¹*(F z).fst,fun z => (F z).snd,β⟩
  have hσ : AEStronglyMeasurable (fun z => (c' z^2)⁻¹) μ :=
    ((hCm.pow_const 2).inv).aestronglyMeasurable
  have hmP := (WithLp.fstL 2 ℝ ℝ Space).continuous
  have hmQ := (WithLp.sndL 2 ℝ ℝ Space).continuous
  have hU : U.Sobolev (timeMeasure T) := by
    refine ⟨hσ.mul (hmP.comp_aestronglyMeasurable hZm),hmQ.comp_aestronglyMeasurable hZm,
      hPm.aestronglyMeasurable,?_⟩
    filter_upwards [hP] with t hP'
    refine ⟨g t,?_,hP'⟩
    filter_upwards [hTrace t,acousticVectorL2_ae (traceExtension hT.le W t)] with x h₁ h₂
    rw [hg]
    exact (congrArg (fun u : AcousticFibre => u.snd) h₁).trans h₂.symm
  have hH : H.Sobolev (timeMeasure T) := by
    have hFm := Lp.aestronglyMeasurable F
    refine ⟨hσ.mul (hmP.comp_aestronglyMeasurable hFm),hmQ.comp_aestronglyMeasurable hFm,
      hβm.aestronglyMeasurable,?_⟩
    filter_upwards [hβ,hgF,joint_representative_ae G] with t ht hgt hF
    refine ⟨gF t,?_,ht⟩
    filter_upwards [hF,acousticVectorL2_ae (G t)] with x hx h₂
    rw [hgt]
    exact (congrArg (fun u : AcousticFibre => u.snd) hx.symm).trans h₂.symm
  have hZL2 : MemLp Z 2 μ := (Lp.memLp Y).ae_eq hZ.symm
  have hρMin (z : SpaceTime) : c₀ ≤ c' z := hMin z.1 z.2
  have hUK : MemLp U.kineticPair 2 μ :=
    pressureRescale_kinetic_memLp hc₀ hCm.aemeasurable hρMin hZL2
  have hHK : MemLp H.kineticPair 2 μ :=
    pressureRescale_kinetic_memLp hc₀ hCm.aemeasurable hρMin (Lp.memLp F)
  refine ⟨U,H,E,W,G,hG,hU,hH,hUK,hHK,rfl,rfl,?_,?_,?_,?_,?_,h₀,hEq,hE⟩
  · apply Lp.ext
    filter_upwards [hE (leftEndpoint hT.le),Lp.coeFn_zero AcousticFibre 2 (volume : Measure Space)]
      with x h₁ h₂
    rw [h₁,h₀,h₂]
    simp [energyPairMap]
  · intro t
    filter_upwards [hE t,hTrace t] with x h₁ h₂
    have he : traceExtension hT.le W t = W t := by
      simp only [traceExtension,projIcc_of_mem _ t.property,Subtype.eta]
    simp only [Variables.kineticPair,U,c',Function.uncurry]
    rw [h₁,h₂,he]
  · intro t
    filter_upwards [hTrace t,acousticVectorL2_ae (W t)] with x h₁ h₂
    have he : traceExtension hT.le W t = W t := by
      simp only [traceExtension,projIcc_of_mem _ t.property,Subtype.eta]
    change (Z (t,x)).snd = acousticVectorL2 (W t) x
    rw [h₁,he,h₂] <;> rfl
  · let S : SymmetricSlabCoefficients T AcousticFibre :=
      physicalAcousticSlab (T := T) c v hc hv hC hV hKc hKv hLc hLv hLdc hLdv
    let Q (t : ℝ) (x : Space) : AcousticFibre →L[ℝ] AcousticFibre :=
      acousticLower (divergence (v t) x) (gradient (c t) x) (fderiv ℝ (v t) x)
    have hQ (t : ℝ) : MemLp (Q t) ∞ (volume : Measure Space) := by
      dsimp only [Q]
      exact acousticPhysicalLowerMemLp (c := c t) (v := v t) (Kc := Kc) (Kv := Kv)
        (hc t) (hv t) (hKc t) (hKv t)
    have hQEq : ∀ z ∈ Ioo 0 T ×ˢ (univ : Set Space),
        Q z.1 z.2 = acousticLower (spatialDivergence v' z) (spatialGradient c' z) (velocityJacobian v' z) := by
      rintro ⟨t,x⟩ hz
      have hd : DifferentiableAt ℝ c' (t,x) := (hCc.contDiffAt
        ((isOpen_Ioo.prod isOpen_univ).mem_nhds hz)).differentiableAt (by simp)
      have hGrad : spatialGradient c' (t,x) = gradient (c t) x :=
        spatialGradient_slice (u := c') hd
      rw [hGrad] <;> rfl
    have hEvo : S.IsWeakEvolution ⊤ (0 : EnergySpace) G (traceToLp hT.le W) := hEq
    have hMass := acoustic_massBalance_of_symmetric_of_contDiffOne hT (c := c') (v := v') hCc hVc
      (fun z _ => (hc₀.trans_le (hMin z.1 z.2)).ne') S (fun _ _ => rfl)
      (Q := fun z => Q z.1 z.2)
      hQEq hQ (fun _ => rfl) hEvo
    have hRep : (Y : SpaceTime → AcousticFibre) =ᵐ[μ] Z := hZ.symm
    let pY (z : SpaceTime) := (c' z^2)⁻¹*(Y z).fst
    let Φ (z : SpaceTime) := vectorFlux (c' z) (v' z) (Y z).snd (pY z)
    let bY (z : SpaceTime) := (c' z^2)⁻¹*(F z).fst+2*γ z*pY z
    have hM : WeakBalanceOn (Ioo 0 T) pY Φ bY := hMass
    have hP : pY =ᵐ[μ] U.p := hRep.mono fun z hz => by
      change (c' z^2)⁻¹*(Y z).fst = (c' z^2)⁻¹*(Z z).fst
      rw [hz]
    have hΦ : Φ =ᵐ[μ] fun z => vectorFlux (c' z) (v' z) (U.q z) (U.p z) :=
      hRep.mono fun z hz => by
        change vectorFlux (c' z) (v' z) (Y z).snd ((c' z^2)⁻¹*(Y z).fst) =
          vectorFlux (c' z) (v' z) (Z z).snd ((c' z^2)⁻¹*(Z z).fst)
        rw [hz]
    have hB : bY =ᵐ[μ] fun z => H.p z+2*γ z*U.p z := hP.mono fun z hz => by
      change (c' z^2)⁻¹*(F z).fst+2*γ z*pY z = (c' z^2)⁻¹*(F z).fst+2*γ z*U.p z
      rw [hz]
    exact hM.congr_slab hP hΦ hB
  · let a := fun z => scalarFlux (c' z) (v' z) (U.q z) (U.p z)
    have haM : AEStronglyMeasurable a μ := by
      unfold a scalarFlux
      exact (((hCm.pow_const 3).aestronglyMeasurable).mul hU.p_meas).sub
        (hVm.aestronglyMeasurable.inner hU.q_meas)
    have hP' : ∀ᵐ t ∂timeMeasure T, ∀ᵐ x ∂(volume : Measure Space),
        P (t,x) = traceExtension hT.le ψ t x := by
      filter_upwards [hP] with t ht
      have he : potentialOf (g t) = traceExtension hT.le ψ t := by
        let t' := projIcc 0 T hT.le t
        have h := hψ t'
        change (traceExtension hT.le ψ t,acousticVectorL2 (traceExtension hT.le W t)) ∈
          homogeneousSpace (volume : Measure Space) at h
        have h' : (traceExtension hT.le ψ t,(g t).val) ∈ homogeneousSpace (volume : Measure Space) := by
          rw [hg t]
          exact h
        exact (unique_potential volume 1 (by simp) (g t).property).unique (potentialOf_mem (g t)) h'
      filter_upwards [ht] with x hx
      change P (t,x) = potentialOf (g t) x at hx
      rw [he] at hx
      exact hx
    have hβ' : ∀ᵐ t ∂timeMeasure T, ∀ᵐ x ∂(volume : Measure Space), β (t,x) = B t x := by
      filter_upwards [hβ,hgF,hBg] with t ht hg' hBg'
      have hb : (B t,(gF t).val) ∈ homogeneousSpace (volume : Measure Space) := by
        rw [hg']
        exact hBg'
      have he := (unique_potential volume 1 (by simp) (gF t).property).unique (potentialOf_mem (gF t)) hb
      filter_upwards [ht] with x hx
      change β (t,x) = potentialOf (gF t) x at hx
      rw [he] at hx
      exact hx
    have ha : ∀ᵐ t ∂timeMeasure T, ∀ᵐ x ∂(volume : Measure Space), a (t,x) = A t x := by
      filter_upwards [hA] with t ht
      filter_upwards [ht,hTrace t] with x h₁ h₂
      rw [h₁]
      simp only [a,scalarFlux,U,c',v',Function.uncurry,h₂]
      field_simp [(hc₀.trans_le (hMin t x)).ne'] <;> ring
    exact acoustic_potentialBalance_of_primitive hT ψ A hB hPrim
      hPm.aestronglyMeasurable haM hβm.aestronglyMeasurable hP' ha hβ'

theorem exists_originalAcoustic_zeroTrace_with_symmetricTrace {T : ℝ} (hT : 0 < T)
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
    (f : TimeL2 T EnergySpace) (hf : f ∈ timeSubspace AcousticGradientConstraint T)
    (R : ℝ → EnergySpace →L[ℝ] EnergySpace) (hR : ContinuousOn R (Icc 0 T))
    (hRW : ∀ t ∈ Icc 0 T, ∀ y ∈ AcousticGradientConstraint, R t y ∈ AcousticGradientConstraint) :
    let c' : SpaceTime → ℝ := Function.uncurry c
    let v' : SpaceTime → Space := Function.uncurry v
    let γ := fun z => spatialDivergence v' z-materialDerivative v' c' z/c' z
    let e := productL2Slices (E := AcousticFibre) (μ := timeMeasure T) (ν := (volume : Measure Space))
    ∃ (U H : Variables ℝ) (E W : Trace T EnergySpace) (G : TimeL2 T EnergySpace),
      let F := e.symm G
      G = f + boundedL2Multiplier (memLp_top_of_timeContinuousOn hR) (traceToLp hT.le W) ∧
      U.Sobolev (timeMeasure T) ∧ H.Sobolev (timeMeasure T) ∧
      MemLp U.kineticPair 2 ((timeMeasure T).prod volume) ∧
      MemLp H.kineticPair 2 ((timeMeasure T).prod volume) ∧
      H.p = (fun z => (c' z^2)⁻¹ * (F z).fst) ∧ H.q = (fun z => (F z).snd) ∧
      E (leftEndpoint hT.le) = 0 ∧
      (∀ t : Icc (0:ℝ) T, (fun x => U.kineticPair (t,x)) =ᵐ[volume] E t) ∧
      (∀ t : Icc (0:ℝ) T, (fun x => U.q (t,x)) =ᵐ[volume] acousticVectorL2 (W t)) ∧
      WeakBalanceOn (Ioo 0 T) U.p (fun z => vectorFlux (c' z) (v' z) (U.q z) (U.p z))
        (fun z => H.p z+2*γ z*U.p z) ∧
      WeakBalanceOn (Ioo 0 T) U.potential 0
        (fun z => scalarFlux (c' z) (v' z) (U.q z) (U.p z)+H.potential z) ∧
      W (leftEndpoint hT.le) = 0 ∧
      (physicalAcousticSlab (T := T) c v hc hv hC hV hKc hKv hLc hLv hLdc hLdv).IsWeakEvolution
        ⊤ 0 G (traceToLp hT.le W) ∧
      ∀ t : Icc (0:ℝ) T, (E t : Space → AcousticFibre) =ᵐ[volume] fun x =>
        energyPairMap (((c t x)^2)⁻¹*(W t x).fst,(W t x).snd) :=
  exists_originalAcoustic_zeroTrace_with_symmetricTrace_of_contDiffOne hT c v hc hv
    (hCc.of_le (by simp)) (hVc.of_le (by simp)) hCm hVm hc₀ hMin
    hC hV hKc hKv hLc hLv hLdc hLdv f hf R hR hRW

end ChaplyginBlowup.Acoustic
