import ChaplyginBlowup.AcousticCombinedRadialSplit
import ChaplyginBlowup.AcousticProjectedHighOrder
import ChaplyginBlowup.AcousticJacobiTraceSum
import ChaplyginBlowup.SlabOrdinaryL2

/-! Apply the high-order radial energy estimate to the true zero
initial derivatives. Its ordinary input is the three residual fields
left after removing the same-order source. -/

noncomputable section

open Set Filter MeasureTheory
open scoped ContDiff ENNReal

namespace ChaplyginBlowup.Acoustic

open TimeSobolev Helmholtz ChaplyginBlowup.Dyadic

variable {A : Type*} [Fintype A]

theorem componentNorm_memLp_two {X E : Type*} [MeasurableSpace X] [NormedAddCommGroup E]
    {μ : Measure X} (u : A → X → E) (hu : ∀ i, MemLp (u i) 2 μ) :
    MemLp (componentNorm u) 2 μ := by
  refine ⟨componentNorm_meas (fun i => (hu i).1),?_⟩
  exact (lt_of_le_of_lt (eLpNorm_componentNorm_le_sum μ u (fun i => (hu i).1))
    (ENNReal.sum_lt_top.mpr fun i _ => (hu i).eLpNorm_lt_top))

theorem ordinaryNorm_componentNorm_le_slabL2 {E : Type*}
    [NormedAddCommGroup E] {T : ℝ} (hT : 0 ≤ T) (u : A → SpaceTime → E)
    (hu : ∀ i, MemLp (u i) 2 ((timeMeasure T).prod volume)) :
    ordinaryNorm (timeMeasure T) (componentNorm u) ≤
      eLpNorm (componentNorm u) 2 ((timeMeasure T).prod volume) *
        ENNReal.ofReal (Real.sqrt T) := by
  have hm := componentNorm_memLp_two u hu
  have hs : ((timeMeasure T) univ)^((2:ℝ)⁻¹) = ENNReal.ofReal (Real.sqrt T) := by
    rw [show (timeMeasure T) univ = ENNReal.ofReal T by simp [timeMeasure,Real.volume_Ioc],
      show ((2:ℝ)⁻¹) = 1 / 2 by norm_num,Real.sqrt_eq_rpow,
      ENNReal.ofReal_rpow_of_nonneg hT (by norm_num : 0 ≤ (1:ℝ) / 2)]
  simpa only [hs] using ordinaryNorm_le_spacetimeL2 hm

private theorem timeL2_lintegral_enorm_le {K : Type*} [NormedAddCommGroup K]
    {T : ℝ} (hT : 0 ≤ T) (u : TimeL2 T K) :
    (∫⁻ t, ‖u t‖ₑ ∂timeMeasure T) ≤ ENNReal.ofReal (Real.sqrt T*‖u‖) := by
  let τ := timeMeasure T
  have hc := eLpNorm_le_eLpNorm_mul_rpow_measure_univ
    (by norm_num : (1:ℝ≥0∞) ≤ 2) (Lp.aestronglyMeasurable u)
  rw [eLpNorm_one_eq_lintegral_enorm, ← Lp.enorm_def,
    show (1 / (1:ℝ≥0∞).toReal - 1 / (2:ℝ≥0∞).toReal : ℝ) = 1/2 by norm_num] at hc
  have hMeasure : τ univ = ENNReal.ofReal T := by simp [τ,timeMeasure,Real.volume_Ioc]
  have hSqrt : (τ univ)^(1/2:ℝ) = ENNReal.ofReal (Real.sqrt T) := by
    rw [hMeasure,Real.sqrt_eq_rpow,ENNReal.ofReal_rpow_of_nonneg hT (by norm_num)]
  change (∫⁻ t, ‖u t‖ₑ ∂τ) ≤ ‖u‖ₑ*(τ univ)^(1/2:ℝ) at hc
  rwa [hSqrt,← ofReal_norm,← ENNReal.ofReal_mul (norm_nonneg u),mul_comm] at hc

set_option maxHeartbeats 1200000 in
theorem ordinaryNorm_le_of_slice_norms {E F G : Type*}
    [NormedAddCommGroup E] [NormedAddCommGroup F] [NormedAddCommGroup G]
    {T C : ℝ} (hT : 0 ≤ T) (hC : 0 ≤ C) (f : SpaceTime → E)
    (u : TimeL2 T F) (v : TimeL2 T G)
    (h : ∀ᵐ t ∂timeMeasure T, eLpNorm (fun x => f (t,x)) 2 (volume : Measure Space) ≤
      ENNReal.ofReal (‖u t‖+‖v t‖+C)) :
    ordinaryNorm (timeMeasure T) f ≤ ENNReal.ofReal (Real.sqrt T*(‖u‖+‖v‖)+T*C) := by
  let τ := timeMeasure T
  let a (t : ℝ) : ℝ≥0∞ := ‖u t‖ₑ
  let b (t : ℝ) : ℝ≥0∞ := ‖v t‖ₑ
  let c : ℝ≥0∞ := ENNReal.ofReal C
  have ha : AEMeasurable a τ := (Lp.aestronglyMeasurable u).enorm
  have hb : AEMeasurable b τ := (Lp.aestronglyMeasurable v).enorm
  have hab : AEMeasurable (fun t => a t+b t) τ := ha.add hb
  have hDom : ordinaryNorm τ f ≤ ∫⁻ t, a t+b t+c ∂τ := by
    exact lintegral_mono_ae (h.mono fun t ht => by
      simpa only [a,b,c,ENNReal.ofReal_add (add_nonneg (norm_nonneg _) (norm_nonneg _)) hC,
        ENNReal.ofReal_add (norm_nonneg _) (norm_nonneg _),ofReal_norm] using ht)
  have hSplit : (∫⁻ t, a t+b t+c ∂τ) = (∫⁻ t, a t ∂τ)+(∫⁻ t, b t ∂τ)+
      ENNReal.ofReal C * ENNReal.ofReal T := by
    rw [lintegral_add_left' hab (fun _ => c),lintegral_add_left' ha b,lintegral_const]
    rw [show τ univ = ENNReal.ofReal T by simp [τ,timeMeasure,Real.volume_Ioc]]
  have hu : (∫⁻ t, a t ∂τ) ≤ ENNReal.ofReal (Real.sqrt T*‖u‖) := timeL2_lintegral_enorm_le hT u
  have hv : (∫⁻ t, b t ∂τ) ≤ ENNReal.ofReal (Real.sqrt T*‖v‖) := timeL2_lintegral_enorm_le hT v
  refine hDom.trans ?_
  rw [hSplit,mul_add,mul_comm T C,ENNReal.ofReal_add (by positivity) (mul_nonneg hC hT),
    ENNReal.ofReal_add (by positivity) (by positivity),ENNReal.ofReal_mul hC]
  exact add_le_add (add_le_add hu hv) le_rfl

set_option maxHeartbeats 13000000 in
theorem weak_ordered_acoustic_zeroTrace_energy {cMin cMax ν : ℝ}
    (hMin : 0 < cMin) (hMax : cMin ≤ cMax) (hν : 0 ≤ ν) (hsub : ν < 1) :
    ∃ δ C : ℝ, 0 < δ ∧ 0 < C ∧
      ∀ {A : Type*} [Fintype A] [MeasurableSpace A] [MeasurableSingletonClass A]
        {T amp rate : ℝ} (hT : 0 < T), 0 ≤ amp → 0 ≤ rate →
      ∀ (U O S : A → Variables ℝ) (E : A → Trace T EnergySpace)
        {c : SpaceTime → ℝ} {v : SpaceTime → Space} {B : ℝ → ℝ},
      let τ := timeMeasure T
      let I := Ioo (0:ℝ) T
      let L4 := (eLpNorm B 4 (volume.restrict (Ioi 0))).toReal
      (∀ i, (U i).Sobolev τ) → (∀ i, (O i).Sobolev τ) →
      (∀ i, E i (leftEndpoint hT.le) = 0) →
      (∀ i (t : Icc 0 T), (fun x => (U i).kineticPair (t,x)) =ᵐ[volume] E i t) →
      ContDiffOn ℝ ∞ c (I ×ˢ (univ : Set Space)) →
      ContDiffOn ℝ ∞ v (I ×ˢ (univ : Set Space)) →
      (∀ i, WeakBalanceOn I (U i).p
        (fun z => vectorFlux (c z) (v z) ((U i).q z) ((U i).p z)) ((O i).p+(S i).p)) →
      (∀ i, WeakBalanceOn I (U i).potential 0
        (fun z => scalarFlux (c z) (v z) ((U i).q z) ((U i).p z)+
          ((O i).potential+(S i).potential) z)) →
      (∀ t ∈ I, ∀ x, cMin ≤ c (t,x) ∧ c (t,x) ≤ cMax ∧ ‖v (t,x)‖ ≤ ν*c (t,x)) →
      (∀ t ∈ I, ∀ x, v (t,-x) = -v (t,x)) →
      (∀ t ∈ I, ∀ x, |timePartial c (t,x)| ≤ B ‖x‖ ∧ ‖fderiv ℝ v (t,x) (1,0)‖ ≤ B ‖x‖) →
      (∀ t ∈ I, ∀ x, ‖fderiv ℝ (fun y => c (t,y)) x‖ ≤ B ‖x‖ ∧
        ‖fderiv ℝ (fun y => v (t,y)) x‖ ≤ B ‖x‖) →
      Measurable B → AntitoneOn B (Ioi 0) → (∀ r, 0 ≤ B r) →
      eLpNorm B 1 (volume.restrict (Ioi 0)) ≤ ENNReal.ofReal δ →
      eLpNorm B 4 (volume.restrict (Ioi 0)) ≠ ⊤ →
      (∃ b : ℝ, 0 ≤ b ∧ ∀ r ∈ Ioi (0:ℝ), B r ≤ b) →
      (∀ t ∈ Icc 0 T, ∀ k : ℝ, 0 ≤ k →
        let σ := (volume : Measure ℝ).restrict (Icc 0 t)
        ∃ P Q : A → Variables ℝ,
          (∀ i, (P i).Sobolev σ ∧ (Q i).Sobolev σ ∧ (S i).p = (P i).p+(Q i).p ∧
            (S i).potential =ᵐ[σ.prod volume] (P i).potential+(Q i).potential) ∧
          ordinaryNorm σ (familyKinetic P) ≤ ENNReal.ofReal acousticCombinedRadialConstant *
            (ENNReal.ofReal (amp*k+rate)*ordinaryNorm σ (familyKinetic U)) ∧
          sourceNorm σ (familyKinetic Q) ≤ ENNReal.ofReal acousticCombinedRadialConstant *
            ((2*ENNReal.ofReal amp*eLpNorm (fun r => max (B r-k) 0) 1 (volume.restrict (Ioi 0))) *
              localEnergy σ (familyKinetic U))) →
      ∀ X : ℝ≥0∞, X ≠ ⊤ → ordinaryNorm τ (familyKinetic O) ≤ X →
        (⨆ t : Icc 0 T, familyKineticSliceNorm U t)+localEnergy τ (componentNorm fun i => (U i).size) ≤
        ENNReal.ofReal (C*Real.exp (C*T*amp^(4/3:ℝ)*L4^(4/3:ℝ)+C*T*rate))*X := by
  obtain ⟨δ,C,hδ,hC,hEst⟩ := weak_family_high_order_radial_estimate hMin hMax hν hsub
    acousticCombinedRadialConstant_pos
  refine ⟨δ,C,hδ,hC,?_⟩
  intro A _ _ _ T amp rate hT hAmp hRate U O S E c v B τ I L4 hU hO hE₀ hE hc hv
    hP hΦ hcoeff hodd htD hxD mB hmono hpos henv hfin hB hs X hX hOX
  let Z : A → Variables ℝ := fun _ => ⟨0,0,0⟩
  have hτ : τ = (volume : Measure ℝ).restrict (Icc 0 T) := restrict_Ioc_eq_restrict_Icc
  have hZ (i : A) : (Z i).Sobolev τ := by
    refine ⟨aestronglyMeasurable_const,aestronglyMeasurable_const,aestronglyMeasurable_const,?_⟩
    have hz : potentialOf (0 : gradientSpace (volume : Measure Space)) = 0 := by
      let g : gradientSpace (volume : Measure Space) := 0
      apply (unique_potential volume 1 (by simp) g.property).unique (potentialOf_mem g)
      exact (homogeneousSpace (volume : Measure Space)).zero_mem
    filter_upwards [] with t
    refine ⟨0,(Lp.coeFn_zero Space 2 (volume : Measure Space)).symm,?_⟩
    rw [hz]
    exact (Lp.coeFn_zero ℝ 6 (volume : Measure Space)).symm
  have hZZ : familyKinetic Z = 0 := by
    funext z
    simp [componentNorm,Z,Variables.kinetic]
  have hZnorm : sourceNorm τ (familyKinetic Z) = 0 := by
    rw [hZZ]
    simp [sourceNorm,shellL2]
  have hI₀ : familyKineticSliceNorm U 0 = 0 := by
    have hNorm := componentNorm_l2_eq_rpow (volume : Measure Space)
      (fun i x => (U i).kinetic (0,x)) (fun i => kinetic_slice_meas_of_pair (hE i (leftEndpoint hT.le)))
    have hUi (i : A) : (U i).kineticSliceNorm 0 = 0 := by
      have hi : (U i).kineticSliceNorm 0 = ‖E i (leftEndpoint hT.le)‖ₑ :=
        kineticSliceNorm_eq_of_ae (hE i (leftEndpoint hT.le))
      rw [hi,hE₀ i,enorm_zero]
    change familyKineticSliceNorm U 0 = (∑ i, ((U i).kineticSliceNorm 0)^2)^((2:ℝ)⁻¹) at hNorm
    rw [hNorm,show (∑ i, ((U i).kineticSliceNorm 0)^2) = 0 from by simp [hUi]]
    simp
  let V (i : A) := traceExtension hT.le (E i)
  have hV (i : A) : ContinuousOn (V i) (Icc 0 T) :=
    ((E i).continuous.comp continuous_projIcc).continuousOn
  have hVrep (i : A) (t : ℝ) (ht : t ∈ Icc 0 T) :
      (fun x => (U i).kineticPair (t,x)) =ᵐ[volume] V i t := by
    simpa only [V,traceExtension,projIcc_of_mem _ ht] using hE i ⟨t,ht⟩
  have ho : ordinaryNorm τ (familyKinetic O) ≠ ⊤ := ne_top_of_le_ne_top hX hOX
  rw [hτ] at hU hO hZ hZnorm ho hOX ⊢
  have hzfin : sourceNorm ((volume : Measure ℝ).restrict (Icc 0 T)) (familyKinetic Z) ≠ ⊤ := by
    rw [hZnorm]
    exact ENNReal.zero_ne_top
  have hBound := hEst hT.le hAmp hRate U O Z S hU hO hZ hV hVrep hc hv
    (fun i => by simpa only [Z,add_zero] using hP i)
    (fun i => by simpa only [Z,add_zero] using hΦ i)
    hcoeff hodd htD hxD mB hmono hpos henv hfin hs (.inr hB) ho hzfin
  rw [hI₀,hZnorm,add_zero,zero_add] at hBound
  exact hBound.trans (mul_le_mul_right hOX _)

theorem norm_kineticTrace_le_familyPeak {T M : ℝ} (hM : 0 ≤ M)
    (U : A → Variables ℝ) (E : A → Trace T EnergySpace)
    (hE : ∀ i (t : Icc 0 T), (fun x => (U i).kineticPair (t,x)) =ᵐ[volume] E i t)
    (hp : (⨆ t : Icc 0 T, familyKineticSliceNorm U t) ≤ ENNReal.ofReal M) (i : A) :
    ‖E i‖ ≤ M := by
  apply kineticTrace_norm_le_of_slice_bound (U i) (E i) hM (hE i)
  apply iSup_le
  intro t
  have h : (U i).kineticSliceNorm t ≤ familyKineticSliceNorm U t :=
    eLpNorm_mono_real (fun x => norm_le_componentNorm (fun j => (U j).kinetic) i (t,x))
  exact h.trans ((le_iSup (fun t : Icc 0 T => familyKineticSliceNorm U t) t).trans hp)

/-- The radius contribution and the radial fourth moment stay uniform
in the derivative order. Only the one-slot Leibniz count grows. -/
theorem radial_acoustic_order_growth_le {T R A L Q C amp rate : ℝ} (m : ℕ)
    (hT : 0 ≤ T) (hR : 0 < R) (hTR : T ≤ R)
    (hA : 0 ≤ A) (hL : 0 ≤ L) (_hQ : 0 ≤ Q) (hC : 0 ≤ C)
    (hamp : 0 ≤ amp) (hamp' : amp ≤ A*((m:ℝ)+1))
    (hrate : rate ≤ A/R) (hMoment : T*L^(4/3:ℝ) ≤ Q) :
    C*Real.exp (C*T*amp^(4/3:ℝ)*L^(4/3:ℝ)+C*T*rate) ≤
      C*Real.exp (C*(A^(4/3:ℝ)*Q+A)*((m:ℝ)+1)^(4/3:ℝ)) := by
  let k : ℝ := (m:ℝ)+1
  have hk : 1 ≤ k := le_add_of_nonneg_left (Nat.cast_nonneg (α := ℝ) m)
  have hk₀ := zero_le_one.trans hk
  have hk₁ : 1 ≤ k^(4/3:ℝ) := by
    simpa only [Real.one_rpow] using
      Real.rpow_le_rpow zero_le_one hk (by norm_num : 0 ≤ (4/3:ℝ))
  have hPower : amp^(4/3:ℝ) ≤ A^(4/3:ℝ)*k^(4/3:ℝ) := by
    rw [← Real.mul_rpow hA hk₀]
    exact Real.rpow_le_rpow hamp hamp' (by norm_num)
  have hRadial : C*T*amp^(4/3:ℝ)*L^(4/3:ℝ) ≤ C*(A^(4/3:ℝ)*Q)*k^(4/3:ℝ) := calc
    _ = (C*amp^(4/3:ℝ))*(T*L^(4/3:ℝ)) := by ring
    _ ≤ (C*(A^(4/3:ℝ)*k^(4/3:ℝ)))*Q := by
      exact mul_le_mul (mul_le_mul_of_nonneg_left hPower hC) hMoment (by positivity) (by positivity)
    _ = _ := by ring
  have hTime : T*rate ≤ A := calc
    _ ≤ T*(A/R) := mul_le_mul_of_nonneg_left hrate hT
    _ ≤ R*(A/R) := mul_le_mul_of_nonneg_right hTR (div_nonneg hA hR.le)
    _ = _ := by field_simp [hR.ne']
  have hOrd : C*T*rate ≤ C*A*k^(4/3:ℝ) := calc
    _ = C*(T*rate) := by ring
    _ ≤ C*A := mul_le_mul_of_nonneg_left hTime hC
    _ = C*A*1 := (mul_one _).symm
    _ ≤ _ := mul_le_mul_of_nonneg_left hk₁ (mul_nonneg hC hA)
  apply mul_le_mul_of_nonneg_left (Real.exp_le_exp.mpr _) hC
  calc
    _ ≤ C*(A^(4/3:ℝ)*Q)*k^(4/3:ℝ)+C*A*k^(4/3:ℝ) := add_le_add hRadial hOrd
    _ = _ := by dsimp only [k]; ring

end ChaplyginBlowup.Acoustic
