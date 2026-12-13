import ChaplyginBlowup.AcousticFamilyWeak
import ChaplyginBlowup.AcousticMassSourceSplits
import ChaplyginBlowup.AcousticNormGronwall

/-! Split the sources for the mass potential before applying the closed-interval estimate. Absorbing the small terms gives the higher-order exponential bound. -/

noncomputable section

open Filter MeasureTheory Set
open scoped ENNReal ContDiff Topology

namespace ChaplyginBlowup.Acoustic
open ChaplyginBlowup.Dyadic Helmholtz

private theorem positivePart_threshold_nonneg {X : Type*} [MeasurableSpace X] (μ : Measure X)
    (B : X → ℝ) (mB : AEStronglyMeasurable B μ) {a d : ℝ} (ha : 0 ≤ a) (hd : 0 < d)
    (hB : eLpNorm B 4 μ ≠ ⊤) :
    let k := (a*(eLpNorm B 4 μ).toReal^4/d) ^ (1/3:ℝ)
    0 ≤ k ∧ ENNReal.ofReal a * eLpNorm (fun r => max (B r-k) 0) 1 μ ≤ ENNReal.ofReal d := by
  intro k
  have hk : 0 ≤ k := by dsimp only [k]; positivity
  refine ⟨hk,?_⟩
  by_cases ha0 : a = 0
  · simp [ha0]
  by_cases hB0 : eLpNorm B 4 μ = 0
  · have h := (eLpNorm_eq_zero_iff mB (by norm_num : (4:ℝ≥0∞) ≠ 0)).1 hB0
    have h' : (fun r => max (B r-k) 0) =ᵐ[μ] (0 : X → ℝ) := by
      filter_upwards [h] with r hr
      change B r = 0 at hr
      simp [hr,hk]
    rw [eLpNorm_congr_ae h']
    simp
  exact (positivePart_threshold μ B (lt_of_le_of_ne ha (fun h => ha0 h.symm))
    hd hB (pos_iff_ne_zero.2 hB0)).2

private theorem threshold_growth_rate_nonneg {a d L : ℝ} (ha : 0 ≤ a) (hd : 0 < d) (hL : 0 ≤ L) :
    a * (a*L^4/d)^(1/3:ℝ) = d^(-1/3:ℝ) * a^(4/3:ℝ) * L^(4/3:ℝ) := by
  by_cases ha0 : a = 0
  · simp [ha0, Real.zero_rpow (by norm_num : (4/3:ℝ) ≠ 0)]
  exact threshold_growth_rate (lt_of_le_of_ne ha (fun h => ha0 h.symm)) hd hL

private theorem localEnergy_familyKinetic_le_size {A : Type*} [Fintype A] (τ : Measure ℝ)
    (U : A → Variables ℝ) :
    localEnergy τ (familyKinetic U) ≤ localEnergy τ (componentNorm fun i => (U i).size) := by
  apply iSup_mono
  intro j
  apply mul_le_mul_right
  apply eLpNorm_mono_real
  intro z
  rw [Real.norm_of_nonneg (componentNorm_nonneg _ _)]
  apply componentNorm_mono
  intro i
  rw [Real.norm_of_nonneg (show 0 ≤ (U i).kinetic z from Real.sqrt_nonneg _),
    Real.norm_of_nonneg (show 0 ≤ (U i).size z from Real.sqrt_nonneg _)]
  exact Real.sqrt_le_sqrt (le_add_of_nonneg_right (sq_nonneg ((U i).radial z)))

set_option maxHeartbeats 2600000 in
/-- Apply the common high-order radial absorption and Gronwall argument
after the actual mixed estimate is available on every closed prefix. -/
theorem weak_family_high_order_radial_estimate_of_mixed_bounds {C₀ K : ℝ}
    (hC₀ : 0 < C₀) (hK : 0 < K) :
    ∃ C : ℝ, 0 < C ∧
      ∀ {A : Type*} [Fintype A] [MeasurableSpace A] [MeasurableSingletonClass A] {T amp rate : ℝ},
      0 ≤ T → 0 ≤ amp → 0 ≤ rate →
      ∀ (U F Z S : A → Variables ℝ)
        {c : SpaceTime → ℝ} {v : SpaceTime → Space} {B : ℝ → ℝ}
        {E : A → ℝ → EnergySpace},
      let τ := (volume : Measure ℝ).restrict (Icc 0 T)
      let L4 := (eLpNorm B 4 (volume.restrict (Ioi 0))).toReal
      (∀ i, (F i).Sobolev τ) →
      (∀ i, (Z i).Sobolev τ) →
      (∀ i, ContinuousOn (E i) (Icc 0 T)) →
      (∀ i t, t ∈ Icc 0 T → (fun x => (U i).kineticPair (t,x)) =ᵐ[volume] E i t) →
      (∀ i, WeakBalanceOn (Ioo 0 T) (U i).p
        (fun w => vectorFlux (c w) (v w) ((U i).q w) ((U i).p w)) ((F i).p+(Z i).p+(S i).p)) →
      (∀ i, WeakBalanceOn (Ioo 0 T) (U i).potential 0 (fun w =>
        scalarFlux (c w) (v w) ((U i).q w) ((U i).p w) +
          ((F i).potential+(Z i).potential+(S i).potential) w)) →
      (∀ t ∈ Icc 0 T, ∀ F' Z' : A → Variables ℝ,
        let σ := (volume : Measure ℝ).restrict (Icc 0 t)
        (∀ i, (F' i).Sobolev σ) → (∀ i, (Z' i).Sobolev σ) →
        (∀ i, WeakBalanceOn (Ioo 0 t) (U i).p
          (fun w => vectorFlux (c w) (v w) ((U i).q w) ((U i).p w)) ((F' i).p+(Z' i).p)) →
        (∀ i, WeakBalanceOn (Ioo 0 t) (U i).potential 0 (fun w =>
          scalarFlux (c w) (v w) ((U i).q w) ((U i).p w)+((F' i).potential+(Z' i).potential) w)) →
        (⨆ r : Icc 0 t, familyKineticSliceNorm U r)+
          localEnergy σ (componentNorm fun i => (U i).size) ≤ ENNReal.ofReal C₀*
          (familyKineticSliceNorm U 0+(ordinaryNorm σ (familyKinetic F')+sourceNorm σ (familyKinetic Z')))) →
      Measurable B →
      eLpNorm B 4 (volume.restrict (Ioi 0)) ≠ ⊤ →
      (∀ t ∈ Icc 0 T, ∀ k : ℝ, 0 ≤ k →
        let τt := (volume : Measure ℝ).restrict (Icc 0 t)
        ∃ P Q : A → Variables ℝ,
          (∀ i, (P i).Sobolev τt ∧ (Q i).Sobolev τt ∧ (S i).p = (P i).p + (Q i).p ∧
            (S i).potential =ᵐ[τt.prod volume] (P i).potential + (Q i).potential) ∧
          ordinaryNorm τt (familyKinetic P) ≤ ENNReal.ofReal K *
            (ENNReal.ofReal (amp*k+rate) * ordinaryNorm τt (familyKinetic U)) ∧
          sourceNorm τt (familyKinetic Q) ≤ ENNReal.ofReal K *
            ((2*ENNReal.ofReal amp*eLpNorm (fun r => max (B r-k) 0) 1 (volume.restrict (Ioi 0))) *
              localEnergy τt (familyKinetic U))) →
      (localEnergy τ (componentNorm fun i => (U i).size) ≠ ⊤ ∨
        ∃ b : ℝ, 0 ≤ b ∧ ∀ r ∈ Ioi (0:ℝ), B r ≤ b) →
      ordinaryNorm τ (familyKinetic F) ≠ ⊤ → sourceNorm τ (familyKinetic Z) ≠ ⊤ →
      (⨆ t : Icc 0 T, familyKineticSliceNorm U t) +
        localEnergy τ (componentNorm fun i => (U i).size) ≤
      ENNReal.ofReal (C*Real.exp (C*T*amp^(4/3:ℝ)*L4^(4/3:ℝ)+C*T*rate)) *
        (familyKineticSliceNorm U 0 + (ordinaryNorm τ (familyKinetic F) + sourceNorm τ (familyKinetic Z))) := by
  let d : ℝ := (4*C₀*K)⁻¹
  have hd : 0 < d := by dsimp [d]; positivity
  let tail : ℝ := 2*K*d
  have htail : 0 ≤ tail := by dsimp [tail]; positivity
  have hsmall : C₀*tail ≤ 1/2 := by
    apply le_of_eq
    dsimp only [tail,d]
    field_simp [hC₀.ne',hK.ne']
    norm_num
  let Kexp : ℝ := 2*C₀*K*d^(-1/3:ℝ)
  let Krate : ℝ := 2*C₀*K
  let C := max (2*C₀) (max Kexp Krate)
  have hC : 0 < C := (by positivity : 0 < 2*C₀).trans_le (le_max_left ..)
  refine ⟨C,hC,?_⟩
  intro A _ _ _ T amp rate hT hAmp hrate U F Z S c v B E τ L4 hF hZ he hrep hP hΨ hMix mB hBfin
    hsplit hPrior hord hwei
  let k : ℝ := (amp*L4^4/d)^(1/3:ℝ)
  let β : ℝ := K*(amp*k+rate)
  have βpos : 0 ≤ β := by dsimp [β,k]; positivity
  have ppart : 0 ≤ k ∧ ENNReal.ofReal amp * eLpNorm (fun r => max (B r-k) 0) 1 (volume.restrict (Ioi 0)) ≤
      ENNReal.ofReal d :=
    positivePart_threshold_nonneg (volume.restrict (Ioi 0)) B mB.aestronglyMeasurable hAmp hd hBfin
  let u := familyKineticSliceNorm U
  let L := componentNorm (fun i => (U i).size)
  let τt (t : ℝ) := (volume : Measure ℝ).restrict (Icc 0 t)
  have ucont : ContinuousOn u (Icc 0 T) := familyKineticSliceNorm_continuousOn he hrep
  have ufin (t : ℝ) (ht : t ∈ Icc 0 T) : u t ≠ ⊤ := by
    apply ne_top_of_le_ne_top _ (eLpNorm_componentNorm_le_sum volume (fun i x => (U i).kinetic (t,x))
      (fun i => kinetic_slice_meas_of_pair (hrep i t ht)))
    apply ENNReal.sum_ne_top.mpr
    intro i _
    change (U i).kineticSliceNorm t ≠ ⊤
    rw [kineticSliceNorm_eq_of_ae (hrep i t ht)]
    exact enorm_ne_top
  let tailNorm (k₀ : ℝ) := ENNReal.ofReal K *
    (2*ENNReal.ofReal amp*eLpNorm (fun r => max (B r-k₀) 0) 1 (volume.restrict (Ioi 0)))
  have normW : tailNorm k ≤ ENNReal.ofReal tail := by
    calc
      _ = ENNReal.ofReal (2*K) *
          (ENNReal.ofReal amp*eLpNorm (fun r => max (B r-k) 0) 1 (volume.restrict (Ioi 0))) := by
        dsimp only [tailNorm]
        rw [ENNReal.ofReal_mul (by norm_num : (0:ℝ) ≤ 2),ENNReal.ofReal_ofNat]
        simp only [mul_assoc,mul_left_comm,mul_comm]
      _ ≤ ENNReal.ofReal (2*K)*ENNReal.ofReal d := mul_le_mul_right ppart.2 _
      _ = _ := (ENNReal.ofReal_mul (by positivity : 0 ≤ 2*K)).symm
  have hthreshold (t : ℝ) (ht : t ∈ Icc 0 T) (k₀ : ℝ) (hk₀ : 0 ≤ k₀) :
      (⨆ r : Icc 0 t, u r)+localEnergy (τt t) L ≤ ENNReal.ofReal C₀ *
        ((u 0+(ordinaryNorm (τt t) (familyKinetic F)+sourceNorm (τt t) (familyKinetic Z)))+
          tailNorm k₀*localEnergy (τt t) L+ENNReal.ofReal (K*(amp*k₀+rate))*(∫⁻ r, u r ∂τt t)) := by
    have hI : Icc 0 t ⊆ Icc 0 T := Icc_subset_Icc_right ht.2
    have hI' : Ioo 0 t ⊆ Ioo 0 T := Ioo_subset_Ioo_right ht.2
    have hνt : τt t ≤ τ := Measure.restrict_mono_set volume hI
    have hprod : (τt t).prod volume ≤ τ.prod (volume : Measure Space) := Measure.prod_mono hνt le_rfl
    obtain ⟨P,Q,parts,hhead,htailNorm⟩ := hsplit t ht k₀ hk₀
    let F' (i : A) := F i+P i
    let Z' (i : A) := Z i+Q i
    have hF' (i : A) := (sobolev_measure_mono hνt (hF i)).add (parts i).1
    have hZ' (i : A) := (sobolev_measure_mono hνt (hZ i)).add (parts i).2.1
    have pi (i : A) : WeakBalanceOn (Ioo 0 t) (U i).p
        (fun z => vectorFlux (c z) (v z) ((U i).q z) ((U i).p z)) ((F' i).p+(Z' i).p) := by
      apply (weakBalance_restrict (hP i) hI').congr_time (fun _ _ => rfl) (fun _ _ => rfl)
      intro z _
      change (F i).p z+(Z i).p z+(S i).p z = ((F i).p z+(P i).p z)+((Z i).p z+(Q i).p z)
      rw [congrFun (parts i).2.2.1 z]
      change (F i).p z+(Z i).p z+((P i).p z+(Q i).p z) = _
      ring
    have ps (i : A) : WeakBalanceOn (Ioo 0 t) (U i).potential 0 (fun z =>
        scalarFlux (c z) (v z) ((U i).q z) ((U i).p z) + ((F' i).potential+(Z' i).potential) z) := by
      apply (weakBalance_restrict (hΨ i) hI').source_congr_ae measurableSet_Ioo
      have μle : ((volume : Measure ℝ).restrict (Ioo 0 t)).prod volume ≤ (τt t).prod (volume : Measure Space) :=
        Measure.prod_mono (Measure.restrict_mono_set volume Ioo_subset_Icc_self) le_rfl
      filter_upwards [ae_mono μle (parts i).2.2.2] with z hz
      let s := scalarFlux (c z) (v z) ((U i).q z) ((U i).p z)
      change s+((F i).potential z+(Z i).potential z+(S i).potential z) =
        s+(((F i).potential z+(P i).potential z)+((Z i).potential z+(Q i).potential z))
      have hz' : (S i).potential z = (P i).potential z+(Q i).potential z := hz
      rw [hz']
      ring
    have estimate := hMix t ht F' Z' hF' hZ' pi ps
    have hO : ordinaryNorm (τt t) (familyKinetic F') ≤ ordinaryNorm (τt t) (familyKinetic F) +
        ENNReal.ofReal (K*(amp*k₀+rate))*(∫⁻ r, u r ∂τt t) := by
      refine (ordinary_familyKinetic_add_le F P (componentNorm_meas fun i => (hF i).kinetic_meas.mono_measure hprod)
        (componentNorm_meas fun i => (parts i).1.kinetic_meas)).trans (add_le_add_right (hhead.trans_eq ?_) _)
      rw [← mul_assoc,← ENNReal.ofReal_mul hK.le]
      rfl
    have hW : sourceNorm (τt t) (familyKinetic Z') ≤ sourceNorm (τt t) (familyKinetic Z) +
        tailNorm k₀*localEnergy (τt t) L := by
      refine (weighted_familyKinetic_add_le Z Q (componentNorm_meas fun i => (hZ i).kinetic_meas.mono_measure hprod)
        (componentNorm_meas fun i => (parts i).2.1.kinetic_meas)).trans (add_le_add_right ?_ _)
      apply htailNorm.trans
      rw [← mul_assoc]
      exact mul_le_mul' le_rfl (localEnergy_familyKinetic_le_size (τt t) U)
    exact estimate.trans (mul_le_mul_right ((add_le_add_right (add_le_add hO hW) _).trans_eq (by ac_rfl)) _)
  have hLE : localEnergy τ L ≠ ⊤ := by
    rcases hPrior with hLE | ⟨b,hb,hB⟩
    · exact hLE
    have hbzero : (fun r => max (B r-b) 0) =ᵐ[volume.restrict (Ioi (0:ℝ))] (0 : ℝ → ℝ) := by
      filter_upwards [ae_restrict_mem (μ := volume) (measurableSet_Ioi (a := (0:ℝ)))] with r hr
      exact max_eq_right (sub_nonpos.mpr (hB r hr))
    have hbTail : tailNorm b = 0 := by
      dsimp only [tailNorm]
      rw [eLpNorm_congr_ae hbzero]
      simp
    have huReal : ContinuousOn (fun t => (u t).toReal) (Icc 0 T) :=
      ENNReal.continuousOn_toReal.comp ucont ufin
    obtain ⟨D,hD⟩ := isCompact_Icc.exists_bound_of_continuousOn huReal
    have hint : (∫⁻ r, u r ∂τ) ≠ ⊤ := by
      apply ne_top_of_le_ne_top (ENNReal.mul_ne_top ENNReal.ofReal_ne_top (measure_ne_top τ univ))
      rw [← lintegral_const]
      apply lintegral_mono_ae
      filter_upwards [ae_restrict_mem (μ := volume) (measurableSet_Icc (a := (0:ℝ)) (b := T))]
        with r hr
      rw [← ENNReal.ofReal_toReal (ufin r hr)]
      exact ENNReal.ofReal_le_ofReal
        ((le_abs_self ((u r).toReal)).trans (by simpa only [Real.norm_eq_abs] using hD r hr))
    have H := hthreshold T (right_mem_Icc.mpr hT) b hb
    rw [hbTail,zero_mul,add_zero] at H
    apply ne_top_of_le_ne_top _ ((le_add_of_nonneg_left (show (0:ℝ≥0∞) ≤ ⨆ r : Icc 0 T, u r from bot_le)).trans H)
    exact ENNReal.mul_ne_top ENNReal.ofReal_ne_top (ENNReal.add_ne_top.2
      ⟨ENNReal.add_ne_top.2 ⟨ufin 0 (left_mem_Icc.mpr hT),ENNReal.add_ne_top.2 ⟨hord,hwei⟩⟩,
        ENNReal.mul_ne_top ENNReal.ofReal_ne_top hint⟩)
  have hineq (t : ℝ) (ht : t ∈ Icc 0 T) :
      (⨆ r : Icc 0 t, u r)+localEnergy (τt t) L ≤ ENNReal.ofReal C₀ *
        ((u 0+(ordinaryNorm (τt t) (familyKinetic F)+sourceNorm (τt t) (familyKinetic Z)))+
          ENNReal.ofReal tail*localEnergy (τt t) L+ENNReal.ofReal β*(∫⁻ r, u r ∂τt t)) :=
    (hthreshold t ht k ppart.1).trans (mul_le_mul_right
      (add_le_add (add_le_add le_rfl (mul_le_mul_left normW _)) le_rfl) _)
  have est := acoustic_norm_absorb_and_gronwall hT hC₀.le βpos htail hsmall u L (familyKinetic F) (familyKinetic Z)
    ucont ufin hLE hord hwei hineq
  have exp_eq : (2*C₀)*β*T = Kexp*T*amp^(4/3:ℝ)*L4^(4/3:ℝ) + Krate*T*rate := by
    dsimp only [β,k,Kexp,Krate]
    rw [threshold_growth_rate_nonneg hAmp hd ENNReal.toReal_nonneg]
    ring
  have fac : (2*C₀)*Real.exp ((2*C₀)*β*T) ≤
      C*Real.exp (C*T*amp^(4/3:ℝ)*L4^(4/3:ℝ)+C*T*rate) := by
    have h₁exp : Kexp ≤ C :=
      (le_max_left Kexp Krate).trans (le_max_right (2*C₀) _)
    have h₂exp : Krate ≤ C :=
      (le_max_right Kexp Krate).trans (le_max_right (2*C₀) _)
    apply mul_le_mul (le_max_left ..) _ (Real.exp_pos _).le hC.le
    rw [Real.exp_le_exp,exp_eq]
    gcongr
  exact est.trans (mul_le_mul_left (ENNReal.ofReal_le_ofReal fac) _)

set_option maxHeartbeats 2600000 in
/-- One absorption argument for exact ordinary and annular source splits.
The additional ordinary rate is retained in the exponential. For bounded
radial envelopes the finite energy trace implies finite local energy. -/
theorem weak_family_high_order_radial_estimate {cMin cMax ν K : ℝ}
    (h₀ : 0 < cMin) (h₁ : cMin ≤ cMax) (hν : 0 ≤ ν) (hsub : ν < 1) (hK : 0 < K) :
    ∃ δ C : ℝ, 0 < δ ∧ 0 < C ∧
      ∀ {A : Type*} [Fintype A] [MeasurableSpace A] [MeasurableSingletonClass A] {T amp rate : ℝ},
      0 ≤ T → 0 ≤ amp → 0 ≤ rate →
      ∀ (U F Z S : A → Variables ℝ)
        {c : SpaceTime → ℝ} {v : SpaceTime → Space} {B : ℝ → ℝ}
        {E : A → ℝ → EnergySpace},
      let τ := (volume : Measure ℝ).restrict (Icc 0 T)
      let L4 := (eLpNorm B 4 (volume.restrict (Ioi 0))).toReal
      (∀ i, (U i).Sobolev τ) → (∀ i, (F i).Sobolev τ) →
      (∀ i, (Z i).Sobolev τ) →
      (∀ i, ContinuousOn (E i) (Icc 0 T)) →
      (∀ i t, t ∈ Icc 0 T → (fun x => (U i).kineticPair (t,x)) =ᵐ[volume] E i t) →
      ContDiffOn ℝ ∞ c (Ioo 0 T ×ˢ (univ : Set Space)) →
      ContDiffOn ℝ ∞ v (Ioo 0 T ×ˢ (univ : Set Space)) →
      (∀ i, WeakBalanceOn (Ioo 0 T) (U i).p
        (fun w => vectorFlux (c w) (v w) ((U i).q w) ((U i).p w)) ((F i).p+(Z i).p+(S i).p)) →
      (∀ i, WeakBalanceOn (Ioo 0 T) (U i).potential 0 (fun w =>
        scalarFlux (c w) (v w) ((U i).q w) ((U i).p w) +
          ((F i).potential+(Z i).potential+(S i).potential) w)) →
      (∀ t ∈ Ioo 0 T, ∀ x, cMin ≤ c (t,x) ∧ c (t,x) ≤ cMax ∧ ‖v (t,x)‖ ≤ ν*c (t,x)) →
      (∀ t ∈ Ioo 0 T, ∀ x, v (t,-x) = -v (t,x)) →
      (∀ t ∈ Ioo 0 T, ∀ x, |timePartial c (t,x)| ≤ B ‖x‖ ∧ ‖fderiv ℝ v (t,x) (1,0)‖ ≤ B ‖x‖) →
      (∀ t ∈ Ioo 0 T, ∀ x, ‖fderiv ℝ (fun y => c (t,y)) x‖ ≤ B ‖x‖ ∧
        ‖fderiv ℝ (fun y => v (t,y)) x‖ ≤ B ‖x‖) →
      Measurable B → AntitoneOn B (Ioi 0) → (∀ r, 0 ≤ B r) →
      eLpNorm B 1 (volume.restrict (Ioi 0)) ≤ ENNReal.ofReal δ →
      eLpNorm B 4 (volume.restrict (Ioi 0)) ≠ ⊤ →
      (∀ t ∈ Icc 0 T, ∀ k : ℝ, 0 ≤ k →
        let τt := (volume : Measure ℝ).restrict (Icc 0 t)
        ∃ P Q : A → Variables ℝ,
          (∀ i, (P i).Sobolev τt ∧ (Q i).Sobolev τt ∧ (S i).p = (P i).p + (Q i).p ∧
            (S i).potential =ᵐ[τt.prod volume] (P i).potential + (Q i).potential) ∧
          ordinaryNorm τt (familyKinetic P) ≤ ENNReal.ofReal K *
            (ENNReal.ofReal (amp*k+rate) * ordinaryNorm τt (familyKinetic U)) ∧
          sourceNorm τt (familyKinetic Q) ≤ ENNReal.ofReal K *
            ((2*ENNReal.ofReal amp*eLpNorm (fun r => max (B r-k) 0) 1 (volume.restrict (Ioi 0))) *
              localEnergy τt (familyKinetic U))) →
      (localEnergy τ (componentNorm fun i => (U i).size) ≠ ⊤ ∨
        ∃ b : ℝ, 0 ≤ b ∧ ∀ r ∈ Ioi (0:ℝ), B r ≤ b) →
      ordinaryNorm τ (familyKinetic F) ≠ ⊤ → sourceNorm τ (familyKinetic Z) ≠ ⊤ →
      (⨆ t : Icc 0 T, familyKineticSliceNorm U t) +
        localEnergy τ (componentNorm fun i => (U i).size) ≤
      ENNReal.ofReal (C*Real.exp (C*T*amp^(4/3:ℝ)*L4^(4/3:ℝ)+C*T*rate)) *
        (familyKineticSliceNorm U 0 + (ordinaryNorm τ (familyKinetic F) + sourceNorm τ (familyKinetic Z))) := by
  obtain ⟨δ,C₀,hδ,hC₀,hEst⟩ := weak_family_energy_mixed_estimate_smooth_background h₀ h₁ hν hsub
  obtain ⟨C,hC,hBound⟩ := weak_family_high_order_radial_estimate_of_mixed_bounds hC₀ hK
  refine ⟨δ,C,hδ,hC,?_⟩
  intro A _ _ _ T amp rate hT hAmp hrate U F Z S c v B E τ L4 hU hF hZ he hrep hc hv hP hΨ
    hcoeff hodd htD hxD mB hmono hpos henv hBfin hsplit hPrior hord hwei
  refine hBound hT hAmp hrate U F Z S hF hZ he hrep hP hΨ ?_ mB hBfin hsplit hPrior hord hwei
  intro t ht F' Z' σ hF' hZ' pi ps
  have hI : Icc 0 t ⊆ Icc 0 T := Icc_subset_Icc_right ht.2
  have hI' : Ioo 0 t ⊆ Ioo 0 T := Ioo_subset_Ioo_right ht.2
  have hνt : (volume : Measure ℝ).restrict (Icc 0 t) ≤ τ := Measure.restrict_mono_set volume hI
  exact hEst ht.1 U F' Z'
    (fun i => sobolev_measure_mono hνt (hU i)) hF' hZ' (fun i => (he i).mono hI)
    (fun i r hr => hrep i r (hI hr)) (hc.mono (Set.prod_mono hI' Subset.rfl)) (hv.mono (Set.prod_mono hI' Subset.rfl))
    pi ps (fun r hr => hcoeff r (hI' hr)) (fun r hr => hodd r (hI' hr))
    (fun r hr => htD r (hI' hr)) (fun r hr => hxD r (hI' hr)) hmono (fun r _ => hpos r) henv

set_option maxHeartbeats 2600000 in
/-- The a priori exponential bound for a family of weak acoustic solutions
with actual mass-potential top-order sources. The finiteness hypotheses
allow the absorption to take place in real norms. -/
theorem weak_family_high_order_mass_estimate {cMin cMax ν : ℝ}
    (h₀ : 0 < cMin) (h₁ : cMin ≤ cMax) (hν : 0 ≤ ν) (hsub : ν < 1) :
    ∃ δ C : ℝ, 0 < δ ∧ 0 < C ∧
      ∀ {A : Type*} [Fintype A] [MeasurableSpace A] [MeasurableSingletonClass A] {T amp : ℝ}, 0 ≤ T → 0 ≤ amp →
      ∀ (U F Z S : A → Variables ℝ) (J : A → SpaceTime → Space)
        {c : SpaceTime → ℝ} {v : SpaceTime → Space} {ρ : ℝ → Space → ℝ} {B : ℝ → ℝ}
        {E : A → ℝ → EnergySpace},
      let τ := (volume : Measure ℝ).restrict (Icc 0 T)
      let L4 := (eLpNorm B 4 (volume.restrict (Ioi 0))).toReal
      (∀ i, (U i).Sobolev τ) → (∀ i, (F i).Sobolev τ) →
      (∀ i, (Z i).Sobolev τ) → (∀ i, (S i).Sobolev τ) →
      (∀ i, ContinuousOn (E i) (Icc 0 T)) →
      (∀ i t, t ∈ Icc 0 T → (fun x => (U i).kineticPair (t,x)) =ᵐ[volume] E i t) →
      ContDiffOn ℝ ∞ c (Ioo 0 T ×ˢ (univ : Set Space)) →
      ContDiffOn ℝ ∞ v (Ioo 0 T ×ˢ (univ : Set Space)) →
      (∀ i, WeakBalanceOn (Ioo 0 T) (U i).p
        (fun w => vectorFlux (c w) (v w) ((U i).q w) ((U i).p w)) ((F i).p+(Z i).p+(S i).p)) →
      (∀ i, WeakBalanceOn (Ioo 0 T) (U i).potential 0 (fun w =>
        scalarFlux (c w) (v w) ((U i).q w) ((U i).p w) +
          ((F i).potential+(Z i).potential+(S i).potential) w)) →
      (∀ t ∈ Ioo 0 T, ∀ x, cMin ≤ c (t,x) ∧ c (t,x) ≤ cMax ∧ ‖v (t,x)‖ ≤ ν*c (t,x)) →
      (∀ t ∈ Ioo 0 T, ∀ x, v (t,-x) = -v (t,x)) →
      (∀ t ∈ Ioo 0 T, ∀ x, |timePartial c (t,x)| ≤ B ‖x‖ ∧ ‖fderiv ℝ v (t,x) (1,0)‖ ≤ B ‖x‖) →
      (∀ t ∈ Ioo 0 T, ∀ x, ‖fderiv ℝ (fun y => c (t,y)) x‖ ≤ B ‖x‖ ∧
        ‖fderiv ℝ (fun y => v (t,y)) x‖ ≤ B ‖x‖) →
      Measurable B → AntitoneOn B (Ioi 0) → (∀ r, 0 ≤ B r) →
      eLpNorm B 1 (volume.restrict (Ioi 0)) ≤ ENNReal.ofReal δ →
      eLpNorm B 4 (volume.restrict (Ioi 0)) ≠ ⊤ →
      (∀ t, 0 < ρ t 0) → Measurable (Function.uncurry ρ) →
      (∀ t, ∀ᵐ x ∂volume, |relativeDensity (ρ t) x| ≤ annularDensityThreshold) →
      (∀ i, IsMassSource τ ρ (J i) (S i)) →
      (∀ i, AEStronglyMeasurable (J i) (τ.prod volume)) →
      (∀ z, componentNorm J z ≤ amp*B ‖z.2‖*‖familyKinetic U z‖) →
      (∀ z, componentNorm (fun i => (S i).p) z ≤ amp*B ‖z.2‖*‖familyKinetic U z‖) →
      localEnergy τ (componentNorm fun i => (U i).size) ≠ ⊤ →
      ordinaryNorm τ (familyKinetic F) ≠ ⊤ → sourceNorm τ (familyKinetic Z) ≠ ⊤ →
      (⨆ t : Icc 0 T, familyKineticSliceNorm U t) +
        localEnergy τ (componentNorm fun i => (U i).size) ≤
      ENNReal.ofReal (C*Real.exp (C*T*amp^(4/3:ℝ)*L4^(4/3:ℝ))) *
        (familyKineticSliceNorm U 0 + (ordinaryNorm τ (familyKinetic F) + sourceNorm τ (familyKinetic Z))) := by
  let K : ℝ := 1+massEstimateConstant
  have hK : 0 < K := add_pos zero_lt_one massEstimateConstant_pos
  have K_eq : ENNReal.ofReal K = 1+ENNReal.ofReal massEstimateConstant := by
    dsimp only [K]
    rw [ENNReal.ofReal_add zero_le_one massEstimateConstant_pos.le, ENNReal.ofReal_one]
  obtain ⟨δ,C,hδ,hC,hEst⟩ := weak_family_high_order_radial_estimate h₀ h₁ hν hsub hK
  refine ⟨δ,C,hδ,hC,?_⟩
  intro A _ _ _ T amp hT hAmp U F Z S J c v ρ B E τ L4 hU hF hZ hS he hrep hc hv hP hΨ hcoeff hodd htD hxD
    mB hmono hpos henv hBfin hρ₀ hρ hb hMass mJ hJ hp hLE hord hwei
  have est := hEst (rate := 0) hT hAmp le_rfl U F Z S hU hF hZ he hrep hc hv
    hP hΨ hcoeff hodd htD hxD mB hmono hpos henv hBfin (fun t ht k hk => by
      let τt := (volume : Measure ℝ).restrict (Icc 0 t)
      have hm : τt ≤ τ := Measure.restrict_mono_set volume (Icc_subset_Icc_right ht.2)
      have hprod : τt.prod volume ≤ τ.prod (volume : Measure Space) := Measure.prod_mono hm le_rfl
      dsimp only
      rw [K_eq, add_zero]
      exact mass_projected_family_radial_split τt hρ₀ hρ hb hk hAmp hpos hmono
        (mB.comp measurable_snd.norm) (familyKinetic U) S J
        (fun i => sobolev_measure_mono hm (hS i)) (fun i => (hMass i).mono hm)
        (fun i => (mJ i).mono_measure hprod) hJ hp) (.inl hLE) hord hwei
  simpa only [mul_zero, add_zero] using est

end ChaplyginBlowup.Acoustic
