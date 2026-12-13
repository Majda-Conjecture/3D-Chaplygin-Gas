import ChaplyginBlowup.AcousticEnergyCurve
import ChaplyginBlowup.AcousticBackgroundWindow
import ChaplyginBlowup.AcousticFluxBounds
import ChaplyginBlowup.AcousticCommutatorSource
import ChaplyginBlowup.AcousticSourceContinuity
import ChaplyginBlowup.AcousticTimeExtension

/-! Apply the smooth estimate on an interior time interval and pass to the limit in the mollification to obtain the same bound for energy solutions. -/
noncomputable section

open Filter Set MeasureTheory
open scoped ENNReal ContDiff Topology

namespace ChaplyginBlowup.Acoustic
open ChaplyginBlowup.Dyadic Helmholtz

theorem weakBalance_restrict {I J : Set ℝ} {u b : SpaceTime → ℝ} {A : SpaceTime → Space}
    (h : WeakBalanceOn I u A b) (hJI : J ⊆ I) : WeakBalanceOn J u A b := by
  intro φ hφ hK hJ
  exact h φ hφ hK (hJ.trans (preimage_mono hJI))

theorem extendTime_add (I : Set ℝ) (u v : SpaceTime → ℝ) :
    extendTime I (u+v) = extendTime I u + extendTime I v := by
  funext z
  by_cases hz : z.1 ∈ I <;> simp [extendTime,hz]

theorem sobolev_measure_mono {τ σ : Measure ℝ} (h : τ ≤ σ) {U : Variables ℝ} (hu : U.Sobolev σ) :
    U.Sobolev τ :=
  ⟨hu.p_meas.mono_measure (Measure.prod_mono h le_rfl),hu.q_meas.mono_measure (Measure.prod_mono h le_rfl),
    hu.potential_meas.mono_measure (Measure.prod_mono h le_rfl),hu.slices.filter_mono (ae_mono h)⟩

set_option maxHeartbeats 1000000 in
/-- The weak energy estimate on each compact inner time window. The coefficients
need smoothness only in the open original time interval. The source cost on the
right is taken on the original interval, with the two original source norms. -/
theorem weak_energy_mixed_estimate_interior {cMin cMax ν : ℝ}
    (h₀ : 0 < cMin) (h₁ : cMin ≤ cMax) (hν : 0 ≤ ν) (hsub : ν < 1) :
    ∃ δ C : ℝ, 0 < δ ∧ 0 < C ∧ ∀ {T : ℝ} (U F Z : Variables ℝ)
      {c : SpaceTime → ℝ} {v : SpaceTime → Space} {B : ℝ → ℝ} {E : ℝ → EnergySpace},
      U.Sobolev (volume.restrict (Icc 0 T)) →
      F.Sobolev (volume.restrict (Icc 0 T)) →
      Z.Sobolev (volume.restrict (Icc 0 T)) →
      ContinuousOn E (Icc 0 T) →
      (∀ t ∈ Icc 0 T, (fun x => U.kineticPair (t,x)) =ᵐ[volume] E t) →
      ContDiffOn ℝ ∞ c (Ioo 0 T ×ˢ (univ : Set Space)) →
      ContDiffOn ℝ ∞ v (Ioo 0 T ×ˢ (univ : Set Space)) →
      WeakBalanceOn (Ioo 0 T) U.p (fun w => vectorFlux (c w) (v w) (U.q w) (U.p w)) (F.p+Z.p) →
      WeakBalanceOn (Ioo 0 T) U.potential 0 (fun w =>
        scalarFlux (c w) (v w) (U.q w) (U.p w) + (F.potential+Z.potential) w) →
      (∀ t ∈ Ioo 0 T, ∀ x, cMin ≤ c (t,x) ∧ c (t,x) ≤ cMax ∧ ‖v (t,x)‖ ≤ ν*c (t,x)) →
      (∀ t ∈ Ioo 0 T, ∀ x, v (t,-x) = -v (t,x)) →
      (∀ t ∈ Ioo 0 T, ∀ x, |timePartial c (t,x)| ≤ B ‖x‖ ∧ ‖fderiv ℝ v (t,x) (1,0)‖ ≤ B ‖x‖) →
      (∀ t ∈ Ioo 0 T, ∀ x, ‖fderiv ℝ (fun y => c (t,y)) x‖ ≤ B ‖x‖ ∧ ‖fderiv ℝ (fun y => v (t,y)) x‖ ≤ B ‖x‖) →
      AntitoneOn B (Ioi 0) → (∀ r ∈ Ioi 0, 0 ≤ B r) →
      eLpNorm B 1 (volume.restrict (Ioi 0)) ≤ ENNReal.ofReal δ →
      ∀ {a b : ℝ}, 0 < a → a ≤ b → b < T →
        (⨆ t : Icc a b, U.kineticSliceNorm t) + localEnergy (volume.restrict (Icc a b)) U.size ≤
          ENNReal.ofReal C * (U.kineticSliceNorm a +
            (ordinaryNorm (volume.restrict (Icc 0 T)) F.kinetic + sourceNorm (volume.restrict (Icc 0 T)) Z.kinetic)) := by
  obtain ⟨δ,C,hδ,hC,hSmooth⟩ := smooth_energy_mixed_estimate h₀ h₁ hν hsub
  refine ⟨δ,C,hδ,hC,?_⟩
  intro T U F Z c v B E hU hF hZ hE hrep hc hv hP hΨ hcoeff hodd htD hxD hmono hpos henv a b ha hab hb
  let I := Icc (0:ℝ) T
  let K := Icc a b
  let τ := (volume : Measure ℝ).restrict I
  let σ := (volume : Measure ℝ).restrict K
  have hKsub : K ⊆ Ioo 0 T := fun t ht => ⟨ha.trans_le ht.1,ht.2.trans_lt hb⟩
  have hσ : σ ≤ τ := Measure.restrict_mono_set volume (hKsub.trans Ioo_subset_Icc_self)
  let : IsFiniteMeasure τ := isFiniteMeasure_restrict.mpr isCompact_Icc.measure_ne_top
  let : IsFiniteMeasure σ := isFiniteMeasure_restrict.mpr isCompact_Icc.measure_ne_top
  change (⨆ t : K, U.kineticSliceNorm t) + localEnergy σ U.size ≤
    ENNReal.ofReal C * (U.kineticSliceNorm a + (ordinaryNorm τ F.kinetic + sourceNorm τ Z.kinetic))
  have hC₀ : ENNReal.ofReal C ≠ 0 := (ENNReal.ofReal_pos.mpr hC).ne'
  by_cases ho : ordinaryNorm τ F.kinetic = ⊤
  · simp [ho,hC₀]
  by_cases hw : sourceNorm τ Z.kinetic = ⊤
  · simp [hw,hC₀]
  obtain ⟨hUo,hU₂⟩ := energyCurve_integrable isCompact_Icc hU hE hrep
  let W := U.extend I
  let O := F.extend I
  let V := Z.extend I
  have hiW := hU.ordinary_mollifiable measurableSet_Icc hUo
  have hiO := hF.ordinary_mollifiable measurableSet_Icc ho
  have hiV := hZ.weighted_mollifiable measurableSet_Icc hw
  have hW := hU.extend_time measurableSet_Icc
  have hO := hF.extend_time measurableSet_Icc
  have hV := hZ.extend_time measurableSet_Icc
  have hW₂ := kineticPair_memLp_imp_prod hU₂
  have hWloc := hW₂.locallyIntegrable (by norm_num : (1:ℝ≥0∞) ≤ 2)
  obtain ⟨d,w,J,Lc,Lv,hJ,hKJ,hJI,ed,ew,hd,hv',ld,lv,hval⟩ :=
    acoustic_background_window ha hab hb h₀ h₁ hν hc hv hcoeff htD hxD hmono
  have hdn (z : SpaceTime) : d z ≠ 0 := (h₀.trans_le (hval z).1).ne'
  obtain ⟨La,Lb,Ma,Mb,la,lb,ba,bb⟩ := acoustic_fluxMaps_bounded_lipschitz h₀
    (fun z => ⟨(hval z).1,(hval z).2.1⟩)
    (fun z => (hval z).2.2.trans (mul_le_mul_of_nonneg_left (hval z).2.1 hν)) ld lv
  have hAv := vectorFluxMap_contDiff hd hdn hv'
  have hAs := scalarFluxMap_contDiff hd hv'
  have hAvW := field_action_memLp hAv.continuous hW₂ ((norm_nonneg _).trans (ba 0)) ba
  have hAsW := field_action_memLp hAs.continuous hW₂ ((norm_nonneg _).trans (bb 0)) bb
  have hAvLoc : LocallyIntegrable (fun z => vectorFlux (d z) (w z) (W.q z) (W.p z)) volume :=
    hAvW.locallyIntegrable (by norm_num)
  have hAsLoc : LocallyIntegrable (fun z => scalarFlux (d z) (w z) (W.q z) (W.p z)) volume :=
    hAsW.locallyIntegrable (by norm_num)
  have hEqJ (z : SpaceTime) (hz : z.1 ∈ J) : d z = c z ∧ w z = v z :=
    ⟨ed ⟨hz,trivial⟩,ew ⟨hz,trivial⟩⟩
  have hpq := weak_acoustic_extend_time (J := I) Ioo_subset_Icc_self U hP hΨ
  have hPJ : WeakBalanceOn J W.p (fun z => vectorFlux (d z) (w z) (W.q z) (W.p z)) (O.p+V.p) := by
    apply (weakBalance_restrict hpq.1 hJI).congr_time (fun _ _ => rfl)
    · intro z hz
      obtain ⟨a₁,a₂⟩ := hEqJ z hz
      change vectorFlux (c z) (v z) (W.q z) (W.p z) = vectorFlux (d z) (w z) (W.q z) (W.p z)
      rw [a₁,a₂]
    · intro z _
      exact congrFun (extendTime_add I F.p Z.p) z
  have hΨJ : WeakBalanceOn J W.potential 0 (fun z => scalarFlux (d z) (w z) (W.q z) (W.p z) +
      (O.potential+V.potential) z) := by
    apply (weakBalance_restrict hpq.2 hJI).congr_time (fun _ _ => rfl) (fun _ _ => rfl)
    intro z hz
    obtain ⟨a₁,a₂⟩ := hEqJ z hz
    change scalarFlux (c z) (v z) (W.q z) (W.p z) + extendTime I (F.potential+Z.potential) z =
      scalarFlux (d z) (w z) (W.q z) (W.p z) + (O.potential+V.potential) z
    rw [a₁,a₂,extendTime_add I F.potential Z.potential]
    rfl
  let N (n : ℕ) := W.mollified n
  let A (n : ℕ) := O.mollified n
  let D (n : ℕ) := commutatorSource n d w W
  let H (n : ℕ) := V.mollified n
  let err (n : ℕ) := (ordinaryNorm τ (sourceError I n F).kinetic + sourceNorm τ (sourceError I n Z).kinetic) +
    ordinaryNorm σ (D n).kinetic
  let R (n : ℕ) := ENNReal.ofReal C * ((N n).kineticSliceNorm a +
    ((ordinaryNorm τ F.kinetic + sourceNorm τ Z.kinetic) + err n))
  obtain ⟨hD,hDlim⟩ := commutatorSource_eventually_sobolev (Measure.restrict_le_self (s := K)) W hd hdn hv' hW₂ la lb ba bb
  have heqSound (t : ℝ) (ht : t ∈ K) (x : Space) :
      d =ᶠ[𝓝 (t,x)] c ∧ w =ᶠ[𝓝 (t,x)] v := by
    have hn : ∀ᶠ z : SpaceTime in 𝓝 (t,x), z ∈ J ×ˢ (univ : Set Space) :=
      (hJ.prod isOpen_univ).mem_nhds ⟨hKJ ht,trivial⟩
    exact ⟨hn.mono fun z hz => ed hz,hn.mono fun z hz => ew hz⟩
  have hderT (t : ℝ) (ht : t ∈ K) (x : Space) :
      |timePartial d (t,x)| ≤ B ‖x‖ ∧ ‖fderiv ℝ w (t,x) (1,0)‖ ≤ B ‖x‖ := by
    obtain ⟨e₁,e₂⟩ := heqSound t ht x
    simpa only [timePartial,e₁.fderiv_eq,e₂.fderiv_eq] using htD t (hKsub ht) x
  have hderX (t : ℝ) (ht : t ∈ K) (x : Space) :
      ‖fderiv ℝ (fun y => d (t,y)) x‖ ≤ B ‖x‖ ∧ ‖fderiv ℝ (fun y => w (t,y)) x‖ ≤ B ‖x‖ := by
    have e₁ : (fun y : Space => d (t,y)) = fun y => c (t,y) := funext fun y => (hEqJ (t,y) (hKJ ht)).1
    have e₂ : (fun y : Space => w (t,y)) = fun y => v (t,y) := funext fun y => (hEqJ (t,y) (hKJ ht)).2
    simpa only [e₁,e₂] using hxD t (hKsub ht) x
  have htrace (t : ℝ) (ht : t ∈ K) :
      Tendsto (fun n => (N n).kineticSliceNorm t) atTop (𝓝 (U.kineticSliceNorm t)) :=
    hiW.kineticSliceNorm_mollified_limit measurableSet_Icc hU hU₂ hrep
      (mem_of_superset (Ioo_mem_nhds (hKsub ht).1 (hKsub ht).2) Ioo_subset_Icc_self)
      (hE t (Ioo_subset_Icc_self (hKsub ht)))
  apply mixed_bound_of_limit U N R
  · intro n
    exact (hiW.mollified_sobolev hW n σ).size_meas
  · exact fun t => htrace t t.property
  · intro j
    have hm : (σ.prod (volume : Measure Space)).restrict (cylinder j) ≤ (volume : Measure SpaceTime) :=
      Measure.restrict_le_self.trans (Measure.prod_mono Measure.restrict_le_self le_rfl)
    have hsm : ∀ᵐ z : SpaceTime ∂(σ.prod (volume : Measure Space)).restrict (cylinder j),
        Tendsto (fun n => (N n).size z) atTop (𝓝 (W.size z)) :=
      (hiW.mollified_size_ae hW).filter_mono (ae_mono hm)
    have htK : ∀ᵐ z : SpaceTime ∂(σ.prod (volume : Measure Space)).restrict (cylinder j), z.1 ∈ K :=
      ae_restrict_of_ae (Measure.quasiMeasurePreserving_fst.ae (ae_restrict_mem measurableSet_Icc))
    filter_upwards [hsm,htK] with z hz hzt
    have he : W.size z = U.size z := by
      have hzi : z ∈ Prod.fst ⁻¹' I := Ioo_subset_Icc_self (hKsub hzt)
      simp only [W,Variables.size,Variables.extend,extendTime,indicator_of_mem hzi]
    simpa only [he] using hz
  · filter_upwards [smoothingKernel_inside_compact isCompact_Icc hJ hKJ,hD] with n hn hsD
    obtain ⟨hκ,hκK,_⟩ := smoothingKernel_properties n
    have hp := smooth_mollify hκ hκK hiW.p_loc
    have hψ := smooth_mollify hκ hκK hiW.potential_loc
    have hf : ContDiff ℝ ∞ (A n).potential := smooth_mollify hκ hκK hiO.potential_loc
    have hg := smooth_mollify hκ hκK hiV.potential_loc
    have hdS : ContDiff ℝ ∞ (D n).potential :=
      mollificationError_contDiff hκ hκK le_rfl hAs hWloc hAsLoc
    have hAS := hiO.mollified_sobolev hO n σ
    have hHS := hiV.mollified_sobolev hV n σ
    have hAdd : Variables.ofFields ((A n).p+(D n).p) ((A n).potential+(D n).potential) = A n + D n :=
      Variables.ofFields_add hf hdS
    have hSource : (Variables.ofFields ((A n).p+(D n).p) ((A n).potential+(D n).potential)).Sobolev σ :=
      hAdd.symm ▸ hAS.add hsD
    have hPDE (t : ℝ) (ht : t ∈ K) (x : Space) := weak_acoustic_mollify_split hJ.measurableSet W O V hd hdn hv'
      (sobolev_measure_mono Measure.restrict_le_self hW) hPJ hΨJ hWloc hiW.potential_loc hAvLoc hAsLoc
      hiO.potential_loc hiV.potential_loc hiO.p_loc hiV.p_loc hκ hκK (hn t ht) x
    have hestimate := hSmooth hab (c := d) (v := w) (p := (N n).p) (ψ := (N n).potential)
      (G := (A n).p+(D n).p) (H := (H n).p) (f := (A n).potential+(D n).potential) (g := (H n).potential)
      hd hdn hv' hp hψ (hf.add hdS) hg
      (fun t ht x => (hPDE t ht x).2.1) (fun t ht x => (hPDE t ht x).2.2)
      (fun t _ x => hval (t,x))
      (fun t ht x => by
        rw [(hEqJ (t,-x) (hKJ ht)).2,(hEqJ (t,x) (hKJ ht)).2]
        exact hodd t (hKsub ht) x)
      hderT hderX hmono hpos henv (fun t _ => hiW.mollified_trace hW n t)
      (hiW.kineticSliceNorm_mollified_peak_finite (K := K) measurableSet_Icc hU hU₂ hUo n)
      hSource hHS
    have hcost := mollified_source_costs_le measurableSet_Icc hF hZ hiO hiV n
    have hOrd : ordinaryNorm σ (A n+D n).kinetic ≤
        ordinaryNorm τ F.kinetic + ordinaryNorm τ (sourceError I n F).kinetic + ordinaryNorm σ (D n).kinetic := by
      apply ((A n).ordinary_kinetic_add_le (D n) hAS.kinetic_meas hsD.kinetic_meas).trans
      exact add_le_add_left ((lintegral_mono' hσ le_rfl).trans hcost.1) _
    have hWeighted : sourceNorm σ (H n).kinetic ≤ sourceNorm τ Z.kinetic + sourceNorm τ (sourceError I n Z).kinetic :=
      (sourceNorm_time_mono hσ _).trans hcost.2
    have hL : (⨆ t : K, (N n).kineticSliceNorm t) + localEnergy σ (N n).size ≤
        ENNReal.ofReal C * ((N n).kineticSliceNorm a +
          (ordinaryNorm σ (A n+D n).kinetic + sourceNorm σ (H n).kinetic)) := by
      rw [hAdd] at hestimate
      exact hestimate
    apply hL.trans
    apply mul_le_mul_right
    apply add_le_add_right
    refine (add_le_add hOrd hWeighted).trans_eq ?_
    dsimp only [err]
    ac_rfl
  · have hErr := (mixed_source_errors_zero measurableSet_Icc hF hZ ho hw).add hDlim
    rw [add_zero] at hErr
    have hR := (htrace a (left_mem_Icc.mpr hab)).add
      ((tendsto_const_nhds (x := ordinaryNorm τ F.kinetic + sourceNorm τ Z.kinetic)).add hErr)
    simpa only [Function.comp_def,add_zero] using
      ((ENNReal.continuous_const_mul ENNReal.ofReal_ne_top).tendsto _).comp hR

end ChaplyginBlowup.Acoustic
