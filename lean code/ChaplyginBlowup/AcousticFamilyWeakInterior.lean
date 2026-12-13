import ChaplyginBlowup.AcousticWindowEstimate
import ChaplyginBlowup.AcousticFamilyEnergyCurve
import ChaplyginBlowup.AcousticFamilySmoothLimit

/-! Mollify the weak equations and both parts of the source on an interior time interval, retaining the joint norms of the family. -/

noncomputable section

open Filter MeasureTheory Set
open scoped ENNReal ContDiff Topology

namespace ChaplyginBlowup.Acoustic
open ChaplyginBlowup.Dyadic Helmholtz

set_option maxHeartbeats 1500000 in
/-- All components use a common background, time window and mollification
scale. The constants in the estimate are chosen before the number of components. -/
theorem weak_family_energy_mixed_estimate_interior {cMin cMax ν : ℝ}
    (h₀ : 0 < cMin) (h₁ : cMin ≤ cMax) (hν : 0 ≤ ν) (hsub : ν < 1) :
    ∃ δ C : ℝ, 0 < δ ∧ 0 < C ∧
      ∀ {A : Type*} [Fintype A] [MeasurableSpace A] [MeasurableSingletonClass A] {T : ℝ} (U F Z : A → Variables ℝ)
      {c : SpaceTime → ℝ} {v : SpaceTime → Space} {B : ℝ → ℝ} {E : A → ℝ → EnergySpace},
      (∀ i, (U i).Sobolev (volume.restrict (Icc 0 T))) →
      (∀ i, (F i).Sobolev (volume.restrict (Icc 0 T))) →
      (∀ i, (Z i).Sobolev (volume.restrict (Icc 0 T))) →
      (∀ i, ContinuousOn (E i) (Icc 0 T)) →
      (∀ i t, t ∈ Icc 0 T → (fun x => (U i).kineticPair (t,x)) =ᵐ[volume] E i t) →
      ContDiffOn ℝ ∞ c (Ioo 0 T ×ˢ (univ : Set Space)) →
      ContDiffOn ℝ ∞ v (Ioo 0 T ×ˢ (univ : Set Space)) →
      (∀ i, WeakBalanceOn (Ioo 0 T) (U i).p
        (fun w => vectorFlux (c w) (v w) ((U i).q w) ((U i).p w)) ((F i).p+(Z i).p)) →
      (∀ i, WeakBalanceOn (Ioo 0 T) (U i).potential 0 (fun w =>
        scalarFlux (c w) (v w) ((U i).q w) ((U i).p w) + ((F i).potential+(Z i).potential) w)) →
      (∀ t ∈ Ioo 0 T, ∀ x, cMin ≤ c (t,x) ∧ c (t,x) ≤ cMax ∧ ‖v (t,x)‖ ≤ ν*c (t,x)) →
      (∀ t ∈ Ioo 0 T, ∀ x, v (t,-x) = -v (t,x)) →
      (∀ t ∈ Ioo 0 T, ∀ x, |timePartial c (t,x)| ≤ B ‖x‖ ∧ ‖fderiv ℝ v (t,x) (1,0)‖ ≤ B ‖x‖) →
      (∀ t ∈ Ioo 0 T, ∀ x, ‖fderiv ℝ (fun y => c (t,y)) x‖ ≤ B ‖x‖ ∧
        ‖fderiv ℝ (fun y => v (t,y)) x‖ ≤ B ‖x‖) →
      AntitoneOn B (Ioi 0) → (∀ r ∈ Ioi 0, 0 ≤ B r) →
      eLpNorm B 1 (volume.restrict (Ioi 0)) ≤ ENNReal.ofReal δ →
      ∀ {a b : ℝ}, 0 < a → a ≤ b → b < T →
        (⨆ t : Icc a b, familyKineticSliceNorm U t) +
          localEnergy (volume.restrict (Icc a b)) (componentNorm fun i => (U i).size) ≤
        ENNReal.ofReal C * (familyKineticSliceNorm U a +
          (ordinaryNorm (volume.restrict (Icc 0 T)) (familyKinetic F) +
            sourceNorm (volume.restrict (Icc 0 T)) (familyKinetic Z))) := by
  obtain ⟨δ,C,hδ,hC,hSmooth⟩ := smooth_family_energy_mixed_estimate h₀ h₁ hν hsub
  refine ⟨δ,C,hδ,hC,?_⟩
  intro A _ _ _ T U F Z c v B E hU hF hZ hE hrep hc hv hP hΨ hcoeff hodd htD hxD hmono hpos henv a b ha hab hb
  let I := Icc (0:ℝ) T
  let K := Icc a b
  let τ := (volume : Measure ℝ).restrict I
  let σ := (volume : Measure ℝ).restrict K
  have hKsub : K ⊆ Ioo 0 T := fun t ht => ⟨ha.trans_le ht.1,ht.2.trans_lt hb⟩
  have hσ : σ ≤ τ := Measure.restrict_mono_set volume (hKsub.trans Ioo_subset_Icc_self)
  let : IsFiniteMeasure τ := isFiniteMeasure_restrict.mpr isCompact_Icc.measure_ne_top
  let : IsFiniteMeasure σ := isFiniteMeasure_restrict.mpr isCompact_Icc.measure_ne_top
  change (⨆ t : K, familyKineticSliceNorm U t) + localEnergy σ (componentNorm fun i => (U i).size) ≤
    ENNReal.ofReal C * (familyKineticSliceNorm U a + (ordinaryNorm τ (familyKinetic F) + sourceNorm τ (familyKinetic Z)))
  have hC₀ : ENNReal.ofReal C ≠ 0 := (ENNReal.ofReal_pos.mpr hC).ne'
  by_cases ho : ordinaryNorm τ (familyKinetic F) = ⊤
  · simp [ho,hC₀]
  by_cases hw : sourceNorm τ (familyKinetic Z) = ⊤
  · simp [hw,hC₀]
  have ho_i (i : A) : ordinaryNorm τ (F i).kinetic ≠ ⊤ :=
    ne_top_of_le_ne_top ho (ordinaryNorm_le_componentNorm τ (fun j => (F j).kinetic) i)
  have hw_i (i : A) : sourceNorm τ (Z i).kinetic ≠ ⊤ :=
    ne_top_of_le_ne_top hw (sourceNorm_le_componentNorm τ (fun j => (Z j).kinetic) i)
  have energy (i : A) := energyCurve_integrable isCompact_Icc (hU i) (hE i) (hrep i)
  let W (i : A) := (U i).extend I
  let O (i : A) := (F i).extend I
  let V (i : A) := (Z i).extend I
  have hiW (i : A) := (hU i).ordinary_mollifiable measurableSet_Icc (energy i).1
  have hiO (i : A) := (hF i).ordinary_mollifiable measurableSet_Icc (ho_i i)
  have hiV (i : A) := (hZ i).weighted_mollifiable measurableSet_Icc (hw_i i)
  have hW (i : A) := (hU i).extend_time measurableSet_Icc
  have hO (i : A) := (hF i).extend_time measurableSet_Icc
  have hV (i : A) := (hZ i).extend_time measurableSet_Icc
  have hW₂ (i : A) := kineticPair_memLp_imp_prod (energy i).2
  have hWloc (i : A) := (hW₂ i).locallyIntegrable (by norm_num : (1:ℝ≥0∞) ≤ 2)
  obtain ⟨d,w,J,Lc,Lv,hJ,hKJ,hJI,ed,ew,hd,hv',ld,lv,hval⟩ :=
    acoustic_background_window ha hab hb h₀ h₁ hν hc hv hcoeff htD hxD hmono
  have hdn (z : SpaceTime) : d z ≠ 0 := (h₀.trans_le (hval z).1).ne'
  obtain ⟨La,Lb,Ma,Mb,la,lb,ba,bb⟩ := acoustic_fluxMaps_bounded_lipschitz h₀
    (fun z => ⟨(hval z).1,(hval z).2.1⟩)
    (fun z => (hval z).2.2.trans (mul_le_mul_of_nonneg_left (hval z).2.1 hν)) ld lv
  have hAv := vectorFluxMap_contDiff hd hdn hv'
  have hAs := scalarFluxMap_contDiff hd hv'
  have hAvLoc (i : A) : LocallyIntegrable (fun z => vectorFlux (d z) (w z) ((W i).q z) ((W i).p z)) volume :=
    (field_action_memLp hAv.continuous (hW₂ i) ((norm_nonneg _).trans (ba 0)) ba).locallyIntegrable (by norm_num)
  have hAsLoc (i : A) : LocallyIntegrable (fun z => scalarFlux (d z) (w z) ((W i).q z) ((W i).p z)) volume :=
    (field_action_memLp hAs.continuous (hW₂ i) ((norm_nonneg _).trans (bb 0)) bb).locallyIntegrable (by norm_num)
  have hEqJ (z : SpaceTime) (hz : z.1 ∈ J) : d z = c z ∧ w z = v z :=
    ⟨ed ⟨hz,trivial⟩,ew ⟨hz,trivial⟩⟩
  have hpq (i : A) := weak_acoustic_extend_time (J := I) Ioo_subset_Icc_self (U i) (hP i) (hΨ i)
  have hPJ (i : A) : WeakBalanceOn J (W i).p (fun z => vectorFlux (d z) (w z) ((W i).q z) ((W i).p z))
      ((O i).p+(V i).p) := by
    apply (weakBalance_restrict (hpq i).1 hJI).congr_time (fun _ _ => rfl)
    · intro z hz
      obtain ⟨a₁,a₂⟩ := hEqJ z hz
      change vectorFlux (c z) (v z) ((W i).q z) ((W i).p z) = vectorFlux (d z) (w z) ((W i).q z) ((W i).p z)
      rw [a₁,a₂]
    · intro z _
      exact congrFun (extendTime_add I (F i).p (Z i).p) z
  have hΨJ (i : A) : WeakBalanceOn J (W i).potential 0 (fun z => scalarFlux (d z) (w z) ((W i).q z) ((W i).p z) +
      ((O i).potential+(V i).potential) z) := by
    apply (weakBalance_restrict (hpq i).2 hJI).congr_time (fun _ _ => rfl) (fun _ _ => rfl)
    intro z hz
    obtain ⟨a₁,a₂⟩ := hEqJ z hz
    change scalarFlux (c z) (v z) ((W i).q z) ((W i).p z) + extendTime I ((F i).potential+(Z i).potential) z =
      scalarFlux (d z) (w z) ((W i).q z) ((W i).p z) + ((O i).potential+(V i).potential) z
    rw [a₁,a₂,extendTime_add I (F i).potential (Z i).potential]
    rfl
  let N (n : ℕ) (i : A) := (W i).mollified n
  let P (n : ℕ) (i : A) := (O i).mollified n
  let D (n : ℕ) (i : A) := commutatorSource n d w (W i)
  let H (n : ℕ) (i : A) := (V i).mollified n
  let err (n : ℕ) := ((∑ i, ordinaryNorm τ (sourceError I n (F i)).kinetic) +
    ∑ i, sourceNorm τ (sourceError I n (Z i)).kinetic) + ∑ i, ordinaryNorm σ (D n i).kinetic
  let R (n : ℕ) := ENNReal.ofReal C * (familyKineticSliceNorm (N n) a +
    ((ordinaryNorm τ (familyKinetic F) + sourceNorm τ (familyKinetic Z)) + err n))
  have comm (i : A) := commutatorSource_eventually_sobolev (Measure.restrict_le_self (s := K)) (W i)
    hd hdn hv' (hW₂ i) la lb ba bb
  have hD : ∀ᶠ n in atTop, ∀ i, (D n i).Sobolev σ :=
    eventually_all.mpr (fun i => (comm i).1)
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
  have htN (n : ℕ) (i : A) (t : ℝ) : EnergyTraceAt (N n i) t :=
    (hiW i).mollified_trace (hW i) n t
  have htrace (t : ℝ) (ht : t ∈ K) :
      Tendsto (fun n => familyKineticSliceNorm (N n) t) atTop (𝓝 (familyKineticSliceNorm U t)) := by
    apply familyKineticSliceNorm_tendsto (fun n i => kinetic_slice_meas_of_trace (htN n i t))
      (fun i => kinetic_slice_meas_of_pair (hrep i t (Ioo_subset_Icc_self (hKsub ht))))
    intro i
    exact (hiW i).kineticSliceNorm_mollified_limit measurableSet_Icc (hU i) (energy i).2 (hrep i)
      (mem_of_superset (Ioo_mem_nhds (hKsub ht).1 (hKsub ht).2) Ioo_subset_Icc_self)
      (hE i t (Ioo_subset_Icc_self (hKsub ht)))
  apply family_mixed_bound_of_limit U N R
  · intro n i
    exact ((hiW i).mollified_sobolev (hW i) n σ).size_meas
  · exact fun t => htrace t t.property
  · intro j
    have hm : (σ.prod (volume : Measure Space)).restrict (cylinder j) ≤ (volume : Measure SpaceTime) :=
      Measure.restrict_le_self.trans (Measure.prod_mono Measure.restrict_le_self le_rfl)
    have htK : ∀ᵐ z : SpaceTime ∂(σ.prod (volume : Measure Space)).restrict (cylinder j), z.1 ∈ K :=
      ae_restrict_of_ae (Measure.quasiMeasurePreserving_fst.ae (ae_restrict_mem measurableSet_Icc))
    apply ae_all_iff.mpr
    intro i
    filter_upwards [((hiW i).mollified_size_ae (hW i)).filter_mono (ae_mono hm),htK] with z hz hzt
    have he : (W i).size z = (U i).size z := by
      have hzi : z ∈ Prod.fst ⁻¹' I := Ioo_subset_Icc_self (hKsub hzt)
      simp only [W,Variables.size,Variables.extend,extendTime,indicator_of_mem hzi]
    change Tendsto (fun n => (N n i).size z) atTop (𝓝 ((W i).size z)) at hz
    rwa [he] at hz
  · filter_upwards [smoothingKernel_inside_compact isCompact_Icc hJ hKJ,hD] with n hn hsD
    obtain ⟨hκ,hκK,_⟩ := smoothingKernel_properties n
    have hp (i : A) : ContDiff ℝ ∞ (N n i).p := smooth_mollify hκ hκK (hiW i).p_loc
    have hψ (i : A) : ContDiff ℝ ∞ (N n i).potential := smooth_mollify hκ hκK (hiW i).potential_loc
    have hf (i : A) : ContDiff ℝ ∞ (P n i).potential := smooth_mollify hκ hκK (hiO i).potential_loc
    have hg (i : A) : ContDiff ℝ ∞ (H n i).potential := smooth_mollify hκ hκK (hiV i).potential_loc
    have hdS (i : A) : ContDiff ℝ ∞ (D n i).potential :=
      mollificationError_contDiff hκ hκK le_rfl hAs (hWloc i) (hAsLoc i)
    have hPS (i : A) := (hiO i).mollified_sobolev (hO i) n σ
    have hHS (i : A) := (hiV i).mollified_sobolev (hV i) n σ
    have hAdd (i : A) : Variables.ofFields ((P n i).p+(D n i).p) ((P n i).potential+(D n i).potential) = P n i + D n i :=
      Variables.ofFields_add (hf i) (hdS i)
    have hSource (i : A) : (Variables.ofFields ((P n i).p+(D n i).p) ((P n i).potential+(D n i).potential)).Sobolev σ :=
      (hAdd i).symm ▸ (hPS i).add (hsD i)
    have hPDE (i : A) (t : ℝ) (ht : t ∈ K) (x : Space) := weak_acoustic_mollify_split hJ.measurableSet
      (W i) (O i) (V i) hd hdn hv' (sobolev_measure_mono Measure.restrict_le_self (hW i))
      (hPJ i) (hΨJ i) (hWloc i) (hiW i).potential_loc (hAvLoc i) (hAsLoc i) (hiO i).potential_loc
      (hiV i).potential_loc (hiO i).p_loc (hiV i).p_loc hκ hκK (hn t ht) x
    have hnPeak : (⨆ t : K, familyKineticSliceNorm (N n) t) ≠ ⊤ :=
      familyKineticSliceNorm_peak_finite (fun i t => kinetic_slice_meas_of_trace (htN n i t))
        (fun i => (hiW i).kineticSliceNorm_mollified_peak_finite (K := K) measurableSet_Icc
          (hU i) (energy i).2 (energy i).1 n)
    have hestimate := hSmooth hab (c := d) (v := w) (p := fun i => (N n i).p) (ψ := fun i => (N n i).potential)
      (G := fun i => (P n i).p+(D n i).p) (H := fun i => (H n i).p)
      (f := fun i => (P n i).potential+(D n i).potential) (g := fun i => (H n i).potential)
      hd hdn hv' hp hψ (fun i => (hf i).add (hdS i)) hg
      (fun i t ht x => (hPDE i t ht x).2.1) (fun i t ht x => (hPDE i t ht x).2.2)
      (fun t _ x => hval (t,x))
      (fun t ht x => by
        rw [(hEqJ (t,-x) (hKJ ht)).2,(hEqJ (t,x) (hKJ ht)).2]
        exact hodd t (hKsub ht) x)
      hderT hderX hmono hpos henv (fun i t _ => htN n i t) hnPeak hSource hHS
    have hcost := mollified_family_source_costs_le measurableSet_Icc hF hZ hiO hiV n
    have hOrd : ordinaryNorm σ (familyKinetic (fun i => P n i+D n i)) ≤
        ordinaryNorm τ (familyKinetic F) + (∑ i, ordinaryNorm τ (sourceError I n (F i)).kinetic) +
          ∑ i, ordinaryNorm σ (D n i).kinetic := by
      apply (ordinary_familyKinetic_add_le (P n) (D n) (componentNorm_meas fun i => (hPS i).kinetic_meas)
        (componentNorm_meas fun i => (hsD i).kinetic_meas)).trans
      exact add_le_add ((lintegral_mono' hσ le_rfl).trans hcost.1)
        (ordinaryNorm_componentNorm_le_sum σ _ (fun i => (hsD i).kinetic_meas))
    have hWeighted : sourceNorm σ (familyKinetic (H n)) ≤ sourceNorm τ (familyKinetic Z) +
        ∑ i, sourceNorm τ (sourceError I n (Z i)).kinetic :=
      (sourceNorm_time_mono hσ _).trans hcost.2
    have hL : (⨆ t : K, familyKineticSliceNorm (N n) t) + localEnergy σ (componentNorm fun i => (N n i).size) ≤
        ENNReal.ofReal C * (familyKineticSliceNorm (N n) a +
          (ordinaryNorm σ (familyKinetic (fun i => P n i+D n i)) + sourceNorm σ (familyKinetic (H n)))) := by
      change (⨆ t : K, familyKineticSliceNorm (N n) t) + localEnergy σ (componentNorm fun i => (N n i).size) ≤
        ENNReal.ofReal C * (familyKineticSliceNorm (N n) a +
          (ordinaryNorm σ (familyKinetic (fun i =>
            Variables.ofFields ((P n i).p+(D n i).p) ((P n i).potential+(D n i).potential))) +
            sourceNorm σ (familyKinetic (H n)))) at hestimate
      rw [show (fun i => Variables.ofFields ((P n i).p+(D n i).p) ((P n i).potential+(D n i).potential)) =
        (fun i => P n i+D n i) from funext hAdd] at hestimate
      exact hestimate
    apply hL.trans
    apply mul_le_mul_right
    apply add_le_add_right
    refine (add_le_add hOrd hWeighted).trans_eq ?_
    dsimp only [err]
    ac_rfl
  · have heS : Tendsto (fun n => ∑ i, (ordinaryNorm τ (sourceError I n (F i)).kinetic +
        sourceNorm τ (sourceError I n (Z i)).kinetic)) atTop (𝓝 0) := by
      simpa only [Finset.sum_const_zero] using tendsto_finsetSum Finset.univ (fun i _ =>
        mixed_source_errors_zero measurableSet_Icc (hF i) (hZ i) (ho_i i) (hw_i i))
    have heD : Tendsto (fun n => ∑ i, ordinaryNorm σ (D n i).kinetic) atTop (𝓝 0) := by
      simpa only [Finset.sum_const_zero] using tendsto_finsetSum Finset.univ (fun i _ => (comm i).2)
    have he : Tendsto err atTop (𝓝 0) := by
      simpa only [err,Finset.sum_add_distrib,add_zero] using heS.add heD
    have hR := (htrace a (left_mem_Icc.mpr hab)).add
      ((tendsto_const_nhds (x := ordinaryNorm τ (familyKinetic F) + sourceNorm τ (familyKinetic Z))).add he)
    simpa only [Function.comp_def,add_zero] using
      ((ENNReal.continuous_const_mul ENNReal.ofReal_ne_top).tendsto _).comp hR

end ChaplyginBlowup.Acoustic
