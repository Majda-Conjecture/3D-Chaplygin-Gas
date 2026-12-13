import ChaplyginBlowup.AcousticTimeSlab
import ChaplyginBlowup.AcousticSourceWork
import ChaplyginBlowup.MorawetzPositive

/-! After integration in time, use the signed difference of the endpoint momenta to bound the nonnegative volume and surface terms. -/
noncomputable section
open Set MeasureTheory Filter
open scoped ENNReal ContDiff RealInnerProductSpace
namespace ChaplyginBlowup.Acoustic

private theorem integrable_compact_slab (a b : ℝ) {u : SpaceTime → ℝ} (hu : Continuous u)
    {K : Set Space} (hK : IsCompact K) (hs : ∀ t x, x ∉ K → u (t,x) = 0) :
    Integrable u ((volume.restrict (Icc a b)).prod volume) := by
  let τ := (volume : Measure ℝ).restrict (Icc a b)
  let S : Set SpaceTime := univ ×ˢ K
  have hm : MeasurableSet S := MeasurableSet.univ.prod hK.measurableSet
  have hi : IntegrableOn u S (τ.prod volume) := by
    unfold IntegrableOn
    dsimp only [S]
    rw [← Measure.prod_restrict,Measure.restrict_univ,Measure.prod_restrict]
    exact hu.continuousOn.integrableOn_compact (isCompact_Icc.prod hK)
  have he : S.indicator u = u := by
    funext z
    by_cases hx : z.2 ∈ K
    · exact indicator_of_mem (show z ∈ S from ⟨mem_univ _,hx⟩) _
    · rw [indicator_of_notMem (show z ∉ S from fun h => hx h.2)]
      exact (hs z.1 z.2 hx).symm
  rw [← he]
  exact (integrable_indicator_iff hm).mpr hi

private theorem radialBulk_abs {R : ℝ} (hR : 0 < R) (a b p : ℝ) (x q : Space) :
    |radialBulk R a b p x q| ≤ (|b| * p^2+|a| * ‖q‖^2)/R := by
  rw [radialBulk_eq hR]
  by_cases hr : R < ‖x‖
  · rw [if_pos hr,abs_mul,abs_div,abs_of_nonneg (norm_nonneg x),abs_of_nonneg (sq_nonneg ‖tangentialPart x q‖),
      div_mul_eq_mul_div]
    have hq := (tangentialPart_sq (norm_pos_iff.mp (hR.trans hr)) q).trans_le
      (sub_le_self _ (div_nonneg (sq_nonneg _) (sq_nonneg _)))
    exact div_le_div₀ (by positivity)
      ((mul_le_mul_of_nonneg_left hq (abs_nonneg a)).trans (le_add_of_nonneg_left (by positivity))) hR hr.le
  · rw [if_neg hr,abs_div,abs_of_nonneg (by positivity : 0 ≤ 2*R)]
    apply div_le_div₀ (by positivity) _ hR (by linarith)
    refine (abs_add_le (b*p^2) (a*‖q‖^2)).trans_eq ?_
    rw [abs_mul b (p^2),abs_mul a (‖q‖^2),abs_of_nonneg (sq_nonneg p),abs_of_nonneg (sq_nonneg ‖q‖)]

private theorem radialBulk_pos {R : ℝ} (hR : 0 < R) {c : ℝ} (hc : 0 < c) (p : ℝ) (x q : Space) :
    0 ≤ radialBulk R c⁻¹ (c^3) p x q := by
  rw [radialBulk_eq hR]
  split <;> positivity

variable {I : Set ℝ} {c p ψ f G : SpaceTime → ℝ} {v : SpaceTime → Space}

private theorem bulk_integrable (h : CompactAcousticOn I c p ψ f G v) (a b : ℝ) {R : ℝ} (hR : 0 < R) :
    Integrable (fun z : SpaceTime => radialBulk R (c z)⁻¹ ((c z)^3) (p z) z.2 (spatialGradient ψ z))
      ((volume.restrict (Icc a b)).prod volume) := by
  let A (z : SpaceTime) := (|(c z)^3| * (p z)^2 + |(c z)⁻¹| * ‖spatialGradient ψ z‖^2)/R
  have hq := (smooth_spatialGradient h.potential).continuous
  have hc := h.sound.continuous
  have hm : Continuous A := ((((hc.pow 3).abs.mul (h.pressure.continuous.pow 2)).add
    ((hc.inv₀ h.nonzero).abs.mul (hq.norm.pow 2))).div_const R)
  obtain ⟨K,hK,hs⟩ := h.support
  have hi : Integrable A ((volume.restrict (Icc a b)).prod volume) := by
    apply integrable_compact_slab a b hm hK
    intro s x hx
    obtain ⟨hp,hg⟩ := compact_fields_zero h.potential hs s hx
    simp [A,hp,hg]
  apply hi.mono' _ (Eventually.of_forall fun z => radialBulk_abs hR _ _ _ _ _)
  let w (z : SpaceTime) := radialWeight R z.2
  let g (z : SpaceTime) := weightGradient R z.2
  have hw : Measurable w := ((radialWeight_lipschitz hR).continuous.measurable.comp measurable_snd)
  have hg : Measurable g := (weightGradient_measurable R).comp measurable_snd
  have innerMeas {u v : SpaceTime → Space} (mu : Measurable u) (mv : Measurable v) :
      Measurable (fun z => ⟪u z,v z⟫) := continuous_inner.measurable.comp (mu.prodMk mv)
  change AEStronglyMeasurable (fun z : SpaceTime =>
    (w z + ⟪g z,z.2⟫)/2*((c z)^3)*(p z)^2 +
    (w z - ⟪g z,z.2⟫)/2*(c z)⁻¹*‖spatialGradient ψ z‖^2 +
    (c z)⁻¹*⟪g z,spatialGradient ψ z⟫*⟪z.2,spatialGradient ψ z⟫) _
  have hp := h.pressure.continuous.measurable
  exact (((((hw.add (innerMeas hg measurable_snd)).div_const _).mul (hc.measurable.pow_const 3)).mul (hp.pow_const 2)).add
    ((((hw.sub (innerMeas hg measurable_snd)).div_const _).mul hc.measurable.inv).mul (hq.measurable.norm.pow_const 2)) |>.add
    ((hc.measurable.inv.mul (innerMeas hg hq.measurable)).mul (innerMeas measurable_snd hq.measurable))).aestronglyMeasurable

/-- Integrating the signed radial identity controls both positive costs by the
two endpoint momenta and the two physical error densities. No total variation
of the momentum in time occurs. -/
theorem CompactAcousticOn.positive_costs (h : CompactAcousticOn I c p ψ f G v)
    {a b R : ℝ} (hab : a ≤ b) (hI : Icc a b ⊆ I) (hR : 0 < R)
    (hc : ∀ t ∈ Icc a b, ∀ x, 0 < c (t,x)) :
    let τ := volume.restrict (Icc a b)
    let U := Variables.ofFields p ψ
    bulkMass τ R c U + surfaceMass τ R c U ≤
      ‖radialMomentum R p ψ a‖ₑ+‖radialMomentum R p ψ b‖ₑ+
      ∫⁻ t, ∫⁻ x, (‖morawetzRemainder R (fun y => c (t,y)) (fun y => p (t,y)) (fun y => ψ (t,y))
        (fun y => v (t,y)) x‖ₑ + ‖momentumWork R U (Variables.ofFields G f) (t,x)‖ₑ) ∂volume ∂τ := by
  intro τ U
  let k : ℝ := 1/(2*R^2)
  have hk : 0 < k := by dsimp only [k]; positivity
  let B (z : SpaceTime) := radialBulk R (c z)⁻¹ ((c z)^3) (p z) z.2 (spatialGradient ψ z)
  let S (z : SpaceTime) := (c z)⁻¹*(ψ z)^2
  let s (t : ℝ) := k*∫ x, S (t,x) ∂surfaceMeasure R
  let r (z : SpaceTime) := morawetzRemainder R (fun x => c (z.1,x)) (fun x => p (z.1,x)) (fun x => ψ (z.1,x))
    (fun x => v (z.1,x)) z.2
  let w := momentumWork R U (Variables.ofFields G f)
  let rate := momentumRateOn R c p ψ f G v
  let b₀ (t : ℝ) := ∫ x, B (t,x)
  let V (t : ℝ) := morawetzVolumeRate R (fun x => c (t,x)) (fun x => p (t,x)) (fun x => ψ (t,x))
    (fun x => f (t,x)) (fun x => G (t,x)) (fun x => v (t,x))
  let : IsFiniteMeasure (surfaceMeasure R) := Measure.smul_finite _ ENNReal.ofReal_ne_top
  have tmem : ∀ᵐ t ∂τ, t ∈ Icc a b := ae_restrict_mem (μ := volume) measurableSet_Icc
  have hBm : Integrable B (τ.prod volume) := bulk_integrable h a b hR
  have hB₀ : 0 ≤ᵐ[τ.prod volume] B := (Measure.quasiMeasurePreserving_fst.ae tmem).mono (fun z hz =>
    radialBulk_pos hR (hc z.1 hz z.2) _ _ _)
  have hB : bulkMass τ R c U = ENNReal.ofReal (∫ t, b₀ t ∂τ) := by
    rw [← integral_prod B hBm,ofReal_integral_eq_lintegral_ofReal hBm hB₀]
    apply lintegral_congr
    intro z
    rw [show B z = radialBulk R (c z)⁻¹ ((c z)^3) (p z) z.2 (gradient (fun y => ψ (z.1,y)) z.2) by
      dsimp only [B]; rw [spatialGradient_slice (h.potential.differentiable (by simp) z)]]
    rfl
  have hscont : Continuous S := ((h.sound.continuous.inv₀ h.nonzero).mul (h.potential.continuous.pow 2))
  obtain ⟨K,hK,hs⟩ := h.support
  have hS₀ (t : ℝ) (x : Space) (hx : x ∉ K) : S (t,x) = 0 := by
    have hz : ψ (t,x) = 0 := Function.notMem_support.mp (fun hz => hx (hs t (.inr (subset_tsupport _ hz))))
    simp [S,hz]
  have heS (t : ℝ) : (∫ x in K, S (t,x) ∂surfaceMeasure R) = ∫ x, S (t,x) ∂surfaceMeasure R :=
    setIntegral_eq_integral_of_forall_compl_eq_zero (hS₀ t)
  have hs' : Continuous s := by
    change Continuous (fun t : ℝ => k*∫ x, S (t,x) ∂surfaceMeasure R)
    simp_rw [← heS]
    exact continuous_const.mul (continuous_parametric_integral_of_continuous (f := fun t x => S (t,x)) hscont hK)
  have hsi : Integrable s τ := hs'.continuousOn.integrableOn_compact isCompact_Icc
  have sPos : 0 ≤ᵐ[τ] s := tmem.mono fun t ht => mul_nonneg hk.le (integral_nonneg (fun x =>
    mul_nonneg (inv_nonneg.mpr (hc t ht x).le) (sq_nonneg _)))
  have hsk : ENNReal.ofReal k = (2*ENNReal.ofReal (R^2))⁻¹ := by
    rw [show k = (2*R^2)⁻¹ by simp [k],ENNReal.ofReal_inv_of_pos (by positivity),ENNReal.ofReal_mul (by norm_num)]
    norm_num
  have hS : surfaceMass τ R c U = ENNReal.ofReal (∫ t, s t ∂τ) := by
    rw [surfaceMass_time τ hR h.sound.continuous.measurable h.potential.continuous.measurable,
      ofReal_integral_eq_lintegral_ofReal hsi sPos]
    apply lintegral_congr_ae
    filter_upwards [tmem] with t ht
    have cpt : HasCompactSupport (fun x => S (t,x)) :=
      hK.of_isClosed_subset (isClosed_tsupport _) (closure_minimal (fun x hx => by_contra fun hn => hx (hS₀ t x hn)) hK.isClosed)
    have hi : Integrable (fun x => S (t,x)) (surfaceMeasure R) :=
      (hscont.comp (continuous_const.prodMk continuous_id)).integrable_of_hasCompactSupport cpt
    change _ = ENNReal.ofReal (k*∫ x, S (t,x) ∂surfaceMeasure R)
    rw [ENNReal.ofReal_mul hk.le,hsk,ofReal_integral_eq_lintegral_ofReal hi (Eventually.of_forall (fun x =>
      mul_nonneg (inv_nonneg.mpr (hc t ht x).le) (sq_nonneg _)))]
    rfl
  have hI' := (h.slab_balances hab hI hR).2.2
  have hb₀ : Integrable b₀ τ := hBm.integral_prod_left
  have hsplit : (fun t => rate t+b₀ t+s t) =ᵐ[τ] fun t => ∫ x, r (t,x)+w (t,x) := by
    filter_upwards [tmem,hBm.prod_right_ae] with t ht hiB
    have hπ := h.pressure_eq t (hI ht)
    have hψ := h.potential_eq t (hI ht)
    have eqQ (x : Space) := spatialGradient_slice (h.potential.differentiable (by simp) (t,x))
    simp only [eqQ] at hπ hψ
    have sl : ContDiff ℝ ∞ (fun x : Space => (t,x)) := contDiff_const.prodMk contDiff_id
    have hiV : Integrable (V t) volume := (smooth_morawetz hR h.pressure h.potential hK
      (fun t _ hx => hs t (.inl (subset_tsupport _ hx))) t
      (hK.of_isClosed_subset (isClosed_tsupport _) (fun _ hx => hs t (.inr hx)))
      (h.sound.comp sl) (fun x => h.nonzero (t,x)) (h.velocity.comp sl) (h.source_differentiable (hI ht)) hπ hψ).1
    change ((∫ x, V t x)-s t) + (∫ x, B (t,x))+s t = _
    rw [sub_add_eq_add_sub,sub_add_cancel,← integral_add hiV hiB]
    apply integral_congr_ae
    apply Eventually.of_forall
    intro x
    change V t x + B (t,x) = r (t,x)+momentumWork R (.ofFields p ψ) (.ofFields G f) (t,x)
    rw [momentumWork_ofFields]
    simp only [V,morawetzVolumeRate,B,eqQ,r]
    ring
  have hrate : Integrable rate τ := hI'.1
  have hrs : (∫ t, rate t ∂τ) = radialMomentum R p ψ b-radialMomentum R p ψ a := hI'.2
  have hrb : Integrable (fun t => rate t+b₀ t) τ := hrate.add hb₀
  have hei := integral_congr_ae hsplit
  rw [integral_add hrb hsi,integral_add hrate hb₀,hrs] at hei
  have nonnegB : 0 ≤ ∫ t, b₀ t ∂τ := by rw [← integral_prod B hBm]; exact integral_nonneg_of_ae hB₀
  rw [hB,hS,← ENNReal.ofReal_add nonnegB (integral_nonneg_of_ae sPos)]
  let i := radialMomentum R p ψ
  let e := ∫ t, ∫ x, r (t,x)+w (t,x) ∂volume ∂τ
  have bound : (∫ t, b₀ t ∂τ)+(∫ t, s t ∂τ) ≤ |i a|+|i b|+|e| := by
    change i b-i a + _ + _ = e at hei
    linarith only [hei,le_abs_self (i a),neg_le_abs (i b),le_abs_self e]
  have h' := ENNReal.ofReal_le_ofReal bound
  rw [ENNReal.ofReal_add (add_nonneg (abs_nonneg _) (abs_nonneg _)) (abs_nonneg _),
    ENNReal.ofReal_add (abs_nonneg _) (abs_nonneg _)] at h'
  simp only [← Real.norm_eq_abs,ofReal_norm] at h'
  apply h'.trans
  apply add_le_add_right
  exact (enorm_integral_le_lintegral_enorm _).trans (lintegral_mono (fun t =>
    (enorm_integral_le_lintegral_enorm _).trans (lintegral_mono (fun x => enorm_add_le _ _))))

end ChaplyginBlowup.Acoustic
