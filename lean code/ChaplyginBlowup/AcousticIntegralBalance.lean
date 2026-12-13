import ChaplyginBlowup.MomentumTime
import ChaplyginBlowup.TestSobolev

/-! Differentiate the spatial integral of the energy using the two forced equations and the spatial partial derivatives of ψ. -/
noncomputable section
open Set Filter MeasureTheory
open scoped ContDiff RealInnerProductSpace
namespace ChaplyginBlowup.Acoustic

private def spatialRiesz : (SpaceTime →L[ℝ] ℝ) →L[ℝ] Space :=
  (InnerProductSpace.toDual ℝ Space).symm.toContinuousLinearEquiv.toContinuousLinearMap.comp
    ((ContinuousLinearMap.compL ℝ Space SpaceTime ℝ).flip (ContinuousLinearMap.inr ℝ ℝ Space))

def spatialGradient (u : SpaceTime → ℝ) (z : SpaceTime) : Space := spatialRiesz (fderiv ℝ u z)

theorem spatialGradient_slice {u : SpaceTime → ℝ} {t : ℝ} {x : Space}
    (hu : DifferentiableAt ℝ u (t,x)) : spatialGradient u (t,x) = gradient (fun y => u (t,y)) x := by
  have h : HasFDerivAt (fun y => u (t,y))
      ((fderiv ℝ u (t,x)).comp (ContinuousLinearMap.inr ℝ ℝ Space)) x :=
    hu.hasFDerivAt.comp x (hasFDerivAt_prodMk_right t x)
  rw [gradient,h.fderiv]
  rfl

theorem smooth_spatialGradient {u : SpaceTime → ℝ} (hu : ContDiff ℝ ∞ u) :
    ContDiff ℝ ∞ (spatialGradient u) :=
  spatialRiesz.contDiff.comp (hu.fderiv_right (m := ∞) (by simp))

theorem spatialGradient_time_derivative {u : SpaceTime → ℝ} (hu : ContDiff ℝ ∞ u) (t : ℝ) (x : Space) :
    HasDerivAt (fun s => spatialGradient u (s,x)) (spatialGradient (timePartial u) (t,x)) t := by
  let D := fderiv ℝ u
  have hd := (hu.fderiv_right (m := ∞) (by simp)).differentiable (by simp) (t,x)
  have h := spatialRiesz.hasFDerivAt.comp_hasDerivAt t (slice_derivative hd)
  apply h.congr_deriv
  apply (InnerProductSpace.toDual ℝ Space).injective
  have eval (L : SpaceTime →L[ℝ] ℝ) : (InnerProductSpace.toDual ℝ Space) (spatialRiesz L) =
      L.comp (ContinuousLinearMap.inr ℝ ℝ Space) :=
    (InnerProductSpace.toDual ℝ Space).apply_symm_apply _
  rw [eval,spatialGradient,eval]
  ext e
  change fderiv ℝ D (t,x) (1,0) (0,e) = fderiv ℝ (fun z => D z (1,0)) (t,x) (0,e)
  have ht : fderiv ℝ (fun z => D z (1,0)) (t,x) (0,e) = fderiv ℝ D (t,x) (0,e) (1,0) := by
    rw [fderiv_clm_apply hd (differentiableAt_const _)]
    simp [D]
  rw [ht]
  have hf (n : ℕ) : ContDiff ℝ n u := hu.of_le (mod_cast le_top)
  exact ((hf 2).contDiffAt.isSymmSndFDerivAt (by simp)).eq _ _

def energyDensity (c p ψ : SpaceTime → ℝ) (v : SpaceTime → Space) (z : SpaceTime) : ℝ :=
  energy (c z) (v z) (spatialGradient ψ z) (p z)

def totalEnergy (c p ψ : SpaceTime → ℝ) (v : SpaceTime → Space) (t : ℝ) : ℝ :=
  ∫ x : Space, energyDensity c p ψ v (t,x)

theorem energyDensity_contDiff {k : WithTop ℕ∞} {c p ψ : SpaceTime → ℝ} {v : SpaceTime → Space}
    (hk : k ≤ ∞) (hc : ContDiff ℝ k c) (hc₀ : ∀ z, c z ≠ 0) (hp : ContDiff ℝ k p)
    (hψ : ContDiff ℝ ∞ ψ) (hv : ContDiff ℝ k v) : ContDiff ℝ k (energyDensity c p ψ v) := by
  have hq := (smooth_spatialGradient hψ).of_le hk
  exact contDiff_const.mul ((((hc.inv hc₀).mul (hq.norm_sq ℝ)).add ((hc.pow 3).mul (hp.pow 2))).sub
    ((contDiff_const.mul hp).mul (hv.inner ℝ hq)))

theorem smooth_energyDensity {c p ψ : SpaceTime → ℝ} {v : SpaceTime → Space}
    (hc : ContDiff ℝ ∞ c) (hc₀ : ∀ z, c z ≠ 0) (hp : ContDiff ℝ ∞ p)
    (hψ : ContDiff ℝ ∞ ψ) (hv : ContDiff ℝ ∞ v) : ContDiff ℝ ∞ (energyDensity c p ψ v) :=
  energyDensity_contDiff le_rfl hc hc₀ hp hψ hv

theorem compact_fields_zero {p ψ : SpaceTime → ℝ} (hψ : ContDiff ℝ ∞ ψ) {K : Set Space}
    (hs : ∀ t, tsupport (fun x => p (t,x)) ∪ tsupport (fun x => ψ (t,x)) ⊆ K)
    (s : ℝ) {x : Space} (hx : x ∉ K) : p (s,x) = 0 ∧ spatialGradient ψ (s,x) = 0 := by
  have h₁ : x ∉ tsupport (fun y => p (s,y)) := fun hy => hx (hs s (.inl hy))
  have h₂ : x ∉ tsupport (fun y => ψ (s,y)) := fun hy => hx (hs s (.inr hy))
  refine ⟨Function.notMem_support.mp (fun hy => h₁ (subset_tsupport _ hy)),?_⟩
  rw [spatialGradient_slice (hψ.differentiable (by simp) _),gradient,fderiv_of_notMem_tsupport ℝ h₂,map_zero]

theorem energyDensity_support {p ψ : SpaceTime → ℝ} (hψ : ContDiff ℝ ∞ ψ) (c : SpaceTime → ℝ)
    (v : SpaceTime → Space) {K : Set Space}
    (hs : ∀ t, tsupport (fun x => p (t,x)) ∪ tsupport (fun x => ψ (t,x)) ⊆ K) (s : ℝ) :
    Function.support (fun x => energyDensity c p ψ v (s,x)) ⊆ K := by
  intro x hx
  by_contra H
  obtain ⟨hp₀,hq₀⟩ := compact_fields_zero hψ hs s H
  exact hx (by simp [energyDensity,energy,hp₀,hq₀])

private theorem compact_divergence {J : Space → Space} (hJ : ContDiff ℝ 1 J) (hK : HasCompactSupport J) :
    Integrable (divergence J) volume ∧ (∫ x, divergence J x) = 0 := by
  have hc (i : Fin 3) : Integrable (fun x => J x i) volume :=
    ((EuclideanSpace.proj i : Space →L[ℝ] ℝ).continuous.comp hJ.continuous).integrable_of_hasCompactSupport
      (hK.comp_left (g := fun z : Space => z i) rfl)
  have hd (i : Fin 3) : Integrable (fun x => fderiv ℝ J x (axis i) i) volume :=
    ((EuclideanSpace.proj i : Space →L[ℝ] ℝ).continuous.comp
      ((hJ.continuous_fderiv (by simp)).clm_apply continuous_const)).integrable_of_hasCompactSupport
      ((hK.fderiv ℝ).comp_left (g := fun L : Space →L[ℝ] Space => L (axis i) i) rfl)
  exact ⟨integrable_finsetSum _ (fun i _ => hd i),integral_divergence_zero J (hJ.differentiable (by simp)) hc hd⟩

/-- At a fixed time the divergence in the acoustic energy rate integrates
to zero. The actual time rates can come from an absolutely continuous
representative with the original source. -/
theorem spatial_energyRate_integral {c f G dc dp dψ : Space → ℝ} {v dv : Space → Space}
    (hc : ContDiff ℝ 1 c) (hc₀ : ∀ x, c x ≠ 0) (hv : ContDiff ℝ 1 v)
    (p ψ : Helmholtz.ScalarTest) (hf : Differentiable ℝ f) :
    let q := gradient ψ
    let A (x : Space) := vectorFlux (c x) (v x) (q x) (p x)
    let b (x : Space) := scalarFlux (c x) (v x) (q x) (p x)
    (∀ x, dp x = divergence A x+G x) →
    (∀ x, dψ x = b x+f x) →
    let W (x : Space) := ⟪A x,gradient dψ x⟫+b x*dp x+coefficientRate (c x) (dc x) (dv x) (q x) (p x)
    let V (x : Space) := coefficientRate (c x) (dc x) (dv x) (q x) (p x)+⟪A x,gradient f x⟫+b x*G x
    Integrable W volume → Integrable V volume ∧ (∫ x, W x) = ∫ x, V x := by
  intro q A b hP hΨ W V hW
  let J (x : Space) := b x • A x
  have hp : ContDiff ℝ 1 (p : Space → ℝ) := p.contDiff.of_le (by simp)
  have hq : ContDiff ℝ 1 q := (smooth_gradient ψ.contDiff).of_le (by simp)
  have hA : ContDiff ℝ 1 A := ((hc.inv hc₀).smul hq).sub (hp.smul hv)
  have hb : ContDiff ℝ 1 b := ((hc.pow 3).mul hp).sub (hv.inner ℝ hq)
  have hJ : ContDiff ℝ 1 J := hb.smul hA
  have hJK : HasCompactSupport J := by
    let K := tsupport (p : Space → ℝ) ∪ tsupport (ψ : Space → ℝ)
    have hK : IsCompact K := p.hasCompactSupport.isCompact.union ψ.hasCompactSupport.isCompact
    apply hK.of_isClosed_subset (isClosed_tsupport _)
    apply closure_minimal _ ((isClosed_tsupport (p : Space → ℝ)).union (isClosed_tsupport (ψ : Space → ℝ)))
    intro x hx
    by_contra hn
    have hp₀ : p x = 0 := image_eq_zero_of_notMem_tsupport (fun h => hn (.inl h))
    have hΨ₀ : x ∉ tsupport (ψ : Space → ℝ) := fun h => hn (.inr h)
    have hq₀ : q x = 0 := by
      change gradient (ψ : Space → ℝ) x = 0
      rw [gradient,fderiv_of_notMem_tsupport ℝ hΨ₀,map_zero]
    exact hx (by simp [J,A,hp₀,hq₀,vectorFlux])
  have hDiv := compact_divergence hJ hJK
  have he : (fun x => W x-divergence J x) = V := by
    funext x
    have hRate : gradient dψ x = gradient b x+gradient f x := by
      rw [show dψ = fun y => b y+f y from funext hΨ,gradient,
        fderiv_fun_add (hb.differentiable (by simp) x) (hf x),map_add]
      rfl
    dsimp only [W,V,J]
    rw [hP,hRate,inner_add_right,divergence_scalar_velocity (hb.differentiable (by simp) x)
      (hA.differentiable (by simp) x),← inner_gradient_left,
      real_inner_comm (gradient b x) (A x)]
    ring
  rw [← he,integral_sub hW hDiv.1,hDiv.2,sub_zero]
  exact ⟨hW.sub hDiv.1,rfl⟩

/-- The fields only need joint spatial compact support for p and ψ. The PDEs are
used at the specified time. The calculation produces the time derivative of the
spatial integral and cancels the physical flux divergence. -/
theorem totalEnergy_hasDerivAt_of_contDiffOne_background {c p ψ : SpaceTime → ℝ} {v : SpaceTime → Space}
    (hc : ContDiff ℝ 1 c) (hc₀ : ∀ z, c z ≠ 0) (hv : ContDiff ℝ 1 v)
    (hp : ContDiff ℝ ∞ p) (hψ : ContDiff ℝ ∞ ψ)
    {K : Set Space} (hK : IsCompact K)
    (hs : ∀ t, tsupport (fun x => p (t,x)) ∪ tsupport (fun x => ψ (t,x)) ⊆ K)
    (t : ℝ) {f G : Space → ℝ} (hf : Differentiable ℝ f)
    (hπ : ∀ x, timePartial p (t,x) =
      divergence (fun y => vectorFlux (c (t,y)) (v (t,y)) (spatialGradient ψ (t,y)) (p (t,y))) x + G x)
    (hφ : ∀ x, timePartial ψ (t,x) = scalarFlux (c (t,x)) (v (t,x)) (spatialGradient ψ (t,x)) (p (t,x)) + f x) :
    let rate := fun x => coefficientRate (c (t,x)) (timePartial c (t,x)) (fderiv ℝ v (t,x) (1,0))
        (spatialGradient ψ (t,x)) (p (t,x)) +
      ⟪vectorFlux (c (t,x)) (v (t,x)) (spatialGradient ψ (t,x)) (p (t,x)),gradient f x⟫ +
      scalarFlux (c (t,x)) (v (t,x)) (spatialGradient ψ (t,x)) (p (t,x))*G x
    Integrable rate volume ∧ HasDerivAt (totalEnergy c p ψ v) (∫ x, rate x) t := by
  let q := spatialGradient ψ
  let E := energyDensity c p ψ v
  have hq : ContDiff ℝ 1 q := (smooth_spatialGradient hψ).of_le (by simp)
  have hp₁ : ContDiff ℝ 1 p := hp.of_le (by simp)
  have hE : ContDiff ℝ 1 E := energyDensity_contDiff (by simp) hc hc₀ hp₁ hψ hv
  have hEt : Continuous (timePartial E) := (hE.continuous_fderiv (by simp)).clm_apply continuous_const
  have hED := differentiate_compact_integral hE.continuous hEt
    (fun s x => slice_derivative (hE.differentiable (by simp) (s,x))) hK (energyDensity_support hψ c v hs) t
  let slice (x : Space) : SpaceTime := (t,x)
  have hslice : ContDiff ℝ 1 slice := contDiff_const.prodMk contDiff_id
  let A (x : Space) := vectorFlux (c (t,x)) (v (t,x)) (q (t,x)) (p (t,x))
  let b (x : Space) := scalarFlux (c (t,x)) (v (t,x)) (q (t,x)) (p (t,x))
  have hQ : ContDiff ℝ 1 (fun x => q (t,x)) := hq.comp hslice
  have hA : ContDiff ℝ 1 A := ((((hc.inv hc₀).comp hslice).smul hQ).sub ((hp₁.comp hslice).smul (hv.comp hslice)))
  have hb : ContDiff ℝ 1 b := ((((hc.comp hslice).pow 3).mul (hp₁.comp hslice)).sub ((hv.comp hslice).inner ℝ hQ))
  let J (x : Space) := b x • A x
  have hJ : ContDiff ℝ 1 J := hb.smul hA
  have hJK : HasCompactSupport J := by
    apply hK.of_isClosed_subset (isClosed_tsupport _)
    apply closure_minimal _ hK.isClosed
    intro x hx
    by_contra H
    obtain ⟨hz,hw⟩ := compact_fields_zero hψ hs t H
    change q (t,x) = 0 at hw
    exact hx (by simp [J,A,vectorFlux,hz,hw])
  have hJD := compact_divergence hJ hJK
  let V (x : Space) := coefficientRate (c (t,x)) (timePartial c (t,x)) (fderiv ℝ v (t,x) (1,0))
      (q (t,x)) (p (t,x)) + ⟪A x,gradient f x⟫ + b x*G x
  have heq : (fun x => timePartial E (t,x) - divergence J x) = V := by
    funext x
    have hh := spatialGradient_time_derivative hψ t x
    have hQ' : spatialGradient (timePartial ψ) (t,x) = gradient b x + gradient f x := by
      rw [spatialGradient_slice ((smooth_timePartial hψ).differentiable (by simp) _)]
      have he : (fun y => timePartial ψ (t,y)) = fun y => b y + f y := funext hφ
      rw [he,gradient,fderiv_fun_add (hb.differentiable (by simp) x) (hf x),map_add]
      rfl
    rw [hQ'] at hh
    have dp := slice_derivative (hp.differentiable (by simp) (t,x))
    change HasDerivAt (fun s => p (s,x)) (timePartial p (t,x)) t at dp
    rw [hπ] at dp
    have hd := energy_balance (I := univ) (hc₀ (t,x))
      (slice_derivative (hc.differentiable (by simp) (t,x))).hasDerivWithinAt
      (slice_derivative (hv.differentiable (by simp) (t,x))).hasDerivWithinAt
      hh.hasDerivWithinAt dp.hasDerivWithinAt (A := A) (b := b) rfl rfl
      (hb.differentiable (by simp) x) (hA.differentiable (by simp) x)
    have he : timePartial E (t,x) = divergence J x +
        coefficientRate (c (t,x)) (timePartial c (t,x)) (fderiv ℝ v (t,x) (1,0)) (q (t,x)) (p (t,x)) +
          ⟪A x,gradient f x⟫ + b x*G x :=
      (slice_derivative (hE.differentiable (by simp) (t,x))).unique (hasDerivWithinAt_univ.mp hd)
    rw [he]
    dsimp only [V]
    ring
  change Integrable V volume ∧ HasDerivAt (totalEnergy c p ψ v) (∫ x, V x) t
  rw [← heq, integral_sub hED.1 hJD.1,hJD.2,sub_zero]
  exact ⟨hED.1.sub hJD.1,hED.2⟩

theorem smooth_totalEnergy {c p ψ : SpaceTime → ℝ} {v : SpaceTime → Space}
    (hc : ContDiff ℝ ∞ c) (hc₀ : ∀ z, c z ≠ 0) (hv : ContDiff ℝ ∞ v)
    (hp : ContDiff ℝ ∞ p) (hψ : ContDiff ℝ ∞ ψ)
    {K : Set Space} (hK : IsCompact K)
    (hs : ∀ t, tsupport (fun x => p (t,x)) ∪ tsupport (fun x => ψ (t,x)) ⊆ K)
    (t : ℝ) {f G : Space → ℝ} (hf : Differentiable ℝ f)
    (hπ : ∀ x, timePartial p (t,x) =
      divergence (fun y => vectorFlux (c (t,y)) (v (t,y)) (spatialGradient ψ (t,y)) (p (t,y))) x + G x)
    (hφ : ∀ x, timePartial ψ (t,x) = scalarFlux (c (t,x)) (v (t,x)) (spatialGradient ψ (t,x)) (p (t,x)) + f x) :
    let rate := fun x => coefficientRate (c (t,x)) (timePartial c (t,x)) (fderiv ℝ v (t,x) (1,0))
        (spatialGradient ψ (t,x)) (p (t,x)) +
      ⟪vectorFlux (c (t,x)) (v (t,x)) (spatialGradient ψ (t,x)) (p (t,x)),gradient f x⟫ +
      scalarFlux (c (t,x)) (v (t,x)) (spatialGradient ψ (t,x)) (p (t,x))*G x
    Integrable rate volume ∧ HasDerivAt (totalEnergy c p ψ v) (∫ x, rate x) t :=
  totalEnergy_hasDerivAt_of_contDiffOne_background (hc.of_le (by simp)) hc₀ (hv.of_le (by simp))
    hp hψ hK hs t hf hπ hφ

end ChaplyginBlowup.Acoustic
