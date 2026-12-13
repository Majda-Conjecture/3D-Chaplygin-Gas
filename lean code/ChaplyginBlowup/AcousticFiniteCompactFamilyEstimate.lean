import ChaplyginBlowup.AcousticClosedFamilyEnergy
import ChaplyginBlowup.AcousticClosedFamilyNorms
import ChaplyginBlowup.AcousticMollifiedStateReadout
import ChaplyginBlowup.AcousticSpatialEnergyCoercivity
import ChaplyginBlowup.AcousticMixedBudgetAbsorption
import ChaplyginBlowup.AcousticClosedSlabFluxCoefficient

/-! Close the exact energy and radial balances of the same finite array
of spatial approximations before taking any of their limits. -/

noncomputable section

open Set Filter MeasureTheory InnerProductSpace
open scoped ContDiff ENNReal RealInnerProductSpace

namespace ChaplyginBlowup.Acoustic

open TimeSobolev Helmholtz ChaplyginBlowup.Dyadic

set_option maxHeartbeats 7000000 in
/-- The actual finite array has the mixed acoustic bound with the same
subsonic constants for every cardinality and every observation time.
Its radial and energy balances use the same physical source components. -/
theorem finite_compact_family_mixed_estimate_from_balances {cMin cMax ν : ℝ}
    (h₀ : 0 < cMin) (h₁ : cMin ≤ cMax) (hν : 0 ≤ ν) (hsub : ν < 1) :
    ∃ δ C : ℝ, 0 < δ ∧ 0 < C ∧
      ∀ {A : Type} [Fintype A] [MeasurableSpace A] [MeasurableSingletonClass A] {T : ℝ}, 0 < T →
      ∀ {c : SpaceTime → ℝ} {v : SpaceTime → Space} {p ψ : A → SpaceTime → ℝ} {B : ℝ → ℝ},
      Measurable c → ContDiffOn ℝ 1 c (Icc 0 T ×ˢ (univ : Set Space)) →
        ContDiffOn ℝ 1 v (Icc 0 T ×ˢ (univ : Set Space)) →
      (∀ t ∈ Icc 0 T, ∀ x, cMin ≤ c (t,x) ∧ c (t,x) ≤ cMax ∧ ‖v (t,x)‖ ≤ ν*c (t,x)) →
      (∀ᵐ t ∂timeMeasure T, ∀ x : Space, v (t,-x) = -v (t,x)) →
      (∀ᵐ t ∂timeMeasure T, ∀ x : Space, |timePartial c (t,x)| ≤ B ‖x‖ ∧ ‖fderiv ℝ v (t,x) (1,0)‖ ≤ B ‖x‖) →
      (∀ᵐ t ∂timeMeasure T, ∀ x : Space,
        ‖fderiv ℝ (fun y => c (t,y)) x‖ ≤ B ‖x‖ ∧ ‖fderiv ℝ (fun y => v (t,y)) x‖ ≤ B ‖x‖) →
      AntitoneOn B (Ioi 0) → (∀ r ∈ Ioi 0, 0 ≤ B r) →
      eLpNorm B 1 (volume.restrict (Ioi 0)) ≤ ENNReal.ofReal δ →
      ∀ F V : A → Variables ℝ,
      let τ := timeMeasure T
      let U (a : A) := Variables.ofFields (p a) (ψ a)
      (∀ a, (U a).Sobolev τ) → (∀ a, (F a).Sobolev τ) → (∀ a, (V a).Sobolev τ) →
      ordinaryNorm τ (componentNorm fun a => (F a).kinetic) ≠ ⊤ →
      sourceNorm τ (componentNorm fun a => (V a).kinetic) ≠ ⊤ →
      (∀ a, Continuous (U a).p ∧ Continuous (U a).q ∧ Continuous (U a).potential) →
      (∀ a t, t ∈ Icc 0 T → ContDiff ℝ ∞ (fun x => ψ a (t,x))) →
      (∀ a, ∃ S : Set Space, IsCompact S ∧
        ∀ t x, x ∉ S → (U a).p (t,x) = 0 ∧ (U a).q (t,x) = 0 ∧ (U a).potential (t,x) = 0) →
      let D (a : A) := coefficientEnergyWork c v (U a)
      let W (a : A) := energyWork c v (U a) (F a+V a)
      let e (a : A) (t : ℝ) := ∫ x, energy (c (t,x)) (v (t,x)) ((U a).q (t,x)) ((U a).p (t,x))
      (∀ a t, t ∈ Icc 0 T → (∫ r in 0..t, ∫ x, D a (r,x)+W a (r,x)) = e a t-e a 0) →
      (∀ R : ℝ, 0 < R → ∀ a,
        let M (t : ℝ) := ∫ x, radialWeight R x*(p a (t,x)*dilation (fun y => ψ a (t,y)) x)
        let r (z : SpaceTime) := morawetzRemainder R (fun x => c (z.1,x)) (fun x => p a (z.1,x))
          (fun x => ψ a (z.1,x)) (fun x => v (z.1,x)) z.2
        bulkMass τ R c (U a)+surfaceMass τ R c (U a) ≤ ‖M 0‖ₑ+‖M T‖ₑ+
          ∫⁻ t, ∫⁻ x, (‖r (t,x)‖ₑ+‖momentumWork R (U a) (F a+V a) (t,x)‖ₑ) ∂volume ∂τ) →
      (⨆ t : Icc 0 T, familyKineticL2 p ψ t)+localEnergy τ (componentNorm fun a => (U a).size) ≤
        ENNReal.ofReal C*(familyKineticL2 p ψ 0+
          (ordinaryNorm τ (componentNorm fun a => (F a).kinetic)+sourceNorm τ (componentNorm fun a => (V a).kinetic))) := by
  have hMax := h₀.trans_le h₁
  obtain ⟨k,K,hk,hK,hCo⟩ := integrated_energy_constants_of_spatial h₀ h₁ hν hsub
  let E := (cMin^2)⁻¹+3*cMax^2+1
  let R₀ := 3*cMax^2+2*(cMin^2)⁻¹+3*(Real.pi/2)+1
  let M := 4/min (cMin^3) cMax⁻¹
  let Cw := workConstant cMin cMax
  obtain ⟨δ,C,hδ,hC,hCombine⟩ := combine_mixed_budget_ennreal hk hK.le (E := E) (A := R₀) (W := Cw)
    (M := M) (cMax := cMax) (by dsimp [E]; positivity) (by dsimp [R₀]; positivity)
    (by dsimp [Cw,workConstant]; positivity) (by dsimp [M]; positivity) hMax.le
  refine ⟨δ,C,hδ,hC,?_⟩
  intro A _ _ _ T hT c v p ψ B mc hc hv hb ho hDt hDx hm hn hs F V τ U hU hF hV hFO hVA hCont hSmooth
    hSupp D W e hE hR
  let N := ⨆ t : Icc 0 T, familyKineticL2 p ψ t
  let L := localEnergy τ (componentNorm fun a => (U a).size)
  let I := familyKineticL2 p ψ 0
  let η := eLpNorm B 1 (volume.restrict (Ioi 0))
  let O := ordinaryNorm τ (componentNorm fun a => (F a).kinetic)
  let J := sourceNorm τ (componentNorm fun a => (V a).kinetic)
  have hf (a : A) : (⨆ t : Icc 0 T, kineticL2 (p a) (ψ a) t) ≠ ⊤ ∧ localEnergy τ (U a).size ≠ ⊤ := by
    obtain ⟨S,hS,hSupport⟩ := hSupp a
    exact continuous_compact_acoustic_norms_finite (T := T) (p := p a) (ψ := ψ a) hS
      (hCont a).1 (hCont a).2.1 (hCont a).2.2 hSupport
  have hSlice (a : A) (t : ℝ) (_ : t ∈ Icc 0 T) : Continuous (fun x => p a (t,x)) :=
    (hCont a).1.comp (continuous_const.prodMk continuous_id)
  have hFin := family_acoustic_norms_finite_of_components hSlice hSmooth hU (fun a => (hf a).1) (fun a => (hf a).2)
  have hTime : ∀ᵐ t ∂τ, t ∈ Icc 0 T :=
    (ae_restrict_mem (μ := volume) measurableSet_Ioc).mono fun _ ht => Ioc_subset_Icc_self ht
  have hBounds (t : ℝ) (ht : t ∈ Icc 0 T) (x : Space) :
      cMin ≤ c (t,x) ∧ c (t,x) ≤ cMax ∧ ‖v (t,x)‖ ≤ c (t,x) := by
    obtain ⟨hl,hu,hv'⟩ := hb t ht x
    exact ⟨hl,hu,hv'.trans (by simpa using mul_le_mul_of_nonneg_right hsub.le (h₀.trans_le hl).le)⟩
  have hBoundsτ := hTime.mono hBounds
  have hBoundsμ : ∀ᵐ z ∂τ.prod volume, cMin ≤ c z ∧ c z ≤ cMax ∧ ‖v z‖ ≤ c z :=
    (Measure.quasiMeasurePreserving_fst.ae hBoundsτ).mono fun z hz => hz z.2
  have hDtμ : ∀ᵐ z ∂τ.prod volume, |timePartial c z| ≤ B ‖z.2‖ ∧ ‖fderiv ℝ v z (1,0)‖ ≤ B ‖z.2‖ :=
    (Measure.quasiMeasurePreserving_fst.ae hDt).mono fun z hz => hz z.2
  have hDiff : ∀ᵐ t ∂τ, Differentiable ℝ (fun x => c (t,x)) ∧ Differentiable ℝ (fun x => v (t,x)) ∧
      (∀ x, v (t,-x) = -v (t,x)) ∧ ∀ x : Space,
      ‖fderiv ℝ (fun y => c (t,y)) x‖ ≤ B ‖x‖ ∧ ‖fderiv ℝ (fun y => v (t,y)) x‖ ≤ B ‖x‖ := by
    filter_upwards [hTime,ho,hDx] with t ht ho' hDx'
    exact ⟨((closedSlab_spatialDerivative_continuousOn hT hc).1 t ht).differentiable (by simp),
      ((closedSlab_spatialDerivative_continuousOn hT hv).1 t ht).differentiable (by simp),ho',hDx'⟩
  have hEnd (a : A) (t : ℝ) (ht : t ∈ Icc 0 T) :
      Continuous (fun x => p a (t,x)) ∧ HasCompactSupport (fun x => p a (t,x)) ∧
        ContDiff ℝ ∞ (fun x => ψ a (t,x)) ∧ HasCompactSupport (fun x => ψ a (t,x)) := by
    obtain ⟨S,hS,hSupport⟩ := hSupp a
    have hp : tsupport (fun x => p a (t,x)) ⊆ S :=
      closure_minimal (fun x hx => by_contra fun hx' => hx (hSupport t x hx').1) hS.isClosed
    have hψ : tsupport (fun x => ψ a (t,x)) ⊆ S :=
      closure_minimal (fun x hx => by_contra fun hx' => hx (hSupport t x hx').2.2) hS.isClosed
    exact ⟨hSlice a t ht,hS.of_isClosed_subset (isClosed_tsupport _) hp,hSmooth a t ht,
      hS.of_isClosed_subset (isClosed_tsupport _) hψ⟩
  have hEint (a : A) (t : ℝ) (ht : t ∈ Icc 0 T) :
      Integrable (fun x => energy (c (t,x)) (v (t,x)) ((U a).q (t,x)) ((U a).p (t,x))) volume := by
    obtain ⟨S,hS,hSupport⟩ := hSupp a
    obtain ⟨hp,hq,_⟩ := hCont a
    have hn₀ : ∀ z ∈ Icc 0 T ×ˢ (univ : Set Space), c z ≠ 0 :=
      fun z hz => (h₀.trans_le (hb z.1 hz.1 z.2).1).ne'
    have hd : ContinuousOn (fun z => energy (c z) (v z) ((U a).q z) ((U a).p z))
        (Icc 0 T ×ˢ (univ : Set Space)) := by
      unfold energy
      exact continuousOn_const.mul
        ((((hc.continuousOn.inv₀ hn₀).mul (hq.continuousOn.norm.pow 2)).add
          ((hc.continuousOn.pow 3).mul (hp.continuousOn.pow 2))).sub
          ((continuousOn_const.mul hp.continuousOn).mul (hv.continuousOn.inner hq.continuousOn)))
    exact integrable_restrict_time_of_continuousOn_common_support hS hd
      (fun s _ x hx => by
        obtain ⟨hp₀,hq₀,_⟩ := hSupport s x hx
        simp [energy,hp₀,hq₀]) ht
  have hCo' (a : A) (t : ℝ) (ht : t ∈ Icc 0 T) :=
    hCo (c := c) (v := v) (p := p a) (ψ := ψ a) t (hb t ht) (hEint a t ht)
  have hSq (t : ℝ) (ht : t ∈ Icc 0 T) :
      (familyKineticL2 p ψ t)^2 = ∑ a, (kineticL2 (p a) (ψ a) t)^2 :=
    familyKineticL2_sq_of_spatialSlices (fun a => hSlice a t ht) (fun a => hSmooth a t ht)
  have hn₀ : ENNReal.ofReal k*N^2 ≤ ⨆ t : Icc 0 T, ∑ a, ENNReal.ofReal (e a t) := by
    dsimp only [N]
    rw [supremum_square,ENNReal.mul_iSup]
    apply iSup_mono
    intro t
    rw [hSq t t.property,Finset.mul_sum]
    exact Finset.sum_le_sum fun a _ => (hCo' a t t.property).1
  have hi₀ : (∑ a, ENNReal.ofReal (e a 0)) ≤ ENNReal.ofReal K*I^2 := by
    change _ ≤ ENNReal.ofReal K*(familyKineticL2 p ψ 0)^2
    rw [hSq 0 ⟨le_rfl,hT.le⟩,Finset.mul_sum]
    exact Finset.sum_le_sum fun a _ => (hCo' a 0 ⟨le_rfl,hT.le⟩).2
  have hEnergy := family_closed_mixed_energy_window hT h₀ hc hv hBoundsμ hDtμ hm hn U F V hU hF hV hE
  have hN' : ENNReal.ofReal k*N^2 ≤ ENNReal.ofReal K*I^2+
      (ENNReal.ofReal E*(2*η*L^2)+9*ENNReal.ofReal Cw*(N*O+L*J)) :=
    hn₀.trans (hEnergy.trans (add_le_add_left hi₀ _))
  have hGeom := family_localEnergy_sq_le_window 0 T h₀ h₁ c U
    (fun t ht x => ⟨(hb t ht x).1,(hb t ht x).2.1⟩) mc
    (fun a => (hCont a).1.measurable) (fun a => (hCont a).2.1.measurable) (fun a => (hCont a).2.2.measurable)
  have heq : τ = (volume : Measure ℝ).restrict (Icc 0 T) := restrict_Ioc_eq_restrict_Icc
  rw [← heq] at hGeom
  have hRadial := family_closed_mixed_positiveMass hT.le h₀ F V hU hF hV hEnd hBoundsτ hDiff hm hn hR
  have hL' := hGeom.trans (mul_le_mul_right hRadial _)
  have hIfin : I ≠ ⊤ := ne_top_of_le_ne_top hFin.1
    (le_iSup (fun t : Icc 0 T => familyKineticL2 p ψ t) ⟨0,le_rfl,hT.le⟩)
  exact hCombine hFin.1 hFin.2 hIfin hFO hVA hs hN' hL'

end ChaplyginBlowup.Acoustic
