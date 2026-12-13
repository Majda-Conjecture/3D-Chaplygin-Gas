import ChaplyginBlowup.AcousticFamilyCutoffSources
import ChaplyginBlowup.AcousticFamilyEstimate
import ChaplyginBlowup.AcousticFamilyLimit
import ChaplyginBlowup.AcousticSmoothEnergyLimit

/-! Apply a common spatial cutoff to a finite family of smooth acoustic equations with finite energy, then pass to the limit on the whole space. -/

noncomputable section

open Filter MeasureTheory Set
open scoped ENNReal Topology ContDiff

namespace ChaplyginBlowup.Acoustic
open ChaplyginBlowup.Dyadic Helmholtz

private theorem smooth_kinetic_slice {p ψ : SpaceTime → ℝ} (hp : ContDiff ℝ ∞ p) (hψ : ContDiff ℝ ∞ ψ)
    (t : ℝ) : AEStronglyMeasurable (fun x => (Variables.ofFields p ψ).kinetic (t,x)) volume := by
  have hq (x : Space) : (Variables.ofFields p ψ).q (t,x) = spatialGradient ψ (t,x) :=
    (spatialGradient_slice (hψ.differentiable (by simp) (t,x))).symm
  have ht : Continuous (fun x : Space => (t,x)) := continuous_const.prodMk continuous_id
  simp only [Variables.kinetic, hq]
  exact ((((hp.continuous.comp ht).pow 2).add (((smooth_spatialGradient hψ).continuous.comp ht).norm.pow 2)).sqrt).aestronglyMeasurable

set_option maxHeartbeats 900000 in
/-- Spatial support can be removed with the same mixed-estimate constant,
uniform for every finite family. Each prescribed energy trace is retained. -/
theorem smooth_family_energy_mixed_estimate {cMin cMax ν : ℝ}
    (h₀ : 0 < cMin) (h₁ : cMin ≤ cMax) (hν : 0 ≤ ν) (hsub : ν < 1) :
    ∃ δ C : ℝ, 0 < δ ∧ 0 < C ∧
      ∀ {A : Type*} [Fintype A] [MeasurableSpace A] [MeasurableSingletonClass A] {s T : ℝ}, s ≤ T →
      ∀ {c : SpaceTime → ℝ} {v : SpaceTime → Space} {p ψ f g G H : A → SpaceTime → ℝ} {B : ℝ → ℝ},
      ContDiff ℝ ∞ c → (∀ z, c z ≠ 0) → ContDiff ℝ ∞ v →
      (∀ a, ContDiff ℝ ∞ (p a)) → (∀ a, ContDiff ℝ ∞ (ψ a)) →
      (∀ a, ContDiff ℝ ∞ (f a)) → (∀ a, ContDiff ℝ ∞ (g a)) →
      (∀ a t, t ∈ Icc s T → ∀ x, timePartial (p a) (t,x) =
        divergence (fun y => vectorFlux (c (t,y)) (v (t,y)) (spatialGradient (ψ a) (t,y)) (p a (t,y))) x +
          (G a+H a) (t,x)) →
      (∀ a t, t ∈ Icc s T → ∀ x, timePartial (ψ a) (t,x) =
        scalarFlux (c (t,x)) (v (t,x)) (spatialGradient (ψ a) (t,x)) (p a (t,x)) + (f a+g a) (t,x)) →
      (∀ t ∈ Icc s T, ∀ x, cMin ≤ c (t,x) ∧ c (t,x) ≤ cMax ∧ ‖v (t,x)‖ ≤ ν*c (t,x)) →
      (∀ t ∈ Icc s T, ∀ x, v (t,-x) = -v (t,x)) →
      (∀ t ∈ Icc s T, ∀ x, |timePartial c (t,x)| ≤ B ‖x‖ ∧ ‖fderiv ℝ v (t,x) (1,0)‖ ≤ B ‖x‖) →
      (∀ t ∈ Icc s T, ∀ x, ‖fderiv ℝ (fun y => c (t,y)) x‖ ≤ B ‖x‖ ∧
        ‖fderiv ℝ (fun y => v (t,y)) x‖ ≤ B ‖x‖) →
      AntitoneOn B (Ioi 0) → (∀ r ∈ Ioi 0, 0 ≤ B r) →
      eLpNorm B 1 (volume.restrict (Ioi 0)) ≤ ENNReal.ofReal δ →
      (∀ a t, t ∈ Icc s T → EnergyTraceAt (Variables.ofFields (p a) (ψ a)) t) →
      (⨆ t : Icc s T, familyKineticL2 p ψ t) ≠ ⊤ →
      (∀ a, (Variables.ofFields (G a) (f a)).Sobolev (volume.restrict (Icc s T))) →
      (∀ a, (Variables.ofFields (H a) (g a)).Sobolev (volume.restrict (Icc s T))) →
      let τ := volume.restrict (Icc s T)
      let U (a : A) := Variables.ofFields (p a) (ψ a)
      (⨆ t : Icc s T, familyKineticL2 p ψ t) + localEnergy τ (componentNorm fun a => (U a).size) ≤
        ENNReal.ofReal C*(familyKineticL2 p ψ s +
          (ordinaryNorm τ (componentNorm fun a => (Variables.ofFields (G a) (f a)).kinetic) +
            sourceNorm τ (componentNorm fun a => (Variables.ofFields (H a) (g a)).kinetic))) := by
  obtain ⟨δ,C,hδ,hC,hcompact⟩ := smooth_family_mixed_estimate h₀ h₁ hν hsub
  refine ⟨δ,C,hδ,hC,?_⟩
  intro A _ _ _ s T hT c v p ψ f g G H B hc hn hv hp hψ hf hg hP hΨ hcoeff hodd htD hxD hmono hpos henv
    htr hpeak hF hW τ U
  let F (a : A) := Variables.ofFields (G a) (f a)
  let W (a : A) := Variables.ofFields (H a) (g a)
  let r (n : ℕ) : ℝ := (n:ℝ)+1
  let χ (n : ℕ) := outerCutoff (r n)
  let P (n : ℕ) (a : A) := cutField (χ n) (p a)
  let Ψ (n : ℕ) (a : A) := cutField (χ n) (ψ a)
  let V (n : ℕ) (a : A) := Variables.ofFields (P n a) (Ψ n a)
  let O (n : ℕ) (a : A) := Variables.ofFields
    (cutPressureSource (χ n) c (p a) (ψ a) (G a) v)
    (cutPotentialSource (χ n) (ψ a) (f a) v)
  let Z (n : ℕ) (a : A) := Variables.ofFields (cutField (χ n) (H a)) (cutField (χ n) (g a))
  let rhs (n : ℕ) := ENNReal.ofReal C*(familyKineticL2 (P n) (Ψ n) s +
    (ordinaryNorm τ (componentNorm fun a => (O n a).kinetic) +
      sourceNorm τ (componentNorm fun a => (Z n a).kinetic)))
  have hr (n : ℕ) : 0 < r n := by dsimp [r]; positivity
  have sl (t : ℝ) : ContDiff ℝ ∞ (fun x : Space => (t,x)) := contDiff_const.prodMk contDiff_id
  have tm : ∀ᵐ t ∂τ, t ∈ Icc s T := ae_restrict_mem (μ := volume) measurableSet_Icc
  have mU (a : A) : (U a).Sobolev τ := by
    have eqQ : (U a).q = spatialGradient (ψ a) :=
      funext fun z => (spatialGradient_slice ((hψ a).differentiable (by simp) z)).symm
    exact ⟨(hp a).continuous.aestronglyMeasurable, eqQ ▸ (smooth_spatialGradient (hψ a)).continuous.aestronglyMeasurable,
      (hψ a).continuous.aestronglyMeasurable, tm.mono fun t ht => (htr a t ht).2⟩
  have cpt (n : ℕ) (a : A) := cut_mixed_equations hc hn hv (hp a) (hψ a) (hP a) (hΨ a) (hr n)
  have hK (t : ℝ) (ht : t ∈ Icc s T) : Tendsto (fun n => familyKineticL2 (P n) (Ψ n) t) atTop
      (𝓝 (familyKineticL2 p ψ t)) := by
    apply componentNorm_l2_tendsto
      (fun n a => smooth_kinetic_slice (cpt n a).pressure (cpt n a).potential t)
      (fun a => smooth_kinetic_slice (hp a) (hψ a) t)
    intro a
    obtain ⟨he,b,hq,hφ⟩ := htr a t ht
    have cutEq (n : ℕ) (x : Space) : (V n a).kinetic (t,x) = ((U a).spatialCut (r n)).kinetic (t,x) := by
      obtain ⟨ep,eq,_⟩ := ofFields_cut (r n) (p a) (ψ a) t x (((hψ a).comp (sl t)).differentiable (by simp) x)
      have hp' : (V n a).p (t,x) = ((U a).spatialCut (r n)).p (t,x) := ep
      have hq' : (V n a).q (t,x) = ((U a).spatialCut (r n)).q (t,x) := eq
      simp only [Variables.kinetic, hp', hq']
    change Tendsto (fun n => eLpNorm (fun x => (V n a).kinetic (t,x)) 2 volume) atTop
      (𝓝 (eLpNorm (fun x => (U a).kinetic (t,x)) 2 volume))
    simp_rw [cutEq]
    exact ((U a).spatialCut_trace t he hq hφ).2
  change (⨆ t : Icc s T, familyKineticL2 p ψ t) + localEnergy τ (componentNorm fun a => (U a).size) ≤
    ENNReal.ofReal C*(familyKineticL2 p ψ s +
      (ordinaryNorm τ (componentNorm fun a => (F a).kinetic) + sourceNorm τ (componentNorm fun a => (W a).kinetic)))
  by_cases ofi : ordinaryNorm τ (componentNorm fun a => (F a).kinetic) = ⊤
  · simp [ofi,(ENNReal.ofReal_pos.mpr hC).ne']
  by_cases wfi : sourceNorm τ (componentNorm fun a => (W a).kinetic) = ⊤
  · simp [wfi,(ENNReal.ofReal_pos.mpr hC).ne']
  have ufi : ordinaryNorm τ (componentNorm fun a => (U a).kinetic) ≠ ⊤ := by
    let N := ⨆ t : Icc s T, familyKineticL2 p ψ t
    have ft : τ univ ≠ ⊤ := by simp [τ,Real.volume_Icc]
    apply ne_top_of_le_ne_top (ENNReal.mul_ne_top hpeak ft)
    change ordinaryNorm τ (componentNorm fun a => (U a).kinetic) ≤ N * τ univ
    rw [← lintegral_const (μ := τ) N]
    apply lintegral_mono_ae
    filter_upwards [tm] with t ht
    exact le_iSup (fun t : Icc s T => familyKineticL2 p ψ t) ⟨t,ht⟩
  have hspace (a : A) := cutForcingOn_spatial_bound (p := p a) h₀ h₁ hδ.le hmono hpos henv
    (fun t _ => (hc.comp (sl t)).differentiable (by simp))
    (fun t _ => ((hψ a).comp (sl t)).differentiable (by simp))
    (fun t _ => (hv.comp (sl t)).differentiable (by simp))
    (fun t ht x => by
      obtain ⟨lo,hi,speed⟩ := hcoeff t ht x
      have hvMax : ‖v (t,x)‖ ≤ cMax :=
        speed.trans ((mul_le_of_le_one_left (h₀.trans_le lo).le hsub.le).trans hi)
      exact ⟨lo,hvMax,hxD t ht x⟩)
  obtain ⟨hOrd,hDyadic⟩ := family_actual_cut_source_limits hc hn hv hp hψ hf hg mU hF hW ufi ofi wfi hspace
  apply family_mixed_bound_of_limit U V rhs
  · intro n a
    exact ((cpt n a).sobolev_fields τ).size_meas
  · exact fun t => hK t t.property
  · intro j
    apply Eventually.of_forall
    intro z a
    have equal (n : ℕ) : (V n a).size z = ((U a).spatialCut (r n)).size z := by
      obtain ⟨ep,eq,ev⟩ := ofFields_cut (r n) (p a) (ψ a) z.1 z.2
        (((hψ a).comp (sl z.1)).differentiable (by simp) z.2)
      have hp' : (V n a).p z = ((U a).spatialCut (r n)).p z := ep
      have hq' : (V n a).q z = ((U a).spatialCut (r n)).q z := eq
      have hψ' : (V n a).potential z = ((U a).spatialCut (r n)).potential z := ev
      simp only [Variables.size, hp', hq', hψ']
    exact (tendsto_const_nhds.congr' (((U a).spatialCut_eventually_size z).mono fun n h => (equal n).trans h |>.symm))
  · apply Eventually.of_forall
    intro n
    have sob (a : A) := cut_sobolev_sources τ hc hn (hp a) (hψ a) hv (hf a) (hg a)
      (hF a).p_meas (hW a).p_meas (hr n)
    exact hcompact hT (fun a => cpt n a) hcoeff hodd htD hxD hmono hpos henv
      (fun a t _ => ((smooth_cutPotentialSource (outerCutoff_smooth _) (hψ a) (hf a) hv).comp (sl t)).differentiable (by simp))
      (fun a t _ => ((((outerCutoff_smooth _).comp contDiff_snd).mul (hg a)).comp (sl t)).differentiable (by simp))
      (fun a => (sob a).1) (fun a => (sob a).2)
  · have hlim := (hK s (left_mem_Icc.mpr hT)).add (hOrd.add hDyadic)
    exact ((ENNReal.continuous_const_mul ENNReal.ofReal_ne_top).tendsto _).comp hlim

end ChaplyginBlowup.Acoustic
