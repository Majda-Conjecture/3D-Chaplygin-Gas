import ChaplyginBlowup.AcousticCutoffCosts
import ChaplyginBlowup.AcousticSmoothEstimate
import ChaplyginBlowup.AcousticLimit

/-! Remove the compact support assumption for smooth solutions of finite energy while retaining both source norms and the same constant. -/
noncomputable section
open Set MeasureTheory Filter
open scoped ENNReal Topology ContDiff
namespace ChaplyginBlowup.Acoustic
open Helmholtz ChaplyginBlowup.Dyadic

/-- A spatial energy trace consists of the actual scalar L² field, the weak gradient
and its canonical L⁶ potential at this specified time, including endpoints. -/
def EnergyTraceAt (U : Variables ℝ) (t : ℝ) : Prop :=
  MemLp (fun x => U.p (t,x)) 2 volume ∧ ∃ g : gradientSpace (volume : Measure Space),
    ((fun x => U.q (t,x)) =ᵐ[volume] g.val) ∧ ((fun x => U.potential (t,x)) =ᵐ[volume] potentialOf g)

private theorem finite_time_energy {a T : ℝ} {p ψ : SpaceTime → ℝ}
    (h : (⨆ t : Icc a T, kineticL2 p ψ t) ≠ ⊤) :
    ordinaryNorm (volume.restrict (Icc a T)) (Variables.ofFields p ψ).kinetic ≠ ⊤ := by
  let M := ⨆ t : Icc a T, kineticL2 p ψ t
  let τ := volume.restrict (Icc a T)
  have hT : τ univ < ⊤ := by simp [τ,Real.volume_Icc]
  apply ne_top_of_le_ne_top (ENNReal.mul_ne_top h hT.ne)
  rw [← lintegral_const (μ := τ) M]
  apply lintegral_mono_ae
  filter_upwards [ae_restrict_mem (μ := volume) (measurableSet_Icc (a := a) (b := T))] with t ht
  exact le_iSup (fun s : Icc a T => kineticL2 p ψ s) ⟨t,ht⟩

/-- Smooth backgrounds, solution fields and split source potentials. There is
no restriction on spatial support. The estimate uses no derivatives of the
source scalar fields G and H, and no spatial derivatives above first order in the constants. -/
theorem smooth_energy_mixed_estimate {cMin cMax ν : ℝ} (h₀ : 0 < cMin) (h₁ : cMin ≤ cMax) (hν : 0 ≤ ν) (hsub : ν < 1) :
    ∃ δ C : ℝ, 0 < δ ∧ 0 < C ∧ ∀ {a T : ℝ}, a ≤ T →
      ∀ {c p ψ f g G H : SpaceTime → ℝ} {v : SpaceTime → Space} {B : ℝ → ℝ},
      ContDiff ℝ ∞ c → (∀ z, c z ≠ 0) → ContDiff ℝ ∞ v → ContDiff ℝ ∞ p → ContDiff ℝ ∞ ψ →
      ContDiff ℝ ∞ f → ContDiff ℝ ∞ g →
      (∀ t ∈ Icc a T, ∀ x, timePartial p (t,x) =
        divergence (fun y => vectorFlux (c (t,y)) (v (t,y)) (spatialGradient ψ (t,y)) (p (t,y))) x + (G+H) (t,x)) →
      (∀ t ∈ Icc a T, ∀ x, timePartial ψ (t,x) =
        scalarFlux (c (t,x)) (v (t,x)) (spatialGradient ψ (t,x)) (p (t,x)) + (f+g) (t,x)) →
      (∀ t ∈ Icc a T, ∀ x, cMin ≤ c (t,x) ∧ c (t,x) ≤ cMax ∧ ‖v (t,x)‖ ≤ ν*c (t,x)) →
      (∀ t ∈ Icc a T, ∀ x, v (t,-x) = -v (t,x)) →
      (∀ t ∈ Icc a T, ∀ x, |timePartial c (t,x)| ≤ B ‖x‖ ∧ ‖fderiv ℝ v (t,x) (1,0)‖ ≤ B ‖x‖) →
      (∀ t ∈ Icc a T, ∀ x, ‖fderiv ℝ (fun y => c (t,y)) x‖ ≤ B ‖x‖ ∧ ‖fderiv ℝ (fun y => v (t,y)) x‖ ≤ B ‖x‖) →
      AntitoneOn B (Ioi 0) → (∀ r ∈ Ioi 0, 0 ≤ B r) →
      eLpNorm B 1 (volume.restrict (Ioi 0)) ≤ ENNReal.ofReal δ →
      (∀ t ∈ Icc a T, EnergyTraceAt (Variables.ofFields p ψ) t) →
      (⨆ t : Icc a T, kineticL2 p ψ t) ≠ ⊤ →
      (Variables.ofFields G f).Sobolev (volume.restrict (Icc a T)) →
      (Variables.ofFields H g).Sobolev (volume.restrict (Icc a T)) →
      let τ := volume.restrict (Icc a T)
      let U := Variables.ofFields p ψ
      (⨆ t : Icc a T, kineticL2 p ψ t) + localEnergy τ U.size ≤
        ENNReal.ofReal C*(kineticL2 p ψ a + (ordinaryNorm τ (Variables.ofFields G f).kinetic +
          sourceNorm τ (Variables.ofFields H g).kinetic)) := by
  obtain ⟨δ,C,hδ,hC,hcompact⟩ := smooth_mixed_estimate h₀ h₁ hν hsub
  refine ⟨δ,C,hδ,hC,?_⟩
  intro a T hT c p ψ f g G H v B hc hn hv hp hψ hf hg hP hΨ hcoeff hodd htD hxD hmono hpos henv htr hpeak hF hZ
  let I := Icc a T
  let τ := volume.restrict I
  let U := Variables.ofFields p ψ
  let F := Variables.ofFields G f
  let Z := Variables.ofFields H g
  let r (n : ℕ) : ℝ := (n:ℝ)+1
  let χ (n : ℕ) := outerCutoff (r n)
  let V (n : ℕ) := Variables.ofFields (cutField (χ n) p) (cutField (χ n) ψ)
  let O (n : ℕ) := Variables.ofFields (cutPressureSource (χ n) c p ψ G v) (cutPotentialSource (χ n) ψ f v)
  let W (n : ℕ) := Variables.ofFields (cutField (χ n) H) (cutField (χ n) g)
  let k (n : ℕ) (t : ℝ) := kineticL2 (cutField (χ n) p) (cutField (χ n) ψ) t
  let rhs (n : ℕ) := ENNReal.ofReal C*(k n a+(ordinaryNorm τ (O n).kinetic+sourceNorm τ (W n).kinetic))
  have hr (n : ℕ) : 0 < r n := by dsimp [r]; positivity
  have hsli (t : ℝ) : ContDiff ℝ ∞ (fun x : Space => (t,x)) := contDiff_const.prodMk contDiff_id
  have mU : U.Sobolev τ := by
    have eqn : U.q = spatialGradient ψ := funext fun z => (spatialGradient_slice (hψ.differentiable (by simp) z)).symm
    refine ⟨hp.continuous.aestronglyMeasurable,eqn ▸ (smooth_spatialGradient hψ).continuous.aestronglyMeasurable,
      hψ.continuous.aestronglyMeasurable,?_⟩
    exact (ae_restrict_mem (μ := volume) (measurableSet_Icc (a := a) (b := T))).mono (fun t ht => (htr t ht).2)
  have matchFields (n : ℕ) (z : SpaceTime) := ofFields_cut (r n) p ψ z.1 z.2 ((hψ.comp (hsli z.1)).differentiable (by simp) z.2)
  have kEq (n : ℕ) : (V n).kinetic = (U.spatialCut (r n)).kinetic := by
    funext z
    obtain ⟨he,hq,_⟩ := matchFields n z
    change Real.sqrt (((V n).p (z.1,z.2))^2+‖(V n).q (z.1,z.2)‖^2) = _
    rw [show (V n).p (z.1,z.2) = (U.spatialCut (r n)).p (z.1,z.2) from he,
      show (V n).q (z.1,z.2) = (U.spatialCut (r n)).q (z.1,z.2) from hq]
    rfl
  have sEq (n : ℕ) (z : SpaceTime) : (V n).size z = (U.spatialCut (r n)).size z := by
    obtain ⟨he,hq,hu⟩ := matchFields n z
    change localEnergySize ((V n).p (z.1,z.2)) ((V n).potential (z.1,z.2)) ((V n).q (z.1,z.2)) z.2 = _
    rw [show (V n).p (z.1,z.2) = (U.spatialCut (r n)).p (z.1,z.2) from he,
      show (V n).q (z.1,z.2) = (U.spatialCut (r n)).q (z.1,z.2) from hq,
      show (V n).potential (z.1,z.2) = (U.spatialCut (r n)).potential (z.1,z.2) from hu]
    rfl
  have ktrace (t : ℝ) (ht : t ∈ I) : Tendsto (fun n => k n t) atTop (𝓝 (kineticL2 p ψ t)) := by
    obtain ⟨hπ,a,hq,hu⟩ := htr t ht
    change Tendsto (fun n => eLpNorm (fun x => (V n).kinetic (t,x)) 2 volume) atTop _
    simp_rw [kEq]
    exact (Variables.spatialCut_trace U t hπ hq hu).2
  change (⨆ t : I, kineticL2 p ψ t) + localEnergy τ U.size ≤ ENNReal.ofReal C * (kineticL2 p ψ a + (ordinaryNorm τ F.kinetic + sourceNorm τ Z.kinetic))
  by_cases ho : ordinaryNorm τ F.kinetic = ⊤
  · simp [ho,(ENNReal.ofReal_pos.mpr hC).ne']
  by_cases hw : sourceNorm τ Z.kinetic = ⊤
  · simp [hw,(ENNReal.ofReal_pos.mpr hC).ne']
  have hspace := cutForcingOn_spatial_bound (p := p) h₀ h₁ hδ.le hmono hpos henv
    (fun t _ => (hc.comp (hsli t)).differentiable (by simp))
    (fun t _ => (hψ.comp (hsli t)).differentiable (by simp))
    (fun t _ => (hv.comp (hsli t)).differentiable (by simp))
    (fun t ht x => by
      obtain ⟨hlo,hhi,hv'⟩ := hcoeff t ht x
      have hvmax : ‖v (t,x)‖ ≤ cMax := hv'.trans ((mul_le_of_le_one_left (h₀.trans_le hlo).le hsub.le).trans hhi)
      exact ⟨hlo,hvmax,hxD t ht x⟩)
  obtain ⟨hOrd,hWei⟩ := actual_cut_source_limits hc hn hp hψ hv hf hg mU hF hZ (finite_time_energy hpeak) ho hw hspace
  apply mixed_bound_of_limit U V rhs
  · intro n
    exact (Variables.sobolev_ofFields τ (((outerCutoff_smooth _).comp contDiff_snd).mul hp).continuous.aestronglyMeasurable
      (((outerCutoff_smooth _).comp contDiff_snd).mul hψ) (Eventually.of_forall (fun _ => (outerCutoff_compact (hr n)).mul_right))).size_meas
  · exact fun t => ktrace t t.property
  · intro j
    apply Eventually.of_forall
    intro z
    apply tendsto_const_nhds.congr'
    exact (Variables.spatialCut_eventually_size U z).mono fun n he => he.symm.trans (sEq n z).symm
  · apply Eventually.of_forall
    intro n
    obtain ⟨hs₁,hs₂⟩ := cut_sobolev_sources τ hc hn hp hψ hv hf hg hF.p_meas hZ.p_meas (hr n)
    have full := cut_mixed_equations hc hn hv hp hψ hP hΨ (hr n)
    exact hcompact hT full hcoeff hodd htD hxD hmono hpos henv
      (fun t _ => ((smooth_cutPotentialSource (outerCutoff_smooth _) hψ hf hv).comp (hsli t)).differentiable (by simp))
      (fun t _ => ((((outerCutoff_smooth _).comp contDiff_snd).mul hg).comp (hsli t)).differentiable (by simp)) hs₁ hs₂
  · have hs := (ktrace a (show a ∈ I from ⟨le_rfl,hT⟩)).add (hOrd.add hWei)
    exact ((ENNReal.continuous_const_mul ENNReal.ofReal_ne_top).tendsto _).comp hs

end ChaplyginBlowup.Acoustic
