import ChaplyginBlowup.CoupledSourceOperators
import ChaplyginBlowup.SoundEnergyReflection

/-! The original force injection and the two physical multiplier
maps intertwine the mass and unweighted slab reflections. -/

noncomputable section

open Filter MeasureTheory ContinuousLinearMap
open scoped ENNReal
namespace ChaplyginBlowup.Acoustic

open TimeSobolev

def soundMassSlabReflection {T : ℝ} {ρ : SpaceTime → ℝ}
    (hR : MeasurePreserving (fun z : SpaceTime => (z.1,-z.2)) (slabMassMeasure T ρ) (slabMassMeasure T ρ)) :
    MassSlabL2 T ρ →L[ℝ] MassSlabL2 T ρ :=
  ((LinearIsometryEquiv.neg ℝ).toLinearIsometry.comp
    (Lp.compMeasurePreservingₗᵢ (E := Space) (p := (2:ℝ≥0∞)) ℝ _ hR)).toContinuousLinearMap

theorem soundMassSlabReflection_ae {T : ℝ} {ρ : SpaceTime → ℝ}
    (hR : MeasurePreserving (fun z : SpaceTime => (z.1,-z.2)) (slabMassMeasure T ρ) (slabMassMeasure T ρ))
    (u : MassSlabL2 T ρ) :
    (soundMassSlabReflection hR u : SpaceTime → Space) =ᵐ[slabMassMeasure T ρ] fun z => -u (z.1,-z.2) := by
  let U := Lp.compMeasurePreserving (fun z : SpaceTime => (z.1,-z.2)) hR u
  change ((-U : MassSlabL2 T ρ) : SpaceTime → Space) =ᵐ[slabMassMeasure T ρ] _
  filter_upwards [Lp.coeFn_neg U,Lp.coeFn_compMeasurePreserving u hR] with z hN hU
  exact hN.trans (congrArg Neg.neg hU)

set_option maxHeartbeats 9500000 in
theorem coupledSourceOperators_commute_soundReflection {T : ℝ} {ρ : SpaceTime → ℝ}
    (A Ω : SpaceTime → Space →L[ℝ] Space)
    (F : SlabEnergy T →L[ℝ] MassSlabL2 T ρ) (B : MassSlabL2 T ρ →L[ℝ] SlabEnergy T)
    (P : SlabEnergy T →L[ℝ] MassSlabL2 T ρ) :
    let σ := (timeMeasure T).prod (volume : Measure Space)
    let ν := slabMassMeasure T ρ
    let r (z : SpaceTime) := (z.1,-z.2)
    ∀ (hR : MeasurePreserving r ν ν), σ ≪ ν →
    (∀ᵐ z ∂σ, A (r z) = A z) → (∀ᵐ z ∂σ, Ω (r z) = Ω z) →
    (∀ f : SlabEnergy T, (F f : SpaceTime → Space) =ᵐ[ν] fun z => (f z).snd) →
    (∀ u : MassSlabL2 T ρ, (B u : SpaceTime → AcousticFibre) =ᵐ[σ]
      fun z => energyPairMap (0,-A z (u z))) →
    (∀ f : SlabEnergy T, (P f : SpaceTime → Space) =ᵐ[ν] fun z => -Ω z ((f z).snd)) →
    let S := soundMassSlabReflection hR
    let G := soundSlabReflection T
    (∀ f, S (F f) = F (G f)) ∧ (∀ u, G (B u) = B (S u)) ∧ (∀ f, S (P f) = P (G f)) := by
  intro σ ν r hR hVol hA hΩ hF hB hP S G
  have hMass : ν ≪ σ := by
    change slabMassMeasure T ρ ≪ _
    rw [slabMassMeasure,slabVolume_eq_prod]
    exact withDensity_absolutelyContinuous _ _
  have hr := (soundSlabReflection_measurePreserving T).quasiMeasurePreserving
  have hrν := hR.quasiMeasurePreserving
  constructor
  · intro f
    apply Lp.ext
    filter_upwards [soundMassSlabReflection_ae hR (F f),hrν.ae_eq_comp (hF f),
      hF (G f),hMass.ae_le (soundSlabReflection_ae f)] with z hS hF₀ hF₁ hG
    change F f (r z) = (f (r z)).snd at hF₀
    change G f z = soundFibreReflection (f (r z)) at hG
    rw [hS,hF₀,hF₁,hG,soundFibreReflection_apply]
    rfl
  constructor
  · intro u
    apply Lp.ext
    filter_upwards [soundSlabReflection_ae (B u),hr.ae_eq_comp (hB u),hB (S u),
      hVol.ae_le (soundMassSlabReflection_ae hR u),hA] with z hG hB₀ hB₁ hS hA
    change B u (r z) = energyPairMap (0,-A (r z) (u (r z))) at hB₀
    rw [hG,hB₀,hB₁,hS,hA,soundFibreReflection_apply]
    change energyPairMap (0,-(-A z (u (r z)))) = energyPairMap (0,-A z (-u (r z)))
    rw [map_neg]
  · intro f
    apply Lp.ext
    filter_upwards [soundMassSlabReflection_ae hR (P f),hrν.ae_eq_comp (hP f),
      hP (G f),hMass.ae_le (soundSlabReflection_ae f),hMass.ae_le hΩ] with z hS hP₀ hP₁ hG hΩ
    change P f (r z) = -Ω (r z) ((f (r z)).snd) at hP₀
    change G f z = soundFibreReflection (f (r z)) at hG
    rw [hS,hP₀,hP₁,hG,hΩ,soundFibreReflection_apply]
    change -(-Ω z ((f (r z)).snd)) = -Ω z (-(f (r z)).snd)
    rw [map_neg]

end ChaplyginBlowup.Acoustic
