import ChaplyginBlowup.AcousticFamilyProjection
import ChaplyginBlowup.AcousticFamilySourceNorm

/-! Use the mass potential as an acoustic source, retaining its homogeneous Sobolev representative, the weak equation, and both norms of the full family. -/

noncomputable section

open Filter MeasureTheory Set
open scoped ENNReal RealInnerProductSpace

namespace ChaplyginBlowup.Helmholtz

/-- Linearity for the actual mass equation, in the normalized Sobolev space. -/
theorem SolvesMassEquation.add {ρ : Space → ℝ} (h₀ : 0 < ρ 0) (hρ : AEMeasurable ρ volume)
    (hb : ∀ᵐ x ∂volume, |relativeDensity ρ x| ≤ 1/2)
    {H K : VelocityL2} {u v : Potential × VelocityL2}
    (hu : SolvesMassEquation ρ H u) (hv : SolvesMassEquation ρ K v) :
    SolvesMassEquation ρ (H+K) (u+v) := by
  refine ⟨(homogeneousSpace volume).add_mem hu.1 hv.1,?_⟩
  intro φ
  have eq : (fun x => ρ x * ⟪(H+K) x - (u+v).2 x,gradient φ x⟫) =ᵐ[volume]
      fun x => (ρ x * ⟪H x-u.2 x,gradient φ x⟫) + (ρ x * ⟪K x-v.2 x,gradient φ x⟫) := by
    filter_upwards [Lp.coeFn_add H K, Lp.coeFn_add u.2 v.2] with x hHK huv
    change (H+K) x = H x+K x at hHK
    change (u.2+v.2) x = u.2 x+v.2 x at huv
    rw [Prod.snd_add, hHK, huv, add_sub_add_comm, inner_add_left, mul_add]
  rw [integral_congr_ae eq, integral_add (mass_test_integrable h₀ hρ hb H u.2 φ)
    (mass_test_integrable h₀ hρ hb K v.2 φ), hu.2 φ, hv.2 φ, add_zero]

end ChaplyginBlowup.Helmholtz

namespace ChaplyginBlowup.Acoustic
open ChaplyginBlowup.Dyadic Helmholtz

variable {A : Type*} [Fintype A]

private theorem familyKinetic_le_components (U : A → Variables ℝ) (z : SpaceTime) :
    ‖familyKinetic U z‖ ≤ (componentNorm (fun a => (U a).p) + componentNorm (fun a => (U a).q)) z := by
  rw [Real.norm_of_nonneg (componentNorm_nonneg _ _)]
  let u (a : A) (z : SpaceTime) := ‖(U a).p z‖
  let v (a : A) (z : SpaceTime) := ‖(U a).q z‖
  have bound : componentNorm (fun a => (U a).kinetic) z ≤
      componentNorm (fun a x => u a x+v a x) z := by
    apply componentNorm_mono
    intro a
    have h := (U a).kinetic_le_components z
    rw [Real.norm_of_nonneg (show 0 ≤ (U a).kinetic z from Real.sqrt_nonneg _)]
    exact (show (U a).kinetic z ≤ u a z+v a z by simpa only [u,v,Real.norm_eq_abs] using h).trans
      (le_abs_self _)
  refine bound.trans ((componentNorm_add_le u v z).trans_eq ?_)
  simp only [componentNorm, u, v, norm_norm, Pi.add_apply]

variable [MeasurableSpace A] [MeasurableSingletonClass A]

/-- Apply the normalized mass potential to each actual vector source. It gives
the Sobolev potentials used in the two energy estimates, with uniform family
bounds even when the time interval is restricted. -/
theorem family_mass_acoustic_sources (τ : Measure ℝ) [SFinite τ]
    {ρ : ℝ → Space → ℝ} (h₀ : ∀ t, 0 < ρ t 0) (hρ : Measurable (Function.uncurry ρ))
    (hb : ∀ t, ∀ᵐ x ∂volume, |relativeDensity (ρ t) x| ≤ annularDensityThreshold)
    (p : A → SpaceTime → ℝ) (F : A → SpaceTime → Space)
    (mp : ∀ a, AEStronglyMeasurable (p a) (τ.prod volume))
    (mF : ∀ a, AEStronglyMeasurable (F a) (τ.prod volume))
    (hs : ∀ a, ∀ᵐ t ∂τ, MemLp (fun x => F a (t,x)) 2 volume) :
    ∃ (G : A → Variables ℝ) (H : A → ℝ → VelocityL2)
      (g : A → ℝ → gradientSpace (volume : Measure Space)),
      (∀ a, (G a).p = p a ∧ (G a).Sobolev τ ∧
        (∀ t, SolvesMassEquation (ρ t) (H a t) (potentialOf (g a t),(g a t).val)) ∧
        (∀ᵐ t ∂τ, ((fun x => F a (t,x)) =ᵐ[volume] H a t) ∧
          ((fun x => (G a).q (t,x)) =ᵐ[volume] (g a t).val) ∧
          ((fun x => (G a).potential (t,x)) =ᵐ[volume] potentialOf (g a t)))) ∧
      ordinaryNorm τ (familyKinetic G) ≤
        ordinaryNorm τ (componentNorm p) + ENNReal.ofReal massEstimateConstant * ordinaryNorm τ (componentNorm F) ∧
      sourceNorm τ (familyKinetic G) ≤
        sourceNorm τ (componentNorm p) + ENNReal.ofReal massEstimateConstant * sourceNorm τ (componentNorm F) := by
  obtain ⟨H,g,Q,U,hex,hord,hsrc⟩ := family_mass_projection τ h₀ hρ hb F mF hs
  let G (a : A) : Variables ℝ := ⟨p a,Q a,fun z => ‖z.2‖ * U a z⟩
  have hmeas (a : A) : AEStronglyMeasurable (fun z : SpaceTime => ‖z.2‖ * U a z) (τ.prod volume) :=
    continuous_snd.norm.aestronglyMeasurable |>.mul (hex a).2.2.2.1.aestronglyMeasurable
  have eP (a : A) : ∀ᵐ t ∂τ, (fun x => (G a).potential (t,x)) =ᵐ[volume] potentialOf (g a t) := by
    filter_upwards [(hex a).2.2.2.2.2.2.1] with t ht
    filter_upwards [ht, volume.ae_ne (0 : Space)] with x hx h0x
    change ‖x‖ * U a (t,x) = potentialOf (g a t) x
    change U a (t,x) = potentialOf (g a t) x / ‖x‖ at hx
    rw [hx]
    field_simp [norm_ne_zero_iff.mpr h0x]
  have hparts (a : A) : (G a).p = p a ∧ (G a).Sobolev τ ∧
      (∀ t, SolvesMassEquation (ρ t) (H a t) (potentialOf (g a t),(g a t).val)) ∧
      (∀ᵐ t ∂τ, ((fun x => F a (t,x)) =ᵐ[volume] H a t) ∧
        ((fun x => (G a).q (t,x)) =ᵐ[volume] (g a t).val) ∧
        ((fun x => (G a).potential (t,x)) =ᵐ[volume] potentialOf (g a t))) := by
    obtain ⟨_,_,mq,_,hF,hQ,_,hsolve,_⟩ := hex a
    have hrep : ∀ᵐ t ∂τ, ((fun x => F a (t,x)) =ᵐ[volume] H a t) ∧
        ((fun x => (G a).q (t,x)) =ᵐ[volume] (g a t).val) ∧
        ((fun x => (G a).potential (t,x)) =ᵐ[volume] potentialOf (g a t)) := by
      filter_upwards [hF,hQ,eP a] with t hf hq hp
      exact ⟨hf,hq,hp⟩
    exact ⟨rfl,⟨mp a,mq.aestronglyMeasurable,hmeas a,hrep.mono fun t h => ⟨g a t,h.2⟩⟩,
      fun t => (hsolve t).1,hrep⟩
  have mPjoint := componentNorm_meas mp
  have mQjoint : AEStronglyMeasurable (componentNorm Q) (τ.prod volume) :=
    componentNorm_meas (fun a => (hex a).2.2.1.aestronglyMeasurable)
  refine ⟨G,H,g,hparts,?_,?_⟩
  · have hmono : ordinaryNorm τ (familyKinetic G) ≤ ordinaryNorm τ (componentNorm p+componentNorm Q) :=
      lintegral_mono fun t => eLpNorm_mono_real fun x => familyKinetic_le_components G (t,x)
    exact hmono.trans ((ordinaryNorm_add_le mPjoint mQjoint).trans
      (add_le_add_right ((le_add_of_nonneg_right bot_le).trans hord) _))
  · have hmono : sourceNorm τ (familyKinetic G) ≤ sourceNorm τ (componentNorm p+componentNorm Q) :=
      ENNReal.tsum_le_tsum fun j => mul_le_mul_right (eLpNorm_mono_real (familyKinetic_le_components G)) _
    have h := ENNReal.tsum_le_tsum (f := fun j : ℤ => weight j*shellL2 τ (componentNorm p+componentNorm Q) j)
      (g := fun j => weight j*shellL2 τ (componentNorm p) j + weight j*shellL2 τ (componentNorm Q) j)
      (fun j => (mul_le_mul_right (eLpNorm_add_le mPjoint.restrict mQjoint.restrict (by norm_num)) _).trans_eq (mul_add ..))
    rw [ENNReal.tsum_add] at h
    exact hmono.trans (h.trans (add_le_add_right ((le_add_of_nonneg_right bot_le).trans hsrc) _))

end ChaplyginBlowup.Acoustic
