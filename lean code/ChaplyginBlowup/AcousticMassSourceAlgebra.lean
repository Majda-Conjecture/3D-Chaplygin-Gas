import ChaplyginBlowup.AcousticMassSourceSplits

/-! Subtract the projected term from a mass potential for the same density.
The difference retains the chosen homogeneous Sobolev representative and solves the mass equation for the difference of the sources. -/

noncomputable section

open Filter MeasureTheory
open scoped RealInnerProductSpace

namespace ChaplyginBlowup.Helmholtz

theorem potentialOf_sub (g j : gradientSpace (volume : Measure Space)) :
    potentialOf (g-j) = potentialOf g - potentialOf j :=
  (unique_potential volume 1 (by simp) (g-j).property).unique (potentialOf_mem (g-j))
    ((homogeneousSpace volume).sub_mem (potentialOf_mem g) (potentialOf_mem j))

theorem SolvesMassEquation.sub {ρ : Space → ℝ} (h₀ : 0 < ρ 0) (hρ : AEMeasurable ρ volume)
    (hb : ∀ᵐ x ∂volume, |relativeDensity ρ x| ≤ 1/2)
    {H K : VelocityL2} {u v : Potential × VelocityL2}
    (hu : SolvesMassEquation ρ H u) (hv : SolvesMassEquation ρ K v) :
    SolvesMassEquation ρ (H-K) (u-v) := by
  refine ⟨(homogeneousSpace volume).sub_mem hu.1 hv.1,?_⟩
  intro φ
  have eq : (fun x => ρ x * ⟪(H-K) x - (u-v).2 x, gradient φ x⟫) =ᵐ[volume]
      fun x => ρ x * ⟪H x-u.2 x, gradient φ x⟫ - ρ x * ⟪K x-v.2 x, gradient φ x⟫ := by
    filter_upwards [Lp.coeFn_sub H K, Lp.coeFn_sub u.2 v.2] with x hHK huv
    change (H-K) x = H x-K x at hHK
    change (u.2-v.2) x = u.2 x-v.2 x at huv
    rw [Prod.snd_sub, hHK, huv, sub_sub_sub_comm, inner_sub_left, mul_sub]
  rw [integral_congr_ae eq, integral_sub (mass_test_integrable h₀ hρ hb H u.2 φ)
    (mass_test_integrable h₀ hρ hb K v.2 φ), hu.2 φ, hv.2 φ, sub_self]

end ChaplyginBlowup.Helmholtz

namespace ChaplyginBlowup.Acoustic
open ChaplyginBlowup.Helmholtz

namespace Variables

instance {ι : Type*} : Sub (Variables ι) := ⟨fun U V =>
  ⟨U.p-V.p, U.q-V.q, U.potential-V.potential⟩⟩

theorem sub_add_cancel {ι : Type*} (U V : Variables ι) : U - V + V = U := by
  obtain ⟨p,q,f⟩ := U
  obtain ⟨P,Q,F⟩ := V
  change (⟨p-P+P,q-Q+Q,f-F+F⟩ : Variables ι) = ⟨p,q,f⟩
  simp

theorem Sobolev.sub {τ : Measure ℝ} {U V : Variables ℝ}
    (hU : U.Sobolev τ) (hV : V.Sobolev τ) : (U-V).Sobolev τ := by
  refine ⟨hU.p_meas.sub hV.p_meas, hU.q_meas.sub hV.q_meas, hU.potential_meas.sub hV.potential_meas, ?_⟩
  filter_upwards [hU.slices,hV.slices] with t hu hv
  obtain ⟨g,hg,ug⟩ := hu
  obtain ⟨j,hj,uj⟩ := hv
  refine ⟨g-j, ?_, ?_⟩
  · exact (hg.sub hj).trans (Lp.coeFn_sub g.val j.val).symm
  · rw [potentialOf_sub]
    exact (ug.sub uj).trans (Lp.coeFn_sub (potentialOf g) (potentialOf j)).symm

end Variables

theorem IsMassSource.sub {τ : Measure ℝ} {ρ : ℝ → Space → ℝ}
    (h₀ : ∀ t, 0 < ρ t 0) (hρ : ∀ t, AEMeasurable (ρ t) volume)
    (hb : ∀ t, ∀ᵐ x ∂volume, |relativeDensity (ρ t) x| ≤ 1/2)
    {J K : SpaceTime → Space} {S V : Variables ℝ}
    (hS : IsMassSource τ ρ J S) (hV : IsMassSource τ ρ K V) :
    IsMassSource τ ρ (J-K) (S-V) := by
  unfold IsMassSource at hS hV ⊢
  filter_upwards [hS,hV] with t hS hV
  obtain ⟨H,g,he,eF,eq,ep⟩ := hS
  obtain ⟨H',g',he',eF',eq',ep'⟩ := hV
  refine ⟨H-H',g-g',?_,?_,?_,?_⟩
  · rw [potentialOf_sub]
    exact SolvesMassEquation.sub (h₀ t) (hρ t) (hb t) he he'
  · exact (eF.sub eF').trans (Lp.coeFn_sub H H').symm
  · exact (eq.sub eq').trans (Lp.coeFn_sub g.val g'.val).symm
  · rw [potentialOf_sub]
    exact (ep.sub ep').trans (Lp.coeFn_sub (potentialOf g) (potentialOf g')).symm

end ChaplyginBlowup.Acoustic
