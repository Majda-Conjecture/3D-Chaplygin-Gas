import ChaplyginBlowup.OuterClosedSoundVelocityRepresentatives
import ChaplyginBlowup.ClosedBackgroundWeakPair
import ChaplyginBlowup.AcousticSkewCoefficientPath
import ChaplyginBlowup.ClosedSlabOrderedCalculus

/-! Intrinsic closed-slab derivatives and physical readouts for the
sound and velocity representatives of the finite-order inverse. -/

noncomputable section

open Set Filter MeasureTheory
open scoped ContDiff Topology RealInnerProductSpace

namespace ChaplyginBlowup.Acoustic

variable {T m : ℝ} {hT : 0 < T} {c : SpaceTime → ℝ} {v : SpaceTime → Space}

namespace ClosedSoundVelocityRepresentatives

variable (P : ClosedSoundVelocityRepresentatives hT m c v)

theorem closed_subset_collar :
    Icc 0 T ×ˢ (univ : Set Space) ⊆ Ioo (-P.η) (T+P.η) ×ˢ univ := by
  intro z hz
  exact ⟨⟨by linarith [hz.1.1,P.hη],by linarith [hz.1.2,P.hη]⟩,mem_univ _⟩

/-- The ambient differential of the representative agrees with the
differential within the manuscript slab at both time faces. -/
theorem closed_fderiv_eq :
    let S := Icc 0 T ×ˢ (univ : Set Space)
    EqOn (fderiv ℝ P.C) (fderivWithin ℝ c S) S ∧
    EqOn (fderiv ℝ P.V) (fderivWithin ℝ v S) S := by
  intro S
  have unique : UniqueDiffOn ℝ S := (uniqueDiffOn_Icc hT).prod uniqueDiffOn_univ
  have read {F : Type} [NormedAddCommGroup F] [NormedSpace ℝ F] {f g : SpaceTime → F}
      (ambient : ContDiffOn ℝ 2 g (Ioo (-P.η) (T+P.η) ×ˢ univ))
      (same : EqOn g f S) (z : SpaceTime) (hz : z ∈ S) :
      fderiv ℝ g z = fderivWithin ℝ f S z := by
    have diff := (ambient.contDiffAt ((isOpen_Ioo.prod isOpen_univ).mem_nhds
      (P.closed_subset_collar hz))).differentiableAt (by norm_num)
    exact (diff.fderivWithin (unique z hz)).symm.trans (fderivWithin_congr' same hz)
  exact ⟨read P.sound_joint P.sound_eq,read P.velocity_joint P.velocity_agree⟩

/-- All closed ordered jets of the chosen coefficients are the given jets,
including arbitrary spatial orders and one-sided mixed time derivatives. -/
theorem closed_words_eq (l : List SpaceTime) :
    let S := Icc 0 T ×ˢ (univ : Set Space)
    EqOn (orderedDerivativeWithin S l P.C) (orderedDerivativeWithin S l c) S ∧
    EqOn (orderedDerivativeWithin S l P.V) (orderedDerivativeWithin S l v) S :=
  ⟨orderedDerivativeWithin_congr_eqOn P.sound_eq l,orderedDerivativeWithin_congr_eqOn P.velocity_agree l⟩

/-- Both off-shell residuals and both Jacobi curvatures are read at
every closed time, using within time derivatives and ordinary spatial
derivatives of the given physical slices. -/
theorem closed_residuals_curvature (hm : 0 < m) :
    let S := Icc 0 T ×ˢ (univ : Set Space)
    let ρ (z : SpaceTime) := (P.C z)⁻¹
    let H (z : SpaceTime) := gradient (fun y : Space => (1-c (z.1,y)^2)/2) z.2
    let γ (z : SpaceTime) := spatialDivergence v z - fderivWithin ℝ c S z (1,v z)/c z
    let e (z : SpaceTime) := fderivWithin ℝ v S z (1,v z) + H z
    let A := velocityJacobian v
    let D := velocityJacobian e
    EqOn (relativeMassResidual ρ P.V) γ S ∧ EqOn (momentumResidual ρ P.V) e S ∧
      EqOn (velocityJacobian (momentumResidual ρ P.V)) D S ∧
      EqOn (jacobiCurvature ρ P.V) (fun z => velocityJacobian H z + γ z • A z - D z) S ∧
      EqOn (effectiveJacobiCurvature ρ P.V) (fun z => velocityJacobian H z +
        (γ z / 2) • (A z+(A z).adjoint) - (1/2 : ℝ) • (D z+(D z).adjoint)) S := by
  intro S ρ H γ e A D
  obtain ⟨dc,dv⟩ := P.closed_fderiv_eq
  have diff (z : SpaceTime) (hz : z ∈ S) : DifferentiableAt ℝ P.C z :=
    (P.sound_joint.contDiffAt ((isOpen_Ioo.prod isOpen_univ).mem_nhds
      (P.closed_subset_collar hz))).differentiableAt (by norm_num)
  have mass : EqOn (relativeMassResidual ρ P.V) γ S := by
    intro z hz
    have positive : 0 < P.C z := (half_pos hm).trans_le (P.lower z)
    rw [show relativeMassResidual ρ P.V z = _ from relativeMassResidual_inv_sound (diff z hz) positive.ne']
    simp only [spatialDivergence,eq_spatial_slice_of_eqOn P.velocity_agree hz.1,materialDerivative,
      dc hz,P.velocity_agree hz,P.sound_eq hz,γ,S]
  have enthalpy : chaplyginEnthalpy ρ = fun z => (1-P.C z^2)/2 := by
    funext z
    simp only [chaplyginEnthalpy,ρ,inv_inv]
  have grad : EqOn (spatialGradient (chaplyginEnthalpy ρ)) H S := by
    intro z hz
    have dH : DifferentiableAt ℝ (fun q => (1-P.C q^2)/2) z := by
      have dC := diff z hz
      fun_prop
    rw [enthalpy,spatialGradient_slice dH]
    change gradient (fun y => (1-P.C (z.1,y)^2)/2) z.2 = gradient (fun y => (1-c (z.1,y)^2)/2) z.2
    exact congrArg (fun q : Space → ℝ => gradient (fun y => (1-q y^2)/2) z.2)
      (eq_spatial_slice_of_eqOn P.sound_eq hz.1)
  have momentum : EqOn (momentumResidual ρ P.V) e S := by
    intro z hz
    simp only [momentumResidual,materialDerivative,dv hz,P.velocity_agree hz,grad hz,e,S]
  have jac {f g : SpaceTime → Space} (h : EqOn f g S) : EqOn (velocityJacobian f) (velocityJacobian g) S := by
    intro z hz
    simp only [velocityJacobian,eq_spatial_slice_of_eqOn h hz.1]
  refine ⟨mass,momentum,jac momentum,?_,?_⟩
  · intro z hz
    simp only [jacobiCurvature,jac grad hz,mass hz,jac P.velocity_agree hz,jac momentum hz,A,D]
  · intro z hz
    simp only [effectiveJacobiCurvature,jac grad hz,mass hz,jac P.velocity_agree hz,jac momentum hz,A,D]

/-- The mass Hilbert-space measure used for the inverse is exactly the
measure associated with the original density on the physical time slab. -/
theorem mass_measure_eq :
    slabMassMeasure T (fun z => (P.C z)⁻¹) = slabMassMeasure T (fun z => (c z)⁻¹) := by
  apply withDensity_congr_ae
  apply ae_slab_of_forall_interior
  intro z hz
  simp only [Function.comp_apply,P.sound_eq ⟨Ioo_subset_Icc_self hz.1,hz.2⟩]

/-- The same scalar and velocity fields satisfy the weak equations with
the original sound, velocity, and original physical scalar forcing. -/
theorem weak_physical_pair {f p : SpaceTime → ℝ} {F w : SpaceTime → Space}
    (h : IsWeakChaplyginPair T P.C P.V (fun z => (P.C z)⁻¹^2*f z) F p w) :
    IsWeakChaplyginPair T c v (fun z => (c z)⁻¹^2*f z) F p w :=
  h.of_closed_background_eqOn P.sound_eq P.velocity_agree
    (ae_slab_of_forall_interior fun z hz => by simp only [P.sound_eq ⟨Ioo_subset_Icc_self hz.1,hz.2⟩])

/-- The physical acoustic energy readout and the weighted pressure operator
are equal on every original time slice. -/
theorem closed_energy_readout (w : SpaceTime → AcousticFibre) (a R : ℝ) :
    let S := Icc 0 T ×ˢ (univ : Set Space)
    EqOn (fun z => energyPairMap (P.C z^2*(w z).fst,(w z).snd))
      (fun z => energyPairMap (c z^2*(w z).fst,(w z).snd)) S ∧
    EqOn (weightedPressureOperator a R P.C P.V) (weightedPressureOperator a R c v) S := by
  intro S
  refine ⟨fun z hz => by simp only [P.sound_eq hz],?_⟩
  intro z hz
  simp only [weightedPressureOperator,velocitySkew,velocityJacobian,P.velocity_agree hz,P.sound_eq hz,
    eq_spatial_slice_of_eqOn P.velocity_agree hz.1]

end ClosedSoundVelocityRepresentatives
end ChaplyginBlowup.Acoustic
