import ChaplyginBlowup.AcousticWeakFluxSourceIdentity
import ChaplyginBlowup.AcousticTimeExtension

/-! The once-differentiated coefficients occur with positive signs in the
total acoustic sources. Removing these terms leaves the lower-order
Leibniz sums. The identities hold for actual weak spatial jets. -/

noncomputable section

open MeasureTheory Set
open scoped ContDiff RealInnerProductSpace

namespace ChaplyginBlowup.Acoustic

set_option maxHeartbeats 5200000 in
theorem weak_ordered_acoustic_balance_separate_flux {I : Set ℝ} (hI : IsOpen I) {n : ℕ}
    {c : SpaceTime → ℝ} {v : SpaceTime → Space}
    (hc : ContDiffOn ℝ ∞ c (Prod.fst ⁻¹' I)) (hc₀ : ∀ z ∈ Prod.fst ⁻¹' I, c z ≠ 0)
    (hv : ContDiffOn ℝ ∞ v (Prod.fst ⁻¹' I))
    (U : List Space → Variables ℝ) (G β : List Space → SpaceTime → ℝ)
    (hMass : WeakBalanceOn I (U []).p
      (fun z => vectorFlux (c z) (v z) ((U []).q z) ((U []).p z)) (G []))
    (hPotential : WeakBalanceOn I (U []).potential 0
      (fun z => scalarFlux (c z) (v z) ((U []).q z) ((U []).p z)+β [] z))
    (hJets : ∀ l : List Space, ∀ e : Space, l.length < n+1 →
      IsSlabWeakSpatialDerivative I e (U l).p (U (e::l)).p ∧
      IsSlabWeakSpatialDerivative I e (U l).potential (U (e::l)).potential ∧
      IsSlabWeakSpatialDerivative I e (G l) (G (e::l)) ∧
      IsSlabWeakSpatialDerivative I e (β l) (β (e::l)) ∧
      ∀ i : Fin 3, IsSlabWeakSpatialDerivative I e (fun z => (U l).q z i) (fun z => (U (e::l)).q z i))
    (J : Fin (n+1) → Fin 3) :
    let l := List.ofFn (fun j => axis (J j))
    let A z := vectorFlux (c z) (v z) ((U l).q z) ((U l).p z)
    let B z := scalarFlux (c z) (v z) ((U l).q z) ((U l).p z)
    let H := weakAcousticFluxDivergenceFirst J (fun z => vectorFluxMap (c z) (v z)) U
    let L := ∑ i : Fin 3, vectorFluxDerivativeRemainder J i i c v U
    WeakBalanceOn I (U l).p A (G l+H+L) ∧
      WeakBalanceOn I (U l).potential 0 (B+(β l+weakAcousticScalarCommutator c v U l)) := by
  intro l A B H L
  have hl : l.length = n+1 := by simp [l]
  obtain ⟨hP,hψ⟩ := weak_acoustic_spatialWords hI hc hc₀ hv hMass hPotential hJets l hl.le
  let C (z : SpaceTime) : Space := WithLp.toLp 2 (fun i => weakAcousticVectorCommutator c v U l i z)
  have hM : WeakBalanceOn I (U l).p (A+C) (G l) := by
    apply hP.congr_time (fun _ _ => rfl) ?_ (fun _ _ => rfl)
    intro z _
    apply PiLp.ext
    intro i
    simp only [weakSpatialProductWord_split,Pi.sub_apply,Pi.add_apply,PiLp.toLp_apply,
      PiLp.add_apply,A,C,weakAcousticVectorCommutator,vectorFlux,PiLp.sub_apply,PiLp.smul_apply,
      smul_eq_mul]
    ring
  have hD (i : Fin 3) := weakAcousticVectorCommutator_derivative hI hc hv hc₀ J i i U
    (fun l hj => (hJets l (axis i) hj).1) (fun l hj => (hJets l (axis i) hj).2.2.2.2 i)
  have he : l = axis (J 0)::List.ofFn (fun j : Fin n => axis (J j.succ)) := List.ofFn_succ
  have hLoc := hJets (List.ofFn (fun j : Fin n => axis (J j.succ))) (axis (J 0)) (by simp)
  have hLocP : LocallyIntegrableOn (U l).p (Prod.fst ⁻¹' I) volume := by
    rw [he]
    exact hLoc.1.derivative_local
  have hLocG : LocallyIntegrableOn (G l) (Prod.fst ⁻¹' I) volume := by
    rw [he]
    exact hLoc.2.2.1.derivative_local
  have hLocQ (i : Fin 3) : LocallyIntegrableOn (fun z => (U l).q z i) (Prod.fst ⁻¹' I) volume := by
    rw [he]
    exact (hLoc.2.2.2.2 i).derivative_local
  have hLocA (i : Fin 3) : LocallyIntegrableOn (fun z => A z i) (Prod.fst ⁻¹' I) volume := by
    have hV : ContDiffOn ℝ ∞ (fun z : SpaceTime => v z i) (Prod.fst ⁻¹' I) :=
      (EuclideanSpace.proj i : Space →L[ℝ] ℝ).contDiff.comp_contDiffOn hv
    have hInv : ContDiffOn ℝ ∞ (fun z : SpaceTime => (c z)⁻¹) (Prod.fst ⁻¹' I) := hc.inv hc₀
    have hClosed : IsLocallyClosed ((Prod.fst : SpaceTime → ℝ) ⁻¹' I) :=
      (hI.preimage continuous_fst).isLocallyClosed
    have h₁ := (hLocQ i).mul_continuousOn hInv.continuousOn hClosed
    have h₂ := hLocP.mul_continuousOn hV.continuousOn hClosed
    convert h₁.sub h₂ using 1
    funext z
    simp only [A,vectorFlux,PiLp.sub_apply,PiLp.smul_apply,smul_eq_mul,Pi.sub_apply,Pi.mul_apply]
    ring
  have hNew := hM.divergence_to_source hLocP hLocA hLocG hD
  constructor
  · apply hNew.congr_time (fun _ _ => rfl) (fun _ _ => rfl)
    intro z _
    simp only [H,L,Pi.add_apply,Finset.sum_apply,weakAcousticFluxDivergenceFirst,
      Finset.sum_add_distrib,add_assoc]
  · apply hψ.congr_time (fun _ _ => rfl) (fun _ _ => rfl)
    intro z _
    have hInner : ⟪v z,(U l).q z⟫ = ∑ i : Fin 3, (U l).q z i*v z i := by
      rw [EuclideanSpace.inner_eq_star_dotProduct,dotProduct]
      apply Finset.sum_congr rfl
      intro i _
      simp [mul_comm]
    simp only [weakSpatialProductWord_split,B,scalarFlux,weakAcousticScalarCommutator,
      Finset.sum_apply,Pi.add_apply,Pi.sub_apply,Finset.sum_add_distrib,
      hInner]
    ring

end ChaplyginBlowup.Acoustic
