import ChaplyginBlowup.AcousticWeakFluxWordsC1
import ChaplyginBlowup.AcousticWeakFluxCommutatorC1
import ChaplyginBlowup.AcousticCanonicalFluxRemainder

/-! Differentiated acoustic weak equations on the finite-time
background, with their original commutators and exact representatives. -/

noncomputable section

open Set Filter MeasureTheory
open scoped ContDiff ENNReal RealInnerProductSpace

namespace ChaplyginBlowup.Acoustic

open TimeSobolev Helmholtz

set_option maxHeartbeats 5200000 in
/-- Separate the precise top slots and lower remainders of the actual
pressure and potential fluxes on a finite-time background. -/
theorem weak_ordered_acoustic_balance_separate_flux_of_contDiffOne_coefficients {I : Set ℝ} (hI : IsOpen I) {n : ℕ}
    {c : SpaceTime → ℝ} {v : SpaceTime → Space}
    (hc : ContDiffOn ℝ 1 c (Prod.fst ⁻¹' I)) (hc₀ : ∀ z ∈ Prod.fst ⁻¹' I, c z ≠ 0)
    (hv : ContDiffOn ℝ 1 v (Prod.fst ⁻¹' I))
    (hρ : ∀ k : List Space, k.length ≤ n+1 → ContDiffOn ℝ 1
      (orderedDerivative (k.map fun d => ((0,d) : SpaceTime)) (fun z => (c z)⁻¹)) (Prod.fst ⁻¹' I))
    (hc₃ : ∀ k : List Space, k.length ≤ n+1 → ContDiffOn ℝ 1
      (orderedDerivative (k.map fun d => ((0,d) : SpaceTime)) (fun z => (c z)^3)) (Prod.fst ⁻¹' I))
    (hV : ∀ (i : Fin 3) (k : List Space), k.length ≤ n+1 → ContDiffOn ℝ 1
      (orderedDerivative (k.map fun d => ((0,d) : SpaceTime)) (fun z => v z i)) (Prod.fst ⁻¹' I))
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
  obtain ⟨hP,hψ⟩ := weak_acoustic_spatialWords_of_contDiffOne_coefficients hI
    (fun k hk => hρ k hk.le) (fun k hk => hc₃ k hk.le) (fun i k hk => hV i k hk.le)
    hMass hPotential hJets l hl.le
  let C (z : SpaceTime) : Space := WithLp.toLp 2 (fun i => weakAcousticVectorCommutator c v U l i z)
  have hM : WeakBalanceOn I (U l).p (A+C) (G l) := by
    apply hP.congr_time (fun _ _ => rfl) ?_ (fun _ _ => rfl)
    intro z _
    apply PiLp.ext
    intro i
    simp only [weakSpatialProductWord_split,Pi.sub_apply,Pi.add_apply,
      PiLp.add_apply,A,C,weakAcousticVectorCommutator,vectorFlux,PiLp.sub_apply,PiLp.smul_apply,
      smul_eq_mul]
    ring
  have hD (i : Fin 3) := weakAcousticVectorCommutator_derivative_of_contDiffOne_coefficients hI hc hv hc₀ hρ hV J i i U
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
    have hV : ContDiffOn ℝ 1 (fun z : SpaceTime => v z i) (Prod.fst ⁻¹' I) :=
      (EuclideanSpace.proj i : Space →L[ℝ] ℝ).contDiff.comp_contDiffOn hv
    have hInv : ContDiffOn ℝ 1 (fun z : SpaceTime => (c z)⁻¹) (Prod.fst ⁻¹' I) := hc.inv hc₀
    have hClosed : IsLocallyClosed ((Prod.fst : SpaceTime → ℝ) ⁻¹' I) :=
      (hI.preimage continuous_fst).isLocallyClosed
    have h₁ := (hLocQ i).mul_continuousOn hInv.continuousOn hClosed
    have h₂ := hLocP.mul_continuousOn hV.continuousOn hClosed
    convert h₁.sub h₂ using 1
    funext z
    simp only [A,vectorFlux,PiLp.sub_apply,PiLp.smul_apply,smul_eq_mul,Pi.sub_apply]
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

set_option maxHeartbeats 8000000 in
/-- Interpret the same scalar commutator and gradient as a canonical
Sobolev source, at the spatial order of the given fields. -/
theorem weakAcousticScalarCommutator_sobolev_of_contDiffOne_coefficients {T : ℝ} {n : ℕ}
    {c : SpaceTime → ℝ} {v : SpaceTime → Space}
    (hc : ContDiffOn ℝ 1 c (Prod.fst ⁻¹' Ioo 0 T))
    (hv : ContDiffOn ℝ 1 v (Prod.fst ⁻¹' Ioo 0 T))
    (hc₃ : ∀ k : List Space, k.length ≤ n+1 → ContDiffOn ℝ 1
      (orderedDerivative (k.map fun d => ((0,d) : SpaceTime)) (fun z => (c z)^3)) (Prod.fst ⁻¹' Ioo 0 T))
    (hV : ∀ (i : Fin 3) (k : List Space), k.length ≤ n+1 → ContDiffOn ℝ 1
      (orderedDerivative (k.map fun d => ((0,d) : SpaceTime)) (fun z => v z i)) (Prod.fst ⁻¹' Ioo 0 T))
    (U : List Space → Variables ℝ)
    (hp : ∀ l e, l.length < n+1 → IsSlabWeakSpatialDerivative (Ioo 0 T) e (U l).p (U (e::l)).p)
    (hq : ∀ l e, l.length < n+1 → ∀ i : Fin 3, IsSlabWeakSpatialDerivative (Ioo 0 T) e
      (fun z => (U l).q z i) (fun z => (U (e::l)).q z i))
    (i : Fin (n+1) → Fin 3) :
    let τ := timeMeasure T
    let W := List.ofFn fun j => axis (i j)
    let B := weakAcousticScalarCommutator c v U W
    let K := weakAcousticFluxGradientFirst i (fun z => scalarFluxMap (c z) (v z)) U
    let R (z : SpaceTime) := WithLp.toLp 2 (fun d => scalarFluxDerivativeRemainder i d c v U z)
    MemLp B 2 (τ.prod volume) → MemLp (K+R) 2 (τ.prod volume) →
    (⟨0,K+R,B⟩ : Variables ℝ).Sobolev τ := by
  intro τ W B K R hB hQ
  apply Variables.sobolev_of_slabWeakGradient aestronglyMeasurable_const hB hQ
  intro d
  have hHead (z : SpaceTime) : K z d =
      weakAcousticFluxFirstSlot i d (fun w => scalarFluxMap (c w) (v w)) U z := by
    let P : Space →L[ℝ] ℝ := EuclideanSpace.proj d
    change P (∑ j : Fin 3, weakAcousticFluxFirstSlot i j (fun w => scalarFluxMap (c w) (v w)) U z • axis j) = _
    rw [map_sum]
    simp [P,PiLp.proj_apply,smul_eq_mul,axis,PiLp.single_apply,mul_ite]
  have hCoord : (fun z : SpaceTime => (K+R) z d) =
      (fun z => weakAcousticFluxFirstSlot i d (fun w => scalarFluxMap (c w) (v w)) U z)+
        scalarFluxDerivativeRemainder i d c v U := by
    funext z
    change K z d+R z d =
      weakAcousticFluxFirstSlot i d (fun w => scalarFluxMap (c w) (v w)) U z+
        scalarFluxDerivativeRemainder i d c v U z
    rw [hHead]
  change IsSlabWeakSpatialDerivative (Ioo 0 T) (axis d) B (fun z => (K+R) z d)
  rw [hCoord]
  exact weakAcousticScalarCommutator_derivative_of_contDiffOne_coefficients isOpen_Ioo hc hv hc₃ hV i d U
    (fun l hl => hp l (axis d) hl) (fun j l hl => hq l (axis d) hl j)

end ChaplyginBlowup.Acoustic
