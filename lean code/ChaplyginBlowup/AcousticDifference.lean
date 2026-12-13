import ChaplyginBlowup.AcousticMassSourceAlgebra
import ChaplyginBlowup.AcousticWeakLocalization
import ChaplyginBlowup.AcousticEnergyCurve
import ChaplyginBlowup.TimeSobolevTrace

/-! The difference of two solutions on the same physical background
satisfies the original zero-trace acoustic equations with differenced sources. -/

noncomputable section

open Set Filter MeasureTheory
open scoped RealInnerProductSpace

namespace ChaplyginBlowup.Acoustic

open TimeSobolev

theorem WeakBalanceOn.sub {I : Set ℝ} {p q b d : SpaceTime → ℝ} {A C : SpaceTime → Space}
    (hp : WeakBalanceOn I p A b) (hq : WeakBalanceOn I q C d) :
    WeakBalanceOn I (p-q) (A-C) (b-d) := by
  intro φ hφ hK hI
  obtain ⟨hPi,hP⟩ := hp φ hφ hK hI
  obtain ⟨hQi,hQ⟩ := hq φ hφ hK hI
  have he : balanceTest (p-q) (A-C) (b-d) φ = balanceTest p A b φ-balanceTest q C d φ := by
    funext z
    simp only [balanceTest,Pi.sub_apply,inner_sub_left]
    ring
  rw [he]
  refine ⟨hPi.sub hQi,?_⟩
  change (∫ z, balanceTest p A b φ z - balanceTest q C d φ z) = 0
  rw [integral_sub hPi hQi,hP,hQ,sub_zero]

theorem Variables.kineticPair_sub (U V : Variables ℝ) :
    (U-V).kineticPair = U.kineticPair-V.kineticPair := by
  funext z
  change energyPairMap (U.p z - V.p z,U.q z - V.q z) =
    energyPairMap (U.p z,U.q z) - energyPairMap (V.p z,V.q z)
  exact energyPairMap.map_sub (U.p z,U.q z) (V.p z,V.q z)

theorem acoustic_kineticTrace_sub {T : ℝ} (U V : Variables ℝ) (E F : Trace T EnergySpace)
    (hU : ∀ t : Icc 0 T, (fun x => U.kineticPair (t,x)) =ᵐ[volume] E t)
    (hV : ∀ t : Icc 0 T, (fun x => V.kineticPair (t,x)) =ᵐ[volume] F t) :
    ∀ t : Icc 0 T, (fun x => (U-V).kineticPair (t,x)) =ᵐ[volume] (E-F) t := by
  intro t
  rw [ContinuousMap.sub_apply,Variables.kineticPair_sub]
  exact ((hU t).sub (hV t)).trans ((Lp.coeFn_sub (E t) (F t)).symm)

set_option maxHeartbeats 3000000 in
theorem acoustic_balances_sub {I : Set ℝ}
    (U V H J : Variables ℝ) (c γ : SpaceTime → ℝ) (v : SpaceTime → Space)
    (hP : WeakBalanceOn I U.p (fun z => vectorFlux (c z) (v z) (U.q z) (U.p z))
      (fun z => H.p z + 2*γ z*U.p z))
    (hQ : WeakBalanceOn I V.p (fun z => vectorFlux (c z) (v z) (V.q z) (V.p z))
      (fun z => J.p z + 2*γ z*V.p z))
    (hΨ : WeakBalanceOn I U.potential 0
      (fun z => scalarFlux (c z) (v z) (U.q z) (U.p z) + H.potential z))
    (hΦ : WeakBalanceOn I V.potential 0
      (fun z => scalarFlux (c z) (v z) (V.q z) (V.p z) + J.potential z)) :
    WeakBalanceOn I (U-V).p (fun z => vectorFlux (c z) (v z) ((U-V).q z) ((U-V).p z))
      (fun z => (H-J).p z + 2*γ z*(U-V).p z) ∧
    WeakBalanceOn I (U-V).potential 0
      (fun z => scalarFlux (c z) (v z) ((U-V).q z) ((U-V).p z) + (H-J).potential z) := by
  have hA : (fun z => vectorFlux (c z) (v z) (U.q z) (U.p z)) -
      (fun z => vectorFlux (c z) (v z) (V.q z) (V.p z)) =
      fun z => vectorFlux (c z) (v z) ((U-V).q z) ((U-V).p z) := by
    funext z
    change vectorFlux (c z) (v z) (U.q z) (U.p z) - vectorFlux (c z) (v z) (V.q z) (V.p z) =
      vectorFlux (c z) (v z) (U.q z-V.q z) (U.p z-V.p z)
    simp only [vectorFlux,smul_sub,sub_smul]
    abel
  have hB : (fun z => H.p z+2*γ z*U.p z)-(fun z => J.p z+2*γ z*V.p z) =
      fun z => (H-J).p z+2*γ z*(U-V).p z := by
    funext z
    change (H.p z+2*γ z*U.p z)-(J.p z+2*γ z*V.p z) =
      (H.p z-J.p z)+2*γ z*(U.p z-V.p z)
    ring
  have he : (fun z => scalarFlux (c z) (v z) (U.q z) (U.p z)+H.potential z) -
      (fun z => scalarFlux (c z) (v z) (V.q z) (V.p z)+J.potential z) =
      fun z => scalarFlux (c z) (v z) ((U-V).q z) ((U-V).p z)+(H-J).potential z := by
    funext z
    change (scalarFlux (c z) (v z) (U.q z) (U.p z)+H.potential z) -
      (scalarFlux (c z) (v z) (V.q z) (V.p z)+J.potential z) =
      scalarFlux (c z) (v z) (U.q z-V.q z) (U.p z-V.p z)+(H.potential z-J.potential z)
    simp only [scalarFlux,inner_sub_right]
    ring
  constructor
  · change WeakBalanceOn I (U.p-V.p) _ _
    simpa only [hA,hB] using hP.sub hQ
  · change WeakBalanceOn I (U.potential-V.potential) _ _
    simpa only [he,sub_zero] using hΨ.sub hΦ

end ChaplyginBlowup.Acoustic
