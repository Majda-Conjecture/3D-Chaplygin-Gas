import ChaplyginBlowup.AcousticCanonicalFluxRemainder
import ChaplyginBlowup.AcousticFamilyMassSources
import ChaplyginBlowup.AcousticFamilySourceNorm
import ChaplyginBlowup.AcousticWeakDifferentiatedEquations

/-! Exact ordinary source left after removing the same-order acoustic
terms. The differentiated pressure uses the physical density, and the
scalar flux commutator uses the ordinary gradient projection. -/

noncomputable section

open Set Filter MeasureTheory
open scoped ENNReal

namespace ChaplyginBlowup.Acoustic

open ChaplyginBlowup.Dyadic Helmholtz

variable {A : Type*} [Fintype A] [MeasurableSpace A] [MeasurableSingletonClass A]

set_option maxHeartbeats 16800000 in
theorem exists_acousticOrdinaryDifferentiatedRemainder (τ : Measure ℝ) [SFinite τ]
    {ρ : ℝ → Space → ℝ} (hρ₀ : ∀ t, 0 < ρ t 0) (mρ : Measurable (Function.uncurry ρ))
    (hρ : ∀ t, ∀ᵐ x ∂volume, |relativeDensity (ρ t) x| ≤ annularDensityThreshold)
    (B C S V W : A → Variables ℝ)
    (hB : ∀ i, (B i).Sobolev τ) (hC : ∀ i, (C i).Sobolev τ)
    (hS : ∀ i, (S i).Sobolev τ) (hV : ∀ i, (V i).Sobolev τ) (hW : ∀ i, (W i).Sobolev τ)
    (J K L F G H : A → SpaceTime → Space) (r : A → SpaceTime → ℝ)
    (hJ : ∀ i, IsMassSource τ ρ (J i) (B i))
    (hK : ∀ i, IsMassSource τ ρ (K i) (V i))
    (hL : ∀ i, IsMassSource τ ρ (L i) (W i))
    (hF : ∀ i, IsMassSource τ (fun _ _ => 1) (F i) (S i))
    (hPressure : ∀ i, J i =ᵐ[τ.prod volume] K i+L i+G i)
    (hFlux : ∀ i, (C i).q =ᵐ[τ.prod volume] F i+H i)
    (mG : ∀ i, AEStronglyMeasurable (G i) (τ.prod volume))
    (mH : ∀ i, AEStronglyMeasurable (H i) (τ.prod volume))
    (mr : ∀ i, AEStronglyMeasurable (r i) (τ.prod volume))
    (hG : ∀ i, ∀ᵐ t ∂τ, MemLp (fun x => G i (t,x)) 2 volume)
    (hH : ∀ i, ∀ᵐ t ∂τ, MemLp (fun x => H i (t,x)) 2 volume) :
    ∃ O : A → Variables ℝ,
      (∀ i, (O i).p = r i ∧ (O i).Sobolev τ ∧
        (B i).potential+(C i).potential =ᵐ[τ.prod volume] (S i+V i+W i+O i).potential) ∧
      ordinaryNorm τ (familyKinetic O) ≤ ordinaryNorm τ (componentNorm r)+
        ENNReal.ofReal massEstimateConstant *
          (ordinaryNorm τ (componentNorm G)+ordinaryNorm τ (componentNorm H)) := by
  let oneDensity : ℝ → Space → ℝ := fun _ _ => 1
  have hOne (t : ℝ) : ∀ᵐ x ∂(volume : Measure Space),
      |relativeDensity (oneDensity t) x| ≤ annularDensityThreshold := by
    filter_upwards [] with x
    simp [oneDensity,relativeDensity,annularDensityThreshold_pos.le]
  have hOne₀ (t : ℝ) : 0 < oneDensity t 0 := zero_lt_one
  have mOne : Measurable (Function.uncurry oneDensity) := measurable_const
  have hρm (t : ℝ) : AEMeasurable (ρ t) (volume : Measure Space) :=
    (mρ.comp (measurable_const.prodMk measurable_id)).aemeasurable
  have hHalf (t : ℝ) : ∀ᵐ x ∂(volume : Measure Space), |relativeDensity (ρ t) x| ≤ 1/2 :=
    (hρ t).mono fun _ hx => hx.trans annularDensityThreshold_le_half
  have hHalfOne (t : ℝ) : ∀ᵐ x ∂(volume : Measure Space),
      |relativeDensity (oneDensity t) x| ≤ 1/2 :=
    (hOne t).mono fun _ hx => hx.trans annularDensityThreshold_le_half
  have hProjectP := family_mass_acoustic_sources τ hρ₀ mρ hρ r G mr mG hG
  rcases hProjectP with ⟨P,U,g,hP,hOrdP,_⟩
  let zeroSource : A → SpaceTime → ℝ := fun _ _ => 0
  have hProjectQ := family_mass_acoustic_sources τ hOne₀ mOne hOne zeroSource H
    (fun _ => aestronglyMeasurable_const) mH hH
  rcases hProjectQ with ⟨Q,Y,k,hQ,hOrdQ,_⟩
  have hMP (i : A) : IsMassSource τ ρ (G i) (P i) := by
    rcases hP i with ⟨_,_,hs,hRep⟩
    filter_upwards [hRep] with t ht
    exact ⟨U i t,g i t,hs t,ht.1,ht.2.1,ht.2.2⟩
  have hMQ (i : A) : IsMassSource τ oneDensity (H i) (Q i) := by
    rcases hQ i with ⟨_,_,hs,hRep⟩
    filter_upwards [hRep] with t ht
    exact ⟨Y i t,k i t,hs t,ht.1,ht.2.1,ht.2.2⟩
  have hp (i : A) : (B i-V i-W i).potential =ᵐ[τ.prod volume] (P i).potential := by
    have h := ((hJ i).sub hρ₀ hρm hHalf (hK i)).sub hρ₀ hρm hHalf (hL i)
    have he : J i-K i-L i =ᵐ[τ.prod volume] G i := by
      filter_upwards [hPressure i] with z hz
      change J i z-K i z-L i z = G i z
      rw [show J i z = K i z+L i z+G i z from hz]
      abel
    exact (h.congr_raw he).potential_ae_eq hρ₀ hρm hHalf (hMP i)
      (((hB i).sub (hV i)).sub (hW i)).potential_meas (hP i).2.1.potential_meas
  have hq (i : A) : (C i-S i).potential =ᵐ[τ.prod volume] (Q i).potential := by
    have h := IsMassSource.canonicalFlux_remainder (hC i) (hS i) (hFlux i) (hF i)
    exact h.2.potential_ae_eq hOne₀ (fun _ => aemeasurable_const) hHalfOne (hMQ i)
      h.1.potential_meas (hQ i).2.1.potential_meas
  let O (i : A) := P i+Q i
  refine ⟨O,?_,?_⟩
  · intro i
    refine ⟨?_,(hP i).2.1.add (hQ i).2.1,?_⟩
    · change (P i).p+(Q i).p = r i
      rw [(hP i).1,(hQ i).1]
      exact add_zero _
    · filter_upwards [hp i,hq i] with z hpz hqz
      change (B i).potential z-(V i).potential z-(W i).potential z = (P i).potential z at hpz
      change (C i).potential z-(S i).potential z = (Q i).potential z at hqz
      change (B i).potential z+(C i).potential z =
        (S i).potential z+(V i).potential z+(W i).potential z+
          ((P i).potential z+(Q i).potential z)
      rw [← hpz,← hqz]
      ring
  · have hZ : ordinaryNorm τ (componentNorm zeroSource) = 0 := by
      simp [ordinaryNorm,componentNorm,zeroSource]
    rw [hZ,zero_add] at hOrdQ
    calc
      _ ≤ ordinaryNorm τ (familyKinetic P)+ordinaryNorm τ (familyKinetic Q) :=
        ordinary_familyKinetic_add_le P Q
          (componentNorm_meas fun i => (hP i).2.1.kinetic_meas)
          (componentNorm_meas fun i => (hQ i).2.1.kinetic_meas)
      _ ≤ _ := (add_le_add hOrdP hOrdQ).trans_eq (by rw [mul_add,add_assoc])

set_option maxHeartbeats 12500000 in
theorem exists_acousticOrderedRemainder_balances (τ : Measure ℝ) [SFinite τ]
    {I : Set ℝ} (hI : MeasurableSet I) (hτ : (volume : Measure ℝ).restrict I ≤ τ)
    {n : ℕ} {c : SpaceTime → ℝ} {v : SpaceTime → Space}
    {ρ : ℝ → Space → ℝ} (hρ₀ : ∀ t, 0 < ρ t 0) (mρ : Measurable (Function.uncurry ρ))
    (hρ : ∀ t, ∀ᵐ x ∂volume, |relativeDensity (ρ t) x| ≤ annularDensityThreshold)
    (U : List Space → Variables ℝ) (G β : List Space → SpaceTime → ℝ) :
    let W := Fin (n+1) → Fin 3
    let w (i : W) := List.ofFn fun j => axis (i j)
    let d (i : W) := weakAcousticFluxDivergenceFirst i (fun z => vectorFluxMap (c z) (v z)) U
    let e (i : W) := ∑ k : Fin 3, vectorFluxDerivativeRemainder i k k c v U
    let p (i : W) (z : SpaceTime) := vectorFlux (c z) (v z) ((U (w i)).q z) ((U (w i)).p z)
    let q (i : W) (z : SpaceTime) := scalarFlux (c z) (v z) ((U (w i)).q z) ((U (w i)).p z)
    (∀ i, WeakBalanceOn I (U (w i)).p (p i) (G (w i)+d i+e i)) →
    (∀ i, WeakBalanceOn I (U (w i)).potential 0
      (q i+(β (w i)+weakAcousticScalarCommutator c v U (w i)))) →
    ∀ (B C S V A : W → Variables ℝ),
    (∀ i, (B i).Sobolev τ) → (∀ i, (C i).Sobolev τ) →
    (∀ i, (S i).Sobolev τ) → (∀ i, (V i).Sobolev τ) → (∀ i, (A i).Sobolev τ) →
    (∀ i, (S i).p = extendTime I (d i)) →
    (∀ i, β (w i) =ᵐ[τ.prod volume] (B i).potential) →
    (∀ i, weakAcousticScalarCommutator c v U (w i) =ᵐ[τ.prod volume] (C i).potential) →
    ∀ (J K L F H' H : W → SpaceTime → Space),
    (∀ i, IsMassSource τ ρ (J i) (B i)) →
    (∀ i, IsMassSource τ ρ (K i) (V i)) →
    (∀ i, IsMassSource τ ρ (L i) (A i)) →
    (∀ i, IsMassSource τ (fun _ _ => 1) (F i) (S i)) →
    (∀ i, J i =ᵐ[τ.prod volume] K i+L i+H' i) →
    (∀ i, (C i).q =ᵐ[τ.prod volume] F i+H i) →
    (∀ i, AEStronglyMeasurable (H' i) (τ.prod volume)) →
    (∀ i, AEStronglyMeasurable (H i) (τ.prod volume)) →
    (∀ i, AEStronglyMeasurable (G (w i)+e i) (τ.prod volume)) →
    (∀ i, ∀ᵐ t ∂τ, MemLp (fun x => H' i (t,x)) 2 volume) →
    (∀ i, ∀ᵐ t ∂τ, MemLp (fun x => H i (t,x)) 2 volume) →
    let r (i : W) := G (w i)+e i-(V i).p-(A i).p
    let Z (i : W) := S i+V i+A i
    ∃ O : W → Variables ℝ,
      (∀ i, (O i).Sobolev τ ∧
        WeakBalanceOn I (U (w i)).p (p i) ((O i).p+(Z i).p) ∧
        WeakBalanceOn I (U (w i)).potential 0 (q i+((O i).potential+(Z i).potential))) ∧
      ordinaryNorm τ (familyKinetic O) ≤ ordinaryNorm τ (componentNorm r)+
        ENNReal.ofReal massEstimateConstant *
          (ordinaryNorm τ (componentNorm H')+ordinaryNorm τ (componentNorm H)) := by
  classical
  intro W w d e p q hMass hPotential B C S V A hB hC hS hV hA hS₀ hβ hΦ
    J K L F H' H hJ hK hL hF hPressure hFlux mH' mH mG hH' hH r Z
  letI : MeasurableSpace W := ⊤
  letI : MeasurableSingletonClass W := ⟨fun _ => trivial⟩
  have mr (i : W) : AEStronglyMeasurable (r i) (τ.prod volume) :=
    ((mG i).sub (hV i).p_meas).sub (hA i).p_meas
  obtain ⟨O,hO,hOrd⟩ := exists_acousticOrdinaryDifferentiatedRemainder τ hρ₀ mρ hρ
    B C S V A hB hC hS hV hA J K L F H' H r hJ hK hL hF hPressure hFlux mH' mH mr hH' hH
  have hμ : ((volume : Measure ℝ).restrict I).prod (volume : Measure Space) ≤ τ.prod volume :=
    Measure.prod_mono hτ le_rfl
  refine ⟨O,fun i => ⟨(hO i).2.1,?_,?_⟩,hOrd⟩
  · apply (hMass i).congr_time (fun _ _ => rfl) (fun _ _ => rfl)
    intro z hz
    have hSource : (S i).p z = d i z := by
      rw [hS₀ i,extendTime,indicator_of_mem hz]
    change G (w i) z+d i z+e i z = (O i).p z+((S i).p z+(V i).p z+(A i).p z)
    rw [(hO i).1,hSource]
    dsimp only [r,Pi.sub_apply,Pi.add_apply]
    ring
  · apply (hPotential i).source_congr_ae hI
    filter_upwards [ae_mono hμ (hβ i),ae_mono hμ (hΦ i),ae_mono hμ (hO i).2.2]
      with z hz hCz hSum
    change q i z+(β (w i) z+weakAcousticScalarCommutator c v U (w i) z) =
      q i z+((O i).potential z+(Z i).potential z)
    rw [hz,hCz]
    change (B i).potential z+(C i).potential z =
      (Z i).potential z+(O i).potential z at hSum
    rw [hSum,add_comm ((Z i).potential z)]

end ChaplyginBlowup.Acoustic
