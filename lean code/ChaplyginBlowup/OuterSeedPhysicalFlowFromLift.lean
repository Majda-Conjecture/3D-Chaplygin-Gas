import ChaplyginBlowup.PreparedPacketPulledProfileVelocity
import ChaplyginBlowup.OuterSeedPhaseGraphFlow
import ChaplyginBlowup.ClosedSlabJointFlow

/-! Compose the flow on the invariant phase graph with the original seed
base flow. This reads the exact finite profile sum in physical coordinates,
including at the two time faces. -/

noncomputable section
open Set ContinuousLinearMap
open scoped NNReal

namespace ChaplyginBlowup.Seed
open Acoustic

set_option maxHeartbeats 2500000 in
theorem exists_physical_seedFlow_from_lift {T freq : ℝ} (hT : 0 < T)
    (N : ℕ) (V : ℕ → SoundProfile) (l : Space →L[ℝ] ℝ)
    (v : SpaceTime → Space) (φ : SpaceTime → ℝ) (ΦB : ℝ → Space ≃ₜ Space)
    {K Kbase : ℝ≥0} :
    let I := Icc (0:ℝ) T
    let S := I ×ˢ (univ : Set Space)
    let X (z : SpaceTime) := ΦB z.1 z.2
    let B (t : ℝ) (q : Space × ℝ) :=
      ∑ j ∈ Finset.Icc 1 N, (freq⁻¹)^j • seedPulledProfileVelocity X V j t q
    let L := freq • l
    let U (z : SpaceTime) :=
      v z+∑ j ∈ Finset.Icc 1 N, (freq⁻¹)^j • (V j (phaseGraph freq φ z)).fst
    (ContinuousOn v S) →
    ClosedSlabFlowRegularity T X v →
    (∀ x, X (0,x) = x) →
    (∀ t ∈ I, Differentiable ℝ (ΦB t : Space → Space)) →
    (∀ t ∈ I, ∀ y, φ (t,X (t,y)) = l y) →
    (∀ t ∈ I, LipschitzWith Kbase (ΦB t : Space → Space) ∧
      LipschitzWith Kbase ((ΦB t).symm : Space → Space)) →
    ContinuousOn (Function.uncurry B) (I ×ˢ univ) →
    (∀ t ∈ I, LipschitzWith K (fun q => (B t q,L (B t q)))) →
    ∃ Ψ : ℝ → Space ≃ₜ Space,
      (∀ x, Ψ 0 x = x) ∧
      (∀ t ∈ I, ∀ x, HasDerivWithinAt (fun s => Ψ s x) (U (t,Ψ t x)) I t) ∧
      ∀ t ∈ I,
        let J := Kbase*Real.toNNReal (1+max 1 ‖L‖*((K:ℝ)*t)*Real.exp ((K:ℝ)*t))
        LipschitzWith J (Ψ t : Space → Space) ∧ LipschitzWith J ((Ψ t).symm : Space → Space) := by
  intro I S X B L U hv hX start deriv phase baseLip cB liftLip
  obtain ⟨G,zero,comp,ode,_,bound⟩ := exists_closed_phaseGraph_particleFlow hT.le L B cB liftLip
  let Ψ (t : ℝ) : Space ≃ₜ Space := (G t 0).trans (ΦB t)
  refine ⟨Ψ,fun x => by change X (0,G 0 0 x) = x; rw [zero,start],?_,?_⟩
  · intro t ht x
    let y := G t 0 x
    let b := B t (y,L y)
    let A := v ∘ flowLift X
    let D := (fst ℝ ℝ Space).smulRight (A (t,y))+
      (velocityJacobian X (t,y)).comp (snd ℝ ℝ Space)
    have cA : ContinuousOn A S := hv.comp
      (continuous_fst.continuousOn.prodMk hX.continuous_position)
      (fun z hz => ⟨hz.1,mem_univ _⟩)
    have dr : HasFDerivWithinAt X D S (t,y) :=
      hasFDerivWithinAt_of_time_and_space (X := fun s x => X (s,x)) (convex_Icc (0:ℝ) T)
        cA (fun s hs x => hX.path_rate ⟨s,hs⟩ x) ht (deriv t ht y).hasFDerivAt
    have dgraph : HasDerivWithinAt (fun s => (s,G s 0 x)) (1,b) I t :=
      (hasDerivWithinAt_id t I).prodMk (ode t ht 0 x)
    have hMaps : MapsTo (fun s : ℝ => (s,G s 0 x)) I S := fun s hs => ⟨hs,mem_univ _⟩
    have path := dr.comp_hasDerivWithinAt t dgraph hMaps
    have back (p : Space) : velocityJacobian X (t,y) (inverseFlowJacobian X (t,y) p) = p :=
      congrArg (fun J : Space →L[ℝ] Space => J p)
        (Ring.mul_inverse_cancel _ (hX.jacobian_isUnit ⟨t,ht⟩ y))
    have angle : L y = freq * φ (t,X (t,y)) := by rw [phase t ht]; rfl
    have db : velocityJacobian X (t,y) b =
        ∑ j ∈ Finset.Icc 1 N, (freq⁻¹)^j • (V j (phaseGraph freq φ (t,X (t,y)))).fst := by
      simp only [b,B,seedPulledProfileVelocity,angle,phaseGraph,map_sum,map_smul,back]
    have value : D (1,b) = U (t,Ψ t x) := by
      change (1:ℝ) • A (t,y)+velocityJacobian X (t,y) b = _
      rw [one_smul,db]
      rfl
    rw [value] at path
    exact path
  · intro t ht
    have hF := bound t 0
    have hR := bound 0 t
    rw [sub_zero,abs_of_nonneg ht.1] at hF
    rw [zero_sub,abs_neg,abs_of_nonneg ht.1] at hR
    have inverse : ((G t 0).symm : Space → Space) = G 0 t := by
      funext y
      apply (G t 0).injective
      rw [(G t 0).apply_symm_apply,comp,zero]
    refine ⟨(baseLip t ht).1.comp hF,?_⟩
    rw [mul_comm Kbase]
    change LipschitzWith _ (((G t 0).symm : Space → Space) ∘ ((ΦB t).symm : Space → Space))
    rw [inverse]
    exact hR.comp (baseLip t ht).2

end ChaplyginBlowup.Seed
