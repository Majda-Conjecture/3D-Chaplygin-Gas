import ChaplyginBlowup.SeedMeanPhysicalSource
import ChaplyginBlowup.SymmetricSlabCoefficients
import ChaplyginBlowup.CylindricalJets

/-! Closed-time Hilbert traces of an already constructed compact smooth
seed field, using its own physical transport equation. -/

noncomputable section

open Set Filter Finset MeasureTheory
open scoped ContDiff

namespace ChaplyginBlowup.Seed

open Acoustic TimeSobolev

local notation "H" => HilbertSpatialL2 AcousticFibre
local notation "Word" => List (Fin 3)

set_option maxHeartbeats 10500000 in
theorem exists_seedTransport_strongTraces {T : ℝ} (hT : 0 < T)
    (S : SymmetricSlabCoefficients T AcousticFibre)
    {K : Set Space} (hK : IsCompact K)
    (W G : SpaceTime → AcousticFibre) (v : SpaceTime → Space)
    (L : ℝ → Space → AcousticFibre →L[ℝ] AcousticFibre)
    (hP : ∀ (t : Icc (0:ℝ) T) i x u, S.principal t i x u = -(v (t,x) i) • u)
    (hL : ∀ (t : Icc (0:ℝ) T) (u : H), (S.lower t u : Space → AcousticFibre) =ᵐ[volume]
      fun x => L t x (u x)) :
    let I := Icc (0:ℝ) T
    let Ω := I ×ˢ (univ : Set Space)
    ContDiffOn ℝ ∞ W Ω → ContDiffOn ℝ ∞ G Ω →
    (∀ t ∈ I, ∀ x ∉ K, W (t,x) = 0) →
    (∀ t ∈ I, ∀ x ∉ K, G (t,x) = 0) →
    (∀ z ∈ Ω, fderivWithin ℝ W Ω z (1,v z) = L z.1 z.2 (W z)+G z) →
    ∃ U F : Word → Trace T H,
      (∀ l (t : I), (U l t : Space → AcousticFibre) =ᵐ[volume]
        orderedDerivative (l.map axis) (fun x => W (t,x))) ∧
      (∀ l (t : I), (F l t : Space → AcousticFibre) =ᵐ[volume]
        orderedDerivative (l.map axis) (fun x => G (t,x))) ∧
      (∀ t l i, IsSpatialWeakDerivative (axis i) (U l t) (U (i::l) t)) ∧
      (∀ t l i, IsSpatialWeakDerivative (axis i) (F l t) (F (i::l) t)) ∧
      ∀ t : I, HasDerivWithinAt (traceExtension hT.le (U []))
        ((∑ i, S.principalOperator t i (U [i] t))+S.lower t (U [] t)+F [] t) I t := by
  intro I Ω hW hG hWK hGK hEq
  obtain ⟨U,D,hU,hD,hUw,_,hUt⟩ := exists_slabSource_coordinateTraces hT hK hW hWK
  obtain ⟨F,_,hF,_,hFw,_,_⟩ := exists_slabSource_coordinateTraces hT hK hG hGK
  refine ⟨U,F,hU,hF,hUw,hFw,?_⟩
  intro t
  let P (i : Fin 3) := S.principalOperator t i (U [i] t)
  let p (i : Fin 3) (x : Space) := -(v (t,x) i) •
    orderedDerivative [axis i] (fun y => W (t,y)) x
  let Q := S.lower t (U [] t)
  have hWi : DifferentiableOn ℝ W Ω := hW.differentiableOn (by simp)
  have hPoint (x : Space) :
      soundSlabTimeJet Ω W 1 (t,x) = (∑ i, p i x) + L t x (W (t,x)) + G (t,x) := by
    let Dₓ := fderivWithin ℝ W Ω (t,x)
    have hMat : Dₓ (1,v (t,x)) = L t x (W (t,x))+G (t,x) :=
      hEq (t,x) ⟨t.property,mem_univ x⟩
    have hSplit : Dₓ (1,v (t,x)) = Dₓ (1,0) + Dₓ (0,v (t,x)) := by
      rw [← map_add]
      congr 1
      simp
    have hSpace :
        Dₓ (0,v (t,x)) = ∑ i : Fin 3, v (t,x) i •
          orderedDerivative [axis i] (fun y => W (t,y)) x := by
      let D₀ := fderiv ℝ (fun y => W (t,y)) x
      have he : D₀ = Dₓ.comp (ContinuousLinearMap.inr ℝ ℝ Space) :=
        fderiv_spaceSlice hWi t.property x
      have hBasis : ∑ i : Fin 3, v (t,x) i • axis i = v (t,x) := by
        simpa only [axis,EuclideanSpace.basisFun_repr,EuclideanSpace.basisFun_apply] using
          (EuclideanSpace.basisFun (Fin 3) ℝ).sum_repr (v (t,x))
      change Dₓ (0,v (t,x)) = ∑ i, v (t,x) i • D₀ (axis i)
      simp_rw [← map_smul]
      rw [← map_sum,hBasis,he]
      rfl
    have hSum : (∑ i, p i x) = -Dₓ (0,v (t,x)) := by
      rw [hSpace,← sum_neg_distrib]
      exact sum_congr rfl fun i _ => neg_smul (v (t,x) i) _
    change Dₓ (1,0) = _
    rw [hSum]
    rw [hSplit] at hMat
    exact (eq_sub_iff_add_eq.mpr hMat).trans (by abel)
  have hPae (i : Fin 3) : (P i : Space → AcousticFibre) =ᵐ[volume] p i := by
    have hp := spatialCoefficientL2_ae (S.principalMemLp t i) (U [i] t)
    filter_upwards [hp,hU [i] t] with x h₁ h₂
    change P i x = S.principal t i x (U [i] t x) at h₁
    rw [h₁,hP t,h₂]
    rfl
  have hPsum (s : Finset (Fin 3)) :
      ((∑ i ∈ s, P i) : H) =ᵐ[volume] fun x => ∑ i ∈ s, p i x := by
    induction s using Finset.induction_on with
    | empty =>
      simp only [Finset.sum_empty]
      exact Lp.coeFn_zero AcousticFibre 2 volume
    | insert i s hi ih =>
      simp only [Finset.sum_insert hi]
      filter_upwards [Lp.coeFn_add (P i) (∑ j ∈ s, P j),hPae i,ih] with x h₁ h₂ h₃
      exact h₁.trans (congrArg₂ (·+·) h₂ h₃)
  have he : D [] t = (∑ i, P i)+Q+F [] t := by
    apply Lp.ext
    filter_upwards [hD [] t,Lp.coeFn_add ((∑ i, P i)+Q) (F [] t),Lp.coeFn_add (∑ i, P i) Q,
      hPsum univ,hL t (U [] t),hU [] t,hF [] t] with x h₁ h₂ h₃ h₄ h₅ h₆ h₇
    change D [] t x = ((∑ i, P i)+Q+F [] t) x
    rw [h₁,h₂,Pi.add_apply,h₃,Pi.add_apply,h₄,h₅,h₆,h₇]
    exact hPoint x
  rw [← he]
  exact hUt t

end ChaplyginBlowup.Seed
