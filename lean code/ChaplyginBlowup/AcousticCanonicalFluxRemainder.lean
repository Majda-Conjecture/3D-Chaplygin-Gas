import ChaplyginBlowup.WeakCanonicalPotential
import ChaplyginBlowup.AcousticMassSourceAlgebra
import ChaplyginBlowup.AcousticWeakFluxSourceIdentity
import ChaplyginBlowup.SlabWeakDerivativeSlices
import ChaplyginBlowup.L2BochnerFubini

/-! Recover the canonical representative of the actual weak scalar
flux commutator and split the projected derivative with its original sign. -/

noncomputable section

open Filter Set MeasureTheory ContinuousLinearMap
open scoped ContDiff ENNReal

namespace ChaplyginBlowup.Acoustic

open Helmholtz TimeSobolev

set_option maxHeartbeats 3200000 in
theorem Variables.sobolev_of_weakGradientSlices {τ : Measure ℝ} {U : Variables ℝ}
    (mp : AEStronglyMeasurable U.p (τ.prod volume))
    (mq : AEStronglyMeasurable U.q (τ.prod volume))
    (mψ : AEStronglyMeasurable U.potential (τ.prod volume))
    (h : ∀ᵐ t ∂τ, ∃ (ψ : HilbertSpatialL2 ℝ) (Q : SpatialL2),
      (fun x => U.potential (t,x)) =ᵐ[volume] ψ ∧
      (fun x => U.q (t,x)) =ᵐ[volume] Q ∧
      ∀ i, IsSpatialWeakDerivative (axis i) ψ (spatialComponent i Q)) :
    U.Sobolev τ := by
  refine ⟨mp,mq,mψ,?_⟩
  filter_upwards [h] with t ht
  obtain ⟨ψ,Q,hψ,hQ,hW⟩ := ht
  obtain ⟨g,hg,hP⟩ := canonicalPotential_of_spatialWeakDerivatives ψ (fun i => spatialComponent i Q) hW
  have he : (fun x => WithLp.toLp 2 (fun i => spatialComponent i Q x)) =ᵐ[volume] Q := by
    filter_upwards [ae_all_iff.mpr (fun i : Fin 3 => spatialComponent_ae i Q)] with x hx
    apply PiLp.ext
    exact hx
  exact ⟨g,hQ.trans (hg.trans he).symm,hψ.trans hP.symm⟩

theorem IsMassSource.canonicalFlux_remainder {τ : Measure ℝ}
    {U S : Variables ℝ} {K L : SpaceTime → Space}
    (hU : U.Sobolev τ) (hS : S.Sobolev τ)
    (hGrad : U.q =ᵐ[τ.prod volume] K+L)
    (hProj : IsMassSource τ (fun _ _ => 1) K S) :
    (U-S).Sobolev τ ∧ IsMassSource τ (fun _ _ => 1) L (U-S) := by
  have hAll : IsMassSource τ (fun _ _ => 1) (K+L) U :=
    (IsMassSource.of_canonical_gradient hU).congr_raw hGrad
  have hRem := hAll.sub (fun _ => zero_lt_one) (fun _ => aemeasurable_const)
    (fun _ => Filter.Eventually.of_forall fun _ => by norm_num [relativeDensity]) hProj
  exact ⟨hU.sub hS,hRem.congr_raw (Eventually.of_forall fun z => by
    change K z+L z-K z = L z
    abel)⟩

set_option maxHeartbeats 11500000 in
theorem Variables.sobolev_of_slabWeakGradient {T : ℝ} {U : Variables ℝ}
    (mp : AEStronglyMeasurable U.p ((timeMeasure T).prod volume))
    (hψ : MemLp U.potential 2 ((timeMeasure T).prod volume))
    (hQ : MemLp U.q 2 ((timeMeasure T).prod volume))
    (hD : ∀ i : Fin 3, IsSlabWeakSpatialDerivative (Ioo 0 T) (axis i)
      U.potential (fun z => U.q z i)) : U.Sobolev (timeMeasure T) := by
  let ν := (volume : Measure ℝ).restrict (Ioo 0 T)
  have hτ : timeMeasure T = ν := restrict_Ioo_eq_restrict_Ioc.symm
  let f := l2Slice (volume : Measure Space) U.potential
  let q := l2Slice (volume : Measure Space) U.q
  have hf := (l2Slice_energy hψ).1
  have hq := (l2Slice_energy hQ).1
  have hf₀ := l2Slice_ae hψ
  have hq₀ := l2Slice_ae hQ
  have hDi (i : Fin 3) : ∀ᵐ t ∂timeMeasure T, IsSpatialWeakDerivative (axis i) (f t) (spatialComponent i (q t)) := by
    have he : ∀ᵐ t ∂timeMeasure T, (spatialComponent i (q t) : Space → ℝ) =ᵐ[volume] fun x => U.q (t,x) i := by
      filter_upwards [hq₀] with t ht
      exact (spatialComponent_ae i (q t)).trans (ht.mono fun _ hx => congrArg (fun y : Space => y i) hx)
    have hm : MemLp (spatialComponent i ∘ q) 2 (timeMeasure T) := (spatialComponent i).comp_memLp' hq
    rw [hτ] at hf hf₀ hm he ⊢
    exact (hD i).slices_of_memLp hf hm hf₀ he
  apply Variables.sobolev_of_weakGradientSlices mp hQ.1 hψ.1
  filter_upwards [hf₀,hq₀,ae_all_iff.mpr hDi] with t hft hqt ht
  exact ⟨f t,q t,hft.symm,hqt.symm,ht⟩

set_option maxHeartbeats 8000000 in
theorem weakAcousticScalarCommutator_sobolev {T : ℝ} {n : ℕ}
    {c : SpaceTime → ℝ} {v : SpaceTime → Space}
    (hc : ContDiffOn ℝ ∞ c (Prod.fst ⁻¹' Ioo 0 T))
    (hv : ContDiffOn ℝ ∞ v (Prod.fst ⁻¹' Ioo 0 T))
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
    simp [P,PiLp.proj_apply,smul_eq_mul,axis,PiLp.single_apply,mul_ite,eq_comm]
  have hCoord : (fun z : SpaceTime => (K+R) z d) =
      (fun z => weakAcousticFluxFirstSlot i d (fun w => scalarFluxMap (c w) (v w)) U z)+
        scalarFluxDerivativeRemainder i d c v U := by
    funext z
    change K z d+R z d =
      weakAcousticFluxFirstSlot i d (fun w => scalarFluxMap (c w) (v w)) U z+
        scalarFluxDerivativeRemainder i d c v U z
    rw [hHead] <;> rfl
  change IsSlabWeakSpatialDerivative (Ioo 0 T) (axis d) B (fun z => (K+R) z d)
  rw [hCoord]
  exact weakAcousticScalarCommutator_derivative isOpen_Ioo hc hv i d U
    (fun l hl => hp l (axis d) hl) (fun j l hl => hq l (axis d) hl j)

end ChaplyginBlowup.Acoustic
