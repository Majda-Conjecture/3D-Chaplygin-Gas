import ChaplyginBlowup.AcousticFiniteWeakMixedEstimate
import ChaplyginBlowup.AcousticOriginalKineticTraceRepresentatives
import ChaplyginBlowup.AcousticWeakBalanceCongr

/-! Mixed local energy of the actual zero-trace acoustic solution on a
closed slab with finite joint time regularity. -/

noncomputable section

open Set Filter MeasureTheory ContinuousLinearMap
open scoped ContDiff ENNReal

namespace ChaplyginBlowup.Acoustic

open TimeSobolev ChaplyginBlowup.Dyadic Helmholtz

set_option maxHeartbeats 6500000 in
theorem acoustic_zeroTrace_mixed_energy_finite_background {cMin cMax ν : ℝ}
    (hMin : 0 < cMin) (hMax : cMin ≤ cMax) (hν : 0 ≤ ν) (hsub : ν < 1) :
    ∃ δ C : ℝ, 0 < δ ∧ 0 < C ∧ ∀ {T : ℝ} (hT : 0 < T) (U F Z : Variables ℝ)
      {c : SpaceTime → ℝ} {v : SpaceTime → Space} {B : ℝ → ℝ}
      (E : Trace T EnergySpace),
      U.Sobolev (timeMeasure T) →
      MemLp U.kineticPair 2 ((timeMeasure T).prod (volume : Measure Space)) →
      F.Sobolev (timeMeasure T) →
      Z.Sobolev (timeMeasure T) →
      E (leftEndpoint hT.le) = 0 →
      (∀ t : Icc 0 T, (fun x => U.kineticPair (t,x)) =ᵐ[volume] E t) →
      Measurable c →
      ContDiffOn ℝ 1 c (Icc 0 T ×ˢ (univ : Set Space)) →
      ContDiffOn ℝ 1 v (Icc 0 T ×ˢ (univ : Set Space)) →
      (∀ᵐ t ∂timeMeasure T, ContDiff ℝ ∞ (fun x => c (t,x)) ∧ ContDiff ℝ ∞ (fun x => v (t,x))) →
      (∀ t ∈ Icc 0 T, ∀ x, cMin ≤ c (t,x) ∧ c (t,x) ≤ cMax ∧ ‖v (t,x)‖ ≤ ν*c (t,x)) →
      (∀ t ∈ Ioo 0 T, ∀ x, v (t,-x) = -v (t,x)) →
      (∀ t ∈ Ioo 0 T, ∀ x, |timePartial c (t,x)| ≤ B ‖x‖ ∧ ‖fderiv ℝ v (t,x) (1,0)‖ ≤ B ‖x‖) →
      (∀ t ∈ Ioo 0 T, ∀ x, ‖fderiv ℝ (fun y => c (t,y)) x‖ ≤ B ‖x‖ ∧
        ‖fderiv ℝ (fun y => v (t,y)) x‖ ≤ B ‖x‖) →
      AntitoneOn B (Ioi 0) → (∀ r ∈ Ioi 0, 0 ≤ B r) →
      eLpNorm B 1 (volume.restrict (Ioi 0)) ≤ ENNReal.ofReal δ →
      ∀ {G H : SpaceTime → ℝ},
      WeakBalanceOn (Ioo 0 T) U.p (fun z => vectorFlux (c z) (v z) (U.q z) (U.p z)) G →
      WeakBalanceOn (Ioo 0 T) U.potential 0 H →
      G =ᵐ[(timeMeasure T).prod volume] (F.p+Z.p) →
      H =ᵐ[(timeMeasure T).prod volume] (fun z => scalarFlux (c z) (v z) (U.q z) (U.p z) +
        (F.potential+Z.potential) z) →
      (⨆ t : Icc 0 T, U.kineticSliceNorm t) + localEnergy (timeMeasure T) U.size ≤
        ENNReal.ofReal C * (ordinaryNorm (timeMeasure T) F.kinetic +
          sourceNorm (timeMeasure T) Z.kinetic) := by
  obtain ⟨δ,C,hδ,hC,hEst⟩ := weak_finite_background_mixed_acoustic_estimate hMin hMax hν hsub
  refine ⟨δ,C,hδ,hC,?_⟩
  intro T hT U F Z c v B E hU hU₂ hF hZ h₀ hRep mc hc hv hSpatial hBounds hOdd hDt hDx hMono hPos hEnv
    G H hG hH hGa hHa
  let τ := timeMeasure T
  have hC₀ : ENNReal.ofReal C ≠ 0 := (ENNReal.ofReal_pos.mpr hC).ne'
  by_cases hOrd : ordinaryNorm τ F.kinetic = ⊤
  · change _ ≤ ENNReal.ofReal C*(ordinaryNorm τ F.kinetic+sourceNorm τ Z.kinetic)
    simp [hOrd,hC₀]
  by_cases hAnn : sourceNorm τ Z.kinetic = ⊤
  · change _ ≤ ENNReal.ofReal C*(ordinaryNorm τ F.kinetic+sourceNorm τ Z.kinetic)
    simp [hAnn,hC₀]
  have hP := hG.congr_slab EventuallyEq.rfl EventuallyEq.rfl hGa
  have hΨ := hH.congr_slab EventuallyEq.rfl EventuallyEq.rfl hHa
  let Lp₁ := WithLp.fstL 2 ℝ ℝ Space
  let Lp₂ := WithLp.sndL 2 ℝ ℝ Space
  have hp : MemLp U.p 2 (τ.prod volume) := Lp₁.lipschitz.comp_memLp Lp₁.map_zero hU₂
  have hq : MemLp U.q 2 (τ.prod volume) := Lp₂.lipschitz.comp_memLp Lp₂.map_zero hU₂
  have hTae : ∀ᵐ t ∂τ, t ∈ Ioo 0 T := by
    change ∀ᵐ t ∂(volume : Measure ℝ).restrict (Ioc 0 T), t ∈ Ioo 0 T
    rw [← restrict_Ioo_eq_restrict_Ioc]
    exact ae_restrict_mem measurableSet_Ioo
  obtain ⟨P,Ψ,Q,hHom,hPQ,hPt,hΨt,hQt⟩ := exists_original_traces_of_sobolev_kineticTrace hT U E hU hRep
  let N (t : Icc (0:ℝ) T) := ‖acousticScalarInsert (P t)+acousticVectorInsert (Q t)‖ₑ
  have hN (t : Icc (0:ℝ) T) : U.kineticSliceNorm t = N t := by
    apply kineticSliceNorm_eq_of_ae
    filter_upwards [(hPQ t).1,(hPQ t).2,acousticScalarInsert_ae (P t),acousticVectorInsert_ae (Q t),
      Lp.coeFn_add (acousticScalarInsert (P t)) (acousticVectorInsert (Q t))] with x hx hy hs hv hAdd
    rw [hAdd,Pi.add_apply,hs,hv,← map_add]
    change energyPairMap (U.p (t,x),U.q (t,x)) = energyPairMap ((P t x,0)+(0,Q t x))
    rw [hx,hy]
    simp only [Prod.mk_add_mk,add_zero,zero_add]
  have hInitial : N (leftEndpoint hT.le) = 0 := by
    rw [← hN,kineticSliceNorm_eq_of_ae (hRep (leftEndpoint hT.le)),h₀,enorm_zero]
  have h := hEst hT hP hΨ hU hF hZ hp hq hOrd hAnn mc hc hv hSpatial hBounds
    (hTae.mono hOdd) (hTae.mono hDt) (hTae.mono hDx) hMono hPos hEnv P Ψ Q hHom hPt hΨt hQt
  change (⨆ t, N t)+localEnergy τ U.size ≤ ENNReal.ofReal C*
    (N (leftEndpoint hT.le)+(ordinaryNorm τ F.kinetic+sourceNorm τ Z.kinetic)) at h
  rw [hInitial,zero_add,← iSup_congr hN] at h
  exact h

end ChaplyginBlowup.Acoustic
