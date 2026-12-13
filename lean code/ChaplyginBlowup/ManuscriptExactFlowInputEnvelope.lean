import ChaplyginBlowup.ManuscriptExactFlowMapClass
import ChaplyginBlowup.ManuscriptExactFlowDisplacementClass

/-! The exact state's measured velocity and its trial geometry provide
one bound for the complete map, its weighted displacement, and velocity. -/

noncomputable section

open Set MeasureTheory
open scoped ContDiff ENNReal

namespace ChaplyginBlowup.Acoustic

open TimeSobolev Sobolev DerivativeWeight

set_option maxHeartbeats 14500000 in
theorem exists_manuscriptExactFlow_inputEnvelope
    {dLow Bphys Cvel : ℝ} (hLow : 0 ≤ dLow) (hPhys : 0 ≤ Bphys) (hVel : 1 ≤ Cvel) :
    ∃ Cflow : ℝ, 1 ≤ Cflow ∧ ∀ {T d D ν Cinv κ₀ Qmax ε C G a R : ℝ} {bLin : ℕ}
      {c : SpaceTime → ℝ} {v : SpaceTime → Space} {Bg : List Space → Trace T EnergySpace}
      (g : ManuscriptNewtonTrialLowGeometry T d D ν Cinv κ₀ Qmax ε C dLow Bphys G a R bLin c v Bg)
      (hT : 0 < T) (hd : 0 < d) (hD : d ≤ D) (hν : 0 ≤ ν) (hSub : ν < 1)
      (ha : 0 ≤ a) (ha' : a ≤ (3:ℝ)/2) (hR : 1 ≤ R) (hTR : T ≤ R) (hG : 1 ≤ G)
      (hv : ContDiff ℝ 2 v) (hc : Continuous c) (Pv : ClosedBackgroundSobolevPath hT v 0)
      (Φ : ℝ → Space ≃ₜ Space) (U : List Space → Trace T EnergySpace)
      (hU : ∀ k t, HasSpatialWeakDerivativesTo k (fun l => U l t)),
      ∀ {H K A : ℝ}, 1 ≤ H → 1 ≤ K → 0 ≤ A → Real.log H+Real.log K+A ≤ Cvel*G →
      let I := Icc (0:ℝ) T
      let S := I ×ˢ (univ : Set Space)
      let X (z : SpaceTime) := Φ z.1 z.2
      let χ := conjugatingWeight a R
      let μ := densityMeasure fun x => (χ x)^2
      let vt := directional (1,0) v
      let V : Fin 2 → SpaceTime → Space := ![v,vt]
      ClosedSlabFlowRegularity T X v → (∀ x, Φ 0 x = x) →
      (∀ z ∈ S, ‖velocityJacobian X z‖ ≤ g.flow_bound ∧ ‖inverseFlowJacobian X z‖ ≤ g.flow_bound) →
      (∀ t : I, ContDiff ℝ ∞ (Φ t : Space → Space) ∧ ContDiff ℝ ∞ ((Φ t).symm : Space → Space)) →
      (∀ t : I, (U [] t : Space → AcousticFibre) =ᵐ[volume]
        fun x => χ x • soundPerturbation v c (t,x)) →
      (∀ m, angularFourierFactor*‖spatialSobolevTraceSize U m‖ ≤ H*weight m A K) →
      (∀ (i : Fin 2) (t : I) (m : ℕ), let J := iteratedFDeriv ℝ m (fun x => V i (t,x))
        let B := Real.exp (Cvel*G*((m:ℝ)+1)^16)
        MemLp J 2 μ ∧ lpNorm J 2 μ ≤ B ∧ ∀ x, χ x*‖J x‖ ≤ B) →
      (∀ (t : I) x, ‖fderiv ℝ (Φ t : Space → Space) x‖ ≤ Real.exp (Cflow*G) ∧
        ‖fderiv ℝ ((Φ t).symm : Space → Space) x‖ ≤ Real.exp (Cflow*G)) ∧
      (∀ (t : I), μ.map (Φ t) ≤ ENNReal.ofReal (Real.exp (Cflow*G)) • μ) ∧
      (∀ (s t : I) (m : ℕ), let L := iteratedFDeriv ℝ m (fun x => Φ t ((Φ s).symm x)-x)
        MemLp L 2 μ ∧ lpNorm L 2 μ ≤ Real.exp (Cflow*G*((m:ℝ)+1)^16)) ∧
      (∀ (i : Fin 2) (t : I) (m : ℕ), let L := iteratedFDeriv ℝ m (fun x => V i (t,x))
        let B := Real.exp (Cflow*G*((m:ℝ)+1)^16)
        MemLp L 2 μ ∧ lpNorm L 2 μ ≤ B ∧ ∀ x, ‖L x‖ ≤ B) := by
  obtain ⟨Cdisp,hCdisp,disp⟩ := exists_manuscriptExactFlow_displacementClass hLow hPhys hVel
  let B := 1+dLow*Bphys
  let Cflow := max Cdisp (max Cvel (32*B))
  have hBc : B ≤ Cflow := by
    have hB : 0 ≤ B := zero_le_one.trans (le_add_of_nonneg_right (mul_nonneg hLow hPhys))
    exact (le_mul_of_one_le_left hB (by norm_num : (1:ℝ)≤32)).trans
      ((le_max_right _ _).trans (le_max_right _ _))
  have hMapc : 32*B ≤ Cflow := (le_max_right _ _).trans (le_max_right _ _)
  have hVc : Cvel ≤ Cflow := (le_max_left _ _).trans (le_max_right _ _)
  have hDc : Cdisp ≤ Cflow := le_max_left _ _
  refine ⟨Cflow,hCdisp.trans hDc,?_⟩
  intro T d D ν Cinv κ₀ Qmax ε C G a R bLin c v Bg g hT hd hD hν hSub ha ha' hR hTR hG
    hv hc Pv Φ U hU H K A hH hK hA hLog I S X χ μ vt V hFlow hInit hJac hFaces hRep hSob hRates
  have hG₀ := zero_le_one.trans hG
  have widen {A B : ℝ} (h : A ≤ B) (m : ℕ) : Real.exp (A*G*((m:ℝ)+1)^16) ≤
      Real.exp (B*G*((m:ℝ)+1)^16) := Real.exp_le_exp.mpr
    (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right h hG₀) (by positivity))
  have hχ (x : Space) : 1 ≤ χ x := by
    change 1 ≤ (1+‖x‖^2/R^2)^(a/2)
    exact Real.one_le_rpow (le_add_of_nonneg_right (div_nonneg (sq_nonneg _) (sq_nonneg _))) (by positivity)
  obtain ⟨hJac',_,hMap⟩ := g.sameFlow_mapClass hT hd hD hν hSub ha ha' (zero_lt_one.trans_le hR) hTR
    hLow hPhys hG Φ hFlow hInit hFaces hJac
  have hSpeed (t : I) (x : Space) :
      χ x*‖iteratedFDeriv ℝ 1 (fun y => v (t,y)) x‖ ≤ Real.exp (Cvel*G*(2:ℝ)^16) := by
    have hV₀ : V 0 = v := rfl
    simpa only [hV₀,Nat.cast_one,show (1:ℝ)+1=2 by norm_num] using (hRates 0 t 1).2.2 x
  have hDisp := disp g hT hd hD hν hSub ha ha' hR hTR hG hv hc Pv Φ U hU hH hK hA hLog
    hFlow hInit hJac (fun t => (hFaces t).2) hSpeed hRep hSob
  refine ⟨?_,?_,?_,?_⟩
  · intro t x
    have hUp := Real.exp_le_exp.mpr (mul_le_mul_of_nonneg_right hBc hG₀)
    exact ⟨(hJac' t x).1.trans hUp,(hJac' t x).2.trans hUp⟩
  · intro t
    refine (hMap t).trans (Measure.le_iff'.mpr fun w => ?_)
    rw [Measure.smul_apply,Measure.smul_apply]
    exact mul_le_mul' (ENNReal.ofReal_le_ofReal (Real.exp_le_exp.mpr
      (mul_le_mul_of_nonneg_right hMapc hG₀))) le_rfl
  · intro s t m L
    exact ⟨(hDisp m s t).1,(hDisp m s t).2.trans (widen hDc m)⟩
  · intro i t m L B
    have hRate := hRates i t m
    refine ⟨hRate.1,hRate.2.1.trans (widen hVc m),fun x => ?_⟩
    exact (le_mul_of_one_le_left (norm_nonneg _) (hχ x)).trans ((hRate.2.2 x).trans (widen hVc m))

end ChaplyginBlowup.Acoustic
