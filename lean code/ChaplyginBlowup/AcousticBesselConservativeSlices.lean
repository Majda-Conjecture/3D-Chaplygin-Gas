import ChaplyginBlowup.AcousticBesselComponentGraphs
import ChaplyginBlowup.AcousticBesselRemainderL2

/-! Read the conservative fluxes of the actual acoustic solution as the
spatial distributions used in its material derivative. -/

noncomputable section

open Filter MeasureTheory TemperedDistribution
open scoped ContDiff ENNReal NNReal SchwartzMap LineDeriv RealInnerProductSpace

namespace ChaplyginBlowup.Acoustic

open TimeSobolev Helmholtz Sobolev

local notation "Dist" => 𝓢'(Space,ℂ)
local notation "D" => Lp.toTemperedDistributionCLM ℂ (volume : Measure Space) 2

theorem complexifySpatialL2_of_rep {u : ScalarL2} {f : Space → ℝ}
    (h : f =ᵐ[volume] u) :
    (complexifySpatialL2 u : Space → ℂ) =ᵐ[volume] fun x => (f x : ℂ) := by
  filter_upwards [Complex.ofRealCLM.coeFn_compLpL u,h] with x hx h'
  change complexifySpatialL2 u x = Complex.ofRealCLM (u x) at hx
  rw [hx,← h',Complex.ofRealCLM_apply]

set_option maxHeartbeats 15500000 in
theorem acousticConservativeFlux_toDist
    {c p : Space → ℝ} {v q : Space → Space}
    (hc : ∀ x, c x ≠ 0)
    (Z Y V : ScalarL2) (Q : Fin 3 → ScalarL2) (A : HilbertSpatialL2 Space)
    (hZ : (fun x => c x*p x) =ᵐ[volume] Z)
    (hY : (fun x => c x^3*p x) =ᵐ[volume] Y)
    (hV : (fun x => scalarFlux (c x) (v x) (q x) (p x)) =ᵐ[volume] V)
    (hQ : ∀ j, (fun x => q x j) =ᵐ[volume] Q j)
    (hA : (fun x => c x • vectorFlux (c x) (v x) (q x) (p x)) =ᵐ[volume] A) :
    let w (j : Fin 3) (x : Space) := (v x j : ℂ)
    (∀ j, boundedSobolevCoefficient 0 (w j)) →
    (∀ j, D (complexifySpatialL2 (spatialComponent j A)) =
      D (complexifySpatialL2 (Q j))-smulLeftCLM ℂ (w j) (D (complexifySpatialL2 Z))) ∧
    D (complexifySpatialL2 V) =
      D (complexifySpatialL2 Y)-∑ j, smulLeftCLM ℂ (w j) (D (complexifySpatialL2 (Q j))) := by
  intro w hw
  have hQ' (j : Fin 3) := complexifySpatialL2_of_rep (hQ j)
  have hZ' := complexifySpatialL2_of_rep hZ
  have hY' := complexifySpatialL2_of_rep hY
  have hV' := complexifySpatialL2_of_rep hV
  have ha (j : Fin 3) : MemLp (w j) ⊤ (volume : Measure Space) := (hw j [] (by decide)).2
  have hTemp (j : Fin 3) : (w j).HasTemperateGrowth := (hw j [] (by decide)).1
  constructor
  · intro j
    let P := scalarCoefficientL2 (ha j) (complexifySpatialL2 Z)
    have hRep : (fun x => (c x • vectorFlux (c x) (v x) (q x) (p x)) j) =ᵐ[volume] spatialComponent j A := by
      filter_upwards [hA,spatialComponent_ae j A] with x hx h'
      rw [h',← hx]
    have hEq : complexifySpatialL2 (spatialComponent j A) = complexifySpatialL2 (Q j)-P := by
      apply Lp.ext
      filter_upwards [complexifySpatialL2_of_rep hRep,hQ' j,hZ',scalarCoefficientL2_ae (ha j) (complexifySpatialL2 Z),
        Lp.coeFn_sub (complexifySpatialL2 (Q j)) P] with x hx hq hz hp hSub
      change (complexifySpatialL2 (Q j)-P) x = complexifySpatialL2 (Q j) x-P x at hSub
      rw [hx,hSub,hq,show P x = w j x*complexifySpatialL2 Z x from hp,hz]
      have hForm : c x • vectorFlux (c x) (v x) (q x) (p x) = q x-(c x*p x) • v x := by
        rw [vectorFlux,smul_sub,smul_smul,smul_smul,mul_inv_cancel₀ (hc x),one_smul]
      simp only [hForm,PiLp.sub_apply,PiLp.smul_apply,smul_eq_mul,w]
      push_cast <;> ring
    rw [hEq,map_sub,show D P = _ from scalarCoefficientL2_toDist (hTemp j) (ha j) _]
  · let P (j : Fin 3) := scalarCoefficientL2 (ha j) (complexifySpatialL2 (Q j))
    have hCoeff (j : Fin 3) : ∀ᵐ x ∂(volume : Measure Space), P j x = w j x*(q x j : ℂ) := by
      filter_upwards [hQ' j,scalarCoefficientL2_ae (ha j) (complexifySpatialL2 (Q j))]
        with x hx hP
      rw [show P j x = w j x*complexifySpatialL2 (Q j) x from hP,hx]
    have hEq : complexifySpatialL2 V = complexifySpatialL2 Y-∑ j, P j := by
      apply Lp.ext
      filter_upwards [hV',hY',Lp.coeFn_sub (complexifySpatialL2 Y) (∑ j, P j),
        Lp.coeFn_fun_finsetSum Finset.univ P,ae_all_iff.mpr hCoeff] with x hx hy hSub hSum hPc
      change (complexifySpatialL2 Y-∑ j, P j) x = complexifySpatialL2 Y x-(∑ j, P j) x at hSub
      rw [hx,hSub,hy,hSum]
      simp only [scalarFlux,PiLp.inner_apply,Real.inner_apply]
      push_cast
      congr 1
      apply Finset.sum_congr rfl
      intro j _
      rw [hPc j]
    rw [hEq,map_sub,map_sum]
    refine congrArg (fun a : Dist => D (complexifySpatialL2 Y)-a) ?_
    exact Finset.sum_congr rfl fun j _ => scalarCoefficientL2_toDist (hTemp j) (ha j) _


set_option maxHeartbeats 14000000 in
theorem AcousticDriveSolution.materialBesselRates_of_representatives
    {T : ℝ} {hT : 0 < T} {c f : SpaceTime → ℝ} {v K : SpaceTime → Space}
    (W : AcousticDriveSolution T hT c v f K) (hc : ∀ t ∈ Set.Ioo 0 T, ∀ x, c (t,x) ≠ 0)
    (Z Y V B : TimeL2 T ScalarL2) (A : TimeL2 T (HilbertSpatialL2 Space))
    (Q J : Fin 3 → TimeL2 T ScalarL2) :
    let τ := timeMeasure T
    let w (t : ℝ) (j : Fin 3) (x : Space) := (v (t,x) j : ℂ)
    (∀ t j, boundedSobolevCoefficient 1 (w t j)) →
    (∀ᵐ t ∂τ, (fun x => c (t,x)*W.state.p (t,x)) =ᵐ[volume] Z t) →
    (∀ᵐ t ∂τ, (fun x => c (t,x)^3*W.state.p (t,x)) =ᵐ[volume] Y t) →
    (∀ᵐ t ∂τ, (fun x => scalarFlux (c (t,x)) (v (t,x)) (W.state.q (t,x))
      (W.state.p (t,x))) =ᵐ[volume] V t) →
    (∀ᵐ t ∂τ, (fun x => c (t,x) • vectorFlux (c (t,x)) (v (t,x)) (W.state.q (t,x))
      (W.state.p (t,x))) =ᵐ[volume] A t) →
    (∀ i, ∀ᵐ t ∂τ, (fun x => W.state.q (t,x) i) =ᵐ[volume] Q i t) →
    ∀ᵐ t ∂τ,
      let z := D (complexifySpatialL2 (Z t))
      let y := D (complexifySpatialL2 (Y t))
      let q i := D (complexifySpatialL2 (Q i t))
      let b := D (complexifySpatialL2 (B t))
      let j i := D (complexifySpatialL2 (J i t))
      let dz := acousticBalanceTimeRate (A t) (B t)
      let dq i := acousticBalanceTimeRate (((spatialAxisInsert i).compLpL 2 τ V) t) (J i t)
      let r := b-∑ k, smulLeftCLM ℂ (partialCoeff (axis k) (w t k)) z
      let H i := j i-∑ k, smulLeftCLM ℂ (partialCoeff (axis i) (w t k)) (q k)
      (∀ i j, ∂_{axis i} (q j) = ∂_{axis j} (q i)) ∧
        (dz+advectionDist (w t) z = (∑ i, ∂_{axis i} (q i))+r) ∧
        ∀ i, dq i+advectionDist (w t) (q i) = ∂_{axis i} y+H i := by
  intro τ w hw hZ hY hV hA hQ
  have hCurl := W.state_sobolev.potential_tempered_curl Q hQ
  have hRates (i : Fin 3) := acousticBalanceTimeRate_axis_timeSlice i V (J i)
  filter_upwards [ae_timeInterior T,hCurl,hZ,hY,hV,hA,ae_all_iff.mpr hQ,ae_all_iff.mpr hRates]
    with t ht hCurl hZt hYt hVt hAt hQt hRate
  intro z y q b j dz dq r H
  have hFlux := acousticConservativeFlux_toDist (hc t ht) (Z t) (Y t)
    (V t) (fun i => Q i t) (A t) hZt hYt hVt hQt hAt
    (fun i I hi => hw t i I (hi.trans (by decide)))
  have hMass :
      dz = b+∑ k, ∂_{axis k} (q k-smulLeftCLM ℂ (w t k) z) := by
    change D (complexifySpatialL2 (B t))+
      (∑ k, ∂_{axis k} (D (complexifySpatialL2 (spatialComponent k (A t))))) = _
    simp only [hFlux.1,z,q,b,w]
  have hMomentum (i : Fin 3) :
      dq i = j i+∂_{axis i} (y-∑ k, smulLeftCLM ℂ (w t k) (q k)) := by
    change acousticBalanceTimeRate (((spatialAxisInsert i).compLpL 2 τ V) t) (J i t) = _
    rw [hRate i]
    change D (complexifySpatialL2 (J i t))+∂_{axis i} (D (complexifySpatialL2 (V t))) = _
    rw [hFlux.2]
  have h := weak_acousticMaterialBalances_of_flux
    (fun i => (hw t i [] (by decide)).1)
    (fun i k => (hw t k [i] (by simp)).1) z y b q j hCurl
  dsimp only at h
  refine ⟨hCurl,?_,?_⟩
  · rw [hMass]
    exact h.1
  · intro i
    rw [hMomentum i]
    exact h.2 i

set_option maxHeartbeats 23000000 in
/-- The two differentiated Bessel graphs and the conservative material
balances use identical acoustic slices and identical mass and potential
sources. The cubic sound multiplier is applied to the original pressure. -/
theorem AcousticDriveSolution.exists_materialBesselGraphs
    {T : ℝ} {hT : 0 < T} {c f : SpaceTime → ℝ} {v K : SpaceTime → Space}
    (Y : AcousticDriveSolution T hT c v f K)
    (hCs : ContDiffOn ℝ ∞ c (Set.Ioo 0 T ×ˢ (Set.univ : Set Space)))
    (hc : ∀ t ∈ Set.Ioo 0 T, ∀ x, c (t,x) ≠ 0)
    {C : ℝ} (hC : ∀ t ∈ Set.Icc 0 T, ∀ x, |c (t,x)| ≤ C)
    (hCc : ∀ t ∈ Set.Icc 0 T, Continuous (fun x : Space => c (t,x)))
    {L : ℝ≥0} (hL : ∀ t ∈ Set.Icc 0 T, ∀ s ∈ Set.Icc 0 T, ∀ x, |c (t,x)-c (s,x)| ≤ L*dist t s) :
    let τ := timeMeasure T
    let μ := τ.prod (volume : Measure Space)
    let γ (w : SpaceTime) := spatialDivergence v w-materialDerivative v c w/c w
    let a (t : ℝ) (i : Fin 3) (x : Space) := (v (t,x) i : ℂ)
    let flux (w : SpaceTime) := vectorFlux (c w) (v w) (Y.state.q w) (Y.state.p w)
    let massSource (w : SpaceTime) := c w*(Y.source.p w+2*γ w*Y.state.p w)+
      timePartial c w*Y.state.p w-⟪spatialGradient c w,flux w⟫
    (∀ t i, boundedSobolevCoefficient 1 (a t i)) →
    MemLp c ∞ μ → MemLp (fun w => (c w)⁻¹) ∞ μ → MemLp v ∞ μ →
    MemLp γ ∞ μ → MemLp (timePartial c) ∞ μ → MemLp (spatialGradient c) ∞ μ →
    MemLp (fun w => scalarFlux (c w) (v w) (Y.state.q w) (Y.state.p w)) 2 μ →
    ∃ (X Q : Fin 3 → H1 (E := Sobolev.SpatialL2) T)
      (Z P B : TimeL2 T ScalarL2) (U J : Fin 3 → TimeL2 T ScalarL2)
      (dZ : ℝ → Dist) (dQ : ℝ → Fin 3 → Dist),
      (∀ i, trace hT (X i) (leftEndpoint hT.le) = 0 ∧ trace hT (Q i) (leftEndpoint hT.le) = 0) ∧
      (∀ᵐ t ∂τ, (fun x => c (t,x)*Y.state.p (t,x)) =ᵐ[volume] Z t) ∧
      (∀ᵐ t ∂τ, (fun x => c (t,x)^3*Y.state.p (t,x)) =ᵐ[volume] P t) ∧
      (∀ i, ∀ᵐ t ∂τ, (fun x => Y.state.q (t,x) i) =ᵐ[volume] U i t) ∧
      (∀ᵐ t ∂τ, (fun x => massSource (t,x)) =ᵐ[volume] B t) ∧
      (∀ i, ∀ᵐ t ∂τ, (fun x => Y.source.q (t,x) i) =ᵐ[volume] J i t) ∧
      (∀ i, ∀ᵐ t ∂τ,
        D ((X i : Graph T Sobolev.SpatialL2).fst t) = ∂_{axis i} (physicalBesselDist
          (D (complexifySpatialL2 (Z t)))) ∧
        D ((X i : Graph T Sobolev.SpatialL2).snd t) = ∂_{axis i} (physicalBesselDist (dZ t)) ∧
        D ((Q i : Graph T Sobolev.SpatialL2).fst t) = ∂_{axis i} (physicalBesselDist
          (D (complexifySpatialL2 (U i t)))) ∧
        D ((Q i : Graph T Sobolev.SpatialL2).snd t) = ∂_{axis i} (physicalBesselDist (dQ t i))) ∧
      ∀ᵐ t ∂τ,
        let z := D (complexifySpatialL2 (Z t))
        let q (j : Fin 3) := D (complexifySpatialL2 (U j t))
        let y := D (complexifySpatialL2 (P t))
        let r := D (complexifySpatialL2 (B t))-
          ∑ k, smulLeftCLM ℂ (partialCoeff (axis k) (a t k)) z
        let H (i : Fin 3) := D (complexifySpatialL2 (J i t))-
          ∑ k, smulLeftCLM ℂ (partialCoeff (axis i) (a t k)) (q k)
        (∀ i j, ∂_{axis i} (q j) = ∂_{axis j} (q i)) ∧
        (dZ t+advectionDist (a t) z = (∑ j, ∂_{axis j} (q j))+r) ∧
        ∀ i, dQ t i+advectionDist (a t) (q i) = ∂_{axis i} y+H i := by
  intro τ μ γ a flux massSource ha hcInf hcInv hvInf hγ hct hcx hFlux
  obtain ⟨X,Q,Z,U,hZ,hU,A,B,V,J,hA,hB,hV,hJ,hGraph⟩ :=
    Y.exists_besselComponentGraphs hCs hC hCc hL hcInf hcInv hvInf hγ hct hcx hFlux
  let fst := WithLp.fstL 2 ℝ ℝ Space
  have hp : MemLp Y.state.p 2 μ := fst.lipschitz.comp_memLp fst.map_zero Y.state_l2
  have hn : MemLp (fun w => c w^3*Y.state.p w) 2 μ := by
    have h₁ := hp.mul' (r := 2) hcInf
    have h₂ := h₁.mul' (r := 2) hcInf
    convert h₂.mul' (r := 2) hcInf using 1
    funext w
    ring
  let P := productL2Slices (μ := τ) (ν := (volume : Measure Space)) (hn.toLp _)
  have hP : ∀ᵐ t ∂τ, (fun x => c (t,x)^3*Y.state.p (t,x)) =ᵐ[volume] P t :=
    memLp_timeSlice_rep hn
  let dZ (t : ℝ) := acousticBalanceTimeRate (A t) (B t)
  let dQ (t : ℝ) (i : Fin 3) := acousticBalanceTimeRate (((spatialAxisInsert i).compLpL 2 τ V) t) (J i t)
  refine ⟨X,Q,Z,P,B,U,J,dZ,dQ,fun i => ⟨(hU i).2.2.2.1,(hU i).2.2.2.2⟩,hZ,hP,
    fun i => (hU i).1,hB,hJ,?_,?_⟩
  · intro i
    let S := (besselGradientL2 i).comp complexifySpatialL2
    have hx : (X i : Graph T Sobolev.SpatialL2).fst = S.compLpL 2 τ Z := (hU i).2.1
    have hq : (Q i : Graph T Sobolev.SpatialL2).fst = S.compLpL 2 τ (U i) := (hU i).2.2.1
    filter_upwards [hGraph i,S.coeFn_compLpL Z,S.coeFn_compLpL (U i)] with t ht hxt hqt
    refine ⟨?_,ht.1,?_,ht.2⟩
    · rw [hx,hxt]
      exact (physicalBesselGradientDist_of_L2 i _).symm
    · rw [hq,hqt]
      exact (physicalBesselGradientDist_of_L2 i _).symm
  · exact Y.materialBesselRates_of_representatives hc Z P V B A U J
      ha hZ hP hV hA (fun i => (hU i).1)

end ChaplyginBlowup.Acoustic
