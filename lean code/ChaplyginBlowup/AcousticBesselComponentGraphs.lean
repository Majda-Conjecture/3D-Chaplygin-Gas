import ChaplyginBlowup.AcousticBesselRatioTime
import ChaplyginBlowup.AcousticBesselTraceEndpoint

/-! The six Bessel components in the Jacobi material source are
the time graphs of the same physical acoustic solution. -/

noncomputable section

open Set Filter MeasureTheory ContinuousLinearMap
open scoped ContDiff ENNReal NNReal SchwartzMap LineDeriv RealInnerProductSpace

namespace ChaplyginBlowup.Acoustic

open TimeSobolev Helmholtz Sobolev

local notation "Dist" => 𝓢'(Space,ℂ)

private theorem eq_timeL2_of_common_field {T : ℝ} {E : Type*}
    [NormedAddCommGroup E] [NormedSpace ℝ E]
    {F G : TimeL2 T (HilbertSpatialL2 E)} {f : SpaceTime → E}
    (hF : ∀ᵐ t ∂timeMeasure T, (fun x => f (t,x)) =ᵐ[volume] F t)
    (hG : ∀ᵐ t ∂timeMeasure T, (fun x => f (t,x)) =ᵐ[volume] G t) : F = G := by
  apply Lp.ext
  filter_upwards [hF,hG] with t hF hG
  apply Lp.ext
  filter_upwards [hF,hG] with x hx hy
  exact hx.symm.trans hy

set_option maxHeartbeats 18000000 in
theorem AcousticDriveSolution.exists_besselComponentGraphs
    {T : ℝ} {hT : 0 < T} {c f : SpaceTime → ℝ}
    {v G : SpaceTime → Space} (Y : AcousticDriveSolution T hT c v f G)
    (hCs : ContDiffOn ℝ ∞ c (Ioo 0 T ×ˢ (univ : Set Space)))
    {C : ℝ} (hC : ∀ t ∈ Icc 0 T, ∀ x, |c (t,x)| ≤ C)
    (hc : ∀ t ∈ Icc 0 T, Continuous (fun x : Space => c (t,x)))
    {L : ℝ≥0} (hL : ∀ t ∈ Icc 0 T, ∀ s ∈ Icc 0 T, ∀ x : Space, |c (t,x)-c (s,x)| ≤ L*dist t s) :
    let τ := timeMeasure T
    let μ := τ.prod (volume : Measure Space)
    let γ (z : SpaceTime) := spatialDivergence v z-materialDerivative v c z/c z
    let flux (z : SpaceTime) := vectorFlux (c z) (v z) (Y.state.q z) (Y.state.p z)
    let massFlux (z : SpaceTime) := c z • flux z
    let massSource (z : SpaceTime) := c z*(Y.source.p z+2*γ z*Y.state.p z)+
      timePartial c z*Y.state.p z-⟪spatialGradient c z,flux z⟫
    let potentialFlux (z : SpaceTime) := scalarFlux (c z) (v z) (Y.state.q z) (Y.state.p z)
    let S (i : Fin 3) := (besselGradientL2 i).comp complexifySpatialL2
    let Z := H1 (E := Sobolev.SpatialL2) T
    MemLp c ∞ μ → MemLp (fun z => (c z)⁻¹) ∞ μ → MemLp v ∞ μ →
    MemLp γ ∞ μ → MemLp (timePartial c) ∞ μ → MemLp (spatialGradient c) ∞ μ →
    MemLp potentialFlux 2 μ →
    ∃ (X Q : Fin 3 → Z) (U₁ : TimeL2 T ScalarL2) (U₂ : Fin 3 → TimeL2 T ScalarL2),
      (∀ᵐ t ∂τ, (fun x => c (t,x)*Y.state.p (t,x)) =ᵐ[volume] U₁ t) ∧
      (∀ i : Fin 3,
        (∀ᵐ t ∂τ, (fun x => Y.state.q (t,x) i) =ᵐ[volume] U₂ i t) ∧
        ((X i : Graph T Sobolev.SpatialL2).fst = (S i).compLpL 2 τ U₁) ∧
        ((Q i : Graph T Sobolev.SpatialL2).fst = (S i).compLpL 2 τ (U₂ i)) ∧
        trace hT (X i) (leftEndpoint hT.le) = 0 ∧ trace hT (Q i) (leftEndpoint hT.le) = 0) ∧
      ∃ (A : TimeL2 T (HilbertSpatialL2 Space)) (B V : TimeL2 T ScalarL2)
        (J : Fin 3 → TimeL2 T ScalarL2),
        (∀ᵐ t ∂τ, (fun x => massFlux (t,x)) =ᵐ[volume] A t) ∧
        (∀ᵐ t ∂τ, (fun x => massSource (t,x)) =ᵐ[volume] B t) ∧
        (∀ᵐ t ∂τ, (fun x => potentialFlux (t,x)) =ᵐ[volume] V t) ∧
        (∀ i, ∀ᵐ t ∂τ, (fun x => Y.source.q (t,x) i) =ᵐ[volume] J i t) ∧
        ∀ i, ∀ᵐ t ∂τ,
          ((X i : Graph T Sobolev.SpatialL2).snd t : Dist) =
            ∂_{axis i} (physicalBesselDist (acousticBalanceTimeRate (A t) (B t))) ∧
          ((Q i : Graph T Sobolev.SpatialL2).snd t : Dist) =
            ∂_{axis i} (physicalBesselDist
              (acousticBalanceTimeRate (((spatialAxisInsert i).compLpL 2 τ V) t) (J i t))) := by
  intro τ μ γ flux massFlux massSource potentialFlux S Z hcInf hcInv hv hγ ht hx hFlux
  have hX (i : Fin 3) : ∃ (U B : TimeL2 T ScalarL2) (A : TimeL2 T (HilbertSpatialL2 Space)) (P : Z),
      (∀ᵐ t ∂τ, (fun x => c (t,x)*Y.state.p (t,x)) =ᵐ[volume] U t) ∧
      (∀ᵐ t ∂τ, (fun x => massFlux (t,x)) =ᵐ[volume] A t) ∧
      (∀ᵐ t ∂τ, (fun x => massSource (t,x)) =ᵐ[volume] B t) ∧
      (P : Graph T Sobolev.SpatialL2).fst = (S i).compLpL 2 τ U ∧
      trace hT P (leftEndpoint hT.le) = 0 ∧
      ∀ᵐ t ∂τ, ((P : Graph T Sobolev.SpatialL2).snd t : Dist) =
        ∂_{axis i} (physicalBesselDist (acousticBalanceTimeRate (A t) (B t))) := by
    have hRatio := Y.besselSoundRatio_timeGraph hCs i hcInf hcInv hv hγ ht hx
    rcases hRatio with ⟨U,B,A,hU,hA,hB,hGraph⟩
    let P : Z := ⟨_,hGraph⟩
    have hEq : (P : Graph T Sobolev.SpatialL2).fst = (S i).compLpL 2 τ U := rfl
    exact ⟨U,B,A,P,hU,hA,hB,hEq,Y.besselSoundRatio_initial_trace i hC hc hL U hU P hEq,
      besselGradient_timeGraph_derivative_slice B A i⟩
  have hQ (i : Fin 3) : ∃ (U J V : TimeL2 T ScalarL2) (P : Z),
      (∀ᵐ t ∂τ, (fun x => Y.state.q (t,x) i) =ᵐ[volume] U t) ∧
      (∀ᵐ t ∂τ, (fun x => Y.source.q (t,x) i) =ᵐ[volume] J t) ∧
      (∀ᵐ t ∂τ, (fun x => potentialFlux (t,x)) =ᵐ[volume] V t) ∧
      (P : Graph T Sobolev.SpatialL2).fst = (S i).compLpL 2 τ U ∧
      trace hT P (leftEndpoint hT.le) = 0 ∧
      ∀ᵐ t ∂τ, ((P : Graph T Sobolev.SpatialL2).snd t : Dist) =
        ∂_{axis i} (physicalBesselDist (acousticBalanceTimeRate (((spatialAxisInsert i).compLpL 2 τ V) t) (J t))) := by
    have hPotential := Y.besselPotentialGradient_timeGraph i hFlux
    rcases hPotential with ⟨U,J,V,hU,hJ,hV,hGraph⟩
    let P : Z := ⟨_,hGraph⟩
    have hEq : (P : Graph T Sobolev.SpatialL2).fst = (S i).compLpL 2 τ U := rfl
    exact ⟨U,J,V,P,hU,hJ,hV,hEq,Y.besselPotentialGradient_initial_trace i U hU P hEq,
      besselGradient_timeGraph_derivative_slice J ((spatialAxisInsert i).compLpL 2 τ V) i⟩
  choose U₁ B A X hU₁ hA hB hXeq hX₀ hDX using hX
  choose U₂ J V Q hU₂ hJ hV hQeq hQ₀ hDQ using hQ
  refine ⟨X,Q,U₁ 0,U₂,hU₁ 0,?_,A 0,B 0,V 0,J,hA 0,hB 0,hV 0,hJ,?_⟩
  · intro i
    have hU : U₁ i = U₁ 0 := eq_timeL2_of_common_field
      (T := T) (E := ℝ) (f := fun z => c z*Y.state.p z) (hU₁ i) (hU₁ 0)
    have hX' := hXeq i
    rw [hU] at hX'
    exact ⟨hU₂ i,hX',hQeq i,hX₀ i,hQ₀ i⟩
  intro i
  have ha : A i = A 0 := eq_timeL2_of_common_field
    (T := T) (E := Space) (f := massFlux) (hA i) (hA 0)
  have hb : B i = B 0 := eq_timeL2_of_common_field
    (T := T) (E := ℝ) (f := massSource) (hB i) (hB 0)
  have hv' : V i = V 0 := eq_timeL2_of_common_field
    (T := T) (E := ℝ) (f := potentialFlux) (hV i) (hV 0)
  have hRateMass := hDX i
  have hRateMomentum := hDQ i
  rw [ha,hb] at hRateMass
  rw [hv'] at hRateMomentum
  exact hRateMass.and hRateMomentum

end ChaplyginBlowup.Acoustic
