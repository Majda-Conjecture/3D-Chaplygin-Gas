import ChaplyginBlowup.JacobiLabelFixedEquation

/-! The derivative in the fixed space has the original mass-normalized
displacement as its primitive on the same trajectory. -/

noncomputable section

open Set Filter MeasureTheory ContinuousLinearMap
open scoped ENNReal

namespace ChaplyginBlowup.Acoustic

open TimeSobolev Variational

set_option maxHeartbeats 15500000 in
theorem piolaLabelPrimitive_eq_originalDisplacement {T C : ℝ} (hT : 0 < T)
    {X v : SpaceTime → Space} {ρ : SpaceTime → ℝ}
    (f : FlowSpatialFamily T X v) (m : MassSpatialFamily T X v ρ)
    (U M J : SlabEndomorphism T)
    (hUact : ∀ u : TimeL2 T SpatialL2, (U u : ℝ → SpatialL2) =ᵐ[timeMeasure T]
      fun t => m.normalise t (f.forward t (u t)))
    (hMact : ∀ u : TimeL2 T SpatialL2, (M u : ℝ → SpatialL2) =ᵐ[timeMeasure T]
      fun t => m.normalise t (u t))
    (hJact : ∀ u : TimeL2 T SpatialL2, (J u : ℝ → SpatialL2) =ᵐ[timeMeasure T]
      fun t => f.gradient t (u t))
    (hUL : ∀ p : TimeL2 T SpatialL2, ‖p‖ ≤ C*‖U p‖)
    (z : Graph T SpatialL2) (hz : z ∈ H10 T)
    (hZ : ∀ᵐ t ∂timeMeasure T, f.inverse t (z.fst t) ∈ PiolaSolenoidal)
    (q : TimeL2 T SpatialL2) (hUq : U q = M z.snd-J (M z.fst)) :
    U (timeForwardIntegral hT.le q) = M z.fst := by
  obtain ⟨η',hη',hRep⟩ := exists_piolaTimeGraph hT PiolaSolenoidal f.inverse f.gradient
    f.inverse_continuous f.gradient_continuous f.inverse_derivative z hz hZ
  let y := mapGraph T PiolaSolenoidal.subtypeL η'
  have hy : y ∈ H10 (E := SpatialL2) T := mapGraph_mem_H10 T PiolaSolenoidal.subtypeL hη'
  have hForward (t : ℝ) (ht : t ∈ Icc 0 T) (x : SpatialL2) :
      f.forward t (f.inverse t x) = x := by
    change (f.forward t*f.inverse t) x = x
    rw [f.forward_mul_inverse t ht,one_apply_eq_self]
  have hTime : ∀ᵐ t ∂timeMeasure T, t ∈ Icc 0 T :=
    (ae_restrict_mem (μ := (volume : Measure ℝ)) measurableSet_Ioc).mono fun _ ht => Ioc_subset_Icc_self ht
  have hVal : U y.fst = M z.fst := by
    apply Lp.ext
    have hEmb := PiolaSolenoidal.subtypeL.coeFn_compLpL (p := 2) (μ := timeMeasure T) η'.fst
    rw [← mapGraph_fst T PiolaSolenoidal.subtypeL η'] at hEmb
    filter_upwards [hUact y.fst,hMact z.fst,hEmb,hRep,hTime] with t hU' hM' hEmb' hη'' ht
    change U y.fst t = M z.fst t
    rw [hU',hM',show y.fst t = (η'.fst t : SpatialL2) from hEmb',hη''.1,hForward t ht]
  have hDer : U y.snd = M z.snd-J (M z.fst) := by
    apply Lp.ext
    have hEmb := PiolaSolenoidal.subtypeL.coeFn_compLpL (p := 2) (μ := timeMeasure T) η'.snd
    rw [← mapGraph_snd T PiolaSolenoidal.subtypeL η'] at hEmb
    filter_upwards [hUact y.snd,hMact z.snd,hMact z.fst,hJact (M z.fst),hEmb,hRep,hTime,
      Lp.coeFn_sub (M z.snd) (J (M z.fst))] with t hU' hM' hM'' hJ' hEmb' hη'' ht hSub
    change U y.snd t = (M z.snd-J (M z.fst)) t
    rw [hU',show (M z.snd-J (M z.fst)) t = M z.snd t-J (M z.fst) t from hSub,hM',hJ',hM'',
      show y.snd t = (η'.snd t : SpatialL2) from hEmb',hη''.2,hForward t ht,map_sub,m.normalise_commutes f ht]
  have hSame : y.snd = q := by
    apply sub_eq_zero.mp
    have h := hUL (y.snd-q)
    rw [map_sub,hDer,hUq,sub_self,norm_zero,mul_zero] at h
    exact norm_eq_zero.mp (le_antisymm h (norm_nonneg _))
  have hPrim : y.fst = timeForwardIntegral hT.le y.snd :=
    (H10_eq_forwardIntegralGraph hT (⟨y,hy⟩ : H10 (E := SpatialL2) T)).2
  rw [← hSame,← hPrim]
  exact hVal

set_option maxHeartbeats 9800000 in
theorem piolaLabelPrimitive_eq_of_originalSolution {T C : ℝ} (hT : 0 < T)
    {X v : SpaceTime → Space} {ρ b : SpaceTime → ℝ}
    (f : FlowSpatialFamily T X v) (m : MassSpatialFamily T X v ρ)
    (U M J : SlabEndomorphism T)
    (hU : ActsAsSlabCoefficient U (massScaledFlowJacobian X ρ))
    (hM : ActsAsSlabCoefficient M (massNormalisationCoefficient X ρ))
    (hJ : ActsAsSlabCoefficient J (velocityJacobian v ∘ flowLift X))
    (hUL : ∀ p : TimeL2 T SpatialL2, ‖p‖ ≤ C*‖U p‖)
    (z : Graph T SpatialL2) {G₀ G₁ : SpaceTime → Space} (hz : solvesJacobiLabel X v ρ b G₀ G₁ z)
    (q : TimeL2 T SpatialL2) (hUq : U q = M z.snd-J (M z.fst)) :
    U (timeForwardIntegral hT.le q) = M z.fst := by
  have hu := exists_ambientPiolaMassFlow f m
  rcases hu with ⟨U',hU',hUf⟩
  have hm := exists_timeOperator_action m.normalise m.normalise_continuous
  rcases hm with ⟨M',hMf⟩
  have hj := exists_timeOperator_action f.gradient f.gradient_continuous
  rcases hj with ⟨J',hJf⟩
  have hMe : ActsAsSlabCoefficient M' (massNormalisationCoefficient X ρ) :=
    actsAsSlabCoefficient_of_timeAction hMf m.normalise_ae
  have hJe : ActsAsSlabCoefficient J' (velocityJacobian v ∘ flowLift X) :=
    actsAsSlabCoefficient_of_timeAction hJf f.gradient_ae
  rw [slabCoefficient_unique hU' hU] at hUf
  rw [slabCoefficient_unique hMe hM] at hMf
  rw [slabCoefficient_unique hJe hJ] at hJf
  exact piolaLabelPrimitive_eq_originalDisplacement hT f m U M J hUf hMf hJf
    hUL z hz.1.1 ((f.piolaSolenoidal_iff z.fst).mpr hz.1.2) q hUq

end ChaplyginBlowup.Acoustic
