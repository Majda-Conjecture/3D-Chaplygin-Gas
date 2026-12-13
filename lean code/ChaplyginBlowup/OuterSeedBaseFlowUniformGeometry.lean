import ChaplyginBlowup.OuterSeedPulledProfileVelocity
import ChaplyginBlowup.OuterClosedFlowFromDistortion
import ChaplyginBlowup.ManuscriptNewtonTrialFlowFromSmallVelocity
import ChaplyginBlowup.SeedPreparedVelocityAllTimeSup
import ChaplyginBlowup.SeedGevreySpatialSupProducts

/-! The actual base particle flow of the finite seed, with uniform forward and inverse
distortion and a spatial Lipschitz bound on its inverse Jacobian in the label variables.
The initialized flow carries the transported phase and the first transverse profile of
the same finite history. -/
noncomputable section
open Set ContinuousLinearMap InnerProductSpace
open scoped ContDiff NNReal RealInnerProductSpace
namespace ChaplyginBlowup.Seed
open Acoustic

private theorem value_of_spatial_grade {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    {f : Space → E} {A R : ℝ} (h : SpatialGevreySup f A R) (x : Space) : ‖f x‖ ≤ A := by
  simpa [orderedDerivative] using h [] x

theorem PreparedFiniteSeedHistory.base_flow_uniform_geometry
    {speed A R₀ At Rt B R P r M Mt : ℝ} (hr : 0 < r) (hM : 0 < M) (hMt : 0 < Mt) :
    ∃ J Q : ℝ≥0, 1 ≤ J ∧ ∀ {X₀ τ μ : ℝ}, 2 ≤ X₀ → 0 < τ → τ ≤ 6 → 0 < μ → μ ≤ 1 →
    ∀ {N : ℕ}, 2 ≤ N → ∀ {w : Flow} {φ : SpaceTime → ℝ} {m a : SpaceTime → Space}
      {P₂ : SoundProfile} {V : ℕ → SoundProfile} {K : Set Space},
    PreparedFiniteSeedHistory X₀ τ μ speed A R₀ At Rt B R P r M Mt N w φ m a P₂ V K →
    let T := τ/μ
    let I := Icc (0:ℝ) T
    let v (z : SpaceTime) := w.v z.1 z.2
    let l := innerSL ℝ (axis 0)
    ∃ Φ : ℝ → Space ≃ₜ Space,
      let X (z : SpaceTime) := Φ z.1 z.2
      ContinuousOn v (I ×ˢ (univ : Set Space)) ∧ ClosedSlabFlowRegularity T X v ∧
      (∀ x, X (0,x) = x) ∧ (∀ t ∈ I, ContDiff ℝ ∞ (Φ t : Space → Space)) ∧
      (∀ t ∈ I, ∀ y, φ (t,X (t,y)) = l y) ∧
      (∀ t ∈ I, LipschitzWith J (Φ t : Space → Space) ∧ LipschitzWith J ((Φ t).symm : Space → Space)) ∧
      (∀ t ∈ I, ∀ x, ‖inverseFlowJacobian X (t,x)‖ ≤ J) ∧
      (∀ t ∈ I, LipschitzWith Q (fun x => inverseFlowJacobian X (t,x))) ∧
      (∀ t ∈ I, ∀ p, l (seedPulledProfileVelocity X V 1 t p) = 0) ∧
      ∀ t ∈ I, ∀ y p, l (inverseFlowJacobian X (t,y) p) = ⟪m (t,X (t,y)),p⟫_ℝ := by
  obtain ⟨C,D,hC,hD,grades⟩ := PreparedFiniteSeedHistory.velocity_time_sup_grades 0
    (speed := speed) (A := A) (Q := R₀) (At := At) (Qt := Rt) (B := B) (R := R) (P := P) hr hM hMt
  let L := 12*D*C
  let H := 12*(4*D)*L
  have hL : 0 ≤ L := by dsimp only [L]; positivity
  have hH : 0 ≤ H := by dsimp only [H]; positivity
  let J : ℝ≥0 := ⟨Real.exp (6*L),(Real.exp_pos _).le⟩
  let Q : ℝ≥0 := ⟨6*H*(J:ℝ)^6,by positivity⟩
  refine ⟨J,Q,show (1:ℝ) ≤ Real.exp (6*L) from Real.one_le_exp (by positivity),?_⟩
  intro X₀ τ μ hX₀ hτ hτ₆ hμ hu N hN w φ m a P₂ V K data T I v l
  have hT : 0 < T := div_pos hτ hμ
  have tμ : T*μ = τ := div_mul_cancel₀ _ hμ.ne'
  let Vb : ℝ≥0 := ⟨C*μ,mul_nonneg hC.le hμ.le⟩
  let Lb : ℝ≥0 := ⟨L*μ,mul_nonneg hL hμ.le⟩
  let Hb : ℝ≥0 := ⟨H*μ,mul_nonneg hH hμ.le⟩
  obtain ⟨Z,_,_,_,_,init,paths,phase,covector,head⟩ := data.particle_maps_with_pulled_profiles hX₀ hτ hμ hN
  have history := data
  obtain ⟨_,_,_,_,_,_,sW,_,_,_,_,outside,_⟩ := history
  have sv : ContDiffOn ℝ ∞ v (I ×ˢ (univ : Set Space)) := sW.fst
  have slice (t : I) : ContDiff ℝ ∞ (fun x : Space => v (t,x)) :=
    contDiffOn_univ.mp (sv.comp (contDiff_const.prodMk contDiff_id).contDiffOn
      (fun x _ => ⟨t.property,mem_univ x⟩))
  have bounds (t : I) :
      (∀ x, ‖v (t,x)‖ ≤ Vb ∧ ‖velocityJacobian v (t,x)‖ ≤ Lb) ∧
      LipschitzWith Hb (fun x => velocityJacobian v (t,x)) := by
    have g : SpatialGevreySup (fun x => v (t,x)) (C*μ) D := by
      simpa [v,orderedDerivativeWithin] using grades hτ hμ hu data t 0 le_rfl
    have g₁ : SpatialGevreySup (fderiv ℝ (fun x => v (t,x))) (L*μ) (4*D) := by
      simpa only [L,mul_assoc] using g.of_fderiv (slice t) Vb.property hD.le
    have sd := (slice t).fderiv_right (m := ∞) (by simp)
    have g₂ : SpatialGevreySup (fderiv ℝ (fderiv ℝ (fun x => v (t,x)))) (H*μ) (4*(4*D)) := by
      simpa only [H,mul_assoc] using g₁.of_fderiv sd Lb.property (by positivity)
    refine ⟨fun x => ⟨value_of_spatial_grade g x,value_of_spatial_grade g₁ x⟩,?_⟩
    exact lipschitzWith_of_nnnorm_fderiv_le (sd.differentiable (by simp))
      (fun x => NNReal.coe_le_coe.mp (value_of_spatial_grade g₂ x))
  have lip (t : ℝ) (ht : t ∈ I) : LipschitzWith Lb (fun x => v (t,x)) :=
    lipschitzWith_of_nnnorm_fderiv_le ((slice ⟨t,ht⟩).differentiable (by simp))
      (fun x => NNReal.coe_le_coe.mp ((bounds ⟨t,ht⟩).1 x).2)
  obtain ⟨G,_,inverse,start,_,ode,_,distortion⟩ := exists_closed_particle_evolution hT.le v Vb Lb
    sv.continuousOn (fun t ht x => ((bounds ⟨t,ht⟩).1 x).1) lip
  let Φ (t : ℝ) := G t 0
  let X (z : SpaceTime) := Φ z.1 z.2
  have identified (t : ℝ) (ht : t ∈ I) : (Φ t : Space → Space) = fun y => Z (t,y) := by
    funext y
    exact eqOn_closedParticlePaths_of_same_velocity v lip ((start 0 y).trans (init y).symm)
      (fun q hq => ode q hq 0 y) (fun q hq => paths q hq y) ht
  have uniform (t s : ℝ) (hts : |t-s| ≤ T) : LipschitzWith J (G t s : Space → Space) := by
    have ex : (Lb:ℝ)*|t-s| ≤ 6*L := calc
      _ ≤ (L*μ)*T := mul_le_mul_of_nonneg_left hts Lb.property
      _ = L*(T*μ) := by ring
      _ = L*τ := by rw [tμ]
      _ ≤ 6*L := (mul_le_mul_of_nonneg_left hτ₆ hL).trans_eq (mul_comm _ _)
    apply LipschitzWith.of_dist_le_mul
    intro x y
    exact ((distortion t s).dist_le_mul x y).trans
      (mul_le_mul_of_nonneg_right (Real.exp_le_exp.mpr ex) dist_nonneg)
  have both (t : ℝ) (ht : t ∈ I) : LipschitzWith J (Φ t : Space → Space) ∧
      LipschitzWith J ((Φ t).symm : Space → Space) := by
    refine ⟨uniform t 0 (by simpa [abs_of_nonneg ht.1] using ht.2),?_⟩
    have e : ((Φ t).symm : Space → Space) = (G 0 t : Space → Space) := funext (inverse t 0)
    rw [e]
    exact uniform 0 t (by simpa [abs_of_nonneg ht.1] using ht.2)
  have off (t : ℝ) (ht : t ∈ I) (x : Space) (hx : x ∉ Metric.closedBall (0:Space) (2+T)) :
      v (t,x) = 0 := by
    have far : 2+T < ‖x‖ := by simpa [Metric.mem_closedBall,dist_zero_right] using hx
    exact congrArg Prod.fst (outside t ht x far)
  obtain ⟨flow,fwd,bwd,_,_,_,_,second⟩ := exists_closed_flow_geometry_from_distortion hT
    (isCompact_closedBall (0:Space) (2+T)) v Φ Vb Lb J Hb sv off
    (fun t ht => (bounds ⟨t,ht⟩).1) (fun t ht => (bounds ⟨t,ht⟩).2)
    (start 0) (fun t ht => ode t ht 0) both
  have invCap (t : ℝ) (ht : t ∈ I) (x : Space) : ‖inverseFlowJacobian X (t,x)‖ ≤ J := by
    change ‖inverseFlowJacobian (fun z : SpaceTime => Φ z.1 z.2) (t,x)‖ ≤ J
    rw [inverseFlowJacobian_eq_fderiv_symm Φ t x ((fwd ⟨t,ht⟩).differentiable (by simp))
        ((bwd ⟨t,ht⟩).differentiable (by simp))]
    exact norm_fderiv_le_of_lipschitz ℝ (both t ht).2
  have invLip (t : ℝ) (ht : t ∈ I) : LipschitzWith Q (fun x => inverseFlowJacobian X (t,x)) := by
    let s : I := ⟨t,ht⟩
    have dJ : Differentiable ℝ (fun x => velocityJacobian X (t,x)) :=
      ((fwd s).fderiv_right (m := ∞) (by simp)).differentiable (by simp)
    apply lipschitzWith_of_nnnorm_fderiv_le
      (fun x => (differentiableAt_inverse (𝕜 := ℝ) (flow.jacobian_isUnit s x)).comp x (dJ x))
    intro x
    apply NNReal.coe_le_coe.mp
    refine (norm_fderiv_inverseFlowJacobian_le (dJ x) (flow.jacobian_isUnit s x)).trans ?_
    have dcap : ‖fderiv ℝ (fun y => velocityJacobian X (t,y)) x‖ ≤ T*(Hb:ℝ)*(J:ℝ)^4 := by
      change ‖fderiv ℝ (fderiv ℝ (Φ t : Space → Space)) x‖ ≤ _
      rw [← norm_iteratedFDeriv_one,norm_iteratedFDeriv_fderiv]
      exact second s x
    refine (mul_le_mul (pow_le_pow_left₀ (norm_nonneg _) (invCap t ht x) 2) dcap
      (norm_nonneg (fderiv ℝ (fun y => velocityJacobian X (t,y)) x)) (sq_nonneg (J:ℝ))).trans ?_
    change (J:ℝ)^2*(T*(H*μ)*(J:ℝ)^4) ≤ 6*H*(J:ℝ)^6
    calc
      _ = (T*μ)*(H*(J:ℝ)^6) := by ring
      _ ≤ 6*(H*(J:ℝ)^6) := mul_le_mul_of_nonneg_right (tμ.le.trans hτ₆) (by positivity)
      _ = _ := by ring
  have sameInv (t : ℝ) (ht : t ∈ I) (x : Space) : inverseFlowJacobian X (t,x) = inverseFlowJacobian Z (t,x) := by
    change Ring.inverse (fderiv ℝ (Φ t : Space → Space) x) = Ring.inverse (fderiv ℝ (fun y => Z (t,y)) x)
    rw [identified t ht]
  refine ⟨Φ,sv.continuousOn,flow,start 0,fun t ht => fwd ⟨t,ht⟩,?_,both,invCap,invLip,?_,?_⟩
  · intro t ht y
    exact (congrArg (fun x => φ (t,x)) (congrFun (identified t ht) y)).trans (phase t ht y)
  · intro t ht p
    change l (inverseFlowJacobian X (t,p.1) (V 1 ((t,Φ t p.1),p.2)).fst) = 0
    rw [sameInv t ht,congrFun (identified t ht) p.1]
    exact head t ht p
  · intro t ht y p
    change l (inverseFlowJacobian X (t,y) p) = ⟪m (t,Φ t y),p⟫_ℝ
    rw [sameInv t ht,congrFun (identified t ht) y]
    exact covector t ht y p

end ChaplyginBlowup.Seed
