import ChaplyginBlowup.SeedFiniteHistoryPhysicalReflection
import ChaplyginBlowup.SeedSecondProfileReflection
import ChaplyginBlowup.SeedSelectedFlowPhysicalReflection

/-! Slab reflection for every profile chosen in the original seed construction,
using the same initial ray, zero-data means and zero-data transverse solves. -/
noncomputable section
open Set ContinuousLinearMap InnerProductSpace
open scoped ContDiff RealInnerProductSpace
namespace ChaplyginBlowup.Seed
open Acoustic Ray Angle

theorem PreparedFiniteSeedHistory.profiles_reflect_on_selected_flow
    {X₀ τ μ speed A Q At Qt B R P r H Ht : ℝ} {N : ℕ} {w : Flow}
    {φ : SpaceTime → ℝ} {m a X Y : SpaceTime → Space} {P₂ : SoundProfile} {V : ℕ → SoundProfile} {K : Set Space}
    (data : PreparedFiniteSeedHistory X₀ τ μ speed A Q At Qt B R P r H Ht N w φ m a P₂ V K)
    (hX₀ : 2 ≤ X₀) (hτ : 0 < τ) (hμ : 0 < μ) (hN : 2 ≤ N) :
    let T := τ/μ
    let I := Icc (0:ℝ) T
    let S := I ×ˢ (univ : Set Space)
    let Ω := S ×ˢ (univ : Set ℝ)
    let W (z : SpaceTime) : SoundState := (w.v z.1 z.2,(w.ρ z.1 z.2)⁻¹)
    ContDiffOn ℝ 1 X S → (∀ t x, Y (t,X (t,x)) = x ∧ X (t,Y (t,x)) = x) →
    (∀ x, X (0,x) = x) → (∀ t ∈ I, ∀ x, HasDerivWithinAt (fun s => X (s,x)) (w.v t (X (t,x))) I t) →
    (∀ z ∈ S, φ z = ⟪axis 0,Y z⟫_ℝ) →
    (∀ z ∈ S, fderivWithin ℝ a S z (1,w.v z.1 z.2) = amplitudeRhs (fderiv ℝ (w.v z.1) z.2) (m z) (a z)) →
    Function.Even (fun x => a (0,x)) → (∀ t ∈ Ico 0 T, Function.Odd (w.v t) ∧ Function.Even (w.ρ t)) →
    (∀ j ∈ Finset.Icc 1 N, ∀ e ∈ Ω, V j (soundProfileInputReflect e) = soundStateReflect (V j e)) ∧
    ∀ freq : ℝ, let U (z : SpaceTime) := W z+∑ j ∈ Finset.Icc 1 N, (freq⁻¹)^j • V j (phaseGraph freq φ z)
      ∀ z ∈ S, U (soundSpaceReflect z) = soundStateReflect (U z) := by
  intro T I S Ω W sX inv init ode phase ray initialEven sym
  have hT : 0 < T := div_pos hτ hμ
  obtain ⟨_,base,C,D,hC,hD,cap,grad⟩ := data.selected_flow_reflection hτ hμ sX.continuousOn inv init ode phase sym
  obtain ⟨⟨initial,one,two,history⟩,vec,⟨_,_,_,_,_,_,_,dens,_⟩,_,_,_,sw,_,sm,sa,_,_,geo,_,_,sP,sc,_,v1,
    _,_,_,_,_,_,_,regular,_⟩ := data
  let f := Angle.profile (angularWidth X₀)
  let g := normalizedPrimitive Angle.period f
  let v (z : SpaceTime) := (W z).fst
  let c (z : SpaceTime) := (W z).snd
  have odd (t : ℝ) (ht : t ∈ I) : Function.Odd (fun x => v (t,x)) := fun x =>
    congrArg Prod.fst ((base (t,x) ⟨ht,mem_univ x⟩).1)
  have evenC (t : ℝ) (ht : t ∈ I) : Function.Even (fun x => c (t,x)) := by
    intro x
    have same := congrArg (fun u : SoundState => u.snd) ((base (t,x) ⟨ht,mem_univ x⟩).1)
    exact same
  have evenM (t : ℝ) (ht : t ∈ I) : Function.Even (fun x => m (t,x)) := fun x =>
    (base (t,x) ⟨ht,mem_univ x⟩).2.2
  have m0 (z : SpaceTime) (hz : z ∈ S) := (geo z hz).2.1
  have c0 (z : SpaceTime) (hz : z ∈ S) : c z ≠ 0 :=
    inv_ne_zero ((by norm_num : (0:ℝ) < 1/2).trans_le (dens ⟨z.1,hz.1⟩ z.2).1).ne'
  have onto (t : ℝ) (_ht : t ∈ I) (x : Space) : ∃ y, X (t,y) = x := ⟨Y (t,x),(inv t x).2⟩
  have evenA := seedAmplitude_even_on_closedSlab hT (X := X) (v := v) sw.fst sm sa sX onto ode
    odd evenM m0 initialEven ray
  have nu : 0 < angularWidth X₀ := inv_pos.mpr (pow_pos (zero_lt_two.trans_le hX₀) _)
  have nu₁ : angularWidth X₀ ≤ 1 := inv_le_one_of_one_le₀ (one_le_pow₀ (one_le_two.trans hX₀))
  have ge : Function.Even g := normalizedPrimitive_seedProfile_even nu nu₁
  have gp : Function.Periodic g Angle.period := normalizedPrimitive_periodic Angle.period_pos
    (Angle.profile_smooth nu nu₁).continuous (Angle.profile_periodic nu nu₁) (averageOf_profile_eq_zero nu nu₁)
  have slice {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E] {u : SpaceTime → E}
      (su : ContDiffOn ℝ ∞ u S) (t : ℝ) (ht : t ∈ I) : Differentiable ℝ (fun x => u (t,x)) :=
    (contDiffOn_univ.mp (su.comp (contDiff_const.prodMk contDiff_id).contDiffOn
      (fun x _ => ⟨ht,mem_univ x⟩))).differentiable (by simp)
  have p₂ := seedSecondProfile_reflect_of_formulas (I := I) (v := v) (c := c) ge
    (fun t ht => ⟨slice sw.fst t ht,odd t ht⟩) (fun t ht => ⟨slice sw.snd t ht,evenC t ht⟩)
    (fun t ht => ⟨slice sa t ht,evenA t ht⟩) evenM vec sc
  have period₂ (z : SpaceTime) (hz : z ∈ S) : Function.Periodic (fun θ => P₂ (z,θ)) Angle.period := by
    intro θ
    change P₂ (z,θ+Angle.period) = P₂ (z,θ)
    apply Prod.ext
    · rw [vec (z,θ+Angle.period) ⟨hz,mem_univ _⟩,vec (z,θ) ⟨hz,mem_univ _⟩]
      exact congrArg (fun u : ℝ => (u*(fderiv ℝ (fun y => c (z.1,y)) z.2 (a z)/c z-spatialDivergence a z)/
        ‖m z‖^2) • m z) (gp θ)
    · rw [sc (z,θ+Angle.period) ⟨hz,mem_univ _⟩,sc (z,θ) ⟨hz,mem_univ _⟩]
      exact congrArg (fun u : ℝ => (2*⟪m z,velocityJacobian v z (a z)⟫/(c z*‖m z‖^2))*u) (gp θ)
  obtain ⟨sB,pB⟩ := rayAmplitudeCoefficient_continuous_even hT (v := v) sw.fst sm m0 odd evenM
  have completed := history.reflection_of_initial_pair hT Angle.period_pos hC hD X sw sm c0 m0
    (fun z hz => (base z hz).1) (fun z hz => (base z hz).2.2) sX onto ode sB pB cap grad
  have profiles := completed (by
    intro j hj
    have h : j = 1 ∨ j = 2 := by have := Finset.mem_Icc.mp hj; omega
    rcases h with rfl | rfl
    · have eq1 : initial 1 = V 1 := one.trans v1.symm
      have rr := regular 1 (Finset.mem_Icc.mpr ⟨le_rfl,by omega⟩)
      refine ⟨?_,?_⟩
      · rw [eq1]
        exact ⟨rr.1,rr.2.1⟩
      rw [one]
      exact seedFirstProfile_reflect evenA (angularWidth X₀)
    · rw [two]
      exact ⟨⟨sP,period₂⟩,p₂⟩) (fun j hj => ⟨(regular j hj).1,(regular j hj).2.1⟩)
  exact ⟨profiles,fun freq => finiteSoundPhaseGraph_reflect N freq
    (fun z hz => (base z hz).1) (fun z hz => (base z hz).2.1) profiles⟩

end ChaplyginBlowup.Seed
