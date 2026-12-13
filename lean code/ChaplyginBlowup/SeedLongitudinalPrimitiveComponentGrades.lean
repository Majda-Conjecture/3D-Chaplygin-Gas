import ChaplyginBlowup.SeedSpatialGevreyAngularPrimitive
import ChaplyginBlowup.SoundProfileClosedRecursionStep
import ChaplyginBlowup.SeedGevreySpatialSupProducts

/-! Longitudinal update on the actual closed-slab remainder. The scalar
source produces velocity, and the velocity source produces sound. -/
noncomputable section
open Set MeasureTheory ContinuousLinearMap InnerProductSpace
open scoped ContDiff RealInnerProductSpace
namespace ChaplyginBlowup.Acoustic
open Angle Seed

theorem ClosedProfileStepEquations.longitudinal_spatial_grades {p T : ℝ} {n : ℕ}
    {Z M : SpaceTime → SoundState} {m : SpaceTime → Space} {V : ℕ → SoundProfile}
    {κ : SpaceTime × ℝ → Space} {P : SoundProfile} {K J : Set Space}
    (step : ClosedProfileStepEquations T p n Z M m V κ P K J) (hp : 0 < p) (hJ : IsCompact J) :
    let Ω := (Icc (0:ℝ) T ×ˢ (univ : Set Space)) ×ˢ (univ : Set ℝ)
    ∃ Rl : SoundProfile, ContDiffOn ℝ ∞ Rl Ω ∧
      (∀ t ∈ Icc (0:ℝ) T, ∀ x ∉ J, ∀ θ, Rl ((t,x),θ) = 0) ∧
      (∀ z ∈ Icc (0:ℝ) T ×ˢ (univ : Set Space),
        Function.Periodic (fun s => Rl (z,s)) p ∧ averageOf p (fun s => Rl (z,s)) = 0) ∧
      (∀ w ∈ Ω, P w = -phaseAcousticInverse (Z w.1).snd (m w.1)
        (normalizedPrimitive p (fun s => Rl (w.1,s)) w.2)) ∧
      (∀ w ∈ (Ioo (0:ℝ) T ×ˢ (univ : Set Space)) ×ˢ (univ : Set ℝ),
        let U (e : SpaceTime × ℝ) := V n e+M e.1+(κ e,0)
        Rl w = profileLinearized Z U w+profileKnownForce n (m w.1) V w+
          (⟪m w.1,(M w.1+V n w).fst⟫_ℝ • (profileAngleDerivative (V 1) w).fst,0)) ∧
      ∀ (t : Icc (0:ℝ) T) (θ : ℝ) {A H S R : ℝ}, 0 ≤ A → 0 ≤ H → 0 ≤ S → 0 ≤ R →
        let b (x : Space) := ((Z (t,x)).snd*‖m (t,x)‖^2)⁻¹ • m (t,x)
        ContDiff ℝ ∞ b → SpatialGevreySup b H R →
        (∀ β, SpatialGevreyL2 (fun x => (Rl ((t,x),β)).fst) A R ∧
          SpatialGevreyL2 (fun x => (Rl ((t,x),β)).snd) S R) →
        SpatialGevreyL2 (fun x => (P ((t,x),θ)).fst)
          (‖(lsmul ℝ ℝ (E := Space)).flip‖*H*(2*p*S)) (2*R) ∧
        SpatialGevreyL2 (fun x => (P ((t,x),θ)).snd)
          (‖innerSL ℝ (E := Space)‖*H*(2*p*A)) (2*R) := by
  intro Ω
  obtain ⟨_,_,Rt,Rl,_,hRl,_,eq,_,pm,_,off,_,next⟩ := step
  refine ⟨Rl,hRl,off,pm,next,eq,?_⟩
  intro t θ A H S R hA hH hS hR b hb gb src
  let F (w : Space × ℝ) := Rl ((t,w.1),w.2)
  have hF : ContDiff ℝ ∞ F := contDiffOn_univ.mp (hRl.comp
    (((contDiff_const.prodMk contDiff_fst).prodMk contDiff_snd).contDiffOn)
    (fun w _ => ⟨⟨t.property,mem_univ w.1⟩,mem_univ w.2⟩))
  let Zp (x : Space) := normalizedPrimitive p (fun s => F (x,s)) θ
  have hz : ContDiff ℝ ∞ Zp := (normalizedPrimitive_joint_contDiff hp.le hF).comp
    (contDiff_id.prodMk contDiff_const)
  have part {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E] [CompleteSpace E]
      (L : SoundState →L[ℝ] E) (D : ℝ) (grade : ∀ s, SpatialGevreyL2 (fun x => L (F (x,s))) D R) :
      SpatialGevreyL2 (fun x => L (Zp x)) (2*p*D) R := by
    have hc (x : Space) : Continuous (fun β => F (x,β)) := hF.continuous.comp (continuous_const.prodMk continuous_id)
    have h := spatialGevreyL2_normalizedPrimitive hJ hp (L.contDiff.comp hF)
      (fun x hx s => (congrArg L (off t t.property x hx s)).trans L.map_zero)
      (fun x s => congrArg L ((pm (t,x) ⟨t.property,mem_univ x⟩).1 s))
      (fun x => by
        change p⁻¹ • (∫ s in 0..p, L (F (x,s))) = 0
        rw [L.intervalIntegral_comp_comm ((hc x).intervalIntegrable _ _),← map_smul]
        exact (congrArg L (pm (t,x) ⟨t.property,mem_univ x⟩).2).trans L.map_zero)
      grade θ
    have read (x : Space) : L (Zp x) = normalizedPrimitive p (fun s => L (F (x,s))) θ := by
      have hi : Continuous (fun y : ℝ => ∫ s in (0:ℝ)..y, F (x,s)) :=
        continuous_iff_continuousAt.mpr fun y => ((hc x).integral_hasStrictDerivAt 0 y).hasDerivAt.continuousAt
      dsimp only [Zp,normalizedPrimitive,averageOf]
      simp only [map_sub,map_smul,L.intervalIntegral_comp_comm ((hc x).intervalIntegrable _ _)]
      rw [L.intervalIntegral_comp_comm (hi.intervalIntegrable _ _)]
    simp_rw [read]
    exact h
  have scalar := part (snd ℝ Space ℝ) S (fun β => (src β).2)
  have vec := part (fst ℝ Space ℝ) A (fun β => (src β).1)
  have read (x : Space) : P ((t,x),θ) = ((Zp x).snd • b x,⟪b x,(Zp x).fst⟫_ℝ) := by
    rw [next _ ⟨⟨t.property,mem_univ x⟩,mem_univ θ⟩]
    apply Prod.ext
    · change -((-((Zp x).snd) / _) • _) = _
      simp [b,div_eq_mul_inv,smul_smul]
    · change -(-⟪_,(Zp x).fst⟫_ℝ / _) = _
      simp [b,div_eq_mul_inv,real_inner_smul_left,mul_comm]
  simp_rw [read]
  exact ⟨SpatialGevreyL2.bilinear (lsmul ℝ ℝ (E := Space)).flip hb hz.snd hH (by positivity) hR gb scalar,
    SpatialGevreyL2.bilinear (innerSL ℝ) hb hz.fst hH (by positivity) hR gb vec⟩

end ChaplyginBlowup.Acoustic
