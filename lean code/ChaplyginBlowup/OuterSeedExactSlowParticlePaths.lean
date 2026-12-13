import ChaplyginBlowup.OuterActualSeedExactCorrectionAtMach
import ChaplyginBlowup.ManuscriptNewtonClosedPhysicalState
import ChaplyginBlowup.ManuscriptNewtonSlowParticlePaths
import ChaplyginBlowup.OuterSeedLowPhysicalCapsFromGraph

/-! The exact seed's Newton graph supplies its slow particle paths and the
label derivative needed in the first outer comparison. -/

noncomputable section

open Set MeasureTheory ContinuousLinearMap EulerContinuousTimeIntegral
open scoped ContDiff ENNReal

namespace ChaplyginBlowup.Seed

open Acoustic TimeSobolev Newton

private theorem slow_label_derivative_le {μ t K J : ℝ} (hμ : 0 < μ) (hK : 0 ≤ K)
    {v X : SpaceTime → Space} (hv : ContDiff ℝ 2 v) (x : Space)
    (hX : DifferentiableAt ℝ (fun y => X (t,y)) x)
    (hJ : ‖velocityJacobian X (t,x)‖ ≤ J)
    (hD : ‖fderiv ℝ (velocityJacobian v) (t/μ,X (t,x))‖ ≤ K) :
    let w (z : SpaceTime) := μ⁻¹ • v (z.1/μ,z.2)
    ‖fderiv ℝ (fun y => velocityJacobian w (flowLift X (t,y))) x‖ ≤ μ⁻¹*K*J := by
  intro w
  have hEq : (fun y => velocityJacobian w (flowLift X (t,y))) =
      fun y => μ⁻¹ • velocityJacobian v (t/μ,X (t,y)) := by
    funext y
    have hs : DifferentiableAt ℝ (fun z => v (t/μ,z)) (X (t,y)) :=
      (hv.comp (contDiff_const.prodMk contDiff_id)).differentiable (by norm_num) _
    exact (hs.hasFDerivAt.const_smul μ⁻¹).fderiv
  rw [hEq]
  have hDv : Differentiable ℝ (velocityJacobian v) := differentiableOn_univ.mp
    ((velocityJacobian_contDiffOn_one_of_two isOpen_univ hv.contDiffOn).differentiableOn (by simp))
  let L : Space →L[ℝ] SpaceTime := (0 : Space →L[ℝ] ℝ).prod (velocityJacobian X (t,x))
  have hχ : HasFDerivAt (fun y => (t/μ,X (t,y))) L x :=
    (hasFDerivAt_const (t/μ) x).prodMk hX.hasFDerivAt
  have hχNorm : ‖L‖ ≤ J := by
    rw [show ‖L‖ = _ from opNorm_prod ..,Prod.norm_def,norm_zero,max_eq_right (norm_nonneg _)]
    exact hJ
  have h := (((hDv (t/μ,X (t,x))).hasFDerivAt.comp x hχ).const_smul μ⁻¹).fderiv
  rw [show (fun y => μ⁻¹ • velocityJacobian v (t/μ,X (t,y))) =
    μ⁻¹ • (velocityJacobian v ∘ (fun y => (t/μ,X (t,y)))) from rfl,h,mul_assoc]
  refine (opNorm_smul_le μ⁻¹ ((fderiv ℝ (velocityJacobian v) (t/μ,X (t,x))).comp L)).trans ?_
  rw [Real.norm_eq_abs,abs_of_pos (inv_pos.mpr hμ)]
  exact mul_le_mul_of_nonneg_left ((opNorm_comp_le _ _).trans
    (mul_le_mul hD hχNorm (norm_nonneg _) hK)) (inv_nonneg.mpr hμ.le)

set_option synthInstance.maxHeartbeats 600000 in
set_option maxRecDepth 6500 in
set_option maxHeartbeats 24000000 in
/-- The correction and approximate graph are the actual witnesses of the
same seed. Only the first two spatial derivatives enter the label bound. -/
theorem exists_exactSeed_slow_particle_paths_of_newtonGraph :
    ∃ Cstate : ℝ, 0 < Cstate ∧
    ∀ {T freq R G S μ Cflow : ℝ} {N b : ℕ} {U : SpaceTime → SoundState} {f : Flow}
      (g : ExactSeedNewtonGraph T freq R G N b U f),
      6 ≤ b → 1 ≤ G → Real.log freq ≤ G →
      0 < S → 0 < μ → S/μ ≤ T → μ⁻¹ ≤ Real.exp G →
      0 ≤ g.dLow → g.dLow*g.Bphys ≤ Cflow →
      ContDiffOn ℝ ∞ (fun z : SpaceTime => (f.v z.1 z.2,(f.ρ z.1 z.2)⁻¹))
        (Icc (0:ℝ) T ×ˢ (univ : Set Space)) →
      let I := Icc (0:ℝ) S
      let w (z : SpaceTime) := μ⁻¹ • f.v (z.1/μ) z.2
      ∀ hS₀ : 0 ≤ S,
      ∃ (Φ : ℝ → Space ≃ₜ Space) (A : SmoothTimeField I Space Space) (P : Space → Trace S Space),
        let X (z : SpaceTime) := Φ z.1 z.2
        ContDiff ℝ ∞ P ∧
        (∀ x, P x = (ContinuousLinearMap.const ℝ I) x+integral S hS₀ (A.superposition (P x))) ∧
        (∀ (t : I) x, A.field t x = w (t,x)) ∧
        (∀ x (t : I), P x t = X (t,x)) ∧
        ClosedSlabFlowRegularity S X w ∧
        (∀ x, X (0,x) = x) ∧
        ∀ (t : I) x,
          ‖velocityJacobian X (t,x)‖ ≤ Real.exp (Cflow*G) ∧
          ‖inverseFlowJacobian X (t,x)‖ ≤ Real.exp (Cflow*G) ∧
          ‖fderiv ℝ (fun y => velocityJacobian w (flowLift X (t,y))) x‖ ≤
            Real.exp ((Cstate+Cflow+1)*G) := by
  let C₀ := exists_scaledSoundTrial_commonPhysicalCaps.choose
  have hC₀ : 0 < C₀ := exists_scaledSoundTrial_commonPhysicalCaps.choose_spec.1
  let Cstate := 8+Real.log (max 1 (2*C₀))
  have hlogC : 0 ≤ Real.log (max 1 (2*C₀)) := Real.log_nonneg (le_max_left _ _)
  refine ⟨Cstate,by dsimp only [Cstate]; linarith only [hlogC],?_⟩
  intro T freq R G S μ Cflow N b U f g hb hG hLog hS hμ hTime hMach hdLow hFlow hSmooth I w hS₀
  let hT := g.entry.time_pos
  let hp := zero_lt_one.trans_le g.entry.frequency_lower
  let E : Type := ScaledSoundCorrectionSpace hT.le hp b
  let H (m : ℕ) : Type := ScaledSoundCorrectionSpace hT.le hp (b+m)
  let Q (m : ℕ) : H m →L[ℝ] E := lowerScaledSlabSobolevGraph (E := AcousticFibre) hT.le hp 2 (Nat.le_add_right b m)
  let W := scaledSlabSobolevBaseTrace (E := AcousticFibre) hT.le hp 2 b
  let u (t : Icc (0:ℝ) T) (x : Space) := flowSoundField f (t,x)
  have hR := g.entry.radius_lower
  have hBase : carlemanOrderNorm G freq Q g.entry.base ≤ ENNReal.ofReal (Real.exp (2*G)) :=
    (initialGaugeBounds_of_finiteProfile hp N _ _ g.entry.budget).1
  have hClosed (t : Icc (0:ℝ) T) : ContDiff ℝ ∞ (u t) := by
    have hs := hSmooth.comp_contDiff (contDiff_const.prodMk contDiff_id)
      (fun x : Space => ⟨t.property,mem_univ x⟩)
    exact energyPairMap.contDiff.comp ((hs.snd.sub contDiff_const).prodMk hs.fst)
  obtain ⟨c,v,Bg,hc,hv,_,⟨Pv⟩,hPhysical,⟨low⟩⟩ :=
    exists_manuscriptNewtonClosedPhysicalState
      (a := 5/4) (Bbase := 2) (γ := g.γ) (d := 1/2) (D := 2) (ν := 1/2)
      (Cinv := 1) (κ₀ := 1/2) (Qmax := 1) (ε := g.ε) (C := g.C)
      (dLow := g.dLow) (Bphys := g.Bphys) hT hp hG (by norm_num) (by norm_num) hR g.bLin b
      g.entry.base g.correction u (fun t => (hClosed t).continuous)
      hBase g.correction_le g.correction_constraint g.entry.trial g.closedTrace
  have hRep (t : Icc (0:ℝ) T) : (fun x => v (t,x)) = f.v t :=
    funext fun x => (hPhysical t x).2
  have hsRep (t : Icc (0:ℝ) T) : (fun x => soundPerturbation v c (t,x)) = u t := by
    funext x
    have p := hPhysical t x
    change energyPairMap (c (t,x)-1,v (t,x)) = u t x
    rw [p.1,p.2,add_sub_cancel_right]
    rfl
  have hPhysicalSmooth (t : Icc (0:ℝ) T) : ContDiff ℝ ∞ (fun x => soundPerturbation v c (t,x)) :=
    by rw [hsRep t]; exact hClosed t
  have hGraphTrace (t : Icc (0:ℝ) T) :
      (W (g.entry.base+g.correction) t : Space → AcousticFibre) =ᵐ[volume]
      fun x => conjugatingWeight (5/4) R x • soundPerturbation v c (t,x) := by
    refine (g.closedTrace t).trans (Filter.Eventually.of_forall ?_)
    intro x
    exact congrArg (conjugatingWeight (5/4) R x • ·) ((congrFun (hsRep t) x).symm)
  obtain ⟨l₁,h₁⟩ := @exists_orderReadouts_of_carlemanOrderNorm_ne_top E
    (inferInstanceAs (NormedAddCommGroup E)) (inferInstanceAs (NormedSpace ℝ E)) H
    (fun m => inferInstanceAs (NormedAddCommGroup (H m)))
    (fun m => inferInstanceAs (NormedSpace ℝ (H m))) G freq hp Q g.entry.base
    (ne_top_of_le_ne_top ENNReal.ofReal_ne_top hBase)
  obtain ⟨l₂,h₂⟩ := @exists_orderReadouts_of_carlemanOrderNorm_ne_top E
    (inferInstanceAs (NormedAddCommGroup E)) (inferInstanceAs (NormedSpace ℝ E)) H
    (fun m => inferInstanceAs (NormedAddCommGroup (H m)))
    (fun m => inferInstanceAs (NormedSpace ℝ (H m))) ((3/2:ℝ)*G) freq hp Q g.correction
    (ne_top_of_le_ne_top ENNReal.ofReal_ne_top g.correction_le)
  have lifts (m : ℕ) : ∃ e : ScaledSoundCorrectionSpace hT.le hp (b+m), Q m e = g.entry.base+g.correction :=
    ⟨l₁ m+l₂ m,(map_add (Q m) _ _).trans (congrArg₂ (·+·) (h₁ m) (h₂ m))⟩
  have normBase : ‖g.entry.base‖ ≤ Real.exp (2*G) :=
    norm_scaledSoundCorrection_le_of_carlemanOrderNorm hT.le hp b g.entry.base hBase
  have normCorrection : ‖g.correction‖ ≤ Real.exp (2*G) :=
    (norm_scaledSoundCorrection_le_of_carlemanOrderNorm hT.le hp b g.correction g.correction_le).trans
      (Real.exp_le_exp.mpr ((mul_nonpos_of_nonpos_of_nonneg (neg_nonpos.mpr g.trialExponentPos.le)
        (zero_le_one.trans hG)).trans (mul_nonneg (by norm_num) (zero_le_one.trans hG))))
  have hNorm : ‖g.entry.base+g.correction‖ ≤ 2*Real.exp (2*G) :=
    (norm_add_le _ _).trans ((add_le_add normBase normCorrection).trans_eq (by ring))
  have hFreq : freq^6 ≤ Real.exp (6*G) := by
    rw [← Real.exp_log hp,← Real.exp_nat_mul]
    exact Real.exp_le_exp.mpr (by norm_num; linarith only [hLog])
  have hState : C₀*(freq^6*‖g.entry.base+g.correction‖) ≤ Real.exp (Cstate*G) := calc
    _ ≤ C₀*(Real.exp (6*G)*(2*Real.exp (2*G))) :=
      mul_le_mul_of_nonneg_left (mul_le_mul hFreq hNorm (norm_nonneg _) (Real.exp_nonneg _)) hC₀.le
    _ = (2*C₀)*(Real.exp (6*G)*Real.exp (2*G)) := by ring
    _ = (2*C₀)*Real.exp (8*G) := by rw [← Real.exp_add,show 6*G+2*G = 8*G by ring]
    _ ≤ max 1 (2*C₀)*Real.exp (8*G) := mul_le_mul_of_nonneg_right (le_max_right _ _) (Real.exp_nonneg _)
    _ = Real.exp (Real.log (max 1 (2*C₀))+8*G) := by
      rw [Real.exp_add,Real.exp_log (zero_lt_one.trans_le (le_max_left _ _))]
    _ ≤ Real.exp (Cstate*G) := Real.exp_le_exp.mpr (by
      dsimp only [Cstate]
      have hC := mul_le_mul_of_nonneg_left hG hlogC
      nlinarith only [hC])
  have caps := (seed_low_physical_caps_of_weighted_graph hT g.entry.frequency_lower (a := 5/4)
    (by norm_num) (by norm_num) hR hb (g.entry.base+g.correction) lifts c v hc hv hPhysicalSmooth hGraphTrace).1
  let w' (z : SpaceTime) := μ⁻¹ • v (z.1/μ,z.2)
  obtain ⟨Φ,A,P,hP,hIntegral,hA,hPX,hRegular,hInit,hFlowCap⟩ :=
    low.exists_slow_particle_paths hT hS hμ hTime hdLow (zero_le_one.trans hG) hFlow hv Pv
  let X (z : SpaceTime) := Φ z.1 z.2
  have hRead (t : I) : (fun x => w' (t,x)) = fun x => w (t,x) := by
    have ht : (t:ℝ)/μ ∈ Icc 0 T := ⟨div_nonneg t.property.1 hμ.le,
      (div_le_div_of_nonneg_right t.property.2 hμ.le).trans hTime⟩
    exact funext fun x => congrArg (μ⁻¹ • ·) (congrFun (hRep ⟨t/μ,ht⟩) x)
  have hJac (t : I) (x : Space) : velocityJacobian w' (t,x) = velocityJacobian w (t,x) :=
    congrArg (fun f : Space → Space => fderiv ℝ f x) (hRead t)
  have hRegular' : ClosedSlabFlowRegularity S X w :=
    { continuous_position := hRegular.continuous_position
      continuous_forward := hRegular.continuous_forward
      continuous_gradient := hRegular.continuous_gradient.congr (fun z hz =>
        (hJac ⟨z.1,hz.1⟩ (X z)).symm)
      path_rate := fun t x => by
        rw [← congrFun (hRead t) (X (t,x))]
        exact hRegular.path_rate t x
      jacobian_rate := fun t x => by
        have he : velocityJacobian w (flowLift X (t,x)) =
            velocityJacobian w' (flowLift X (t,x)) := (hJac t (X (t,x))).symm
        rw [he]
        exact hRegular.jacobian_rate t x
      jacobian_isUnit := hRegular.jacobian_isUnit }
  refine ⟨Φ,A,P,hP,hIntegral,fun t x => (hA t x).trans (congrFun (hRead t) x),hPX,hRegular',hInit,?_⟩
  intro t x
  have data := hFlowCap t x
  refine ⟨data.2.2.1,data.2.2.2,?_⟩
  have ht : (t:ℝ)/μ ∈ Icc 0 T := ⟨div_nonneg t.property.1 hμ.le,
    (div_le_div_of_nonneg_right t.property.2 hμ.le).trans hTime⟩
  have hXDiff : DifferentiableAt ℝ (fun y => X (t,y)) x := by
    let ev : Trace S Space →L[ℝ] Space := ContinuousMap.evalCLM ℝ t
    have hEq : ev ∘ P = (fun y => X (t,y)) := funext fun y => hPX y t
    rw [← hEq]
    exact (ev.differentiable (P x)).comp x (hP.differentiable (by simp) x)
  have hD : ‖fderiv ℝ (velocityJacobian v) (t/μ,X (t,x))‖ ≤ Real.exp (Cstate*G) :=
    (caps ⟨t/μ,ht⟩ (X (t,x))).2.2.2.2.trans hState
  have hLabel := slow_label_derivative_le hμ (Real.exp_nonneg _) hv x hXDiff data.2.2.1 hD
  rw [show (fun y => velocityJacobian w (flowLift X (t,y))) =
    (fun y => velocityJacobian w' (flowLift X (t,y))) from funext fun y => (hJac t (X (t,y))).symm]
  exact hLabel.trans (calc
    _ ≤ Real.exp G*Real.exp (Cstate*G)*Real.exp (Cflow*G) :=
      mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right hMach (Real.exp_nonneg _)) (Real.exp_nonneg _)
    _ = Real.exp ((Cstate+Cflow+1)*G) := by rw [← Real.exp_add,← Real.exp_add]; congr 1; ring)

end ChaplyginBlowup.Seed
