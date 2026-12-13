import ChaplyginBlowup.OuterSeedFirstRayActualGramAmplitude
import ChaplyginBlowup.OuterSeedFirstPacketPhysicalMixed
import ChaplyginBlowup.OuterSeedFirstPacketLabelJets

/-! Spatial and angular bounds for the original first profile with the
activation weight of its Gram solution and the original physical weight. -/

noncomputable section

open Set MeasureTheory ContinuousLinearMap EulerPacketMovingFrame
open scoped ContDiff ENNReal

namespace ChaplyginBlowup.Seed

open Acoustic Angle Ray TimeSobolev Variational DerivativeWeight

private theorem leading_weight_mono {A B r s : ℝ} (hr : 0 ≤ r) (hrs : r ≤ s)
    (hAB : A ≤ B) (n : ℕ) : weight n A r ≤ weight n B s := by
  have hs := hr.trans hrs
  unfold weight
  gcongr

/-- The normalized spatial and angular estimates on one physical period. -/
def FirstOuterPacketSpatialAngleJets {μ S ℓ K : ℝ} {v : SpaceTime → Space}
    (ray : FirstOuterRayPhysicalFlow μ S ℓ K v) (g : Trace (S/μ) ℝ)
    (V : ℕ → SoundProfile) (H r A aw Rw : ℝ) : Prop :=
  let T := S/μ
  let I := Icc (0:ℝ) T
  let ν := (volume : Measure Space).prod ((volume : Measure ℝ).restrict (Ioc 0 period))
  let ball := Metric.closedBall (0:Space) (K*(ℓ/2))
  ∀ (t : I) (j : ℕ) (l : List (Fin 3)),
    let u := fun w : SpaceTime × ℝ => (V 1 w).fst
    let J (z : Space × ℝ) := (ray.data.amplitude*g t)⁻¹ • profileMixedJet T u t 0 j l z
    let F (z : Space × ℝ) := conjugatingWeight aw Rw z.1 • J z
    let cost := μ*H*weight (l.length+j) A r
    (∀ z, ‖J z‖ ≤ cost) ∧ MemLp F 2 ν ∧
      lpNorm F 2 ν ≤ Real.sqrt period*(((volume : Measure Space) ball)^(1/2:ℝ)).toReal*
        ((1+K*(ℓ/2)/Rw)^aw*cost)

/-- The leading two profiles and the normalized first profile keep
one physical ray, one geometric activation weight, and one family of
closed-cylinder spatial–angular estimates. -/
def FirstOuterPacketSpatialAngleBounds {μ S ℓ K : ℝ} {v : SpaceTime → Space}
    (ray : FirstOuterRayPhysicalFlow μ S ℓ K v) (hμ : 0 ≤ μ)
    (c : SpaceTime → ℝ) (N : ℕ) (aw Rw budget : ℝ) : Prop :=
  let T := S/μ
  let D := ray.data
  let s₀ := leftEndpoint ray.time_pos.le
  ∃ (F F₁ Z Z₁ : ℝ → ℝ)
    (geometry : PhysicalGeometryConclusion D F F₁ Z Z₁)
    (hEnd : μ*T ≤ D.time D.H)
    (a : SpaceTime → Space) (V : ℕ → SoundProfile) (H r A : ℝ),
    let g := geometryActivationWeight geometry hμ hEnd
    FirstOuterPacketLeadingProfilesOn ray c N a V ∧
    (∀ t, 0 < g t ∧ D.amplitude*g t ≤ 8*Real.exp 6*D.δ*D.hchild/D.s₀) ∧ g s₀ = 1 ∧
    1 ≤ H ∧ 1 ≤ r ∧ 0 ≤ A ∧ Real.log H+Real.log r+A ≤ budget ∧
    FirstOuterPacketSpatialAngleJets ray g V H r A aw Rw

/-- Keep the cutoff amplitude's closed label tensors with the same
selection, so Eulerian time derivatives can be recovered by its equation. -/
def FirstOuterPacketSpatialAngleLabelBounds {μ S ℓ K : ℝ} {v : SpaceTime → Space}
    (ray : FirstOuterRayPhysicalFlow μ S ℓ K v) (hμ : 0 ≤ μ)
    (c : SpaceTime → ℝ) (N : ℕ) (aw Rw budget : ℝ) : Prop :=
  let T := S/μ
  let I := Icc (0:ℝ) T
  let L := Metric.closedBall (0:Space) ℓ
  let D := ray.data
  let s₀ := leftEndpoint ray.time_pos.le
  ∃ (F F₁ Z Z₁ : ℝ → ℝ)
    (geometry : PhysicalGeometryConclusion D F F₁ Z Z₁)
    (hEnd : μ*T ≤ D.time D.H)
    (a : SpaceTime → Space) (V : ℕ → SoundProfile) (H r A : ℝ),
    let g := geometryActivationWeight geometry hμ hEnd
    FirstOuterPacketLeadingProfilesOn ray c N a V ∧
    (∀ t, 0 < g t ∧ D.amplitude*g t ≤ 8*Real.exp 6*D.δ*D.hchild/D.s₀) ∧ g s₀ = 1 ∧
    1 ≤ H ∧ 1 ≤ r ∧ 0 ≤ A ∧ Real.log H+Real.log r+A ≤ budget ∧
    (∀ n (t : I) (y : L), ‖iteratedFDerivWithin ℝ n
      (fun x => (D.amplitude*g t)⁻¹ • a (t,ray.maps t x)) L y‖ ≤ (μ*H)*weight n A r) ∧
    FirstOuterPacketSpatialAngleJets ray g V H r A aw Rw

theorem FirstOuterPacketSpatialAngleLabelBounds.mono_budget
    {μ S ℓ K : ℝ} {v : SpaceTime → Space} {ray : FirstOuterRayPhysicalFlow μ S ℓ K v}
    {hμ : 0 ≤ μ} {c : SpaceTime → ℝ} {N : ℕ} {aw Rw d b : ℝ}
    (h : FirstOuterPacketSpatialAngleLabelBounds ray hμ c N aw Rw d) (hdb : d ≤ b) :
    FirstOuterPacketSpatialAngleLabelBounds ray hμ c N aw Rw b := by
  rcases h with ⟨F,F₁,Z,Z₁,geometry,hEnd,a,V,H,r,A,hLead,hg,hg₀,hH,hr,hA,hLog,hLabel,hJets⟩
  exact ⟨F,F₁,Z,Z₁,geometry,hEnd,a,V,H,r,A,hLead,hg,hg₀,hH,hr,hA,hLog.trans hdb,hLabel,hJets⟩

theorem FirstOuterPacketSpatialAngleLabelBounds.spatialAngleBounds
    {μ S ℓ K : ℝ} {v : SpaceTime → Space} {ray : FirstOuterRayPhysicalFlow μ S ℓ K v}
    {hμ : 0 ≤ μ} {c : SpaceTime → ℝ} {N : ℕ} {aw Rw b : ℝ}
    (h : FirstOuterPacketSpatialAngleLabelBounds ray hμ c N aw Rw b) :
    FirstOuterPacketSpatialAngleBounds ray hμ c N aw Rw b := by
  rcases h with ⟨F,F₁,Z,Z₁,geometry,hEnd,a,V,H,r,A,hLead,hg,hg₀,hH,hr,hA,hLog,_,hJets⟩
  exact ⟨F,F₁,Z,Z₁,geometry,hEnd,a,V,H,r,A,hLead,hg,hg₀,hH,hr,hA,hLog,hJets⟩

theorem FirstOuterPacketSpatialAngleBounds.mono_budget
    {μ S ℓ K : ℝ} {v : SpaceTime → Space} {ray : FirstOuterRayPhysicalFlow μ S ℓ K v}
    {hμ : 0 ≤ μ} {c : SpaceTime → ℝ} {N : ℕ} {aw Rw d b : ℝ}
    (h : FirstOuterPacketSpatialAngleBounds ray hμ c N aw Rw d) (hdb : d ≤ b) :
    FirstOuterPacketSpatialAngleBounds ray hμ c N aw Rw b := by
  rcases h with ⟨F,F₁,Z,Z₁,geometry,hEnd,a,V,H,r,A,hLead,hg,hg₀,hH,hr,hA,hLog,hJets⟩
  exact ⟨F,F₁,Z,Z₁,geometry,hEnd,a,V,H,r,A,hLead,hg,hg₀,hH,hr,hA,hLog.trans hdb,hJets⟩

set_option synthInstance.maxHeartbeats 550000 in
set_option maxRecDepth 7500 in
set_option maxHeartbeats 27000000 in
/-- Use the actual normalized Gram column in the original cutoff and
angular profile, then compose with the inverse of that same ray. -/
theorem exists_first_packet_spatial_angle_label_class_of_gram :
    ∃ C : ℝ, 0 < C ∧
    ∀ {μ S ℓ K X rX AX aw Rw Λ : ℝ} {v : SpaceTime → Space}
      (ray : FirstOuterRayPhysicalFlow μ S ℓ K v) (hμ : 0 < μ),
      0 < ℓ → ℓ ≤ 1 → 0 ≤ K → 1 ≤ X → 1 ≤ rX → 0 ≤ AX → 0 ≤ aw → 0 < Rw → 1 ≤ Λ →
      Real.log X+Real.log rX+AX ≤ Λ → Real.log ℓ⁻¹ ≤ Λ →
      let T := S/μ
      let I := Icc (0:ℝ) T
      let slab := I ×ˢ (univ : Set Space)
      let D := ray.data
      let J := (K^2*(560*D.Θ^10/D.ε))*(1+T)
      1 ≤ J → Real.log J ≤ Λ →
      FirstOuterRayGramAmplitudeJets ray hμ.le Λ →
      (∀ n, 0 < n → ∀ (t : I) x,
        ‖iteratedFDeriv ℝ n ((ray.maps t).symm : Space → Space) x‖ ≤ X*weight n AX rX) →
      ∀ {c : SpaceTime → ℝ} {N : ℕ}, 1 < N → ContDiffOn ℝ ∞ c slab →
      (∀ z ∈ slab, 0 < c z) → FirstOuterPacketSpatialAngleLabelBounds ray hμ.le c N aw Rw (C*Λ) := by
  rcases exists_first_packet_normalized_amplitude_label_jet_bound with ⟨Ccut,hCcut,label⟩
  rcases exists_first_packet_spatial_angle_bounds with ⟨Cθ,hCθ,physical⟩
  let C₁ := 18*Ccut*Cθ
  let C₂ := max (max Ccut (4:ℝ)+2) Cθ
  have hC₁ : 1 ≤ C₁ :=
    one_le_mul_of_one_le_of_one_le (one_le_mul_of_one_le_of_one_le (by norm_num) hCcut) hCθ
  have hC₂ : 1 ≤ C₂ := hCθ.trans (le_max_right _ _)
  have hlog₁ := Real.log_nonneg hC₁
  have hlog₂ := Real.log_nonneg hC₂
  refine ⟨Real.log C₁+Real.log C₂+9,by positivity,?_⟩
  intro μ S ℓ K X rX AX aw Rw Λ v ray hμ hℓ hℓ₁ hK hX hrX hAX haw hRw hΛ hFlowCost hℓCost
    T I slab D J hJ hJcost amp hInverse c N hN hc hcPos
  rcases amp with ⟨F,F₁,Z,Z₁,geometry,hEnd,H,B,R,A,hH,hB,hR,hA,hGram,hg,hg₀,W,hW,hLift,hAmp⟩
  let g := geometryActivationWeight geometry hμ.le hEnd
  let rAmp := 2*R*(1+J*B)
  let rLabel := max (Ccut*ℓ⁻¹) (max R rAmp)
  let a₀ := max A AX
  let P := Real.exp Λ
  let Hout := C₁*P^2
  let Rout := C₂*P^6
  have hP : 1 ≤ P := Real.one_le_exp (zero_le_one.trans hΛ)
  have hP₀ := zero_le_one.trans hP
  have hH₀ := zero_le_one.trans hH
  have hLogH := Real.log_nonneg hH
  have hLogB := Real.log_nonneg hB
  have hLogR := Real.log_nonneg hR
  have hLogX := Real.log_nonneg hX
  have hLogrX := Real.log_nonneg hrX
  have hPayH : H ≤ P := (Real.log_le_iff_le_exp (zero_lt_one.trans_le hH)).mp (by linarith only [hGram,hLogB,hLogR,hA])
  have hPayB : B ≤ P := (Real.log_le_iff_le_exp (zero_lt_one.trans_le hB)).mp (by linarith only [hGram,hLogH,hLogR,hA])
  have hPayR : R ≤ P := (Real.log_le_iff_le_exp (zero_lt_one.trans_le hR)).mp (by linarith only [hGram,hLogH,hLogB,hA])
  have hPayX : X ≤ P := (Real.log_le_iff_le_exp (zero_lt_one.trans_le hX)).mp (by linarith only [hFlowCost,hLogrX,hAX])
  have hPayrX : rX ≤ P := (Real.log_le_iff_le_exp (zero_lt_one.trans_le hrX)).mp (by linarith only [hFlowCost,hLogX,hAX])
  have hPayJ : J ≤ P := (Real.log_le_iff_le_exp (zero_lt_one.trans_le hJ)).mp hJcost
  have hPayℓ : ℓ⁻¹ ≤ P := (Real.log_le_iff_le_exp (inv_pos.mpr hℓ)).mp hℓCost
  have ha₀ : 0 ≤ a₀ := hA.trans (le_max_left _ _)
  have haΛ : a₀ ≤ Λ := max_le (by linarith only [hGram,hLogH,hLogB,hLogR])
    (by linarith only [hFlowCost,hLogX,hLogrX])
  have hHout : 1 ≤ Hout := one_le_mul_of_one_le_of_one_le hC₁ (one_le_pow₀ hP)
  have hRout : 1 ≤ Rout := one_le_mul_of_one_le_of_one_le hC₂ (one_le_pow₀ hP)
  have hAmpR : rAmp ≤ 4*P^3 := by
    have hJB : J*B ≤ P^2 := by
      rw [pow_two]
      exact mul_le_mul hPayJ hPayB (zero_le_one.trans hB) hP₀
    have hPP : 1 ≤ P^2 := one_le_pow₀ hP
    have hSum : 1+J*B ≤ 2*P^2 := by linarith only [hJB,hPP]
    calc
      _ ≤ (2*P)*(2*P^2) := mul_le_mul (mul_le_mul_of_nonneg_left hPayR (by norm_num)) hSum
        (by positivity) (by positivity)
      _ = _ := by ring
  let M := max Ccut (4:ℝ)
  have hM : 0 ≤ M := (by norm_num : (0:ℝ) ≤ 4).trans (le_max_right _ _)
  have hPow (a b : ℕ) (hab : a ≤ b) : P^a ≤ P^b := pow_le_pow_right₀ hP hab
  have hrLabel : rLabel ≤ M*P^3 := by
    have hPr : P ≤ P^3 := by simpa only [pow_one] using hPow 1 3 (by decide)
    have hR' : R ≤ M*P^3 := (hPayR.trans hPr).trans
      (le_mul_of_one_le_left (by positivity) ((by norm_num : (1:ℝ) ≤ 4).trans (le_max_right _ _)))
    have hAmp' := hAmpR.trans (mul_le_mul_of_nonneg_right (le_max_right Ccut (4:ℝ)) (by positivity : 0 ≤ P^3))
    exact max_le (mul_le_mul (le_max_left _ _) (hPayℓ.trans hPr) (inv_nonneg.mpr hℓ.le) hM)
      (max_le hR' hAmp')
  have hLabel₀ : 0 ≤ rLabel := (by positivity : 0 ≤ Ccut*ℓ⁻¹).trans (le_max_left _ _)
  have hPE : Real.exp a₀ ≤ P := Real.exp_le_exp.mpr haΛ
  have hPhys : rX*(X*rLabel+2)*Real.exp a₀ ≤ (M+2)*P^6 := by
    have hProd : X*rLabel ≤ M*P^4 := calc
      _ ≤ P*(M*P^3) := mul_le_mul hPayX hrLabel hLabel₀ hP₀
      _ = _ := by ring
    have hPP : 1 ≤ P^4 := one_le_pow₀ hP
    have hC : X*rLabel+2 ≤ (M+2)*P^4 := by nlinarith only [hProd,hPP]
    calc
      _ ≤ P*((M+2)*P^4)*P := mul_le_mul (mul_le_mul hPayrX hC (by positivity) hP₀)
        hPE (Real.exp_nonneg _) (by positivity)
      _ = _ := by ring
  have hRadius : max (rX*(X*rLabel+2)*Real.exp a₀) (Cθ*ℓ⁻¹) ≤ Rout := by
    have hPr : P ≤ P^6 := by simpa only [pow_one] using hPow 1 6 (by decide)
    exact max_le (hPhys.trans (mul_le_mul_of_nonneg_right (le_max_left _ _) (by positivity)))
      (mul_le_mul (le_max_right _ _) (hPayℓ.trans hPr) (inv_nonneg.mpr hℓ.le) (zero_le_one.trans hC₂))
  have hHead : Cθ*(3*μ*Ccut*(6*H*J)) ≤ μ*Hout := calc
    _ = μ*C₁*(H*J) := by dsimp only [C₁]; ring
    _ ≤ μ*C₁*P^2 := by
      rw [pow_two]
      exact mul_le_mul_of_nonneg_left (mul_le_mul hPayH hPayJ (zero_le_one.trans hJ) hP₀)
        (by positivity)
    _ = _ := by dsimp only [Hout]; ring
  have hBudget : Real.log Hout+Real.log Rout+a₀ ≤ (Real.log C₁+Real.log C₂+9)*Λ := by
    dsimp only [Hout,Rout]
    rw [Real.log_mul (zero_lt_one.trans_le hC₁).ne' (by positivity),
      Real.log_mul (zero_lt_one.trans_le hC₂).ne' (by positivity)]
    simp only [Real.log_pow,Nat.cast_ofNat,P,Real.log_exp]
    have hConst := le_mul_of_one_le_right (add_nonneg hlog₁ hlog₂) hΛ
    nlinarith only [haΛ,hConst]
  have leading := ray.exists_leading_profiles hμ hℓ hℓ₁ hN hc hcPos
  rcases leading with ⟨a,V,hLeading⟩
  let Q (t : I) (y : Space) := (velocityJacobian (fun z => ray.maps z.1 z.2) (t,y)).comp
    (fixedTransverseFrame (EulerPacketCrossProduct.cross (axis 0) (axis 1))
      (by rw [first_outer_phase_normal_eq_axis_two]; exact norm_pos_iff.mp (by simp [axis,PiLp.norm_single]))).toContinuousLinearMap
  let U (t : I) (y : Space) := Q t y (W y t)
  have hU (t : I) : ContDiffOn ℝ ∞ (U t) (Metric.closedBall (0:Space) ℓ) := by
    have hX' : ContDiff ℝ ∞ (ray.maps t : Space → Space) := ray.smooth_forward.comp_contDiff
      (contDiff_const.prodMk contDiff_id) (fun y => ⟨t.property,mem_univ y⟩)
    have hQ : ContDiff ℝ ∞ (Q t) :=
      (hX'.fderiv_right (by simp)).clm_comp contDiff_const
    let ev : Trace T (EuclideanSpace ℝ (Fin 2)) →L[ℝ] EuclideanSpace ℝ (Fin 2) :=
      ContinuousMap.evalCLM ℝ t
    exact (hQ.clm_apply (ev.contDiff.comp hW)).contDiffOn
  have hLabel := label ray hμ hℓ hLeading g hg U hU (fun t y => hLift y t)
    ha₀ (by positivity : 0 ≤ 6*H*J) (by positivity : 0 ≤ max R rAmp)
    (fun m t y => ((hAmp m t y).2).trans
      (mul_le_mul_of_nonneg_left
        (mul_le_mul_of_nonneg_left (leading_weight_mono
          (by positivity : 0 ≤ max R rAmp) le_rfl (le_max_left A AX) m) (by positivity))
        (hg t).le))
  refine ⟨F,F₁,Z,Z₁,geometry,hEnd,a,V,Hout,Rout,a₀,hLeading,
    fun t => ⟨hg t,geometryActivationWeight_amplitude_le geometry hμ.le hEnd t⟩,
    hg₀,hHout,hRout,ha₀,hBudget,?_,?_⟩
  · intro n t y
    have hMC₂ : M ≤ C₂ := (show M ≤ M+2 by linarith).trans (le_max_left _ _)
    have hrl : rLabel ≤ Rout := hrLabel.trans (mul_le_mul hMC₂
      (hPow 3 6 (by decide)) (by positivity) (zero_le_one.trans hC₂))
    have hhl : 3*μ*Ccut*(6*H*J) ≤ μ*Hout :=
      (le_mul_of_one_le_left (by positivity) hCθ).trans hHead
    exact (hLabel n t y).trans (mul_le_mul hhl (leading_weight_mono hLabel₀ hrl le_rfl n)
      (by unfold weight; positivity) (by positivity))
  intro t j l u J₀ F₀ cost
  have hJet := physical ray hℓ hℓ₁ hK hLeading g ha₀ (by positivity : 0 ≤ 3*μ*Ccut*(6*H*J))
    hLabel₀ (zero_le_one.trans hX) (zero_le_one.trans hrX) haw hRw hLabel
    (fun m hm s x => (hInverse m hm s x).trans
      (mul_le_mul_of_nonneg_left (leading_weight_mono (zero_le_one.trans hrX) le_rfl
        (le_max_right A AX) m) (zero_le_one.trans hX))) t j l
  have hCost : Cθ*(3*μ*Ccut*(6*H*J))*weight (l.length+j) a₀
      (max (rX*(X*rLabel+2)*Real.exp a₀) (Cθ*ℓ⁻¹)) ≤ cost := by
    exact mul_le_mul hHead (leading_weight_mono (by positivity) hRadius le_rfl _)
      (by unfold weight; positivity) (by positivity)
  refine ⟨fun z => ((hJet.1 z).trans hCost),hJet.2.1,hJet.2.2.trans ?_⟩
  apply mul_le_mul_of_nonneg_left _ (by positivity)
  exact mul_le_mul_of_nonneg_left hCost (by positivity)

set_option synthInstance.maxHeartbeats 550000 in
set_option maxRecDepth 7500 in
set_option maxHeartbeats 27000000 in
/-- Use the actual normalized Gram column in the original cutoff and
angular profile, then compose with the inverse of that same ray. -/
theorem exists_first_packet_spatial_angle_class_of_gram :
    ∃ C : ℝ, 0 < C ∧
    ∀ {μ S ℓ K X rX AX aw Rw Λ : ℝ} {v : SpaceTime → Space}
      (ray : FirstOuterRayPhysicalFlow μ S ℓ K v) (hμ : 0 < μ),
      0 < ℓ → ℓ ≤ 1 → 0 ≤ K → 1 ≤ X → 1 ≤ rX → 0 ≤ AX → 0 ≤ aw → 0 < Rw → 1 ≤ Λ →
      Real.log X+Real.log rX+AX ≤ Λ → Real.log ℓ⁻¹ ≤ Λ →
      let T := S/μ
      let I := Icc (0:ℝ) T
      let slab := I ×ˢ (univ : Set Space)
      let D := ray.data
      let J := (K^2*(560*D.Θ^10/D.ε))*(1+T)
      1 ≤ J → Real.log J ≤ Λ →
      FirstOuterRayGramAmplitudeJets ray hμ.le Λ →
      (∀ n, 0 < n → ∀ (t : I) x,
        ‖iteratedFDeriv ℝ n ((ray.maps t).symm : Space → Space) x‖ ≤ X*weight n AX rX) →
      ∀ {c : SpaceTime → ℝ} {N : ℕ}, 1 < N → ContDiffOn ℝ ∞ c slab →
      (∀ z ∈ slab, 0 < c z) → FirstOuterPacketSpatialAngleBounds ray hμ.le c N aw Rw (C*Λ) := by
  rcases exists_first_packet_spatial_angle_label_class_of_gram with ⟨C,hC,read⟩
  refine ⟨C,hC,?_⟩
  intro μ S ℓ K X rX AX aw Rw Λ v ray hμ hℓ hℓ₁ hK hX hrX hAX haw hRw hΛ hFlow hCut
    T I slab D J hJ hJcost amp hInverse c N hN hc hcPos
  exact (read ray hμ hℓ hℓ₁ hK hX hrX hAX haw hRw hΛ hFlow hCut hJ hJcost amp hInverse hN hc hcPos).spatialAngleBounds

end ChaplyginBlowup.Seed
