import ChaplyginBlowup.OuterSeedFirstRayPhaseMargin
import ChaplyginBlowup.SeedPhaseNormalTimeGrade
import ChaplyginBlowup.DerivativeWeightProduct

/-! The phase normal and its first Eulerian time rate on the actual
closed first-ray slab. Each spatial differentiation is paid in the same
order-sixteen class as the parent seed. -/

noncomputable section

open Set ContinuousLinearMap InnerProductSpace
open scoped ContDiff RealInnerProductSpace

namespace ChaplyginBlowup.Seed

open Acoustic DerivativeWeight

local notation "n₀" => EulerPacketCrossProduct.cross (axis 0) (axis 1)
local notation "Op" => Space →L[ℝ] Space

/-- The Eulerian time rate of the spatial normal of an actual
transported phase, on the whole closed slab. -/
theorem closed_phase_normal_time_rate
    {T : ℝ} {φ : SpaceTime → ℝ} {v m : SpaceTime → Space} (hT : 0 < T) :
    let I := Icc (0:ℝ) T
    let Ω := I ×ˢ (univ : Set Space)
    ContDiffOn ℝ ∞ φ Ω → ContDiffOn ℝ ∞ v Ω → ContDiffOn ℝ ∞ m Ω →
    (∀ (t : I) x, HasFDerivAt (fun y => φ (t,y)) (innerSL ℝ (m (t,x))) x) →
    EqOn (fun z => fderivWithin ℝ φ Ω z (1,v z)) 0 Ω →
    EqOn (fun z => fderivWithin ℝ m Ω z (1,0))
      (fun z => -((velocityJacobian v z).adjoint (m z))-velocityJacobian m z (v z)) Ω := by
  intro I Ω hφ hv hm hGradient hTransport
  have hMaterial := seedPhaseNormal_closed_material hT hφ hv hm
    (fun z hz => ⟨(hasGradientAt_iff_hasFDerivAt.mpr (hGradient ⟨z.1,hz.1⟩ z.2)).gradient.symm,
      hTransport hz⟩)
  intro z hz
  have hSpace := congrArg (fun J : Op => J (v z))
    (fderiv_spaceSlice (hm.differentiableOn (by simp)) hz.1 z.2)
  change velocityJacobian m z (v z) = fderivWithin ℝ m Ω z (0,v z) at hSpace
  have h := hMaterial z hz
  change fderivWithin ℝ m Ω z (1,v z) = -((velocityJacobian v z).adjoint (m z)) at h
  rw [show ((1:ℝ),v z) = (1,0)+(0,v z) by simp,map_add,← hSpace] at h
  exact eq_sub_of_add_eq h

/-- The physical first-ray normal supplies its own Eulerian time rate,
with the advection term evaluated on the same closed physical slab. -/
theorem FirstOuterRayPhysicalFlow.phase_normal_eulerian_rate
    {μ S ℓ K : ℝ} {v : SpaceTime → Space} (ray : FirstOuterRayPhysicalFlow μ S ℓ K v) :
    let Ω := Icc (0:ℝ) (S/μ) ×ˢ (univ : Set Space)
    let Y (z : SpaceTime) := (ray.maps z.1).symm z.2
    let m (z : SpaceTime) := (velocityJacobian Y z).adjoint n₀
    ContDiffOn ℝ ∞ m Ω ∧
      EqOn (fun z => fderivWithin ℝ m Ω z (1,0))
        (fun z => -((velocityJacobian v z).adjoint (m z)) - velocityJacobian m z (v z)) Ω := by
  intro Ω Y m
  obtain ⟨hφ,hm,_,hGradient,_,hTransport,_⟩ := ray.closed_material_phase n₀
  exact ⟨hm,closed_phase_normal_time_rate ray.time_pos hφ ray.smooth_velocity hm hGradient hTransport⟩

private theorem weight_le_of_exponent (n : ℕ) {A B r : ℝ} (hr : 0 ≤ r) (hA : A ≤ B) :
    weight n A r ≤ weight n B r := by
  unfold weight
  gcongr

private theorem norm_iteratedFDeriv_apply_le
    {F : Space → Op} {u : Space → Space} (hF : ContDiff ℝ ∞ F) (hu : ContDiff ℝ ∞ u)
    {A r C D : ℝ} (hA : 0 ≤ A) (hr : 0 ≤ r) (hC : 0 ≤ C) (hD : 0 ≤ D) (n : ℕ) (x : Space)
    (hFJ : ∀ k, ‖iteratedFDeriv ℝ k F x‖ ≤ C*weight k A r)
    (huJ : ∀ k, ‖iteratedFDeriv ℝ k u x‖ ≤ D*weight k A r) :
    ‖iteratedFDeriv ℝ n (fun y => F y (u y)) x‖ ≤ 3*C*D*weight n A r := by
  let app : Op →L[ℝ] Space →L[ℝ] Space := (ContinuousLinearMap.apply ℝ Space).flip
  have hApp : ‖app‖ ≤ 1 := by
    apply opNorm_le_bound _ zero_le_one
    intro J
    rw [show app J = J by ext u; rfl,one_mul]
  change ‖iteratedFDeriv ℝ n (fun y => app (F y) (u y)) x‖ ≤ _
  simpa only [iteratedFDerivWithin_univ,max_self] using
    norm_iteratedFDerivWithin_bilinear_le_weight app hApp (mem_univ x) uniqueDiffOn_univ
      hF.contDiffOn hu.contDiffOn hA hr hr hC hD
      (fun k => by simpa only [iteratedFDerivWithin_univ] using hFJ k)
      (fun k => by simpa only [iteratedFDerivWithin_univ] using huJ k) n

set_option maxHeartbeats 16000000 in
/-- The true normal and its first Eulerian time rate share the spatial
budget obtained by paying two fixed derivative shifts. The same
inverse particle map determines the normal and the phase. -/
theorem exists_first_ray_normal_time_tensor_bounds :
    ∃ C : ℝ, 0 < C ∧
      ∀ {μ S ℓ K H A r : ℝ} {v : SpaceTime → Space} (ray : FirstOuterRayPhysicalFlow μ S ℓ K v),
      1 ≤ H → 0 ≤ A → 1 ≤ r →
      let I := Icc (0:ℝ) (S/μ)
      let Ω := I ×ˢ (univ : Set Space)
      let Y (z : SpaceTime) := (ray.maps z.1).symm z.2
      let m (z : SpaceTime) := (velocityJacobian Y z).adjoint n₀
      let A₁ := A+(1+A)
      let A₂ := A₁+(1+A₁)
      let L := r*Real.exp (C*(1+A₁))
      let M := 6*(H*L)^2
      (∀ n, 0 < n → ∀ (t : I) x,
        ‖iteratedFDeriv ℝ n ((ray.maps t).symm : Space → Space) x‖ ≤ H*weight n A r) →
      (∀ n (t : I) x, ‖iteratedFDeriv ℝ n (fun y => v (t,y)) x‖ ≤ H*weight n A r) →
      ∀ j ≤ 1, ∀ n (t : I) x,
        ‖iteratedFDeriv ℝ n
          (fun y => orderedDerivativeWithin Ω (List.replicate j ((1,0):SpaceTime)) m (t,y)) x‖ ≤
          M*weight n A₂ r := by
  rcases lemma_3_4 with ⟨C₀,hC₀,shift⟩
  let C := C₀*(2:ℝ)^16
  refine ⟨C,by dsimp only [C]; positivity,?_⟩
  intro μ S ℓ K H A r v ray hH hA hr I Ω Y m A₁ A₂ L M hMap hV
  have hmData := ray.phase_normal_eulerian_rate
  have hm := hmData.1
  have h01 : A ≤ A₁ := le_add_of_nonneg_right (by positivity)
  have hA₁ := hA.trans h01
  have h12 : A₁ ≤ A₂ := le_add_of_nonneg_right (by positivity)
  have hA₂ := hA₁.trans h12
  have hL : 1 ≤ L := one_le_mul_of_one_le_of_one_le hr (Real.one_le_exp (by dsimp only [C]; positivity))
  have hL₀ := zero_le_one.trans hL
  have hH₀ := zero_le_one.trans hH
  have hr₀ := zero_le_one.trans hr
  have shiftOne {a : ℝ} (ha : 0 ≤ a) (ha' : a ≤ A₁) (n : ℕ) :
      weight (n+1) a r ≤ L*weight n (a+(1+a)) r := by
    have h := (shift n 1 a 0 r 1 ha le_rfl hr zero_lt_one le_rfl).1
    have hExp : C₀*(1+a)*(2:ℝ)^16 = C*(1+a) := by dsimp only [C]; ring
    have h' : weight (n+1) a r ≤ (r*Real.exp (C*(1+a)))*weight n (a+(1+a)) r := by
      simpa only [Nat.cast_one,one_add_one_eq_two,one_mul,pow_one,inv_one,one_pow,mul_one,
        add_zero,zero_mul,Real.exp_zero,hExp] using h
    apply h'.trans
    have hE : Real.exp (C*(1+a)) ≤ Real.exp (C*(1+A₁)) :=
      Real.exp_le_exp.mpr (mul_le_mul_of_nonneg_left (by linarith only [ha']) (by dsimp only [C]; positivity))
    exact mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hE hr₀) (by unfold weight; positivity)
  have weaken (n : ℕ) {a b Q : ℝ} (hab : a ≤ b) (hQ : 0 ≤ Q) :
      Q*weight n a r ≤ Q*weight n b r := mul_le_mul_of_nonneg_left (weight_le_of_exponent n hr₀ hab) hQ
  let adj : Op →L[ℝ] Op :=
    (ContinuousLinearMap.adjoint (𝕜 := ℝ) (E := Space) (F := Space)).toContinuousLinearEquiv.toContinuousLinearMap
  have adjNorm : ‖adj‖ ≤ 1 := by
    apply opNorm_le_bound _ zero_le_one
    intro J
    change ‖J.adjoint‖ ≤ 1*‖J‖
    rw [adjoint.norm_map,one_mul]
  let eval : Op →L[ℝ] Space := (ContinuousLinearMap.apply ℝ Space n₀).comp adj
  have hEval : ‖eval‖ ≤ 1 := by
    apply opNorm_le_bound _ zero_le_one
    intro J
    change ‖J.adjoint n₀‖ ≤ 1*‖J‖
    have hn : ‖n₀‖ = 1 := by rw [first_outer_phase_normal_eq_axis_two]; simp [axis,PiLp.norm_single]
    exact (J.adjoint.le_opNorm n₀).trans_eq (by rw [adjoint.norm_map,hn,mul_one,one_mul])
  have readM (t : I) (n : ℕ) (x : Space) :
      ‖iteratedFDeriv ℝ n (fun y => m (t,y)) x‖ ≤ (H*L)*weight n A₁ r := by
    let Z : Space → Space := (ray.maps t).symm
    have hZ : ContDiff ℝ ∞ Z := ray.smooth_inverse.comp_contDiff
      (contDiff_const.prodMk contDiff_id) (fun y => ⟨t.property,mem_univ y⟩)
    have hJ : ContDiff ℝ ∞ (fderiv ℝ Z) := hZ.fderiv_right (by simp)
    change ‖iteratedFDeriv ℝ n (eval ∘ fderiv ℝ Z) x‖ ≤ _
    have h := eval.norm_iteratedFDeriv_comp_left (x := x) hJ.contDiffAt
      (ENat.natCast_le_of_coe_top_le_withTop le_rfl n)
    refine h.trans ((mul_le_of_le_one_left (norm_nonneg _) hEval).trans ?_)
    rw [norm_iteratedFDeriv_fderiv]
    exact (hMap (n+1) (Nat.succ_pos n) t x).trans
      ((mul_le_mul_of_nonneg_left (shiftOne hA h01 n) hH₀).trans_eq (by ring))
  intro j hj n t x
  have hHL := mul_nonneg hH₀ hL₀
  have hHL₁ := one_le_mul_of_one_le_of_one_le hH hL
  have hM : H*L ≤ M := by
    dsimp only [M]
    nlinarith only [hHL₁,mul_nonneg (sub_nonneg.mpr hHL₁) hHL]
  rcases (show j = 0 ∨ j = 1 by omega) with rfl | rfl
  · exact (readM t n x).trans ((weaken n h12 hHL).trans
      (mul_le_mul_of_nonneg_right hM (by unfold weight; positivity)))
  let u (y : Space) := v (t,y)
  let b (y : Space) := m (t,y)
  have hu : ContDiff ℝ ∞ u := ray.smooth_velocity.comp_contDiff
    (contDiff_const.prodMk contDiff_id) (fun y => ⟨t.property,mem_univ y⟩)
  have hb : ContDiff ℝ ∞ b := hm.comp_contDiff
    (contDiff_const.prodMk contDiff_id) (fun y => ⟨t.property,mem_univ y⟩)
  let P := adj ∘ fderiv ℝ u
  let Q := fderiv ℝ b
  let F (y : Space) := P y (b y)
  let G (y : Space) := Q y (u y)
  have hP : ContDiff ℝ ∞ P := adj.contDiff.comp (hu.fderiv_right (by simp))
  have hQ : ContDiff ℝ ∞ Q := hb.fderiv_right (by simp)
  have hF : ContDiff ℝ ∞ F := hP.clm_apply hb
  have hG : ContDiff ℝ ∞ G := hQ.clm_apply hu
  have hPcap (k : ℕ) : ‖iteratedFDeriv ℝ k P x‖ ≤ (H*L)*weight k A₂ r := by
    have h := adj.norm_iteratedFDeriv_comp_left (x := x) (hu.fderiv_right (by simp)).contDiffAt
      (ENat.natCast_le_of_coe_top_le_withTop le_rfl k)
    refine (h.trans (mul_le_of_le_one_left (norm_nonneg _) adjNorm)).trans ?_
    rw [norm_iteratedFDeriv_fderiv]
    exact (hV (k+1) t x).trans (((mul_le_mul_of_nonneg_left (shiftOne hA h01 k) hH₀).trans_eq (by ring)).trans
      (weaken k h12 hHL))
  have hQcap (k : ℕ) : ‖iteratedFDeriv ℝ k Q x‖ ≤ (H*L*L)*weight k A₂ r := by
    change ‖iteratedFDeriv ℝ k (fderiv ℝ b) x‖ ≤ _
    rw [norm_iteratedFDeriv_fderiv]
    exact (readM t (k+1) x).trans
      ((mul_le_mul_of_nonneg_left (shiftOne hA₁ le_rfl k) hHL).trans_eq (by ring))
  have hFcap := norm_iteratedFDeriv_apply_le hP hb hA₂ hr₀ hHL hHL n x hPcap
    (fun k => (readM t k x).trans (weaken k h12 hHL))
  have hGcap := norm_iteratedFDeriv_apply_le hQ hu hA₂ hr₀ (mul_nonneg hHL hL₀) hH₀ n x hQcap
    (fun k => (hV k t x).trans (weaken k (h01.trans h12) hH₀))
  have he : (fun y => orderedDerivativeWithin Ω (List.replicate 1 ((1,0):SpaceTime)) m (t,y)) =
      fun y => -F y-G y := funext fun y => hmData.2 (show (↑t,y) ∈ Ω from ⟨t.property,mem_univ _⟩)
  rw [he]
  change ‖iteratedFDeriv ℝ n (-F-G) x‖ ≤ _
  let grade := ENat.natCast_le_of_coe_top_le_withTop le_rfl n
  have hNeg : ContDiff ℝ n (-F) := (hF.of_le grade).neg
  rw [iteratedFDeriv_sub_apply hNeg.contDiffAt (hG.of_le grade).contDiffAt,iteratedFDeriv_neg_apply]
  exact ((norm_sub_le _ _).trans (add_le_add (by simpa only [norm_neg] using hFcap) hGcap)).trans_eq
    (by dsimp only [M]; ring)

end ChaplyginBlowup.Seed
