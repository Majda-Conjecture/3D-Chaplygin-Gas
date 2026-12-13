import ChaplyginBlowup.OuterSeedFirstPacketTimeGrades
import ChaplyginBlowup.DerivativeWeightProduct

/-! Quantitative spatial norms of the time grades of the actual first
packet. A physical time step spends one spatial derivative in advection. -/

noncomputable section

open Set ContinuousLinearMap
open scoped ContDiff

namespace ChaplyginBlowup.Seed

open Acoustic Ray TimeSobolev DerivativeWeight

private theorem weight_le_of_exponent_le (n : ℕ) {A A' r : ℝ} (hA : A ≤ A') (hr : 0 ≤ r) :
    weight n A r ≤ weight n A' r := by
  unfold weight
  exact mul_le_mul_of_nonneg_left
    (Real.exp_le_exp.mpr (mul_le_mul_of_nonneg_right hA (by positivity))) (by positivity)

set_option maxHeartbeats 9000000 in
private theorem time_sum_clm_spatial_bound
    (i : ℕ) (B : ℕ → Space → Space →L[ℝ] Space) (u : ℕ → Space → Space)
    {A r C H : ℝ} (hA : 0 ≤ A) (hr : 0 ≤ r) (hC : 0 ≤ C) (hH : 0 ≤ H)
    (hB : ∀ j ≤ i, ContDiff ℝ ∞ (B j))
    (hu : ∀ j ≤ i, ContDiff ℝ ∞ (u j))
    (hBk : ∀ j ≤ i, ∀ k x, ‖iteratedFDeriv ℝ k (B j) x‖ ≤ C*weight k A r)
    (huk : ∀ j ≤ i, ∀ k x, ‖iteratedFDeriv ℝ k (u j) x‖ ≤ H*weight k A r)
    (k : ℕ) (x : Space) :
    ‖iteratedFDeriv ℝ k
      (fun y => ∑ j ∈ Finset.range (i+1), (i.choose j:ℝ) • B j y (u (i-j) y)) x‖ ≤
      3*(2:ℝ)^i*C*H*weight k A r := by
  let app : (Space →L[ℝ] Space) →L[ℝ] Space →L[ℝ] Space := (ContinuousLinearMap.apply ℝ Space).flip
  have hApp : ‖app‖ ≤ 1 := by
    apply ContinuousLinearMap.opNorm_le_bound _ zero_le_one
    intro M
    rw [show app M = M by ext z; rfl,one_mul]
  let f (j : ℕ) (y : Space) := B j y (u (i-j) y)
  have hSub (j : ℕ) : i-j ≤ i := Nat.sub_le _ _
  have hFin (j : ℕ) (hj : j ∈ Finset.range (i+1)) : j ≤ i := Nat.lt_succ_iff.mp (Finset.mem_range.mp hj)
  have hSmooth (j : ℕ) (hj : j ≤ i) : ContDiff ℝ ∞ (f j) := (hB j hj).clm_apply (hu (i-j) (hSub j))
  have hTerm (j : ℕ) (hj : j ≤ i) : ‖iteratedFDeriv ℝ k (f j) x‖ ≤ 3*C*H*weight k A r := by
    have h := norm_iteratedFDerivWithin_bilinear_le_weight app hApp (mem_univ x) uniqueDiffOn_univ
      (hB j hj).contDiffOn (hu (i-j) (hSub j)).contDiffOn hA hr hr hC hH
      (fun n => by simpa only [iteratedFDerivWithin_univ] using hBk j hj n x)
      (fun n => by simpa only [iteratedFDerivWithin_univ] using huk (i-j) (hSub j) n x) k
    have he : (fun y => app (B j y) (u (i-j) y)) = f j := by funext y; rfl
    simpa only [he,iteratedFDerivWithin_univ,max_self] using h
  change ‖iteratedFDeriv ℝ k (fun y => ∑ j ∈ Finset.range (i+1), (i.choose j:ℝ) • f j y) x‖ ≤ _
  rw [iteratedFDeriv_sum (fun j hj => ((hSmooth j (hFin j hj)).const_smul (i.choose j:ℝ)).of_le
    (ENat.natCast_le_of_coe_top_le_withTop le_rfl k)),Finset.sum_apply]
  apply (norm_sum_le _ _).trans
  calc
    _ ≤ ∑ j ∈ Finset.range (i+1), (i.choose j:ℝ)*(3*C*H*weight k A r) := by
      apply Finset.sum_le_sum
      intro j hj
      rw [iteratedFDeriv_const_smul_apply' ((hSmooth j (hFin j hj)).of_le
        (ENat.natCast_le_of_coe_top_le_withTop le_rfl k)).contDiffAt,norm_smul,
        Real.norm_of_nonneg (Nat.cast_nonneg _)]
      exact mul_le_mul_of_nonneg_left (hTerm j (hFin j hj)) (Nat.cast_nonneg _)
    _ = _ := by
      rw [← Finset.sum_mul]
      have hChoose : (∑ j ∈ Finset.range (i+1), (i.choose j:ℝ)) = (2:ℝ)^i := by
        exact_mod_cast Nat.sum_range_choose i
      rw [hChoose]
      ring

local notation "n₀" => EulerPacketCrossProduct.cross (axis 0) (axis 1)

set_option maxHeartbeats 16000000 in
/-- Estimate the next Eulerian time grade on the same slab from the
actual coefficient and velocity grades and the preceding amplitude
grades. The time-dependent normalization is frozen at the chosen time. -/
theorem exists_first_packet_time_spatial_step :
    ∃ C : ℝ, 0 < C ∧
      ∀ {μ S ℓ K : ℝ} {v : SpaceTime → Space} (ray : FirstOuterRayPhysicalFlow μ S ℓ K v)
        (_ : 0 < μ) (_ : 0 < ℓ) (_ : ℓ ≤ 1) (_ : 0 ≤ K)
        {c : SpaceTime → ℝ} {N : ℕ} {a : SpaceTime → Space} {V : ℕ → SoundProfile},
      FirstOuterPacketLeadingProfilesOn ray c N a V →
      let T := S/μ
      let I := Icc (0:ℝ) T
      let Ω := I ×ˢ (univ : Set Space)
      let Y (z : SpaceTime) := (ray.maps z.1).symm z.2
      let m (z : SpaceTime) := (velocityJacobian Y z).adjoint n₀
      let B (z : SpaceTime) := rayAmplitudeCoefficient (velocityJacobian v z) (m z)
      let d (j : ℕ) := List.replicate j ((1,0):SpaceTime)
      ∀ (g : Trace T ℝ) (t : I) (i : ℕ) {A r θ Cb Cv H : ℝ},
        0 ≤ A → 1 ≤ r → 0 < θ → θ ≤ 1 → 0 ≤ Cb → 0 ≤ Cv → 0 ≤ H →
        let u (j : ℕ) (x : Space) := (ray.data.amplitude*g t)⁻¹ • orderedDerivativeWithin Ω (d j) a (t,x)
        let b (j : ℕ) (x : Space) := orderedDerivativeWithin Ω (d j) B (t,x)
        let w (j : ℕ) (x : Space) := orderedDerivativeWithin Ω (d j) v (t,x)
        (∀ j ≤ i, ∀ k x, ‖iteratedFDeriv ℝ k (b j) x‖ ≤ Cb*weight k A r) →
        (∀ j ≤ i, ∀ k x, ‖iteratedFDeriv ℝ k (w j) x‖ ≤ Cv*weight k A r) →
        (∀ j ≤ i, ∀ k x, ‖iteratedFDeriv ℝ k (u j) x‖ ≤ H*weight k A r) →
        let L := r*Real.exp (C*(1+A)*(2:ℝ)^16*(θ⁻¹)^15)
        ∀ k x, ‖iteratedFDeriv ℝ k (u (i+1)) x‖ ≤
          (3*(2:ℝ)^i*H*(Cb+L*Cv))*weight k (A+θ*(1+A)) r := by
  obtain ⟨C,hC,hShift⟩ := lemma_3_4
  refine ⟨C,hC,?_⟩
  intro μ S ℓ K v ray hμ hℓ hℓ₁ hK c N a V hProfiles T I Ω Y m B d g t i A r θ Cb Cv H
    hA hr hθ hθ₁ hCb hCv hH u b w hB hw hu L k x
  have hT : 0 < T := ray.time_pos
  have hΩ : UniqueDiffOn ℝ Ω := (uniqueDiffOn_Icc hT).prod uniqueDiffOn_univ
  have ha : ContDiffOn ℝ ∞ a Ω := hProfiles.2.2.1
  have hv : ContDiffOn ℝ ∞ v Ω := ray.smooth_velocity
  obtain ⟨hBsm,hRate⟩ := ray.leading_amplitude_time_jet_recursion hμ hℓ hℓ₁ hK hProfiles
  have hSlice {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E]
      {f : SpaceTime → E} (hf : ContDiffOn ℝ ∞ f Ω) (j : ℕ) :
      ContDiff ℝ ∞ (fun y : Space => orderedDerivativeWithin Ω (d j) f (t,y)) :=
    contDiffOn_univ.mp ((orderedDerivativeWithin_contDiffOn hΩ hf (d j)).comp
      (contDiff_const.prodMk contDiff_id).contDiffOn (fun y _ => ⟨t.property,mem_univ y⟩))
  have hUs (j : ℕ) : ContDiff ℝ ∞ (u j) := (hSlice ha j).const_smul _
  let J (j : ℕ) := fderiv ℝ (u j)
  have hJs (j : ℕ) : ContDiff ℝ ∞ (J j) := (hUs j).fderiv_right (m := ∞) (by simp)
  let p := (ray.data.amplitude*g t)⁻¹
  have hJRead (j : ℕ) (y : Space) :
      J j y = p • velocityJacobian (orderedDerivativeWithin Ω (d j) a) (t,y) :=
    ((((hSlice ha j).differentiable (by simp)) y).hasFDerivAt.const_smul p).fderiv
  let f (y : Space) := ∑ j ∈ Finset.range (i+1), (i.choose j:ℝ) • b j y (u (i-j) y)
  let h (y : Space) := ∑ j ∈ Finset.range (i+1), (i.choose j:ℝ) • J j y (w (i-j) y)
  have hEq : u (i+1) = fun y => f y-h y := by
    funext y
    have he : orderedDerivativeWithin Ω (d (i+1)) a (t,y) =
        (∑ j ∈ Finset.range (i+1), i.choose j • b j y (orderedDerivativeWithin Ω (d (i-j)) a (t,y))) -
        (∑ j ∈ Finset.range (i+1), i.choose j •
          velocityJacobian (orderedDerivativeWithin Ω (d j) a) (t,y) (w (i-j) y)) :=
      hRate i (t,y) ⟨t.property,mem_univ y⟩
    change p • (orderedDerivativeWithin Ω (d (i+1)) a (t,y)) = f y-h y
    rw [he,smul_sub,Finset.smul_sum,Finset.smul_sum]
    apply congrArg₂ (· - ·)
    · apply Finset.sum_congr rfl
      intro j _
      rw [← Nat.cast_smul_eq_nsmul ℝ,smul_comm p]
      change (i.choose j:ℝ) • (p • b j y (orderedDerivativeWithin Ω (d (i-j)) a (t,y))) = _
      rw [← map_smul]
    · apply Finset.sum_congr rfl
      intro j _
      rw [← Nat.cast_smul_eq_nsmul ℝ,smul_comm p,hJRead j y,smul_apply]
  let A' := A+θ*(1+A)
  have hAA' : A ≤ A' := le_add_of_nonneg_right (by positivity)
  have hr₀ : 0 ≤ r := zero_le_one.trans hr
  have hL : 0 ≤ L := by dsimp only [L]; positivity
  have hLift {j : ℕ} (hj : j ≤ i) (n : ℕ) (y : Space) :
      ‖iteratedFDeriv ℝ n (J j) y‖ ≤ (H*L)*weight n A' r := by
    change ‖iteratedFDeriv ℝ n (fderiv ℝ (u j)) y‖ ≤ _
    rw [norm_iteratedFDeriv_fderiv]
    have h := (hShift n 1 A 0 r θ hA le_rfl hr hθ hθ₁).1
    have hs : weight (n+1) A r ≤ L*weight n A' r := by
      simpa only [zero_mul,Real.exp_zero,one_mul,pow_one,add_zero,Nat.cast_one,
        show (1:ℝ)+1 = 2 by norm_num,L,A'] using h
    exact (hu j hj (n+1) y).trans ((mul_le_mul_of_nonneg_left hs hH).trans_eq (by ring))
  have hf : ContDiff ℝ ∞ f := ContDiff.sum (fun j _ => ((hSlice hBsm j).clm_apply (hUs (i-j))).const_smul _)
  have hh : ContDiff ℝ ∞ h := ContDiff.sum (fun j _ => ((hJs j).clm_apply (hSlice hv (i-j))).const_smul _)
  have hF := time_sum_clm_spatial_bound i b u hA hr₀ hCb hH
    (fun j _ => hSlice hBsm j) (fun j _ => hUs j) hB hu k x
  have hG := time_sum_clm_spatial_bound i J w (hA.trans hAA') hr₀ (mul_nonneg hH hL) hCv
    (fun j _ => hJs j) (fun j _ => hSlice hv j) (fun _ hj => hLift hj)
    (fun j hj n y => (hw j hj n y).trans
      (mul_le_mul_of_nonneg_left (weight_le_of_exponent_le n hAA' hr₀) hCv)) k x
  let grade := ENat.natCast_le_of_coe_top_le_withTop le_rfl k
  rw [hEq]
  change ‖iteratedFDeriv ℝ k (f-h) x‖ ≤ _
  rw [iteratedFDeriv_sub (hf.of_le grade) (hh.of_le grade),Pi.sub_apply]
  calc
    _ ≤ ‖iteratedFDeriv ℝ k f x‖+‖iteratedFDeriv ℝ k h x‖ := norm_sub_le _ _
    _ ≤ 3*(2:ℝ)^i*Cb*H*weight k A' r + 3*(2:ℝ)^i*(H*L)*Cv*weight k A' r :=
      add_le_add (hF.trans (mul_le_mul_of_nonneg_left (weight_le_of_exponent_le k hAA' hr₀) (by positivity))) hG
    _ = _ := by ring

end ChaplyginBlowup.Seed
