import ChaplyginBlowup.SeedPreparedCenterRaySlowTime
import ChaplyginBlowup.OpenAIGeometry.PrimaryFrame

/-! The old frame for the first outer step is obtained by normalizing
the actual seed normal and the actual first polarization. -/

noncomputable section

open Set ContinuousLinearMap InnerProductSpace
open EulerPacketNormalizedPrimary EulerPacketMovingFrame
open scoped RealInnerProductSpace

namespace ChaplyginBlowup.Seed

open Acoustic Ray

set_option maxHeartbeats 11000000 in
/-- The normalized center directions, initial shear, transport laws and
rank-one tensor all use the prepared parent of the finite seed. -/
theorem PreparedFiniteSeedHistory.center_frame_slow_time
    {X τ μ speed A Q At Qt Bn Rn P r H Ht : ℝ} {N : ℕ} {w : Flow}
    {φ : SpaceTime → ℝ} {m a : SpaceTime → Space} {P₂ : SoundProfile}
    {V : ℕ → SoundProfile} {K : Set Space}
    (data : PreparedFiniteSeedHistory X τ μ speed A Q At Qt Bn Rn P r H Ht N w φ m a P₂ V K)
    (hX : 2 ≤ X) (hτ : 0 < τ) (hμ : 0 < μ) (hN : 2 ≤ N) :
    let I := Icc (0:ℝ) τ
    let B (s : ℝ) := μ⁻¹ • fderiv ℝ (w.v (s/μ)) 0
    let n (s : ℝ) := m (s/μ,0)
    let v (s : ℝ) := a (s/μ,0)
    let p (s : ℝ) := unit (n s)
    let q (s : ℝ) := unit (v s)
    let c := μ⁻¹*(angularWidth X)⁻¹
    let h := primaryShear c n v
    B 0 = baseMatrix X ∧ p 0 = axis 0 ∧ q 0 = axis 1 ∧ h 0 = X^1000 ∧
    ⟪p 0,B 0 (q 0)⟫ = 1 ∧
    ⟪EulerPacketCrossProduct.cross (p 0) (q 0),B 0 (q 0)⟫ = (X^2)⁻¹ ∧
    ContinuousOn B I ∧
    ∀ s ∈ I, ‖p s‖ = 1 ∧ ‖q s‖ = 1 ∧ ⟪p s,q s⟫ = 0 ∧ 0 < h s ∧
      HasDerivWithinAt p (rayRate (B s) (p s)) I s ∧
      HasDerivWithinAt q (velocityRate (B s) (p s) (q s)) I s ∧
      HasDerivWithinAt h ((-⟪p s,B s (p s)⟫-⟪q s,B s (q s)⟫)*h s) I s ∧
      c • (innerSL ℝ (n s)).smulRight (v s) = h s • rankOne ℝ (q s) (p s) := by
  intro I B n v p q c h
  have paths := data.center_ray_slow_time hX hτ hμ hN
  rcases paths with ⟨hB₀,hn₀,hv₀,hB,rate⟩
  change B 0 = baseMatrix X at hB₀
  change n 0 = axis 0 at hn₀
  change v 0 = (μ*(X^10)⁻¹) • axis 1 at hv₀
  change ContinuousOn B I at hB
  change ∀ s ∈ I, n s ≠ 0 ∧ v s ≠ 0 ∧ ⟪n s,v s⟫ = 0 ∧
    HasDerivWithinAt n (-(B s).adjoint (n s)) I s ∧
    HasDerivWithinAt v (amplitudeRhs (B s) (n s) (v s)) I s at rate
  have hXpos : 0 < X := zero_lt_two.trans_le hX
  have hAmp : 0 < μ*(X^10)⁻¹ := mul_pos hμ (inv_pos.mpr (pow_pos hXpos 10))
  have hC : 0 < c := by
    dsimp only [c,angularWidth]
    positivity
  have normAxis (i : Fin 3) : ‖axis i‖ = 1 := by simp [axis,PiLp.norm_single]
  have normZero : ‖v 0‖ = μ*(X^10)⁻¹ := by
    rw [hv₀,norm_smul,Real.norm_of_nonneg hAmp.le,normAxis,mul_one]
  have pZero : p 0 = axis 0 := by simp only [p,unit,hn₀,normAxis,inv_one,one_smul]
  have qZero : q 0 = axis 1 := by
    dsimp only [q,unit]
    rw [normZero,hv₀,smul_smul,inv_mul_cancel₀ hAmp.ne',one_smul]
  have hZero : h 0 = X^1000 := by
    dsimp only [h,primaryShear,c,angularWidth]
    rw [hn₀,normAxis,normZero,one_mul,inv_inv,show X^1010 = X^1000*X^10 from pow_add X 1000 10]
    field_simp [hμ.ne',hXpos.ne']
  have coupling : ⟪p 0,B 0 (q 0)⟫ = 1 := by
    rw [pZero,qZero,hB₀,real_inner_comm,Newtonian.inner_axis]
    norm_num [Seed.base_apply,axis,PiLp.single_apply,PiLp.smul_apply]
  have hCross : EulerPacketCrossProduct.cross (axis 0) (axis 1) = axis 2 := by
    ext i
    fin_cases i <;> norm_num [EulerPacketCrossProduct.cross,cross_apply,axis,PiLp.single_apply,Pi.single_apply,
      show (2:Fin 3) ≠ 0 by decide,show (2:Fin 3) ≠ 1 by decide,
      show (0:Fin 3) ≠ 1 by decide,show (0:Fin 3) ≠ 2 by decide,
      show (1:Fin 3) ≠ 0 by decide,show (1:Fin 3) ≠ 2 by decide]
    all_goals rfl
  have tilt : ⟪EulerPacketCrossProduct.cross (p 0) (q 0),B 0 (q 0)⟫ = (X^2)⁻¹ := by
    rw [pZero,qZero,hB₀,hCross,real_inner_comm,Newtonian.inner_axis]
    norm_num [Seed.base_apply,axis,PiLp.single_apply,PiLp.smul_apply]
    all_goals rfl
  refine ⟨hB₀,pZero,qZero,hZero,coupling,tilt,hB,?_⟩
  intro s hs
  have rates := rate s hs
  rcases rates with ⟨hn,hv,hOrth,hnD,hvD⟩
  have hp : HasDerivWithinAt p (rayRate (B s) (p s)) I s :=
    normalized_ray_hasDerivWithinAt (B s) hnD hn
  have hq : HasDerivWithinAt q (velocityRate (B s) (p s) (q s)) I s :=
    normalized_velocity_hasDerivWithinAt (B s) hvD hv hOrth
  have dh := primaryShear_hasDerivWithinAt (B s) c hnD hvD hn hv hOrth
  have hpNorm : ‖p s‖ = 1 := unit_norm hn
  have hqNorm : ‖q s‖ = 1 := unit_norm hv
  have orth : ⟪p s,q s⟫ = 0 := unit_inner_zero hOrth
  have pos : 0 < h s := mul_pos hC (mul_pos (norm_pos_iff.mpr hn) (norm_pos_iff.mpr hv))
  refine ⟨hpNorm,hqNorm,orth,pos,hp,hq,?_,?_⟩
  · have eq : -(⟪p s,B s (p s)⟫+⟪q s,B s (q s)⟫) =
        -⟪p s,B s (p s)⟫-⟪q s,B s (q s)⟫ := by ring
    rw [← eq]
    simpa only [frameMatrix,frame,Matrix.cons_val_zero,Matrix.cons_val_one] using dh
  · apply ContinuousLinearMap.ext
    intro x
    simp only [smul_apply,smulRight_apply,innerSL_apply_apply,rankOne_apply,h,p,q,
      primaryShear,unit,real_inner_smul_left,smul_smul]
    apply congrArg (fun z : ℝ => z • v s)
    field_simp [norm_ne_zero_iff.mpr hn,norm_ne_zero_iff.mpr hv]

end ChaplyginBlowup.Seed
