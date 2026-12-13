import ChaplyginBlowup.FirstPacketClosedInverseCoefficientClass
import ChaplyginBlowup.ProfileTotalJetFirstDerivative

/-! The same physical parent has a full first-differential budget at the
original logarithmic scale. No arbitrary extension cap is used. -/

noncomputable section
open Set
open scoped ContDiff
namespace ChaplyginBlowup.Seed
open Acoustic Ray DerivativeWeight

theorem exists_first_ray_physical_parent_first_derivative_cost :
    ∃ C : ℝ, 1 ≤ C ∧ ∀ {μ S ℓ K R B Tparent : ℝ} {u : Flow}
      (ray : FirstOuterRayPhysicalFlow μ S ℓ K (Function.uncurry u.v))
      (coeff : ClosedSoundVelocityRepresentatives ray.time_pos (3/4)
        (fun w : SpaceTime => (u.ρ w.1 w.2)⁻¹) (Function.uncurry u.v)),
      1 ≤ K → 1 ≤ R → S/μ ≤ Tparent → SolvesOn u Tparent →
      WeightedSeedStateClass u (S/μ) (5/4) R B →
      let T := S/μ
      let Λ := 1+Real.log (1+T)+Real.log K+B
      ∀ w ∈ Icc (0:ℝ) T ×ˢ (univ : Set Space),
        ‖fderiv ℝ coeff.C w‖ ≤ Real.exp (C*Λ) ∧
        ‖fderiv ℝ coeff.V w‖ ≤ Real.exp (C*Λ) := by
  obtain ⟨C,hC,coefficients⟩ := exists_first_ray_closed_inverse_coefficient_class 1
  refine ⟨C+2,by linarith only [hC],?_⟩
  intro μ S ℓ K R B Tparent u ray coeff hK hR hWindow sol state T Λ w hw
  obtain ⟨H,r,a,L,hH,hr,_ha,hL,cost,hV,hSound,_⟩ :=
    coefficients ray coeff ray.maps (fun _ _ => rfl) hK hR hWindow sol state
  have hΛ : 1 ≤ Λ := by
    obtain ⟨_,H₀,r₀,A₀,_,_,_,hH₀,hr₀,hA₀,hBudget,_⟩ := state
    have hB : 0 ≤ B :=
      (add_nonneg (add_nonneg (Real.log_nonneg hH₀) (Real.log_nonneg hr₀)) hA₀).trans hBudget
    have hLogT := Real.log_nonneg (le_add_of_nonneg_right ray.time_pos.le)
    have hLogK := Real.log_nonneg hK
    dsimp only [Λ,T]
    linarith only [hB,hLogT,hLogK]
  have weightCost : H*weight 1 a r ≤ Real.exp (C*Λ) := by
    have eq : H*weight 1 a r = Real.exp (Real.log H+Real.log r+a) := by
      rw [Real.exp_add,Real.exp_add,Real.exp_log (zero_lt_one.trans_le hH),
        Real.exp_log (zero_lt_one.trans_le hr)]
      simp only [weight,pow_one,Nat.factorial_one,Nat.cast_one,one_pow,mul_one]
      ring
    rw [eq]
    exact Real.exp_le_exp.mpr (by
      change Real.log H+Real.log r+a+Real.log L ≤ C*Λ at cost
      linarith only [cost,Real.log_nonneg hL])
  have pay : (H+H)*weight 1 a r ≤ Real.exp ((C+2)*Λ) := by
    have two : (2:ℝ) ≤ Real.exp (2*Λ) :=
      (show (2:ℝ) ≤ 2*Λ by linarith only [hΛ]).trans
        ((le_add_of_nonneg_right zero_le_one).trans (Real.add_one_le_exp _))
    calc
      _ = 2*(H*weight 1 a r) := by ring
      _ ≤ Real.exp (2*Λ)*Real.exp (C*Λ) := mul_le_mul two weightCost
        (by unfold weight; positivity) (Real.exp_nonneg _)
      _ = _ := by rw [← Real.exp_add]; congr 1; ring
  have read {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E]
      {g : SpaceTime → E} {n : ℕ} (hn : 1 ≤ n)
      (closed : ContDiffOn ℝ ∞ g (Icc (0:ℝ) T ×ˢ (univ : Set Space)))
      (joint : ContDiffOn ℝ 2 g (Ioo (-coeff.η) (T+coeff.η) ×ˢ (univ : Set Space)))
      (jets : ProfileTotalJetBound T g n 0 a r (fun _ => H)) :
      ‖fderiv ℝ g w‖ ≤ Real.exp ((C+2)*Λ) := by
    have ambient := (joint.contDiffAt ((isOpen_Ioo.prod isOpen_univ).mem_nhds
      (coeff.closed_subset_collar hw))).differentiableAt (by norm_num)
    rw [← ambient.fderivWithin (((uniqueDiffOn_Icc ray.time_pos).prod uniqueDiffOn_univ) w hw)]
    exact (jets.closed_first_derivative_le hn ray.time_pos closed ⟨w.1,hw.1⟩ w.2).trans pay
  exact ⟨read (by decide) coeff.sound_closed coeff.sound_joint hSound,
    read le_rfl coeff.velocity_closed coeff.velocity_joint hV⟩

end ChaplyginBlowup.Seed
