import ChaplyginBlowup.FirstPacketClosedSolutionOnExactFlow
import ChaplyginBlowup.FirstPacketExactOuterChildOnRay
import ChaplyginBlowup.SoundProfilePreparedStateMargin

/-! The first corrected child retains a strict state margin from its
own original finite sum. This supplies the parent slack for the next
prepared packet at all times of the closed window. -/

noncomputable section
open Set
namespace ChaplyginBlowup.Seed
open Acoustic

/-- Both physical coordinates of a correction are read from the same
weighted zero word in the normalized acoustic fibre. -/
theorem ClosedSeedNewtonSolution.pointwise_state_distance
    {T a R err : ℝ} {q : ℕ} {Z : SpaceTime → SoundState}
    (correction : ClosedSeedNewtonSolution Z T a R err q) (ha : 0 ≤ a)
    (t : Icc (0:ℝ) T) (x : Space) :
    ‖(correction.flow.v t x,(correction.flow.ρ t x)⁻¹)-Z (t,x)‖ ≤ err := by
  let diff : SoundState := (correction.flow.v t x,(correction.flow.ρ t x)⁻¹)-Z (t,x)
  have weight : 1 ≤ conjugatingWeight a R x := Real.one_le_rpow (le_add_of_nonneg_right (by positivity)) (by positivity)
  have weighted : conjugatingWeight a R x*‖correction.jet 0 t x‖ ≤ err :=
    correction.weightedPointwise 0 [] (Nat.zero_le _) t x
  have error : ‖soundFibreEquiv diff‖ ≤ err := by
    change ‖soundFibreEquiv ((correction.flow.v t x,(correction.flow.ρ t x)⁻¹)-Z (t,x))‖ ≤ err
    rw [← correction.physicalError t x]
    exact (le_mul_of_one_le_left (norm_nonneg _) weight).trans weighted
  exact norm_prod_le_iff.mpr ⟨(WithLp.norm_snd_le (p := 2) (α := ℝ) (β := Space) (soundFibreEquiv diff)).trans error,
    (WithLp.norm_fst_le (p := 2) (α := ℝ) (β := Space) (soundFibreEquiv diff)).trans error⟩

set_option synthInstance.maxHeartbeats 650000 in
set_option maxRecDepth 10500 in
set_option maxHeartbeats 15000000 in
theorem IsFirstPacketExactOuterChild.parent_state_margin
    {μ z S ℓ K : ℝ} {old : ExactOuterLayer μ z 0}
    {ray : FirstOuterRayPhysicalFlow μ S ℓ K (Function.uncurry old.flow.v)} {hμ : 0 < μ}
    {freq R : ℝ} {hf : 1 ≤ freq} {hR : 1 ≤ R} {q bLin b : ℕ} {hb : 6 ≤ b} {N : ℕ}
    {Rmean U Pparent P₀ Yquarter ε X Ch εsolver Csolver Bphys γ Cq Dq : ℝ}
    {child : ExactOuterLayer μ z 1}
    (selected : IsFirstPacketExactOuterChild (old := old) ray hμ hf hR q bLin b hb N
      Rmean U Pparent P₀ Yquarter ε X Ch εsolver Csolver Bphys γ Cq Dq child)
    (hf₂ : 2 ≤ freq) {T : ℝ} (window : T ≤ S/μ) :
    ∀ w ∈ Icc (0:ℝ) T ×ˢ (univ : Set Space),
      let c := (child.flow.ρ w.1 w.2)⁻¹
      (1/2:ℝ)+2*(1/64) ≤ c ∧ c ≤ 2-2*(1/64) ∧
        ‖child.flow.v w.1 w.2‖+2*(1+(1/2:ℝ))*(1/64) ≤ (1/2:ℝ)*c := by
  obtain ⟨_t,_clock,_matrix,_cap,_normal,_amplitude,_coupling,_tilt,prepared⟩ := selected
  obtain ⟨_F,_F₁,_V,_V₁,_geometry,_hEnd,_a,_profiles,_leading,_hg,_hg₀,_P,_parity,_second,_cost,
    atSum,low,_graphs,_radial,_phase⟩ := prepared
  obtain ⟨correction,same,order⟩ := atSum.2.closed_newton_solution_on_field
  have exponent : -(N:ℝ)+Dq ≤ -5 := by linarith only [order,(Nat.cast_nonneg q : (0:ℝ) ≤ q)]
  have price : freq^(-(N:ℝ)+Dq) ≤ 1/32 := calc
    _ ≤ freq^(-(5:ℝ)) := Real.rpow_le_rpow_of_exponent_le hf exponent
    _ = (freq^5)⁻¹ := by rw [Real.rpow_neg (zero_le_one.trans hf),Real.rpow_ofNat]
    _ ≤ ((2:ℝ)^5)⁻¹ := inv_anti₀ (by norm_num) (pow_le_pow_left₀ (by norm_num) hf₂ 5)
    _ = _ := by norm_num
  rintro ⟨s,x⟩ member c
  let t : Icc (0:ℝ) (S/μ) := ⟨s,member.1.1,member.1.2.trans window⟩
  have dist := (correction.pointwise_state_distance (by norm_num) t x).trans price
  rw [same] at dist
  obtain ⟨lower,upper,speed⟩ := low.1 (s,x) ⟨t.property,mem_univ x⟩
  have result := preparedPacket_stateMargins_of_stateDistance (d := 1/2) (D := 2) (ν := 1/2)
    (by norm_num) dist (by rw [show (2:ℝ)*(1/32) = 1/16 by norm_num]; exact lower)
    (by rw [show (2:ℝ)*(1/32) = 1/16 by norm_num]; exact upper)
    (by rw [show (2:ℝ)*(1+1/2)*(1/32) = (1+1/2)*(1/16) by norm_num]; exact speed)
  simpa only [show (2:ℝ)*(1/64) = 1/32 by norm_num,
    show (2:ℝ)*(1+1/2)*(1/64) = (1+1/2)*(1/32) by norm_num] using result

end ChaplyginBlowup.Seed
