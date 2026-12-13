import ChaplyginBlowup.OuterSeedFirstPacketTimeBound
import ChaplyginBlowup.OuterSeedFirstPacketPhysicalMixed

/-! Combine the physical time estimates and the angular factor for the
same first packet in the original weighted periodic cylinder. -/

noncomputable section

open Set MeasureTheory
open scoped ContDiff

namespace ChaplyginBlowup.Seed

open Acoustic Ray TimeSobolev DerivativeWeight

local notation "n₀" => EulerPacketCrossProduct.cross (axis 0) (axis 1)

set_option maxHeartbeats 18500000 in
/-- The actual normalized first profile has the closed-slab mixed
estimates for time orders zero, one, and two, once the same inverse map,
ray coefficient, and parent velocity supply their spatial budgets. -/
theorem exists_first_packet_two_time_mixed_bounds :
    ∃ C Cθ : ℝ, 0 < C ∧ 1 ≤ Cθ ∧
      ∀ {μ S ℓ K : ℝ} {v : SpaceTime → Space} (ray : FirstOuterRayPhysicalFlow μ S ℓ K v)
        (_ : 0 < μ) (_ : 0 < ℓ) (_ : ℓ ≤ 1) (_ : 0 ≤ K)
        {c : SpaceTime → ℝ} {N : ℕ} {a : SpaceTime → Space} {V : ℕ → SoundProfile},
      FirstOuterPacketLeadingProfilesOn ray c N a V →
      let T := S/μ
      let I := Icc (0:ℝ) T
      let Ω := I ×ˢ (univ : Set Space)
      let L := Metric.closedBall (0:Space) ℓ
      let Y (z : SpaceTime) := (ray.maps z.1).symm z.2
      let B (z : SpaceTime) := rayAmplitudeCoefficient (velocityJacobian v z) ((velocityJacobian Y z).adjoint n₀)
      let d (j : ℕ) := List.replicate j ((1,0):SpaceTime)
      ∀ (g : Trace T ℝ) {A H r D rY rC θ Cb Cv aw R : ℝ},
        0 ≤ A → 0 ≤ H → 0 ≤ r → 0 ≤ D → 0 ≤ rY → 0 ≤ rC →
        0 < θ → θ ≤ 1 → 0 ≤ Cb → 0 ≤ Cv → 0 ≤ aw → 0 < R →
        (∀ k (t : I) (y : L),
          ‖iteratedFDerivWithin ℝ k
            (fun x => (ray.data.amplitude*g t)⁻¹ • a (t,ray.maps t x)) L y‖ ≤ H*weight k A r) →
        (∀ j, 0 < j → ∀ (t : I) x,
          ‖iteratedFDeriv ℝ j ((ray.maps t).symm : Space → Space) x‖ ≤ D*weight j A rY) →
        (∀ j ≤ 1, ∀ k (t : I) x,
          ‖iteratedFDeriv ℝ k (fun y => orderedDerivativeWithin Ω (d j) B (t,y)) x‖ ≤ Cb*weight k A rC) →
        (∀ j ≤ 1, ∀ k (t : I) x,
          ‖iteratedFDeriv ℝ k (fun y => orderedDerivativeWithin Ω (d j) v (t,y)) x‖ ≤ Cv*weight k A rC) →
        let rPhys := rY*(D*r+2)*Real.exp A
        let rStep := max 1 (max rPhys rC)
        let A₁ := A+θ*(1+A)
        let A₂ := A₁+θ*(1+A₁)
        let L₀ := rStep*Real.exp (C*(1+A)*(2:ℝ)^16*(θ⁻¹)^15)
        let L₁ := rStep*Real.exp (C*(1+A₁)*(2:ℝ)^16*(θ⁻¹)^15)
        let H₁ := max H (3*H*(Cb+L₀*Cv))
        let H₂ := max H₁ (6*H₁*(Cb+L₁*Cv))
        ∀ (t : I) (i : ℕ), i ≤ 2 → ∀ (j : ℕ) (l : List (Fin 3)),
          let F := (fun e : SpaceTime × ℝ => (V 1 e).fst)
          let J (z : Space × ℝ) := (ray.data.amplitude*g t)⁻¹ • profileMixedJet T F t i j l z
          let Dphys := K*(ℓ/2)
          let ball := Metric.closedBall (0:Space) Dphys
          let cost := Cθ*H₂*weight (l.length+j) A₂ (max rStep (Cθ*ℓ⁻¹))
          let weighted (z : Space × ℝ) := conjugatingWeight aw R z.1 • J z
          let ν := (volume : Measure Space).prod ((volume : Measure ℝ).restrict (Ioc 0 Angle.period))
          (∀ z, ‖J z‖ ≤ cost) ∧ MemLp weighted 2 ν ∧ lpNorm weighted 2 ν ≤
            Real.sqrt Angle.period*(((volume : Measure Space) ball)^(1/2:ℝ)).toReal*
              ((1+Dphys/R)^aw*cost) := by
  obtain ⟨C,hC,step⟩ := exists_first_packet_time_spatial_step
  obtain ⟨Cθ,hCθ,mixed⟩ := exists_first_packet_physical_mixed_bounds
  refine ⟨C,Cθ,hC,hCθ,?_⟩
  intro μ S ℓ K v ray hμ hℓ hℓ₁ hK c N a V hProfiles T I Ω L Y B d g A H r D rY rC θ Cb Cv aw R
    hA hH hr hD hrY hrC hθ hθ₁ hCb hCv haw hR hLabel hY hB hw rPhys rStep A₁ A₂ L₀ L₁ H₁ H₂ t i hi
  let u (j : ℕ) (x : Space) := (ray.data.amplitude*g t)⁻¹ • orderedDerivativeWithin Ω (d j) a (t,x)
  have hMono (k : ℕ) {A₀ A' r₀ r' : ℝ} (hA' : A₀ ≤ A') (hr₀ : 0 ≤ r₀) (hr' : r₀ ≤ r') :
      weight k A₀ r₀ ≤ weight k A' r' := by
    unfold weight
    exact mul_le_mul (mul_le_mul_of_nonneg_right (pow_le_pow_left₀ hr₀ hr' k) (sq_nonneg _))
      (Real.exp_le_exp.mpr (mul_le_mul_of_nonneg_right hA' (by positivity))) (Real.exp_nonneg _)
      (mul_nonneg (pow_nonneg (hr₀.trans hr') _) (sq_nonneg _))
  have hrPhys : 0 ≤ rPhys := by dsimp only [rPhys]; positivity
  have hrStep : 1 ≤ rStep := le_max_left _ _
  have hrP : rPhys ≤ rStep := (le_max_left _ _).trans (le_max_right _ _)
  have hrC' : rC ≤ rStep := (le_max_right _ _).trans (le_max_right _ _)
  have hAA₁ : A ≤ A₁ := le_add_of_nonneg_right (by positivity)
  have hA₁ : 0 ≤ A₁ := hA.trans hAA₁
  have hA₁A₂ : A₁ ≤ A₂ := le_add_of_nonneg_right (by positivity)
  have hA₂ : 0 ≤ A₂ := hA₁.trans hA₁A₂
  have hHH₁ : H ≤ H₁ := le_max_left _ _
  have hH₁ : 0 ≤ H₁ := hH.trans hHH₁
  have hH₁H₂ : H₁ ≤ H₂ := le_max_left _ _
  have hH₂ : 0 ≤ H₂ := hH₁.trans hH₁H₂
  have hRStep : 0 ≤ rStep := zero_le_one.trans hrStep
  have hWiden (k : ℕ) (x : Space) (u₀ : Space → Space)
      {P P' A₀ A' : ℝ} (hp : 0 ≤ P) (hPP' : P ≤ P') (hAA' : A₀ ≤ A')
      (h : ‖iteratedFDeriv ℝ k u₀ x‖ ≤ P*weight k A₀ rStep) :
      ‖iteratedFDeriv ℝ k u₀ x‖ ≤ P'*weight k A' rStep := by
    exact h.trans (mul_le_mul hPP' (hMono k hAA' hRStep le_rfl)
      (by unfold weight; positivity) (hp.trans hPP'))
  have hB' (j : ℕ) (hj : j ≤ 1) (k : ℕ) (x : Space) :=
    (hB j hj k t x).trans (mul_le_mul_of_nonneg_left (hMono k le_rfl hrC hrC') hCb)
  have hw' (j : ℕ) (hj : j ≤ 1) (k : ℕ) (x : Space) :=
    (hw j hj k t x).trans (mul_le_mul_of_nonneg_left (hMono k le_rfl hrC hrC') hCv)
  have hPhys := ray.normalized_amplitude_physical_spatial hℓ hℓ₁ hK hProfiles g
    hA hH hr hD hrY hLabel hY t
  have hZero (k : ℕ) (x : Space) : ‖iteratedFDeriv ℝ k (u 0) x‖ ≤ H*weight k A rStep :=
    (hPhys.2 k x).1.trans (mul_le_mul_of_nonneg_left (hMono k le_rfl hrPhys hrP) hH)
  have hOne (k : ℕ) (x : Space) : ‖iteratedFDeriv ℝ k (u 1) x‖ ≤ H₁*weight k A₁ rStep := by
    have h := step ray hμ hℓ hℓ₁ hK hProfiles g t 0 (A := A) (r := rStep) (θ := θ)
      hA hrStep hθ hθ₁ hCb hCv hH (fun j hj => hB' j (hj.trans (by decide)))
      (fun j hj => hw' j (hj.trans (by decide))) (fun j hj => by
        obtain rfl := Nat.eq_zero_of_le_zero hj
        exact hZero) k x
    exact (by simpa only [pow_zero,mul_one] using h : ‖iteratedFDeriv ℝ k (u 1) x‖ ≤
      (3*H*(Cb+L₀*Cv))*weight k A₁ rStep).trans
      (mul_le_mul_of_nonneg_right (le_max_right _ _) (by unfold weight; positivity))
  have hFirst (j : ℕ) (hj : j ≤ 1) (k : ℕ) (x : Space) :
      ‖iteratedFDeriv ℝ k (u j) x‖ ≤ H₁*weight k A₁ rStep := by
    rcases Nat.le_one_iff_eq_zero_or_eq_one.mp hj with rfl | rfl
    · exact hWiden k x (u 0) hH hHH₁ hAA₁ (hZero k x)
    · exact hOne k x
  have hTwo (k : ℕ) (x : Space) : ‖iteratedFDeriv ℝ k (u 2) x‖ ≤ H₂*weight k A₂ rStep := by
    have h := step ray hμ hℓ hℓ₁ hK hProfiles g t 1 (A := A₁) (r := rStep) (θ := θ)
      hA₁ hrStep hθ hθ₁ hCb hCv hH₁
      (fun j hj k y => (hB' j hj k y).trans (mul_le_mul_of_nonneg_left (hMono k hAA₁ hRStep le_rfl) hCb))
      (fun j hj k y => (hw' j hj k y).trans (mul_le_mul_of_nonneg_left (hMono k hAA₁ hRStep le_rfl) hCv))
      hFirst k x
    have h' : ‖iteratedFDeriv ℝ k (u 2) x‖ ≤ (6*H₁*(Cb+L₁*Cv))*weight k A₂ rStep := by
      convert h using 1
      ring
    exact h'.trans (mul_le_mul_of_nonneg_right (le_max_right _ _) (by unfold weight; positivity))
  have hFinal (k : ℕ) (x : Space) : ‖iteratedFDeriv ℝ k (u i) x‖ ≤ H₂*weight k A₂ rStep := by
    rcases lt_or_eq_of_le hi with hlt | rfl
    · exact hWiden k x (u i) hH₁ hH₁H₂ hA₁A₂ (hFirst i (Nat.lt_succ_iff.mp hlt) k x)
    · exact hTwo k x
  exact mixed ray hℓ hℓ₁ hK hProfiles g t i hA₂ hH₂ hRStep haw hR hFinal

end ChaplyginBlowup.Seed
