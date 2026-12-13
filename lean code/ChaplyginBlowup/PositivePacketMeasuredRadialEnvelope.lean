import ChaplyginBlowup.PhysicalFrobeniusRadialChargeOnClosedPacket
import ChaplyginBlowup.OuterWeightedRadialCostAtMach

/-! Keep the measured coefficients of the positive packet so the closed
physical gradient and the two radial norms can be read on its own Newton child. -/

noncomputable section
open Set Filter MeasureTheory
open scoped ENNReal Topology
namespace ChaplyginBlowup.Seed
open Acoustic

/-- The coefficient is common to the oscillatory error, the mean tail
and the correction tail. The last tail in the actual comparison costs six. -/
structure PacketRadialCoefficientBounds (μ u freq r A M : ℝ) : Prop where
  radius_pos : 0 < r
  diameter_le : 2*r ≤ Real.exp (-7*u)
  measured : ∃ C : ℝ, 6 ≤ C ∧ C ≤ Real.exp ((u^2)^(5/8:ℝ)) ∧
    A ≤ (2*(64*Real.exp 6+1))*μ*Real.exp u+C/freq ∧ M ≤ C/freq^2

/-- At each finite order the coefficient is measured before taking the
local threshold. The coefficient of the manuscript exponent is then one. -/
theorem eventually_radial_profile_cost (C : ℝ) :
    ∀ᶠ v : ℝ in atTop, Real.exp (C*v^2) ≤ Real.exp (((v^2)^2)^(5/8:ℝ)) := by
  filter_upwards [eventually_ge_atTop (1:ℝ),
    (tendsto_rpow_atTop (by norm_num : (0:ℝ) < 1/2)).eventually (eventually_ge_atTop C)] with v hv paid
  have pos := zero_lt_one.trans_le hv
  apply Real.exp_le_exp.mpr
  calc
    _ ≤ v^(1/2:ℝ)*v^2 := mul_le_mul_of_nonneg_right paid (sq_nonneg v)
    _ = ((v^2)^2)^(5/8:ℝ) := by
      rw [show (v^2)^2 = v^(4:ℝ) by rw [Real.rpow_ofNat]; ring,
        ← Real.rpow_mul pos.le,show (4:ℝ)*(5/8) = 1/2+2 by norm_num,Real.rpow_add pos,Real.rpow_ofNat]

/-- The envelope of the actual update, with its transport radius and the
two different weight radii still visible. -/
def MeasuredOuterPacketRadialEnvelope (μ u freq r Rmean Rcorr Dq : ℝ) (N : ℕ) (b : ℝ → ℝ) : Prop :=
  ∃ A M : ℝ, PacketRadialCoefficientBounds μ u freq r A M ∧ b = fun x =>
    A*(Iio (2*r)).indicator (fun _ => (1:ℝ)) x+M*radialPowerEnvelope (5/4) Rmean x+
      (6*freq^(-(N:ℝ)+Dq))*radialPowerEnvelope (5/4) Rcorr x

/-- Express the actual envelope on the positive half-line using one measured
coefficient for the oscillatory error, mean tail and Newton tail. -/
theorem MeasuredOuterPacketRadialEnvelope.on_positive_radii
    {μ u freq r Rmean Rcorr Dq : ℝ} {N : ℕ} {b : ℝ → ℝ}
    (measured : MeasuredOuterPacketRadialEnvelope μ u freq r Rmean Rcorr Dq N b) (hf : 0 ≤ freq) :
    0 < r ∧ 2*r ≤ Real.exp (-7*u) ∧ ∃ C : ℝ, C ≤ Real.exp ((u^2)^(5/8:ℝ)) ∧
      ∀ x ∈ Ioi (0:ℝ), b x ≤
        (2*(64*Real.exp 6+1)*μ*Real.exp u+C/freq)*(Ico 0 (2*r)).indicator (fun _ => (1:ℝ)) x+
        (C/freq^2)*radialPowerEnvelope (5/4) Rmean x+
        (C*freq^(-(N:ℝ)+Dq))*radialPowerEnvelope (5/4) Rcorr x := by
  obtain ⟨A,M,coeff,env⟩ := measured
  obtain ⟨C,six,cap,part,mean⟩ := coeff.measured
  refine ⟨coeff.radius_pos,coeff.diameter_le,C,cap,?_⟩
  intro x hx
  have cutEq : (Iio (2*r)).indicator (fun _ => (1:ℝ)) x = (Ico 0 (2*r)).indicator (fun _ => (1:ℝ)) x := by
    by_cases h : x < 2*r
    · rw [indicator_of_mem (show x ∈ Iio (2*r) from h),indicator_of_mem (show x ∈ Ico 0 (2*r) from ⟨hx.le,h⟩)]
    · rw [indicator_of_notMem (show x ∉ Iio (2*r) from h),indicator_of_notMem (fun he : x ∈ Ico 0 (2*r) => h he.2)]
  rw [env]
  change A*(Iio (2*r)).indicator (fun _ => (1:ℝ)) x+_+_ ≤ _
  rw [cutEq]
  have non : 0 ≤ (Ico 0 (2*r)).indicator (fun _ => (1:ℝ)) x := by
    by_cases h : x ∈ Ico 0 (2*r) <;> simp [h]
  exact add_le_add (add_le_add (mul_le_mul_of_nonneg_right part non)
    (mul_le_mul_of_nonneg_right mean (radialPowerEnvelope_pos _ _ _).le))
    (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right six (Real.rpow_nonneg hf _))
      (radialPowerEnvelope_pos _ _ _).le)

/-- Read the undoubled envelope of the given update on the original seed
clock. The two weight radii need only fit a quarter power of the prescribed
frequency, so the cutoff-dependent radius constant may vary with the layer. -/
theorem MeasuredOuterPacketRadialEnvelope.clock_charge
    {μ z shear cost r Rmean Rcorr loss : ℝ} {j q N : ℕ}
    {parent : ExactOuterLayer μ z j} {child : ExactOuterLayer μ z (j+1)}
    (step : ExactOuterLayerUpdate q shear cost parent child)
    (measured : MeasuredOuterPacketRadialEnvelope μ (outerFastScale z j) (outerLayerFrequency z j)
      r Rmean Rcorr loss N step.envelope)
    (hμ : 0 ≤ μ) (small : μ ≤ 1) (hm : 0 < Rmean) (hc : 0 < Rcorr) (cut : loss+4 ≤ (N:ℝ)) :
    let u := outerFastScale z j
    let quarter := Real.exp (u^(3/2:ℝ)/4)
    1 ≤ u → Rmean ≤ Rcorr → Rcorr ≤ quarter → Real.exp ((u^2)^(5/8:ℝ)) ≤ quarter →
    ∀ T : ℝ, 0 ≤ T →
      let ν := (volume : Measure ℝ).restrict (Ioi 0)
      eLpNorm step.envelope 1 ν+(ENNReal.ofReal T)^(3/4:ℝ)*eLpNorm step.envelope 4 ν ≤
        ENNReal.ofReal (outerRadialClockCharge (5*(2*(64*Real.exp 6+1)+3)) z T j) := by
  intro u quarter hu mean cap coefficient
  obtain ⟨hr,support,C,paid,physical⟩ := measured.on_positive_radii (Real.exp_nonneg _)
  exact (update_radial_moments_at_prescribed_frequency step hμ small (by positivity : 0 ≤ 2*(64*Real.exp 6+1))
    hr hm hc cut hu support (mean.trans cap) cap (paid.trans coefficient) physical).2.2

/-- The same doubled envelope controls the component-array norm, including
both time endpoints, and pays both half-line moments on any physical clock. -/
def ClosedPacketRadialEstimate {μ z : ℝ} {j : ℕ} (parent : ExactOuterLayer μ z j)
    (flow : Flow) (envelope : ℝ → ℝ) : Prop :=
  let b := (2:ℝ) • envelope
  let ν := (volume : Measure ℝ).restrict (Ioi 0)
  let K := 10*(2*(64*Real.exp 6+1)+3)
  (∀ t ∈ Icc (0:ℝ) parent.nextPacketStop, ∀ x,
    jacobianSize (fun y => flow.v t y-parent.flow.v t y) x+
      ‖fderiv ℝ (fun y => (flow.ρ t y)⁻¹-(parent.flow.ρ t y)⁻¹) x‖ ≤ b ‖x‖) ∧
  eLpNorm b 1 ν ≤ ENNReal.ofReal (outerLayerRadialCost K z j) ∧
  eLpNorm b 4 ν ≤ ENNReal.ofReal (outerLayerRadialCost K z j) ∧
  ∀ τ : ℝ, 0 ≤ τ → eLpNorm b 1 ν+(ENNReal.ofReal τ)^(3/4:ℝ)*eLpNorm b 4 ν ≤
    ENNReal.ofReal (outerRadialClockCharge K z τ j)

/-- Use Lu's closed physical readout on the correction and the comparison
of one packet, with the coefficient witnessed by its own finite sum. -/
theorem eventually_closed_radial_estimate_of_measured_envelope {D : ℝ} (hD : 0 < D) (Rexp : ℝ) :
    ∀ᶠ μ : ℝ in 𝓝[>] 0,
      let z := (μ^(-1/D))^(1/4:ℝ)
      ∀ {j q N k : ℕ} {shear cost r Rmean Rcorr Dq a err : ℝ}
        {parent : ExactOuterLayer μ z j} {child : ExactOuterLayer μ z (j+1)} {trial : SpaceTime → SoundState}
        (step : ExactOuterLayerUpdate q shear cost parent child)
        (corr : ClosedSeedNewtonSolution trial parent.nextPacketStop a Rcorr err k),
        let u := outerFastScale z j
        child.flow = corr.flow → 0 < Rmean → 0 < Rcorr → Dq+4 ≤ (N:ℝ) →
        Rmean ≤ Real.exp (Rexp*u) → Rcorr ≤ Real.exp (Rexp*u) →
        MeasuredOuterPacketRadialEnvelope μ u (outerLayerFrequency z j) r Rmean Rcorr Dq N step.envelope →
        ClosedPacketRadialEstimate parent child.flow step.envelope := by
  filter_upwards [eventually_closed_packet_radial_array_and_moments hD 1 Rexp] with μ read
  intro z j q N k shear cost r Rmean Rcorr Dq a err parent child trial step corr u same hm hc cut rm rc measured
  obtain ⟨hr,support,C,cap,physical⟩ := measured.on_positive_radii (Real.exp_nonneg _)
  exact read (N := N) (loss := Dq) (leading := 2*(64*Real.exp 6+1)) (coefficient := C)
    (Rpacket := r) step corr same (by positivity) hr hm hc cut support rm rc
    (by simpa only [one_mul] using cap) physical

end ChaplyginBlowup.Seed
