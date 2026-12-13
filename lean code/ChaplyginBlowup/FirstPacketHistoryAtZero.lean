import ChaplyginBlowup.PreparedPacketHistoryIncrementTensor
import ChaplyginBlowup.PreparedPacketHistoryCommonCost
import ChaplyginBlowup.ZeroWindowSobolevTraceFromTensors
import ChaplyginBlowup.ExactPacketWeightedHistory
import ChaplyginBlowup.FirstPacketInitialLinearDerivativeBound
import ChaplyginBlowup.FirstPacketInitialFrequencyPayment
import ChaplyginBlowup.OuterPacketHistoryFactor
import ChaplyginBlowup.DerivativeWeightMonotonicity

/-! On the first, singleton old window, the actual finite phase sum
supplies its own spatial trace. The selected Newton correction supplies
the other term of the same physical difference. -/

noncomputable section

open Set MeasureTheory EulerPacketMovingFrame
open scoped ContDiff ENNReal

namespace ChaplyginBlowup.Seed

open Acoustic Ray TimeSobolev Sobolev DerivativeWeight

def firstPacketHistoryCoefficient (q N : ℕ) : ℝ :=
  let M := (2:ℝ)^(q+1)*(2:ℝ)^q
  let F := Real.sqrt (2/(2*Real.pi)+2*(2*Real.pi))
  let shift := (q:ℝ)+(q.factorial:ℝ)^2+(q:ℝ)^16
  F+6+(2:ℝ)^15+shift*(21+(2:ℝ)^15)+(N:ℝ)+M*(2:ℝ)^q

set_option maxRecDepth 12000 in
set_option maxHeartbeats 24000000 in
/-- The first selected finite prefix and its exact correction provide the
velocity and sound-speed Sobolev differences at activation time zero. -/
theorem initial_history_of_first_packet_readouts
    {ι : Type*} {D : PhysicalGeometryData ι} {F F₁ Z₁ Z₂ : ℝ → ℝ}
    (geometry : PhysicalGeometryConclusion D F F₁ Z₁ Z₂)
    {z T Rmean Rcorr U loss : ℝ} {N q : ℕ} {hT : 0 < T}
    (hR : 1 ≤ Rcorr) (hU : 1 ≤ U) (hz : 16 ≤ z) (hα : 0 < D.amplitude)
    (hUnit : ‖D.r D.center D.t₀‖ = 1) (hRadius : D.δ ≤ 1)
    (hTheta : D.Θ ≤ 4*(z^4)^2) (hSigma : D.σ = Real.sqrt (((z^4)^2)⁻¹))
    (height : D.hchild = outerShearSize z 1) (hq : 1 ≤ q)
    (order : ((q:ℝ)+1)^16 ≤ Real.sqrt (Real.sqrt z))
    (hCutoff : loss+4 ≤ (N:ℝ))
    {X normal : SpaceTime → Space} {K : Set Space} {φ : SpaceTime → ℝ}
    {amp : Icc (0:ℝ) T → ℝ} {lead : SoundProfile}
    (φ₀ : Space →L[ℝ] ℝ) (hφ₀ : ‖φ₀‖ ≤ 1) (hφ : ∀ x, φ (0,x) = φ₀ x)
    (hAmp₀ : amp (leftEndpoint hT.le) = D.amplitude) (parent : Flow) :
    let old (w : SpaceTime) : SoundState := (parent.v w.1 w.2,(parent.ρ w.1 w.2)⁻¹)
    let f := outerLayerFrequency z 0
    ∀ (P : ClosedSoundProfilePrefix T (5/4) Rmean N N X normal K old φ amp lead),
      let Z (w : SpaceTime) := old w+∑ i ∈ Finset.Icc 1 N,
        (f⁻¹)^i • (P.mean i w+P.oscillation i (phaseGraph f φ w))
      ∀ child : ClosedSeedNewtonSolution Z T (5/4) Rcorr (f^(-(N:ℝ)+loss)) q,
      (1+P.A ≤ U ∧ P.r ≤ Real.exp U ∧
        ∀ i ≤ N, ∀ j, P.meanCap i j ≤ Real.exp U ∧ P.oscillationCap i j ≤ Real.exp U) → firstPacketHistoryCoefficient q N*U ≤ Real.log f/4 →
      ∃ (V : List Space → Trace 0 (HilbertSpatialL2 Space)) (C : List Space → Trace 0 (HilbertSpatialL2 ℝ)),
        (∀ n t, HasSpatialWeakDerivativesTo n (fun l => V l t)) ∧
        (∀ n t, HasSpatialWeakDerivativesTo n (fun l => C l t)) ∧
        (∀ t, (V [] t : Space → Space) =ᵐ[volume] fun x => child.flow.v t x-parent.v t x) ∧
        (∀ t, (C [] t : Space → ℝ) =ᵐ[volume] fun x => (child.flow.ρ t x)⁻¹-(parent.ρ t x)⁻¹) ∧
        ∀ m ≤ q, ‖spatialSobolevTraceSize V m+spatialSobolevTraceSize C m‖ ≤ f⁻¹ := by
  intro old f P Z child common hCost
  have hqOrd : (q:ℝ) ≤ Real.sqrt (Real.sqrt z) := calc
    _ ≤ (q:ℝ)+1 := le_add_of_nonneg_right zero_le_one
    _ ≤ ((q:ℝ)+1)^16 := by
      simpa only [pow_one] using pow_le_pow_right₀
        (le_add_of_nonneg_left (Nat.cast_nonneg (α := ℝ) q)) (by decide : (1:ℕ) ≤ 16)
    _ ≤ _ := order
  obtain ⟨hFreq,hOscPaid,hMeanPaid⟩ := physicalGeometry_first_history_phase_and_mean
    geometry hz hUnit hRadius hTheta hSigma height hqOrd hCost
  have hf₄ : 4 ≤ f := (by norm_num : (4:ℝ) ≤ 16).trans hFreq
  have hf : 1 ≤ f := (by norm_num : (1:ℝ) ≤ 4).trans hf₄
  have hfp : 0 < f := zero_lt_one.trans_le hf
  have hinv : 0 ≤ f⁻¹ := inv_nonneg.mpr hfp.le
  let t₀ := leftEndpoint hT.le
  have ht₀ : (t₀:ℝ) = 0 := rfl
  have hAmpEq : amp t₀ = D.amplitude := hAmp₀
  have hAmp : 0 < amp t₀ := hAmpEq.symm ▸ hα
  obtain ⟨hSmooth,hLinear⟩ := initial_linear_phase_graph_bound P.exponent_nonneg φ₀ hφ₀ hφ
  let B := (2:ℝ)^15*P.A
  let L := 1*((1:ℝ)*(4*(4*P.r))+2)*Real.exp B
  let C (m : ℕ) (radius H : ℝ) := Real.sqrt (2/(2*Real.pi)+2*(2*Real.pi))*
    (H*(4*P.r)*Real.exp B)*DerivativeWeight.weight m B radius
  let oscillatory (m : ℕ) (radius : ℝ) := ∑ i ∈ Finset.Icc 1 N,C m radius (P.oscillationCap i 0)
  let averaged (m : ℕ) (radius : ℝ) := ∑ i ∈ Finset.Icc 2 (N-1),C m radius (P.meanCap i 0)
  let cap (m : ℕ) (radius : ℝ) := f⁻¹*(D.amplitude*f^m*oscillatory m radius)+(f⁻¹)^2*averaged m radius
  let g (x : Space) := soundFibreEquiv (∑ i ∈ Finset.Icc 1 N, (f⁻¹)^i •
    (P.mean i (0,x)+P.oscillation i (phaseGraph f φ (0,x))))
  have hr := zero_le_one.trans P.radius_one_le
  have hB : 0 ≤ B := mul_nonneg (by norm_num) P.exponent_nonneg
  have hL : 0 ≤ L := by dsimp only [L]; positivity
  have hFactor (a : ℝ) (ha : 0 ≤ a) :
      0 ≤ Real.sqrt (2/(2*Real.pi)+2*(2*Real.pi))*(a*(4*P.r)*Real.exp B) :=
    mul_nonneg (Real.sqrt_nonneg _)
      (mul_nonneg (mul_nonneg ha (mul_nonneg (by norm_num) hr)) (Real.exp_pos _).le)
  have hC_nonneg (m : ℕ) {radius amplitude : ℝ}
      (hRadius₀ : 0 ≤ radius) (hAmplitude₀ : 0 ≤ amplitude) :
      0 ≤ C m radius amplitude :=
    mul_nonneg (hFactor amplitude hAmplitude₀) (by unfold DerivativeWeight.weight; positivity)
  have hCap_nonneg (m : ℕ) : 0 ≤ cap m L := by
    dsimp only [cap,oscillatory,averaged]
    exact add_nonneg (mul_nonneg hinv (mul_nonneg (mul_nonneg hα.le (pow_nonneg hfp.le _))
      (Finset.sum_nonneg fun i _ => hC_nonneg m hL (P.caps_nonneg i 0).2)))
      (mul_nonneg (sq_nonneg _) (Finset.sum_nonneg fun i _ => hC_nonneg m hL (P.caps_nonneg i 0).1))
  have hSlice (k : ℕ) : ContDiff ℝ ∞ g ∧ MemLp (iteratedFDeriv ℝ k g) 2 volume ∧
      lpNorm (iteratedFDeriv ℝ k g) 2 volume ≤ cap k L := by
    have h := P.historySlice_incrementTensor (D := 1) (G := 1)
      (by norm_num) zero_le_one zero_le_one hf t₀ hAmp k hSmooth
      (fun n hn x => by simpa only [ht₀,one_mul] using hLinear n hn x)
    simpa only [ht₀,g,phaseGraph,B,L,C,oscillatory,averaged,cap,hAmpEq] using h
  obtain ⟨A,hA,hRep,hNorm⟩ := exists_zeroWindow_spatialTrace_of_tensorBounds (hSlice 0).1
    (fun k => cap k L) (fun k => ⟨hCap_nonneg k,by
      rw [← ofReal_lpNorm (hSlice k).2.1]
      exact ENNReal.ofReal_le_ofReal (hSlice k).2.2⟩)
  let r := max 1 L
  have hC_mono {k m : ℕ} (hkm : k ≤ m) {a : ℝ} (ha : 0 ≤ a) : C k L a ≤ C m r a := by
    exact mul_le_mul_of_nonneg_left
      ((weight_le_of_parameters le_rfl hL (le_max_right 1 L) k).trans
        (weight_mono_order hB (le_max_left 1 L) hkm)) (hFactor a ha)
  have hCap_mono (k : ℕ) (hk : k ≤ q) : cap k L ≤ cap q r := by
    have o : oscillatory k L ≤ oscillatory q r := Finset.sum_le_sum
      (fun i _ => hC_mono hk (P.caps_nonneg i 0).2)
    have m : averaged k L ≤ averaged q r := Finset.sum_le_sum
      (fun i _ => hC_mono hk (P.caps_nonneg i 0).1)
    have ho : 0 ≤ oscillatory k L := Finset.sum_nonneg
      (fun i _ => hC_nonneg k hL (P.caps_nonneg i 0).2)
    exact add_le_add (mul_le_mul_of_nonneg_left
      (mul_le_mul (mul_le_mul_of_nonneg_left (pow_le_pow_right₀ hf hk) hα.le) o ho
        (mul_nonneg hα.le (pow_nonneg hfp.le _))) hinv)
      (mul_le_mul_of_nonneg_left m (sq_nonneg _))
  let M := (2:ℝ)^(q+1)*(2:ℝ)^q
  let W := (2:ℝ)^(2*q)*(2:ℝ)^(4*(q+1)^3)
  let leading := (2:ℝ)^q*(f⁻¹*(D.amplitude*f^q*oscillatory q r))
  let mean := (2:ℝ)^q*((f⁻¹)^2*averaged q r)
  have hBound : ‖spatialSobolevTraceSize A q‖ ≤ leading+mean := by
    simpa only [cap,leading,mean,mul_add] using (hNorm q (cap q r) hCap_mono)
  have hOne := Real.one_le_exp (zero_le_one.trans hU)
  have hProfile := P.historyCosts_le_exp_of_commonCost hU le_rfl common zero_le_one hOne hOne q
  have hLead : M*leading ≤ f^(-2:ℝ) := calc
    _ = (M*(2:ℝ)^q*oscillatory q r)*(D.amplitude*f^q)*f⁻¹ := by dsimp only [leading]; ring
    _ ≤ Real.exp (firstPacketHistoryCoefficient q N*U)*(D.amplitude*f^q)*f⁻¹ :=
      mul_le_mul_of_nonneg_right
        (mul_le_mul_of_nonneg_right hProfile.1 (mul_nonneg hα.le (pow_nonneg hfp.le _))) hinv
    _ ≤ Real.exp (firstPacketHistoryCoefficient q N*U)*(D.amplitude*f^q) :=
      mul_le_of_le_one_right (by positivity) (inv_le_one_of_one_le₀ hf)
    _ ≤ _ := by simpa only [mul_assoc] using hOscPaid
  have hMean : M*mean ≤ f^(-7/4:ℝ) := calc
    _ = (M*(2:ℝ)^q*averaged q r)*(f^2)⁻¹ := by dsimp only [mean]; rw [inv_pow]; ring
    _ ≤ Real.exp (firstPacketHistoryCoefficient q N*U)*(f^2)⁻¹ :=
      mul_le_mul_of_nonneg_right hProfile.2 (inv_nonneg.mpr (sq_nonneg _))
    _ ≤ _ := hMeanPaid
  have hWeight := outer_packet_history_factor_of_scheduled_order (z := z) 0 q hq order
  have hError : M*(W*(f^(-(N:ℝ)+loss)/angularFourierFactor)) ≤ f^(-3:ℝ) := calc
    _ = (M*W/angularFourierFactor)*f^(-(N:ℝ)+loss) := by ring
    _ ≤ f*f^(-4:ℝ) := mul_le_mul hWeight
      (Real.rpow_le_rpow_of_exponent_le hf (by linarith only [hCutoff]))
      (Real.rpow_nonneg hfp.le _) hfp.le
    _ = f^(1:ℝ)*f^(-4:ℝ) := congrArg (· * f^(-4:ℝ)) (Real.rpow_one f).symm
    _ = f^(-3:ℝ) := by rw [← Real.rpow_add hfp]; norm_num
  have actual (t : Icc (0:ℝ) 0) : (A [] t : Space → AcousticFibre) =ᵐ[volume] fun x =>
      soundFibreEquiv (Z (t,x))-soundFibreEquiv (parent.v t x,(parent.ρ t x)⁻¹) := by
    apply (hRep t).mono
    intro x hx
    have ht : (t:ℝ) = 0 := le_antisymm t.2.2 t.2.1
    rw [hx,ht]
    simp only [Z,old,g,map_add,add_sub_cancel_left]
  exact child.history_of_actual_approximation (S := 0) parent le_rfl hT.le
    (by norm_num) (by norm_num) hR hf₄ A hA actual hBound hLead hMean hError

end ChaplyginBlowup.Seed
