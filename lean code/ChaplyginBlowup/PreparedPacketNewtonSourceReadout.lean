import ChaplyginBlowup.PreparedPacketClosedPhaseBackground
import ChaplyginBlowup.ScaledSoundPhysicalNewtonResidual
import ChaplyginBlowup.ScaledSoundSourceNewtonReadout
import ChaplyginBlowup.OuterSeedCarlemanFromSeparatedOrders

/-! Identify the Newton source of a general packet from the same closed
phase sum. The weighted traces may include a noncompact angular mean. -/

noncomputable section

open Set MeasureTheory
open scoped ContDiff ENNReal

namespace ChaplyginBlowup.Acoustic

open Sobolev TimeSobolev Newton

set_option synthInstance.maxHeartbeats 600000 in
set_option maxRecDepth 6500 in
set_option maxHeartbeats 16000000 in
/-- The normalized physical remainder represents the actual Newton source
at every graph order, including both time faces of the original slab. -/
theorem preparedPacket_newtonSourceReadout_eq_of_closed_residual
    {T freq a R : ℝ} (hT : 0 < T) (hf : 0 < freq) (ha : 0 ≤ a) (hR : 0 < R)
    (b : ℕ) (hb : 3 ≤ b) (N n : ℕ) (base : ScaledSoundCorrectionSpace hT.le hf b)
    (source : ScaledSoundSourceSpace hT.le hf (b+n))
    (v : SpaceTime → Space) (c : SpaceTime → ℝ) (E : SpaceTime → SoundState) :
    let I := Icc (0:ℝ) T
    let S := I ×ˢ (univ : Set Space)
    let A := weightedSoundRestLinear hT.le hf b a hR
    let B := weightedSoundBilinear hT.le hf ha hR b (by omega)
    ContDiff ℝ 2 v → ContDiff ℝ 2 c →
    (∀ t : I, ContDiff ℝ ∞ (fun x => v (t,x)) ∧ ContDiff ℝ ∞ (fun x => c (t,x))) →
    (∀ t : I, (scaledSlabSobolevBaseTrace (E := AcousticFibre) hT.le hf 2 b base t :
      Space → AcousticFibre) =ᵐ[volume] fun x => conjugatingWeight a R x • soundPerturbation v c (t,x)) →
    EqOn (soundResidual v c) (fun z => (freq⁻¹)^N • E z) S →
    (∀ t : I, (scaledSlabSobolevBaseTrace (E := AcousticFibre) hT.le hf 1 (b+n) source t :
      Space → AcousticFibre) =ᵐ[volume] fun x => conjugatingWeight a R x • soundFibreEquiv (E (t,x))) →
    (freq⁻¹)^N • scaledSoundSourceNewtonReadout hT.le hf (b+n) source =
      angularFourierFactor • (A base+B base base) := by
  intro I S A B hv hc hSlice hBase hResidual hSource
  have hPhysical := scaledSoundPhysicalNewtonResidual_ae hT hf ha hR b hb base v c hv hc
    (fun t => (hSlice t).1) (fun t => (hSlice t).2) hBase
  let Z := scaledSlabSobolevBaseTrace (E := AcousticFibre) hT.le hf 1 (b+n) source
  let r := (freq⁻¹)^N
  have hEq : r • Z = A base+B base base := by
    apply ContinuousMap.ext
    intro t
    change r • Z t = _
    apply Lp.ext
    filter_upwards [Lp.coeFn_smul r (Z t),hSource t,hPhysical t] with x hs hx hpx
    have hPoint : soundResidual v c (t,x) = r • E (t,x) :=
      hResidual (show (↑t,x) ∈ S from ⟨t.property,mem_univ x⟩)
    calc
      (((r • Z t : EnergySpace) : Space → AcousticFibre) x) =
          r • (conjugatingWeight a R x • soundFibreEquiv (E (t,x))) :=
        hs.trans (congrArg (r • ·) hx)
      _ = conjugatingWeight a R x • soundFibreEquiv (r • E (t,x)) := by
        rw [soundFibreEquiv.map_smul,smul_comm r]
      _ = _ := by rw [← hPoint]; exact hpx.symm
  change r • (angularFourierFactor • Z) = _
  exact (smul_comm _ _ _).trans (congrArg (angularFourierFactor • ·) hEq)

set_option synthInstance.maxHeartbeats 650000 in
set_option maxRecDepth 7500 in
set_option maxHeartbeats 28000000 in
/-- Use the weighted state and normalized residual arrays of the same
finite phase sum as both Newton inputs. Compatibility follows from their
zeroth traces on the original closed slab. -/
theorem preparedPacket_newtonInputs_of_closed_phase_sum
    {T freq a R G p Tparent X Ader : ℝ} (hT : 0 < T) (hf : 1 ≤ freq)
    (ha : 0 ≤ a) (ha' : a ≤ (3:ℝ)/2) (hR : 1 ≤ R) (hParent : T ≤ Tparent)
    (hX : 0 ≤ X) (hG : 1 ≤ G) (hLog : Real.log freq ≤ G) (hAder : Ader ≤ G)
    (b k N : ℕ) (hb : 3 ≤ b) (hGate : X^k ≤ freq)
    {u : Flow} (sol : SolvesOn u Tparent) (φ : SpaceTime → ℝ) (V : ℕ → SoundProfile) :
    let hp := zero_lt_one.trans_le hf
    let I := Icc (0:ℝ) T
    let S := I ×ˢ (univ : Set Space)
    let O := Ioo (0:ℝ) T ×ˢ (univ : Set Space)
    let Ω := S ×ˢ (univ : Set ℝ)
    let W (z : SpaceTime) : SoundState := (u.v z.1 z.2,(u.ρ z.1 z.2)⁻¹)
    let U (z : SpaceTime) := W z+∑ j ∈ Finset.Icc 1 N, (freq⁻¹)^j • V j (phaseGraph freq φ z)
    let E (z : SpaceTime) := normalizedProfileRemainderWithin S N freq⁻¹ W φ V (phaseGraph freq φ z)
    let P (n : ℕ) := lowerScaledSlabSobolevGraph (E := AcousticFibre) hT.le hp 2 (Nat.le_add_right b n)
    let Q (n : ℕ) := scaledSoundSourceNewtonReadout hT.le hp (b+n)
    let A := weightedSoundRestLinear hT.le hp b a (zero_lt_one.trans_le hR)
    let B := weightedSoundBilinear hT.le hp ha (zero_lt_one.trans_le hR) b (by omega)
    ContDiffOn ℝ ∞ W S → ContDiffOn ℝ ∞ φ S →
    (∀ j ∈ Finset.Icc 1 N, ContDiffOn ℝ ∞ (V j) Ω ∧
      ∀ z ∈ S, Function.Periodic (fun θ => V j (z,θ)) p) →
    (∀ l < N, EqOn (soundProfileCoefficient N l W φ V) 0 (O ×ˢ (univ : Set ℝ))) →
    ∀ (states : ∀ n, ScaledSoundCorrectionSpace hT.le hp (b+n))
      (sources : ∀ n, ScaledSoundSourceSpace hT.le hp (b+n)),
    (∀ n (t : I), (scaledSlabSobolevBaseTrace (E := AcousticFibre) hT.le hp 2 (b+n) (states n) t :
      Space → AcousticFibre) =ᵐ[volume] fun x =>
        conjugatingWeight a R x • (soundFibreEquiv (U (t,x))-soundRest)) →
    (∀ n (t : I), (scaledSlabSobolevBaseTrace (E := AcousticFibre) hT.le hp 1 (b+n) (sources n) t :
      Space → AcousticFibre) =ᵐ[volume] fun x => conjugatingWeight a R x • soundFibreEquiv (E (t,x))) →
    (∀ n, ‖states n‖+‖sources n‖ ≤ X^(k*(n+1))*(n.factorial:ℝ)^2*Real.exp (Ader*(n:ℝ)^16)) →
    let base := states 0
    let F := angularFourierFactor • (A base+B base base)
    (∀ n, P n (states n) = base ∧ (freq⁻¹)^N • Q n (sources n) = F) ∧
    ‖base‖ ≤ Real.exp G ∧
    carlemanOrderNorm G freq P base ≠ ⊤ ∧
    carlemanOrderNorm G freq P base+ENNReal.ofReal (freq^N)*carlemanOrderNorm G freq Q F ≤
      ENNReal.ofReal (Real.exp (2*G)) := by
  intro hp I S O Ω W U E P Q A B hW hφ hV hCancel states sources hState hSource hBudget base F
  have hLower (n : ℕ) : P n (states n) = base := by
    apply scaledSlabSobolevBaseTrace_injective hT hp 2 b
    rw [show scaledSlabSobolevBaseTrace (E := AcousticFibre) hT.le hp 2 b (P n (states n)) =
      scaledSlabSobolevBaseTrace (E := AcousticFibre) hT.le hp 2 (b+n) (states n) from
        scaledSlabSobolevBaseTrace_lower hT.le hp 2 (Nat.le_add_right b n) (states n)]
    exact ContinuousMap.ext fun t => Lp.ext ((hState n t).trans (hState 0 t).symm)
  have hSameSource (n : ℕ) : Q n (sources n) = Q 0 (sources 0) := by
    change angularFourierFactor • scaledSlabSobolevBaseTrace (E := AcousticFibre)
      hT.le hp 1 (b+n) (sources n) = angularFourierFactor • scaledSlabSobolevBaseTrace
        (E := AcousticFibre) hT.le hp 1 b (sources 0)
    apply congrArg (angularFourierFactor • ·)
    exact ContinuousMap.ext fun t => Lp.ext ((hSource n t).trans (hSource 0 t).symm)
  let F₀ := (freq⁻¹)^N • Q 0 (sources 0)
  have hSourceNorm (n : ℕ) : (freq⁻¹)^N • Q n (sources n) = F₀ :=
    congrArg ((freq⁻¹)^N • ·) (hSameSource n)
  have hPre := carleman_budget_of_normalized_orders P Q base F₀ hX hf hG hLog hAder k N hGate
    states sources hLower hSourceNorm hBudget
  have hFinite : carlemanOrderNorm G freq P base ≠ ⊤ :=
    ne_top_of_le_ne_top ENNReal.ofReal_ne_top (le_self_add.trans hPre)
  obtain ⟨v,c,hv,hc,_,hSlice,hRep,_,_,_,hResidual⟩ :=
    exists_preparedPacket_closed_background_of_phase_sum hT hp ha ha' hR hParent b N base
      sol φ V hW hφ hV hCancel hFinite (hState 0)
  have hEq n : (freq⁻¹)^N • Q n (sources n) = F :=
    preparedPacket_newtonSourceReadout_eq_of_closed_residual hT hp ha
      (zero_lt_one.trans_le hR) b hb N n base (sources n) v c E hv hc hSlice hRep hResidual (hSource n)
  have hNorm : ‖base‖ ≤ Real.exp G := by
    have hZero : ‖base‖ ≤ X^k := by
      have h := (le_add_of_nonneg_right (norm_nonneg (sources 0))).trans (hBudget 0)
      simpa only [base,Nat.zero_add,mul_one,Nat.factorial_zero,Nat.cast_one,one_pow,
        Nat.cast_zero,zero_pow (by decide : (16:ℕ) ≠ 0),mul_zero,Real.exp_zero] using h
    exact hZero.trans (hGate.trans ((Real.log_le_iff_le_exp hp).mp hLog))
  have hTarget : F₀ = F := hEq 0
  rw [hTarget] at hPre
  exact ⟨fun n => ⟨hLower n,hEq n⟩,hNorm,hFinite,hPre⟩

end ChaplyginBlowup.Acoustic
