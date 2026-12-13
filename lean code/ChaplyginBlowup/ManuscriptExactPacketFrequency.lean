import ChaplyginBlowup.ManuscriptNewtonExactChaplyginCorrection
import ChaplyginBlowup.ManuscriptPacketOrderSchedule
import ChaplyginBlowup.ManuscriptExactCorrectionTrialRadius

/-! The exact correction uses the manuscript order of parameters, with
the fixed retained-order loss and trial exponent paid before the cutoff. -/

noncomputable section

open Set MeasureTheory
open scoped ContDiff ENNReal

namespace ChaplyginBlowup.Acoustic

open TimeSobolev Sobolev Newton

set_option backward.isDefEq.respectTransparency false in
set_option synthInstance.maxHeartbeats 550000 in
set_option maxRecDepth 6500 in
set_option maxHeartbeats 17000000 in
/-- The physical estimate shared by the uniform and fixed-order forms. -/
abbrev ManuscriptExactPacketFrequencyEstimate {d D ν Cinv κ₀ Qmax : ℝ}
    (q bLin b : ℕ) (hb : bLin+10 ≤ b)
    (dLow Bbase Bphys γ ε C Cq Dq : ℝ) (Nmin : ℕ) : Prop :=
  ∀ {T a R freq : ℝ} (hT : 0 < T) (hf₂ : 2 ≤ freq),
  let G := 1+Real.log freq
  let hf : 1 ≤ freq := one_le_two.trans hf₂
  (ha : 0 ≤ a) → a ≤ (3:ℝ)/2 → (hR : 1 ≤ R) → T ≤ R →
  ∀ N : ℕ, Nmin ≤ N →
  let p := zero_lt_one.trans_le hf
  let E := ScaledSoundCorrectionSpace hT.le p b
  let F := Trace T EnergySpace
  let P (m : ℕ) : ScaledSoundCorrectionSpace hT.le p (b+m) →L[ℝ] E :=
    lowerScaledSlabSobolevGraph (E := AcousticFibre) hT.le p 2 (Nat.le_add_right b m)
  let Q (m : ℕ) : ScaledSoundSourceSpace hT.le p (b+m) →L[ℝ] F :=
    scaledSoundSourceNewtonReadout hT.le p (b+m)
  let W := scaledSlabSobolevBaseTrace (E := AcousticFibre) hT.le p 2 b
  let A := weightedSoundRestLinear hT.le p b a (zero_lt_one.trans_le hR)
  let B := weightedSoundBilinear hT.le p ha (zero_lt_one.trans_le hR) b (by omega)
  let AL : E →L[ℝ] F := angularFourierFactor • A
  let BB : E →L[ℝ] E →L[ℝ] F := angularFourierFactor • B
  ∀ (base : E) (u₀ : Icc (0:ℝ) T → Space → AcousticFibre),
  (∀ t, Continuous (u₀ t)) →
  (∀ t, (W base t : Space → AcousticFibre) =ᵐ[volume] fun x => conjugatingWeight a R x • u₀ t x) →
  W base = soundTraceReflection T (W base) →
  carlemanOrderNorm G freq P base+ENNReal.ofReal (freq^N)*
    carlemanOrderNorm G freq Q (AL base+BB base base) ≤ ENNReal.ofReal (Real.exp (Bbase*G)) →
  ManuscriptNewtonTrialNeighborhood hT.le p d D ν Cinv κ₀ Qmax ε C dLow Bphys G a R γ bLin b base →
  ∃ (z : E) (u : Icc (0:ℝ) T → Space → AcousticFibre)
    (U : Fin 3 → List Space → Trace T EnergySpace) (ζ : Fin 3 → ℝ → Space → AcousticFibre),
    let flow : Flow := ⟨fun t x => (u (projIcc 0 T hT.le t) x).snd,
      fun t x => ((u (projIcc 0 T hT.le t) x).fst+1)⁻¹⟩
    let bound := freq^(-(N:ℝ)+Dq)
    SolvesOn flow T ∧
    (∀ x, flow.ρ 0 x = ((u₀ (leftEndpoint hT.le) x).fst+1)⁻¹) ∧
    (∀ (t : Icc (0:ℝ) T) x, flow.ρ t (-x) = flow.ρ t x ∧ flow.v t (-x) = -flow.v t x) ∧
    (∀ (t : Icc (0:ℝ) T) x, d ≤ (u t x).fst+1 ∧ (u t x).fst+1 ≤ D ∧
      ‖(u t x).snd‖ ≤ ν*((u t x).fst+1)) ∧
    6 ≤ N ∧ Dq+(q:ℝ)+20 ≤ N ∧ 2*Cq+4 ≤ (N:ℝ) ∧ (Cq+γ)*G ≤ (N:ℝ)*Real.log freq ∧
    carlemanOrderNorm ((3/2:ℝ)*G) freq P z ≤
      ENNReal.ofReal (Real.exp (-((N:ℝ)*Real.log freq)+Cq*G)) ∧
    carlemanOrderNorm ((3/2:ℝ)*G) freq P z ≤ ENNReal.ofReal bound ∧
    scaledSoundCorrectionConstraint hT.le p b z = 0 ∧
    (∀ t, (W (base+z) t : Space → AcousticFibre) =ᵐ[volume] fun x => conjugatingWeight a R x • u t x) ∧
    ContDiffOn ℝ ∞ (fun y : SpaceTime => u (projIcc 0 T hT.le y.1) y.2)
      (Icc 0 T ×ˢ (univ : Set Space)) ∧
    (∀ (i : Fin 2) t x, HasDerivAt (fun s => ζ i.castSucc s x) (ζ i.succ t x) t) ∧
    (∀ (t : Icc (0:ℝ) T) x, ζ 0 t x = u t x-u₀ t x) ∧
    (∀ i (t : Icc (0:ℝ) T), (U i [] t : Space → AcousticFibre) =ᵐ[volume]
      fun x => conjugatingWeight a R x • ζ i t x) ∧
    (∀ i k t, HasSpatialWeakDerivativesTo k (fun w => U i w t)) ∧
    (∀ i, angularFourierFactor*‖spatialSobolevTraceSize (U i) q‖ ≤ bound) ∧
    ∀ i (l : List (Fin 3)), l.length ≤ q → ∀ (t : Icc (0:ℝ) T) x,
      conjugatingWeight a R x*‖orderedDerivative (l.map axis) (ζ i t) x‖ ≤ bound

set_option backward.isDefEq.respectTransparency false in
set_option synthInstance.maxHeartbeats 550000 in
set_option maxRecDepth 6500 in
set_option maxHeartbeats 17000000 in
/-- The radial allowance and low inverse constant depend only on the fixed
low data. The retained orders and high Newton budgets are chosen afterward. -/
theorem exists_manuscriptExactChaplyginCorrection_at_packet_frequency_uniformLowConstants
    {ι : Type*} [Fintype ι] [DecidableEq ι] (basis : OrthonormalBasis ι ℝ AcousticFibre)
    {d D ν Cinv κ₀ Qmax : ℝ} (hd : 0 < d) (hD : d ≤ D) (hν : 0 ≤ ν) (hSub : ν < 1)
    (hInv : 0 < Cinv) (hκ₀ : 0 < κ₀) (hQmax : 0 ≤ Qmax)
    (bLin : ℕ) (hbLin : 5 ≤ bLin) (dLow : ℝ) (hdLow : 1 ≤ dLow) :
    ∃ ε C : ℝ, 0 < ε ∧ 0 < C ∧
    ∀ (q b : ℕ) (hb : bLin+10 ≤ b) (hq : q+4 ≤ b) {Bbase Bphys γ : ℝ}, 0 ≤ Bbase → 0 ≤ γ →
      ∃ (Cq Dq : ℝ) (Nmin : ℕ), 0 < Cq ∧
      Dq = (1+(Real.log 2)⁻¹)*(Cq+γ) ∧ max 6 (max ⌈Dq⌉₊ (⌈Dq⌉₊+q+20)) ≤ Nmin ∧
      ManuscriptExactPacketFrequencyEstimate (d := d) (D := D) (ν := ν) (Cinv := Cinv) (κ₀ := κ₀) (Qmax := Qmax)
        q bLin b hb dLow Bbase Bphys γ ε C Cq Dq Nmin := by
  obtain ⟨ε,C,hε,hC,pick⟩ :=
    exists_manuscriptExactChaplyginCorrection_of_finite_profile_uniformLowConstants basis hd hD hν hSub hInv hκ₀ hQmax
      bLin hbLin dLow hdLow
  refine ⟨ε,C,hε,hC,?_⟩
  intro q b hb hq Bbase Bphys γ hBbase hγ
  obtain ⟨Cq,hCq,solve⟩ := pick q b hb hq (Bphys := Bphys) hBbase hγ
  let Dq := (1+(Real.log 2)⁻¹)*(Cq+γ)
  let Nmin := max 6 (max ⌈Dq⌉₊ (⌈Dq⌉₊+q+20))
  have hCqG : 0 ≤ Cq+γ := add_nonneg hCq.le hγ
  have schedule := (manuscriptPacket_cutoff_pays_exactCorrection hCqG q 0 bLin).2.2.2.2
  refine ⟨Cq,Dq,Nmin,hCq,rfl,le_rfl,?_⟩
  unfold ManuscriptExactPacketFrequencyEstimate
  intro T a R freq hT hf₂ G hf ha ha' hR hTR N hCut p E F P Q W A B AL BB base u₀ hu₀ hRep hReflection hBase hTrial
  obtain ⟨hSix,hGap,hPayment⟩ := schedule N hCut
  obtain ⟨hConverge,hLoss⟩ := hPayment freq hf₂
  have hInvLog : 1 ≤ (Real.log 2)⁻¹ := by
    rw [inv_eq_one_div,le_div_iff₀ (Real.log_pos (by norm_num : (1:ℝ)<2)),one_mul]
    linarith only [Real.log_le_sub_one_of_pos (by norm_num : (0:ℝ)<2)]
  have hDqSize : 2*Cq ≤ Dq := calc
    _ ≤ 2*(Cq+γ) := mul_le_mul_of_nonneg_left (le_add_of_nonneg_right hγ) zero_le_two
    _ ≤ _ := mul_le_mul_of_nonneg_right (by linarith only [hInvLog]) hCqG
  have hHistory : 2*Cq+4 ≤ (N:ℝ) := by
    linarith only [hDqSize,hGap,Nat.cast_nonneg (α := ℝ) q]
  have hG : 1 ≤ G := le_add_of_nonneg_right (Real.log_nonneg hf)
  have hLog : Real.log freq ≤ G := le_add_of_nonneg_left zero_le_one
  have hRun := (manuscriptExactCorrection_rate_le_trialRadius (zero_le_one.trans hG) hγ N hConverge).1
  have hLossExp : Cq*G ≤ (Cq+γ)*G :=
    mul_le_mul_of_nonneg_right (le_add_of_nonneg_right hγ) (zero_le_one.trans hG)
  have hSmall : Real.exp (-((N:ℝ)*Real.log freq)+Cq*G) ≤ freq^(-(N:ℝ)+Dq) :=
    (Real.exp_le_exp.mpr (add_le_add le_rfl hLossExp)).trans hLoss
  have hExact := @solve T a R G freq hT hf hG hLog ha ha' hR hTR N hRun
    base u₀ hu₀ hRep hReflection hBase hTrial
  obtain ⟨z,u,U,ζ,hSol,hInitial,hParity,hRange,hNorm,hConstraint,hActual,hSmooth,hTime,hDifference,hJet,hWeak,hSob,hPoint⟩ :=
    hExact
  exact ⟨z,u,U,ζ,hSol,hInitial,hParity,hRange,hSix,hGap,hHistory,hConverge,hNorm,
    hNorm.trans (ENNReal.ofReal_le_ofReal hSmall),hConstraint,hActual,hSmooth,
    hTime,hDifference,hJet,hWeak,fun i => (hSob i).trans hSmall,fun i l hl t x => (hPoint i l hl t x).trans hSmall⟩

set_option backward.isDefEq.respectTransparency false in
set_option synthInstance.maxHeartbeats 550000 in
set_option maxRecDepth 6500 in
set_option maxHeartbeats 17000000 in
theorem exists_manuscriptExactChaplyginCorrection_at_packet_frequency
    {ι : Type*} [Fintype ι] [DecidableEq ι] (basis : OrthonormalBasis ι ℝ AcousticFibre)
    {d D ν Cinv κ₀ Qmax : ℝ} (hd : 0 < d) (hD : d ≤ D) (hν : 0 ≤ ν) (hSub : ν < 1)
    (hInv : 0 < Cinv) (hκ₀ : 0 < κ₀) (hQmax : 0 ≤ Qmax)
    (q bLin b : ℕ) (hbLin : 5 ≤ bLin) (hb : bLin+10 ≤ b) (hq : q+4 ≤ b)
    (dLow : ℝ) (hdLow : 1 ≤ dLow) {Bbase Bphys γ : ℝ} (hBbase : 0 ≤ Bbase) (hγ : 0 ≤ γ) :
    ∃ (ε C Cq Dq : ℝ) (Nmin : ℕ), 0 < ε ∧ 0 < C ∧ 0 < Cq ∧
      Dq = (1+(Real.log 2)⁻¹)*(Cq+γ) ∧ max 6 (max ⌈Dq⌉₊ (⌈Dq⌉₊+q+20)) ≤ Nmin ∧
      ManuscriptExactPacketFrequencyEstimate (d := d) (D := D) (ν := ν) (Cinv := Cinv) (κ₀ := κ₀) (Qmax := Qmax)
        q bLin b hb dLow Bbase Bphys γ ε C Cq Dq Nmin := by
  obtain ⟨ε,C,hε,hC,pick⟩ :=
    exists_manuscriptExactChaplyginCorrection_at_packet_frequency_uniformLowConstants basis hd hD hν hSub hInv hκ₀ hQmax
      bLin hbLin dLow hdLow
  obtain ⟨Cq,Dq,Nmin,hCq,hDq,hCut,step⟩ := pick q b hb hq (Bphys := Bphys) hBbase hγ
  exact ⟨ε,C,Cq,Dq,Nmin,hε,hC,hCq,hDq,hCut,step⟩

end ChaplyginBlowup.Acoustic
