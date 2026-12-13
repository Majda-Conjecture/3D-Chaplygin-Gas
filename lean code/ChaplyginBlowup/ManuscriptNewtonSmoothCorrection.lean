import ChaplyginBlowup.ManuscriptNewtonFirstRadiusFromNeighborhood
import ChaplyginBlowup.NewtonFiniteProfileResidualBudget
import ChaplyginBlowup.ScaledSoundNewtonSmoothLimit

/-! The Newton part of Lemma 5.5 uses the finite-profile data and the
original low-order neighborhood throughout the iteration. -/

noncomputable section

open Set MeasureTheory
open scoped ContDiff ENNReal
namespace ChaplyginBlowup.Acoustic
open TimeSobolev Sobolev Newton

set_option synthInstance.maxHeartbeats 600000 in
set_option maxRecDepth 7500 in
set_option maxHeartbeats 45000000 in
/-- The physical estimate shared by the uniform and fixed-order forms. -/
abbrev ManuscriptNewtonSmoothCorrectionEstimate {d D ν Cinv κ₀ Qmax : ℝ}
    (bLin b : ℕ) (hb : bLin+10 ≤ b)
    (dLow Bbase Bphys γ ε C CN : ℝ) : Prop :=
  ∀ {T a R G freq : ℝ} (hT : 0 < T) (hf : 1 ≤ freq),
  1 ≤ G → Real.log freq ≤ G →
  (ha : 0 ≤ a) → a ≤ (3:ℝ)/2 → (hR : 1 ≤ R) → T ≤ R →
  ∀ N : ℕ, CN*G ≤ (N:ℝ)*Real.log freq →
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
  ∀ base : E,
  W base = soundTraceReflection T (W base) →
  carlemanOrderNorm G freq P base+ENNReal.ofReal (freq^N)*
    carlemanOrderNorm G freq Q (AL base+BB base base) ≤ ENNReal.ofReal (Real.exp (Bbase*G)) →
  ManuscriptNewtonTrialNeighborhood hT.le p d D ν Cinv κ₀ Qmax ε C dLow Bphys G a R γ bLin b base →
  ∃ (z : E) (u : Icc (0:ℝ) T → Space → AcousticFibre),
    carlemanOrderNorm ((3/2:ℝ)*G) freq P z ≤
      ENNReal.ofReal (Real.exp (-((N:ℝ)*Real.log freq)+CN*G)) ∧
    scaledSoundCorrectionConstraint hT.le p b z = 0 ∧
    (∀ t, (W (base+z) t : Space → AcousticFibre) =ᵐ[volume] fun x => conjugatingWeight a R x • u t x) ∧
    ContDiffOn ℝ ∞ (fun y : SpaceTime => u (projIcc 0 T hT.le y.1) y.2)
      (Icc 0 T ×ˢ (univ : Set Space)) ∧
    ∀ (t : Icc (0:ℝ) T) (x : Space),
      HasDerivWithinAt (fun s => u (projIcc 0 T hT.le s) x)
        (∑ i : Fin 3, soundPrincipal (axis i) (soundRest+u t x) (directional (axis i) (u t) x))
        (Icc 0 T) (t:ℝ)

set_option synthInstance.maxHeartbeats 600000 in
set_option maxRecDepth 7500 in
set_option maxHeartbeats 45000000 in
/-- The radial allowance and low inverse constant depend only on the fixed
low data. The retained orders and high Newton budgets are chosen afterward. -/
theorem exists_manuscriptSmoothSoundCorrection_of_finite_profile_uniformLowConstants
    {ι : Type*} [Fintype ι] [DecidableEq ι] (basis : OrthonormalBasis ι ℝ AcousticFibre)
    {d D ν Cinv κ₀ Qmax : ℝ} (hd : 0 < d) (hD : d ≤ D) (hν : 0 ≤ ν) (hSub : ν < 1)
    (hInv : 0 < Cinv) (hκ₀ : 0 < κ₀) (hQmax : 0 ≤ Qmax)
    (bLin : ℕ) (hbLin : 5 ≤ bLin) (dLow : ℝ) (hdLow : 1 ≤ dLow) :
    ∃ ε C : ℝ, 0 < ε ∧ 0 < C ∧
    ∀ (b : ℕ) (hb : bLin+10 ≤ b) {Bbase Bphys γ : ℝ}, 0 ≤ Bbase → 0 ≤ γ →
      ∃ CN : ℝ, 0 < CN ∧
      ManuscriptNewtonSmoothCorrectionEstimate (d := d) (D := D) (ν := ν) (Cinv := Cinv) (κ₀ := κ₀) (Qmax := Qmax)
        bLin b hb dLow Bbase Bphys γ ε C CN := by
  obtain ⟨ε,C,hε,hC,pick⟩ :=
    exists_manuscriptNewtonFirstRadius_of_trial_neighborhood_uniformLowConstants basis hd hD hν hSub hInv hκ₀ hQmax
      bLin hbLin dLow hdLow
  refine ⟨ε,C,hε,hC,?_⟩
  intro b hb Bbase Bphys γ hBbase hγ
  obtain ⟨Kstep,hK,hFirst⟩ := pick b hb (Bphys := Bphys) hBbase hγ
  have hb₅ : 5 ≤ b := by omega
  let limit := exists_smoothSoundNewtonLimit_of_linearRadiusEstimate hK.le hBbase hγ b hb₅
  let CN := limit.choose
  have hLimit := limit.choose_spec
  rcases hLimit with ⟨hCN,hRun⟩
  refine ⟨CN,hCN,?_⟩
  unfold ManuscriptNewtonSmoothCorrectionEstimate
  intro T a R G freq hT hf hG hLog ha hUpper hR hTR N hN p E F P Q W A B AL BB base hReflect hProfile hGeo
  have hInitial := initialGaugeBounds_of_finiteProfile p N (carlemanOrderNorm G freq P base)
    (carlemanOrderNorm G freq Q (AL base+BB base base)) hProfile
  have hResidual : carlemanOrderNorm G freq Q (AL (base+0)+BB (base+0) (base+0)) ≤
      ENNReal.ofReal (Real.exp (-((N:ℝ)*Real.log freq)+Bbase*G)) := by
    simpa only [add_zero] using hInitial.2
  have hScheduled := @hFirst T a R G freq hT hf hG hLog ha hUpper hR hTR base hReflect hInitial.1 hGeo
  exact @hRun T a R G freq ((N:ℝ)*Real.log freq) hT hf hG hLog hN ha hUpper hR base
    hInitial.1 hResidual hScheduled

set_option synthInstance.maxHeartbeats 600000 in
set_option maxRecDepth 7500 in
set_option maxHeartbeats 45000000 in
theorem exists_manuscriptSmoothSoundCorrection_of_finite_profile
    {ι : Type*} [Fintype ι] [DecidableEq ι] (basis : OrthonormalBasis ι ℝ AcousticFibre)
    {d D ν Cinv κ₀ Qmax : ℝ} (hd : 0 < d) (hD : d ≤ D) (hν : 0 ≤ ν) (hSub : ν < 1)
    (hInv : 0 < Cinv) (hκ₀ : 0 < κ₀) (hQmax : 0 ≤ Qmax)
    (bLin b : ℕ) (hbLin : 5 ≤ bLin) (hb : bLin+10 ≤ b) (dLow : ℝ) (hdLow : 1 ≤ dLow)
    {Bbase Bphys γ : ℝ} (hBbase : 0 ≤ Bbase) (hγ : 0 ≤ γ) :
    ∃ ε C CN : ℝ, 0 < ε ∧ 0 < C ∧ 0 < CN ∧
      ManuscriptNewtonSmoothCorrectionEstimate (d := d) (D := D) (ν := ν) (Cinv := Cinv) (κ₀ := κ₀) (Qmax := Qmax)
        bLin b hb dLow Bbase Bphys γ ε C CN := by
  obtain ⟨ε,C,hε,hC,pick⟩ :=
    exists_manuscriptSmoothSoundCorrection_of_finite_profile_uniformLowConstants basis hd hD hν hSub hInv hκ₀ hQmax
      bLin hbLin dLow hdLow
  obtain ⟨CN,hCN,step⟩ := pick b hb (Bphys := Bphys) hBbase hγ
  exact ⟨ε,C,CN,hε,hC,hCN,step⟩

end ChaplyginBlowup.Acoustic
