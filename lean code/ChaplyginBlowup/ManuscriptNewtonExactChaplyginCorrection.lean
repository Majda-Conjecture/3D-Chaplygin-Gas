import ChaplyginBlowup.ManuscriptNewtonSmoothCorrection
import ChaplyginBlowup.ManuscriptNewtonClosedPhysicalState
import ChaplyginBlowup.ClosedNewtonSoundUpdateFlow
import ChaplyginBlowup.ScaledSoundNewtonPhysicalAccuracy

/-! The finite-profile Newton limit solves the original Chaplygin
equations and its weighted error is the difference of the physical
fields on that closed cylinder. -/

noncomputable section

open Set MeasureTheory
open scoped ContDiff ENNReal
namespace ChaplyginBlowup.Acoustic
open TimeSobolev Sobolev Newton

set_option synthInstance.maxHeartbeats 600000 in
set_option maxRecDepth 7500 in
set_option maxHeartbeats 55000000 in
/-- The physical estimate shared by the uniform and fixed-order forms. -/
abbrev ManuscriptNewtonExactChaplyginCorrectionEstimate {d D ν Cinv κ₀ Qmax : ℝ}
    (q bLin b : ℕ) (hb : bLin+10 ≤ b)
    (dLow Bbase Bphys γ ε C Cq : ℝ) : Prop :=
  ∀ {T a R G freq : ℝ} (hT : 0 < T) (hf : 1 ≤ freq),
  1 ≤ G → Real.log freq ≤ G →
  (ha : 0 ≤ a) → a ≤ (3:ℝ)/2 → (hR : 1 ≤ R) → T ≤ R →
  ∀ N : ℕ, Cq*G ≤ (N:ℝ)*Real.log freq →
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
    let bound := Real.exp (-((N:ℝ)*Real.log freq)+Cq*G)
    SolvesOn flow T ∧
    (∀ x, flow.ρ 0 x = ((u₀ (leftEndpoint hT.le) x).fst+1)⁻¹) ∧
    (∀ (t : Icc (0:ℝ) T) x, flow.ρ t (-x) = flow.ρ t x ∧ flow.v t (-x) = -flow.v t x) ∧
    (∀ (t : Icc (0:ℝ) T) x, d ≤ (u t x).fst+1 ∧ (u t x).fst+1 ≤ D ∧
      ‖(u t x).snd‖ ≤ ν*((u t x).fst+1)) ∧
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

set_option synthInstance.maxHeartbeats 600000 in
set_option maxRecDepth 7500 in
set_option maxHeartbeats 55000000 in
/-- The radial allowance and low inverse constant depend only on the fixed
low data. The retained orders and high Newton budgets are chosen afterward. -/
theorem exists_manuscriptExactChaplyginCorrection_of_finite_profile_uniformLowConstants
    {ι : Type*} [Fintype ι] [DecidableEq ι] (basis : OrthonormalBasis ι ℝ AcousticFibre)
    {d D ν Cinv κ₀ Qmax : ℝ} (hd : 0 < d) (hD : d ≤ D) (hν : 0 ≤ ν) (hSub : ν < 1)
    (hInv : 0 < Cinv) (hκ₀ : 0 < κ₀) (hQmax : 0 ≤ Qmax)
    (bLin : ℕ) (hbLin : 5 ≤ bLin) (dLow : ℝ) (hdLow : 1 ≤ dLow) :
    ∃ ε C : ℝ, 0 < ε ∧ 0 < C ∧
    ∀ (q b : ℕ) (hb : bLin+10 ≤ b) (hq : q+4 ≤ b) {Bbase Bphys γ : ℝ}, 0 ≤ Bbase → 0 ≤ γ →
      ∃ Cq : ℝ, 0 < Cq ∧
      ManuscriptNewtonExactChaplyginCorrectionEstimate (d := d) (D := D) (ν := ν) (Cinv := Cinv) (κ₀ := κ₀) (Qmax := Qmax)
        q bLin b hb dLow Bbase Bphys γ ε C Cq := by
  obtain ⟨ε,C,hε,hC,pick⟩ :=
    exists_manuscriptSmoothSoundCorrection_of_finite_profile_uniformLowConstants basis hd hD hν hSub hInv hκ₀ hQmax
      bLin hbLin dLow hdLow
  refine ⟨ε,C,hε,hC,?_⟩
  intro q b hb hq Bbase Bphys γ hBbase hγ
  obtain ⟨CN,hCN,hLimit⟩ := pick b hb (Bphys := Bphys) hBbase hγ
  let accuracy := exists_physicalSoundNewtonCorrection_of_carlemanBound q
  let Cp := accuracy.choose
  have hAccuracy := accuracy.choose_spec
  rcases hAccuracy with ⟨hCp,hError⟩
  let M := max 1 Cp
  have hM : 1 ≤ M := le_max_left _ _
  have hLogM : 0 ≤ Real.log M := Real.log_nonneg hM
  let Cq := CN+γ+(q+4:ℝ)+Real.log M
  have hCq : 0 < Cq := by dsimp only [Cq]; positivity
  refine ⟨Cq,hCq,?_⟩
  unfold ManuscriptNewtonExactChaplyginCorrectionEstimate
  intro T a R G freq hT hf hG hLog ha hUpper hR hTR N hN p E F P Q W A B AL BB
    base u₀ hu₀ hBaseRep hReflect hProfile hGeo
  let K := (N:ℝ)*Real.log freq
  have hG₀ := zero_le_one.trans hG
  have hq₀ : 0 ≤ (q:ℝ) := Nat.cast_nonneg q
  have hCqBall : CN+γ ≤ Cq := by dsimp only [Cq]; linarith only [hq₀,hLogM]
  have hCqCN : CN ≤ Cq := (le_add_of_nonneg_right hγ).trans hCqBall
  have hK : (CN+γ)*G ≤ K := by
    exact (mul_le_mul_of_nonneg_right hCqBall hG₀).trans hN
  have hKN : CN*G ≤ K :=
    (mul_le_mul_of_nonneg_right (le_add_of_nonneg_right hγ) hG₀).trans hK
  have hExact := @hLimit T a R G freq hT hf hG hLog ha hUpper hR hTR N hKN base hReflect hProfile hGeo
  rcases hExact with ⟨z,u,hz,hJ,hRep,hSmooth,hEq⟩
  have hu (t : Icc (0:ℝ) T) : Continuous (u t) := by
    have h := hSmooth.continuousOn.comp_continuous (continuous_const.prodMk continuous_id)
      (fun x : Space => ⟨t.property,mem_univ x⟩)
    change Continuous (u (projIcc 0 T hT.le (t:ℝ))) at h
    rwa [projIcc_of_mem hT.le t.property] at h
  have hProfileData := initialGaugeBounds_of_finiteProfile p N _ _ hProfile
  have hBaseNorm := hProfileData.1
  have hSmallExp : Real.exp (-K+CN*G) ≤ Real.exp (-γ*G) := by
    apply Real.exp_le_exp.mpr
    rw [add_mul] at hK
    linarith only [hK]
  have hzSmall := hz.trans (ENNReal.ofReal_le_ofReal hSmallExp)
  have hPhysical := exists_manuscriptNewtonClosedPhysicalState hT p hG ha hUpper hR bLin b
    base z u hu hBaseNorm hzSmall hJ hGeo hRep
  rcases hPhysical with ⟨c,v,Bg,_,_,_,_,hField,⟨g⟩⟩
  have hRange (t : Icc (0:ℝ) T) x : d ≤ (u t x).fst+1 ∧ (u t x).fst+1 ≤ D ∧
      ‖(u t x).snd‖ ≤ ν*((u t x).fst+1) := by
    rw [← (hField t x).1,← (hField t x).2]
    exact g.sound_range t t.property x
  have hSol := closedNewtonSoundUpdate_flow (a := a) (R := R) hT p b base z hJ u₀ u hu₀
    hSmooth hEq (fun t x => hd.trans_le (hRange t x).1) hReflect hBaseRep hRep
  let L := Real.exp (-K+(CN+(q+4:ℝ))*G)
  have hL : L ≤ Real.exp (-K+Cq*G) := by
    apply Real.exp_le_exp.mpr
    have hm := mul_nonneg (add_nonneg hγ hLogM) hG₀
    dsimp only [Cq]
    nlinarith only [hm]
  have hCpL : Cp*L ≤ Real.exp (-K+Cq*G) := by
    have hMC : Cp ≤ Real.exp (Real.log M*G) :=
      (le_max_right _ _).trans ((Real.exp_log (zero_lt_one.trans_le hM)).symm.le.trans
        (Real.exp_le_exp.mpr (le_mul_of_one_le_right hLogM hG)))
    calc
      _ ≤ Real.exp (Real.log M*G)*L := mul_le_mul_of_nonneg_right hMC (Real.exp_nonneg _)
      _ ≤ _ := by
        dsimp only [L]
        rw [← Real.exp_add]
        apply Real.exp_le_exp.mpr
        dsimp only [Cq]
        nlinarith only [mul_nonneg hγ hG₀]
  have hGaugeExp : Real.exp (-K+CN*G) ≤ Real.exp (-K+Cq*G) :=
    Real.exp_le_exp.mpr (add_le_add le_rfl (mul_le_mul_of_nonneg_right hCqCN hG₀))
  have hGauge := hz.trans (ENNReal.ofReal_le_ofReal hGaugeExp)
  have hDiff := @hError T freq a R G (-K+CN*G) ((3/2:ℝ)*G) hT hf ha hUpper hR hLog b hq
    base z hz u u₀ hu hu₀ hRep hBaseRep
  rcases hDiff with ⟨U,ζ,_,hTime,hDifference,hURep,hU,hL2,hPoint⟩
  have hLoss : -K+CN*G+(q+4:ℝ)*G = -K+(CN+(q+4:ℝ))*G := by ring
  rw [hLoss] at hL2 hPoint
  exact ⟨z,u,U,ζ,hSol.1,hSol.2.1,hSol.2.2,hRange,hGauge,hJ,hRep,hSmooth,hTime,
    hDifference,hURep,hU,(fun i => (hL2 i).trans hL),
    (fun i l hl t x => (hPoint i l hl t x).trans hCpL)⟩

set_option synthInstance.maxHeartbeats 600000 in
set_option maxRecDepth 7500 in
set_option maxHeartbeats 55000000 in
theorem exists_manuscriptExactChaplyginCorrection_with_trial_bound_of_finite_profile
    {ι : Type*} [Fintype ι] [DecidableEq ι] (basis : OrthonormalBasis ι ℝ AcousticFibre)
    {d D ν Cinv κ₀ Qmax : ℝ} (hd : 0 < d) (hD : d ≤ D) (hν : 0 ≤ ν) (hSub : ν < 1)
    (hInv : 0 < Cinv) (hκ₀ : 0 < κ₀) (hQmax : 0 ≤ Qmax)
    (q bLin b : ℕ) (hbLin : 5 ≤ bLin) (hb : bLin+10 ≤ b) (hq : q+4 ≤ b)
    (dLow : ℝ) (hdLow : 1 ≤ dLow) {Bbase Bphys γ : ℝ} (hBbase : 0 ≤ Bbase) (hγ : 0 ≤ γ) :
    ∃ ε C Cq : ℝ, 0 < ε ∧ 0 < C ∧ 0 < Cq ∧
      ∀ {T a R G freq : ℝ} (hT : 0 < T) (hf : 1 ≤ freq),
      1 ≤ G → Real.log freq ≤ G →
      (ha : 0 ≤ a) → a ≤ (3:ℝ)/2 → (hR : 1 ≤ R) → T ≤ R →
      ∀ N : ℕ, Cq*G ≤ (N:ℝ)*Real.log freq →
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
        let bound := Real.exp (-((N:ℝ)*Real.log freq)+Cq*G)
        SolvesOn flow T ∧
        (∀ x, flow.ρ 0 x = ((u₀ (leftEndpoint hT.le) x).fst+1)⁻¹) ∧
        (∀ (t : Icc (0:ℝ) T) x, flow.ρ t (-x) = flow.ρ t x ∧ flow.v t (-x) = -flow.v t x) ∧
        (∀ (t : Icc (0:ℝ) T) x, d ≤ (u t x).fst+1 ∧ (u t x).fst+1 ≤ D ∧
          ‖(u t x).snd‖ ≤ ν*((u t x).fst+1)) ∧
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
        (∀ i (l : List (Fin 3)), l.length ≤ q → ∀ (t : Icc (0:ℝ) T) x,
          conjugatingWeight a R x*‖orderedDerivative (l.map axis) (ζ i t) x‖ ≤ bound) ∧
        carlemanOrderNorm ((3/2:ℝ)*G) freq P z ≤ ENNReal.ofReal (Real.exp (-γ*G)) := by
  let data := exists_manuscriptSmoothSoundCorrection_of_finite_profile basis hd hD hν hSub hInv hκ₀ hQmax
    bLin b hbLin hb dLow hdLow (Bphys := Bphys) hBbase hγ
  let ε := data.choose
  let C := data.choose_spec.choose
  let CN := data.choose_spec.choose_spec.choose
  have hData := data.choose_spec.choose_spec.choose_spec
  rcases hData with ⟨hε,hC,hCN,hLimit⟩
  let accuracy := exists_physicalSoundNewtonCorrection_of_carlemanBound q
  let Cp := accuracy.choose
  have hAccuracy := accuracy.choose_spec
  rcases hAccuracy with ⟨hCp,hError⟩
  let M := max 1 Cp
  have hM : 1 ≤ M := le_max_left _ _
  have hLogM : 0 ≤ Real.log M := Real.log_nonneg hM
  let Cq := CN+γ+(q+4:ℝ)+Real.log M
  have hCq : 0 < Cq := by dsimp only [Cq]; positivity
  refine Exists.intro ε (Exists.intro C (Exists.intro Cq ⟨hε,hC,hCq,?_⟩))
  intro T a R G freq hT hf hG hLog ha hUpper hR hTR N hN p E F P Q W A B AL BB
    base u₀ hu₀ hBaseRep hReflect hProfile hGeo
  let K := (N:ℝ)*Real.log freq
  have hG₀ := zero_le_one.trans hG
  have hq₀ : 0 ≤ (q:ℝ) := Nat.cast_nonneg q
  have hCqBall : CN+γ ≤ Cq := by dsimp only [Cq]; linarith only [hq₀,hLogM]
  have hCqCN : CN ≤ Cq := (le_add_of_nonneg_right hγ).trans hCqBall
  have hK : (CN+γ)*G ≤ K := by
    exact (mul_le_mul_of_nonneg_right hCqBall hG₀).trans hN
  have hKN : CN*G ≤ K :=
    (mul_le_mul_of_nonneg_right (le_add_of_nonneg_right hγ) hG₀).trans hK
  have hExact := @hLimit T a R G freq hT hf hG hLog ha hUpper hR hTR N hKN base hReflect hProfile hGeo
  rcases hExact with ⟨z,u,hz,hJ,hRep,hSmooth,hEq⟩
  have hu (t : Icc (0:ℝ) T) : Continuous (u t) := by
    have h := hSmooth.continuousOn.comp_continuous (continuous_const.prodMk continuous_id)
      (fun x : Space => ⟨t.property,mem_univ x⟩)
    change Continuous (u (projIcc 0 T hT.le (t:ℝ))) at h
    rwa [projIcc_of_mem hT.le t.property] at h
  have hProfileData := initialGaugeBounds_of_finiteProfile p N _ _ hProfile
  have hBaseNorm := hProfileData.1
  have hSmallExp : Real.exp (-K+CN*G) ≤ Real.exp (-γ*G) := by
    apply Real.exp_le_exp.mpr
    rw [add_mul] at hK
    linarith only [hK]
  have hzSmall := hz.trans (ENNReal.ofReal_le_ofReal hSmallExp)
  have hPhysical := exists_manuscriptNewtonClosedPhysicalState hT p hG ha hUpper hR bLin b
    base z u hu hBaseNorm hzSmall hJ hGeo hRep
  rcases hPhysical with ⟨c,v,Bg,_,_,_,_,hField,⟨g⟩⟩
  have hRange (t : Icc (0:ℝ) T) x : d ≤ (u t x).fst+1 ∧ (u t x).fst+1 ≤ D ∧
      ‖(u t x).snd‖ ≤ ν*((u t x).fst+1) := by
    rw [← (hField t x).1,← (hField t x).2]
    exact g.sound_range t t.property x
  have hSol := closedNewtonSoundUpdate_flow (a := a) (R := R) hT p b base z hJ u₀ u hu₀
    hSmooth hEq (fun t x => hd.trans_le (hRange t x).1) hReflect hBaseRep hRep
  let L := Real.exp (-K+(CN+(q+4:ℝ))*G)
  have hL : L ≤ Real.exp (-K+Cq*G) := by
    apply Real.exp_le_exp.mpr
    have hm := mul_nonneg (add_nonneg hγ hLogM) hG₀
    dsimp only [Cq]
    nlinarith only [hm]
  have hCpL : Cp*L ≤ Real.exp (-K+Cq*G) := by
    have hMC : Cp ≤ Real.exp (Real.log M*G) :=
      (le_max_right _ _).trans ((Real.exp_log (zero_lt_one.trans_le hM)).symm.le.trans
        (Real.exp_le_exp.mpr (le_mul_of_one_le_right hLogM hG)))
    calc
      _ ≤ Real.exp (Real.log M*G)*L := mul_le_mul_of_nonneg_right hMC (Real.exp_nonneg _)
      _ ≤ _ := by
        dsimp only [L]
        rw [← Real.exp_add]
        apply Real.exp_le_exp.mpr
        dsimp only [Cq]
        nlinarith only [mul_nonneg hγ hG₀]
  have hGaugeExp : Real.exp (-K+CN*G) ≤ Real.exp (-K+Cq*G) :=
    Real.exp_le_exp.mpr (add_le_add le_rfl (mul_le_mul_of_nonneg_right hCqCN hG₀))
  have hGauge := hz.trans (ENNReal.ofReal_le_ofReal hGaugeExp)
  have hDiff := @hError T freq a R G (-K+CN*G) ((3/2:ℝ)*G) hT hf ha hUpper hR hLog b hq
    base z hz u u₀ hu hu₀ hRep hBaseRep
  rcases hDiff with ⟨U,ζ,_,hTime,hDifference,hURep,hU,hL2,hPoint⟩
  have hLoss : -K+CN*G+(q+4:ℝ)*G = -K+(CN+(q+4:ℝ))*G := by ring
  rw [hLoss] at hL2 hPoint
  exact ⟨z,u,U,ζ,hSol.1,hSol.2.1,hSol.2.2,hRange,hGauge,hJ,hRep,hSmooth,hTime,
    hDifference,hURep,hU,(fun i => (hL2 i).trans hL),
    (fun i l hl t x => (hPoint i l hl t x).trans hCpL),hzSmall⟩


set_option synthInstance.maxHeartbeats 600000 in
set_option maxRecDepth 7500 in
set_option maxHeartbeats 55000000 in
theorem exists_manuscriptExactChaplyginCorrection_of_finite_profile
    {ι : Type*} [Fintype ι] [DecidableEq ι] (basis : OrthonormalBasis ι ℝ AcousticFibre)
    {d D ν Cinv κ₀ Qmax : ℝ} (hd : 0 < d) (hD : d ≤ D) (hν : 0 ≤ ν) (hSub : ν < 1)
    (hInv : 0 < Cinv) (hκ₀ : 0 < κ₀) (hQmax : 0 ≤ Qmax)
    (q bLin b : ℕ) (hbLin : 5 ≤ bLin) (hb : bLin+10 ≤ b) (hq : q+4 ≤ b)
    (dLow : ℝ) (hdLow : 1 ≤ dLow) {Bbase Bphys γ : ℝ} (hBbase : 0 ≤ Bbase) (hγ : 0 ≤ γ) :
    ∃ ε C Cq : ℝ, 0 < ε ∧ 0 < C ∧ 0 < Cq ∧
      ∀ {T a R G freq : ℝ} (hT : 0 < T) (hf : 1 ≤ freq),
      1 ≤ G → Real.log freq ≤ G →
      (ha : 0 ≤ a) → a ≤ (3:ℝ)/2 → (hR : 1 ≤ R) → T ≤ R →
      ∀ N : ℕ, Cq*G ≤ (N:ℝ)*Real.log freq →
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
        let bound := Real.exp (-((N:ℝ)*Real.log freq)+Cq*G)
        SolvesOn flow T ∧
        (∀ x, flow.ρ 0 x = ((u₀ (leftEndpoint hT.le) x).fst+1)⁻¹) ∧
        (∀ (t : Icc (0:ℝ) T) x, flow.ρ t (-x) = flow.ρ t x ∧ flow.v t (-x) = -flow.v t x) ∧
        (∀ (t : Icc (0:ℝ) T) x, d ≤ (u t x).fst+1 ∧ (u t x).fst+1 ≤ D ∧
          ‖(u t x).snd‖ ≤ ν*((u t x).fst+1)) ∧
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
          conjugatingWeight a R x*‖orderedDerivative (l.map axis) (ζ i t) x‖ ≤ bound := by
  have strengthened := exists_manuscriptExactChaplyginCorrection_with_trial_bound_of_finite_profile
    basis hd hD hν hSub hInv hκ₀ hQmax q bLin b hbLin hb hq dLow hdLow (Bphys := Bphys) hBbase hγ
  rcases strengthened with ⟨ε,C,Cq,hε,hC,hCq,solve⟩
  refine ⟨ε,C,Cq,hε,hC,hCq,?_⟩
  intro T a R G freq hT hf hG hLog ha ha' hR hTR N hN p E F P Q W A B AL BB
    base u₀ hu₀ hRep hReflect hBounds hTrial
  have solution := @solve T a R G freq hT hf hG hLog ha ha' hR hTR N hN
    base u₀ hu₀ hRep hReflect hBounds hTrial
  rcases solution with ⟨z,u,U,ζ,hSol,hInit,hOdd,hRange,hGauge,hJ,hRepExact,hSmooth,hTime,
    hDiff,hURep,hU,hL2,hPoint,_⟩
  exact ⟨z,u,U,ζ,hSol,hInit,hOdd,hRange,hGauge,hJ,hRepExact,hSmooth,hTime,hDiff,hURep,hU,hL2,hPoint⟩

end ChaplyginBlowup.Acoustic
