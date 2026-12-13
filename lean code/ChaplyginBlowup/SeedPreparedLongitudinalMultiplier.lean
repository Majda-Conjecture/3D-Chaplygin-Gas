import ChaplyginBlowup.SeedBilinearClosedTimeSup
import ChaplyginBlowup.SeedFixedHistoryLongitudinalScalarTime

/-! The multiplier m/(c |m|²) in every longitudinal recursion comes
from the prepared flow and the transported normal. Its first physical
time derivative gains a Mach factor, including at the time endpoints. -/
noncomputable section
open Set ContinuousLinearMap InnerProductSpace
open scoped ContDiff RealInnerProductSpace BoundedContinuousFunction
namespace ChaplyginBlowup.Seed
open Acoustic Angle TimeSobolev

theorem PreparedFiniteSeedHistory.longitudinal_multiplier
    {speed A Q At Qt M Rm P r E Et : ℝ} (hM : 0 ≤ M) (hRm : 0 < Rm)
    (hP : 1 ≤ P) (hr : 0 < r) (hE : 0 < E) (hEt : 0 < Et) :
    ∃ C R : ℝ, 0 < C ∧ 0 < R ∧ ∀ {X τ μ : ℝ}, 0 < τ → 0 < μ → μ ≤ 1 → ∀ N : ℕ,
      let T := τ/μ
      let I := Icc (0:ℝ) T
      let S := I ×ˢ (univ : Set Space)
      ∀ (w : Flow) (φ : SpaceTime → ℝ) (m a : SpaceTime → Space) (P₂ : SoundProfile)
      (V : ℕ → SoundProfile) (K : Set Space),
      PreparedFiniteSeedHistory X τ μ speed A Q At Qt M Rm P r E Et N w φ m a P₂ V K →
      let b (z : SpaceTime) := ((w.ρ z.1 z.2)⁻¹*‖m z‖^2)⁻¹ • m z
      ContDiffOn ℝ ∞ b S ∧ ∀ t : I, SpatialGevreySup (fun x => b (t,x)) C R ∧
        SpatialGevreySup (fun x => fderivWithin ℝ b S (t,x) (1,0)) (C*μ) R := by
  obtain ⟨Ci,Rc,hCi,hRc,hCiG⟩ := exists_preparedTrace_reciprocalSound_timeGrade 5 hr hE hEt
  obtain ⟨L,_,_,Rv,hL,_,_,hRv,hSlab⟩ := exists_meanSoundSlab_of_preparedGevrey 5 hr hE hEt
  obtain ⟨Cp,n,hCp,hNormal⟩ := exists_phaseReciprocal_time_polynomial
  let πv := WithLp.sndL 2 ℝ ℝ Space
  let Vc := ‖πv‖*L
  have hVc : 0 ≤ Vc := mul_nonneg (norm_nonneg _) hL.le
  let x := 1+Vc+Rv+P+M+Rm
  have hx : 1 ≤ x := by dsimp only [x]; linarith
  let Nc := Cp*x^n
  have hNc : 0 ≤ Nc := mul_nonneg hCp.le (pow_nonneg (zero_le_one.trans hx) _)
  let Ls := lsmul ℝ ℝ (E := Space)
  let B := max Rc Nc
  have hB := hRc.trans_le (le_max_left Rc Nc)
  let C := 1+2*‖Ls‖*Ci*Nc
  have hC : 0 < C := by dsimp only [C]; positivity
  refine ⟨C,2*B,hC,by positivity,?_⟩
  intro X τ μ ht₀ hμ₀ hUnit N T I S w φ m a P₂ V K data bFull
  obtain ⟨⟨ini,hInit,hTwo,hChain⟩,hVeq,
    ⟨Z,U,Dw,hRead,hSpace,hG,hDt,hDensity,hTime,hJets⟩,hw,hv,hρ,hW,hφS,hm,ha,_,_,hGeo,hφ,_,_,hSeq,_,_,_,_,
    hRange,hRay,_,_,_,_,hCancel⟩ :=
    data
  let W (z : SpaceTime) : SoundState := (w.v z.1 z.2,(w.ρ z.1 z.2)⁻¹)
  let c (z : SpaceTime) := (W z).snd
  let b (z : SpaceTime) := (‖m z‖^2)⁻¹ • m z
  have hT : 0 < T := div_pos ht₀ hμ₀
  have hc (z : SpaceTime) (hz : z ∈ S) : c z ∈ Icc ((2:ℝ)⁻¹) 2 := by
    let t : I := ⟨z.1,hz.1⟩
    have h := hDensity t z.2
    change (2:ℝ)⁻¹ ≤ (w.ρ t z.2)⁻¹ ∧ (w.ρ t z.2)⁻¹ ≤ 2
    constructor
    · simpa only [one_div] using one_div_le_one_div_of_le ((by norm_num : (0:ℝ) < 1/2).trans_le h.1)
        (h.2.trans (by norm_num : (3:ℝ)/2 ≤ 2))
    · have hc' := one_div_le_one_div_of_le (by norm_num : (0:ℝ) < 1/2) h.1
      norm_num [one_div] at hc'
      exact hc'
  have hReadc (t : I) (x : Space) : c (t,x) = 1+(Z [] t x).fst :=
    congrArg (fun e : AcousticFibre => e.fst) (hRead t x)
  have hReadv (t : I) (x : Space) : w.v t x = (Z [] t x).snd := by
    have h := congrArg (fun e : AcousticFibre => e.snd) (hRead t x)
    change w.v t x = (0:Space)+(Z [] t x).snd at h
    simpa only [zero_add] using h
  have hμsq : μ^2 ≤ μ := by nlinarith only [mul_nonneg hμ₀.le (sub_nonneg.mpr hUnit)]
  have hTj (l : List (Fin 3)) : ∃ F : I → Space →ᵇ AcousticFibre,
      (∀ t x, F t x = soundPhysicalRHS l (fun j => Z j t x)) ∧
      ∀ t : I, HasDerivWithinAt (traceExtension hT.le (Z l)) (F t) I t := by
    obtain ⟨F,hF,hFt⟩ := hTime l
    exact ⟨F,hF,fun t => hFt t hT.le⟩
  let v (z : SpaceTime) := w.v z.1 z.2
  have hi := hCiG hT hμ₀ hUnit Z U Dw hSpace hG hDt hTj hJets c hW.snd hReadc hc
  obtain ⟨_,_,_,_,hvJets,_,_,_⟩ := hSlab hT hμ₀ Z U Dw hSpace hG hDt hTj hJets
  have hbS := (firstAcoustic_reciprocalNormal_time hT hm (fun z hz => (hGeo z hz).2.1)).1
  have hiS := hW.snd.inv (fun z hz => ((by norm_num : (0:ℝ) < (2:ℝ)⁻¹).trans_le (hc z hz).1).ne')
  have form : bFull = fun z => (c z)⁻¹ • b z := by
    funext z
    simp only [bFull,b,c,W,mul_inv_rev,smul_smul,mul_comm]
  rw [form]
  refine ⟨hiS.smul hbS,?_⟩
  intro t
  let z₀ := (Z [] t : Space → AcousticFibre)
  have hs : ContDiff ℝ ∞ z₀ := soundSpatialJets_contDiff _ (fun l x => hSpace l t x) []
  have hv₀ := ((hvJets t).1.postcomp hs πv)
  have hvG : SpatialGevreySup (fun y => v (t,y)) (Vc*μ) Rv := by
    rw [show (fun y => v (t,y)) = πv ∘ z₀ from funext (hReadv t)]
    simpa only [Vc,mul_assoc] using hv₀
  have px : P ≤ x := by dsimp only [x]; linarith
  obtain ⟨hb,hbt⟩ := hNormal x hx hT t.property hμ₀.le φ m v hφS hm hW.fst
    (fun z hz => ⟨(hGeo z hz).1,(hGeo z hz).2.2⟩)
    (fun z hz => ⟨(inv_anti₀ (zero_lt_one.trans_le hP) px).trans (hRange z hz).1,(hRange z hz).2.trans px⟩)
    (spatialGevreySup_mono (mul_nonneg hVc hμ₀.le) hRv.le
      (mul_le_mul_of_nonneg_right (by dsimp only [x]; linarith : Vc ≤ x) hμ₀.le) (by dsimp only [x]; linarith) hvG)
    (spatialGevreySup_mono hM hRm.le (by dsimp only [x]; linarith) (by dsimp only [x]; linarith) (hRay t).1)
  obtain ⟨gi,git⟩ := hi t
  have hi' := spatialGevreySup_mono hCi.le hRc.le le_rfl (le_max_left Rc Nc) gi
  have hit' := spatialGevreySup_mono (mul_nonneg hCi.le (sq_nonneg μ)) hRc.le
    (mul_le_mul_of_nonneg_left hμsq hCi.le) (le_max_left Rc Nc) git
  have hb' := spatialGevreySup_mono hNc hNc le_rfl (le_max_right Rc Nc) hb
  have hbt' := spatialGevreySup_mono (mul_nonneg hNc hμ₀.le) hNc le_rfl (le_max_right Rc Nc) hbt
  obtain ⟨g,dt⟩ := bilinear_closedTime_gevreySup Ls hT t.property hB.le hCi.le
    (mul_nonneg hCi.le hμ₀.le) hNc (mul_nonneg hNc hμ₀.le) hiS hbS hi' hit' hb' hbt'
  have hpos : 0 ≤ ‖Ls‖*Ci*Nc := by positivity
  constructor
  · exact spatialGevreySup_mono hpos (by positivity) (by dsimp only [C]; linarith only [hpos]) le_rfl g
  · refine spatialGevreySup_mono (by positivity) (by positivity) ?_ le_rfl dt
    calc
      _ = (2*‖Ls‖*Ci*Nc)*μ := by ring
      _ ≤ _ := mul_le_mul_of_nonneg_right (by dsimp only [C]; linarith) hμ₀.le

end ChaplyginBlowup.Seed
