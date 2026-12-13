import ChaplyginBlowup.SeedLongitudinalScalarTimeGrade
import ChaplyginBlowup.SeedPreparedVelocityJacobianRate
import ChaplyginBlowup.SeedPreparedReciprocalSoundRate
import ChaplyginBlowup.SeedPhaseReciprocalTimePolynomial
import ChaplyginBlowup.SeedPreparedFiniteHistoryData

/-! First positive time derivative of the scalar part of the actual incoming
longitudinal profile at level two on a finite seed history. -/
noncomputable section
open Set ContinuousLinearMap InnerProductSpace
open scoped ContDiff RealInnerProductSpace BoundedContinuousFunction
namespace ChaplyginBlowup.Seed
open Acoustic Angle TimeSobolev

set_option maxHeartbeats 19000000 in
theorem PreparedFiniteSeedHistory.firstLongitudinal_scalarRate
    {speed A Q At Qt M Rm P r E Et : ℝ}
    (hA : 0 < A) (hQ : 0 < Q) (hAt : 0 < At) (hQt : 0 < Qt)
    (hM : 0 ≤ M) (hRm : 0 < Rm) (hP : 1 ≤ P) (hr : 0 < r)
    (hE : 0 < E) (hEt : 0 < Et) :
    ∃ C : ℝ, 0 < C ∧
      ∀ X ≥ 2, ∀ {τ μ : ℝ}, 0 < τ → 0 < μ → μ ≤ 1 → ∀ N : ℕ,
        let T := τ/μ
        let I := Icc (0:ℝ) T
        let S := I ×ˢ (univ : Set Space)
        let H := X^1000
        ∀ (w : Flow) (φ : SpaceTime → ℝ) (m a : SpaceTime → Space) (P₂ : SoundProfile)
          (V : ℕ → SoundProfile) (K : Set Space),
          PreparedFiniteSeedHistory X τ μ speed A Q At Qt M Rm P r E Et N w φ m a P₂ V K →
          let W (z : SpaceTime) : SoundState := (w.v z.1 z.2,(w.ρ z.1 z.2)⁻¹)
          let b (z : SpaceTime) := (‖m z‖^2)⁻¹ • m z
          let s₂ (z : SpaceTime) := 2*(W z).snd⁻¹*⟪b z,fderiv ℝ (w.v z.1) z.2 (a z)⟫_ℝ
          ContDiffOn ℝ ∞ s₂ S ∧
          (∀ z ∈ S, ∀ θ, (P₂ (z,θ)).snd = normalizedPrimitive period (profile (angularWidth X)) θ*s₂ z) ∧
          ∀ t : I, SpatialGevreyL2 (fun x => fderivWithin ℝ s₂ S (t,x) (1,0))
            (C*H^4*μ^2) (C*H) := by
  obtain ⟨D,Rd,hD,hRd,hBase⟩ := exists_preparedTrace_firstAcoustic_coefficients 5 hr hE hEt
  obtain ⟨Jc,Rj,hJc,hRj,hJt⟩ := exists_preparedTrace_velocityJacobian_timeGrade 5 hr hE hEt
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
  let B := 1+Nc+D+Rd+Jc+Rj+Ci+Rc+A+Q+At+Qt
  have hB : 0 < B := by dsimp only [B]; linarith
  let Jid := ContinuousLinearMap.id ℝ (Space →L[ℝ] Space)
  let Iprod := innerSL ℝ (E := Space)
  let Sc := (2:ℝ) • lsmul ℝ ℝ (E := ℝ)
  let G := 4*‖Sc‖*‖Iprod‖*‖Jid‖
  let C := G*B^4+8*B
  have hGpos : 0 ≤ G := by dsimp only [G]; positivity
  have hC : 0 < C := by dsimp only [C]; positivity
  refine ⟨C,hC,?_⟩
  intro X hX τ μ ht₀ hμ₀ hUnit N T I S H w φ m a P₂ V K data
  obtain ⟨⟨ini,hInit,hTwo,hChain⟩,hVeq,
    ⟨Z,U,Dw,hRead,hSpace,hG,hDt,hDensity,hTime,hJets⟩,hw,hv,hρ,hW,hφS,hm,ha,_,_,hGeo,hφ,_,_,hSeq,_,_,_,_,
    hRange,hRay,_,_,_,_,hCancel⟩ :=
    data
  let W (z : SpaceTime) : SoundState := (w.v z.1 z.2,(w.ρ z.1 z.2)⁻¹)
  let c (z : SpaceTime) := (W z).snd
  let J (z : SpaceTime) := fderiv ℝ (w.v z.1) z.2
  let b (z : SpaceTime) := (‖m z‖^2)⁻¹ • m z
  let s₂ (z : SpaceTime) := 2*(c z)⁻¹*⟪b z,J z (a z)⟫_ℝ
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
  have hJ := hBase hT hμ₀ hUnit Z U Dw hSpace hG hDt hTj hJets c hW.snd hReadc hc v hReadv
  have hJ' := hJt hT hμ₀ Z U Dw hSpace hG hDt hTj hJets v hW.fst hReadv
  have hi := hCiG hT hμ₀ hUnit Z U Dw hSpace hG hDt hTj hJets c hW.snd hReadc hc
  obtain ⟨_,_,_,_,hvJets,_,_,_⟩ := hSlab hT hμ₀ Z U Dw hSpace hG hDt hTj hJets
  have hbS := (firstAcoustic_reciprocalNormal_time hT hm (fun z hz => (hGeo z hz).2.1)).1
  have hJS := (closedSlab_spatialJacobian_time_derivative hT hW.fst).1
  have hiS := hW.snd.inv (fun z hz => ((by norm_num : (0:ℝ) < (2:ℝ)⁻¹).trans_le (hc z hz).1).ne')
  refine ⟨(contDiffOn_const.mul hiS).mul (hbS.inner ℝ (hJS.clm_apply ha)),?_,?_⟩
  · intro z hz θ
    rw [hSeq (z,θ) ⟨hz,mem_univ θ⟩]
    change _ = _*s₂ z
    simp only [s₂,b,J,c,W,real_inner_smul_left,div_eq_mul_inv,mul_inv_rev]
    ring
  · intro t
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
    let y := B*H
    have hH : 1 ≤ H := one_le_pow₀ ((by norm_num : (1:ℝ) ≤ 2).trans hX)
    have hBy : B ≤ y := le_mul_of_one_le_right hB.le hH
    have hy := hB.le.trans hBy
    have scale (k : ℝ) (hk : k ≤ B) : k*H ≤ y := mul_le_mul_of_nonneg_right hk (zero_le_one.trans hH)
    have dom (k : ℝ) (hk : k ≤ B) : k ≤ y := hk.trans hBy
    have iDom := dom Ci (by dsimp only [B]; linarith)
    have nDom := dom Nc (by dsimp only [B]; linarith)
    have hiR := dom Rc (by dsimp only [B]; linarith)
    have hs := firstLongitudinal_scalarCoefficient_timeGrade hT t.property hy hy hμ₀.le
      hiS hbS hJS ha
      (spatialGevreySup_mono hCi.le hRc.le iDom hiR (hi t).1)
      (spatialGevreySup_mono (mul_nonneg hCi.le (sq_nonneg μ)) hRc.le
        ((mul_le_of_le_one_right hCi.le (hμsq.trans hUnit)).trans iDom) hiR (hi t).2)
      (spatialGevreySup_mono hNc hNc nDom nDom hb)
      (spatialGevreySup_mono (mul_nonneg hNc hμ₀.le) hNc ((mul_le_of_le_one_right hNc hUnit).trans nDom) nDom hbt)
      (spatialGevreySup_mono (by positivity) hRd.le
        (mul_le_mul_of_nonneg_right (dom D (by dsimp only [B]; linarith)) hμ₀.le)
        (dom Rd (by dsimp only [B]; linarith)) (hJ t).2.2)
      (spatialGevreySup_mono (by positivity) hRj.le
        (mul_le_mul (dom Jc (by dsimp only [B]; linarith)) hμsq (sq_nonneg μ) hy)
        (dom Rj (by dsimp only [B]; linarith)) (hJ' t))
      (spatialGevreyL2_mono (by positivity) (by positivity)
        (mul_le_mul_of_nonneg_right (dom A (by dsimp only [B]; linarith)) hμ₀.le)
        (scale Q (by dsimp only [B]; linarith)) (hRay t).2.1)
      (spatialGevreyL2_mono (by positivity) (by positivity)
        (mul_le_mul (scale At (by dsimp only [B]; linarith)) hμsq (sq_nonneg μ) hy)
        (scale Qt (by dsimp only [B]; linarith)) (hRay t).2.2)
    have hsize : G*y^4 ≤ C*H^4 := by
      dsimp only [C,y]; rw [mul_pow,← mul_assoc]
      exact mul_le_mul_of_nonneg_right (le_add_of_nonneg_right (by positivity)) (pow_nonneg (zero_le_one.trans hH) _)
    have hrad : 8*y ≤ C*H := by
      dsimp only [C,y]; rw [← mul_assoc]
      exact mul_le_mul_of_nonneg_right (le_add_of_nonneg_left (by positivity)) (zero_le_one.trans hH)
    exact spatialGevreyL2_mono (mul_nonneg (mul_nonneg hGpos (pow_nonneg hy 4)) (sq_nonneg μ)) (by positivity)
      (mul_le_mul_of_nonneg_right hsize (sq_nonneg μ)) hrad hs

end ChaplyginBlowup.Seed
