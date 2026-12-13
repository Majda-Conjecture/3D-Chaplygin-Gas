import ChaplyginBlowup.SeedActualFiniteProfileCone
import ChaplyginBlowup.SoundProfileClosedResidual
import ChaplyginBlowup.SoundBackgroundOffShellResidual
import ChaplyginBlowup.ClosedBackgroundCoefficientAgreement
import ChaplyginBlowup.ManuscriptNewtonTrialLowGeometry

/-! The relative mass cost of the selected phase-graph background uses
only the scalar components of its actual residual coefficients N through 2N.
See supplement lines 5593–5602. -/
noncomputable section
open Set MeasureTheory Filter
open scoped ENNReal ContDiff Interval
namespace ChaplyginBlowup.Seed
open Acoustic

private theorem lpNorm_top_le_bound {E α : Type*} [NormedAddCommGroup E] [MeasurableSpace α]
    {m : Measure α} {f : α → E} {L : ℝ} (hL : 0 ≤ L) (bound : ∀ᵐ z ∂m, ‖f z‖ ≤ L) :
    lpNorm f ⊤ m ≤ L := by
  by_cases h : AEStronglyMeasurable f m
  · simpa only [lpNorm,if_pos h,eLpNorm_exponent_top,ENNReal.toReal_ofReal hL] using
      ENNReal.toReal_mono ENNReal.ofReal_ne_top (eLpNormEssSup_le_of_ae_bound bound)
  · simpa only [lpNorm,if_neg h] using hL

set_option maxHeartbeats 8500000 in
theorem PreparedFiniteSeedHistory.approximate_mass_cost_from_coefficients
    {X τ μ speed A Q At Qt B R P r M Mt : ℝ} {N : ℕ} {w : Flow} {φ : SpaceTime → ℝ}
    {m a : SpaceTime → Space} {P₂ : SoundProfile} {V : ℕ → SoundProfile} {support : Set Space}
    (data : PreparedFiniteSeedHistory X τ μ speed A Q At Qt B R P r M Mt N w φ m a P₂ V support)
    {freq d : ℝ} (hf : 0 < freq) (hd : 0 < d) :
    let T := τ/μ
    let S := Icc (0:ℝ) T ×ˢ (univ : Set Space)
    let O := Ioo (0:ℝ) T ×ˢ (univ : Set Space)
    let W (z : SpaceTime) : SoundState := (w.v z.1 z.2,(w.ρ z.1 z.2)⁻¹)
    let U (z : SpaceTime) := W z+∑ j ∈ Finset.Icc 1 N, (freq⁻¹)^j • V j (phaseGraph freq φ z)
    let E (k : ℕ) := soundProfileCoefficientWithin S N k W φ V
    let v (z : SpaceTime) := (U z).fst
    let c (z : SpaceTime) := (U z).snd
    let γ := relativeMassResidual (fun z => (c z)⁻¹) v
    (∀ z ∈ O, d ≤ c z) →
    (∀ z ∈ O, γ z =
      -((freq⁻¹)^N*(∑ k ∈ Finset.Icc N (2*N), (freq⁻¹)^(k-N)*(E k (phaseGraph freq φ z)).snd))/c z) ∧
    ∀ H : ℕ → ℝ, (∀ k ∈ Finset.Icc N (2*N), 0 ≤ H k) →
    (∀ k ∈ Finset.Icc N (2*N), ∀ z ∈ O, ∀ θ : ℝ, |(E k (z,θ)).snd| ≤ H k) →
    let K := (freq⁻¹)^N*(∑ k ∈ Finset.Icc N (2*N), (freq⁻¹)^(k-N)*H k)/d
    lpNorm γ ⊤ (slabVolume T) ≤ K ∧ ManuscriptNewtonTrialLowGeometry.massIntegral T c v ≤ T*K ∧
    (T*K ≤ 1 → T*lpNorm γ ⊤ (slabVolume T) ≤ 1 ∧
      Real.exp (ManuscriptNewtonTrialLowGeometry.massIntegral T c v) ≤ Real.exp 1) := by
  intro T S O W U E v c γ lower
  obtain ⟨_,_,_,sol,_,_,smW,smφ,_,_,base,_,_,_,_,_,_,_,_,_,_,_,_,_,_,compact,profiles,cancel⟩ := data
  have ht : 0 < T := sol.positiveTime
  obtain ⟨sm,_,_,_,res⟩ := closedSoundProfileResidual_eq_normalized ht N (p := Angle.period)
    compact.isClosed smW smφ profiles cancel hf.ne'
  have go : O ⊆ S := prod_mono Ioo_subset_Icc_self Subset.rfl
  have ho : IsOpen O := isOpen_Ioo.prod isOpen_univ
  have coeff (z : SpaceTime) (hz : z ∈ O) : γ z =
      -((freq⁻¹)^N*(∑ k ∈ Finset.Icc N (2*N), (freq⁻¹)^(k-N)*(E k (phaseGraph freq φ z)).snd))/c z := by
    have diff := ((sm.mono go).contDiffAt (ho.mem_nhds hz)).differentiableAt (by simp)
    have eq := res (go hz)
    have b0 : soundJetResidual (W z) (fderivWithin ℝ W S z) = 0 := base (go hz)
    change soundJetResidual (U z) (fderivWithin ℝ U S z)-soundJetResidual (W z) (fderivWithin ℝ W S z) = _ at eq
    rw [b0,sub_zero,fderivWithin_of_mem_nhds (mem_of_superset (ho.mem_nhds hz) go)] at eq
    have pde : soundJetResidual (U z) (fderiv ℝ U z) = soundResidual v c z :=
      soundJetResidual_eq_soundResidual diff.fst diff.snd
    rw [pde] at eq
    have scalar := congrArg Prod.snd eq
    change relativeMassResidual (fun y => (c y)⁻¹) v z = _
    rw [relativeMassResidual_inv_sound_eq_neg_soundResidual_div (hd.trans_le (lower z hz)).ne',scalar]
    simp only [normalizedProfileRemainderWithin,Prod.smul_snd,Prod.snd_sum,smul_eq_mul,E,S,W]
  refine ⟨coeff,?_⟩
  intro H hH bounds K
  have wn (i : ℕ) : 0 ≤ (freq⁻¹)^i := pow_nonneg (inv_pos.mpr hf).le _
  let total := ∑ k ∈ Finset.Icc N (2*N), (freq⁻¹)^(k-N)*H k
  have non : 0 ≤ total := Finset.sum_nonneg fun k hk => mul_nonneg (wn _) (hH k hk)
  have k0 : 0 ≤ K := div_nonneg (mul_nonneg (wn _) non) hd.le
  have point (z : SpaceTime) (hz : z ∈ O) : ‖γ z‖ ≤ K := by
    let raw (k : ℕ) := (freq⁻¹)^(k-N)*(E k (phaseGraph freq φ z)).snd
    have sum : ‖∑ k ∈ Finset.Icc N (2*N), raw k‖ ≤ total := by
      apply (norm_sum_le _ _).trans (Finset.sum_le_sum fun k hk => ?_)
      simpa only [raw,phaseGraph,Real.norm_eq_abs,abs_mul,abs_of_nonneg (wn _)] using
        mul_le_mul_of_nonneg_left (bounds k hk z hz (freq*φ z)) (wn (k-N))
    rw [Real.norm_eq_abs,coeff z hz,abs_div,abs_neg,abs_mul,abs_of_nonneg (wn _),
      abs_of_pos (hd.trans_le (lower z hz))]
    exact div_le_div₀ (mul_nonneg (wn _) non)
      (mul_le_mul_of_nonneg_left sum (wn _)) hd (lower z hz)
  have slab := lpNorm_top_le_bound k0 (ae_slab_of_forall_interior point)
  have time (t : ℝ) (htt : t ∈ Ioo 0 T) : lpNorm (fun x => γ (t,x)) ⊤ (volume : Measure Space) ≤ K :=
    lpNorm_top_le_bound k0 (Eventually.of_forall fun x => point (t,x) ⟨htt,mem_univ x⟩)
  let g (t : ℝ) := lpNorm (fun x => γ (t,x)) ⊤ (volume : Measure Space)
  have almost : ∀ᵐ t : ℝ, t ∈ Ι (0:ℝ) T → ‖g t‖ ≤ K := by
    filter_upwards [volume.ae_ne T] with t hne ht'
    rw [uIoc_of_le ht.le] at ht'
    rw [Real.norm_eq_abs,abs_of_nonneg (lpNorm_nonneg (f := fun x => γ (t,x)))]
    exact time t ⟨ht'.1,lt_of_le_of_ne ht'.2 hne⟩
  have integral : ManuscriptNewtonTrialLowGeometry.massIntegral T c v ≤ T*K := by
    change (∫ t in 0..T, g t) ≤ _
    exact (le_abs_self _).trans ((intervalIntegral.norm_integral_le_of_norm_le_const_ae almost).trans_eq
      (by rw [sub_zero,abs_of_nonneg ht.le,mul_comm]))
  exact ⟨slab,integral,fun gate =>
    ⟨(mul_le_mul_of_nonneg_left slab ht.le).trans gate,Real.exp_le_exp.mpr (integral.trans gate)⟩⟩

end ChaplyginBlowup.Seed
