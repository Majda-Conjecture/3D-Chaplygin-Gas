import ChaplyginBlowup.DerivativeWeightComposition
import ChaplyginBlowup.SoundProfileResidualJets
import ChaplyginBlowup.DerivativeWeightLpComposition
import ChaplyginBlowup.WeightedProfileResidualL2

/-! A spatial derivative costs one power of the actual fast frequency.
Exact cancellation of the lower coefficients is preserved by every
derivative of the finite profile. -/

noncomputable section

open Set Filter Finset ContinuousLinearMap MeasureTheory
open scoped ContDiff ENNReal

namespace ChaplyginBlowup.Acoustic

open DerivativeWeight

variable {E F G : Type*}
    [NormedAddCommGroup E] [NormedSpace ℝ E]
    [NormedAddCommGroup F] [NormedSpace ℝ F]
    [NormedAddCommGroup G] [NormedSpace ℝ G]

set_option maxHeartbeats 8400000 in
theorem oscillatory_profile_jet_bound {freq A D R S C : ℝ} (hfreq : 1 ≤ freq) (hA : 0 ≤ A)
    (hD : 0 ≤ D) (hR : 0 ≤ R) (hS : 0 ≤ S) (hC : 0 ≤ C)
    (L : F →L[ℝ] F) (hL : ‖L‖ ≤ freq) {O : Set E} {V : Set F} (hO : IsOpen O) (hV : IsOpen V)
    (φ : E → F) (P : F → G) (hφ : ContDiffOn ℝ ∞ φ O) (hP : ContDiffOn ℝ ∞ P V)
    (hMaps : MapsTo (L ∘ φ) O V) {x : E} (hx : x ∈ O)
    (hφB : ∀ m, 0 < m → ‖iteratedFDeriv ℝ m φ x‖ ≤ D*weight m A R)
    (hPB : ∀ m, ‖iteratedFDeriv ℝ m P (L (φ x))‖ ≤ C*weight m A S) (m : ℕ) :
    ‖iteratedFDeriv ℝ m (P ∘ L ∘ φ) x‖ ≤ freq^m*(C*weight m A (R*(D*S+2)*Real.exp A)) := by
  let f := L ∘ φ
  have hf : ContDiffOn ℝ ∞ f O := L.contDiff.comp_contDiffOn hφ
  have hφx := hφ.contDiffAt (hO.mem_nhds hx)
  have hF (n : ℕ) (hn : 0 < n) : ‖iteratedFDeriv ℝ n f x‖ ≤ (freq*D)*weight n A R := by
    rw [show f = L ∘ φ from rfl,L.iteratedFDeriv_comp_left hφx (ENat.natCast_le_of_coe_top_le_withTop le_rfl n)]
    calc
      _ ≤ ‖L‖*‖iteratedFDeriv ℝ n φ x‖ := L.norm_compContinuousMultilinearMap_le _
      _ ≤ freq*(D*weight n A R) :=
        mul_le_mul hL (hφB n hn) (norm_nonneg _) (zero_le_one.trans hfreq)
      _ = _ := by ring
  have h := norm_iteratedFDerivWithin_comp_le_weight (f := f) (g := P)
    (s := O) (t := V) hx hO.uniqueDiffOn hV.uniqueDiffOn hMaps
    hf hP hA hC (mul_nonneg (zero_le_one.trans hfreq) hD) hR hS
    (fun n => by rw [iteratedFDerivWithin_of_isOpen n hV (hMaps hx)]; exact hPB n)
    (fun n hn => by rw [iteratedFDerivWithin_of_isOpen n hO hx]; exact hF n hn) m
  rw [iteratedFDerivWithin_of_isOpen m hO hx] at h
  have hRad : R*((freq*D)*S+2)*Real.exp A ≤ freq*(R*(D*S+2)*Real.exp A) := by
    have h' : (freq*D)*S+2 ≤ freq*(D*S+2) := by nlinarith only [hfreq]
    calc
      _ ≤ R*(freq*(D*S+2))*Real.exp A := mul_le_mul_of_nonneg_right
        (mul_le_mul_of_nonneg_left h' hR) (Real.exp_nonneg _)
      _ = _ := by ring
  refine h.trans ?_
  calc
    _ ≤ C*weight m A (freq*(R*(D*S+2)*Real.exp A)) := by
      unfold weight
      gcongr
    _ = _ := by simp only [weight,mul_pow]; ring

def phaseFrequencyScale {X : Type*} [NormedAddCommGroup X] [NormedSpace ℝ X]
    (freq : ℝ) : (X × ℝ) →L[ℝ] (X × ℝ) :=
  (fst ℝ X ℝ).prod (freq • snd ℝ X ℝ)

theorem phaseFrequencyScale_norm {X : Type*} [NormedAddCommGroup X] [NormedSpace ℝ X]
    {freq : ℝ} (hf : 1 ≤ freq) :
    ‖phaseFrequencyScale (X := X) freq‖ ≤ freq := by
  apply opNorm_le_bound _ (zero_le_one.trans hf)
  intro z
  change ‖(z.1,freq*z.2)‖ ≤ freq*‖z‖
  refine norm_prod_le_iff.mpr ⟨(norm_fst_le z).trans ?_,?_⟩
  · simpa only [one_mul] using mul_le_mul_of_nonneg_right hf (norm_nonneg z)
  · rw [norm_mul,Real.norm_of_nonneg (zero_le_one.trans hf)]
    exact mul_le_mul_of_nonneg_left (norm_snd_le z) (zero_le_one.trans hf)

set_option maxHeartbeats 8500000 in
theorem soundResidual_profile_frequency_bound {O : Set SpaceTime} (hO : IsOpen O)
    (N m : ℕ) {freq A C D R S : ℝ} (hf : 1 ≤ freq)
    (hA : 0 ≤ A) (hC : 0 ≤ C) (hD : 0 ≤ D) (hR : 0 ≤ R) (hS : 0 ≤ S)
    {Z : SpaceTime → SoundState} {φ : SpaceTime → ℝ} {V : ℕ → SoundProfile}
    (hZ : ContDiffOn ℝ ∞ Z O) (hφ : ContDiffOn ℝ ∞ φ O)
    (hV : ∀ j ∈ Finset.Icc 1 N, ContDiffOn ℝ ∞ (V j) (O ×ˢ (univ : Set ℝ)))
    {z : SpaceTime} (hz : z ∈ O)
    (hCancel : ∀ k < N, EqOn (soundProfileCoefficient N k Z φ V) 0 (O ×ˢ (univ : Set ℝ)))
    (hGraph : ∀ n, 0 < n → ‖iteratedFDeriv ℝ n (phaseGraph 1 φ) z‖ ≤ D*weight n A R)
    (hCoeff : ∀ k ∈ range (2*N+1), ∀ n,
      ‖iteratedFDeriv ℝ n (soundProfileCoefficient N k Z φ V) (phaseGraph freq φ z)‖ ≤ C*weight n A S) :
    let U (w : SpaceTime) := Z w+∑ j ∈ Finset.Icc 1 N, (freq⁻¹)^j • V j (phaseGraph freq φ w)
    ‖iteratedFDeriv ℝ m (fun w => soundResidual (fun x => (U x).fst) (fun x => (U x).snd) w -
      soundResidual (fun x => (Z x).fst) (fun x => (Z x).snd) w) z‖ ≤
      ((freq⁻¹)^N*freq^m)*((2*N+1:ℕ):ℝ)*(C*weight m A (R*(D*S+2)*Real.exp A)) := by
  intro U
  let L := phaseFrequencyScale (X := SpaceTime) freq
  have hPhase : L ∘ phaseGraph 1 φ = phaseGraph freq φ := by
    funext w
    change (w,freq*(1*φ w)) = (w,freq*φ w)
    rw [one_mul]
  have hO' := hO.prod (isOpen_univ : IsOpen (univ : Set ℝ))
  have hMaps : MapsTo (L ∘ phaseGraph 1 φ) O (O ×ˢ (univ : Set ℝ)) := by
    rw [hPhase]
    exact fun _ hw => ⟨hw,mem_univ _⟩
  have hW (k : ℕ) (hk : k ∈ range (2*N+1)) :
      ‖iteratedFDeriv ℝ m (soundProfileCoefficient N k Z φ V ∘ phaseGraph freq φ) z‖ ≤
        freq^m*(C*weight m A (R*(D*S+2)*Real.exp A)) := by
    rw [← hPhase]
    exact oscillatory_profile_jet_bound hf hA hD hR hS hC L (phaseFrequencyScale_norm hf) hO hO'
      (phaseGraph 1 φ) (soundProfileCoefficient N k Z φ V)
      (contDiffOn_id.prodMk ((contDiffOn_const (c := (1:ℝ))).mul hφ))
      (soundProfileCoefficient_contDiffOn hO N k hZ hφ hV) hMaps hz hGraph
      (fun n => by
        have h := congrFun hPhase z
        rw [show L (phaseGraph 1 φ z) = phaseGraph freq φ z from h]
        exact hCoeff k hk n) m
  refine (soundResidual_profile_jet_remainder hO N m hf hZ hφ hV hz hCancel).trans ?_
  calc
    _ ≤ (freq⁻¹)^N*∑ _k ∈ range (2*N+1), freq^m*(C*weight m A (R*(D*S+2)*Real.exp A)) :=
      mul_le_mul_of_nonneg_left (Finset.sum_le_sum hW)
        (pow_nonneg (inv_nonneg.mpr (zero_le_one.trans hf)) N)
    _ = _ := by simp only [sum_const,card_range,nsmul_eq_mul]; ring

set_option maxHeartbeats 17000000 in
theorem eLpNorm_soundResidual_spatial_frequency_le {O : Set SpaceTime} (hO : IsOpen O)
    (N m : ℕ) {freq A C D R S : ℝ} (hf : 1 ≤ freq)
    (hA : 0 ≤ A) (hC : 0 ≤ C) (hD : 0 ≤ D) (hR : 0 ≤ R) (hS : 0 ≤ S)
    {Z : SpaceTime → SoundState} {φ : SpaceTime → ℝ} {V : ℕ → SoundProfile}
    (hZ : ContDiffOn ℝ ∞ Z O) (hφ : ContDiffOn ℝ ∞ φ O)
    (hV : ∀ j ∈ Finset.Icc 1 N, ContDiffOn ℝ ∞ (V j) (O ×ˢ (univ : Set ℝ)))
    (hCancel : ∀ k < N, EqOn (soundProfileCoefficient N k Z φ V) 0 (O ×ˢ (univ : Set ℝ)))
    (t : ℝ) (μ : Measure Space) (hμ : ∀ᵐ x ∂μ, (t,x) ∈ O) {p : ℝ≥0∞} (hp : 1 ≤ p)
    (spatialWeight : Space → ℝ) (hω : AEStronglyMeasurable spatialWeight μ) :
    let G (x : Space) := (x,φ (t,x))
    let P (k : ℕ) (z : Space × ℝ) := soundProfileCoefficient N k Z φ V ((t,z.1),z.2)
    let L := phaseFrequencyScale (X := Space) freq
    (∀ n, 0 < n → ∀ x, (t,x) ∈ O → ‖iteratedFDeriv ℝ n G x‖ ≤ D*weight n A R) →
    (∀ k ∈ range (2*N+1), ∀ n, AEStronglyMeasurable
      (fun x => spatialWeight x • iteratedFDeriv ℝ n (P k) (L (G x))) μ) →
    (∀ k ∈ range (2*N+1), ∀ n,
      eLpNorm (fun x => spatialWeight x • iteratedFDeriv ℝ n (P k) (L (G x))) p μ ≤
        ENNReal.ofReal (C*weight n A S)) →
    let U (w : SpaceTime) := Z w+∑ j ∈ Finset.Icc 1 N, (freq⁻¹)^j • V j (phaseGraph freq φ w)
    let E (x : Space) := soundResidual (fun w => (U w).fst) (fun w => (U w).snd) (t,x) -
      soundResidual (fun w => (Z w).fst) (fun w => (Z w).snd) (t,x)
    eLpNorm (fun x => spatialWeight x • iteratedFDeriv ℝ m E x) p μ ≤
      ENNReal.ofReal (((freq⁻¹)^N*freq^m)*((2*N+1:ℕ):ℝ)*(C*weight m A (R*(D*S+2)*Real.exp A))) := by
  intro G P L hG mP hP U E
  let O' : Set Space := (fun x => (t,x)) ⁻¹' O
  let Ω := O' ×ˢ (univ : Set ℝ)
  let I := range (2*N+1)
  have hEmbed : ContDiff ℝ ∞ (fun x : Space => (t,x)) := contDiff_const.prodMk contDiff_id
  have hO' : IsOpen O' := hO.preimage hEmbed.continuous
  have hΩ : IsOpen Ω := hO'.prod isOpen_univ
  have hGc : ContDiffOn ℝ ∞ G O' :=
    contDiffOn_id.prodMk (hφ.comp hEmbed.contDiffOn (fun _ hx => hx))
  have hMap : MapsTo (L ∘ G) O' Ω := fun _ hx => ⟨hx,mem_univ _⟩
  have hPc (k : ℕ) : ContDiffOn ℝ ∞ (P k) Ω :=
    (soundProfileCoefficient_contDiffOn hO N k hZ hφ hV).comp
      ((hEmbed.comp contDiff_fst).prodMk contDiff_snd).contDiffOn
      (fun _ hx => ⟨hx.1,mem_univ _⟩)
  have hMeas (k : ℕ) (hk : k ∈ I) :
      AEStronglyMeasurable (fun x => spatialWeight x • iteratedFDeriv ℝ m (P k ∘ L ∘ G) x) μ := by
    have hM : (m : WithTop ℕ∞) ≤ ((⊤ : ℕ∞) : WithTop ℕ∞) := ENat.natCast_le_of_coe_top_le_withTop le_rfl m
    have hWithin := ((hPc k).comp (L.contDiff.comp_contDiffOn hGc) hMap).continuousOn_iteratedFDerivWithin
      hM hO'.uniqueDiffOn
    have h : ContinuousOn (iteratedFDeriv ℝ m (P k ∘ L ∘ G)) O' :=
      hWithin.congr (fun _ hx => (iteratedFDerivWithin_of_isOpen m hO' hx).symm)
    have hMeas := h.aestronglyMeasurable (μ := μ) hO'.measurableSet
    rw [Measure.restrict_eq_self_of_ae_mem (s := O') hμ] at hMeas
    exact hω.smul hMeas
  have hNorm (k : ℕ) (hk : k ∈ I) :
      eLpNorm (fun x => spatialWeight x • iteratedFDeriv ℝ m (P k ∘ L ∘ G) x) p μ ≤
        ENNReal.ofReal (freq^m*(C*weight m A (R*(D*S+2)*Real.exp A))) := by
    have hPae (n : ℕ) : (fun x => spatialWeight x • iteratedFDerivWithin ℝ n (P k) Ω (L (G x))) =ᵐ[μ]
        fun x => spatialWeight x • iteratedFDeriv ℝ n (P k) (L (G x)) := by
      filter_upwards [hμ] with x hx
      have hx' : L (G x) ∈ Ω := hMap (show x ∈ O' from hx)
      rw [iteratedFDerivWithin_of_isOpen n hΩ hx']
    have hEae : (fun x => spatialWeight x • iteratedFDerivWithin ℝ m (P k ∘ L ∘ G) O' x) =ᵐ[μ]
        fun x => spatialWeight x • iteratedFDeriv ℝ m (P k ∘ L ∘ G) x := by
      filter_upwards [hμ] with x hx
      rw [iteratedFDerivWithin_of_isOpen m hO' hx]
    rw [← eLpNorm_congr_ae hEae]
    apply eLpNorm_iteratedFDerivWithin_scaledPhase_le_weight hO'.uniqueDiffOn hΩ.uniqueDiffOn
      hGc (hPc k) μ hμ hp spatialWeight hf hA hC hD hR hS L (phaseFrequencyScale_norm hf) hMap
    · intro n hn x hx
      rw [iteratedFDerivWithin_of_isOpen n hO' hx]
      exact hG n hn x hx
    · exact fun n => (mP k hk n).congr (hPae n).symm
    · intro n
      rw [eLpNorm_congr_ae (hPae n)]
      exact hP k hk n
  have h := eLpNorm_soundResidual_spatialProfile_jet_remainder hO N m hf hZ hφ hV hCancel
    t μ hμ hp spatialWeight hMeas
  refine h.trans ((mul_le_mul' le_rfl (Finset.sum_le_sum hNorm)).trans_eq ?_)
  have hfreq₀ : 0 ≤ freq := zero_le_one.trans hf
  have hTerm₀ : 0 ≤ freq^m*(C*weight m A (R*(D*S+2)*Real.exp A)) := by unfold weight; positivity
  rw [← ENNReal.ofReal_sum_of_nonneg (fun _ _ => hTerm₀),← ENNReal.ofReal_pow (inv_nonneg.mpr hfreq₀),
    ← ENNReal.ofReal_mul (pow_nonneg (inv_nonneg.mpr hfreq₀) _)]
  congr 1
  simp only [I,Finset.sum_const,card_range,nsmul_eq_mul]
  ring

end ChaplyginBlowup.Acoustic
