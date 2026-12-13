import ChaplyginBlowup.SoundProfileInductivePointwise
import ChaplyginBlowup.SoundProfileLongitudinalPolarizationBudget
import ChaplyginBlowup.SoundProfileTransverseSkewMixed
import ChaplyginBlowup.SoundProfilePressureGradientBudget
import ChaplyginBlowup.SoundProfileTransverseOscillatoryBudget

/-! The three terms of the actual transverse source, with the single
derivative loss and the same normalization as the induction input. -/

noncomputable section

open Set Finset MeasureTheory InnerProductSpace
open scoped ContDiff ENNReal RealInnerProductSpace
namespace ChaplyginBlowup.Acoustic

open Ray DerivativeWeight TimeSobolev

set_option maxHeartbeats 18000000 in
theorem exists_profile_transverseSourceComponents_of_precedingProfiles :
    ∃ Cs : ℝ, 0 < Cs ∧
    ∀ {T a r w R α Peak θ : ℝ} (_ : 0 < T) {n : ℕ} (_ : 1 ≤ n) (N : ℕ)
      (v b : SpaceTime → Space) (c : SpaceTime → ℝ) (ell σ : SpaceTime × ℝ → ℝ)
      (M : ℕ → SpaceTime → SoundState) (U : ℕ → SoundProfile) (g : Trace T ℝ)
      (Hv Hb Hc Hi : ℕ → ℝ) (Hm Hu : ℕ → ℕ → ℝ),
      0 ≤ a → 1 ≤ r → 0 ≤ Peak → 0 < θ → θ ≤ 1 →
      (∀ j, 0 ≤ Hv j ∧ 0 ≤ Hb j ∧ 0 ≤ Hc j ∧ 0 ≤ Hi j) →
      (∀ i j, 0 ≤ Hm i j ∧ 0 ≤ Hu i j) →
      let I := Icc (0:ℝ) T
      let S := I ×ˢ (univ : Set Space)
      let Ω := S ×ˢ (univ : Set ℝ)
      let Λ := I ×ˢ (univ : Set (Space × ℝ))
      let L := Finset.Icc 1 n
      let d := transverseLabelAngleAxis
      let r₂ := 2*r
      let J {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E]
          (F : ℝ × (Space × ℝ) → E) (t : I) (j m : ℕ) := profileSlabTimeWordJet d (α*g t)⁻¹ F j t m
      let both {E : Type} [NormedAddCommGroup E] (f : Space × ℝ → E) (D : ℝ) :=
        MemLp f 2 (profileCylinderMeasure w R) ∧ lpNorm f 2 (profileCylinderMeasure w R) ≤ D ∧
        MemLp f ∞ (profileCylinderMeasure 0 R) ∧ lpNorm f ∞ (profileCylinderMeasure 0 R) ≤ D
      let ell' (z : ℝ × (Space × ℝ)) := ell ((z.1,z.2.1),z.2.2)
      let skew (z : ℝ × (Space × ℝ)) := ell' z • velocitySkew v (z.1,z.2.1) (b (z.1,z.2.1))
      let pressure (z : ℝ × (Space × ℝ)) := gradient (fun x => c (z.1,x)*σ ((z.1,x),z.2.2)) z.2.1
      let oscillatory := profileSoundFibre (profileOscillatoryIntegrand T n b M U)
      let inv (z : SpaceTime) := (⟪b z,b z⟫:ℝ)⁻¹
      (∀ t, 0 < α*g t ∧ α*g t ≤ Peak) →
      ContDiffOn ℝ ∞ v S → ContDiffOn ℝ ∞ b S → ContDiffOn ℝ ∞ c S → ContDiffOn ℝ ∞ ell Ω →
      (∀ z ∈ S, b z ≠ 0) →
      (∀ i ∈ L, ContDiffOn ℝ ∞ (M i) S ∧ ContDiffOn ℝ ∞ (U i) Ω ∧
        ∀ z ∈ S, Function.Periodic (fun β => U i (z,β)) (2*Real.pi)) →
      (U n = fun z => (ell z • b z.1,σ z)) →
      ProfileTotalJetBound T v N 0 a r Hv → ProfileTotalJetBound T b N 0 a r Hb → ProfileTotalJetBound T c N 0 a r Hc →
      ProfileTotalJetBound T inv N 0 a r Hi →
      (∀ i ∈ L, ∀ (t : I) j, j ≤ N → ∀ m x,
        ‖orderedWordJet d (profileSlabTimeSlice T (profileSoundFibre (M i ∘ Prod.fst)) j t) x m‖ ≤
          Hm i j*weight (m+j) a r₂) →
      (∀ i ∈ L, ∀ (t : I) j, j ≤ N → ∀ m,
        both (J (profileSoundFibre (U i)) t j m) (Hu i j*weight (m+j) a r₂)) →
      let Hd (k : ℕ) := ∑ j ∈ range (k+1), 3*(Hi j*Hb (k-j))
      let He (k : ℕ) := ∑ j ∈ range (k+1), 3*Hd j*Hu n (k-j)
      let CV (i j : ℕ) := Hm i j+Peak*Hu i j
      let Ks (j : ℕ) := ∑ i ∈ range (j+1), 3*(2*Hv i*Hb (j-i))
      let Sskew (k : ℕ) := ∑ j ∈ range (k+1), 3*Ks j*He (k-j)
      let Sp (k : ℕ) := ∑ j ∈ range (k+1), 3*Hc j*Hu n (k-j)
      let slow (k : ℕ) (ij : ℕ × ℕ) := 18*(∑ j ∈ range (k+1), CV ij.2 j*Hu ij.1 (k-j)) +
         18*(∑ j ∈ range (k+1), Hm ij.1 j*Hu ij.2 (k-j))
      let phase (A : ℝ) (i j : ℕ) := ∑ l ∈ range (j+1), 3*(A*Hb l)*CV i (j-l)
      let angular (k : ℕ) (A : ℝ) (i l : ℕ) := ∑ j ∈ range (k+1), 3*phase A i j*Hu l (k-j)
      let So (k : ℕ) := (∑ ij ∈ profileLevelPairs 1 (n-1) n, slow k ij) +
        (∑ ij ∈ profileLevelPairs 2 (n-1) (n+1), angular k 2 ij.1 ij.2) + angular k 1 n 1
      let out (C : ℕ → ℝ) := ∑ k ∈ range (N+1),
        C k*r₂^(k+1)*Real.exp (Cs*(1+a)*(1+((k+1:ℕ):ℝ))^16*(θ⁻¹)^15)
      let A := a+θ*(1+a)
      ContDiffOn ℝ ∞ oscillatory Λ ∧ 0 ≤ out Sskew ∧ 0 ≤ out Sp ∧ 0 ≤ out So ∧
      ∀ (t : I) j, j ≤ N → ∀ m,
        both (J skew t j m) (out Sskew*weight m A r₂) ∧
        both (J pressure t j m) (out Sp*weight m A r₂) ∧
        both (J oscillatory t j m) (out So*weight m A r₂) := by
  obtain ⟨Cs,hCs,hShift⟩ := lemma_3_4
  refine ⟨Cs,hCs,?_⟩
  intro T a r w R α Peak θ hT n hn N v b c ell σ M U g Hv Hb Hc Hi Hm Hu ha hr hPeak hθ hθ₁ hH hMU
    I S Ω Λ L d r₂ J both ell' skew pressure oscillatory inv hg hv hb hc hell hNz hU hParts hVj hBj hCj hIj hMj hUj
    Hd He CV Ks Sskew Sp slow phase angular So out A
  have hnL : n ∈ L := Finset.mem_Icc.mpr ⟨hn,le_rfl⟩
  have hσ : ContDiffOn ℝ ∞ σ Ω := by
    have h := (hU n hnL).2.1
    rw [hParts] at h
    exact h.snd
  let xy (z : ℝ × (Space × ℝ)) : SpaceTime × ℝ := ((z.1,z.2.1),z.2.2)
  have hxy : ContDiff ℝ ∞ xy := (contDiff_fst.prodMk (contDiff_fst.comp contDiff_snd)).prodMk
    (contDiff_snd.comp contDiff_snd)
  have hell' : ContDiffOn ℝ ∞ ell' Λ := hell.comp hxy.contDiffOn
    (fun z hz => ⟨⟨hz.1,mem_univ z.2.1⟩,mem_univ z.2.2⟩)
  have hloc : 0 ≤ r := zero_le_one.trans hr
  let dual (z : SpaceTime) := inv z • toDual ℝ Space (b z)
  obtain ⟨hDualSmooth,hDual,hDj⟩ := profile_phaseDual_totalJetBound hT b N Hb Hi ha hloc
    (fun j => (hH j).2.1) (fun j => (hH j).2.2.2) hb hNz hBj hIj
  have hr₂ : 1 ≤ r₂ := by dsimp only [r₂]; linarith only [hr]
  have hCV (i j : ℕ) : 0 ≤ CV i j := by dsimp only [CV]; have := (hMU i j).1; have := (hMU i j).2; positivity
  have hKs (j : ℕ) : 0 ≤ Ks j := sum_nonneg fun i _ => by
    have := (hH i).1
    have := (hH (j-i)).2.1
    positivity
  have hHd (k : ℕ) : 0 ≤ Hd k := sum_nonneg fun j _ => by
    have := (hH j).2.2.2
    have := (hH (k-j)).2.1
    positivity
  have hHe (k : ℕ) : 0 ≤ He k := sum_nonneg fun j _ => by
    have := hHd j
    have := (hMU n (k-j)).2
    positivity
  have hSskew (j : ℕ) : 0 ≤ Sskew j := sum_nonneg fun i _ => by have := hKs i; have := hHe (j-i); positivity
  have hSp (j : ℕ) : 0 ≤ Sp j := sum_nonneg fun i _ => by have := (hH i).2.2.1; have := (hMU n (j-i)).2; positivity
  have hSo (k : ℕ) : 0 ≤ So k := by
    have hSl (ij : ℕ × ℕ) : 0 ≤ slow k ij := add_nonneg (mul_nonneg (by norm_num)
      (sum_nonneg fun j _ => mul_nonneg (hCV _ _) (hMU _ _).2))
      (mul_nonneg (by norm_num) (sum_nonneg fun j _ => mul_nonneg (hMU _ _).1 (hMU _ _).2))
    have hp (A : ℝ) (hA : 0 ≤ A) (i j : ℕ) : 0 ≤ phase A i j := sum_nonneg fun l _ => by
      have := hCV i (j-l)
      have := (hH l).2.1
      positivity
    have hAng (A : ℝ) (hA : 0 ≤ A) (i l : ℕ) : 0 ≤ angular k A i l := sum_nonneg fun j _ => by
      have := hp A hA i j
      have := (hMU l (k-j)).2
      positivity
    exact add_nonneg (add_nonneg (sum_nonneg fun ij _ => hSl ij)
      (sum_nonneg fun ij _ => hAng 2 (by norm_num) ij.1 ij.2)) (hAng 1 zero_le_one n 1)
  have hOut (C : ℕ → ℝ) (hC : ∀ k, 0 ≤ C k) : 0 ≤ out C := sum_nonneg fun k _ => by
    have := hC k
    have := zero_le_one.trans hr₂
    positivity
  have hAbsorb (C : ℕ → ℝ) (hC : ∀ k, 0 ≤ C k) (k : ℕ) (hk : k ≤ N) (m : ℕ) :
      C k*weight (m+k+1) a r₂ ≤ out C*weight m A r₂ := by
    let bound (i : ℕ) := C i*r₂^(i+1)*Real.exp (Cs*(1+a)*(1+((i+1:ℕ):ℝ))^16*(θ⁻¹)^15)
    have hSum : bound k ≤ out C := single_le_sum (f := bound) (fun i _ => by
      dsimp only [bound]; have := hC i; have := zero_le_one.trans hr₂; positivity)
      (mem_range.mpr (Nat.lt_succ_of_le hk))
    have hW := (hShift m (k+1) a 0 r₂ θ ha le_rfl hr₂ hθ hθ₁).1
    rw [zero_mul, Real.exp_zero, one_mul, add_zero, ← Nat.add_assoc] at hW
    refine (mul_le_mul_of_nonneg_left hW (hC k)).trans ?_
    calc
      _ = bound k*weight m A r₂ := by dsimp only [bound]; ring
      _ ≤ _ := mul_le_mul_of_nonneg_right hSum (by unfold weight; have := zero_le_one.trans hr₂; positivity)
  have hMf (i : ℕ) (hi : i ∈ L) (t : I) (j : ℕ) (hj : j ≤ N) (m : ℕ) (x : Space × ℝ) :
      ‖profileSlabTimeWordJet d (1:ℝ) (profileSoundFibre (M i ∘ Prod.fst)) j t m x‖ ≤ Hm i j*weight (m+j) a r₂ := by
    simpa only [profileSlabTimeWordJet,one_smul] using hMj i hi t j hj m x
  have hFull (i : ℕ) (hi : i ∈ L) (t : I) (j : ℕ) (hj : j ≤ N) (m : ℕ) :=
    profile_completed_mixedPointwise_le_of_split hT (M i) (U i) t j m (α*g t) (hg t).1 (hg t).2
      (hMU i j).2 (zero_le_one.trans hr₂) (hU i hi).1 (hU i hi).2.1 (hU i hi).2.2 (hMf i hi t j hj m)
      (hUj i hi t j hj m).2.2.1 (hUj i hi t j hj m).2.2.2
  have hSource {p : ℝ≥0∞} (hp : 1 ≤ p) {ν : Measure (Space × ℝ)}
      (hUn : ∀ i ∈ L, ∀ (t : I) j, j ≤ N → ∀ m,
        MemLp (J (profileSoundFibre (U i)) t j m) p ν ∧ lpNorm (J (profileSoundFibre (U i)) t j m) p ν ≤
          Hu i j*weight (m+j) a r₂)
      (t : I) (k : ℕ) (hk : k ≤ N) (m : ℕ) :
      ContDiffOn ℝ ∞ oscillatory Λ ∧
      (MemLp (J skew t k m) p ν ∧ lpNorm (J skew t k m) p ν ≤ out Sskew*weight m A r₂) ∧
      (MemLp (J pressure t k m) p ν ∧ lpNorm (J pressure t k m) p ν ≤ out Sp*weight m A r₂) ∧
      (MemLp (J oscillatory t k m) p ν ∧ lpNorm (J oscillatory t k m) p ν ≤ out So*weight m A r₂) := by
    have hVk : ProfileTotalJetBound T v k 0 a r Hv := fun t j hj => hVj t j (hj.trans hk)
    have hBk : ProfileTotalJetBound T b k 0 a r Hb := fun t j hj => hBj t j (hj.trans hk)
    have hEn (j : ℕ) (hj : j ≤ N) (l : ℕ) := (profile_longitudinalScalar_mixedWord_le_of_dual
      hT hp b dual (U n) ell σ t l j (α*g t)⁻¹ Hd (Hu n) ha hloc hHd (fun j => (hMU n j).2)
      hDualSmooth (hU n hnL).2.1 hDual hParts (fun s i hi => hDj s i (hi.trans hj))
      (fun i hi l _ => hUn n hnL t i (hi.trans hj) l)).2
    have hs := profile_transverseSkew_measuredMixedWord_le_totalWeight hT hp v b ell' t k m 0 0 0
      (α*g t)⁻¹ Hv Hb He ha hloc (fun j => (hH j).1) (fun j => (hH j).2.1) hHe
      hv hb hell' hVk hBk (fun j hj s _ => by simpa only [Nat.add_zero] using hEn j (hj.trans hk) s)
    have hsound (j : ℕ) (hj : j ≤ k) (l : ℕ) :
        MemLp (J (fun z => σ (xy z)) t j l) p ν ∧
        lpNorm (J (fun z => σ (xy z)) t j l) p ν ≤ Hu n j*weight (l+j) a r₂ := by
      have h1 := hUn n hnL t j (hj.trans hk) l
      have h2 := profile_soundSpeed_mixedWord_le_of_profile hT (U n) (hU n hnL).2.1 t j l (α*g t)⁻¹ p ν h1.1
      have hMem := h2.1
      have hNorm := h2.2.trans h1.2
      rw [hParts] at hMem hNorm
      exact ⟨hMem,hNorm⟩
    have hCpoint := hCj.labelAngleLift hT hloc (fun j => (hH j).2.2.1) hc
    have hPbud := profile_pressureGradient_mixedWord_le_totalWeight hT hp c σ t m k 0 0 (α*g t)⁻¹
      ha (zero_le_one.trans hr₂) Hc (Hu n) hc hσ (fun j _ => (hH j).2.2.1) (fun j _ => (hMU n j).2)
      (fun j hj l _ x => by
        change ‖orderedWordJet transverseLabelAngleAxis
          (fun y : Space × ℝ => iteratedDerivWithin j (fun s => c (s,y.1)) I t) x l‖ ≤ Hc j*weight (l+j+0) a (2*r)
        rw [Nat.add_zero]
        exact hCpoint t j (hj.trans hk) x l)
      (fun j hj l _ => by simpa only [Nat.add_zero] using hsound j hj l)
    have hBpoint := hBj.labelAngleLift hT hloc (fun j => (hH j).2.1) hb
    have ho := profileOscillatoryIntegrand_mixedWord_le_totalWeight hT hp hn b M U t m k 0 0 (α*g t)⁻¹
      ha (zero_le_one.trans hr₂) Hb CV Hm Hu hb (fun i hi => ⟨(hU i hi).1,(hU i hi).2.1⟩)
      (fun j _ => (hH j).2.1) (fun i _ j _ => ⟨hCV i j,(hMU i j).1,(hMU i j).2⟩)
      (fun j hj l _ x => hBpoint t j (hj.trans hk) x l)
      (fun i hi j hj l _ x => by simpa only [Nat.add_zero] using hFull i hi t j (hj.trans hk) l x)
      (fun i hi j hj l _ x => by simpa only [Nat.add_zero] using hMj i hi t j (hj.trans hk) l x)
      (fun i hi j hj l _ => by simpa only [Nat.add_zero] using hUn i hi t j (hj.trans hk) l)
    have hPress : lpNorm (J pressure t k m) p ν ≤ Sp k*weight (m+k+1) a r₂ := by
      simpa only [Nat.add_zero,show m+1+k = m+k+1 by omega] using hPbud.2
    exact ⟨ho.1,⟨hs.2.1,hs.2.2.trans (hAbsorb Sskew hSskew k hk m)⟩,
      ⟨hPbud.1,hPress.trans (hAbsorb Sp hSp k hk m)⟩,
      ⟨ho.2.1,ho.2.2.trans (hAbsorb So hSo k hk m)⟩⟩
  have hTwo := hSource (p := 2) (ν := profileCylinderMeasure w R) (by norm_num)
    (fun i hi t j hj m => ⟨(hUj i hi t j hj m).1,(hUj i hi t j hj m).2.1⟩)
  have hTop := hSource (p := ⊤) (ν := profileCylinderMeasure 0 R) le_top
    (fun i hi t j hj m => (hUj i hi t j hj m).2.2)
  let t₀ : I := ⟨0,le_rfl,hT.le⟩
  refine ⟨(hTwo t₀ 0 (Nat.zero_le N) 0).1,hOut _ hSskew,hOut _ hSp,hOut _ hSo,?_⟩
  intro t j hj m
  obtain ⟨_,hs₂,hp₂,ho₂⟩ := hTwo t j hj m
  obtain ⟨_,hsTop,hpTop,hoTop⟩ := hTop t j hj m
  exact ⟨⟨hs₂.1,hs₂.2,hsTop.1,hsTop.2⟩,⟨hp₂.1,hp₂.2,hpTop.1,hpTop.2⟩,⟨ho₂.1,ho₂.2,hoTop.1,hoTop.2⟩⟩

end ChaplyginBlowup.Acoustic
