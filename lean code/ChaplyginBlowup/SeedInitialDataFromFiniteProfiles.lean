import ChaplyginBlowup.SeedInitialProfileSobolev
import ChaplyginBlowup.SeedInitialDensitySeries
import ChaplyginBlowup.SeedCorrectedInitialSobolev
import ChaplyginBlowup.SoundProfileExpansion

/-! Read the approximate seed's velocity and physical density at the
initial phase, in the Fourier norm used by the statement of Theorem 1.1. -/

noncomputable section

open Set MeasureTheory ContinuousLinearMap
open scoped ContDiff ENNReal

namespace ChaplyginBlowup.Seed

open Acoustic Sobolev

set_option maxHeartbeats 20000000 in
theorem exists_seed_initialData_fourier_of_finiteProfiles {p s : ℝ}
    (hp : 0 < p) (hs : 0 < s) (m : ℕ) (hsm : s < m) :
    ∃ C : ℝ, 0 < C ∧ ∀ {T : ℝ}, 0 ≤ T → ∀ {freq Bv Bc : ℝ}, 1 ≤ freq → 0 ≤ Bv → 0 ≤ Bc →
      ∀ (N : ℕ) (Z : SpaceTime → SoundState) (φ : SpaceTime → ℝ) (V : ℕ → SoundProfile)
        {K : Set Space}, IsCompact K →
      let I := Icc (0:ℝ) T
      let Ω := (I ×ˢ (univ : Set Space)) ×ˢ (univ : Set ℝ)
      let J (i : ℕ) := Finset.Icc i N
      let ν := (volume : Measure Space).prod (volume.restrict (Ioc (0:ℝ) p))
      let F (j : ℕ) (z : Space × ℝ) := V j ((0,z.1),z.2)
      let U (z : SpaceTime) := Z z+∑ j ∈ J 1, (freq⁻¹)^j • V j (phaseGraph freq φ z)
      (∀ x, φ (0,x) = x 0) → (∀ x, (Z (0,x)).snd = 1) →
      (∀ x θ, (F 1 (x,θ)).snd = 0) →
      (∀ j ∈ J 1, ContDiffOn ℝ ∞ (V j) Ω ∧
        (∀ x, Function.Periodic (fun θ => F j (x,θ)) p) ∧
        ∀ x θ, x ∉ K → F j (x,θ) = 0) →
      (∀ j ∈ J 1, ∀ (i : Fin 3) n, n ≤ m+1 →
        eLpNorm (iteratedFDeriv ℝ n (fun y => (F j y).fst i)) 2 ν ≤ ENNReal.ofReal Bv) →
      (∀ j ∈ J 2, ∀ n ≤ m+1, (∀ y, ‖iteratedFDeriv ℝ n (fun y => (F j y).snd) y‖ ≤ Bc) ∧
        eLpNorm (iteratedFDeriv ℝ n (fun y => (F j y).snd)) 2 ν ≤ ENNReal.ofReal Bc) →
      ((J 2).card:ℝ)*Bc*(freq⁻¹)^2 ≤ 1/2 →
      (∀ i : Fin 3, HasNormAtMost s (fun x => (U (0,x)).fst i-(Z (0,x)).fst i)
        (C*((J 1).card:ℝ)*Bv*freq^(s-1))) ∧
      HasNormAtMost s (fun x => (U (0,x)).snd-1) (C*((J 2).card:ℝ)*Bc*freq^(s-2)) ∧
      HasNormAtMost s (fun x => ((U (0,x)).snd)⁻¹-1) (C*((J 2).card:ℝ)*Bc*freq^(s-2)) := by
  obtain ⟨Cv,hCv,hVelocity⟩ := exists_seedInitial_profileSeriesHs_le hp hs m hsm
  obtain ⟨Cc,hCc,hDensity⟩ := exists_seedInitial_densitySeriesHs_le hp hs m hsm
  let C := max Cv Cc
  refine ⟨C,hCv.trans_le (le_max_left _ _),?_⟩
  intro T hT freq Bv Bc hfreq hBv hBc N Z φ V K hK I Ω J ν F U hφ hZ hV1 hV hVb hCb hSmall
  have hfreq₀ : 0 < freq := zero_lt_one.trans_le hfreq
  have hJ : J 2 ⊆ J 1 := fun j hj => Finset.mem_Icc.mpr
    ⟨(by decide : 1 ≤ 2).trans (Finset.mem_Icc.mp hj).1,(Finset.mem_Icc.mp hj).2⟩
  have hFS (j : ℕ) (hj : j ∈ J 1) : ContDiff ℝ ∞ (F j) := by
    have hE : ContDiff ℝ ∞ (fun y : Space × ℝ => (((0:ℝ),y.1),y.2)) :=
      (contDiff_const.prodMk contDiff_fst).prodMk contDiff_snd
    exact contDiffOn_univ.mp ((hV j hj).1.comp hE.contDiffOn
      (fun y _ => ⟨⟨⟨le_rfl,hT⟩,mem_univ y.1⟩,mem_univ y.2⟩))
  let Γ (x : Space) := (x,freq*x 0)
  have hΓ : ContDiff ℝ ∞ Γ :=
    contDiff_id.prodMk (contDiff_const.mul (EuclideanSpace.proj 0 : Space →L[ℝ] ℝ).contDiff)
  let scale (j : ℕ) := (freq⁻¹)^j
  constructor
  · intro i
    let P : SoundState →L[ℝ] ℝ := (EuclideanSpace.proj i).comp (fst ℝ Space ℝ)
    let H (j : ℕ) (y : Space × ℝ) := if j ∈ J 1 then P (F j y) else 0
    have hH (j : ℕ) : ContDiff ℝ ∞ (H j) := by
      by_cases hj : j ∈ J 1
      · simpa only [H,if_pos hj,Function.comp_def] using P.contDiff.comp (hFS j hj)
      · simpa only [H,if_neg hj] using (contDiff_const (c := (0:ℝ)))
    have hHp (j : ℕ) (x : Space) : Function.Periodic (fun θ => H j (x,θ)) p := by
      intro θ
      by_cases hj : j ∈ J 1
      · simpa only [H,if_pos hj] using congrArg P ((hV j hj).2.1 x θ)
      · simp only [H,if_neg hj]
    have hHoff (j : ℕ) (x : Space) (θ : ℝ) (hx : x ∉ K) : H j (x,θ) = 0 := by
      by_cases hj : j ∈ J 1
      · simp only [H,if_pos hj,(hV j hj).2.2 x θ hx,map_zero]
      · simp only [H,if_neg hj]
    let S (x : Space) := ∑ j ∈ J 1, scale j*H j (Γ x)
    have hSc : ContDiff ℝ ∞ S := ContDiff.sum (fun j _ => contDiff_const.mul ((hH j).comp hΓ))
    have hSsupp : HasCompactSupport S := by
      apply hK.of_isClosed_subset (isClosed_tsupport _)
      apply closure_minimal _ hK.isClosed
      intro x hx
      by_contra h
      exact hx (Finset.sum_eq_zero fun j _ => by rw [hHoff j x (freq*x 0) h,mul_zero])
    have hN := hVelocity hfreq hBv 1 N H hH hHp (fun j => ⟨K,hK,hHoff j⟩)
      (fun j hj n hn => by
        have hEq : H j = fun y => (F j y).fst i := by
          funext y
          change (if j ∈ J 1 then P (F j y) else 0) = _
          rw [if_pos hj]
          rfl
        rw [hEq]
        exact hVb j hj i n hn)
    have he : (fun x => (U (0,x)).fst i-(Z (0,x)).fst i) = S := by
      funext x
      change P (Z (0,x)+∑ j ∈ J 1, scale j • V j (phaseGraph freq φ (0,x)))-P (Z (0,x)) = S x
      rw [map_add,map_sum,add_sub_cancel_left]
      apply Finset.sum_congr rfl
      intro j hj
      simp only [map_smul,smul_eq_mul,H,if_pos hj,F,Γ,phaseGraph,hφ]
    rw [he]
    have hB₀ : 0 ≤ C*((J 1).card:ℝ)*Bv*freq^(s-1) := by
      exact mul_nonneg (mul_nonneg (mul_nonneg (hCv.le.trans (le_max_left _ _)) (Nat.cast_nonneg _)) hBv)
        (Real.rpow_nonneg hfreq₀.le _)
    apply hasNormAtMost_of_compact_hsSq_half_le hB₀ hSc hSsupp
    refine hN.trans (ENNReal.ofReal_le_ofReal ?_)
    simp only [Nat.cast_one]
    change ((J 1).card:ℝ)*(Cv*Bv*freq^(s-1)) ≤ _
    calc
      _ = Cv*((J 1).card:ℝ)*Bv*freq^(s-1) := by ring
      _ ≤ _ := mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right
        (mul_le_mul_of_nonneg_right (le_max_left _ _) (Nat.cast_nonneg _)) hBv) (Real.rpow_nonneg hfreq₀.le _)
  · let G (j : ℕ) (y : Space × ℝ) := (F j y).snd
    let q (y : Space × ℝ) := ∑ j ∈ J 2, scale j*G j y
    let f (x : Space) := (1+q (Γ x))⁻¹-1
    have hG (j : ℕ) (hj : j ∈ J 2) : ContDiff ℝ ∞ (G j) := (hFS j (hJ hj)).snd
    have hqC : ContDiff ℝ ∞ q := ContDiff.sum (fun j hj => contDiff_const.mul (hG j hj))
    have hOff (x : Space) (hx : x ∉ K) (θ : ℝ) : q (x,θ) = 0 :=
      Finset.sum_eq_zero (fun j hj => by simp only [G,(hV j (hJ hj)).2.2 x θ hx,Prod.snd_zero,mul_zero])
    have hAbs (y : Space × ℝ) : |q y| ≤ (1:ℝ)/2 := by
      change |∑ j ∈ J 2, scale j*G j y| ≤ _
      apply le_trans (Finset.abs_sum_le_sum_abs _ _)
      calc
        _ ≤ ∑ j ∈ J 2, (freq⁻¹)^2*Bc := by
          apply Finset.sum_le_sum
          intro j hj
          have hG₀ : |G j y| ≤ Bc := by
            simpa only [norm_iteratedFDeriv_zero,Real.norm_eq_abs] using
              (hCb j hj 0 (Nat.zero_le _)).1 y
          change |(freq⁻¹)^j*G j y| ≤ _
          rw [abs_mul,abs_of_nonneg (pow_nonneg (inv_nonneg.mpr hfreq₀.le) _)]
          exact mul_le_mul (pow_le_pow_of_le_one (inv_nonneg.mpr hfreq₀.le) (inv_le_one_of_one_le₀ hfreq)
            (Finset.mem_Icc.mp hj).1) hG₀ (abs_nonneg _) (sq_nonneg _)
        _ = ((J 2).card:ℝ)*Bc*(freq⁻¹)^2 := by rw [Finset.sum_const,nsmul_eq_mul]; ring
        _ ≤ _ := hSmall
    have hfc : ContDiff ℝ ∞ f := by
      refine ((contDiff_const.add (hqC.comp hΓ)).inv (fun x => ?_)).sub contDiff_const
      have hh := (abs_le.mp (hAbs (Γ x))).1
      exact (show 0 < 1+q (Γ x) by linarith only [hh]).ne'
    have hfS : HasCompactSupport f := by
      apply hK.of_isClosed_subset (isClosed_tsupport _)
      apply closure_minimal _ hK.isClosed
      intro x hx
      by_contra hn
      exact hx (by simp only [f,Γ,hOff x hn,add_zero,inv_one,sub_self])
    have hCdata := hDensity hfreq hBc N G hK
      hG (fun j hj x θ => congrArg Prod.snd ((hV j (hJ hj)).2.1 x θ))
      (fun j hj x θ hx => congrArg Prod.snd ((hV j (hJ hj)).2.2 x θ hx))
      (fun j hj n hn => hCb j hj n hn) hSmall
    have hEq (x : Space) : (U (0,x)).snd = 1+q (Γ x) := by
      change (snd ℝ Space ℝ) (Z (0,x)+∑ j ∈ J 1, scale j • V j (phaseGraph freq φ (0,x))) = _
      rw [map_add,map_sum]
      change (Z (0,x)).snd+∑ j ∈ J 1, snd ℝ Space ℝ (scale j • V j (phaseGraph freq φ (0,x))) = _
      rw [hZ]
      congr 1
      symm
      calc
        q (Γ x) = ∑ j ∈ J 1, scale j*G j (Γ x) := by
          apply Finset.sum_subset hJ
          intro j hj hnot
          have hj' : j = 1 := by
            have h := Finset.mem_Icc.mp hj
            by_contra hn
            exact hnot (Finset.mem_Icc.mpr ⟨by omega,h.2⟩)
          subst j
          simp only [G,Γ,hV1,mul_zero]
        _ = _ := by
          apply Finset.sum_congr rfl
          intro j _
          simp only [map_smul,smul_eq_mul,G,F,Γ,phaseGraph,hφ]
          rfl
    simp_rw [hEq]
    constructor
    · let H (j : ℕ) (y : Space × ℝ) := if j ∈ J 2 then G j y else 0
      have hSm (j : ℕ) : ContDiff ℝ ∞ (H j) := by
        by_cases hj : j ∈ J 2
        · simpa only [H,if_pos hj] using hG j hj
        · simpa only [H,if_neg hj] using (contDiff_const (c := (0:ℝ)))
      have hPer (j : ℕ) (x : Space) : Function.Periodic (fun θ => H j (x,θ)) p := by
        by_cases hj : j ∈ J 2
        · exact fun θ => by simpa only [H,if_pos hj,G] using congrArg Prod.snd ((hV j (hJ hj)).2.1 x θ)
        · intro θ; simp only [H,if_neg hj]
      have hSup (j : ℕ) (x : Space) (θ : ℝ) (hx : x ∉ K) : H j (x,θ) = 0 := by
        by_cases hj : j ∈ J 2
        · simpa only [H,if_pos hj,G,Prod.snd_zero] using congrArg Prod.snd ((hV j (hJ hj)).2.2 x θ hx)
        · simp only [H,if_neg hj]
      have hN := hVelocity hfreq hBc 2 N H hSm hPer (fun j => ⟨K,hK,hSup j⟩)
        (fun j hj k hk => by
          have hj' : j ∈ J 2 := hj
          simpa only [H,if_pos hj',G] using (hCb j hj' k hk).2)
      have hTrace : (fun x => ∑ j ∈ Finset.Icc 2 N, (freq⁻¹)^j*H j (x,freq*x 0)) = q ∘ Γ := by
        funext x
        exact Finset.sum_congr rfl (fun j hj => by simp only [H,if_pos hj,q,Γ,scale,Function.comp_apply])
      rw [hTrace] at hN
      simp only [add_sub_cancel_left]
      have hsupp : HasCompactSupport (q ∘ Γ) := by
        apply hK.of_isClosed_subset (isClosed_tsupport _)
        exact closure_minimal (fun x hx => by_contra fun hn => hx (hOff x hn (freq*x 0))) hK.isClosed
      apply hasNormAtMost_of_compact_hsSq_half_le (f := q ∘ Γ) (by
        exact mul_nonneg (mul_nonneg (mul_nonneg (hCv.le.trans (le_max_left _ _)) (Nat.cast_nonneg _)) hBc)
          (Real.rpow_nonneg hfreq₀.le _)) (hqC.comp hΓ) hsupp
      refine hN.trans (ENNReal.ofReal_le_ofReal ?_)
      simp only [Nat.cast_ofNat]
      change ((J 2).card:ℝ)*(Cv*Bc*freq^(s-2)) ≤ _
      calc
        _ = Cv*((J 2).card:ℝ)*Bc*freq^(s-2) := by ring
        _ ≤ _ := mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right
          (mul_le_mul_of_nonneg_right (le_max_left _ _) (Nat.cast_nonneg _)) hBc) (Real.rpow_nonneg hfreq₀.le _)
    · apply hasNormAtMost_of_compact_hsSq_half_le (f := f) (by
        exact mul_nonneg (mul_nonneg (mul_nonneg (hCc.le.trans (le_max_right _ _)) (Nat.cast_nonneg _)) hBc)
          (Real.rpow_nonneg hfreq₀.le _)) hfc hfS
      refine hCdata.trans (ENNReal.ofReal_le_ofReal ?_)
      simpa only [mul_assoc] using mul_le_mul_of_nonneg_right (le_max_right Cv Cc)
        (mul_nonneg (mul_nonneg (Nat.cast_nonneg _) hBc) (Real.rpow_nonneg hfreq₀.le (s-2)))

end ChaplyginBlowup.Seed
