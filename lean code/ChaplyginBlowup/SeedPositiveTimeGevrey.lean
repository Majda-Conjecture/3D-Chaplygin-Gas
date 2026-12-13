import ChaplyginBlowup.SeedPositiveTimeRecursion
import ChaplyginBlowup.SeedGevreySpatialProducts

/-! With the prepared first time derivative, the physical time recurrence
preserves the quadratic amplitude at every fixed positive time order. -/

noncomputable section

open Set Finset MeasureTheory
open scoped ContDiff

namespace ChaplyginBlowup.Seed

open Acoustic

set_option maxHeartbeats 15000000 in
theorem exists_soundSlab_positiveTimeGevrey (B : ℕ) {M A R : ℝ}
    (hM : 0 < M) (hA : 0 < A) (hR : 0 < R) :
    ∃ C Q : ℝ, 0 < C ∧ 0 < Q ∧
      ∀ {T δ : ℝ} (hT : 0 < T), 0 ≤ δ → δ ≤ 1 →
        let I := Icc (0:ℝ) T
        let S := I ×ˢ (univ : Set Space)
        ∀ (Z : SpaceTime → AcousticFibre), ContDiffOn ℝ ∞ Z S →
          EqOn (fun z => fderivWithin ℝ Z S z (1,0))
            (fun z => ∑ i : Fin 3, soundPrincipal (axis i) (Z z)
              (fderivWithin ℝ Z S z (0,axis i))) S →
          (∀ t : I, SpatialGevreyL2 (fun x => Z (t,x)-soundRest) M R) →
          (∀ t : I, SpatialGevreyL2 (fun x => soundSlabTimeJet S Z 1 (t,x)) (A*δ) R) →
          ∀ k : ℕ, 0 < k → k ≤ B+1 → ∀ t : I,
            SpatialGevreyL2 (fun x => soundSlabTimeJet S Z k (t,x)) (C*δ) Q := by
  induction B with
  | zero =>
    refine ⟨A,R,hA,hR,?_⟩
    intro T δ hT _ _ I S Z hZ hEq hState hFirst k hk hk' t
    have he : k = 1 := by omega
    exact he ▸ hFirst t
  | succ B ih =>
    obtain ⟨C,Q,hC,hQ,hOld⟩ := ih
    obtain ⟨s,hs,hEmbed⟩ := exists_SpatialGevreySup_of_L2 (F := AcousticFibre)
    let K := M+C
    let q := R+Q
    let d := 4*q*K
    let a := s*(1+8*q+(4*q)^2*4)*K
    let p := ‖soundRest‖+a
    let H (i : Fin 3) := ‖soundPrincipal (axis i)‖*(p*d+a*d)
    let P := ∑ i : Fin 3, ∑ j ∈ range (B+1), (B.choose j:ℝ)*H i
    have hK : 0 < K := add_pos hM hC
    have hq : 0 < q := add_pos hR hQ
    have hd : 0 ≤ d := by dsimp only [d]; positivity
    have ha : 0 ≤ a := by dsimp only [a]; positivity
    have hp : 0 ≤ p := add_nonneg (norm_nonneg _) ha
    have hH (i : Fin 3) : 0 ≤ H i :=
      mul_nonneg (norm_nonneg (soundPrincipal (axis i)))
        (add_nonneg (mul_nonneg hp hd) (mul_nonneg ha hd))
    have hP : 0 ≤ P := sum_nonneg fun i _ => sum_nonneg fun j _ =>
      mul_nonneg (Nat.cast_nonneg _) (hH i)
    refine ⟨K+P,8*q,add_pos_of_pos_of_nonneg hK hP,mul_pos (by norm_num) hq,?_⟩
    intro T δ hT hδ hδ' I S Z hZ hEq hState hFirst k hk hk' t
    let J (j : ℕ) (x : Space) := soundSlabTimeJet S Z j (t,x)
    let W (x : Space) := Z (t,x)-soundRest
    have hJ (j : ℕ) : ContDiff ℝ ∞ (J j) := soundSlabTimeJet_slice_smooth hT hZ j t
    have hW : ContDiff ℝ ∞ W := (hJ 0).sub contDiff_const
    have hW₀ : SpatialGevreyL2 W K q :=
      spatialGevreyL2_mono hM.le hR.le (le_add_of_nonneg_right hC.le) (le_add_of_nonneg_right hQ.le)
        (hState t)
    have hPos (j : ℕ) (hj₀ : 0 < j) (hj : j ≤ B+1) : SpatialGevreyL2 (J j) (K*δ) q :=
      spatialGevreyL2_mono (mul_nonneg hC.le hδ) hQ.le
        (mul_le_mul_of_nonneg_right (le_add_of_nonneg_left hM.le) hδ)
        (le_add_of_nonneg_left hR.le) (hOld hT hδ hδ' Z hZ hEq hState hFirst j hj₀ hj t)
    have hEarly : 4*q ≤ 8*q := by linarith only [hq]
    change SpatialGevreyL2 (J k) ((K+P)*δ) (8*q)
    by_cases hk₁ : k ≤ B+1
    · exact spatialGevreyL2_mono (mul_nonneg hK.le hδ) hq.le
        (mul_le_mul_of_nonneg_right (le_add_of_nonneg_right hP) hδ)
        (by linarith only [hq]) (hPos k hk hk₁)
    have hk₂ : k = B+2 := by omega
    rw [hk₂]
    have hDeriv (i : Fin 3) (j : ℕ) : ContDiff ℝ ∞ (directional (axis i) (J j)) :=
      contDiffOn_univ.mp (directional_contDiffOn isOpen_univ _ (hJ j).contDiffOn)
    have hPosDir (i : Fin 3) (j : ℕ) (h₀ : 0 < j) (h₁ : j ≤ B+1) :
        SpatialGevreyL2 (directional (axis i) (J j)) (d*δ) (4*q) := by
      have h := SpatialGevreyL2.directional (hJ j) (mul_nonneg hK.le hδ) hq.le (hPos j h₀ h₁) i
      convert h using 1 <;> dsimp only [d] <;> ring
    have hPosSup (j : ℕ) (h₀ : 0 < j) (h₁ : j ≤ B+1) :
        SpatialGevreySup (J j) (a*δ) (4*q) := by
      have h := hEmbed (mul_nonneg hK.le hδ) hq.le (hJ j) (hPos j h₀ h₁)
      convert h using 1 <;> first | rfl | (dsimp only [a]; ring)
    have hDir (i : Fin 3) (j : ℕ) (hj : j ≤ B+1) :
        SpatialGevreyL2 (directional (axis i) (J j)) d (4*q) := by
      by_cases hz : j = 0
      · subst j
        have he : directional (axis i) (J 0) = directional (axis i) W := by
          funext x
          change fderiv ℝ (fun y => Z (t,y)) x (axis i) =
            fderiv ℝ (fun y => Z (t,y)-soundRest) x (axis i)
          rw [fderiv_sub_const]
        rw [he]
        exact SpatialGevreyL2.directional hW hK.le hq.le hW₀ i
      · exact spatialGevreyL2_mono (mul_nonneg hd hδ) (by positivity)
          (mul_le_of_le_one_right hd hδ') le_rfl (hPosDir i j (Nat.pos_of_ne_zero hz) hj)
    have hSup (j : ℕ) (hj : j ≤ B+1) : SpatialGevreySup (J j) p (4*q) := by
      by_cases hz : j = 0
      · subst j
        have he : (fun x => soundRest+W x) = J 0 := by
          funext x
          change soundRest+(Z (t,x)-soundRest) = Z (t,x)
          abel
        rw [← he]
        exact (hEmbed hK.le hq.le hW hW₀).add_const hW (by positivity) soundRest
      · intro l x
        refine (hPosSup j (Nat.pos_of_ne_zero hz) hj l x).trans (mul_le_mul_of_nonneg_right
          (mul_le_mul_of_nonneg_right ?_ (pow_nonneg (by positivity : 0 ≤ 4*q) _)) (sq_nonneg _))
        exact (mul_le_of_le_one_right ha hδ').trans (le_add_of_nonneg_left (norm_nonneg _))
    let L (i : Fin 3) (j : ℕ) (x : Space) :=
      soundPrincipal (axis i) (J j x) (directional (axis i) (J (B-j+1)) x)
    let U (i : Fin 3) (j : ℕ) (x : Space) :=
      soundPrincipal (axis i) (J (B-j+1) x) (directional (axis i) (J j) x)
    have hL (i : Fin 3) (j : ℕ) : ContDiff ℝ ∞ (L i j) :=
      ((soundPrincipal (axis i)).contDiff.comp (hJ j)).clm_apply (hDeriv i (B-j+1))
    have hU (i : Fin 3) (j : ℕ) : ContDiff ℝ ∞ (U i j) :=
      ((soundPrincipal (axis i)).contDiff.comp (hJ (B-j+1))).clm_apply (hDeriv i j)
    let F (i : Fin 3) (j : ℕ) (x : Space) := B.choose j • (L i j x+U i j x)
    have hF (i : Fin 3) (j : ℕ) : ContDiff ℝ ∞ (F i j) := by
      simpa only [F,Nat.cast_smul_eq_nsmul] using ((hL i j).add (hU i j)).const_smul (B.choose j:ℝ)
    have hTerm (i : Fin 3) (j : ℕ) (hj : j ∈ range (B+1)) :
        SpatialGevreyL2 (F i j) ((B.choose j:ℝ)*H i*δ) (8*q) := by
      have hj' := mem_range.mp hj
      have hNj : B-j+1 ≤ B+1 := by omega
      have hf := SpatialGevreyL2.bilinear (soundPrincipal (axis i)) (hJ j) (hDeriv i (B-j+1))
        hp (mul_nonneg hd hδ) (by positivity)
        (hSup j (by omega)) (hPosDir i _ (by omega) hNj)
      have hg := SpatialGevreyL2.bilinear (soundPrincipal (axis i)) (hJ (B-j+1)) (hDeriv i j)
        (mul_nonneg ha hδ) hd (by positivity) (hPosSup _ (by omega) hNj) (hDir i j (by omega))
      have hsum := (SpatialGevreyL2.add (hL i j) (hU i j) hf hg).nsmul
        ((hL i j).add (hU i j)) (B.choose j)
      convert hsum using 1
      · dsimp only [H]
        ring
      · ring
    have hSums := SpatialGevreyL2.finset_sum (R := 8*q) (univ : Finset (Fin 3))
      (fun i _ => ContDiff.sum fun j (_ : j ∈ range (B+1)) => hF i j)
      (fun i _ => SpatialGevreyL2.finset_sum (range (B+1)) (fun j _ => hF i j) (hTerm i))
    have hRec : J (B+2) = fun x => ∑ i : Fin 3, ∑ j ∈ range (B+1), F i j x :=
      soundSlabTimeJet_recurrence hT B hZ hEq t
    rw [hRec]
    have hCoeff : (∑ i : Fin 3, ∑ j ∈ range (B+1), (B.choose j:ℝ)*H i*δ) = P*δ := by
      simp only [P,sum_mul]
    rw [hCoeff] at hSums
    exact spatialGevreyL2_mono (mul_nonneg hP hδ) (by positivity)
      (mul_le_mul_of_nonneg_right (le_add_of_nonneg_left hK.le) hδ) le_rfl hSums

end ChaplyginBlowup.Seed
