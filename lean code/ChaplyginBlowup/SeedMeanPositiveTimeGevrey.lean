import ChaplyginBlowup.SeedMeanTimeStepCost
import ChaplyginBlowup.SeedPositiveTimeRecursion
import ChaplyginBlowup.SeedGevreySpatialSupProducts

/-! Propagate the quadratic Mach grade of the actual mean time
derivatives by the linearized equation, after the first time rate
has been estimated by the slow-time energy argument. -/

noncomputable section

open Set Finset MeasureTheory
open scoped ContDiff

namespace ChaplyginBlowup.Seed

open Acoustic

set_option maxHeartbeats 30000000 in
theorem exists_soundSlab_linearForced_positiveTimeGevrey_polynomial (B : ℕ) :
    ∃ P : ℝ, ∃ d : ℕ, 0 < P ∧ ∀ x ≥ 1, ∀ {M A F R : ℝ}, 0 < M → 0 < A → 0 ≤ F → 0 < R →
    M ≤ x → A ≤ x → F ≤ x → R ≤ x →
    ∃ C Q : ℝ, 0 < C ∧ 0 < Q ∧ C ≤ P*x^d ∧ Q ≤ P*x^d ∧
      ∀ {T δ : ℝ} (hT : 0 < T), 0 ≤ δ → δ ≤ 1 →
        let I := Icc (0:ℝ) T
        let S := I ×ˢ (univ : Set Space)
        ∀ (Z U G : SpaceTime → AcousticFibre),
          ContDiffOn ℝ ∞ Z S → ContDiffOn ℝ ∞ U S → ContDiffOn ℝ ∞ G S →
          EqOn (fun z => fderivWithin ℝ U S z (1,0))
            (fun z => G z + ∑ i : Fin 3,
              (soundPrincipal (axis i) (Z z) (fderivWithin ℝ U S z (0,axis i))+
               soundPrincipal (axis i) (U z) (fderivWithin ℝ Z S z (0,axis i)))) S →
          (∀ t : I, SpatialGevreyL2 (fun x => Z (t,x)-soundRest) M R ∧
            SpatialGevreyL2 (fun x => U (t,x)) M R) →
          (∀ (t : I) k, 0 < k → k ≤ B → SpatialGevreyL2
              (fun x => soundSlabTimeJet S Z k (t,x)) (A*δ) R ∧
            SpatialGevreyL2 (fun x => soundSlabTimeJet S G k (t,x)) (F*δ) R) →
          (∀ t : I, SpatialGevreyL2 (fun x => soundSlabTimeJet S U 1 (t,x)) (A*δ) R) →
          ∀ k : ℕ, 0 < k → k ≤ B+1 → ∀ t : I,
            SpatialGevreyL2 (fun x => soundSlabTimeJet S U k (t,x)) (C*δ) Q := by
  induction B with
  | zero =>
    refine ⟨1,1,zero_lt_one,?_⟩
    intro x hx M A F R hM hA hF hR m a f r
    refine ⟨A,R,hA,hR,by simpa only [pow_one,one_mul] using a,by simpa only [pow_one,one_mul] using r,?_⟩
    intro T δ hT _ _ I S Z U G hZ hU hG hEq hZero hRates hFirst k hk hk' t
    have he : k = 1 := by omega
    subst k
    exact hFirst t
  | succ B ih =>
    obtain ⟨P,d,hP,old⟩ := ih
    obtain ⟨s,hs,hEmbed⟩ := exists_SpatialGevreySup_of_L2 (F := AcousticFibre)
    obtain ⟨E,e,hE,cost⟩ := mean_time_step_cost B hs.le hP d
    refine ⟨E,e,hE,?_⟩
    intro x hx M A F R hM hA hF hR m a f r
    obtain ⟨C,Q,hC,hQ,hCx,hQx,hOld⟩ := old x hx hM hA hF hR m a f r
    have cc := cost x hx hM.le hA.le hF hR.le hC.le hQ.le m a f r hCx hQx
    let K := M+A+C
    let R' := R+Q
    let D := 4*R'*K
    let P := s*(1+8*R'+(4*R')^2*4)*K
    let L := ‖soundRest‖+P
    let H (i : Fin 3) := ‖soundPrincipal (axis i)‖*L*D
    let W := ∑ i : Fin 3, ∑ j ∈ range (B+2), (Nat.choose (B+1) j : ℝ)*(H i+H i)
    have hK : 0 < K := add_pos (add_pos hM hA) hC
    have hR' : 0 < R' := add_pos hR hQ
    have hD : 0 ≤ D := by dsimp only [D]; positivity
    have hP : 0 ≤ P := by dsimp only [P]; positivity
    have hL : 0 ≤ L := by dsimp only [L]; positivity
    have hH (i : Fin 3) : 0 ≤ H i := by dsimp only [H]; positivity
    have hW : 0 ≤ W := sum_nonneg fun i _ =>
      sum_nonneg fun j _ => mul_nonneg (Nat.cast_nonneg _) (add_nonneg (hH i) (hH i))
    refine ⟨K+(F+W),8*R',add_pos_of_pos_of_nonneg hK (add_nonneg hF hW),by positivity,cc.1,cc.2,?_⟩
    intro T δ hT hδ hδ₁ I S Z U G hZ hU hG hEq hZero hRates hFirst k hk hk' t
    let Zj (j : ℕ) (x : Space) := soundSlabTimeJet S Z j (t,x)
    let Uj (j : ℕ) (x : Space) := soundSlabTimeJet S U j (t,x)
    let G₁ (x : Space) := soundSlabTimeJet S G (B+1) (t,x)
    let α (j : ℕ) : ℝ := if j = 0 then 1 else δ
    have hα (j : ℕ) : 0 ≤ α j := by unfold α; split <;> positivity
    have hR₁ : R ≤ R' := le_add_of_nonneg_right hQ.le
    have hQ₁ : Q ≤ R' := le_add_of_nonneg_left hR.le
    have hEarly : 4*R' ≤ 8*R' := by linarith only [hR'.le]
    have hMO : M ≤ K := by dsimp only [K]; linarith only [hA.le,hC.le]
    have hAO : A ≤ K := by dsimp only [K]; linarith only [hM.le,hC.le]
    have hCO : C ≤ K := by dsimp only [K]; linarith only [hM.le,hA.le]
    have hZs (j : ℕ) : ContDiff ℝ ∞ (Zj j) := soundSlabTimeJet_slice_smooth hT hZ j t
    have hUs (j : ℕ) : ContDiff ℝ ∞ (Uj j) := soundSlabTimeJet_slice_smooth hT hU j t
    have hGs : ContDiff ℝ ∞ G₁ := soundSlabTimeJet_slice_smooth hT hG _ t
    have hUL (j : ℕ) (hj : j ≤ B+1) : SpatialGevreyL2 (Uj j) (K*α j) R' := by
      by_cases h0 : j = 0
      · subst j
        simpa only [Uj,soundSlabTimeJet_zero,α,if_pos rfl,mul_one] using
          spatialGevreyL2_mono hM.le hR.le hMO hR₁ (hZero t).2
      · have hh := hOld hT hδ hδ₁ Z U G hZ hU hG hEq hZero
          (fun t j hj hB => hRates t j hj (hB.trans (Nat.le_succ _))) hFirst j (Nat.pos_of_ne_zero h0) hj t
        simpa only [α,if_neg h0] using spatialGevreyL2_mono (mul_nonneg hC.le hδ) hQ.le
          (mul_le_mul_of_nonneg_right hCO hδ) hQ₁ hh
    by_cases hk₀ : k ≤ B+1
    · have hu := hUL k hk₀
      rw [show α k = δ by simp only [α,if_neg (Nat.ne_of_gt hk)]] at hu
      exact spatialGevreyL2_mono (mul_nonneg hK.le hδ) hR'.le
        (mul_le_mul_of_nonneg_right (le_add_of_nonneg_right (add_nonneg hF hW)) hδ)
        (by linarith only [hR'.le]) hu
    have hk₂ : k = B+2 := by omega
    subst k
    have hZ0l : SpatialGevreyL2 (fun x => Zj 0 x-soundRest) K R' :=
      spatialGevreyL2_mono hM.le hR.le hMO hR₁ (hZero t).1
    have hZ0s : ContDiff ℝ ∞ (fun x => Zj 0 x-soundRest) := (hZs 0).sub contDiff_const
    have hPositiveZ (j : ℕ) (h0 : j ≠ 0) (hj : j ≤ B+1) :
        SpatialGevreyL2 (Zj j) K R' ∧ SpatialGevreyL2 (Zj j) (K*α j) R' := by
      have hh := (hRates t j (Nat.pos_of_ne_zero h0) hj).1
      have hh' := spatialGevreyL2_mono (mul_nonneg hA.le hδ) hR.le
        (mul_le_mul_of_nonneg_right hAO hδ) hR₁ hh
      exact ⟨spatialGevreyL2_mono (mul_nonneg hK.le hδ) hR'.le
        (mul_le_of_le_one_right hK.le hδ₁) le_rfl hh',by simpa only [α,if_neg h0] using hh'⟩
    have hDirectional (V : Space → AcousticFibre) (hV : ContDiff ℝ ∞ V) (j : ℕ)
        (hVl : SpatialGevreyL2 V (K*α j) R') (i : Fin 3) :
        SpatialGevreyL2 (directional (axis i) V) (D*α j) (4*R') := by
      have hv := hVl.directional hV (mul_nonneg hK.le (hα j)) hR'.le i
      convert hv using 1 <;> dsimp only [D] <;> ring
    have hZv (i : Fin 3) (j : ℕ) (hj : j ≤ B+1) :
        SpatialGevreyL2 (directional (axis i) (Zj j)) (D*α j) (4*R') := by
      by_cases h0 : j = 0
      · subst j
        have he : directional (axis i) (Zj 0) = directional (axis i) (fun x => Zj 0 x-soundRest) := by
          funext x
          simp only [directional,fderiv_sub_const]
        rw [he]
        exact hDirectional _ hZ0s 0 (by simpa only [α,if_pos rfl,mul_one] using hZ0l) i
      · exact hDirectional _ (hZs j) j (hPositiveZ j h0 hj).2 i
    have hSup (V : Space → AcousticFibre) (hV : ContDiff ℝ ∞ V) (j : ℕ)
        (hVl : SpatialGevreyL2 V (K*α j) R') : SpatialGevreySup V (L*α j) (4*R') := by
      have hv := hEmbed (mul_nonneg hK.le (hα j)) hR'.le hV hVl
      have hEq : s*(1+8*R'+(4*R')^2*4)*(K*α j) = P*α j := by dsimp only [P]; ring
      rw [hEq] at hv
      exact spatialGevreySup_mono (mul_nonneg hP (hα j)) (by positivity)
        (mul_le_mul_of_nonneg_right (le_add_of_nonneg_left (norm_nonneg _)) (hα j)) le_rfl hv
    have hZSup (j : ℕ) (hj : j ≤ B+1) : SpatialGevreySup (Zj j) (L*α j) (4*R') := by
      by_cases h0 : j = 0
      · subst j
        have hsum := (hEmbed hK.le hR'.le hZ0s hZ0l).add_const hZ0s (by positivity) soundRest
        have he : (fun x => soundRest+(Zj 0 x-soundRest)) = Zj 0 := funext fun _ => by abel
        rw [he] at hsum
        simpa only [α,if_pos rfl,mul_one,L,P] using hsum
      · exact hSup _ (hZs j) j (hPositiveZ j h0 hj).2
    have hUvo (i : Fin 3) (j : ℕ) : ContDiff ℝ ∞ (directional (axis i) (Uj j)) :=
      contDiffOn_univ.mp (directional_contDiffOn isOpen_univ _ (hUs j).contDiffOn)
    have hZvo (i : Fin 3) (j : ℕ) : ContDiff ℝ ∞ (directional (axis i) (Zj j)) :=
      contDiffOn_univ.mp (directional_contDiffOn isOpen_univ _ (hZs j).contDiffOn)
    let R₁ (i : Fin 3) (j : ℕ) (x : Space) :=
      soundPrincipal (axis i) (Zj j x) (directional (axis i) (Uj (B+1-j)) x)
    let R₂ (i : Fin 3) (j : ℕ) (x : Space) :=
      soundPrincipal (axis i) (Uj (B+1-j) x) (directional (axis i) (Zj j) x)
    have hR₁s (i : Fin 3) (j : ℕ) : ContDiff ℝ ∞ (R₁ i j) :=
      ((soundPrincipal (axis i)).contDiff.comp (hZs j)).clm_apply (hUvo i (B+1-j))
    have hR₂s (i : Fin 3) (j : ℕ) : ContDiff ℝ ∞ (R₂ i j) :=
      ((soundPrincipal (axis i)).contDiff.comp (hUs (B+1-j))).clm_apply (hZvo i j)
    let Rn (i : Fin 3) (j : ℕ) (x : Space) := Nat.choose (B+1) j • (R₁ i j x+R₂ i j x)
    have hRns (i : Fin 3) (j : ℕ) : ContDiff ℝ ∞ (Rn i j) := by
      simpa only [Rn,Nat.cast_smul_eq_nsmul] using
        ((hR₁s i j).add (hR₂s i j)).const_smul (Nat.choose (B+1) j : ℝ)
    have hTerm (i : Fin 3) (j : ℕ) (hj : j ∈ range (B+2)) :
        SpatialGevreyL2 (Rn i j) ((Nat.choose (B+1) j : ℝ)*(H i+H i)*δ) (8*R') := by
      have hJ : j ≤ B+1 := by have := mem_range.mp hj; omega
      have hKj : B+1-j ≤ B+1 := Nat.sub_le ..
      have hProd : α j*α (B+1-j) ≤ δ := by
        by_cases h₀ : j = 0
        · have hn : B+1-j ≠ 0 := by omega
          simp only [α,if_pos h₀,if_neg hn,one_mul,le_rfl]
        by_cases h₁ : B+1-j = 0
        · simp only [α,if_neg h₀,if_pos h₁,mul_one,le_rfl]
        simpa only [α,if_neg h₀,if_neg h₁,mul_one] using mul_le_mul_of_nonneg_left hδ₁ hδ
      have hPair {P Q : Space → AcousticFibre} {α₀ α₁ : ℝ} (hP : ContDiff ℝ ∞ P) (hQ : ContDiff ℝ ∞ Q)
          (hα₀ : 0 ≤ α₀) (hα₁ : 0 ≤ α₁) (hLe : α₀*α₁ ≤ δ)
          (hPp : SpatialGevreySup P (L*α₀) (4*R')) (hQp : SpatialGevreyL2 Q (D*α₁) (4*R')) :
          SpatialGevreyL2 (fun x => soundPrincipal (axis i) (P x) (Q x)) (H i*δ) (8*R') := by
        have hb := SpatialGevreyL2.bilinear (soundPrincipal (axis i)) hP hQ
          (mul_nonneg hL hα₀) (mul_nonneg hD hα₁) (by positivity) hPp hQp
        rw [show 2*(4*R') = 8*R' by ring] at hb
        refine spatialGevreyL2_mono (by positivity) (by positivity) ?_ le_rfl hb
        calc
          _ = H i*(α₀*α₁) := by dsimp only [H]; ring
          _ ≤ _ := mul_le_mul_of_nonneg_left hLe (hH i)
      have h₁ := hPair (hZs j) (hUvo i (B+1-j)) (hα j) (hα _) hProd
        (hZSup j hJ) (hDirectional _ (hUs _) _ (hUL _ hKj) i)
      have h₂ := hPair (hUs (B+1-j)) (hZvo i j) (hα _) (hα j)
        (by rw [mul_comm]; exact hProd) (hSup _ (hUs _) _ (hUL _ hKj)) (hZv i j hJ)
      have hsum := (h₁.add (hR₁s i j) (hR₂s i j) h₂).nsmul
        ((hR₁s i j).add (hR₂s i j)) (Nat.choose (B+1) j)
      convert hsum using 1 <;> ring
    have hSums := SpatialGevreyL2.finset_sum (R := 8*R') (univ : Finset (Fin 3))
      (fun i _ => ContDiff.sum fun j (_ : j ∈ range (B+2)) => hRns i j)
      (fun i _ => SpatialGevreyL2.finset_sum (range (B+2)) (fun j _ => hRns i j) (hTerm i))
    have hCoeff : (∑ i : Fin 3, ∑ j ∈ range (B+2), (Nat.choose (B+1) j : ℝ)*(H i+H i)*δ) = W*δ := by
      simp only [W,sum_mul]
    rw [hCoeff] at hSums
    have hGL : SpatialGevreyL2 G₁ (F*δ) (8*R') := spatialGevreyL2_mono
      (mul_nonneg hF hδ) hR.le le_rfl (hR₁.trans (by linarith only [hR'.le]))
      (hRates t (B+1) (by omega) le_rfl).2
    have hRec : Uj (B+2) = fun x => G₁ x+∑ i : Fin 3, ∑ j ∈ range (B+2), Rn i j x := by
      funext x
      have hz : ((t:ℝ),x) ∈ S := ⟨t.property,mem_univ x⟩
      have h := soundSlab_forced_timeLeibniz hT (B+1) hZ hU hG hEq hz
      have hRead {f : SpaceTime → AcousticFibre} (hf : ContDiffOn ℝ ∞ f S) (n : ℕ) (i : Fin 3) :
          fderivWithin ℝ (soundSlabTimeJet S f n) S (t,x) (0,axis i) =
            directional (axis i) (fun y => soundSlabTimeJet S f n (t,y)) x :=
        classicalSoundJet_eq_slice (uniqueDiffOn_Icc hT) (soundSlabTimeJet_smoothOn hT hf n) t.property x [i]
      change soundSlabTimeJet S U (B+2) (t,x) = soundSlabTimeJet S G (B+1) (t,x)+
        ∑ i : Fin 3, ∑ j ∈ range (B+2), (B+1).choose j •
          (soundPrincipal (axis i) (soundSlabTimeJet S Z j (t,x))
            (fderivWithin ℝ (soundSlabTimeJet S U (B+1-j)) S (t,x) (0,axis i))+
           soundPrincipal (axis i) (soundSlabTimeJet S U (B+1-j) (t,x))
            (fderivWithin ℝ (soundSlabTimeJet S Z j) S (t,x) (0,axis i))) at h
      change Uj (B+2) x = _
      simpa only [Rn,R₁,R₂,Uj,Zj,G₁,hRead hZ,hRead hU] using h
    change SpatialGevreyL2 (Uj (B+2)) ((K+(F+W))*δ) (8*R')
    rw [hRec]
    have hBound := hGL.add hGs (ContDiff.sum fun i _ => ContDiff.sum fun j (_ : j ∈ range (B+2)) =>
      hRns i j) hSums
    refine spatialGevreyL2_mono (by positivity) (by positivity) ?_ le_rfl hBound
    rw [← add_mul]
    exact mul_le_mul_of_nonneg_right (le_add_of_nonneg_left hK.le) hδ

set_option maxHeartbeats 30000000 in
theorem exists_soundSlab_linearForced_positiveTimeGevrey (B : ℕ) {M A F R : ℝ}
    (hM : 0 < M) (hA : 0 < A) (hF : 0 ≤ F) (hR : 0 < R) :
    ∃ C Q : ℝ, 0 < C ∧ 0 < Q ∧
      ∀ {T δ : ℝ} (hT : 0 < T), 0 ≤ δ → δ ≤ 1 →
        let I := Icc (0:ℝ) T
        let S := I ×ˢ (univ : Set Space)
        ∀ (Z U G : SpaceTime → AcousticFibre),
          ContDiffOn ℝ ∞ Z S → ContDiffOn ℝ ∞ U S → ContDiffOn ℝ ∞ G S →
          EqOn (fun z => fderivWithin ℝ U S z (1,0))
            (fun z => G z + ∑ i : Fin 3,
              (soundPrincipal (axis i) (Z z) (fderivWithin ℝ U S z (0,axis i))+
               soundPrincipal (axis i) (U z) (fderivWithin ℝ Z S z (0,axis i)))) S →
          (∀ t : I, SpatialGevreyL2 (fun x => Z (t,x)-soundRest) M R ∧
            SpatialGevreyL2 (fun x => U (t,x)) M R) →
          (∀ (t : I) k, 0 < k → k ≤ B → SpatialGevreyL2
              (fun x => soundSlabTimeJet S Z k (t,x)) (A*δ) R ∧
            SpatialGevreyL2 (fun x => soundSlabTimeJet S G k (t,x)) (F*δ) R) →
          (∀ t : I, SpatialGevreyL2 (fun x => soundSlabTimeJet S U 1 (t,x)) (A*δ) R) →
          ∀ k : ℕ, 0 < k → k ≤ B+1 → ∀ t : I,
            SpatialGevreyL2 (fun x => soundSlabTimeJet S U k (t,x)) (C*δ) Q := by
  let x := 1+M+A+F+R
  obtain ⟨_,_,_,bound⟩ := exists_soundSlab_linearForced_positiveTimeGevrey_polynomial B
  obtain ⟨C,Q,hC,hQ,_,_,sol⟩ := bound x (by dsimp [x]; linarith) hM hA hF hR
    (by dsimp [x]; linarith) (by dsimp [x]; linarith) (by dsimp [x]; linarith) (by dsimp [x]; linarith)
  exact ⟨C,Q,hC,hQ,sol⟩

end ChaplyginBlowup.Seed
