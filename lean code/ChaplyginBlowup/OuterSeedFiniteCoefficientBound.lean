import ChaplyginBlowup.SoundProfileClosedCoefficients
import Mathlib.Analysis.Normed.Module.FiniteDimension
import Mathlib.Analysis.Normed.Operator.Bilinear

/-! Every normalized residual coefficient contains at least one profile.
Keep its Mach factor while estimating the finite coefficient on the original
space-time and angle cylinder (supplement lines 5593–5596). -/
noncomputable section
open Set Finset ContinuousLinearMap
namespace ChaplyginBlowup.Acoustic

private theorem norm_sum_bound_of_subset {ι E : Type*} [DecidableEq ι] [NormedAddCommGroup E]
    {s t : Finset ι} (hst : s ⊆ t) {g : ι → E} {b : ℝ} (hb : 0 ≤ b)
    (h : ∀ i ∈ s, ‖g i‖ ≤ b) : ‖∑ i ∈ s, g i‖ ≤ (t.card:ℝ)*b := by
  calc
    _ ≤ ∑ i ∈ s, ‖g i‖ := norm_sum_le _ _
    _ ≤ ∑ _i ∈ s, b := Finset.sum_le_sum h
    _ = (s.card:ℝ)*b := by simp
    _ ≤ _ := mul_le_mul_of_nonneg_right (Nat.cast_le.mpr (Finset.card_le_card hst)) hb

private theorem norm_profileResidualCoefficient_le {N k : ℕ} {U A : ℕ → SoundState}
    {L F : ℕ × ℕ → SoundState} {K : ℝ} (hK : 0 ≤ K) :
    let J := Finset.Icc 1 N
    (∀ j ∈ J, ‖U j‖ ≤ K ∧ ‖A j‖ ≤ K) →
    (∀ i ∈ J, ∀ j ∈ J, ‖L (i,j)‖ ≤ K ∧ ‖F (i,j)‖ ≤ K) →
    ‖profileResidualCoefficient N k U A L F‖ ≤ (2*((J.card:ℝ)+(J.card:ℝ)^2))*K := by
  intro J single pair
  let P := J ×ˢ J
  have u := norm_sum_bound_of_subset (g := U) (Finset.filter_subset (fun j => j=k) J) hK
    (fun i h => (single i (Finset.mem_filter.mp h).1).1)
  have a := norm_sum_bound_of_subset (g := A) (Finset.filter_subset (fun j => j-1=k) J) hK
    (fun i h => (single i (Finset.mem_filter.mp h).1).2)
  have subset (n : ℕ) : profileLevelPairs 1 N n ⊆ P := Finset.filter_subset _ _
  have bounds (ij : ℕ × ℕ) (hh : ij ∈ P) := pair ij.1 (Finset.mem_product.mp hh).1 ij.2 (Finset.mem_product.mp hh).2
  have l := norm_sum_bound_of_subset (g := L) (subset k) hK (fun ij hij => (bounds ij (subset k hij)).1)
  have f := norm_sum_bound_of_subset (g := F) (subset (k+1)) hK (fun ij hij => (bounds ij (subset (k+1) hij)).2)
  have all := (norm_add_le _ _).trans (add_le_add ((norm_add_le _ _).trans
    (add_le_add ((norm_add_le _ _).trans (add_le_add u a)) l)) f)
  apply all.trans_eq
  simp only [P,Finset.card_product,Nat.cast_mul]
  ring

private theorem seed_spaceOperator_norm (u : SoundState) (D : SoundJet) :
    ‖soundSpaceOperator u D‖ ≤ 4*‖u‖*‖D‖ := by
  let grad := ∑ i : Fin 3, (D (0,axis i)).snd • axis i
  let div := ∑ i : Fin 3, (D (0,axis i)).fst i
  have fst (x : SoundState) : ‖x.fst‖ ≤ ‖x‖ := le_max_left _ _
  have snd (x : SoundState) : ‖x.snd‖ ≤ ‖x‖ := le_max_right _ _
  have axes (i : Fin 3) : ‖axis i‖ = 1 := by simp [axis,PiLp.norm_single]
  have atAxis (i : Fin 3) : ‖D (0,axis i)‖ ≤ ‖D‖ :=
    (D.le_opNorm _).trans_eq (by simp [axes])
  have direct : ‖D (0,u.fst)‖ ≤ ‖D‖*‖u‖ := (D.le_opNorm _).trans
    (by simpa using mul_le_mul_of_nonneg_left (fst u) (norm_nonneg D))
  have hgrad : ‖grad‖ ≤ 3*‖D‖ := by
    apply (norm_sum_le _ _).trans
    calc
      _ ≤ ∑ _ : Fin 3, ‖D‖ := Finset.sum_le_sum (fun i _ => by
        rw [norm_smul,axes,mul_one]
        exact (snd _).trans (atAxis i))
      _ = _ := by simp
  have hdiv : ‖div‖ ≤ 3*‖D‖ := by
    apply (norm_sum_le _ _).trans
    calc
      _ ≤ ∑ _ : Fin 3, ‖D‖ := Finset.sum_le_sum (fun i _ =>
        ((PiLp.norm_apply_le ((D (0,axis i)).fst) i).trans ((fst _).trans (atAxis i))))
      _ = _ := by simp
  have common : ‖D‖*‖u‖+‖u‖*(3*‖D‖) = 4*‖u‖*‖D‖ := by ring
  change max ‖(D (0,u.fst)).fst-u.snd • grad‖ ‖(D (0,u.fst)).snd-u.snd*div‖ ≤ _
  apply max_le
  · apply (norm_sub_le _ _).trans
    rw [norm_smul]
    exact (add_le_add ((fst _).trans direct) (mul_le_mul (snd u) hgrad (norm_nonneg _) (norm_nonneg _))).trans_eq common
  · apply (norm_sub_le _ _).trans
    rw [norm_mul]
    exact (add_le_add ((snd _).trans direct) (mul_le_mul (snd u) hdiv (norm_nonneg _) (norm_nonneg _))).trans_eq common

set_option maxHeartbeats 6500000 in
/-- A uniform bound for the full physical coefficient, with only first
derivatives of the finite profiles, background state and phase on the cylinder.
The universal constant precedes all orders and all scale parameters. -/
theorem finite_seed_residual_coefficient_bound :
    ∀ (S : Set SpaceTime) (N k : ℕ) (W : SpaceTime → SoundState)
    (φ : SpaceTime → ℝ) (V : ℕ → SoundProfile) (y : SpaceTime × ℝ) {μ H : ℝ},
    0 ≤ μ → μ ≤ 1 → 1 ≤ H →
    ‖W y.1‖ ≤ H → ‖fderivWithin ℝ W S y.1‖ ≤ H → ‖fderivWithin ℝ φ S y.1‖ ≤ H →
    (∀ j ∈ Finset.Icc 1 N, ‖V j y‖ ≤ μ*H ∧
      ‖fderivWithin ℝ (V j) (S ×ˢ (univ : Set ℝ)) y‖ ≤ μ*H) →
    let n := ((Finset.Icc 1 N).card:ℝ)
    ‖soundProfileCoefficientWithin S N k W φ V y‖ ≤ μ*(24*(n+n^2)*H^3) := by
  let C : ℝ := 4
  have c1 : 1 ≤ C := by norm_num [C]
  intro S N k W φ V y μ H hm hu hH hW hDW hφ grades n
  let D (j : ℕ) := fderivWithin ℝ (V j) (S ×ˢ (univ : Set ℝ)) y
  let X (j : ℕ) := (D j).comp (inl ℝ SpaceTime ℝ)
  let Y (j : ℕ) := (fderivWithin ℝ φ S y.1).smulRight (D j (0,1))
  let G := μ*H^2
  let K := C*H*G
  have h0 := zero_le_one.trans hH
  have g0 : 0 ≤ G := mul_nonneg hm (sq_nonneg _)
  have prefixGrade : μ*H ≤ G := by
    change μ*H ≤ μ*H^2
    exact mul_le_mul_of_nonneg_left (le_self_pow₀ hH (by decide)) hm
  have lo : G ≤ K := le_mul_of_one_le_left g0 (one_le_mul_of_one_le_of_one_le c1 hH)
  have hK := g0.trans lo
  have opBound (u : SoundState) (s : SoundJet) {a b : ℝ} (hu : ‖u‖ ≤ a) (hs : ‖s‖ ≤ b) :
      ‖soundSpaceOperator u s‖ ≤ C*a*b := by
    exact (seed_spaceOperator_norm u s).trans (mul_le_mul
      (mul_le_mul_of_nonneg_left hu (by norm_num : (0:ℝ) ≤ 4)) hs (norm_nonneg _)
      (mul_nonneg (by norm_num : (0:ℝ) ≤ 4) ((norm_nonneg _).trans hu)))
  have vBound (j : ℕ) (hj : j ∈ Finset.Icc 1 N) : ‖V j y‖ ≤ H :=
    (grades j hj).1.trans (mul_le_of_le_one_left h0 hu)
  have xBound (j : ℕ) (hj : j ∈ Finset.Icc 1 N) : ‖X j‖ ≤ G :=
    ((D j).opNorm_comp_le _).trans ((mul_le_of_le_one_right (norm_nonneg _) (norm_inl_le_one ℝ SpaceTime ℝ)).trans
      ((grades j hj).2.trans prefixGrade))
  have yBound (j : ℕ) (hj : j ∈ Finset.Icc 1 N) : ‖Y j‖ ≤ G := by
    have angle : ‖D j (0,1)‖ ≤ μ*H := ((D j).le_opNorm _).trans (by simpa using (grades j hj).2)
    calc
      _ = ‖fderivWithin ℝ φ S y.1‖ * ‖D j (0,1)‖ := norm_smulRight_apply _ _
      _ ≤ H*(μ*H) := mul_le_mul hφ angle (norm_nonneg _) h0
      _ = G := by dsimp only [G]; ring
  have tBound (s : SoundJet) (hs : ‖s‖ ≤ G) : ‖s (1,0)‖ ≤ K :=
    (s.le_opNorm _).trans ((by simpa using hs : ‖s‖*‖((1,0):SpaceTime)‖ ≤ G).trans lo)
  have fd (j : ℕ) (hj : j ∈ Finset.Icc 1 N) :
      ‖soundSpaceOperator (V j y) (fderivWithin ℝ W S y.1)‖ ≤ K := by
    have z := opBound _ _ ((grades j hj).1.trans prefixGrade) hDW
    calc
      _ ≤ C*G*H := z
      _ = K := by dsimp only [K]; ring
  have major := norm_profileResidualCoefficient_le (N := N) (k := k) (K := 3*K)
    (U := fun j => soundJetResidual (W y.1) (X j)+soundSpaceOperator (V j y) (fderivWithin ℝ W S y.1))
    (A := fun j => Y j (1,0)+soundSpaceOperator (W y.1) (Y j))
    (L := fun ij => soundSpaceOperator (V ij.1 y) (X ij.2))
    (F := fun ij => soundSpaceOperator (V ij.1 y) (Y ij.2)) (by positivity)
  have ready := major (fun j hj => by
    have x := xBound j hj
    have yj := yBound j hj
    have t := tBound _ x
    have u := opBound _ _ hW x
    have f := fd j hj
    have a := tBound _ yj
    have b := opBound _ _ hW yj
    constructor
    · exact ((norm_add_le _ _).trans (add_le_add ((norm_add_le _ _).trans (add_le_add t u)) f)).trans_eq (by ring)
    · exact ((norm_add_le _ _).trans (add_le_add a b)).trans (by linarith only [hK])) (fun i hi j hj => by
      have h : K ≤ 3*K := by linarith only [hK]
      exact ⟨(opBound _ _ (vBound i hi) (xBound j hj)).trans h,(opBound _ _ (vBound i hi) (yBound j hj)).trans h⟩)
  exact ready.trans_eq (by dsimp only [K,G,n,C]; ring)

end ChaplyginBlowup.Acoustic
