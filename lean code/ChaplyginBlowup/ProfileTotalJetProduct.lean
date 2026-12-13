import ChaplyginBlowup.ProfileMixedJetBudget
import ChaplyginBlowup.DerivativeWeightMixedLeibniz
import ChaplyginBlowup.TransverseTimeLeibniz

/-! The product estimate keeps the sum of spatial and time orders in
the derivative weight. The offsets account for derivatives already spent. -/

noncomputable section

open Set Finset ContinuousLinearMap
open scoped ContDiff
namespace ChaplyginBlowup.Ray

open DerivativeWeight TimeSobolev

variable {D E F G : Type*} [NormedAddCommGroup D] [NormedSpace ℝ D]
    [NormedAddCommGroup E] [NormedSpace ℝ E] [NormedAddCommGroup F] [NormedSpace ℝ F]
    [NormedAddCommGroup G] [NormedSpace ℝ G]

def ProfileTotalJetBound (T : ℝ) (u : ℝ × D → E) (N p : ℕ) (a r : ℝ) (H : ℕ → ℝ) : Prop :=
  ∀ (t : Icc (0:ℝ) T) k, k ≤ N → ∀ x m,
    ‖iteratedFDeriv ℝ m (profileSlabTimeSlice T u k t) x‖ ≤ H k * weight (m+k+p) a r

private theorem profileSlabTimeSlice_bilinear {T : ℝ} (hT : 0 < T) {u : ℝ × D → E} {v : ℝ × D → F}
    (B : E →L[ℝ] F →L[ℝ] G)
    (hu : ContDiffOn ℝ ∞ u (Icc (0:ℝ) T ×ˢ (univ : Set D)))
    (hv : ContDiffOn ℝ ∞ v (Icc (0:ℝ) T ×ˢ (univ : Set D))) (t : Icc (0:ℝ) T) (k : ℕ) :
    profileSlabTimeSlice T (fun z => B (u z) (v z)) k t = fun x =>
      ∑ j ∈ range (k+1), (k.choose j:ℝ) • B (profileSlabTimeSlice T u j t x) (profileSlabTimeSlice T v (k-j) t x) := by
  funext x
  let I := Icc (0:ℝ) T
  have hMap : MapsTo (fun s : ℝ => (s,x)) I (I ×ˢ (univ : Set D)) := fun _ hs => ⟨hs,mem_univ _⟩
  have hB : ContDiffOn ℝ ∞ (B ∘ u) (I ×ˢ (univ : Set D)) := B.contDiff.comp_contDiffOn hu
  have hL : ContDiffOn ℝ ∞ (fun s => B (u (s,x))) I :=
    hB.comp (contDiff_id.prodMk contDiff_const).contDiffOn hMap
  have hR : ContDiffOn ℝ ∞ (fun s => v (s,x)) I :=
    hv.comp (contDiff_id.prodMk contDiff_const).contDiffOn hMap
  have h := iteratedDerivWithin_clm_apply_eq_sum (uniqueDiffOn_Icc hT) hL hR k t.property
  change profileSlabTimeSlice T (fun z => B (u z) (v z)) k t x =
    ∑ j ∈ range (k+1), k.choose j • (profileSlabTimeSlice T (B ∘ u) j t x) (profileSlabTimeSlice T v (k-j) t x) at h
  simpa only [profileSlabTimeSlice_map hT B hu,Function.comp_apply,Nat.cast_smul_eq_nsmul] using h

set_option maxHeartbeats 1850000 in
theorem ProfileTotalJetBound.bilinear {T a r : ℝ} (hT : 0 < T) {N p q : ℕ} {H K : ℕ → ℝ}
    {u : ℝ × D → E} {v : ℝ × D → F} (B : E →L[ℝ] F →L[ℝ] G) (hB : ‖B‖ ≤ 1)
    (ha : 0 ≤ a) (hr : 0 ≤ r) (hH : ∀ j, 0 ≤ H j) (hK : ∀ j, 0 ≤ K j)
    (hU : ContDiffOn ℝ ∞ u (Icc (0:ℝ) T ×ˢ (univ : Set D)))
    (hV : ContDiffOn ℝ ∞ v (Icc (0:ℝ) T ×ˢ (univ : Set D)))
    (hu : ProfileTotalJetBound T u N p a r H) (hv : ProfileTotalJetBound T v N q a r K) :
    ProfileTotalJetBound T (fun z => B (u z) (v z)) N (p+q) a r
      (fun k => ∑ j ∈ range (k+1), 3*(H j*K (k-j))) := by
  intro t k hk x m
  let f (j : ℕ) := profileSlabTimeSlice T u j t
  let g (j : ℕ) := profileSlabTimeSlice T v j t
  have hf (j : ℕ) : ContDiff ℝ ∞ (f j) := profileSlabTimeSlice_contDiff hT hU j t
  have hg (j : ℕ) : ContDiff ℝ ∞ (g j) := profileSlabTimeSlice_contDiff hT hV j t
  let b (j : ℕ) (y : D) := B (f j y) (g (k-j) y)
  have hb (j : ℕ) : ContDiff ℝ ∞ (b j) := (B.contDiff.comp (hf j)).clm_apply (hg (k-j))
  let term (j : ℕ) (y : D) := (k.choose j:ℝ) • b j y
  have hm : (m:ℕ∞ω) ≤ ∞ := ENat.natCast_le_of_coe_top_le_withTop le_rfl m
  have ht (j : ℕ) : ContDiff ℝ (m:ℕ∞ω) (term j) := ((hb j).of_le hm).const_smul _
  have hNorm (j : ℕ) (hj : j ∈ range (k+1)) :
      ‖iteratedFDeriv ℝ m (term j) x‖ ≤ 3*(H j*K (k-j))*weight (m+k+p+q) a r := by
    have hjk : j ≤ k := Nat.lt_succ_iff.mp (mem_range.mp hj)
    have hj' := hjk.trans hk
    have hj'' := (Nat.sub_le k j).trans hk
    have hSpace : ‖iteratedFDeriv ℝ m (b j) x‖ ≤ ∑ i ∈ range (m+1), (m.choose i:ℝ)*
        ‖iteratedFDeriv ℝ i (f j) x‖ * ‖iteratedFDeriv ℝ (m-i) (g (k-j)) x‖ := by
      simpa only [iteratedFDerivWithin_univ] using
        B.norm_iteratedFDerivWithin_le_of_bilinear_of_le_one (hf j).contDiffOn (hg (k-j)).contDiffOn
          uniqueDiffOn_univ (mem_univ x) hm hB
    have hChoose : 0 ≤ (k.choose j:ℝ) := Nat.cast_nonneg _
    rw [show term j = (fun y => (k.choose j:ℝ) • b j y) from rfl,
      iteratedFDeriv_const_smul_apply' ((hb j).of_le hm).contDiffAt,norm_smul,Real.norm_of_nonneg hChoose]
    refine (mul_le_mul_of_nonneg_left hSpace hChoose).trans ?_
    rw [mul_sum]
    calc
      _ ≤ ∑ i ∈ range (m+1), (H j*K (k-j))*((k.choose j:ℝ)*(m.choose i:ℝ)*
          weight (i+j+p) a r*weight ((m-i)+(k-j)+q) a r) := by
        apply sum_le_sum
        intro i _
        have hCoeff : 0 ≤ (k.choose j:ℝ)*(m.choose i:ℝ) := by positivity
        have hWeight : 0 ≤ weight (i+j+p) a r := by unfold weight; positivity
        have hp := mul_le_mul (hu t j hj' x i) (hv t (k-j) hj'' x (m-i)) (norm_nonneg _)
          (mul_nonneg (hH j) hWeight)
        convert mul_le_mul_of_nonneg_left hp hCoeff using 1 <;> ring
      _ = (H j*K (k-j))*(∑ i ∈ range (m+1), (k.choose j:ℝ)*(m.choose i:ℝ)*
          weight (i+j+p) a r*weight ((m-i)+(k-j)+q) a r) := by rw [mul_sum]
      _ ≤ (H j*K (k-j))*(3*weight (m+k+p+q) a r) := mul_le_mul_of_nonneg_left
        (sum_mixedLeibniz_split_weights_le ha hr m k j p q hjk) (mul_nonneg (hH j) (hK _))
      _ = _ := by ring
  rw [profileSlabTimeSlice_bilinear hT B hU hV t k,
    iteratedFDeriv_fun_sum_apply (f := term) (fun j _ => (ht j).contDiffAt)]
  calc
    _ ≤ ∑ j ∈ range (k+1), ‖iteratedFDeriv ℝ m (term j) x‖ := norm_sum_le _ _
    _ ≤ ∑ j ∈ range (k+1), 3*(H j*K (k-j))*weight (m+k+p+q) a r := sum_le_sum hNorm
    _ = _ := by simp only [sum_mul,Nat.add_assoc]

end ChaplyginBlowup.Ray
