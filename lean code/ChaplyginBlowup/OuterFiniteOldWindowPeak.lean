import ChaplyginBlowup.OuterPhysicalCurlTail
import ChaplyginBlowup.OuterOldWindowPacketPayment
import ChaplyginBlowup.OuterPhysicalHistoryOnClosedWindow

/-! The old-window comparison of two actual packets and all its finite
partial sums, down to the earlier closed endpoint. Index j pays for the
change from exact layer j to j+1. -/
noncomputable section
open Set MeasureTheory ContinuousLinearMap Finset
open scoped ContDiff Topology
namespace ChaplyginBlowup.Acoustic
open TimeSobolev

private theorem sobolevSize_apply_mono {S : ℝ} {E : Type*}
    [NormedAddCommGroup E] [InnerProductSpace ℝ E] (U : List Space → Trace S (HilbertSpatialL2 E))
    (t : Icc (0:ℝ) S) {m q : ℕ} (hm : m ≤ q) :
    spatialSobolevTraceSize U m t ≤ spatialSobolevTraceSize U q t := by
  let W (k : ℕ) := ∑ I : Fin k → Fin 3, ‖U ((List.ofFn I).map axis) t‖^2
  have hW (k : ℕ) : 0 ≤ W k := sum_nonneg fun _ _ => sq_nonneg _
  change Real.sqrt (∑ k ∈ range (m+1), (m.choose k:ℝ)*W k) ≤
    Real.sqrt (∑ k ∈ range (q+1), (q.choose k:ℝ)*W k)
  apply Real.sqrt_le_sqrt
  exact (sum_le_sum (s := range (m+1)) fun k _ =>
    mul_le_mul_of_nonneg_right (show (m.choose k:ℝ) ≤ q.choose k by exact_mod_cast Nat.choose_le_choose k hm)
      (hW k)).trans (sum_le_sum_of_subset_of_nonneg (range_mono (Nat.succ_le_succ hm))
      (fun k _ _ => mul_nonneg (Nat.cast_nonneg _) (hW k)))

theorem finite_oldWindow_sobolev_sum {z S : ℝ} (hz : 2 ≤ z) (j N m : ℕ)
    (T : Fin N → ℝ) (sub : ∀ i, S ≤ T i) (q : Fin N → ℕ) (hm : ∀ i, m ≤ q i)
    (V : (i : Fin N) → List Space → Trace (T i) (HilbertSpatialL2 Space))
    (C : (i : Fin N) → List Space → Trace (T i) (HilbertSpatialL2 ℝ))
    (paid : ∀ i, ‖spatialSobolevTraceSize (V i) (q i)+spatialSobolevTraceSize (C i) (q i)‖ ≤
      (outerLayerFrequency z (j+i))⁻¹) :
    (∑ i : Fin N, oldWindowSobolevCost (sub i) (V i) (C i) m) ≤
       ∑ i : Fin N, (outerLayerFrequency z (j+i))⁻¹ ∧
    (∑ i : Fin N, (outerLayerFrequency z (j+i))⁻¹) ≤ 2*(outerLayerFrequency z j)⁻¹ := by
  refine ⟨sum_le_sum (fun i _ => le_trans ?_ (paid i)),?_⟩
  · apply (ContinuousMap.norm_le _ (norm_nonneg _)).mpr
    intro t
    let s : Icc (0:ℝ) (T i) := ⟨t,t.2.1,t.2.2.trans (sub i)⟩
    change |spatialSobolevTraceSize (V i) m s + spatialSobolevTraceSize (C i) m s| ≤ _
    have nonneg : 0 ≤ spatialSobolevTraceSize (V i) m s+spatialSobolevTraceSize (C i) m s :=
      add_nonneg (Real.sqrt_nonneg _) (Real.sqrt_nonneg _)
    rw [abs_of_nonneg nonneg]
    exact (add_le_add (sobolevSize_apply_mono (V i) s (hm i)) (sobolevSize_apply_mono (C i) s (hm i))).trans
      ((Real.le_norm_self _).trans ((spatialSobolevTraceSize (V i) (q i)+
        spatialSobolevTraceSize (C i) (q i)).norm_coe_le_norm s))
  · rw [Fin.sum_univ_eq_sum_range (fun k => (outerLayerFrequency z (j+k))⁻¹)]
    exact ((outerLayerFrequency_inverse_tail hz j).1.sum_le_tsum (range N)
      (fun k _ => inv_nonneg.mpr (Real.exp_pos _).le)).trans (outerLayerFrequency_inverse_tail_le_twice hz j)

private theorem two_fields_curl_diff {u v : Space → Space} {x : Space} {b : ℝ}
    (h : ∀ i : Fin 3, ‖fderiv ℝ u x (axis i)-fderiv ℝ v x (axis i)‖ ≤ b) :
    ‖curl u x-curl v x‖ ≤ 12*b := by
  let A := fderiv ℝ u x-fderiv ℝ v x
  have hA : ‖A‖ ≤ 3*b := (opNorm_le_sum_axis A).trans (calc
    _ ≤ ∑ _i : Fin 3, b := sum_le_sum fun i _ => h i
    _ = _ := by simp)
  have eq : curl u x-curl v x = curl A 0 := by
    simp only [curl,ContinuousLinearMap.fderiv]
    apply PiLp.ext
    intro i
    fin_cases i <;> simp [A,sub_apply,PiLp.sub_apply] <;> ring
  rw [eq]
  exact (linearCurl_norm_le A).trans ((mul_le_mul_of_nonneg_left hA (by norm_num : (0:ℝ) ≤ 4)).trans_eq (by ring))

theorem exists_finite_oldWindow_curl_constant :
    ∃ K : ℝ, 0 < K ∧ ∀ {z S : ℝ} (_hz : 2 ≤ z) (j N : ℕ)
      (u : Fin (N+1) → Flow) (T : Fin N → ℝ) (_sub : ∀ i, S ≤ T i) (q : Fin N → ℕ)
      (_hThree : ∀ i, 3 ≤ q i)
      (V : (i : Fin N) → List Space → Trace (T i) (HilbertSpatialL2 Space))
      (C : (i : Fin N) → List Space → Trace (T i) (HilbertSpatialL2 ℝ)),
      (∀ i t, HasSpatialWeakDerivativesTo (q i) (fun l => V i l t)) →
      (∀ i (t : Icc (0:ℝ) (T i)), (V i [] t : Space → Space) =ᵐ[volume]
        fun x => (u i.succ).v t x-(u i.castSucc).v t x) →
      (∀ i, ‖spatialSobolevTraceSize (V i) (q i)+spatialSobolevTraceSize (C i) (q i)‖ ≤
        (outerLayerFrequency z (j+i))⁻¹) →
      (∀ i t, t ∈ Icc 0 S → ContDiff ℝ ∞ ((u i).v t)) →
      ∀ t ∈ Icc 0 S, ∀ x, ‖curl ((u (Fin.last N)).v t) x-curl ((u 0).v t) x‖ ≤
        K*(∑ i : Fin N, (outerLayerFrequency z (j+i))⁻¹) ∧
        ‖curl ((u 0).v t) x‖-2*K*(outerLayerFrequency z j)⁻¹ ≤ ‖curl ((u (Fin.last N)).v t) x‖ := by
  obtain ⟨L,hL,sob⟩ := exists_outer_coordinate_word_bound (E := Space)
  let K := 12*L
  have hK : 0 < K := mul_pos (by norm_num) hL
  refine ⟨K,hK,?_⟩
  intro z S hz j N u T sub q hThree V C weak represents paid smooth t ht x
  let F (i : Fin (N+1)) := curl ((u i).v t) x
  let W (k : ℕ) := F ⟨min k N,Nat.lt_succ_of_le (Nat.min_le_right k N)⟩
  have agree (i : Fin (N+1)) : W i = F i := by simp only [W,min_eq_left (Nat.le_of_lt_succ i.isLt)]
  have increment (i : Fin N) : dist (F i.castSucc) (F i.succ) ≤ K*(outerLayerFrequency z (j+i))⁻¹ := by
    let s : Icc (0:ℝ) (T i) := ⟨t,ht.1,ht.2.trans (sub i)⟩
    let f := fun x => (u i.succ).v t x-(u i.castSucc).v t x
    have df := (smooth i.succ t ht).sub (smooth i.castSucc t ht)
    have hn := (norm_le_norm_add_of_nonneg_traces
      (spatialSobolevTraceSize (V i) (q i)) (spatialSobolevTraceSize (C i) (q i))
      (fun _ => Real.sqrt_nonneg _) (fun _ => Real.sqrt_nonneg _)).trans (paid i)
    have cols (k : Fin 3) :
        ‖fderiv ℝ ((u i.succ).v t) x (axis k)-fderiv ℝ ((u i.castSucc).v t) x (axis k)‖ ≤
          L*(outerLayerFrequency z (j+i))⁻¹ := by
      have h := (sob (V i) s f df (weak i s) (represents i s) [k] (hThree i) x).trans
        (mul_le_mul_of_nonneg_left hn hL.le)
      change ‖fderiv ℝ f x (axis k)‖ ≤ _ at h
      rw [show fderiv ℝ f x = fderiv ℝ ((u i.succ).v t) x-fderiv ℝ ((u i.castSucc).v t) x from
        ((smooth i.succ t ht).differentiable (by simp) x).hasFDerivAt.sub
        ((smooth i.castSucc t ht).differentiable (by simp) x).hasFDerivAt |>.fderiv] at h
      exact h
    rw [dist_comm,dist_eq_norm]
    exact (two_fields_curl_diff cols).trans_eq (by dsimp only [K]; ring)
  have telescope := dist_le_range_sum_of_dist_le (f := W) (d := fun k => K*(outerLayerFrequency z (j+k))⁻¹)
    N (fun {k} hk => by
      let i : Fin N := ⟨k,hk⟩
      exact (agree i.castSucc).symm ▸ (agree i.succ).symm ▸ increment i)
  rw [← Fin.sum_univ_eq_sum_range,← mul_sum] at telescope
  change dist (W (0 : Fin (N+1))) (W (Fin.last N)) ≤ _ at telescope
  rw [agree,agree,dist_comm,dist_eq_norm] at telescope
  have tail := (finite_oldWindow_sobolev_sum hz j N 0 T sub q (fun _ => Nat.zero_le _) V C paid).2
  have loss := telescope.trans (mul_le_mul_of_nonneg_left tail hK.le)
  have reverse := norm_sub_norm_le (F 0) (F (Fin.last N))
  rw [norm_sub_rev] at reverse
  exact ⟨telescope,by change ‖F 0‖-2*K*(outerLayerFrequency z j)⁻¹ ≤ ‖F (Fin.last N)‖;
                       linarith only [loss,reverse]⟩

end ChaplyginBlowup.Acoustic
