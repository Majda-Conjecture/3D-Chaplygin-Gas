import ChaplyginBlowup.OuterOldWindowSobolevTail
import ChaplyginBlowup.SmoothBackgroundSobolevTrace
import ChaplyginBlowup.WeakSobolevTameProduct
import Mathlib.Analysis.Normed.Group.FunctionSeries

/-! Spatial jets of the same layer fields converge uniformly on every old
closed cylinder. Only the ordinary spatial Sobolev norm of each change
is used, with the order allowed to increase along the sequence. -/

noncomputable section

open Set Filter Finset MeasureTheory
open scoped ContDiff Topology

namespace ChaplyginBlowup.Acoustic

open TimeSobolev

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [CompleteSpace E]

/-- The embedding constant is independent of the spatial word, slab, and
largest available order. Two extra coordinate derivatives suffice. -/
theorem exists_outer_coordinate_word_bound :
    ∃ C : ℝ, 0 < C ∧ ∀ {T : ℝ} {m : ℕ}
      (G : List Space → Trace T (HilbertSpatialL2 E)) (t : Icc (0:ℝ) T)
      (f : Space → E), ContDiff ℝ ∞ f →
      HasSpatialWeakDerivativesTo m (fun l => G l t) →
      (G [] t : Space → E) =ᵐ[volume] f → ∀ l : List (Fin 3), l.length+2 ≤ m →
      ∀ x, ‖orderedDerivative (l.map axis) f x‖ ≤ C*‖spatialSobolevTraceSize G m‖ := by
  obtain ⟨c,hc,hSob⟩ := exists_smoothHilbert_wordSupBound (K := E)
  refine ⟨12*c,by positivity,?_⟩
  intro T m G t f hf hD h₀ l hl x
  have hs (w : List Space) : ContDiff ℝ ∞ (orderedDerivative w f) :=
    contDiffOn_univ.mp (orderedDerivative_contDiffOn isOpen_univ w hf.contDiffOn)
  have hRep (w : List Space) (hw : w.length ≤ m) :
      (G w t : Space → E) =ᵐ[volume] orderedDerivative w f := by
    induction w with
    | nil => exact h₀
    | cons e w ih =>
      have hlt : w.length < m := by simpa only [List.length_cons,Nat.succ_le_iff] using hw
      exact (hD w e hlt).ae_eq_fderiv_of_contDiff (hs w) (ih hlt.le)
  let M := ‖spatialSobolevTraceSize G m‖
  have hN (w : List (Fin 3)) (hw : w.length ≤ m) : ‖G (w.map axis) t‖ ≤ M := by
    apply ((G (w.map axis)).norm_coe_le_norm t).trans
    simpa only [List.ofFn_get] using norm_coordinate_traceWord_le_sobolevTraceSize G hw w.get
  have h := hSob (fun w => orderedDerivative w f) (fun w => G w t) m hs (fun _ _ _ => rfl)
    hRep (l.map axis) (by simpa only [List.length_map] using hl) x
  apply h.trans
  have hEach (i : Fin 3) :
      ‖G (l.map axis) t‖+2*‖G (axis i::l.map axis) t‖+
        ‖G (axis i::axis i::l.map axis) t‖ ≤ M+2*M+M :=
    add_le_add (add_le_add (hN l (by omega)) (mul_le_mul_of_nonneg_left
      (hN (i::l) (by simp only [List.length_cons]; omega)) (by norm_num)))
      (hN (i::i::l) (by simp only [List.length_cons]; omega))
  exact (mul_le_mul_of_nonneg_left (sum_le_sum fun i _ => hEach i) hc.le).trans_eq (by
    simp only [sum_const,card_univ,Fintype.card_fin,nsmul_eq_mul,Nat.cast_ofNat,M]
    ring)

/-- One limit on all old windows, obtained by telescoping the actual spatial
derivatives of `u`. For an admissible word its pointwise tail starts at
the first update after stage `n`. -/
theorem exists_outer_spatial_jet_limit {z : ℝ} (hz : 2 ≤ z)
    (T : ℕ → ℝ) (hT : Monotone T) (q : ℕ → ℕ) (hq : Monotone q)
    (hqTop : Tendsto q atTop atTop) (u : ℕ → SpaceTime → E)
    (G : (n : ℕ) → List Space → Trace (T n) (HilbertSpatialL2 E))
    (hOld : ∀ n (t : Icc (0:ℝ) (T n)), ContDiff ℝ ∞ (fun x => u n (t,x)))
    (hNew : ∀ n (t : Icc (0:ℝ) (T n)), ContDiff ℝ ∞ (fun x => u (n+1) (t,x)))
    (hWeak : ∀ n t, HasSpatialWeakDerivativesTo (q n) (fun l => G n l t))
    (hRep : ∀ n t, (G n [] t : Space → E) =ᵐ[volume] fun x => u (n+1) (t,x)-u n (t,x))
    (hStep : ∀ n, ‖spatialSobolevTraceSize (G n) (q n)‖ ≤ (outerLayerFrequency z n)⁻¹) :
    let J (n : ℕ) (l : List (Fin 3)) (p : SpaceTime) :=
      orderedDerivative (l.map axis) (fun x => u n (p.1,x)) p.2
    ∃ (Z : List (Fin 3) → SpaceTime → E) (C : ℝ), 0 < C ∧
      (∀ l j, TendstoUniformlyOn (fun n => J n l) (Z l) atTop (Icc 0 (T j) ×ˢ (Set.univ : Set Space))) ∧
      ∀ (l : List (Fin 3)) n, l.length+2 ≤ q n → ∀ p ∈ Icc 0 (T n) ×ˢ (Set.univ : Set Space),
        ‖Z l p-J n l p‖ ≤ C*(2*(outerLayerFrequency z n)⁻¹) := by
  intro J
  obtain ⟨C,hC,hSob⟩ := exists_outer_coordinate_word_bound (E := E)
  let D (l : List (Fin 3)) (n : ℕ) (p : SpaceTime) := J (n+1) l p-J n l p
  let Z (l : List (Fin 3)) (p : SpaceTime) := J 0 l p+∑' n, D l n p
  have hInc (l : List (Fin 3)) (n : ℕ) (hn : l.length+2 ≤ q n)
      (p : SpaceTime) (ht : p.1 ∈ Icc 0 (T n)) :
      ‖D l n p‖ ≤ C*(outerLayerFrequency z n)⁻¹ := by
    let t : Icc (0:ℝ) (T n) := ⟨p.1,ht⟩
    have h := hSob (G n) t (fun x => u (n+1) (t,x)-u n (t,x))
      ((hNew n t).sub (hOld n t)) (hWeak n t) (hRep n t) l hn p.2
    rw [orderedDerivative_sub isOpen_univ _ (hNew n t).contDiffOn (hOld n t).contDiffOn
      (mem_univ p.2)] at h
    exact h.trans (mul_le_mul_of_nonneg_left (hStep n) hC.le)
  have hTel (l : List (Fin 3)) (p : SpaceTime) (n : ℕ) :
      J 0 l p+∑ k ∈ range n, D l k p = J n l p := by
    induction n with
    | zero => simp
    | succ n ih => rw [sum_range_succ,← add_assoc,ih]; dsimp only [D]; abel
  have hSum (j : ℕ) : Summable (fun k : ℕ => C*(outerLayerFrequency z (j+k))⁻¹) :=
    (outerLayerFrequency_inverse_tail hz j).1.mul_left C
  have hU (l : List (Fin 3)) (j : ℕ) :
      TendstoUniformlyOn (fun n => J n l) (Z l) atTop (Icc 0 (T j) ×ˢ (Set.univ : Set Space)) := by
    have hs : Summable (fun n : ℕ => C*(outerLayerFrequency z n)⁻¹) := by simpa using hSum 0
    have hDiff : ∀ᶠ n : ℕ in atTop, ∀ p ∈ Icc 0 (T j) ×ˢ (univ : Set Space),
        ‖D l n p‖ ≤ C*(outerLayerFrequency z n)⁻¹ := by
      filter_upwards [eventually_ge_atTop j,(tendsto_atTop.1 hqTop) (l.length+2)] with n hnj hn p hp
      exact hInc l n hn p ⟨hp.1.1,hp.1.2.trans (hT hnj)⟩
    have h := tendstoUniformlyOn_tsum_nat_eventually (f := D l) hs hDiff
    apply Metric.tendstoUniformlyOn_iff.mpr
    intro ε hε
    filter_upwards [(Metric.tendstoUniformlyOn_iff.mp h) ε hε] with n hn p hp
    rw [← hTel l p n]
    simpa only [Z,dist_add_left] using hn p hp
  refine ⟨Z,C,hC,hU,?_⟩
  intro l n hn p hp
  let v (k : ℕ) := J (n+k) l p
  have hv : Tendsto v atTop (𝓝 (Z l p)) := by
    have h := (hU l n).tendsto_at hp
    simpa only [v,Nat.add_comm n] using (tendsto_add_atTop_iff_nat n).2 h
  have hd (k : ℕ) : dist (v k) (v k.succ) ≤ C*(outerLayerFrequency z (n+k))⁻¹ := by
    rw [dist_comm,dist_eq_norm]
    exact hInc l (n+k) (hn.trans (hq (Nat.le_add_right n k))) p
      ⟨hp.1.1,hp.1.2.trans (hT (Nat.le_add_right n k))⟩
  have hTail := dist_le_tsum_of_dist_le_of_tendsto₀ _ hd (hSum n) hv
  rw [tsum_mul_left] at hTail
  simpa only [v,Nat.add_zero,dist_eq_norm,norm_sub_rev] using
    hTail.trans (mul_le_mul_of_nonneg_left (outerLayerFrequency_inverse_tail_le_twice hz n) hC.le)

end ChaplyginBlowup.Acoustic
