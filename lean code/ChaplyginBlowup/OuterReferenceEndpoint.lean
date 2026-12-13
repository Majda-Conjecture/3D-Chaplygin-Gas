import ChaplyginBlowup.OuterReferenceEuler
import ChaplyginBlowup.OuterEndpointLink

/-! The closed radial limit and the smooth preterminal sound limit come
from the same stages. The separate seed sizes retain the velocity and
density powers of the Mach number. -/

noncomputable section

open Set Filter MeasureTheory
open scoped ContDiff Topology ZeroAtInfty

namespace ChaplyginBlowup.Acoustic

/-- The norms of the seed are kept separate for velocity and sound. The
reciprocal is taken on the closed curve, including the terminal time. -/
theorem outerReferenceFlow_solves_and_extends {T Mv Mc b : ℝ} (hT : 0 < T)
    (u : ℕ → Flow) (Z : List (Fin 3) → SpaceTime → AcousticFibre)
    (hZ : ContDiffOn ℝ ∞ (Z []) (Ico 0 T ×ˢ (univ : Set Space)))
    (hD : ∀ p ∈ Ico 0 T ×ˢ (univ : Set Space), HasFDerivWithinAt (Z [])
      (soundJetDifferential [] (fun w => Z w p)) (Ico 0 T ×ˢ univ) p)
    (hLimit : ∀ p ∈ Ico 0 T ×ˢ (univ : Set Space),
      Tendsto (fun n => flowSoundField (u n) p) atTop (𝓝 (Z [] p)))
    (V : ℕ → C(Icc (0:ℝ) T,C₀(Space,Space))) (C : ℕ → C(Icc (0:ℝ) T,C₀(Space,ℝ)))
    (hV : ∀ n t x, V n t x = (u n).v t x)
    (hC : ∀ n t x, C n t x = ((u n).ρ t x)⁻¹-1)
    (B : ℕ → ℝ → ℝ) (hBI : ∀ n, IntegrableOn (B n) (Ioi 0))
    (hB₀ : ∀ n s, 0 ≤ B n s) (hSum : Summable (fun n => ∫ s in Ioi (0:ℝ), B n s))
    (hBudget : (∑' n, ∫ s in Ioi (0:ℝ), B n s) ≤ b)
    (hV₀ : ∀ t x, ‖V 0 t x‖ ≤ Mv) (hC₀ : ∀ t x, ‖C 0 t x‖ ≤ Mc)
    (hMv : Mv+b ≤ 1) (hMc : Mc+b ≤ 1/3)
    (S : ℕ → ℝ) (hS : ∀ n, T < S n) (hu : ∀ n, SolvesOn (u n) (S n))
    (hDV : ∀ n (t : Icc (0:ℝ) T) x, ‖fderiv ℝ (fun y => (u (n+1)).v t y-(u n).v t y) x‖ ≤ B n ‖x‖)
    (hDC : ∀ n (t : Icc (0:ℝ) T) x,
      ‖fderiv ℝ (fun y => ((u (n+1)).ρ t y)⁻¹-((u n).ρ t y)⁻¹) x‖ ≤ B n ‖x‖) :
    let w := outerReferenceFlow (Z [])
    SolvesOn w T ∧ EndpointState w T ∧
      ∃ (v : C(Icc (0:ℝ) T,C₀(Space,Space))) (c r : C(Icc (0:ℝ) T,C₀(Space,ℝ))),
        (∀ t : Icc (0:ℝ) T, (t:ℝ) < T → ∀ x, v t x = w.v t x ∧ r t x = w.ρ t x-1) ∧
        ∀ t x, r t x = (1+c t x)⁻¹-1 ∧ ‖v t x‖ ≤ Mv+b ∧ ‖c t x‖ ≤ Mc+b ∧
          ‖r t x‖ ≤ (3/2)*(Mc+b) := by
  intro w
  have hSlice (n : ℕ) (t : Icc (0:ℝ) T) : ContDiff ℝ ∞ (fun x => flowSoundField (u n) (t,x)) :=
    (flowSoundField_contDiffOn (hu n)).comp_contDiff (contDiff_const.prodMk contDiff_id)
      (fun _ => ⟨⟨t.property.1,t.property.2.trans_lt (hS n)⟩,trivial⟩)
  have hVs (n : ℕ) (t : Icc (0:ℝ) T) : ContDiff ℝ 1 (fun x => V (n+1) t x-V n t x) := by
    simp only [hV]
    exact (((WithLp.sndL 2 ℝ ℝ Space).contDiff.comp (hSlice (n+1) t)).sub
      ((WithLp.sndL 2 ℝ ℝ Space).contDiff.comp (hSlice n t))).of_le (by simp)
  have hCs (n : ℕ) (t : Icc (0:ℝ) T) : ContDiff ℝ 1 (fun x => C (n+1) t x-C n t x) := by
    simp only [hC]
    exact (((WithLp.fstL 2 ℝ ℝ Space).contDiff.comp (hSlice (n+1) t)).sub
      ((WithLp.fstL 2 ℝ ℝ Space).contDiff.comp (hSlice n t))).of_le (by simp)
  obtain ⟨v,hv⟩ := radial_limit_of_curve V B hBI hB₀ hSum hBudget hV₀ hVs
    (fun n t x => by simpa only [hV] using hDV n t x)
  obtain ⟨c,hc⟩ := radial_limit_of_curve C B hBI hB₀ hSum hBudget hC₀ hCs
    (fun n t x => by simpa only [hC,sub_sub_sub_cancel_right] using hDC n t x)
  have hLeft (t : Icc (0:ℝ) T) (ht : (t:ℝ) < T) (x : Space) :
      v t x = (Z [] (t,x)).snd ∧ c t x = (Z [] (t,x)).fst := by
    have h := hLimit (t,x) ⟨⟨t.property.1,ht⟩,mem_univ _⟩
    have hv' := ((WithLp.sndL 2 ℝ ℝ Space).continuous.tendsto _).comp h
    have hc' := ((WithLp.fstL 2 ℝ ℝ Space).continuous.tendsto _).comp h
    exact ⟨tendsto_nhds_unique (hv t x).1 (hv'.congr' (Eventually.of_forall fun n => (hV n t x).symm)),
      tendsto_nhds_unique (hc t x).1 (hc'.congr' (Eventually.of_forall fun n => (hC n t x).symm))⟩
  have hBound (t : Icc (0:ℝ) T) (x : Space) : 2/3 ≤ 1+c t x := by
    have h := (abs_le.mp (((hc t x).2).trans hMc)).1
    linarith only [h]
  have hPos (p : SpaceTime) (hp : p ∈ Ico 0 T ×ˢ (univ : Set Space)) : 0 < 1+(Z [] p).fst := by
    let t : Icc (0:ℝ) T := ⟨p.1,hp.1.1,hp.1.2.le⟩
    have h := hBound t p.2
    rw [(hLeft t hp.1.2 p.2).2] at h
    exact (by norm_num : (0:ℝ) < 2/3).trans_le h
  obtain ⟨r,hr⟩ := exists_densityCurve_of_soundCurve (by norm_num : (0:ℝ) < 2/3) c hBound
  refine ⟨outerReferenceFlow_solvesOn hT Z hZ hD hPos,
    endpoint_of_soundCurve v c (fun t x => (hv t x).2.trans hMv)
      (fun t x => (hc t x).2.trans hMc) (fun t ht x => ⟨(hLeft t ht x).1,?_⟩),
    v,c,r,fun t ht x => ⟨(hLeft t ht x).1,?_⟩,?_⟩
  · change 1+c t x = ((1+(Z [] (t,x)).fst)⁻¹)⁻¹
    rw [(hLeft t ht x).2,inv_inv]
  · rw [hr,(hLeft t ht x).2]
    rfl
  · intro t x
    refine ⟨hr t x,(hv t x).2,(hc t x).2,?_⟩
    have hLo := hBound t x
    have hPos := (by norm_num : (0:ℝ) < 2/3).trans_le hLo
    have hEq : (1+c t x)⁻¹-1 = -(c t x)/(1+c t x) := by field_simp; ring
    rw [hr,hEq,norm_div,norm_neg,Real.norm_of_nonneg hPos.le]
    apply (div_le_iff₀ hPos).mpr
    have hNon := (norm_nonneg _).trans (hc t x).2
    have h := mul_le_mul_of_nonneg_left hLo (mul_nonneg (by norm_num : (0:ℝ) ≤ 3/2) hNon)
    linarith only [h,(hc t x).2]

end ChaplyginBlowup.Acoustic
