import ChaplyginBlowup.CompactInitialFourierSize

/-! Read the Taylor increment's derivative estimates in the same Fourier
norm used in the real-order band argument. -/

noncomputable section

open MeasureTheory Finset
open scoped ContDiff

namespace ChaplyginBlowup.Sobolev

theorem exists_taylor_fourier_budget_of_ordered_derivatives
    {f : Space → ℝ} (hf : ContDiff ℝ ∞ f) (m : ℕ) {A r : ℝ} (hA : 0 ≤ A) (hr : 1 ≤ r)
    (jets : ∀ w : List Space, w.length ≤ m → (∀ e ∈ w, ‖e‖ ≤ 1) →
      MemLp (orderedDerivative w f) 2 volume ∧ lpNorm (orderedDerivative w f) 2 volume ≤ A*r^w.length) :
    ∃ u G : SpatialL2, (u : Space → ℂ) =ᵐ[volume] (fun x => (f x : ℂ)) ∧
      IsWeightedTransform m u G ∧ ‖u‖ ≤ A ∧ ‖G‖ ≤ A*(6*r)^m := by
  let B := A*(3*r)^m
  have h3 : 1 ≤ 3*r := by linarith only [hr]
  have hB : 0 ≤ B := mul_nonneg hA (pow_nonneg (zero_le_one.trans h3) _)
  have coordinates (k : ℕ) (hk : k ≤ m) (w : Fin k → Fin 3) :
      MemLp (orderedDerivative ((List.ofFn w).map axis) f) 2 volume ∧
      lpNorm (orderedDerivative ((List.ofFn w).map axis) f) 2 volume ≤ A*r^k := by
    have hLen : ((List.ofFn w).map axis).length = k := by simp
    have hUnit : ∀ e ∈ (List.ofFn w).map axis, ‖e‖ ≤ 1 := by
      intro e he
      obtain ⟨i,_,rfl⟩ := List.mem_map.mp he
      simp [axis,PiLp.norm_single]
    simpa only [hLen] using jets ((List.ofFn w).map axis) (hLen.trans_le hk) hUnit
  have tensors (k : ℕ) (hk : k ≤ m) :
      eLpNorm (iteratedFDeriv ℝ k f) 2 (volume : Measure Space) ≤ ENNReal.ofReal B := by
    obtain ⟨hMem,hLp⟩ := iteratedFDeriv_memLp_of_coordinateWord k hf (fun w => (coordinates k hk w).1)
    have total : (∑ w : Fin k → Fin 3, lpNorm
        (orderedDerivative ((List.ofFn w).map axis) f) 2 volume) ≤ (3:ℝ)^k*(A*r^k) := calc
      _ ≤ ∑ _w : Fin k → Fin 3, A*r^k := sum_le_sum fun w _ => (coordinates k hk w).2
      _ = _ := by simp [nsmul_eq_mul]
    have order : (3:ℝ)^k*(A*r^k) ≤ B := calc
      _ = A*(3*r)^k := by rw [mul_pow]; ring
      _ ≤ B := mul_le_mul_of_nonneg_left (pow_le_pow_right₀ h3 hk) hA
    rw [← ENNReal.ofReal_toReal hMem.2.ne, toReal_eLpNorm hMem.1]
    exact ENNReal.ofReal_le_ofReal (hLp.trans (total.trans order))
  obtain ⟨u,G,hRep,hG,hBound⟩ := Gluing.exists_weightedProjection_of_tensor_bounds hf
    (ContinuousLinearMap.id ℝ ℝ) (fun _ => le_rfl) m hB tensors
  change (u : Space → ℂ) =ᵐ[volume] fun x => (f x : ℂ) at hRep
  refine ⟨u,G,hRep,hG,?_,hBound.trans_eq ?_⟩
  · obtain ⟨fMem,fNorm⟩ := jets [] (by simp) (by simp)
    change MemLp f 2 volume at fMem
    have hSame : eLpNorm (u : Space → ℂ) 2 volume = eLpNorm f 2 volume := by
      apply eLpNorm_congr_norm_ae
      filter_upwards [hRep] with x hx
      rw [hx,Complex.norm_real]
    rw [Lp.norm_def, hSame, toReal_eLpNorm fMem.1]
    simpa only [orderedDerivative,List.length_nil,pow_zero,mul_one] using fNorm
  · dsimp only [B]
    rw [show 6*r = 2*(3*r) by ring, mul_pow (2:ℝ) (3*r)]
    ring

end ChaplyginBlowup.Sobolev
