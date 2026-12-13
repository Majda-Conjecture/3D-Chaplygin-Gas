import ChaplyginBlowup.SobolevData
import ChaplyginBlowup.WeakFourierRealTrace
import ChaplyginBlowup.SmoothSpatialL2Jets
import ChaplyginBlowup.CoordinateDerivativeTensors

/-! Integer-order Fourier size of the actual compact initial perturbation,
in terms of the ordinary spatial tensors estimated by the truncation. -/

noncomputable section
open Filter MeasureTheory Set Finset
open scoped ENNReal ContDiff
namespace ChaplyginBlowup.Gluing

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [CompleteSpace E]

/-- A square-integrable spatial tensor bound controls the actual weighted
Fourier representative, including for noncompact differences of data. -/
theorem exists_weightedProjection_of_tensor_bounds {f : Space → E} (hf : ContDiff ℝ ∞ f)
    (P : E →L[ℝ] ℝ) (hP : ∀ v, ‖P v‖ ≤ ‖v‖) (m : ℕ)
    {B : ℝ} (hB : 0 ≤ B) (hT : ∀ j ≤ m,
      eLpNorm (iteratedFDeriv ℝ j f) 2 (volume : Measure Space) ≤ ENNReal.ofReal B) :
    ∃ u G : Sobolev.SpatialL2, (u : Space → ℂ) =ᵐ[volume] (fun x => (P (f x) : ℂ)) ∧
      Sobolev.IsWeightedTransform m u G ∧ ‖G‖ ≤ (2:ℝ)^m*B := by
  classical
  have hMem (l : List (Fin 3)) (hl : l.length ≤ m) :
      MemLp (orderedDerivative (l.map axis) f) 2 (volume : Measure Space) := by
    refine ⟨(contDiffOn_univ.mp (orderedDerivative_contDiffOn isOpen_univ _ hf.contDiffOn)).continuous.aestronglyMeasurable,?_⟩
    apply lt_of_le_of_lt _ ((hT _ hl).trans_lt ENNReal.ofReal_lt_top)
    apply eLpNorm_mono_ae
    filter_upwards with x
    have h := (iteratedFDeriv ℝ l.length f x).le_opNorm (fun j => axis (l.get j))
    rw [iteratedFDeriv_apply_coordinateWord l.length l.get hf x,List.ofFn_get] at h
    simpa [axis,PiLp.norm_single] using h
  obtain ⟨J,hRep,hD⟩ := exists_smoothSpatialL2Jets hf m hMem
  let A := Complex.ofRealCLM.comp P
  let V (l : List Space) := A.compLpL 2 (volume : Measure Space) (J l)
  have hV : HasSpatialWeakDerivativesTo m V := fun l e hl => (hD l hl e).compLpL A
  obtain ⟨G,hG,hSq⟩ := Sobolev.exists_weightedTransform_of_weakCoordinateJets m V hV
  refine ⟨V [],G,?_,hG,?_⟩
  · filter_upwards [A.coeFn_compLpL (p := 2) (μ := (volume : Measure Space)) (J []),hRep [] (by simp)] with x hA hJ
    change (A.compLpL 2 (volume : Measure Space) (J [])) x = _
    rw [hA,hJ]
    rfl
  have hb (k : ℕ) (hk : k ≤ m) (I : Fin k → Fin 3) : ‖V (List.ofFn (fun j => axis (I j)))‖ ≤ B := by
    let w := List.ofFn (fun j => axis (I j))
    have hw : w.length ≤ m := by simpa only [w,List.length_ofFn] using hk
    have hN : eLpNorm ((V w) : Space → ℂ) 2 volume ≤ eLpNorm (iteratedFDeriv ℝ k f) 2 volume := by
      apply eLpNorm_mono_ae
      filter_upwards [A.coeFn_compLpL (p := 2) (μ := (volume : Measure Space)) (J w),hRep w hw] with x hA hJ
      change ‖(A.compLpL 2 (volume : Measure Space) (J w)) x‖ ≤ _
      rw [hA,hJ]
      change ‖((P (orderedDerivative w f x) : ℝ) : ℂ)‖ ≤ _
      rw [Complex.norm_real]
      refine (hP _).trans ?_
      rw [← iteratedFDeriv_apply_directionWord k (fun j => axis (I j)) hf x]
      simpa [axis,PiLp.norm_single] using (iteratedFDeriv ℝ k f x).le_opNorm (fun j => axis (I j))
    change ‖V w‖ ≤ B
    rw [Lp.norm_def]
    exact (ENNReal.toReal_mono ENNReal.ofReal_ne_top (hN.trans (hT k hk))).trans_eq (ENNReal.toReal_ofReal hB)
  have hCount (k : ℕ) (hk : k ≤ m) :
      (∑ I : Fin k → Fin 3, ‖V (List.ofFn (fun j => axis (I j)))‖^2) ≤ (3:ℝ)^k*B^2 := calc
    _ ≤ ∑ _I : Fin k → Fin 3, B^2 := sum_le_sum fun I _ => pow_le_pow_left₀ (norm_nonneg _) (hb k hk I) 2
    _ = _ := by simp [nsmul_eq_mul]
  have hBinom : (∑ k ∈ range (m+1), (m.choose k:ℝ)*(3:ℝ)^k) = (4:ℝ)^m := by
    simpa only [show (3:ℝ)+1 = 4 by norm_num,one_pow,mul_one,one_mul,mul_comm] using (add_pow (3:ℝ) 1 m).symm
  apply (sq_le_sq₀ (norm_nonneg G) (mul_nonneg (by positivity) hB)).mp
  rw [hSq]
  calc
    _ ≤ ∑ k ∈ range (m+1), (m.choose k:ℝ)*((3:ℝ)^k*B^2) :=
      sum_le_sum fun k hk => mul_le_mul_of_nonneg_left (hCount k (Nat.le_of_lt_succ (mem_range.mp hk))) (Nat.cast_nonneg _)
    _ = (4:ℝ)^m*B^2 := by simp only [← mul_assoc,← sum_mul,hBinom]
    _ = _ := by rw [mul_pow,← pow_mul,Nat.mul_comm m 2,pow_mul]; norm_num

/-- Bound one projected component in the normalization of the manuscript. -/
theorem hsSq_compact_projection_le {f : Space → E} (hf : ContDiff ℝ ∞ f)
    (hc : HasCompactSupport f) (P : E →L[ℝ] ℝ) (hP : ∀ v, ‖P v‖ ≤ ‖v‖) (m : ℕ)
    {B : ℝ} (hB : 0 ≤ B) (hT : ∀ j ≤ m,
      eLpNorm (iteratedFDeriv ℝ j f) 2 (volume : Measure Space) ≤ ENNReal.ofReal B) :
    hsSq m (fun x => P (f x)) ≤ ENNReal.ofReal (((2:ℝ)^m*B)^2) := by
  obtain ⟨u,G,hu,hG,hBound⟩ := exists_weightedProjection_of_tensor_bounds hf P hP m hB hT
  have hcP : HasCompactSupport (fun x => P (f x)) := hc.comp_left (g := P) P.map_zero
  obtain ⟨v,g,hv,hg,hNorm⟩ := Sobolev.exists_weighted_transform_of_compact (m:ℝ) (P.contDiff.comp hf) hcP
  have hBase : v = u := Lp.ext (hv.trans hu.symm)
  rw [hBase] at hg
  have hSame : g = G := Lp.ext (hg.trans hG.symm)
  change hsSq m (P ∘ f) ≤ _
  rw [← ENNReal.ofReal_toReal (hsSq_lt_top m (P.contDiff.comp hf) hcP).ne,← hNorm,hSame]
  exact ENNReal.ofReal_le_ofReal (pow_le_pow_left₀ (norm_nonneg G) hBound 2)

/-- The order-dependent constant is independent of the support radius, the
data and the Mach number. Both summands use the original Fourier integral. -/
theorem dataSize_le_of_compact_tensor_bounds (d : Data) (m : ℕ)
    (hv : ContDiff ℝ ∞ d.v) (hvc : HasCompactSupport d.v)
    (hr : ContDiff ℝ ∞ (fun x => d.ρ x-1)) (hrc : HasCompactSupport (fun x => d.ρ x-1))
    {Bv Br : ℝ} (hBv : 0 ≤ Bv) (hBr : 0 ≤ Br)
    (hV : ∀ j ≤ m, eLpNorm (iteratedFDeriv ℝ j d.v) 2 (volume : Measure Space) ≤ ENNReal.ofReal Bv)
    (hR : ∀ j ≤ m, eLpNorm (iteratedFDeriv ℝ j (fun x => d.ρ x-1)) 2 (volume : Measure Space) ≤ ENNReal.ofReal Br) :
    dataSize m d ≤ ENNReal.ofReal ((2:ℝ)^m*(2*Bv+Br)) := by
  let V := (2:ℝ)^m*Bv
  let H := (2:ℝ)^m*Br
  have hv₀ : 0 ≤ V := by dsimp [V]; positivity
  have hr₀ : 0 ≤ H := by dsimp [H]; positivity
  have hvel (i : Fin 3) : hsSq m (fun x => d.v x i) ≤ ENNReal.ofReal (V^2) :=
    hsSq_compact_projection_le hv hvc (EuclideanSpace.proj i) (fun x => PiLp.norm_apply_le x i) m hBv hV
  have hden : hsSq m (fun x => d.ρ x-1) ≤ ENNReal.ofReal (H^2) :=
    hsSq_compact_projection_le hr hrc (ContinuousLinearMap.id ℝ ℝ) (fun _ => le_rfl) m hBr hR
  have hsum : (∑ i : Fin 3, hsSq m (fun x => d.v x i)) ≤ ENNReal.ofReal ((2*V)^2) := calc
    _ ≤ ∑ _i : Fin 3, ENNReal.ofReal (V^2) := sum_le_sum fun i _ => hvel i
    _ = ENNReal.ofReal (V^2+V^2+V^2) := by
      rw [Fin.sum_univ_three,ENNReal.ofReal_add (add_nonneg (sq_nonneg _) (sq_nonneg _)) (sq_nonneg _),ENNReal.ofReal_add (sq_nonneg _) (sq_nonneg _)]
    _ ≤ _ := ENNReal.ofReal_le_ofReal (by nlinarith [sq_nonneg V])
  have hsqrt (a : ℝ) (ha : 0 ≤ a) : (ENNReal.ofReal (a^2))^(1/2:ℝ) = ENNReal.ofReal a := by
    rw [ENNReal.ofReal_pow ha 2,← ENNReal.rpow_two,← ENNReal.rpow_mul]
    norm_num
  have h := add_le_add (ENNReal.rpow_le_rpow hsum (by norm_num : (0:ℝ) ≤ 1/2))
    (ENNReal.rpow_le_rpow hden (by norm_num : (0:ℝ) ≤ 1/2))
  rw [hsqrt _ (mul_nonneg (by norm_num) hv₀),hsqrt _ hr₀,← ENNReal.ofReal_add (mul_nonneg (by norm_num) hv₀) hr₀] at h
  change _ ≤ ENNReal.ofReal ((2:ℝ)^m*(2*Bv+Br))
  have hCost : 2*V+H = (2:ℝ)^m*(2*Bv+Br) := by dsimp [V,H]; ring
  simpa only [dataSize,hCost] using h

end ChaplyginBlowup.Gluing
