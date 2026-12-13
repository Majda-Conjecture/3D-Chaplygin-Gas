import ChaplyginBlowup.PiolaFixedOrderBudget
import ChaplyginBlowup.WeakFourierRealTrace
import ChaplyginBlowup.SlabSpatialWeakDerivative

/-! The (L²_t H^m_a) norm of the label velocity and the two sources is
read from the same space-first weak derivatives. -/

noncomputable section

open Finset Filter MeasureTheory ContinuousLinearMap Set
open scoped ContDiff ENNReal RealInnerProductSpace

namespace ChaplyginBlowup.Acoustic

open TimeSobolev

/-- The integer-order Sobolev norm, expressed using the derivative expansion
of the Fourier weight. -/
def labelTimeSobolevNorm {T : ℝ} (U : List Space → spaceFirstL2 T) (m : ℕ) : ℝ :=
  Real.sqrt (∑ k ∈ range (m+1), (m.choose k:ℝ)*
    ∑ I : Fin k → Fin 3, ‖U ((List.ofFn I).map axis)‖^2)

theorem labelTimeSobolevNorm_nonneg {T : ℝ} (U : List Space → spaceFirstL2 T) (m : ℕ) :
    0 ≤ labelTimeSobolevNorm U m :=
  Real.sqrt_nonneg _

private theorem labelTimeSobolevNorm_sq {T : ℝ} (U : List Space → spaceFirstL2 T) (m : ℕ) :
    (labelTimeSobolevNorm U m)^2 = ∑ k ∈ range (m+1), (m.choose k:ℝ)*
      ∑ I : Fin k → Fin 3, ‖U ((List.ofFn I).map axis)‖^2 :=
  Real.sq_sqrt (sum_nonneg fun _ _ => mul_nonneg (Nat.cast_nonneg _) (sum_nonneg fun _ _ => sq_nonneg _))

theorem spatialWordMaximum_le_labelTimeSobolevNorm {T : ℝ} (U : List Space → spaceFirstL2 T)
    {k m : ℕ} (hk : k ≤ m) : spatialWordMaximum U k ≤ labelTimeSobolevNorm U m := by
  apply sup'_le
  intro I _
  apply (sq_le_sq₀ (norm_nonneg _) (labelTimeSobolevNorm_nonneg _ _)).mp
  rw [labelTimeSobolevNorm_sq]
  let a (j : ℕ) := ∑ J : Fin j → Fin 3, ‖U ((List.ofFn J).map axis)‖^2
  have ha (j : ℕ) : 0 ≤ a j := sum_nonneg fun _ _ => sq_nonneg _
  have hChoose : (1:ℝ) ≤ m.choose k := by exact_mod_cast Nat.choose_pos hk
  calc
    _ ≤ a k := single_le_sum (fun _ _ => sq_nonneg _) (mem_univ I)
    _ ≤ (m.choose k:ℝ)*a k := le_mul_of_one_le_left (ha k) hChoose
    _ ≤ _ := single_le_sum (f := fun j => (m.choose j:ℝ)*a j)
      (fun j _ => mul_nonneg (Nat.cast_nonneg _) (ha j)) (mem_range.mpr (Nat.lt_succ_of_le hk))

theorem labelTimeSobolevNorm_le_of_wordMaximum {T M : ℝ} (U : List Space → spaceFirstL2 T)
    (m : ℕ) (hM : 0 ≤ M) (hU : ∀ k ≤ m, spatialWordMaximum U k ≤ M) :
    labelTimeSobolevNorm U m ≤ (2:ℝ)^m*M := by
  apply (sq_le_sq₀ (labelTimeSobolevNorm_nonneg _ _) (by positivity)).mp
  rw [labelTimeSobolevNorm_sq]
  have hCount (k : ℕ) (hk : k ≤ m) :
      (∑ I : Fin k → Fin 3, ‖U ((List.ofFn I).map axis)‖^2) ≤ (3:ℝ)^k*M^2 := by
    calc
      _ ≤ ∑ _I : Fin k → Fin 3, M^2 := sum_le_sum fun I _ =>
        pow_le_pow_left₀ (norm_nonneg _) ((norm_weakWord_le_maximum U I).trans (hU k hk)) 2
      _ = _ := by
        simp only [sum_const,card_univ,Fintype.card_fun,Fintype.card_fin,nsmul_eq_mul,
          Nat.cast_pow,Nat.cast_ofNat]
  have hBinom : (∑ k ∈ range (m+1), (m.choose k:ℝ)*(3:ℝ)^k) = (4:ℝ)^m := by
    simpa only [show (3:ℝ)+1 = 4 by norm_num,one_pow,mul_one,one_mul,mul_comm] using
      (add_pow (3:ℝ) 1 m).symm
  calc
    _ ≤ ∑ k ∈ range (m+1), (m.choose k:ℝ)*((3:ℝ)^k*M^2) :=
      sum_le_sum fun k hk => mul_le_mul_of_nonneg_left
        (hCount k (Nat.lt_succ_iff.mp (mem_range.mp hk))) (Nat.cast_nonneg _)
    _ = (4:ℝ)^m*M^2 := by
      simp only [← mul_assoc]
      rw [← sum_mul,hBinom]
    _ = _ := by rw [mul_pow,← pow_mul,Nat.mul_comm m 2,pow_mul] <;> norm_num

private theorem label_L2_norm_sq {X E : Type*} [MeasurableSpace X] [NormedAddCommGroup E]
    [InnerProductSpace ℝ E] {μ : Measure X} (f : Lp E 2 μ) :
    ‖f‖^2 = ∫ x, ‖f x‖^2 ∂μ := by
  rw [← real_inner_self_eq_norm_sq,L2.inner_def]
  simp only [real_inner_self_eq_norm_sq]

private theorem sum_L2_norm_sq_of_ae {X E K : Type*} [MeasurableSpace X]
    [NormedAddCommGroup E] [InnerProductSpace ℝ E] [NormedAddCommGroup K] [InnerProductSpace ℝ K]
    {μ : Measure X} (u : Lp E 2 μ) (v : Fin 3 → Lp K 2 μ)
    (h : ∀ᵐ x ∂μ, (∑ i, ‖v i x‖^2) = ‖u x‖^2) :
    (∑ i, ‖v i‖^2) = ‖u‖^2 := by
  have hInt (i : Fin 3) : Integrable (fun x => ‖v i x‖^2) μ := by
    simpa only [real_inner_self_eq_norm_sq] using L2.integrable_inner (𝕜 := ℝ) (v i) (v i)
  calc
    (∑ i, ‖v i‖^2) = ∑ i, ∫ x, ‖v i x‖^2 ∂μ :=
      sum_congr rfl (fun i _ => label_L2_norm_sq (v i))
    _ = ∫ x, ∑ i, ‖v i x‖^2 ∂μ := (integral_finsetSum _ (fun i _ => hInt i)).symm
    _ = ∫ x, ‖u x‖^2 ∂μ := integral_congr_ae h
    _ = _ := (label_L2_norm_sq u).symm

set_option maxHeartbeats 9000000 in
/-- Identify the derivative expression with the Fourier norm of the original
field, slice by slice, with the exact Euclidean norm across components. -/
theorem exists_labelTimeSobolevNorm_fourier {T : ℝ} (m : ℕ)
    (U : List Space → spaceFirstL2 T) (hU : HasSpatialWeakDerivativesTo m U) :
    let L (i : Fin 3) := Complex.ofRealCLM.comp (EuclideanSpace.proj i : Space →L[ℝ] ℝ)
    let A (i : Fin 3) := (L i).compLpL 2 (volume : Measure Space)
    ∃ G : Fin 3 → TimeL2 T Sobolev.SpatialL2,
      (∀ i, ∀ᵐ t ∂timeMeasure T,
        Sobolev.IsWeightedTransform m (A i ((slabSpatialSlices T).symm (U []) t)) (G i t)) ∧
      (labelTimeSobolevNorm U m)^2 = ∑ i, ‖G i‖^2 := by
  intro L A
  let V (l : List Space) := (slabSpatialSlices T).symm (U l)
  let W (i : Fin 3) (l : List Space) := (A i).compLpL 2 (timeMeasure T) (V l)
  have hV : HasTimeL2SpatialWeakDerivativesTo m V := by
    intro l e hl
    apply ae_isSpatialWeakDerivative_of_slabSpatialSlices
    simpa only [V,LinearIsometryEquiv.apply_symm_apply] using hU l e hl
  have hW (i : Fin 3) : HasTimeL2SpatialWeakDerivativesTo m (W i) :=
    hV.map (A i) (fun _ _ _ h => h.compLpL (L i))
  choose G hG hNorm using fun i => Sobolev.exists_weightedTransform_timeL2_of_weakCoordinateJets m (W i) (hW i)
  refine ⟨G,?_,?_⟩
  · intro i
    filter_upwards [hG i, (A i).coeFn_compLpL (V [])] with t hg h
    change W i [] t = A i (V [] t) at h
    rwa [h] at hg
  · have hEnergy (l : List Space) : (∑ i, ‖W i l‖^2) = ‖V l‖^2 := by
      apply sum_L2_norm_sq_of_ae
      have ht : ∀ᵐ t ∂timeMeasure T, ∀ i, W i l t = A i (V l t) :=
        ae_all_iff.mpr (fun i => (A i).coeFn_compLpL (V l))
      filter_upwards [ht] with t h
      simp only [h]
      apply sum_L2_norm_sq_of_ae
      have hx : ∀ᵐ x ∂(volume : Measure Space), ∀ i, A i (V l t) x = L i (V l t x) :=
        ae_all_iff.mpr (fun i => (L i).coeFn_compLpL (V l t))
      filter_upwards [hx] with x h
      rw [EuclideanSpace.real_norm_sq_eq (V l t x)]
      apply sum_congr rfl
      intro i _
      rw [h i]
      change ‖((V l t x i : ℝ):ℂ)‖^2 = (V l t x i)^2
      rw [Complex.norm_real,Real.norm_eq_abs,sq_abs]
    have hWeighted (i : Fin 3) :
        ‖G i‖^2 = ∑ k ∈ range (m+1), (m.choose k:ℝ)*
          ∑ I : Fin k → Fin 3, ‖W i ((List.ofFn I).map axis)‖^2 := by
      simpa only [List.map_ofFn,Function.comp_def] using hNorm i
    symm
    calc
      (∑ i, ‖G i‖^2) = ∑ k ∈ range (m+1), (m.choose k:ℝ)*
          ∑ I : Fin k → Fin 3, ∑ i, ‖W i ((List.ofFn I).map axis)‖^2 := by
        simp_rw [hWeighted,mul_sum]
        rw [sum_comm]
        apply sum_congr rfl
        intro k _
        exact sum_comm
      _ = _ := by
        rw [labelTimeSobolevNorm_sq]
        simp only [hEnergy,V,LinearIsometryEquiv.norm_map]

set_option maxHeartbeats 12500000 in
/-- Apply the projected fixed-coordinate estimate to the Sobolev norms of
the label velocity and both sources. The high coefficient norm occurs
only in the term multiplying the fixed low-order source norm. -/
theorem exists_piolaFixedOrder_labelSobolev_bound :
    ∃ K : ℝ, 0 < K ∧
    ∀ {T κ : ℝ} (hT : 0 ≤ T) (hκ : 0 < κ) {b m n : ℕ}, 4 ≤ b → b ≤ m → m ≤ n →
    ∀ (G D : List Space → SpaceTime → Space →L[ℝ] Space)
      (hG : ∀ l : List Space, l.length ≤ n → MemLp (G l) ∞ (labelSlabMeasure T))
      (hD : ∀ l : List Space, l.length ≤ n → MemLp (D l) ∞ (labelSlabMeasure T))
      (u d₀ d₁ : List Space → spaceFirstL2 T) (hu : HasSpatialWeakDerivativesTo n u),
    ∀ {B₀ B₁ Bsup : ℝ}, 0 < B₀ → 0 ≤ B₁ → 0 ≤ Bsup →
    (∀ I : List (Fin 3), I ≠ [] → I.length ≤ b →
      ∀ᵐ z ∂labelSlabMeasure T, ‖G (I.map axis) z‖ ≤ Bsup) →
    (∀ I : List (Fin 3), I ≠ [] → I.length ≤ b →
      ∀ᵐ z ∂labelSlabMeasure T, ‖D (I.map axis) z‖ ≤ Bsup) →
    (∀ C ∈ ({G,D} : Set (List Space → SpaceTime → Space →L[ℝ] Space)),
      ∃ C₀ : List Space → SpaceTime → Space →L[ℝ] Space,
        let a (t : ℝ) (j : List Space) (x : Space) := spatialOperatorEntries (C₀ j (t,x))
        ∀ᵐ t ∂timeMeasure T,
          (∀ j ≠ [], ∀ x, C₀ j (t,x) = C j (t,x)) ∧
          (∀ j, ContDiff ℝ ∞ (a t j)) ∧
          (∀ j (e : Space) x, fderiv ℝ (a t j) x e = a t (e::j) x) ∧
          (∀ j : List Space, j.length ≤ m → MemLp (a t j) 2 (volume : Measure Space)) ∧
          (∀ J : List (Fin 3), J.length ≤ b → lpNorm (a t (J.map axis)) 2 volume ≤ B₀) ∧
          ∀ J : List (Fin 3), J.length ≤ m → lpNorm (a t (J.map axis)) 2 volume ≤ B₁) →
    (∀ l : List Space, l.length ≤ m → κ*‖u l‖ ≤
      ‖d₀ l-spatialWeakCommutator (piolaSlabMultiplierTo n hG) u l‖+
      (T/Real.pi)*‖d₁ l-spatialWeakCommutator (piolaSlabMultiplierTo n hD) u l‖) →
    let F (r : ℕ) := labelTimeSobolevNorm d₀ r+(T/Real.pi)*labelTimeSobolevNorm d₁ r
    let R₀ := max 2 ((1+T/Real.pi)*(2:ℝ)^b*Bsup/κ)
    let L := R₀^(1+2*b)*(F b/κ)
    let C₀ := (1+T/Real.pi)*K*B₀*(6:ℝ)^m
    let C₁ := (1+T/Real.pi)*K*B₁*(2:ℝ)^m*(3:ℝ)^(b+1)
    let R := max 2 (C₀/κ)
    let S := L+(F m+C₁*L)/κ
    labelTimeSobolevNorm u m ≤ (2:ℝ)^m*(R^(1+2*(m-b))*S) := by
  obtain ⟨K,hK,hBound⟩ := exists_piolaFixedOrder_wordMaximum_bound
  refine ⟨K,hK,?_⟩
  intro T κ hT hκ b m n hb hbm hmn G D hG hD u d₀ d₁ hu B₀ B₁ Bsup
    hB₀ hB₁ hBsup hGsup hDsup hCoeff hEq F R₀ L C₀ C₁ R S
  have hF (r : ℕ) : 0 ≤ F r := add_nonneg (labelTimeSobolevNorm_nonneg _ _)
    (mul_nonneg (div_nonneg hT Real.pi_pos.le) (labelTimeSobolevNorm_nonneg _ _))
  have hSource {j r : ℕ} (hj : j ≤ r) :
      spatialWordMaximum d₀ j+(T/Real.pi)*spatialWordMaximum d₁ j ≤ F r :=
    add_le_add (spatialWordMaximum_le_labelTimeSobolevNorm d₀ hj)
      (mul_le_mul_of_nonneg_left (spatialWordMaximum_le_labelTimeSobolevNorm d₁ hj)
        (div_nonneg hT Real.pi_pos.le))
  have hU : ∀ j ≤ m, spatialWordMaximum u j ≤ R^(1+2*(m-b))*S :=
    hBound hT hκ hb hbm hmn G D hG hD u d₀ d₁ hu hB₀ hB₁ hBsup (hF b) (hF m)
      hGsup hDsup (fun _ hj => hSource hj) (fun _ hj => hSource hj) hCoeff hEq
  exact labelTimeSobolevNorm_le_of_wordMaximum u m
    ((spatialWordMaximum_nonneg u 0).trans (hU 0 (Nat.zero_le m))) hU

end ChaplyginBlowup.Acoustic
