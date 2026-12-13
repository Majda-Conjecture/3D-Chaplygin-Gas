import ChaplyginBlowup.CompactCutoffDataSize
import ChaplyginBlowup.SobolevOrderReduction

/-! Approximation in the prescribed real-order Fourier norm. The reference
field can be noncompact. Only the truncated datum uses the Bochner-integral
definition of Fourier size from the main theorem. -/

noncomputable section
open Set MeasureTheory Filter FourierTransform Finset
open scoped ENNReal ContDiff FourierTransform
namespace ChaplyginBlowup.Gluing
open Sobolev Acoustic

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [CompleteSpace E]

/-- The weighted transforms at a real order of a compact datum and its
reference differ by at most the integer-order tensor error. -/
theorem exists_compact_fourier_projection_near {f v : Space → E} (hf : ContDiff ℝ ∞ f)
    (hv : ContDiff ℝ ∞ v) (hc : HasCompactSupport v) (P : E →L[ℝ] ℝ)
    (hP : ∀ x, ‖P x‖ ≤ ‖x‖) {s : ℝ} (m : ℕ) (hs : s ≤ m) {δ : ℝ} (hδ : 0 ≤ δ)
    (hErr : ∀ j ≤ m, eLpNorm (fun x => iteratedFDeriv ℝ j v x-iteratedFDeriv ℝ j f x) 2 volume ≤ ENNReal.ofReal δ)
    (u g : Sobolev.SpatialL2) (hu : (u : Space → ℂ) =ᵐ[volume] fun x => (P (f x) : ℂ))
    (hg : IsWeightedTransform s u g) :
    ∃ v₀ g₀ : Sobolev.SpatialL2, (v₀ : Space → ℂ) =ᵐ[volume] (fun x => (P (v x) : ℂ)) ∧
      IsWeightedTransform s v₀ g₀ ∧ hsSq s (fun x => P (v x)) = ENNReal.ofReal (‖g₀‖^2) ∧
      ‖g₀-g‖ ≤ (2:ℝ)^m*δ := by
  have hD (j : ℕ) (hj : j ≤ m) : eLpNorm (iteratedFDeriv ℝ j (v-f)) 2 volume ≤ ENNReal.ofReal δ := by
    rw [iteratedFDeriv_sub (hv.of_le (ENat.natCast_le_of_coe_top_le_withTop le_rfl j)) (hf.of_le (ENat.natCast_le_of_coe_top_le_withTop le_rfl j))]
    exact hErr j hj
  obtain ⟨w,H,hw,hH,hBound⟩ := exists_weightedProjection_of_tensor_bounds (hv.sub hf) P hP m hδ hD
  have hcP := hc.comp_left (g := P) P.map_zero
  obtain ⟨v₀,g₀,hv₀,hg₀,hN⟩ := Sobolev.exists_weighted_transform_of_compact s (P.contDiff.comp hv) hcP
  have hfin := (hsSq_lt_top s (P.contDiff.comp hv) hcP).ne
  refine ⟨v₀,g₀,hv₀,hg₀,(ENNReal.ofReal_toReal hfin).symm.trans (congrArg ENNReal.ofReal hN.symm),?_⟩
  have hW : w = v₀-u := by
    apply Lp.ext
    filter_upwards [hw,hv₀,hu,Lp.coeFn_sub v₀ u] with x hx h₁ h₂ h₃
    rw [hx,h₃,Pi.sub_apply,h₁,h₂]
    simp
  rw [hW] at hH
  have hF : 𝓕 (v₀-u) = 𝓕 v₀-𝓕 u := (fourierCLM ℂ Sobolev.SpatialL2).map_sub _ _
  rw [IsWeightedTransform,hF] at hH
  refine (Lp.norm_le_norm_of_ae_le ?_).trans hBound
  filter_upwards [hg₀,hg,hH,Lp.coeFn_sub g₀ g,Lp.coeFn_sub (𝓕 v₀) (𝓕 u)] with ξ h₁ h₂ h₃ h₄ h₅
  rw [h₄,Pi.sub_apply,h₁,h₂,← smul_sub,h₃,h₅,Pi.sub_apply,norm_smul,norm_smul]
  have hPos (a : ℝ) : 0 ≤ weight a ξ := Real.rpow_nonneg (by positivity) _
  rw [Real.norm_of_nonneg (hPos s),Real.norm_of_nonneg (hPos m)]
  apply mul_le_mul_of_nonneg_right _ (norm_nonneg _)
  exact Real.rpow_le_rpow_of_exponent_le (le_add_of_nonneg_right (sq_nonneg _))
    (div_le_div_of_nonneg_right hs (by norm_num))

/-- The three weighted velocity Fourier components retain the Hilbert norm
of the reference, with an error independent of that norm. -/
private theorem projected_velocity_norm_le {α : Type*} [NormedAddCommGroup α]
    (u v : Fin 3 → α) {a : ℝ} (ha : 0 ≤ a) (h : ∀ i, ‖v i-u i‖ ≤ a) :
    Real.sqrt (∑ i, ‖v i‖^2) ≤ Real.sqrt (∑ i, ‖u i‖^2)+2*a := by
  let U : PiLp 2 (fun _ : Fin 3 => α) := WithLp.toLp 2 u
  let V : PiLp 2 (fun _ : Fin 3 => α) := WithLp.toLp 2 v
  have hDif : ‖V-U‖ ≤ 2*a := by
    apply (sq_le_sq₀ (norm_nonneg _) (mul_nonneg (by norm_num) ha)).mp
    rw [PiLp.norm_sq_eq_of_L2]
    calc
      _ ≤ ∑ _i : Fin 3, a^2 := sum_le_sum fun i _ => pow_le_pow_left₀ (norm_nonneg _) (h i) 2
      _ ≤ _ := by simp; nlinarith [sq_nonneg a]
  have hMain : ‖V‖ ≤ ‖U‖+2*a := calc
    _ = ‖(V-U)+U‖ := by rw [sub_add_cancel]
    _ ≤ ‖V-U‖+‖U‖ := norm_add_le _ _
    _ ≤ _ := (add_le_add_left hDif _).trans_eq (add_comm _ _)
  simpa only [PiLp.norm_eq_of_L2,U,V,PiLp.toLp_apply] using hMain


/-- Every sufficiently large radius in the cutoff sequence gives the prescribed real-order error against the original
reference Fourier representatives and small exterior data at order four.
The coefficient of the reference norm is exactly one. -/
theorem eventually_compact_fourier_approximation {T s ζ : ℝ} (hT : 0 ≤ T) (hζ : 0 < ζ)
    (d : Data) (hv : ContDiff ℝ ∞ d.v) (hρ : ContDiff ℝ ∞ (fun x => d.ρ x-1))
    (hv₂ : ∀ j, MemLp (iteratedFDeriv ℝ j d.v) 2 (volume : Measure Space))
    (hρ₂ : ∀ j, MemLp (iteratedFDeriv ℝ j (fun x => d.ρ x-1)) 2 (volume : Measure Space))
    (U G : Fin 3 → Sobolev.SpatialL2) (u g : Sobolev.SpatialL2)
    (hU : ∀ i, (U i : Space → ℂ) =ᵐ[volume] fun x => ((d.v x i : ℝ) : ℂ))
    (hG : ∀ i, IsWeightedTransform s (U i) (G i))
    (hu : (u : Space → ℂ) =ᵐ[volume] fun x => ((d.ρ x-1 : ℝ) : ℂ))
    (hg : IsWeightedTransform s u g) :
    ∀ᶠ n : ℕ in atTop, let R := 8*((n:ℝ)+1)
                      8*(1+3*T) < R ∧
      ∃ (V K : Fin 3 → Sobolev.SpatialL2) (v k : Sobolev.SpatialL2),
        (∀ i, (V i : Space → ℂ) =ᵐ[volume] fun x => (((compactReferenceData R d).v x i : ℝ) : ℂ)) ∧
        (∀ i, IsWeightedTransform s (V i) (K i)) ∧
        ((v : Space → ℂ) =ᵐ[volume] fun x => (((compactReferenceData R d).ρ x-1 : ℝ) : ℂ)) ∧
        IsWeightedTransform s v k ∧
        Real.sqrt (∑ i, ‖K i-G i‖^2)+‖k-g‖ < ζ/2 ∧
        dataSize s (compactReferenceData R d) ≤ ENNReal.ofReal (Real.sqrt (∑ i, ‖G i‖^2)+‖g‖+ζ/2) ∧
        dataSize 4 (compactExteriorData R d) < ENNReal.ofReal (ζ/2) := by
  classical
  obtain ⟨m,hm⟩ := exists_nat_ge (max s 4)
  have hsm : s ≤ (m:ℝ) := (le_max_left s 4).trans hm
  have h4m : (4:ℝ) ≤ m := (le_max_right s 4).trans hm
  let δ := ζ/(8*(2:ℝ)^m)
  have hδ : 0 < δ := by dsimp [δ]; positivity
  let a := (2:ℝ)^m*δ
  have ha : 0 ≤ a := mul_nonneg (by positivity) hδ.le
  have hCost : 3*a < ζ/2 := by
    have hEq : 8*a = ζ := by dsimp [a,δ]; field_simp
    linarith only [hEq,hζ]
  filter_upwards [eventually_large_compact_initial_radius T d hv hρ hv₂ hρ₂ m (ENNReal.ofReal_pos.mpr hδ)] with n hn
  let R := 8*((n:ℝ)+1)
  obtain ⟨hLarge,hJ⟩ := hn
  change 8*(1+3*T) < R ∧ _
  have hR : 0 < R := lt_trans (by positivity) hLarge
  obtain ⟨⟨hRV,cRV,hRD,cRD⟩,hEV,cEV,hED,cED⟩ := compactData_smooth_compact hR d hv hρ
  have hEach (i : Fin 3) := exists_compact_fourier_projection_near hv hRV cRV (EuclideanSpace.proj i)
    (fun x => PiLp.norm_apply_le x i) m hsm hδ.le (fun j hj => (hJ j hj).1.le) (U i) (G i) (hU i) (hG i)
  choose V K hV hK hSq hDist using hEach
  obtain ⟨v,k,hv₀,hk,hsq,hdist⟩ := exists_compact_fourier_projection_near hρ hRD cRD (ContinuousLinearMap.id ℝ ℝ)
    (fun _ => le_rfl) m hsm hδ.le (fun j hj => (hJ j hj).2.1.le) u g hu hg
  have hVel := projected_velocity_norm_le G K ha hDist
  have hDvel : Real.sqrt (∑ i, ‖K i-G i‖^2) ≤ 2*a := by
    apply (Real.sqrt_le_left (mul_nonneg (by norm_num) ha)).mpr
    calc
      _ ≤ ∑ _i : Fin 3, a^2 := sum_le_sum fun i _ => pow_le_pow_left₀ (norm_nonneg _) (hDist i) 2
      _ ≤ _ := by simp; nlinarith [sq_nonneg a]
  have hDk : ‖k-g‖ ≤ a := hdist
  have hRho : ‖k‖ ≤ ‖g‖+a := calc
    _ = ‖(k-g)+g‖ := by rw [sub_add_cancel]
    _ ≤ ‖k-g‖+‖g‖ := norm_add_le _ _
    _ ≤ _ := (add_le_add_left hDk _).trans_eq (add_comm _ _)
  refine ⟨hLarge,V,K,v,k,hV,hK,hv₀,hk,by linarith only [hDvel,hDk,hCost],?_,?_⟩
  · change dataSize s (compactReferenceData R d) ≤ _
    have hC (i : Fin 3) : hsSq s (fun x => (compactReferenceData R d).v x i) = ENNReal.ofReal (‖K i‖^2) := hSq i
    have hS : hsSq s (fun x => (compactReferenceData R d).ρ x-1) = ENNReal.ofReal (‖k‖^2) := hsq
    have hSum : (∑ i, ENNReal.ofReal (‖K i‖^2)) = ENNReal.ofReal (∑ i, ‖K i‖^2) :=
      (ENNReal.ofReal_sum_of_nonneg (fun _ _ => sq_nonneg _)).symm
    have hRoot (x : ℝ) (hx : 0 ≤ x) : (ENNReal.ofReal x)^(1/2:ℝ) = ENNReal.ofReal (Real.sqrt x) := by
      rw [Real.sqrt_eq_rpow,ENNReal.ofReal_rpow_of_nonneg hx (by norm_num)]
    simp only [dataSize,hC,hS,hSum,hRoot _ (sum_nonneg fun i _ => sq_nonneg _),hRoot _ (sq_nonneg _),
      Real.sqrt_sq (norm_nonneg _),← ENNReal.ofReal_add (Real.sqrt_nonneg _) (norm_nonneg _)]
    exact ENNReal.ofReal_le_ofReal (by linarith only [hVel,hRho,hCost])
  · refine (dataSize_mono_order h4m _).trans_lt ?_
    apply lt_of_le_of_lt (dataSize_le_of_compact_tensor_bounds _ m hEV cEV hED cED hδ.le hδ.le
      (fun j hj => (hJ j hj).2.2.1.le) (fun j hj => (hJ j hj).2.2.2.le))
    apply (ENNReal.ofReal_lt_ofReal_iff (half_pos hζ)).mpr
    dsimp [a] at hCost
    linarith only [hCost]

/-- One radius gives the prescribed real-order error against the original
reference Fourier representatives and small exterior data at order four.
The coefficient of the reference norm is exactly one. -/
theorem exists_compact_fourier_approximation {T s ζ : ℝ} (hT : 0 ≤ T) (hζ : 0 < ζ)
    (d : Data) (hv : ContDiff ℝ ∞ d.v) (hρ : ContDiff ℝ ∞ (fun x => d.ρ x-1))
    (hv₂ : ∀ j, MemLp (iteratedFDeriv ℝ j d.v) 2 (volume : Measure Space))
    (hρ₂ : ∀ j, MemLp (iteratedFDeriv ℝ j (fun x => d.ρ x-1)) 2 (volume : Measure Space))
    (U G : Fin 3 → Sobolev.SpatialL2) (u g : Sobolev.SpatialL2)
    (hU : ∀ i, (U i : Space → ℂ) =ᵐ[volume] fun x => ((d.v x i : ℝ) : ℂ))
    (hG : ∀ i, IsWeightedTransform s (U i) (G i))
    (hu : (u : Space → ℂ) =ᵐ[volume] fun x => ((d.ρ x-1 : ℝ) : ℂ))
    (hg : IsWeightedTransform s u g) :
    ∃ R : ℝ, 8*(1+3*T) < R ∧
      ∃ (V K : Fin 3 → Sobolev.SpatialL2) (v k : Sobolev.SpatialL2),
        (∀ i, (V i : Space → ℂ) =ᵐ[volume] fun x => (((compactReferenceData R d).v x i : ℝ) : ℂ)) ∧
        (∀ i, IsWeightedTransform s (V i) (K i)) ∧
        ((v : Space → ℂ) =ᵐ[volume] fun x => (((compactReferenceData R d).ρ x-1 : ℝ) : ℂ)) ∧
        IsWeightedTransform s v k ∧
        Real.sqrt (∑ i, ‖K i-G i‖^2)+‖k-g‖ < ζ/2 ∧
        dataSize s (compactReferenceData R d) ≤ ENNReal.ofReal (Real.sqrt (∑ i, ‖G i‖^2)+‖g‖+ζ/2) ∧
        dataSize 4 (compactExteriorData R d) < ENNReal.ofReal (ζ/2) := by
  obtain ⟨n,hR,hCut⟩ := (eventually_compact_fourier_approximation hT hζ d hv hρ hv₂ hρ₂ U G u g hU hG hu hg).exists
  exact ⟨8*((n:ℝ)+1),hR,hCut⟩

end ChaplyginBlowup.Gluing
