import ChaplyginBlowup.FiniteBesselProductRule

/-! Apply the material product rule to one summand of the gained source.
Both the spatial Fourier gain and the time derivative refer to that same
field. This admits exactly the products in the paper's G₀ and G₁. -/

noncomputable section

open Filter MeasureTheory TemperedDistribution ContinuousLinearMap LineDeriv
open scoped ContDiff ENNReal Topology SchwartzMap LineDeriv

namespace ChaplyginBlowup.Sobolev

local notation "D" => Lp.toTemperedDistributionCLM ℂ (volume : Measure Space) 2

set_option maxHeartbeats 12000000 in
/-- A single factor in the two-source identity. The coefficient
material derivative is the actual `∂ₜa + v·∇a` on this slice. -/
theorem finiteBessel_materialProduct {v : Fin 3 → Space → ℂ}
    (hv : ∀ j, ContDiff ℝ ∞ (v j))
    (Bv : Fin 3 → ℕ → ℝ) (hBv : ∀ j i, i ≤ 1 → ∀ x, ‖iteratedFDeriv ℝ i (v j) x‖ ≤ Bv j i)
    (hV : BoundedBesselCoefficientWords v) {a da Aa : Space → ℂ} (ha : ContDiff ℝ ∞ a)
    (Ba : ℕ → ℝ) (hBa : ∀ i ≤ 1, ∀ x, ‖iteratedFDeriv ℝ i a x‖ ≤ Ba i)
    (hMat : ∀ x, Aa x = da x + ∑ j, v j x * partialCoeff (axis j) a x)
    (ha₀ : MemLp a ⊤ (volume : Measure Space))
    (ha₁ : ∀ j, MemLp (partialCoeff (axis j) a) ⊤ (volume : Measure Space))
    (hd : MemLp da ⊤ (volume : Measure Space)) (hA : MemLp Aa ⊤ (volume : Measure Space))
    (p dp f R : SpatialL2) (g : Fin 3 → SpatialL2)
    (hp : ∀ j, ∂_{axis j} (D p) = D (g j))
    (hEq : D f = -(D dp+besselConservativeAdvection hV p)+D R) :
    D (scalarCoefficientL2 hd p+scalarCoefficientL2 ha₀ dp)+
      besselConservativeAdvection hV (scalarCoefficientL2 ha₀ p) =
      D (scalarCoefficientL2 hA p+scalarCoefficientL2 ha₀ R-scalarCoefficientL2 ha₀ f) := by
  let Av (j : Fin 3) := scalarCoefficientL2 (hV j [] (by simp))
  let C := scalarCoefficientL2 ha₀
  let C' (j : Fin 3) := scalarCoefficientL2 (ha₁ j)
  let V := ∑ j, Av j (g j)
  let W := ∑ j, Av j (C (g j)+C' j p)
  have hAdv := besselConservativeAdvection_eq_of_derivatives hv Bv hBv hV p g hp
  have hProd := besselConservativeAdvection_eq_of_derivatives hv Bv hBv hV (C p)
    (fun j => C (g j)+C' j p)
    (fun j => lineDeriv_scalarCoefficientL2 ha Ba hBa j p (g j) (hp j) ha₀ (ha₁ j))
  have hLinear : Function.Injective (D : SpatialL2 →L[ℂ] 𝓢'(Space,ℂ)) :=
    LinearMap.ker_eq_bot.mp (Lp.ker_toTemperedDistributionCLM_eq_bot
      (F := ℂ) (μ := (volume : Measure Space)) (p := 2))
  have hF : f = -(dp+V)+R := by
    apply hLinear
    simpa only [map_add,map_neg,V,Av,hAdv] using hEq
  change D (scalarCoefficientL2 hd p+C dp)+besselConservativeAdvection hV (C p) =
      D (scalarCoefficientL2 hA p+C R-C f)
  rw [show besselConservativeAdvection hV (C p) = D W from hProd,← map_add]
  apply congrArg D
  apply Lp.ext
  have hTerms (j : Fin 3) : ∀ᵐ x ∂(volume : Measure Space),
      Av j (C (g j)+C' j p) x = v j x * (a x*g j x + partialCoeff (axis j) a x*p x) ∧
      Av j (g j) x = v j x*g j x := by
    filter_upwards [scalarCoefficientL2_ae (hV j [] (by simp)) (C (g j)+C' j p),
      scalarCoefficientL2_ae (hV j [] (by simp)) (g j),scalarCoefficientL2_ae ha₀ (g j),
      scalarCoefficientL2_ae (ha₁ j) p,Lp.coeFn_add (C (g j)) (C' j p)] with x hA₁ hA₂ hC hC' hSum
    refine ⟨?_,hA₂⟩
    change (C (g j)+C' j p) x = C (g j) x+C' j p x at hSum
    rw [show Av j (C (g j)+C' j p) x = _ from hA₁,hSum,show C (g j) x = _ from hC,
      show C' j p x = _ from hC'] <;> rfl
  have hW : ∀ᵐ x ∂(volume : Measure Space), W x = ∑ j, v j x*(a x*g j x+partialCoeff (axis j) a x*p x) := by
    filter_upwards [Lp.coeFn_fun_finsetSum Finset.univ (fun j => Av j (C (g j)+C' j p)),
      ae_all_iff.mpr hTerms] with x hs ht
    rw [show W x = _ from hs]
    exact Finset.sum_congr rfl fun j _ => (ht j).1
  have hVV : ∀ᵐ x ∂(volume : Measure Space), V x = ∑ j, v j x*g j x := by
    filter_upwards [Lp.coeFn_fun_finsetSum Finset.univ (fun j => Av j (g j)),ae_all_iff.mpr hTerms] with x hs ht
    rw [show V x = _ from hs]
    exact Finset.sum_congr rfl fun j _ => (ht j).2
  have hf : ∀ᵐ x ∂(volume : Measure Space), f x = -(dp x + V x)+R x := by
    rw [hF]
    filter_upwards [Lp.coeFn_add (-(dp+V)) R,Lp.coeFn_neg (dp+V),Lp.coeFn_add dp V] with x h₀ h₁ h₂
    change (-(dp+V)+R) x = (-(dp+V)) x+R x at h₀
    change (-(dp+V)) x = -(dp+V) x at h₁
    change (dp+V) x = dp x+V x at h₂
    rw [h₀,h₁,h₂]
  filter_upwards [Lp.coeFn_add (scalarCoefficientL2 hd p + C dp) W,
    Lp.coeFn_add (scalarCoefficientL2 hd p) (C dp),Lp.coeFn_sub (scalarCoefficientL2 hA p+C R) (C f),
    Lp.coeFn_add (scalarCoefficientL2 hA p) (C R),scalarCoefficientL2_ae hd p,scalarCoefficientL2_ae ha₀ dp,
    scalarCoefficientL2_ae hA p,scalarCoefficientL2_ae ha₀ R,scalarCoefficientL2_ae ha₀ f,hW,hVV,hf]
    with x h₁ h₂ h₃ h₄ hd' hdp hA' hR hf' hW hV hf
  change ((scalarCoefficientL2 hd p+C dp)+W) x = (scalarCoefficientL2 hd p+C dp) x+W x at h₁
  change (scalarCoefficientL2 hd p+C dp) x = scalarCoefficientL2 hd p x+C dp x at h₂
  change (scalarCoefficientL2 hA p+C R-C f) x = (scalarCoefficientL2 hA p+C R) x-C f x at h₃
  change (scalarCoefficientL2 hA p+C R) x = scalarCoefficientL2 hA p x+C R x at h₄
  rw [h₁,h₂,h₃,h₄,hd',show C dp x = _ from hdp,hA',show C R x = _ from hR,show C f x = _ from hf',hW,hf,hV,hMat]
  have he : (∑ j, v j x*(a x*g j x+partialCoeff (axis j) a x*p x)) =
      a x*(∑ j, v j x*g j x)+(∑ j, v j x*partialCoeff (axis j) a x)*p x := by
    rw [Finset.mul_sum,Finset.sum_mul,← Finset.sum_add_distrib]
    exact Finset.sum_congr rfl (fun _ _ => by ring)
  rw [he]
  ring

end ChaplyginBlowup.Sobolev
