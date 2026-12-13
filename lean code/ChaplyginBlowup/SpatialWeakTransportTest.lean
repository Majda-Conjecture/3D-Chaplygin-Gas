import ChaplyginBlowup.SpatialGradientAssembly

/-! The weak directional derivative with a variable vector field.
Its divergence arises from differentiating the same compact test. -/

noncomputable section

open Set Filter MeasureTheory ContinuousLinearMap InnerProductSpace
open scoped ContDiff Distributions RealInnerProductSpace

namespace ChaplyginBlowup

variable {K : Type*} [NormedAddCommGroup K] [InnerProductSpace ℝ K] [CompleteSpace K]

set_option maxHeartbeats 9800000 in
theorem weakSpatial_coordinateFlux_pairing (u : HilbertSpatialL2 K)
    (d : Fin 3 → HilbertSpatialL2 K)
    (hD : ∀ i : Fin 3, IsSpatialWeakDerivative (axis i) u (d i))
    {b : Space → Space} (hb : ContDiff ℝ ∞ b) (φ : SpatialTest K) :
    (∫ x, ⟪∑ i : Fin 3, (b x i) • d i x,φ x⟫) =
      -(∫ x, ⟪u x,fderiv ℝ (φ : Space → K) x (b x)+divergence b x • φ x⟫) := by
  let β (i : Fin 3) (x : Space) := b x i
  have hβ (i : Fin 3) : ContDiff ℝ ∞ (β i) := by
    let P : Space →L[ℝ] ℝ := EuclideanSpace.proj i
    change ContDiff ℝ ∞ (P ∘ b)
    exact P.contDiff.comp hb
  let ψ (i : Fin 3) : SpatialTest K :=
    ⟨fun x => β i x • φ x,(hβ i).smul φ.contDiff,
      φ.hasCompactSupport.smul_left,fun _ _ => trivial⟩
  let Ψ (i : Fin 3) : SpatialTest K := TestFunction.lineDerivCLM ℝ (axis i) (ψ i)
  have hψ (i : Fin 3) (x : Space) :
      (Ψ i : SpatialTest K) x = b x i • fderiv ℝ (φ : Space → K) x (axis i)+
        fderiv ℝ b x (axis i) i • φ x := by
    change (TestFunction.lineDerivCLM ℝ (axis i) (ψ i) : SpatialTest K) x = _
    have hderiv : (TestFunction.lineDerivCLM ℝ (axis i) (ψ i) : SpatialTest K) x =
        lineDeriv ℝ (ψ i : Space → K) x (axis i) :=
      TestFunction.lineDerivCLM_apply_of_le (by simp)
    rw [hderiv,((ψ i).contDiff.differentiable (by simp) x).lineDeriv_eq_fderiv]
    have hF := ((hβ i).differentiable (by simp) x).hasFDerivAt.smul
      (φ.contDiff.differentiable (by simp) x).hasFDerivAt
    change fderiv ℝ (β i • (φ : Space → K)) x (axis i) = _
    rw [hF.fderiv]
    let P : Space →L[ℝ] ℝ := EuclideanSpace.proj i
    have hβD : fderiv ℝ (β i) x = P.comp (fderiv ℝ b x) := by
      change fderiv ℝ (P ∘ b) x = _
      exact (P.hasFDerivAt.comp x (hb.differentiable (by simp) x).hasFDerivAt).fderiv
    rw [hβD] <;> rfl
  have hsum (x : Space) :
      ∑ i : Fin 3, (Ψ i : SpatialTest K) x =
        fderiv ℝ (φ : Space → K) x (b x)+divergence b x • φ x := by
    have hvec : (∑ i : Fin 3, b x i • axis i) = b x := by
      simpa [axis] using ((EuclideanSpace.basisFun (Fin 3) ℝ).sum_repr (b x))
    let D := fderiv ℝ (φ : Space → K) x
    have hmap : (∑ i : Fin 3, b x i • D (axis i)) = D (b x) := by
      calc
        _ = ∑ i : Fin 3, D (b x i • axis i) := by simp only [map_smul]
        _ = D (∑ i : Fin 3, b x i • axis i) := (map_sum D _ _).symm
        _ = _ := congrArg D hvec
    simp only [hψ,Finset.sum_add_distrib,divergence,← Finset.sum_smul]
    rw [show (∑ i : Fin 3, b x i • fderiv ℝ (φ : Space → K) x (axis i)) =
      fderiv ℝ (φ : Space → K) x (b x) from hmap]
  have hI {f : HilbertSpatialL2 K} (g : SpatialTest K) :
      Integrable (fun x => ⟪f x,g x⟫) (volume : Measure Space) :=
    (L2.integrable_inner (𝕜 := ℝ) f (spatialTestL2 g)).congr
      ((spatialTestL2_ae g).mono fun x hx => congrArg (fun v : K => ⟪f x,v⟫) hx)
  have hPair (f : HilbertSpatialL2 K) (g : SpatialTest K) :
      ⟪f,spatialTestL2 g⟫ = ∫ x, ⟪f x,g x⟫ := by
    rw [L2.inner_def]
    exact integral_congr_ae ((spatialTestL2_ae g).mono fun x hx => congrArg (fun v : K => ⟪f x,v⟫) hx)
  have hleft (x : Space) : ⟪∑ i : Fin 3, b x i • d i x,φ x⟫ =
      ∑ i : Fin 3, ⟪d i x,ψ i x⟫ := by
    simp only [sum_inner,real_inner_smul_left]
    apply Finset.sum_congr rfl
    intro i _
    change b x i*⟪d i x,φ x⟫ = ⟪d i x,b x i • φ x⟫
    rw [real_inner_smul_right]
  have hright (x : Space) : ⟪u x,fderiv ℝ (φ : Space → K) x (b x)+divergence b x • φ x⟫ =
      ∑ i : Fin 3, ⟪u x,(Ψ i : SpatialTest K) x⟫ := by
    rw [← hsum,inner_sum]
  simp only [hleft,hright]
  rw [integral_finsetSum _ (fun i _ => hI (ψ i)),
    integral_finsetSum _ (fun i _ => hI (Ψ i)),← Finset.sum_neg_distrib]
  apply Finset.sum_congr rfl
  intro i _
  exact (hPair (d i) (ψ i)).symm.trans ((hD i (ψ i)).trans (congrArg Neg.neg (hPair u (Ψ i))))

end ChaplyginBlowup
