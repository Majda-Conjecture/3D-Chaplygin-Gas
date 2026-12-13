import ChaplyginBlowup.SpatialTestDerivative
import ChaplyginBlowup.WeakSobolevTameProduct
import ChaplyginBlowup.OrderedDerivatives

/-! Use the ordinary Euler proof's spatial-word interpolation on actual
smooth L² fields, identifying each word with its weak derivative by
integration by parts against the existing compact smooth tests. -/

noncomputable section

open Set Finset MeasureTheory InnerProductSpace
open scoped ContDiff Distributions RealInnerProductSpace ENNReal

namespace ChaplyginBlowup

open Acoustic

variable {K : Type*} [NormedAddCommGroup K] [InnerProductSpace ℝ K] [CompleteSpace K]

local notation "L²" => HilbertSpatialL2 K

theorem isSpatialWeakDerivative_toLp_of_differentiable {f : Space → K} (hf : Differentiable ℝ f)
    (e : Space) (hF : MemLp f 2 (volume : Measure Space))
    (hD : MemLp (fun x => fderiv ℝ f x e) 2 (volume : Measure Space)) :
    IsSpatialWeakDerivative e (hF.toLp f) (hD.toLp (fun x => fderiv ℝ f x e)) := by
  intro φ
  let ψ : SpatialTest K := TestFunction.lineDerivCLM ℝ e φ
  have hψ (x : Space) : ψ x = fderiv ℝ (φ : Space → K) x e := by
    change (TestFunction.lineDerivCLM ℝ e φ : SpatialTest K) x = _
    rw [TestFunction.lineDerivCLM_apply_of_le (by simp),
      (φ.contDiff.differentiable (by simp) x).lineDeriv_eq_fderiv]
  have hInt (g : Space → K) (hg : MemLp g 2 (volume : Measure Space)) (θ : SpatialTest K) :
      Integrable (fun x => ⟪g x,θ x⟫_ℝ) volume := by
    apply (L2.integrable_inner (𝕜 := ℝ) (hg.toLp g) (spatialTestL2 θ)).congr
    filter_upwards [hg.coeFn_toLp,spatialTestL2_ae θ] with x hx hy
    rw [hx,hy]
  have hParts := integral_bilinear_fderiv_right_eq_neg_left_of_integrable
    (μ := (volume : Measure Space)) (f := f) (g := (φ : Space → K)) (v := e) (B := innerSL ℝ)
    (hInt _ hD φ) (by
      change Integrable (fun x => ⟪f x,fderiv ℝ (φ : Space → K) x e⟫_ℝ) volume
      simp_rw [← hψ]
      exact hInt f hF ψ) (hInt f hF φ)
    (fun x _ => hf x) (fun x _ => φ.contDiff.differentiable (by simp) x)
  simp only [← hψ] at hParts
  change (∫ x, ⟪f x,ψ x⟫_ℝ) = -∫ x, ⟪fderiv ℝ f x e,φ x⟫_ℝ at hParts
  have hEq (g : Space → K) (hg : MemLp g 2 (volume : Measure Space)) (θ : SpatialTest K) :
      ⟪hg.toLp g,spatialTestL2 θ⟫_ℝ = ∫ x, ⟪g x,θ x⟫_ℝ := by
    rw [L2.inner_def]
    apply integral_congr_ae
    filter_upwards [hg.coeFn_toLp,spatialTestL2_ae θ] with x hx hy
    rw [hx,hy]
  change ⟪hD.toLp _,spatialTestL2 φ⟫_ℝ = -⟪hF.toLp f,spatialTestL2 ψ⟫_ℝ
  rw [hEq,hEq,hParts,neg_neg]

omit [CompleteSpace K] in
theorem orderedDerivative_memLp_of_spatial_coordinates {f : Space → K}
    (hf : ContDiff ℝ ∞ f) {m : ℕ}
    (hMem : ∀ l : List (Fin 3), l.length ≤ m →
      MemLp (orderedDerivative (l.map axis) f) 2 (volume : Measure Space)) :
    ∀ l : List Space, l.length ≤ m → MemLp (orderedDerivative l f) 2 (volume : Measure Space) := by
  intro l
  induction l generalizing f m with
  | nil =>
    intro _
    exact hMem [] (Nat.zero_le _)
  | cons e l ih =>
    intro hl
    let g (i : Fin 3) := directional (axis i) f
    have hg (i : Fin 3) : ContDiff ℝ ∞ (g i) :=
      contDiffOn_univ.mp (directional_contDiffOn isOpen_univ (axis i) hf.contDiffOn)
    have hgj (i : Fin 3) (j : List (Fin 3)) :
        orderedDerivative (j.map axis) (g i) = orderedDerivative ((i::j).map axis) f :=
      funext fun x => orderedDerivative_directional isOpen_univ _ _ hf.contDiffOn (mem_univ x)
    have hI (i : Fin 3) :
        MemLp (orderedDerivative l (g i)) 2 (volume : Measure Space) := by
      apply ih (m := m-1) (hg i) _ (by simp only [List.length_cons] at hl; omega)
      intro j hj
      rw [hgj]
      exact hMem _ (by simp only [List.length_cons] at hl ⊢; omega)
    have he : ∑ i : Fin 3, e i • axis i = e := by
      simpa [axis] using (EuclideanSpace.basisFun (Fin 3) ℝ).sum_repr e
    have hE : orderedDerivative (e::l) f =
        ∑ i : Fin 3, e i • orderedDerivative l (g i) := by
      funext x
      change fderiv ℝ (orderedDerivative l f) x e = _
      conv_lhs => rw [← he]
      rw [map_sum]
      simp only [Finset.sum_apply,Pi.smul_apply,map_smul]
      exact sum_congr rfl fun i _ => congrArg (e i • ·)
        ((orderedDerivative_directional isOpen_univ l (axis i) hf.contDiffOn (mem_univ x)).symm)
    rw [hE]
    exact memLp_finsetSum' _ (fun i _ => (hI i).const_smul (e i))

theorem exists_smoothSpatialL2Jets {f : Space → K} (hf : ContDiff ℝ ∞ f) (m : ℕ)
    (hMem : ∀ l : List (Fin 3), l.length ≤ m →
      MemLp (orderedDerivative (l.map axis) f) 2 (volume : Measure Space)) :
    ∃ J : List Space → L²,
      (∀ l : List Space, l.length ≤ m → (J l : Space → K) =ᵐ[volume] orderedDerivative l f) ∧
      ∀ l : List Space, l.length < m → ∀ e, IsSpatialWeakDerivative e (J l) (J (e::l)) := by
  let H := orderedDerivative_memLp_of_spatial_coordinates hf hMem
  let J (l : List Space) : L² := if h : l.length ≤ m then (H l h).toLp (orderedDerivative l f) else 0
  refine ⟨J,?_,?_⟩
  · intro l hl
    rw [show J l = _ from dif_pos hl]
    exact (H l hl).coeFn_toLp
  · intro l hl e
    have hNext : (e::l).length ≤ m := by simp only [List.length_cons]; omega
    have hSmooth : ContDiff ℝ ∞ (orderedDerivative l f) :=
      contDiffOn_univ.mp (orderedDerivative_contDiffOn isOpen_univ l hf.contDiffOn)
    change IsSpatialWeakDerivative e (J l) (J (e::l))
    rw [show J l = _ from dif_pos hl.le,show J (e::l) = _ from dif_pos hNext]
    exact isSpatialWeakDerivative_toLp_of_differentiable (hSmooth.differentiable (by simp))
      e (H l hl.le) (H (e::l) hNext)

end ChaplyginBlowup

