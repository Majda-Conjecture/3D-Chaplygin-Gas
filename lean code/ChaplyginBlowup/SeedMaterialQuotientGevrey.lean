import ChaplyginBlowup.SeedGevreySpatialLinear
import ChaplyginBlowup.SeedGevreyPositivePower

/-! Gevrey form of the two material quotients in the prepared base.
Keeping the velocity factor in the transport product gives the second
Mach power in the sound gradient and velocity divergence. -/

noncomputable section

open Set Finset ContinuousLinearMap
open scoped ContDiff

namespace ChaplyginBlowup.Seed

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]

private def coordinateTransport (i : Fin 3) : Space →L[ℝ] E →L[ℝ] E :=
  ((lsmul ℝ ℝ : ℝ →L[ℝ] E →L[ℝ] E)).comp (EuclideanSpace.proj i)

private theorem coordinateTransport_apply (i : Fin 3) (v : Space) (u : E) :
    coordinateTransport i v u = v i • u := rfl

private theorem spatialGevreyL2_transport {v : Space → Space} {f : Space → E}
    (hv : ContDiff ℝ ∞ v) (hf : ContDiff ℝ ∞ f) {A B R : ℝ}
    (hA : 0 ≤ A) (hB : 0 ≤ B) (hR : 0 ≤ R)
    (hV : SpatialGevreySup v A (4*R)) (hF : SpatialGevreyL2 f B R) :
    SpatialGevreyL2 (fun x => fderiv ℝ f x (v x))
      ((∑ i : Fin 3, ‖(coordinateTransport (E := E) i)‖)*(A*(4*R*B))) (8*R) := by
  let F (i : Fin 3) (x : Space) := coordinateTransport i (v x) (directional (axis i) f x)
  have hD (i : Fin 3) : ContDiff ℝ ∞ (directional (axis i) f) :=
    contDiffOn_univ.mp (directional_contDiffOn isOpen_univ _ hf.contDiffOn)
  have hF' (i : Fin 3) : ContDiff ℝ ∞ (F i) :=
    ((coordinateTransport (E := E) i).contDiff.comp hv).clm_apply (hD i)
  have hP (i : Fin 3) : SpatialGevreyL2 (F i)
      (‖coordinateTransport (E := E) i‖*(A*(4*R*B))) (8*R) := by
    have h := SpatialGevreyL2.bilinear (coordinateTransport i) hv (hD i)
      hA (by positivity) (by positivity) hV (hF.directional hf hB hR i)
    rw [show 2*(4*R) = 8*R by ring, mul_assoc] at h
    exact h
  have he : (fun x => fderiv ℝ f x (v x)) = fun x => ∑ i, F i x := by
    funext x
    let D := fderiv ℝ f x
    have hBasis : (∑ i : Fin 3, v x i • axis i) = v x := by
      simpa only [axis,EuclideanSpace.basisFun_repr,EuclideanSpace.basisFun_apply]
        using (EuclideanSpace.basisFun (Fin 3) ℝ).sum_repr (v x)
    change D (v x) = _
    rw [← hBasis,map_sum]
    apply Finset.sum_congr rfl
    intro i _
    rw [map_smul,show F i x = v x i • D (axis i) from coordinateTransport_apply i (v x) _]
  rw [he,Finset.sum_mul]
  exact SpatialGevreyL2.finset_sum univ (fun i _ => hF' i) (fun i _ => hP i)

/-- A uniform derivative budget for the actual transport product. -/
theorem SpatialGevreyL2.transport {v : Space → Space} {f : Space → E}
    (hv : ContDiff ℝ ∞ v) (hf : ContDiff ℝ ∞ f) {A B R : ℝ}
    (hA : 0 ≤ A) (hB : 0 ≤ B) (hR : 0 ≤ R)
    (hV : SpatialGevreySup v A (4*R)) (hF : SpatialGevreyL2 f B R) :
    SpatialGevreyL2 (fun x => fderiv ℝ f x (v x))
      ((∑ i : Fin 3, ‖(lsmul ℝ ℝ (E := E)).comp
        (EuclideanSpace.proj i : Space →L[ℝ] ℝ)‖)*(A*(4*R*B))) (8*R) :=
  spatialGevreyL2_transport hv hf hA hB hR hV hF

set_option maxHeartbeats 9600000 in
theorem exists_seedMaterialQuotient_gevrey {A B D C R : ℝ}
    (hA : 0 ≤ A) (hB : 0 ≤ B) (hD : 0 ≤ D) (hC : 0 ≤ C) (hR : 0 ≤ R) :
    ∃ L S : ℝ, 0 < L ∧ 0 ≤ S ∧ ∀ {μ : ℝ}, 0 ≤ μ →
      ∀ {v : Space → Space} {f d : Space → E} {c : Space → ℝ},
      ContDiff ℝ ∞ v → ContDiff ℝ ∞ f → ContDiff ℝ ∞ d → ContDiff ℝ ∞ c →
      (∀ x, c x ∈ Icc ((2:ℝ)⁻¹) 2) →
      SpatialGevreySup c A R → SpatialGevreySup v (B*μ) (4*R) →
      SpatialGevreyL2 f (D*μ) R → SpatialGevreyL2 d (C*μ^2) R →
      SpatialGevreyL2 (fun x => (c x)⁻¹ • (d x+fderiv ℝ f x (v x))) (L*μ^2) S := by
  let K := (∑ i : Fin 3, ‖coordinateTransport (E := E) i‖)*(B*(4*R*D))
  let Q := max (8*R) ((3*R)*(A*(3*2)+2))
  let P : ℝ →L[ℝ] E →L[ℝ] E := lsmul ℝ ℝ
  let L := 1+‖P‖*8*(C+K)
  have hK : 0 ≤ K := by dsimp only [K]; positivity
  have hQ : 0 ≤ Q := (show 0 ≤ 8*R by positivity).trans (le_max_left _ _)
  have hL : 0 < L := by dsimp only [L]; positivity
  refine ⟨L,2*Q,hL,by positivity,?_⟩
  intro μ hμ v f d c hv hf hd hc hc₀ hc0 hv0 hf0 hd0
  have hcPos : ∀ x, 0 < c x := fun x => (by norm_num : (0:ℝ) < 2⁻¹).trans_le (hc₀ x).1
  have hInv₀ := spatialGevreySup_positivePower hc (P := 2) (p := -1)
    (by norm_num) hA hR (by norm_num) hc₀ hc0
  have hInv : SpatialGevreySup (fun x => (c x)⁻¹) 8 Q := by
    intro l x
    have he := hInv₀ l x
    simp only [Real.rpow_neg_one,show (2:ℝ)^3 = 8 by norm_num] at he
    exact he.trans (by gcongr; exact le_max_right _ _)
  have hInvDiff : ContDiff ℝ ∞ (fun x => (c x)⁻¹) := hc.inv (fun x => (hcPos x).ne')
  let G (x : Space) := fderiv ℝ f x (v x)
  have hG : ContDiff ℝ ∞ G := (hf.fderiv_right (m := ∞) (by simp)).clm_apply hv
  have hBase := spatialGevreyL2_transport hv hf (mul_nonneg hB hμ) (mul_nonneg hD hμ) hR hv0 hf0
  have hGrow : SpatialGevreyL2 G (K*μ^2) (8*R) := by
    have he :
        (∑ i : Fin 3, ‖coordinateTransport (E := E) i‖)*(B*μ*(4*R*(D*μ))) = K*μ^2 := by
      dsimp only [K]
      ring
    rw [he] at hBase
    exact hBase
  have hR' : 8*R ≤ Q := le_max_left _ _
  have hData : SpatialGevreyL2 d (C*μ^2) Q := spatialGevreyL2_mono (by positivity) hR le_rfl
    ((by linarith only [hR] : R ≤ 8*R).trans hR') hd0
  have hGrad : SpatialGevreyL2 G (K*μ^2) Q := spatialGevreyL2_mono (by positivity)
    (by positivity) le_rfl hR' hGrow
  have hSum : SpatialGevreyL2 (fun x => d x+G x) ((C+K)*μ^2) Q := by
    simpa only [add_mul] using hData.add hd hG hGrad
  have h := SpatialGevreyL2.bilinear P hInvDiff (hd.add hG) (by norm_num) (by positivity)
    hQ hInv hSum
  refine spatialGevreyL2_mono (by positivity) (by positivity) ?_ le_rfl h
  calc
    _ = (‖P‖*8*(C+K))*μ^2 := by ring
    _ ≤ L*μ^2 := mul_le_mul_of_nonneg_right (le_add_of_nonneg_left zero_le_one) (sq_nonneg μ)

end ChaplyginBlowup.Seed
