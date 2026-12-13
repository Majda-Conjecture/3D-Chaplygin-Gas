import ChaplyginBlowup.SeedPreparedSoundAllTime
import ChaplyginBlowup.SeedGevreySpatialSupProducts
import Mathlib.Analysis.InnerProductSpace.Dual

/-! Uniform first spatial derivatives of the true phase and background coefficients of
the finite seed. The spacetime derivatives are taken within the closed physical slab.
Only their spatial and angular arguments vary in the final estimate. -/
noncomputable section
open Set ContinuousLinearMap InnerProductSpace
open scoped ContDiff RealInnerProductSpace
namespace ChaplyginBlowup.Seed
open Acoustic

variable {E F : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  [NormedAddCommGroup F] [NormedSpace ℝ F]

private def timeLift (E : Type*) [NormedAddCommGroup E] [NormedSpace ℝ E] :=
  smulRightL ℝ SpaceTime E (fst ℝ ℝ Space)

private def spaceLift (E : Type*) [NormedAddCommGroup E] [NormedSpace ℝ E] :=
  (compL ℝ SpaceTime Space E).flip (snd ℝ ℝ Space)

private theorem split_slab_derivative {I : Set ℝ} {u : SpaceTime → E}
    (hu : DifferentiableOn ℝ u (I ×ˢ (univ : Set Space))) {t : ℝ} (ht : t ∈ I) (x : Space) :
    let L := fderivWithin ℝ u (I ×ˢ (univ : Set Space)) (t,x)
    L = timeLift E (L (1,0))+spaceLift E (fderiv ℝ (fun z => u (t,z)) x) := by
  intro L
  apply ContinuousLinearMap.ext
  intro y
  have dec : y = y.1 • ((1,0):SpaceTime)+(0,y.2) := by ext <;> simp
  rw [fderiv_spaceSlice hu ht]
  change L y = y.1 • L (1,0)+L (0,y.2)
  conv_lhs => rw [dec,map_add,map_smul]

private theorem pair_grade {f : Space → E} {g : Space → F} {A R : ℝ}
    (sf : ContDiff ℝ ∞ f) (sg : ContDiff ℝ ∞ g)
    (hf : SpatialGevreySup f A R) (hg : SpatialGevreySup g A R) :
    SpatialGevreySup (fun x => (f x,g x)) A R := by
  intro l x
  let h (y : Space) := (f y,g y)
  have sh : ContDiff ℝ ∞ h := sf.prodMk sg
  let L := orderedDerivative (l.map axis) h x
  change max ‖L.1‖ ‖L.2‖ ≤ _
  have ef : orderedDerivative (l.map axis) f x = L.1 :=
    orderedDerivative_map isOpen_univ (l.map axis) (fst ℝ E F) sh.contDiffOn (mem_univ x)
  have eg : orderedDerivative (l.map axis) g x = L.2 :=
    orderedDerivative_map isOpen_univ (l.map axis) (snd ℝ E F) sh.contDiffOn (mem_univ x)
  rw [← ef,← eg]
  exact max_le (hf l x) (hg l x)

private theorem smooth_slice {I : Set ℝ} {u : SpaceTime → E}
    (hu : ContDiffOn ℝ ∞ u (I ×ˢ (univ : Set Space))) {t : ℝ} (ht : t ∈ I) :
    ContDiff ℝ ∞ (fun x : Space => u (t,x)) :=
  contDiffOn_univ.mp (hu.comp (contDiff_const.prodMk contDiff_id).contDiffOn
    (fun x _ => ⟨ht,mem_univ x⟩))

private theorem angle_slice_c1 {f : Space → E} {H R : ℝ} (sf : ContDiff ℝ ∞ f)
    (gf : SpatialGevreySup f H R) :
    let F (p : Space × ℝ) := f p.1
    ContDiff ℝ ∞ F ∧ ∀ p, ‖F p‖ ≤ max H (3*(H*R)) ∧
      ‖fderiv ℝ F p‖ ≤ max H (3*(H*R)) := by
  intro F
  refine ⟨sf.comp contDiff_fst,fun p => ⟨?_,?_⟩⟩
  · exact (show ‖F p‖ ≤ H by simpa [F,orderedDerivative] using gf [] p.1).trans (le_max_left _ _)
  · let L := fderiv ℝ f p.1
    have single (i : Fin 3) : ‖L (axis i)‖ ≤ H*R := by
      simpa [L,orderedDerivative,directional] using gf [i] p.1
    have cap : ‖L‖ ≤ 3*(H*R) := (opNorm_le_sum_axis L).trans
      ((Finset.sum_le_sum (fun i _ => single i)).trans_eq (by simp))
    have eq : fderiv ℝ F p = L.comp (fst ℝ Space ℝ) :=
      (((sf.differentiable (by simp) p.1).hasFDerivAt).comp p (fst ℝ Space ℝ).hasFDerivAt).fderiv
    rw [eq]
    exact (L.opNorm_comp_le _).trans (((mul_le_of_le_one_right (norm_nonneg _) (ContinuousLinearMap.norm_fst_le ℝ Space ℝ)).trans cap).trans
      (le_max_right _ _))

private theorem abs_grade {f : Space → E} {A R : ℝ} (g : SpatialGevreySup f A R) :
    SpatialGevreySup f |A| |R| := by
  intro l x
  apply (g l x).trans
  apply mul_le_mul_of_nonneg_right _ (sq_nonneg _)
  simpa only [abs_mul,abs_pow] using le_abs_self (A*R^l.length)

private def timeSpaceCap (E : Type*) [NormedAddCommGroup E] [NormedSpace ℝ E] (Ht Hx : ℝ) :=
  ‖timeLift E‖*Ht+‖spaceLift E‖*Hx

private theorem combine_grade {a : Space → E} {J : Space → Space →L[ℝ] E} {A B R : ℝ}
    (sa : ContDiff ℝ ∞ a) (sJ : ContDiff ℝ ∞ J)
    (ga : SpatialGevreySup a A R) (gJ : SpatialGevreySup J B R) :
    SpatialGevreySup (fun x => timeLift E (a x)+spaceLift E (J x)) (timeSpaceCap E A B) R :=
  (ga.postcomp sa (timeLift E)).add ((timeLift E).contDiff.comp sa)
    ((spaceLift E).contDiff.comp sJ) (gJ.postcomp sJ (spaceLift E))

theorem PreparedFiniteSeedHistory.parent_phase_slice_c1
    {speed A Q At Qt B R P r M Mt : ℝ} (hr : 0 < r) (hM : 0 < M) (hMt : 0 < Mt) :
    ∃ C : ℝ, 1 ≤ C ∧ ∀ {X τ μ : ℝ}, 0 < τ → 0 < μ → μ ≤ 1 →
    ∀ {N : ℕ} {w : Flow} {φ : SpaceTime → ℝ} {m a : SpaceTime → Space}
      {P₂ : SoundProfile} {V : ℕ → SoundProfile} {K : Set Space},
    PreparedFiniteSeedHistory X τ μ speed A Q At Qt B R P r M Mt N w φ m a P₂ V K →
    let I := Icc (0:ℝ) (τ/μ)
    let S := I ×ˢ (univ : Set Space)
    let W (z : SpaceTime) : SoundState := (w.v z.1 z.2,(w.ρ z.1 z.2)⁻¹)
    ∀ t : I,
    let u (p : Space × ℝ) := W (t,p.1)
    let D (p : Space × ℝ) := fderivWithin ℝ W S (t,p.1)
    let n (p : Space × ℝ) := fderivWithin ℝ φ S (t,p.1)
    ContDiff ℝ ∞ u ∧ ContDiff ℝ ∞ D ∧ ContDiff ℝ ∞ n ∧
    ∀ p, (‖u p‖ ≤ C ∧ ‖fderiv ℝ u p‖ ≤ C) ∧
      (‖D p‖ ≤ C ∧ ‖fderiv ℝ D p‖ ≤ C) ∧ (‖n p‖ ≤ C ∧ ‖fderiv ℝ n p‖ ≤ C) := by
  obtain ⟨Hv,Rv,hv,rv,vel⟩ := PreparedFiniteSeedHistory.velocity_time_sup_grades 1
    (speed := speed) (A := A) (Q := Q) (At := At) (Qt := Qt) (B := B) (R := R) (P := P) hr hM hMt
  obtain ⟨Hc,Rc,hc,rc,sndGrade⟩ := PreparedFiniteSeedHistory.sound_coefficient_time_grades 1
    (speed := speed) (A := A) (Q := Q) (At := At) (Qt := Qt) (B := B) (R := R) (P := P) hr hM hMt
  let H := max Hv (max Hc |B|)
  let L := max Rv (max Rc |R|)
  let J := (toDual ℝ Space).toContinuousLinearEquiv.toContinuousLinearMap
  let Kφ := timeSpaceCap ℝ (‖(-J)‖*H*H) (‖J‖*H)
  let KW := timeSpaceCap SoundState H (12*L*H)
  let cap (a b : ℝ) := max a (3*(a*b))
  let C := max 1 (max (cap H L) (max (cap KW (4*L)) (cap Kφ (2*L))))
  refine ⟨C,le_max_left _ _,?_⟩
  intro X τ μ hτ hμ hu N w φ m a P₂ V K data I S W t u D n
  let v (z : SpaceTime) := w.v z.1 z.2
  let c (z : SpaceTime) := (w.ρ z.1 z.2)⁻¹
  let Tj {F : Type} [NormedAddCommGroup F] [NormedSpace ℝ F] (f : SpaceTime → F) (x : Space) :=
    fderivWithin ℝ f S (t,x) (1,0)
  have hs : UniqueDiffOn ℝ S := (uniqueDiffOn_Icc (div_pos hτ hμ)).prod uniqueDiffOn_univ
  have chain := data
  obtain ⟨_,_,_,_,_,_,sW,sφ,sm,_,_,_,geo,_,_,_,_,_,_,_,_,_,gm,_⟩ := chain
  have slice (f : SpaceTime → SoundState) (sf : ContDiffOn ℝ ∞ f S) :
      ContDiff ℝ ∞ (fun x : Space => f (t,x)) := smooth_slice sf t.property
  have stime {F : Type} [NormedAddCommGroup F] [NormedSpace ℝ F]
      {f : SpaceTime → F} (sf : ContDiffOn ℝ ∞ f S) : ContDiff ℝ ∞ (Tj f) :=
    smooth_slice ((sf.fderivWithin hs (m := ∞) (by simp)).clm_apply contDiffOn_const) t.property
  have sW₀ := slice W sW
  have H0 : 0 ≤ H := hv.le.trans (le_max_left _ _)
  have L0 : 0 ≤ L := rv.le.trans (le_max_left _ _)
  have small : μ^2 ≤ 1 := pow_le_one₀ hμ.le hu
  have hvH : Hv ≤ H := le_max_left _ _
  have hcH : Hc ≤ H := (le_max_left _ _).trans (le_max_right _ _)
  have hvL : Rv ≤ L := le_max_left _ _
  have hcL : Rc ≤ L := (le_max_left _ _).trans (le_max_right _ _)
  have gv := vel hτ hμ hu data t
  have gc := (sndGrade hτ hμ hu data).2.2 t
  have v₀ : SpatialGevreySup (fun x => v (t,x)) H L :=
    spatialGevreySup_mono (mul_nonneg hv.le hμ.le) rv.le ((mul_le_of_le_one_right hv.le hu).trans hvH) hvL
      (by simpa [v,orderedDerivativeWithin] using gv 0 (by decide))
  have v₁ : SpatialGevreySup (Tj v) H L :=
    spatialGevreySup_mono (mul_nonneg hv.le (sq_nonneg μ)) rv.le ((mul_le_of_le_one_right hv.le small).trans hvH) hvL
      (by simpa [v,Tj,orderedDerivativeWithin] using gv 1 le_rfl)
  have c₀ : SpatialGevreySup (fun x => c (t,x)) H L :=
    spatialGevreySup_mono hc.le rc.le hcH hcL (by simpa [c,orderedDerivativeWithin] using (gc.2 0 (by decide)).1)
  have c₁ : SpatialGevreySup (Tj c) H L :=
    spatialGevreySup_mono (mul_nonneg hc.le (sq_nonneg μ)) rc.le ((mul_le_of_le_one_right hc.le small).trans hcH) hcL
      (by simpa [c,Tj,orderedDerivativeWithin] using (gc.2 1 le_rfl).1)
  have gW₀ := pair_grade sW₀.fst sW₀.snd v₀ c₀
  have gW₁ : SpatialGevreySup (Tj W) H L := by
    have E : Tj W = fun x => (Tj v x,Tj c x) := by
      funext x
      let z : SpaceTime := (t,x)
      have hz : z ∈ S := ⟨t.property,mem_univ x⟩
      have dv := ((sW.fst.differentiableOn (by simp)) z hz).hasFDerivWithinAt
      have dc := ((sW.snd.differentiableOn (by simp)) z hz).hasFDerivWithinAt
      exact congrArg (fun l : SpaceTime →L[ℝ] SoundState => l (1,0)) ((dv.prodMk dc).fderivWithin (hs z hz))
    rw [E]
    exact pair_grade (stime sW.fst) (stime sW.snd) v₁ c₁
  have gDW : SpatialGevreySup (fun x => fderivWithin ℝ W S (t,x)) KW (4*L) := by
    have E := funext (split_slab_derivative (sW.differentiableOn (by simp)) t.property)
    rw [E]
    exact combine_grade (stime sW) (sW₀.fderiv_right (m := ∞) (by simp))
      (spatialGevreySup_mono H0 L0 le_rfl (by linarith only [L0]) gW₁) (gW₀.of_fderiv sW₀ H0 L0)
  have sn := smooth_slice sm t.property
  have gn : SpatialGevreySup (fun x => m (t,x)) H L :=
    spatialGevreySup_mono (abs_nonneg B) (abs_nonneg R) ((le_max_right _ _).trans (le_max_right _ _))
      ((le_max_right _ _).trans (le_max_right _ _)) (abs_grade (gm t).1)
  let grad (x : Space) := J (m (t,x))
  let rate (x : Space) := (-J) (m (t,x)) (v (t,x))
  have gx : SpatialGevreySup grad (‖J‖*H) L := gn.postcomp sn J
  have gt : SpatialGevreySup rate (‖(-J)‖*H*H) (2*L) :=
    SpatialGevreySup.bilinear (-J) sn sW₀.fst H0 H0 L0 gn v₀
  have grad_eq (x : Space) : grad x = fderiv ℝ (fun y => φ (t,y)) x := by
    change (toDual ℝ Space) (m (t,x)) = _
    rw [(geo (t,x) ⟨t.property,mem_univ x⟩).1]
    exact toDual_gradient
  have rate_eq (x : Space) : Tj φ x = rate x := by
    let Lφ := fderivWithin ℝ φ S (t,x)
    have e : Lφ (1,0)+Lφ (0,v (t,x)) = 0 := by
      rw [← map_add]
      simpa only [v,Prod.mk_add_mk,add_zero,zero_add] using (geo (t,x) ⟨t.property,mem_univ x⟩).2.2
    exact (eq_neg_of_add_eq_zero_left e).trans (by
      change -Lφ (0,v (t,x)) = -(grad x (v (t,x)))
      rw [grad_eq, fderiv_spaceSlice (sφ.differentiableOn (by simp)) t.property]
      rfl)
  have gDφ : SpatialGevreySup (fun x => fderivWithin ℝ φ S (t,x)) Kφ (2*L) := by
    have E : (fun x => fderivWithin ℝ φ S (t,x)) =
        (fun x => timeLift ℝ (rate x)+spaceLift ℝ (grad x)) := by
      funext x
      rw [split_slab_derivative (sφ.differentiableOn (by simp)) t.property x,← grad_eq]
      change timeLift ℝ (Tj φ x)+_ = _
      rw [rate_eq]
    rw [E]
    exact combine_grade (((-J).contDiff.comp sn).clm_apply sW₀.fst) (J.contDiff.comp sn) gt
      (spatialGevreySup_mono (mul_nonneg (norm_nonneg J) H0) L0 le_rfl (by linarith only [L0]) gx)
  have wu := angle_slice_c1 sW₀ gW₀
  have wd := angle_slice_c1 (smooth_slice (sW.fderivWithin hs (m := ∞) (by simp)) t.property) gDW
  have pn := angle_slice_c1 (smooth_slice (sφ.fderivWithin hs (m := ∞) (by simp)) t.property) gDφ
  refine ⟨wu.1,wd.1,pn.1,fun p => ?_⟩
  have a₀ : cap H L ≤ C := (le_max_left _ _).trans (le_max_right _ _)
  have a₁ : cap KW (4*L) ≤ C := (le_max_left _ _).trans ((le_max_right _ _).trans (le_max_right _ _))
  have a₂ : cap Kφ (2*L) ≤ C := (le_max_right _ _).trans ((le_max_right _ _).trans (le_max_right _ _))
  exact ⟨⟨(wu.2 p).1.trans a₀,(wu.2 p).2.trans a₀⟩,⟨(wd.2 p).1.trans a₁,(wd.2 p).2.trans a₁⟩,
    ⟨(pn.2 p).1.trans a₂,(pn.2 p).2.trans a₂⟩⟩

end ChaplyginBlowup.Seed
