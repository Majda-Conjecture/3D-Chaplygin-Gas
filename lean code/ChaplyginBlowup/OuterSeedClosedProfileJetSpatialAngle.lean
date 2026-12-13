import ChaplyginBlowup.SeedPhysicalProfileFullTensors
import ChaplyginBlowup.SeedPhysicalProfileFirstJet

/-! Fixed-time space–angle derivatives of the *full closed* cylindrical
first jet. Only a single time derivative occurs, even on the end faces. -/
noncomputable section
open Set ContinuousLinearMap
open scoped ContDiff Topology
namespace ChaplyginBlowup.Seed
open Acoustic

private abbrev angleSlice (t : ℝ) (p : Space × ℝ) : SpaceTime × ℝ := ((t,p.1),p.2)

private abbrev sliceTangent : (Space × ℝ) →L[ℝ] (SpaceTime × ℝ) :=
  ((0 : (Space × ℝ) →L[ℝ] ℝ).prod (fst ℝ Space ℝ)).prod (snd ℝ Space ℝ)

private theorem slice_hasFDerivAt (t : ℝ) (p : Space × ℝ) :
    HasFDerivAt (angleSlice t) sliceTangent p :=
  ((hasFDerivAt_const t p).prodMk (fst ℝ Space ℝ).hasFDerivAt).prodMk (snd ℝ Space ℝ).hasFDerivAt

private theorem jet_slice_difference {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    {T : ℝ} (hT : 0 < T) (t : Icc (0:ℝ) T) (f : SpaceTime × ℝ → E) {a b : ℝ}
    (ha : 0 ≤ a) (hb : 0 ≤ b) :
    let Ω := (Icc (0:ℝ) T ×ˢ (univ : Set Space)) ×ˢ (univ : Set ℝ)
    let F (p : Space × ℝ) := f (angleSlice t p)
    let J (p : Space × ℝ) := fderivWithin ℝ f Ω (angleSlice t p)
    let W (p : Space × ℝ) := J p (((1,0):SpaceTime),0)
    ContDiffOn ℝ ∞ f Ω →
    (∀ p, ‖fderiv ℝ W p‖ ≤ a) → (∀ p, ‖iteratedFDeriv ℝ 2 F p‖ ≤ b) →
    ∀ p s, ‖J p-J s‖ ≤ (a+b)*‖p-s‖ := by
  intro Ω F J W reg time space
  have unique : UniqueDiffOn ℝ Ω := ((uniqueDiffOn_Icc hT).prod uniqueDiffOn_univ).prod uniqueDiffOn_univ
  have inside (p : Space × ℝ) : angleSlice t p ∈ Ω := ⟨⟨t.property,mem_univ _⟩,mem_univ _⟩
  have emb : ContDiff ℝ ∞ (angleSlice t) := (contDiff_const.prodMk contDiff_fst).prodMk contDiff_snd
  have sf : ContDiff ℝ ∞ F := contDiffOn_univ.mp (reg.comp emb.contDiffOn (fun p _ => inside p))
  have sj : ContDiff ℝ ∞ J := contDiffOn_univ.mp ((reg.fderivWithin unique (m := ∞) (by simp)).comp
    emb.contDiffOn (fun p _ => inside p))
  have sw : ContDiff ℝ ∞ W := sj.clm_apply contDiff_const
  have sd : ContDiff ℝ ∞ (fderiv ℝ F) := sf.fderiv_right (by simp)
  have slice (p : Space × ℝ) : fderiv ℝ F p = (J p).comp sliceTangent :=
    ((reg.differentiableOn (by simp) _ (inside p)).hasFDerivWithinAt.comp_hasFDerivAt p
      (slice_hasFDerivAt t p) (Filter.Eventually.of_forall inside)).fderiv
  have eval (p : Space × ℝ) (h : SpaceTime × ℝ) :
      J p h = h.1.1 • W p + fderiv ℝ F p (h.1.2,h.2) := by
    rw [slice]
    have decomp : h = h.1.1 • (((1,0):SpaceTime),(0:ℝ)) + sliceTangent (h.1.2,h.2) := by
      ext <;> simp [sliceTangent]
    conv_lhs => rw [decomp,map_add,map_smul]
    rfl
  have d2 (p : Space × ℝ) : ‖fderiv ℝ (fderiv ℝ F) p‖ ≤ b := by
    rw [← norm_iteratedFDeriv_one, norm_iteratedFDeriv_fderiv]
    exact space p
  intro p s
  have wt := Convex.norm_image_sub_le_of_norm_fderiv_le (s := (univ : Set (Space × ℝ)))
    (fun x _ => sw.differentiable (by simp) x) (fun x _ => time x) convex_univ (mem_univ s) (mem_univ p)
  have sp := Convex.norm_image_sub_le_of_norm_fderiv_le (s := (univ : Set (Space × ℝ)))
    (fun x _ => sd.differentiable (by simp) x) (fun x _ => d2 x) convex_univ (mem_univ s) (mem_univ p)
  apply opNorm_le_bound _ (mul_nonneg (add_nonneg ha hb) (norm_nonneg _))
  intro h
  have htime : ‖h.1.1‖ ≤ ‖h‖ := (le_max_left _ _).trans (le_max_left _ _)
  have hspace : ‖(h.1.2,h.2)‖ ≤ ‖h‖ := max_le ((le_max_right _ _).trans (le_max_left _ _)) (le_max_right _ _)
  have diff : (J p-J s) h = h.1.1 • (W p-W s)+(fderiv ℝ F p-fderiv ℝ F s) (h.1.2,h.2) := by
    simp only [sub_apply,eval,smul_sub]
    abel
  rw [diff]
  calc
    _ ≤ ‖h.1.1‖*‖W p-W s‖+‖fderiv ℝ F p-fderiv ℝ F s‖*‖(h.1.2,h.2)‖ :=
      (norm_add_le _ _).trans (add_le_add (norm_smul _ _).le ((fderiv ℝ F p-fderiv ℝ F s).le_opNorm _))
    _ ≤ ‖h‖*(a*‖p-s‖)+(b*‖p-s‖)*‖h‖ := add_le_add
      (mul_le_mul htime wt (norm_nonneg _) (norm_nonneg _))
      (mul_le_mul sp hspace (norm_nonneg _) (mul_nonneg hb (norm_nonneg _)))
    _ = _ := by ring

theorem CompletedProfileMixedGrades.closed_first_jet_spatial_angle {T X μ : ℝ} {b q : ℕ} {U : SoundProfile}
    (grade : CompletedProfileMixedGrades T X μ b q U) (hT : 0 < T) (hx : 2 ≤ X)
    (hm : 0 ≤ μ) (hu : μ ≤ 1) (hb : 1 ≤ b) (t : Icc (0:ℝ) T) :
    let Ω := (Icc (0:ℝ) T ×ˢ (univ : Set Space)) ×ˢ (univ : Set ℝ)
    let J (p : Space × ℝ) := fderivWithin ℝ U Ω ((t,p.1),p.2)
    ContDiffOn ℝ ∞ U Ω → ContDiff ℝ ∞ J ∧ ∀ p,
      ‖J p‖ ≤ μ*X^(3*q+8) ∧ ‖fderiv ℝ J p‖ ≤ μ*X^(3*q+8) := by
  intro Ω J reg
  have unique : UniqueDiffOn ℝ Ω := ((uniqueDiffOn_Icc hT).prod uniqueDiffOn_univ).prod uniqueDiffOn_univ
  have inside (p : Space × ℝ) : angleSlice t p ∈ Ω := ⟨⟨t.property,mem_univ _⟩,mem_univ _⟩
  have emb : ContDiff ℝ ∞ (angleSlice t) := (contDiff_const.prodMk contDiff_fst).prodMk contDiff_snd
  refine ⟨contDiffOn_univ.mp ((reg.fderivWithin unique (m := ∞) (by simp)).comp emb.contDiffOn
    (fun p _ => inside p)),?_⟩
  let v (y : SpaceTime × ℝ) := (U y).fst
  let c (y : SpaceTime × ℝ) := (U y).snd
  let M := μ*X^(3*q)
  have x1 := one_le_two.trans hx
  have x0 := zero_le_one.trans x1
  have m0 : 0 ≤ M := mul_nonneg hm (pow_nonneg x0 _)
  have m2 : μ^2 ≤ μ := by simpa only [pow_two,mul_one] using mul_le_mul_of_nonneg_left hu hm
  have grow : X^(q*2) ≤ X^(3*q) := pow_le_pow_right₀ x1 (by omega)
  -- The time column uses one space–angle derivative. The other four
  -- columns use the second space–angle tensor without a time derivative.
  have g1 := grade.full_tensors hT t 1 1 hb reg
  have g2 := grade.full_tensors hT t 0 2 (Nat.zero_le _) reg
  have tbound : 4*(μ^2*(X^(q*2)*(1:ℝ))) ≤ 4*M := by
    rw [mul_one]
    exact mul_le_mul_of_nonneg_left (mul_le_mul m2 grow (pow_nonneg x0 _) hm) (by norm_num)
  have spaceV : 16*(μ*(X^(q*3)*(4:ℝ))) = 64*M := by dsimp only [M]; rw [Nat.mul_comm q 3]; ring
  have spaceC : 16*(μ^2*(X^(q*3)*(4:ℝ))) ≤ 64*M := by
    rw [← spaceV]
    gcongr
  have capV := jet_slice_difference hT t v (a := 4*M) (b := 64*M) (by positivity) (by positivity)
    reg.fst (fun p => by
      have g := g1.1 p
      simpa [v,orderedDerivativeWithin,norm_iteratedFDeriv_one] using g.trans (by simpa using tbound))
    (fun p => by
      have g := g2.1 p
      simpa [v,orderedDerivativeWithin] using g.trans_eq (by norm_num [Nat.factorial]; exact spaceV))
  have capC := jet_slice_difference hT t c (a := 4*M) (b := 64*M) (by positivity) (by positivity)
    reg.snd (fun p => by
      have g := g1.2.2.1 p
      simpa [c,orderedDerivativeWithin,norm_iteratedFDeriv_one] using g.trans (by simpa using tbound))
    (fun p => by
      have g := g2.2.2.1 p
      simpa [c,orderedDerivativeWithin] using g.trans (by norm_num [Nat.factorial]; exact spaceC))
  let V (p : Space × ℝ) := fderivWithin ℝ v Ω (angleSlice t p)
  let C (p : Space × ℝ) := fderivWithin ℝ c Ω (angleSlice t p)
  have split (p : Space × ℝ) : J p = (V p).prod (C p) := by
    have dv := (reg.fst.differentiableOn (by simp) _ (inside p)).hasFDerivWithinAt
    have dc := (reg.snd.differentiableOn (by simp) _ (inside p)).hasFDerivWithinAt
    exact (dv.prodMk dc).fderivWithin (unique _ (inside p))
  intro p
  have first := (grade.closed_first_jet hT hx hm hu hb reg (angleSlice t p) (inside p)).1.2
  refine ⟨first.trans (mul_le_mul_of_nonneg_left (pow_le_pow_right₀ x1 (by omega : q*2+3 ≤ 3*q+8)) hm),?_⟩
  have big : 4*M+64*M ≤ μ*X^(3*q+8) := by
    have x8 : (68:ℝ) ≤ X^8 := (by norm_num : (68:ℝ) ≤ 2^8).trans (pow_le_pow_left₀ (by norm_num) hx 8)
    calc
      _ = M*68 := by ring
      _ ≤ M*X^8 := mul_le_mul_of_nonneg_left x8 m0
      _ = _ := by dsimp only [M]; rw [pow_add,mul_assoc]
  apply (norm_fderiv_le_of_lip' ℝ (by positivity : 0 ≤ 4*M+64*M) _).trans big
  apply Filter.Eventually.of_forall
  intro s
  have ringJ : J s-J p = (V s-V p).prod (C s-C p) := by rw [split,split]; ext <;> rfl
  rw [ringJ,opNorm_prod,Prod.norm_def]
  exact max_le (capV s p) (capC s p)

theorem CompletedProfileMixedGrades.closed_state_spatial_angle {T X μ : ℝ} {b q : ℕ} {U : SoundProfile}
    (grade : CompletedProfileMixedGrades T X μ b q U) (hT : 0 < T) (hx : 2 ≤ X)
    (hm : 0 ≤ μ) (hu : μ ≤ 1) (hb : 1 ≤ b) (t : Icc (0:ℝ) T) :
    let Ω := (Icc (0:ℝ) T ×ˢ (univ : Set Space)) ×ˢ (univ : Set ℝ)
    let F (p : Space × ℝ) := U ((t,p.1),p.2)
    ContDiffOn ℝ ∞ U Ω → ContDiff ℝ ∞ F ∧ ∀ p,
      ‖F p‖ ≤ μ*X^(3*q+8) ∧ ‖fderiv ℝ F p‖ ≤ μ*X^(3*q+8) := by
  intro Ω F reg
  have inside (p : Space × ℝ) : angleSlice t p ∈ Ω := ⟨⟨t.property,mem_univ _⟩,mem_univ _⟩
  have emb : ContDiff ℝ ∞ (angleSlice t) := (contDiff_const.prodMk contDiff_fst).prodMk contDiff_snd
  refine ⟨contDiffOn_univ.mp (reg.comp emb.contDiffOn (fun p _ => inside p)),?_⟩
  intro p
  have bounds := (grade.closed_first_jet hT hx hm hu hb reg (angleSlice t p) (inside p)).1
  have larger := mul_le_mul_of_nonneg_left (pow_le_pow_right₀ (one_le_two.trans hx)
    (by omega : q*2+3 ≤ 3*q+8)) hm
  have tang : ‖sliceTangent‖ ≤ 1 := by
    apply opNorm_le_bound _ zero_le_one
    intro y
    change max (max ‖(0:ℝ)‖ ‖y.1‖) ‖y.2‖ ≤ 1*max ‖y.1‖ ‖y.2‖
    rw [norm_zero,max_eq_right (norm_nonneg _),one_mul]
  have d : fderiv ℝ F p = (fderivWithin ℝ U Ω (angleSlice t p)).comp sliceTangent :=
    ((reg.differentiableOn (by simp) _ (inside p)).hasFDerivWithinAt.comp_hasFDerivAt p
      (slice_hasFDerivAt t p) (Filter.Eventually.of_forall inside)).fderiv
  refine ⟨bounds.1.trans larger,?_⟩
  rw [d]
  exact (opNorm_comp_le _ _).trans ((mul_le_of_le_one_right (norm_nonneg _) tang).trans (bounds.2.trans larger))

end ChaplyginBlowup.Seed
