import ChaplyginBlowup.OuterSeedParentPhaseFirstJets

/-! The exact parent contributes a broad Mach-size derivative on the
same seed history. Its zeroth sound mode is handled separately from the
small logarithmic spatial gradient. -/
noncomputable section
open Set ContinuousLinearMap
open scoped ContDiff Topology
namespace ChaplyginBlowup.Seed
open Acoustic

private theorem full_seed_derivative_norm {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E]
    {t : ℝ} {x : Space} {f : SpaceTime → E} (diff : DifferentiableAt ℝ f (t,x)) :
    ‖fderiv ℝ f (t,x)‖ ≤ ‖fderiv ℝ f (t,x) (1,0)‖+‖fderiv ℝ (fun y => f (t,y)) x‖ := by
  let L := fderiv ℝ f (t,x)
  have eq : fderiv ℝ (fun y => f (t,y)) x = L.comp (inr ℝ ℝ Space) :=
    (diff.hasFDerivAt.comp x (hasFDerivAt_prodMk_right t x)).fderiv
  rw [eq]
  apply opNorm_le_bound _ (add_nonneg (norm_nonneg _) (norm_nonneg _))
  intro d
  have decomp : d = d.1 • ((1,0):SpaceTime)+(0,d.2) := by ext <;> simp
  have split : L d = d.1 • L (1,0)+(L.comp (inr ℝ ℝ Space)) d.2 := by
    conv_lhs => rw [decomp,map_add,map_smul]
    rfl
  change ‖L d‖ ≤ _
  rw [split,add_mul]
  apply (norm_add_le _ _).trans (add_le_add _ _)
  · rw [norm_smul,mul_comm]
    exact mul_le_mul_of_nonneg_left (le_max_left _ _) (norm_nonneg _)
  · exact ((L.comp (inr ℝ ℝ Space)).le_opNorm _).trans
      (mul_le_mul_of_nonneg_left (le_max_right _ _) (norm_nonneg _))

theorem PreparedFiniteSeedHistory.parent_radial_derivative
    {speed A Q At Qt B R P r M Mt : ℝ} (hr : 0 < r) (hM : 0 < M) (hMt : 0 < Mt) :
    ∃ C : ℝ, 1 ≤ C ∧ ∀ {X τ μ : ℝ}, 0 < τ → 0 < μ → μ ≤ 1 →
    ∀ {N : ℕ} {w : Flow} {φ : SpaceTime → ℝ} {m a : SpaceTime → Space} {P₂ : SoundProfile}
      {V : ℕ → SoundProfile} {K : Set Space},
    PreparedFiniteSeedHistory X τ μ speed A Q At Qt B R P r M Mt N w φ m a P₂ V K →
    let T := τ/μ
    let W (z : SpaceTime) : SoundState := (w.v z.1 z.2,(w.ρ z.1 z.2)⁻¹)
    ∀ t ∈ Ioo (0:ℝ) T, ∀ x : Space, DifferentiableAt ℝ W (t,x) ∧ ‖w.v t x‖ ≤ C*μ ∧
      ‖fderiv ℝ W (t,x)‖ ≤ (Iic (2+T)).indicator (fun _ => C*μ) ‖x‖ := by
  obtain ⟨H,D,hH,hD,velocity⟩ := PreparedFiniteSeedHistory.velocity_time_sup_grades 1
    (speed := speed) (A := A) (Q := Q) (At := At) (Qt := Qt) (B := B) (R := R) (P := P) hr hM hMt
  obtain ⟨F,G,hF,_hG,sound⟩ := PreparedFiniteSeedHistory.sound_coefficient_time_grades 1
    (speed := speed) (A := A) (Q := Q) (At := At) (Qt := Qt) (B := B) (R := R) (P := P) hr hM hMt
  let C := 1+H+3*H*D+3*F
  have c1 : 1 ≤ C := by dsimp only [C]; nlinarith only [hH,hF,mul_nonneg hH.le hD.le]
  refine ⟨C,c1,?_⟩
  intro X τ μ hτ hm hu N w φ m a P₂ V K data T W t ht x
  let z : SpaceTime := (t,x)
  let S := Icc (0:ℝ) T ×ˢ (univ : Set Space)
  let u : Icc (0:ℝ) T := ⟨t,Ioo_subset_Icc_self ht⟩
  let v (y : SpaceTime) := w.v y.1 y.2
  let c (y : SpaceTime) := (w.ρ y.1 y.2)⁻¹
  have nh : S ∈ 𝓝 z := Filter.mem_of_superset ((isOpen_Ioo.prod isOpen_univ).mem_nhds
    (show z ∈ Ioo (0:ℝ) T ×ˢ (univ : Set Space) from ⟨ht,mem_univ _⟩))
    (Set.prod_mono Ioo_subset_Icc_self Subset.rfl)
  have vel := velocity hτ hm hu data u
  have snd := sound hτ hm hu data
  have sc := snd.2.2 u
  have vv : ‖v z‖ ≤ H*μ := by simpa [v,z,u,orderedDerivative,orderedDerivativeWithin] using vel 0 (by decide) [] x
  obtain ⟨_,_,_,_,_,_,sw,_,_,_,_,off,_⟩ := data
  have smooth : DifferentiableAt ℝ W z := (sw.contDiffAt nh).differentiableAt (by simp)
  have hm2 : μ^2 ≤ μ := by simpa only [pow_two,mul_one] using mul_le_mul_of_nonneg_left hu hm.le
  have HC : H ≤ C := by dsimp only [C]; nlinarith only [hF,hH,mul_nonneg hH.le hD.le]
  refine ⟨smooth,vv.trans (mul_le_mul_of_nonneg_right HC hm.le),?_⟩
  by_cases h : ‖x‖ ≤ 2+T
  · rw [indicator_of_mem (show ‖x‖ ∈ Iic _ from h)]
    have vt : ‖fderiv ℝ v z (1,0)‖ ≤ H*μ := by
      rw [← fderivWithin_of_mem_nhds nh]
      exact (show ‖fderivWithin ℝ v S z (1,0)‖ ≤ H*μ^2 by
        simpa [v,z,u,orderedDerivative,orderedDerivativeWithin] using vel 1 le_rfl [] x).trans
          (mul_le_mul_of_nonneg_left hm2 hH.le)
    have vx : ‖fderiv ℝ (w.v t) x‖ ≤ 3*(H*μ*D) := (opNorm_le_sum_axis _).trans <| calc
      _ ≤ ∑ _i : Fin 3, H*μ*D := Finset.sum_le_sum fun i _ => by
        simpa [u,orderedDerivative,orderedDerivativeWithin,directional] using vel 0 (by decide) [i] x
      _ = _ := by simp
    have ct : ‖fderiv ℝ c z (1,0)‖ ≤ F*μ := by
      rw [← fderivWithin_of_mem_nhds nh]
      exact (show ‖fderivWithin ℝ c S z (1,0)‖ ≤ F*μ^2 by
        simpa [c,z,u,orderedDerivative,orderedDerivativeWithin] using (sc.2 1 le_rfl).1 [] x).trans
          (mul_le_mul_of_nonneg_left hm2 hF.le)
    have range := snd.1 z ⟨u.property,mem_univ _⟩
    have cp : 0 < c z := (by norm_num : (0:ℝ)<2⁻¹).trans_le range.1
    have cg : ‖seedLogSoundGradient c z‖ ≤ F*μ^2 := by
      simpa [c,z,u,orderedDerivative] using sc.1 [] x
    rw [seedLogSoundGradient,norm_smul,Real.norm_of_nonneg (inv_nonneg.mpr cp.le)] at cg
    have cx : ‖fderiv ℝ (fun y => c (t,y)) x‖ ≤ 2*(F*μ) := by
      calc
        _ = c z*((c z)⁻¹*‖fderiv ℝ (fun y => c (t,y)) x‖) := by rw [← mul_assoc,mul_inv_cancel₀ cp.ne',one_mul]
        _ ≤ 2*(F*μ) := mul_le_mul range.2 (cg.trans (mul_le_mul_of_nonneg_left hm2 hF.le))
          (mul_nonneg (inv_nonneg.mpr cp.le) (norm_nonneg _)) zero_le_two
    have vd := (full_seed_derivative_norm (f := v) smooth.fst).trans (add_le_add vt vx)
    have cd := (full_seed_derivative_norm (f := c) smooth.snd).trans (add_le_add ct cx)
    have de : fderiv ℝ W z = (fderiv ℝ v z).prod (fderiv ℝ c z) :=
      (smooth.fst.hasFDerivAt.prodMk smooth.snd.hasFDerivAt).fderiv
    change ‖fderiv ℝ W z‖ ≤ C*μ
    rw [de,opNorm_prod,Prod.norm_def]
    dsimp only [C]
    exact max_le (vd.trans (by nlinarith only [hm,mul_nonneg hF.le hm.le]))
      (cd.trans (by nlinarith only [hm,mul_nonneg hH.le hm.le,mul_nonneg (mul_nonneg hH.le hD.le) hm.le]))
  · rw [indicator_of_notMem (show ‖x‖ ∉ Iic _ from h)]
    have zero : W =ᶠ[𝓝 z] (fun _ => ((0,1):SoundState)) := by
      have op := isOpen_lt (continuous_const (y := 2+T)) (continuous_norm (E := Space))
      filter_upwards [(isOpen_Ioo.prod op).mem_nhds
        (show z ∈ Ioo (0:ℝ) T ×ˢ {y : Space | 2+T < ‖y‖} from ⟨ht,lt_of_not_ge h⟩)] with y hy
      exact off y.1 (Ioo_subset_Icc_self hy.1) y.2 hy.2
    change ‖fderiv ℝ W z‖ ≤ 0
    rw [zero.fderiv_eq]
    simp

end ChaplyginBlowup.Seed
