import ChaplyginBlowup.ConjugatingWeightInterpolation
import ChaplyginBlowup.ConjugatingWeightSpatialJets
import ChaplyginBlowup.OrderedCoefficientInverse
import ChaplyginBlowup.OrderedPartitionCombinatorics
import ChaplyginBlowup.SmoothBilinearSobolev

/-! The two-derivative Sobolev estimate used after `eq:flow-time-chain`.
The weight stays on each true spatial derivative. Its first two relative
derivatives are bounded independently of the physical radius. -/

noncomputable section
open Set Filter MeasureTheory Finset ContinuousLinearMap InnerProductSpace
open scoped ENNReal ContDiff RealInnerProductSpace
namespace ChaplyginBlowup.Seed
open Acoustic Newtonian Sobolev VectorPotential

private theorem relative_weight_two {a R : ℝ} (ha : 0 ≤ a) (hu : a ≤ 3/2) (hr : 1 ≤ R)
    (w : List (Fin 3)) (hw : w.length ≤ 2) (x : Space) :
    ‖orderedDerivative (w.map axis) (conjugatingWeight a R) x‖ ≤ 40*conjugatingWeight a R x := by
  let χ := conjugatingWeight a R
  let g := conjugatingLogGradient a R
  let L (i : Fin 3) : Space →L[ℝ] ℝ := EuclideanSpace.proj i
  have rp := zero_lt_one.trans_le hr
  have sch := conjugatingWeight_contDiff a R
  have sg := conjugatingLogGradient_contDiff a rp
  have positive := conjugatingWeight_pos a R x
  have id (i : Fin 3) : directional (axis i) χ = fun y => χ y*((L i) ∘ g) y := by
    funext y
    change fderiv ℝ (conjugatingWeight a R) y (axis i) = conjugatingWeight a R y*g y i
    rw [conjugatingWeight_fderiv_apply,inner_axis]
  have estimate (i : Fin 3) (n : ℕ) (v : List (Fin 3)) (hv : v.length ≤ n) :
      ‖orderedDerivative (v.map axis) (L i ∘ g) x‖ ≤ a*(2:ℝ)^((n+1)^2) := by
    rw [orderedDerivative_map isOpen_univ (v.map axis) (L i) sg.contDiffOn (mem_univ _)]
    apply (PiLp.norm_apply_le _ i).trans
    simpa only [g,max_eq_left (inv_le_one_of_one_le₀ hr),one_pow,mul_one,abs_of_nonneg ha] using
      norm_orderedDerivative_conjugatingLogGradient_coordinate_le a rp v hv x
  have e₀ (i : Fin 3) : ‖(L i ∘ g) x‖ ≤ 3 := by
    have e := estimate i 0 [] (by simp)
    change ‖(L i ∘ g) x‖ ≤ a*(2:ℝ)^((0+1:ℕ)^2) at e
    norm_num at e
    exact (show ‖(L i ∘ g) x‖ ≤ a*2 by simpa only [Real.norm_eq_abs,Function.comp_apply] using e).trans
      (by linarith only [hu])
  have e₁ (i j : Fin 3) : ‖fderiv ℝ (L i ∘ g) x (axis j)‖ ≤ 24 := by
    have e := estimate i 1 [j] (by simp)
    change ‖fderiv ℝ (L i ∘ g) x (axis j)‖ ≤ a*(2:ℝ)^((1+1:ℕ)^2) at e
    norm_num at e
    exact (show ‖fderiv ℝ (L i ∘ g) x (axis j)‖ ≤ a*16 by simpa only [Real.norm_eq_abs] using e).trans
      (by linarith only [hu])
  have d₁ (i : Fin 3) : ‖fderiv ℝ χ x (axis i)‖ ≤ 3*χ x := by
    change ‖directional (axis i) χ x‖ ≤ _
    rw [id,norm_mul,Real.norm_of_nonneg positive.le,mul_comm (3:ℝ)]
    exact mul_le_mul_of_nonneg_left (e₀ i) positive.le
  cases w with
  | nil =>
    change ‖χ x‖ ≤ 40*χ x
    rw [Real.norm_of_nonneg positive.le]
    linarith only [positive]
  | cons j v =>
    cases v with
    | nil => exact (d₁ j).trans (mul_le_mul_of_nonneg_right (by norm_num) positive.le)
    | cons i rest =>
      obtain rfl : rest = [] := List.length_eq_zero_iff.mp (by simp only [List.length_cons] at hw; omega)
      change ‖fderiv ℝ (directional (axis i) χ) x (axis j)‖ ≤ _
      rw [id i,fderiv_fun_mul (sch.differentiable (by simp) x)
        (((L i).contDiff.comp sg).differentiable (by simp) x),add_apply,smul_apply,smul_apply]
      apply (norm_add_le _ _).trans
      simp only [norm_smul,Real.norm_of_nonneg positive.le]
      have h₁ := mul_le_mul_of_nonneg_left (e₁ i j) positive.le
      have h₂ := mul_le_mul (e₀ i) (d₁ j) (norm_nonneg _) (by norm_num : (0:ℝ) ≤ 3)
      exact (add_le_add h₁ h₂).trans (show χ x*24+3*(3*χ x) ≤ 40*χ x by
        dsimp only [χ]; linarith only [positive])

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [CompleteSpace E]

private theorem weighted_words_up_to_two {a R M : ℝ} (ha : 0 ≤ a) (hu : a ≤ 3/2)
    (hr : 1 ≤ R) (hm : 0 ≤ M) {f : Space → E} (sf : ContDiff ℝ ∞ f)
    (raw : ∀ l : List (Fin 3), l.length ≤ 2 →
      let d := orderedDerivative (l.map axis) f
      let ν := densityMeasure fun x => conjugatingWeight a R x^2
      MemLp d 2 ν ∧ lpNorm d 2 ν ≤ M)
    (w : List (Fin 3)) (hw : w.length ≤ 2) :
    let d := orderedDerivative (w.map axis) (fun x => conjugatingWeight a R x • f x)
    MemLp d 2 (volume : Measure Space) ∧ lpNorm d 2 volume ≤ 160*M := by
  intro d
  let χ := conjugatingWeight a R
  let ν := densityMeasure fun x => χ x^2
  have sχ := conjugatingWeight_contDiff a R
  have χp (x : Space) : 0 ≤ χ x := (conjugatingWeight_pos a R x).le
  let part (p : List (Fin 3) × List (Fin 3)) :=
    fun x => orderedDerivative (p.1.map axis) χ x • orderedDerivative (p.2.map axis) f x
  have bound (p : List (Fin 3) × List (Fin 3)) (h : p ∈ derivativePartitions w) :
      MemLp (part p) 2 volume ∧ lpNorm (part p) 2 volume ≤ 40*M := by
    have split := derivativePartitions_length h
    let F := orderedDerivative (p.2.map axis) f
    have sF : Continuous F :=
      (contDiffOn_univ.mp (orderedDerivative_contDiffOn isOpen_univ (p.2.map axis) sf.contDiffOn)).continuous
    have scχ : Continuous (orderedDerivative (p.1.map axis) χ) :=
      (contDiffOn_univ.mp (orderedDerivative_contDiffOn isOpen_univ _ sχ.contDiffOn)).continuous
    have sc : Continuous (part p) := scχ.smul sF
    have cW : Continuous (fun x => χ x • F x) := sχ.continuous.smul sF
    have e := eLpNorm_density_sq sχ.continuous χp sF
    obtain ⟨mem,norm⟩ := raw p.2 (by omega)
    have wm : MemLp (fun x => χ x • F x) 2 volume := ⟨cW.aestronglyMeasurable,e.symm.trans_lt mem.2⟩
    have wn : lpNorm (fun x => χ x • F x) 2 volume ≤ M := by
      rw [← toReal_eLpNorm (p := 2) wm.1,← e,toReal_eLpNorm (p := 2) mem.1]
      exact norm
    have major (x : Space) : ‖part p x‖ ≤ 40*‖χ x • F x‖ := by
      simp only [part,norm_smul,Real.norm_of_nonneg (χp x)]
      exact (mul_le_mul_of_nonneg_right (relative_weight_two ha hu hr p.1 (by omega) x)
        (norm_nonneg (F x))).trans_eq (mul_assoc _ _ _)
    have dom := wm.norm.const_mul (40:ℝ)
    refine ⟨dom.mono' sc.aestronglyMeasurable (Eventually.of_forall major),?_⟩
    have size := lpNorm_mono_real dom major
    change lpNorm (part p) 2 volume ≤ lpNorm ((40:ℝ) • fun x => ‖χ x • F x‖) 2 volume at size
    rw [lpNorm_const_smul,coe_nnnorm,Real.norm_of_nonneg (by norm_num : (0:ℝ) ≤ 40),lpNorm_norm wm.1] at size
    exact size.trans (mul_le_mul_of_nonneg_left wn (by norm_num))
  have eq : d = ((derivativePartitions w).map part).sum := by
    funext x
    change orderedDerivative (w.map axis) (fun y => χ y • f y) x = _
    rw [orderedDerivative_smul_eq_partitionSum _ sχ sf x,derivativePartitions_map,List.map_map]
    generalize derivativePartitions w = ps
    induction ps with
    | nil => rfl
    | cons p ps ih => exact congrArg ((part p x)+·) ih
  have sumBound (ps : List (List (Fin 3) × List (Fin 3)))
      (bounds : ∀ p ∈ ps, MemLp (part p) 2 volume ∧ lpNorm (part p) 2 volume ≤ 40*M) :
      MemLp (ps.map part).sum 2 volume ∧ lpNorm (ps.map part).sum 2 volume ≤ (ps.length:ℝ)*(40*M) := by
    induction ps with
    | nil => simp
    | cons p ps ih =>
      obtain ⟨mp,np⟩ := bounds p List.mem_cons_self
      obtain ⟨ms,ns⟩ := ih (fun q hq => bounds q (List.mem_cons_of_mem _ hq))
      simp only [List.map_cons,List.sum_cons,List.length_cons,Nat.cast_add,Nat.cast_one,add_mul,one_mul]
      exact ⟨mp.add ms,(lpNorm_add_le mp (by norm_num)).trans ((add_le_add np ns).trans_eq (add_comm _ _))⟩
  rw [eq]
  obtain ⟨mem,size⟩ := sumBound _ bound
  refine ⟨mem,size.trans ?_⟩
  have card : ((derivativePartitions w).length:ℝ) ≤ 4 := by
    rw [derivativePartitions_card]
    exact_mod_cast (show 2^w.length ≤ 2^2 from Nat.pow_le_pow_right (by decide) hw)
  exact (mul_le_mul_of_nonneg_right card (by positivity : 0 ≤ 40*M)).trans_eq (by ring)

/-- A single constant for all smooth spatial fields and all admissible
weights, from the physical zeroth, first and second weighted spatial jets. -/
theorem exists_seed_weighted_sobolev_sup_two :
    ∃ C : ℝ, 0 < C ∧ ∀ {a R M : ℝ}, 0 ≤ a → a ≤ 3/2 → 1 ≤ R → 0 ≤ M →
    ∀ {f : Space → E}, ContDiff ℝ ∞ f →
    (∀ l : List (Fin 3), l.length ≤ 2 →
      let d := orderedDerivative (l.map axis) f
      let ν := densityMeasure fun x => conjugatingWeight a R x^2
      MemLp d 2 ν ∧ lpNorm d 2 ν ≤ M) →
    ∀ x, conjugatingWeight a R x*‖f x‖ ≤ C*M := by
  obtain ⟨C,cp,sup⟩ := exists_scalar_sup_bound_of_two_derivatives
  refine ⟨1920*C,by positivity,?_⟩
  intro a R M ha hu hr hm f sf raw x
  let g (y : Space) := conjugatingWeight a R y • f y
  let P := innerSL ℝ (g x)
  have sg : ContDiff ℝ ∞ g := (conjugatingWeight_contDiff a R).smul sf
  have hP : ‖P‖ ≤ ‖g x‖ := opNorm_le_bound _ (norm_nonneg _) (fun y =>
    norm_inner_le_norm (𝕜 := ℝ) (g x) y)
  have read (l : List (Fin 3)) (hl : l.length ≤ 2) :
      let d := orderedDerivative (l.map axis) (P ∘ g)
      MemLp d 2 volume ∧ lpNorm d 2 volume ≤ ‖g x‖*(160*M) := by
    obtain ⟨mem,size⟩ := weighted_words_up_to_two ha hu hr hm sf raw l hl
    have h := orderedDerivative_linearLp P sg (l.map axis) mem
    exact ⟨h.1,h.2.trans (mul_le_mul hP size lpNorm_nonneg (norm_nonneg _))⟩
  have zero := read [] (by simp)
  have first (i : Fin 3) := read [i] (by simp)
  have second (i : Fin 3) := read [i,i] (by simp)
  let k := ‖g x‖*(160*M)
  have est := sup (P ∘ g) (P.contDiff.comp sg) zero.1 (fun i => (first i).1) (fun i => (second i).1) x
  have hSum : (∑ i : Fin 3, (lpNorm (P ∘ g) 2 volume+2*lpNorm (partialDerivative (P ∘ g) i) 2 volume+
      lpNorm (partialDerivative (partialDerivative (P ∘ g) i) i) 2 volume)) ≤ 12*k := calc
    _ ≤ ∑ _i : Fin 3, (k+2*k+k) := Finset.sum_le_sum fun i _ =>
      add_le_add (add_le_add zero.2 (mul_le_mul_of_nonneg_left (first i).2 (by norm_num))) (second i).2
    _ = _ := by simp; ring
  have point : ‖g x‖ ≤ 1920*C*M := by
    by_cases hz : g x = 0
    · rw [hz,norm_zero]; positivity
    apply le_of_mul_le_mul_right _ (norm_pos_iff.mpr hz)
    calc
      ‖g x‖*‖g x‖ = ‖(P ∘ g) x‖ := by
        change ‖g x‖*‖g x‖ = ‖⟪g x,g x⟫_ℝ‖
        rw [real_inner_self_eq_norm_sq,Real.norm_of_nonneg (sq_nonneg _),pow_two]
      _ ≤ _ := est.trans (mul_le_mul_of_nonneg_left hSum cp.le)
      _ = _ := by dsimp only [k]; ring
  simpa only [g,norm_smul,Real.norm_of_nonneg (conjugatingWeight_pos a R x).le] using point

end ChaplyginBlowup.Seed
