import ChaplyginBlowup.TimeL2LocalCoefficientProduct
import ChaplyginBlowup.FiniteLeibnizTameBounds
import ChaplyginBlowup.FiniteSobolevWordNorm
import Mathlib.Algebra.Order.BigOperators.GroupWithZero.List

/-! A shifted coefficient in the Bessel commutator acts on actual
time-L² spatial jets. Only the top two coefficient words need the
spatial L² product estimate. -/

noncomputable section

open Set Filter MeasureTheory ContinuousLinearMap
open scoped ContDiff ENNReal

namespace ChaplyginBlowup.Acoustic

open Sobolev TimeSobolev

local notation "μ" => (volume : Measure Space)
local notation "τ" => timeMeasure
local notation "L²c" => HilbertSpatialL2 ℂ

set_option maxHeartbeats 16000000 in
theorem exists_finite_complexShiftedCoefficient_timeJets_bound :
    ∃ C : ℝ, 0 < C ∧
    ∀ {T : ℝ} {b m n mA : ℕ} (hm : 4 ≤ m) (hb : 5 ≤ b) (hbn : b ≤ n)
      (hmn : m ≤ n) (hnA : n ≤ mA) (S : List (Fin 3)),
    m+S.length ≤ n+2 → m+S.length ≤ mA →
    ∀ (a : ℝ → Space → ℂ)
      (A : ℝ → List Space → L²c) (U : List Space → TimeL2 T L²c),
    (∀ᵐ t ∂τ T, ContDiff ℝ ∞ (a t)) →
    (∀ l, AEStronglyMeasurable (fun z : SpaceTime => orderedDerivative l (a z.1) z.2) ((τ T).prod μ)) →
    (∀ l : List Space, l.length ≤ m-2 →
      MemLp (fun z : SpaceTime => orderedDerivative (l++S.map axis) (a z.1) z.2) ⊤ ((τ T).prod μ)) →
    HasTimeL2SpatialWeakDerivativesTo n U →
    ∀ {A₀ A₁ : ℝ}, 0 < A₀ → 0 ≤ A₁ →
    (∀ᵐ t ∂τ T,
      (∀ l : List Space, l.length ≤ mA → (A t l : Space → ℂ) =ᵐ[μ] orderedDerivative l (a t)) ∧
      HasSpatialWeakDerivativesTo mA (A t) ∧
      (∀ k ≤ b, spatialWordMaximum (A t) k ≤ A₀) ∧
      (∀ k ≤ mA, spatialWordMaximum (A t) k ≤ A₁)) →
    ∃ V : List Space → TimeL2 T L²c,
      HasTimeL2SpatialWeakDerivativesTo m V ∧
      (∀ᵐ t ∂τ T, ∀ᵐ x ∂μ, V [] t x = orderedDerivative (S.map axis) (a t) x*U [] t x) ∧
      ∀ I : List (Fin 3), I.length ≤ m →
        ‖V (I.map axis)‖ ≤ (2:ℝ)^I.length*C*
          (A₁*‖timeSpatialWordControl U b‖+A₀*‖timeSpatialWordControl U n‖) := by
  obtain ⟨C,hC,hTame⟩ := exists_finiteLeibniz_timeL2_tame_bound (K := ℂ) (L := ℂ) (E := ℂ)
  let L := ContinuousLinearMap.mul ℝ ℂ
  refine ⟨C*(‖L‖+1),by positivity,?_⟩
  intro T b m n mA hm hb hbn hmn hnA S hLen hLA a A U hSmooth hMeas hLow hU A₀ A₁ hA₀ hA₁ hA
  let g (t : ℝ) (l : List Space) := orderedDerivative l (a t)
  let K (l : List Space) (z : SpaceTime) := L (g z.1 (l++S.map axis) z.2)
  have hKMeas (l : List Space) : AEStronglyMeasurable (K l) ((τ T).prod μ) :=
    L.continuous.comp_aestronglyMeasurable (hMeas (l++S.map axis))
  have hGs : ∀ᵐ t ∂τ T, ∀ l, ContDiff ℝ ∞ (g t l) := hSmooth.mono fun t ht l =>
    contDiffOn_univ.mp (orderedDerivative_contDiffOn isOpen_univ l ht.contDiffOn)
  have hKs (l : List Space) : ∀ᵐ t ∂τ T, ContDiff ℝ ∞ (fun x => K l (t,x)) :=
    hGs.mono fun _ ht => L.contDiff.comp (ht _)
  have hKd (l : List Space) (e : Space) :
      ∀ᵐ t ∂τ T, ∀ x, K (e::l) (t,x) = fderiv ℝ (fun y => K l (t,y)) x e := by
    filter_upwards [hGs] with t ht
    intro x
    have hd := L.hasFDerivAt.comp x (((ht (l++S.map axis)).differentiable (by simp) x).hasFDerivAt)
    change L (g t (e::(l++S.map axis)) x) =
      fderiv ℝ (L ∘ g t (l++S.map axis)) x e
    rw [hd.fderiv,ContinuousLinearMap.comp_apply]
    rfl
  have hKb (l : List Space) (hl : l.length ≤ m-2) : MemLp (K l) ⊤ ((τ T).prod μ) :=
    L.comp_memLp' (hLow l hl)
  have hK₂ (l : List Space) (_ : m-2 < l.length) (hl : l.length ≤ m) :
      ∃ M : ℝ, 0 ≤ M ∧ ∀ᵐ t ∂τ T, MemLp (fun x => K l (t,x)) 2 μ ∧
        lpNorm (fun x => K l (t,x)) 2 μ ≤ M := by
    let w := l++S.map axis
    let d := (w.map (fun e => 3*‖e‖)).prod
    have hw : w.length ≤ mA := by simp only [w,List.length_append,List.length_map]; omega
    have hd : 0 ≤ d := by
      apply List.prod_nonneg
      intro y hy
      obtain ⟨e,_,rfl⟩ := List.mem_map.mp hy
      positivity
    refine ⟨‖L‖*(d*A₁),by positivity,?_⟩
    filter_upwards [hA] with t ht
    obtain ⟨hMem,hNorm⟩ := finiteSpatialWeakWord_memLp_of_rep (a := g t w) (A t) ht.2.1 w hw (ht.1 w hw)
    change MemLp (L ∘ g t w) 2 μ ∧ lpNorm (L ∘ g t w) 2 μ ≤ ‖L‖*(d*A₁)
    have hProd := L.comp_memLp' hMem
    let u : L²c := hMem.toLp (g t w)
    let v := L.compLp u
    have hu : (u : Space → ℂ) =ᵐ[μ] g t w := hMem.coeFn_toLp
    have hv : (v : Space → (ℂ →L[ℝ] ℂ)) =ᵐ[μ] L ∘ g t w :=
      (L.coeFn_compLp' u).trans (hu.mono fun x hx => congrArg L hx)
    have huNorm : ‖u‖ = lpNorm (g t w) 2 μ := by
      rw [Lp.norm_def,eLpNorm_congr_ae hu,toReal_eLpNorm hMem.1]
    have hvNorm : ‖v‖ = lpNorm (L ∘ g t w) 2 μ := by
      rw [Lp.norm_def,eLpNorm_congr_ae hv,toReal_eLpNorm hProd.1]
    refine ⟨hProd,?_⟩
    rw [← hvNorm]
    exact (L.norm_compLp_le u).trans (mul_le_mul_of_nonneg_left
      ((huNorm.trans_le hNorm).trans (mul_le_mul_of_nonneg_left (ht.2.2.2 w.length hw) hd)) (norm_nonneg _))
  obtain ⟨V,hV,hRep⟩ := exists_timeL2_spatialJets_of_localCoefficient_readout hm
    K hKMeas hKs hKd hKb hK₂ U (hU.mono hmn)
  refine ⟨V,hV,?_,?_⟩
  · have hMul (x y : ℂ) : L x y = x*y := rfl
    simpa only [K,g,derivativePartitions,List.map_cons,List.map_nil,List.sum_cons,List.sum_nil,
      List.nil_append,add_zero,hMul] using hRep [] (Nat.zero_le m)
  · intro I hI
    have hi : (I.map axis).length ≤ m := by simpa only [List.length_map] using hI
    have hExact : ∀ᵐ t ∂τ T, ∀ᵐ x ∂μ, V (I.map axis) t x =
        ((derivativePartitions I).map (fun p =>
          L (g t ((p.1++S).map axis) x) (U (p.2.map axis) t x))).sum := by
      simpa only [derivativePartitions_map,List.map_map,Function.comp_def,K,List.map_append] using
        hRep (I.map axis) hi
    have hDerivative (t : ℝ) (l : List Space) (i : Fin 3) (x : Space) :
        fderiv ℝ (g t l) x (axis i) = g t (axis i::l) x := rfl
    have hBound := hTame g A U (V (I.map axis)) L I S hb hbn hnA (hI.trans hmn)
      (by omega) (by omega) hGs (Eventually.of_forall hDerivative)
      (hA.mono fun _ ht => ht.1) (hA.mono fun _ ht => ht.2.1) hU hExact hA₀ hA₁
      (hA.mono fun _ ht => ht.2.2.1) (hA.mono fun _ ht => ht.2.2.2)
    exact hBound.trans (mul_le_mul_of_nonneg_right
      (mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left (le_add_of_nonneg_right zero_le_one) hC.le)
        (by positivity)) (by positivity))

end ChaplyginBlowup.Acoustic
