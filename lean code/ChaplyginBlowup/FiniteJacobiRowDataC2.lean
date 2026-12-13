import ChaplyginBlowup.JacobiBesselValueFiniteRegularity
import ChaplyginBlowup.FiniteClampedMaterialCoefficient
import ChaplyginBlowup.JacobiRegularVelocityFromBackground

/-! The actual static rows and their material derivatives provide the
bounded multipliers used in the weak two-source decomposition. -/

noncomputable section

open Set Filter Finset MeasureTheory ContinuousLinearMap
open scoped ContDiff ENNReal Topology

namespace ChaplyginBlowup.Acoustic

open TimeSobolev Sobolev
local notation "μ" => (volume : Measure Space)

set_option maxHeartbeats 14000000 in
theorem finiteJacobiRowData_of_spatialCapsC2 {T a R : ℝ} (hT : 0 < T)
    (hR : 0 < R) (v : SpaceTime → Space)
    (hv : ContDiffOn ℝ 2 v (Icc 0 T ×ˢ (univ : Set Space))) :
    let I := Icc (0:ℝ) T
    let τ := (timeMeasure T).prod μ
    let v' := v ∘ clampTime hT.le
    let V (t : ℝ) (i : Fin 3) (x : Space) := (v' (t,x) i : ℂ)
    let raw (i : Fin 3) (j : Bool × Fin 3) := jacobiBesselValueCoefficient a R v i j
    let f (i : Fin 3) (j : Bool × Fin 3) := jacobiBesselValueCoefficient a R v' i j
    let C (i : Fin 3) (j : Bool × Fin 3) (t : ℝ) (x : Space) := (f i j (t,x):ℂ)
    let dC (i : Fin 3) (j : Bool × Fin 3) (t : ℝ) (x : Space) :=
      Complex.ofReal (directional (1,0) (f i j) (t,x))
    let DC (i : Fin 3) (j : Bool × Fin 3) (t : ℝ) (x : Space) :=
      dC i j t x+∑ k : Fin 3, partialCoeff (axis k) (C i j t) x*V t k x
    let D (i : Fin 3) (j : Bool × Fin 3) (t : ℝ) : Space → ℂ :=
      if t ∈ Ioo 0 T then fun x =>
        Complex.ofReal (directional (1,0) (raw i j) (t,x))+
        ∑ k : Fin 3, partialCoeff (axis k) (fun y => (raw i j (t,y) : ℂ)) x*(v (t,x) k : ℂ)
      else 0
    (∀ t i, MemLp (V t i) ⊤ μ) →
    ∀ (sV : Fin 3 → ℝ), (∀ t i x, ‖V t i x‖ ≤ sV i) →
    (∀ t i j, ContDiff ℝ ∞ (C i j t)) →
    (∀ i j, AEStronglyMeasurable (Function.uncurry (C i j)) τ) →
    ∀ (s : Fin 3 → (Bool × Fin 3) → List Space → ℝ)
      (sD : Fin 3 → (Bool × Fin 3) → ℝ),
    (∀ t i j l, l.length ≤ 1 → ∀ x, ‖orderedDerivative l (C i j t) x‖ ≤ s i j l) →
    (∀ t i j, MemLp (D i j t) ⊤ μ) → (∀ t i j x, ‖D i j t x‖ ≤ sD i j) →
    (∀ i j, AEStronglyMeasurable (Function.uncurry (D i j)) τ) →
    let A (i : Fin 3) (j : Bool × Fin 3) (z : SpaceTime) :=
      f i j z • ContinuousLinearMap.id ℝ ℂ
    (∀ i j t, MemLp (C i j t) ⊤ μ ∧
      (∀ k, MemLp (partialCoeff (axis k) (C i j t)) ⊤ μ) ∧
      MemLp (dC i j t) ⊤ μ ∧ MemLp (DC i j t) ⊤ μ) ∧
    (∀ i j, MemLp (Function.uncurry (C i j)) ⊤ τ ∧ MemLp (Function.uncurry (DC i j)) ⊤ τ) ∧
    (∀ i j, ∀ᵐ t ∂timeMeasure T, DC i j t = D i j t) ∧
    ∃ (B : Fin 3 → (Bool × Fin 3) → ℕ → ℝ) (A₀ A₁ : ℝ),
      (∀ i j t k, k ≤ 1 → ∀ x, ‖iteratedFDeriv ℝ k (C i j t) x‖ ≤ B i j k) ∧
      0 ≤ A₀ ∧ 0 ≤ A₁ ∧
      (∀ i j z, z ∈ I ×ˢ (univ : Set Space) → ‖A i j z‖ ≤ A₀) ∧
      (∀ i j z, z ∈ Ioo 0 T ×ˢ (univ : Set Space) → ‖directional (1,0) (A i j) z‖ ≤ A₁) := by
  intro I τ v' V raw f C dC DC D hV sV hVcap hCs hCm s sD hCcap hD hDcap hDm A
  have hRaw (i : Fin 3) (j : Bool × Fin 3) : f i j = raw i j ∘ clampTime hT.le :=
    jacobiBesselValueCoefficient_clampTime hT.le a R v i j
  let bound (i : Fin 3) (j : Bool × Fin 3) := sD i j+∑ k : Fin 3, s i j [axis k]*sV k
  have each (i : Fin 3) (j : Bool × Fin 3) :
      (∀ t, MemLp (C i j t) ⊤ μ ∧
        (∀ k, MemLp (partialCoeff (axis k) (C i j t)) ⊤ μ) ∧
        MemLp (dC i j t) ⊤ μ ∧ MemLp (DC i j t) ⊤ μ) ∧
      MemLp (Function.uncurry (C i j)) ⊤ τ ∧ MemLp (Function.uncurry (DC i j)) ⊤ τ ∧
      (∀ t ∈ Ioo 0 T, DC i j t = D i j t) ∧
      ∀ t ∈ Ioo 0 T, ∀ x, ‖dC i j t x‖ ≤ bound i j := by
    have hCs' : ∀ t, ContDiff ℝ ∞ (fun x : Space => (raw i j (clampTime hT.le (t,x)):ℂ)) := by
      simpa only [C,hRaw,Function.comp_apply] using (fun t => hCs t i j)
    have hCap' : ∀ t l, l.length ≤ 1 → ∀ x,
        ‖orderedDerivative l (fun x : Space => (raw i j (clampTime hT.le (t,x)):ℂ)) x‖ ≤ s i j l := by
      simpa only [C,hRaw,Function.comp_apply] using (fun t => hCcap t i j)
    have hCm' : AEStronglyMeasurable (Function.uncurry
        (fun t (x : Space) => (raw i j (clampTime hT.le (t,x)):ℂ))) τ := by
      simpa only [C,hRaw,Function.comp_apply] using hCm i j
    have h := finite_clampedMaterialCoefficient_bounds hT (raw i j) v hCs' (s i j) hCap' hCm'
      hV sV hVcap (fun t => hD t i j) (sD i j) (fun t x => hDcap t i j x) (hDm i j)
    dsimp only [C,dC,DC]
    rw [hRaw i j]
    refine ⟨h.1,h.2.1,h.2.2.1,?_,h.2.2.2.2⟩
    intro t ht
    exact funext fun x => (h.2.2.2.1 t ht x).trans (by dsimp only [D]; rw [if_pos ht])
  let sumAbs (q : Fin 3 → (Bool × Fin 3) → ℝ) := ∑ i : Fin 3, ∑ j : Bool × Fin 3, |q i j|
  have hSum (q : Fin 3 → (Bool × Fin 3) → ℝ) (i : Fin 3) (j : Bool × Fin 3) :
      q i j ≤ sumAbs q := (le_abs_self _).trans
    ((single_le_sum (f := fun k => |q i k|) (fun k _ => abs_nonneg _) (mem_univ j)).trans
      (single_le_sum (f := fun i => ∑ k : Bool × Fin 3, |q i k|)
        (fun i _ => sum_nonneg fun k _ => abs_nonneg _) (mem_univ i)))
  have hSum₀ (q : Fin 3 → (Bool × Fin 3) → ℝ) : 0 ≤ sumAbs q :=
    sum_nonneg fun i _ => sum_nonneg fun j _ => abs_nonneg _
  let B (i : Fin 3) (j : Bool × Fin 3) (k : ℕ) :=
    ∑ w : Fin k → Fin 3,s i j ((List.ofFn w).map axis)
  refine ⟨fun i j => (each i j).1,fun i j => ⟨(each i j).2.1,(each i j).2.2.1⟩,
    fun i j => (ae_timeInterior T).mono (fun t ht => (each i j).2.2.2.1 t ht),B,
    sumAbs (fun i j => s i j []),sumAbs bound,?_,hSum₀ _,hSum₀ _,?_,?_⟩
  · intro i j t k hk x
    exact (norm_iteratedFDeriv_le_sum_coordinateWord k (hCs t i j) x).trans
      (sum_le_sum fun w _ => hCcap t i j ((List.ofFn w).map axis)
        (by simpa only [List.length_map,List.length_ofFn] using hk) x)
  · intro i j z _
    have h := hCcap z.1 i j [] (by simp) z.2
    calc
      ‖A i j z‖ = ‖(f i j z:ℂ)‖ := by simp only [A,norm_smul,norm_id,mul_one,Complex.norm_real]
      _ ≤ _ := h.trans (hSum (fun i j => s i j []) i j)
  · intro i j z hz
    let O := Ioo (0:ℝ) T ×ˢ (univ : Set Space)
    have hO : IsOpen O := isOpen_Ioo.prod isOpen_univ
    have hDiff := ((jacobiBesselValueCoefficient_contDiffOn_one (uniqueDiffOn_Icc hT)
      hv a hR i j).mono (prod_mono Ioo_subset_Icc_self Subset.rfl)).contDiffAt (hO.mem_nhds hz)
    have hn : ∀ᶠ y in 𝓝 z, y ∈ O := hO.mem_nhds hz
    have he : raw i j =ᶠ[𝓝 z] f i j := hn.mono fun y hy => by
      rw [hRaw i j,Function.comp_apply,clampTime_eq_of_mem hT.le (Ioo_subset_Icc_self hy.1)]
    have hF : DifferentiableAt ℝ (f i j) z := (hDiff.differentiableAt one_ne_zero).congr_of_eventuallyEq he.symm
    let L := ContinuousLinearMap.toSpanSingleton ℝ (ContinuousLinearMap.id ℝ ℂ)
    change ‖directional (1,0) (L ∘ f i j) z‖ ≤ _
    rw [directional_map L _ hF]
    change ‖directional (1,0) (f i j) z • ContinuousLinearMap.id ℝ ℂ‖ ≤ _
    rw [norm_smul,norm_id,mul_one]
    have h := (each i j).2.2.2.2 z.1 hz.1 z.2
    simpa only [dC,Complex.norm_real] using h.trans (hSum bound i j)

end ChaplyginBlowup.Acoustic
