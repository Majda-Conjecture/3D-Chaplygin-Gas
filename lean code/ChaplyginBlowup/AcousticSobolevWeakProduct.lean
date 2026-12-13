import ChaplyginBlowup.AcousticBesselWeakCommutator
import Mathlib.Analysis.Calculus.ContDiff.Bounds

/-! Integer Sobolev regularity and multiplication of actual weak fields.
The argument uses the same physical elliptic inverse as the gain in the
acoustic equations and covers advection from L² to H⁻¹. -/

noncomputable section

open Filter MeasureTheory TemperedDistribution ContinuousLinearMap LineDeriv
open scoped SchwartzMap LineDeriv Laplacian ENNReal ContDiff

namespace ChaplyginBlowup.Sobolev

local notation "Dist" => 𝓢'(Space,ℂ)

theorem memSobolev_succ_of_coordinate_derivatives {s : ℝ} {u : Dist}
    (hu : MemSobolev s 2 u) (hD : ∀ i : Fin 3, MemSobolev s 2 (∂_{axis i} u)) :
    MemSobolev (s+1) 2 u := by
  have h₁ := (physicalBesselDist_memSobolev hu).mono (show s+1 ≤ s+2 by linarith)
  have h₂ := physicalBesselDist_divergence_memSobolev hD
  rw [← laplacianDist_axes] at h₂
  have h := h₁.sub h₂
  rw [← map_sub,physicalBesselDist_elliptic] at h
  exact h

def spatialCoefficientJet : List (Fin 3) → (Space → ℂ) → (Space → ℂ)
  | [], a => a
  | j::I, a => spatialCoefficientJet I (partialCoeff (axis j) a)

def boundedSobolevCoefficient (n : ℕ) (a : Space → ℂ) : Prop :=
  ∀ I : List (Fin 3), I.length ≤ n →
    (spatialCoefficientJet I a).HasTemperateGrowth ∧ MemLp (spatialCoefficientJet I a) ⊤ volume

/-- The smooth physical coefficients with globally bounded derivatives
give the multipliers in the weak Sobolev product formula. -/
theorem boundedSobolevCoefficient_of_uniform_derivatives
    {a : Space → ℂ} (ha : ContDiff ℝ ∞ a)
    (hA : ∀ j : ℕ, ∃ M : ℝ, ∀ x, ‖iteratedFDeriv ℝ j a x‖ ≤ M)
    (n : ℕ) : boundedSobolevCoefficient n a := by
  have hJet (I : List (Fin 3)) {f : Space → ℂ} (hf : ContDiff ℝ ∞ f)
      (hF : ∀ j : ℕ, ∃ M : ℝ, ∀ x, ‖iteratedFDeriv ℝ j f x‖ ≤ M) :
      let g := spatialCoefficientJet I f
      ContDiff ℝ ∞ g ∧ ∀ j : ℕ, ∃ M : ℝ, ∀ x, ‖iteratedFDeriv ℝ j g x‖ ≤ M := by
    induction I generalizing f with
    | nil => exact ⟨hf,hF⟩
    | cons i I ih =>
      have hDf : ContDiff ℝ ∞ (fderiv ℝ f) := hf.fderiv_right (m := ∞) (by simp)
      apply ih (hDf.clm_apply contDiff_const)
      intro j
      obtain ⟨M,hM⟩ := hF (j+1)
      refine ⟨‖axis i‖*M,fun x => ?_⟩
      have h := norm_iteratedFDeriv_clm_apply_const (c := axis i) (n := j)
        (hDf.contDiffAt (x := x)) (ENat.natCast_le_of_coe_top_le_withTop le_rfl j)
      rw [norm_iteratedFDeriv_fderiv] at h
      exact h.trans (mul_le_mul_of_nonneg_left (hM x) (norm_nonneg _))
  intro I _
  obtain ⟨hC,hBound⟩ := hJet I ha hA
  refine ⟨⟨hC,fun j => ?_⟩,?_⟩
  · obtain ⟨M,hM⟩ := hBound j
    exact ⟨0,M,fun x => by simpa only [pow_zero,mul_one] using hM x⟩
  · obtain ⟨M,hM⟩ := hBound 0
    exact memLp_top_of_bound hC.continuous.aestronglyMeasurable M
      (Eventually.of_forall fun x => by simpa only [norm_iteratedFDeriv_zero] using hM x)

private theorem memSobolev_zero_smulDist {a : Space → ℂ} (ha : a.HasTemperateGrowth)
    (hBound : MemLp a ⊤ (volume : Measure Space)) {u : Dist} (hu : MemSobolev 0 2 u) :
    MemSobolev 0 2 (smulLeftCLM ℂ a u) := by
  obtain ⟨f,hf⟩ := memSobolev_zero_iff.mp hu
  rw [hf]
  exact memSobolev_zero_iff.mpr ⟨hBound.toLp a • f,
    (Lp.toTemperedDistribution_smul_eq ha hBound f).symm⟩

theorem memSobolev_smulDist (n : ℕ) {a : Space → ℂ} {u : Dist}
    (ha : boundedSobolevCoefficient n a) (hu : MemSobolev (n:ℝ) 2 u) :
    MemSobolev (n:ℝ) 2 (smulLeftCLM ℂ a u) := by
  induction n generalizing a u with
  | zero =>
    have h₀ : a.HasTemperateGrowth ∧ MemLp a ⊤ (volume : Measure Space) := ha [] (by simp)
    simpa only [Nat.cast_zero] using
      memSobolev_zero_smulDist h₀.1 h₀.2 (by simpa only [Nat.cast_zero] using hu)
  | succ n ih =>
    have hA : boundedSobolevCoefficient n a := fun I hI => ha I (hI.trans (Nat.le_succ _))
    have hu₀ : MemSobolev (n:ℝ) 2 u := hu.mono (by exact_mod_cast Nat.le_succ n)
    rw [Nat.cast_succ]
    apply memSobolev_succ_of_coordinate_derivatives (ih hA hu₀)
    intro i
    have hB : boundedSobolevCoefficient n (partialCoeff (axis i) a) :=
      fun I hI => ha (i::I) (by simpa only [List.length_cons] using Nat.succ_le_succ hI)
    have ha₀ : a.HasTemperateGrowth := (ha [] (by simp)).1
    have hb₀ : (partialCoeff (axis i) a).HasTemperateGrowth := (hB [] (by simp)).1
    have hd : MemSobolev (n:ℝ) 2 (∂_{axis i} u) := by
      simpa only [Nat.cast_succ,add_sub_cancel_right] using hu.lineDerivOp (m := axis i)
    rw [lineDeriv_smulDist (axis i) ha₀ hb₀]
    exact (ih hA hd).add (ih hB hu₀)

theorem memSobolev_finset_sum {ι : Type*} {s : ℝ} {u : ι → Dist} (I : Finset ι)
    (h : ∀ i ∈ I, MemSobolev s 2 (u i)) :
    MemSobolev s 2 (∑ i ∈ I,u i) := by
  classical
  induction I using Finset.induction_on with
  | empty => simp
  | insert i I hi ih =>
    rw [Finset.sum_insert hi]
    exact (h i (Finset.mem_insert_self _ _)).add (ih (fun j hj => h j (Finset.mem_insert_of_mem hj)))

/-- A true advection derivative loses one order, including when its
input is only L². The derivatives on the products are distributional. -/
theorem memSobolev_advectionDist (n : ℕ) {v : Fin 3 → Space → ℂ} {u : Dist}
    (hv : ∀ i, boundedSobolevCoefficient (n+1) (v i))
    (hu : MemSobolev (n:ℝ) 2 u) :
    MemSobolev ((n:ℝ)-1) 2 (advectionDist v u) := by
  rw [advectionDist_apply]
  apply memSobolev_finset_sum
  intro i _
  have ha : boundedSobolevCoefficient n (v i) := fun I hI => hv i I (hI.trans (Nat.le_succ _))
  have hb : boundedSobolevCoefficient n (partialCoeff (axis i) (v i)) :=
    fun I hI => hv i (i::I) (by simpa only [List.length_cons] using Nat.succ_le_succ hI)
  have hd := lineDeriv_smulDist (axis i) (ha [] (by simp)).1 (hb [] (by simp)).1 u
  have he : smulLeftCLM ℂ (v i) (∂_{axis i} u) =
      ∂_{axis i} (smulLeftCLM ℂ (v i) u)-smulLeftCLM ℂ (partialCoeff (axis i) (v i)) u :=
    eq_sub_iff_add_eq.mpr hd.symm
  rw [he]
  exact ((memSobolev_smulDist n ha hu).lineDerivOp).sub
    ((memSobolev_smulDist n hb hu).mono (by linarith))

theorem memSobolev_advectionDist_of_succ (n : ℕ) {v : Fin 3 → Space → ℂ} {u : Dist}
    (hv : ∀ i, boundedSobolevCoefficient n (v i))
    (hu : MemSobolev ((n:ℝ)+1) 2 u) :
    MemSobolev (n:ℝ) 2 (advectionDist v u) := by
  rw [advectionDist_apply]
  apply memSobolev_finset_sum
  intro i _
  exact memSobolev_smulDist n (hv i)
    (by simpa only [add_sub_cancel_right] using hu.lineDerivOp (m := axis i))

/-- The commutator is one order smoother than its weak advection terms.
This formulation also covers the divergence of a mere L² vector field. -/
theorem memSobolev_advection_physicalBesselDist_commutator (n : ℕ)
    {v : Fin 3 → Space → ℂ} {u : Dist}
    (hv : ∀ j, boundedSobolevCoefficient (n+2) (v j))
    (hu : MemSobolev ((n:ℝ)+1) 2 (physicalBesselDist u)) :
    MemSobolev ((n:ℝ)+1) 2
      (advectionDist v (physicalBesselDist u)-physicalBesselDist (advectionDist v u)) := by
  have hd (i j : Fin 3) : boundedSobolevCoefficient (n+1) (partialCoeff (axis i) (v j)) :=
    fun I hI => hv j (i::I) (by simpa only [List.length_cons] using Nat.succ_le_succ hI)
  have hdd (i j : Fin 3) :
      boundedSobolevCoefficient n (partialCoeff (axis i) (partialCoeff (axis i) (v j))) :=
    fun I hI => hd i j (i::I) (by simpa only [List.length_cons] using Nat.succ_le_succ hI)
  rw [advection_physicalBesselDist_commutator (v := v) (fun i => (hv i [] (by simp)).1)
    (fun i j => (hd i j [] (by simp)).1) (fun i j => (hdd i j [] (by simp)).1) u]
  apply MemSobolev.neg
  rw [show (n:ℝ)+1 = ((n:ℝ)-1)+2 by ring]
  apply physicalBesselDist_memSobolev
  apply memSobolev_finset_sum
  intro i _
  have h₁ : MemSobolev (n:ℝ) 2 (∂_{axis i} (physicalBesselDist u)) := by
    simpa only [add_sub_cancel_right] using hu.lineDerivOp (m := axis i)
  exact ((memSobolev_advectionDist n (hd i) h₁).smul 2).add
    ((memSobolev_advectionDist_of_succ n (hdd i) hu).mono (by linarith))

theorem memSobolev_material_gradient_bessel_remainder (n : ℕ)
    {v : Fin 3 → Space → ℂ} {z : Dist} (hz : MemSobolev (n:ℝ) 2 z)
    (hv : ∀ j, boundedSobolevCoefficient (n+3) (v j)) (i : Fin 3) :
    MemSobolev ((n:ℝ)+1) 2
      (-advectionDist (fun j => partialCoeff (axis i) (v j)) (physicalBesselDist z)+
        ∂_{axis i} (advectionDist v (physicalBesselDist z)-physicalBesselDist (advectionDist v z))) := by
  have hB := physicalBesselDist_memSobolev hz
  have hA := memSobolev_advectionDist_of_succ (n+1)
    (v := fun j => partialCoeff (axis i) (v j))
    (fun j I hI => hv j (i::I) (by simp only [List.length_cons]; omega))
    (by simpa only [Nat.cast_succ,add_assoc,one_add_one_eq_two] using hB)
  have hC := memSobolev_advection_physicalBesselDist_commutator (n+1) hv
    (by simpa only [Nat.cast_succ,add_assoc,one_add_one_eq_two] using hB)
  have he : ((↑(n+1):ℝ)+1)-1 = (n:ℝ)+1 := by simp
  have hd := hC.lineDerivOp (m := axis i)
  rw [he] at hd
  exact (by simpa only [Nat.cast_succ] using hA.neg : MemSobolev ((n:ℝ)+1) 2 _).add hd

end ChaplyginBlowup.Sobolev
