import ChaplyginBlowup.AcousticTemperedBessel

/-! Weak spatial commutators in the material-derivative gain of Section 3.
The differentiations are taken on the physical tempered distributions. -/

noncomputable section

open ContinuousLinearMap FourierTransform TemperedDistribution LineDeriv
open scoped SchwartzMap LineDeriv Laplacian

namespace ChaplyginBlowup.Sobolev

local notation "Dist" => 𝓢'(Space,ℂ)

def partialCoeff (d : Space) (a : Space → ℂ) (x : Space) : ℂ :=
  fderiv ℝ a x d

theorem lineDeriv_smulDist (d : Space) {a : Space → ℂ}
    (ha : a.HasTemperateGrowth) (hda : (partialCoeff d a).HasTemperateGrowth) (u : Dist) :
    ∂_{d} (smulLeftCLM ℂ a u) =
      smulLeftCLM ℂ a (∂_{d} u)+smulLeftCLM ℂ (partialCoeff d a) u := by
  have hTest (φ : 𝓢(Space,ℂ)) :
      ∂_{d} (SchwartzMap.smulLeftCLM ℂ a φ) =
        SchwartzMap.smulLeftCLM ℂ a (∂_{d} φ)+SchwartzMap.smulLeftCLM ℂ (partialCoeff d a) φ := by
    ext x
    have he : ((SchwartzMap.smulLeftCLM ℂ a φ : 𝓢(Space,ℂ)) : Space → ℂ) =
        fun y => a y*φ y := by
      funext y
      simp [SchwartzMap.smulLeftCLM_apply_apply ha]
    simp only [SchwartzMap.lineDerivOp_apply_eq_fderiv,SchwartzMap.add_apply,
      SchwartzMap.smulLeftCLM_apply_apply ha,SchwartzMap.smulLeftCLM_apply_apply hda,
      smul_eq_mul,partialCoeff,he]
    rw [fderiv_fun_mul (ha.1.differentiable (by simp) x) (φ.hasFDerivAt x).differentiableAt]
    simp only [add_apply,smul_apply,smul_eq_mul,mul_comm (φ x)]
  ext1 φ
  simp only [lineDerivOp_apply_apply,smulLeftCLM_apply_apply,add_apply,map_neg,hTest,map_add]
  abel

private theorem multiplier_lineDeriv_comm {a : Space → ℂ} (ha : a.HasTemperateGrowth)
    (d : Space) (u : Dist) :
    fourierMultiplierCLM ℂ a (∂_{d} u) = ∂_{d} (fourierMultiplierCLM ℂ a u) := by
  have hd : (fun x : Space => (inner ℝ x d : ℂ)).HasTemperateGrowth := by fun_prop
  rw [lineDeriv_eq_fourierMultiplierCLM d u, map_smul,
    lineDeriv_eq_fourierMultiplierCLM d (fourierMultiplierCLM ℂ a u),
    fourierMultiplierCLM_fourierMultiplierCLM_apply hd ha,
    fourierMultiplierCLM_fourierMultiplierCLM_apply ha hd,
    mul_comm (fun x : Space => (inner ℝ x d : ℂ)) a]

theorem physicalBesselDist_lineDeriv_comm (d : Space) (u : Dist) :
    physicalBesselDist (∂_{d} u) = ∂_{d} (physicalBesselDist u) :=
  multiplier_lineDeriv_comm physicalInverseSymbol_temperate d u

theorem tempered_lineDeriv_comm (d e : Space) (u : Dist) :
    ∂_{d} (∂_{e} u) = ∂_{e} (∂_{d} u) := by
  have he : (fun x : Space => (inner ℝ x e : ℂ)).HasTemperateGrowth := by fun_prop
  rw [lineDeriv_eq_fourierMultiplierCLM e u, lineDerivOp_smul,
    ← multiplier_lineDeriv_comm he d u,
    ← lineDeriv_eq_fourierMultiplierCLM e (∂_{d} u)]

def advectionDist (v : Fin 3 → Space → ℂ) : Dist →L[ℂ] Dist :=
  ∑ i, (smulLeftCLM ℂ (v i)).comp (lineDerivOpCLM ℂ Dist (axis i))

theorem advectionDist_apply (v : Fin 3 → Space → ℂ) (u : Dist) :
    advectionDist v u = ∑ i, smulLeftCLM ℂ (v i) (∂_{axis i} u) := by
  simp only [advectionDist,sum_apply,comp_apply,lineDerivOpCLM_apply]

theorem lineDeriv_advectionDist {v : Fin 3 → Space → ℂ} (d : Space)
    (hv : ∀ i, (v i).HasTemperateGrowth)
    (hd : ∀ i, (partialCoeff d (v i)).HasTemperateGrowth) (u : Dist) :
    ∂_{d} (advectionDist v u) = advectionDist v (∂_{d} u)+
      advectionDist (fun i => partialCoeff d (v i)) u := by
  simp only [advectionDist_apply,lineDerivOp_sum,← Finset.sum_add_distrib]
  apply Finset.sum_congr rfl
  intro i _
  rw [lineDeriv_smulDist d (hv i) (hd i),tempered_lineDeriv_comm d (axis i) u]

theorem laplacianDist_axes (u : Dist) :
    Δ u = ∑ i : Fin 3, ∂_{axis i} (∂_{axis i} u) := by
  simpa only [EuclideanSpace.basisFun_apply,axis] using
    laplacian_eq_sum (EuclideanSpace.basisFun (Fin 3) ℝ) u

private theorem laplacian_advectionDist {v : Fin 3 → Space → ℂ}
    (hv : ∀ i, (v i).HasTemperateGrowth)
    (hd : ∀ i j : Fin 3, (partialCoeff (axis i) (v j)).HasTemperateGrowth)
    (hdd : ∀ i j : Fin 3, (partialCoeff (axis i) (partialCoeff (axis i) (v j))).HasTemperateGrowth)
    (u : Dist) :
    Δ (advectionDist v u) = advectionDist v (Δ u)+
      ∑ i : Fin 3,
        ((2:ℂ) • advectionDist (fun j => partialCoeff (axis i) (v j)) (∂_{axis i} u) +
          advectionDist (fun j => partialCoeff (axis i) (partialCoeff (axis i) (v j))) u) := by
  rw [laplacianDist_axes,laplacianDist_axes u,map_sum,← Finset.sum_add_distrib]
  apply Finset.sum_congr rfl
  intro i _
  rw [lineDeriv_advectionDist (axis i) hv (hd i),
    lineDerivOp_add,lineDeriv_advectionDist (axis i) hv (hd i),
    lineDeriv_advectionDist (axis i) (hd i) (hdd i)]
  have hSum (A B C : Dist) : A+B+(B+C) = A+((2:ℂ) • B+C) := by
    calc
      _ = A+((B+B)+C) := by abel
      _ = _ := congrArg (fun z : Dist => A+(z+C)) (two_smul ℂ B).symm
  exact hSum _ _ _

/-- The weak commutator of advection and the physical inverse. It contains
only differentiated coefficients and derivatives of the regularized field. -/
theorem advection_physicalBesselDist_commutator {v : Fin 3 → Space → ℂ}
    (hv : ∀ i, (v i).HasTemperateGrowth)
    (hd : ∀ i j : Fin 3, (partialCoeff (axis i) (v j)).HasTemperateGrowth)
    (hdd : ∀ i j : Fin 3, (partialCoeff (axis i) (partialCoeff (axis i) (v j))).HasTemperateGrowth)
    (u : Dist) :
    advectionDist v (physicalBesselDist u)-physicalBesselDist (advectionDist v u) =
      -physicalBesselDist (∑ i : Fin 3,
        ((2:ℂ) • advectionDist (fun j => partialCoeff (axis i) (v j))
            (∂_{axis i} (physicalBesselDist u)) +
          advectionDist (fun j => partialCoeff (axis i) (partialCoeff (axis i) (v j)))
            (physicalBesselDist u))) := by
  rw [physicalBesselDist_commutator,laplacian_advectionDist hv hd hdd,
    sub_add_eq_sub_sub,sub_self,zero_sub,map_neg]

/-- Time differentiation commutes with this spatial Fourier multiplier.
The two input distributions are the field and its actual weak time
derivative at a slice. This identity isolates the gain of the gradient
operator in the weak material derivative. -/
theorem material_physicalBesselDist_gradient_commutator {v : Fin 3 → Space → ℂ}
    (hv : ∀ i, (v i).HasTemperateGrowth)
    (hd : ∀ i j : Fin 3, (partialCoeff (axis i) (v j)).HasTemperateGrowth)
    (i : Fin 3) (u du : Dist) :
    let B := physicalBesselDist
    ∂_{axis i} (B du)+advectionDist v (∂_{axis i} (B u))-
      ∂_{axis i} (B (du+advectionDist v u)) =
      -advectionDist (fun j => partialCoeff (axis i) (v j)) (B u) +
        ∂_{axis i} (advectionDist v (B u)-B (advectionDist v u)) := by
  intro B
  simp only [map_add,sub_eq_add_neg,lineDerivOp_add,lineDerivOp_neg]
  rw [lineDeriv_advectionDist (axis i) hv (hd i)]
  abel

/-- Time and transport acting on the regularized divergence of the actual
weak vector field. The explicit correction uses one derivative of the flow. -/
theorem material_physicalBesselDist_divergence_commutator {v : Fin 3 → Space → ℂ}
    (hv : ∀ i, (v i).HasTemperateGrowth)
    (hd : ∀ i j : Fin 3, (partialCoeff (axis i) (v j)).HasTemperateGrowth)
    (q dq : Fin 3 → Dist) :
    let B := physicalBesselDist
    let div (f : Fin 3 → Dist) := ∑ i, ∂_{axis i} (f i)
    B (div dq)+advectionDist v (B (div q))-
      B (div (fun i => dq i+advectionDist v (q i))) =
      advectionDist v (B (div q))-B (advectionDist v (div q))-
        B (∑ i : Fin 3, advectionDist (fun j => partialCoeff (axis i) (v j)) (q i)) := by
  intro B div
  simp only [div,lineDerivOp_add,lineDeriv_advectionDist _ hv (hd _),
    Finset.sum_add_distrib,map_add,map_sum]
  abel

theorem physicalBesselDist_apply_laplacian (u : Dist) :
    physicalBesselDist (Δ u) = physicalBesselDist u-u := by
  have h := physicalBesselDist_elliptic u
  rw [map_sub] at h
  rw [eq_sub_iff_add_eq,add_comm]
  exact (sub_eq_iff_eq_add.mp h).symm

/-- The scalar acoustic equation in the variable `σ/c` yields the
first Bessel splitting in the manuscript. This is valid for the
distributional fields even before differentiability of the energy solution
has been established. -/
theorem weak_acoustic_gradient_bessel_split {v : Fin 3 → Space → ℂ}
    (hv : ∀ i, (v i).HasTemperateGrowth)
    (hd : ∀ i j : Fin 3, (partialCoeff (axis i) (v j)).HasTemperateGrowth)
    (z dz r : Dist) (q : Fin 3 → Dist)
    (hMass : dz+advectionDist v z = (∑ j, ∂_{axis j} (q j))+r)
    (hCurl : ∀ i j, ∂_{axis i} (q j) = ∂_{axis j} (q i)) (i : Fin 3) :
    let B := physicalBesselDist
    q i = -(∂_{axis i} (B dz)+advectionDist v (∂_{axis i} (B z)))+B (q i)+
      (-advectionDist (fun j => partialCoeff (axis i) (v j)) (B z)+
        ∂_{axis i} (advectionDist v (B z)-B (advectionDist v z)))+
      ∂_{axis i} (B r) := by
  intro B
  have hQ : ∂_{axis i} (∑ j, ∂_{axis j} (q j)) = Δ (q i) := by
    rw [lineDerivOp_sum,laplacianDist_axes]
    apply Finset.sum_congr rfl
    intro j _
    rw [tempered_lineDeriv_comm (axis i) (axis j) (q j),hCurl i j]
  have hB : ∂_{axis i} (B (∑ j, ∂_{axis j} (q j))) = B (q i)-q i := by
    simp only [B,← physicalBesselDist_lineDeriv_comm,hQ,physicalBesselDist_apply_laplacian]
  have h := material_physicalBesselDist_gradient_commutator hv hd i z dz
  dsimp only at h
  rw [hMass,map_add,lineDerivOp_add] at h
  change ∂_{axis i} (B (∑ j, ∂_{axis j} (q j))) = _ at hB
  rw [hB] at h
  change _ = -_+B (q i)+_+_
  rw [← h]
  abel

/-- The vector acoustic equation yields the second Bessel splitting with
the source in its original projected-gradient form. -/
theorem weak_acoustic_scalar_bessel_split {v : Fin 3 → Space → ℂ}
    (hv : ∀ i, (v i).HasTemperateGrowth)
    (hd : ∀ i j : Fin 3, (partialCoeff (axis i) (v j)).HasTemperateGrowth)
    (y : Dist) (q dq H : Fin 3 → Dist)
    (hMomentum : ∀ i, dq i+advectionDist v (q i) = ∂_{axis i} y+H i) :
    let B := physicalBesselDist
    let div (f : Fin 3 → Dist) := ∑ i, ∂_{axis i} (f i)
    y = -(B (div dq)+advectionDist v (B (div q)))+B y+
      (advectionDist v (B (div q))-B (advectionDist v (div q))-
        B (∑ i, advectionDist (fun j => partialCoeff (axis i) (v j)) (q i)))+B (div H) := by
  intro B div
  have hM : div (fun i => dq i+advectionDist v (q i)) = Δ y+div H := by
    dsimp only [div]
    simp_rw [hMomentum,lineDerivOp_add]
    rw [Finset.sum_add_distrib,← laplacianDist_axes]
  have h := material_physicalBesselDist_divergence_commutator hv hd q dq
  change B (div dq)+advectionDist v (B (div q))-
    B (div (fun i => dq i+advectionDist v (q i))) = _ at h
  rw [hM,map_add,physicalBesselDist_apply_laplacian] at h
  rw [← h]
  abel

end ChaplyginBlowup.Sobolev
