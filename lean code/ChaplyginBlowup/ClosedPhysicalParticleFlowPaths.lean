import ChaplyginBlowup.PhysicalParticleFlowPaths

/-! Construct the actual closed particle paths from the spatially smooth
time-continuous background and identify the paths by ODE uniqueness. -/

noncomputable section

open Set Filter ContinuousLinearMap
open scoped ContDiff NNReal BoundedContinuousFunction

namespace ChaplyginBlowup.Acoustic
open TimeSobolev EulerContinuousTimeIntegral

/-- The actual closed velocity and its bounded continuous spatial traces
determine the corresponding smooth time-dependent spatial field. -/
theorem exists_smoothTimeField_of_spatial_trace {T : ℝ}
    (v : Icc (0:ℝ) T → Space → Space)
    (hv : ∀ t, ContDiff ℝ ∞ (v t))
    (hWords : ∀ k, HasContinuousBoundedSpatialDerivativesTo k v) :
    ∃ A : SmoothTimeField (Icc (0:ℝ) T) Space Space, ∀ t x, A.field t x = v t x := by
  let I := Icc (0:ℝ) T
  have hinfty (n : ℕ) : (∞ : WithTop ℕ∞)+(n : WithTop ℕ∞) = ∞ := by
    induction n with
    | zero => simp
    | succ n ih => rw [Nat.cast_succ,← add_assoc,ih,ENat.coe_top_add_one]
  have smooth (n : ℕ) (t : I) : ContDiff ℝ ∞ (iteratedFDeriv ℝ n (v t)) :=
    (hv t).iteratedFDeriv_right (m := ∞) (i := n) (hinfty n).le
  have jets (n : ℕ) : ∀ k, HasContinuousBoundedSpatialDerivativesTo k
      (fun t => iteratedFDeriv ℝ n (v t)) := by
    induction n with
    | zero =>
      intro k
      let L := (continuousMultilinearCurryFin0 ℝ Space Space).symm.toContinuousLinearEquiv.toContinuousLinearMap
      exact HasContinuousBoundedSpatialDerivativesTo.map L (hWords k) hv
    | succ n ih =>
      intro k
      let L := (continuousMultilinearCurryLeftEquiv ℝ (fun _ : Fin (n+1) => Space) Space).symm.toContinuousLinearEquiv.toContinuousLinearMap
      exact HasContinuousBoundedSpatialDerivativesTo.map L ((ih (k+1)).fderiv (smooth n))
        (fun t => (smooth n t).fderiv_right (m := ∞) (by simp))
  obtain ⟨F,hF,hFe⟩ := hWords 0 [] (by simp)
  have hFre (t : I) : (F t : Space → Space) = v t := funext (hFe t)
  choose D hD hDe using fun n => jets n 0 [] (by simp)
  refine ⟨⟨⟨F,hF⟩,fun t => by change ContDiff ℝ ∞ (F t : Space → Space); rw [hFre]; exact hv t,
    fun n => ⟨D n,hD n⟩,?_⟩,fun t x => hFe t x⟩
  intro n t x
  change D n t x = iteratedFDeriv ℝ n (F t : Space → Space) x
  rw [hFre]
  exact hDe n t x

/-- The physical spatial derivative bound, time-slab ODE and initial identity
provide all path data required by the variation-of-constants estimates. -/
theorem exists_particle_paths_of_closed_flow {T L : ℝ} (hT : 0 ≤ T) (hL : 0 ≤ L)
    {X v : SpaceTime → Space}
    (hODE : ∀ t ∈ Icc 0 T, ∀ x, HasDerivWithinAt (fun s => X (s,x))
      (v (t,X (t,x))) (Icc 0 T) t)
    (hStart : ∀ x, X (0,x) = x)
    (hv : ∀ t : Icc (0:ℝ) T, ContDiff ℝ ∞ (fun x => v (t,x)))
    (hWords : ∀ k, HasContinuousBoundedSpatialDerivativesTo k (fun (t : Icc (0:ℝ) T) x => v (t,x)))
    (hGrad : ∀ (t : Icc (0:ℝ) T) x, ‖velocityJacobian v (t,x)‖ ≤ L) :
    ∃ (A : SmoothTimeField (Icc (0:ℝ) T) Space Space) (path : Space → Trace T Space),
      ContDiff ℝ ∞ path ∧ (∀ (t : Icc (0:ℝ) T) x, A.field t x = v (t,x)) ∧
      (∀ x (t : Icc (0:ℝ) T), path x t = X (t,x)) ∧
      ∀ x, path x = (ContinuousLinearMap.const ℝ (Icc (0:ℝ) T)) x+
        integral T hT (A.superposition (path x)) := by
  let I := Icc (0:ℝ) T
  obtain ⟨A,hAv⟩ := exists_smoothTimeField_of_spatial_trace (fun (t : I) x => v (t,x)) hv hWords
  obtain ⟨Y,path,hInit,hY,_,_,_,hPath,hPathY,hIntegral⟩ := exists_smooth_particleFlowPaths hT A
  have hdY (x : Space) (t : ℝ) (ht : t ∈ I) :
      HasDerivAt (fun s => Y s 0 x) (v (t,Y t 0 x)) t := by
    simpa only [projIcc_of_mem hT ht,hAv] using hY t 0 x
  have hLip (t : I) : LipschitzWith ⟨L,hL⟩ (fun x => v (t,x)) := by
    apply lipschitzWith_of_nnnorm_fderiv_le ((hv t).differentiable (by simp))
    intro x
    exact NNReal.coe_le_coe.mp (hGrad t x)
  refine ⟨A,path,hPath,hAv,?_,hIntegral⟩
  intro x t
  have hRight (s : ℝ) (hs : s ∈ Ico 0 T) :
      HasDerivWithinAt (fun r => X (r,x)) (v (s,X (s,x))) (Ici s) s := by
    apply (hODE s (Ico_subset_Icc_self hs) x).mono_of_mem_nhdsWithin
    filter_upwards [self_mem_nhdsWithin,mem_nhdsWithin_of_mem_nhds (Iio_mem_nhds hs.2)]
      with r hr₁ hr₂
    exact ⟨hs.1.trans hr₁,hr₂.le⟩
  have ident : EqOn (fun s => Y s 0 x) (fun s => X (s,x)) I :=
    ODE_solution_unique_of_mem_Icc_right (v := fun s y => v (s,y)) (s := fun _ => univ)
      (fun s hs => (hLip ⟨s,Ico_subset_Icc_self hs⟩).lipschitzOnWith)
      (fun s hs => (hdY x s hs).continuousAt.continuousWithinAt)
      (fun s hs => (hdY x s (Ico_subset_Icc_self hs)).hasDerivWithinAt) (fun _ _ => mem_univ _)
      (fun s hs => (hODE s hs x).continuousWithinAt)
      hRight (fun _ _ => mem_univ _)
      ((hInit 0 x).trans (hStart x).symm)
  exact (hPathY x t).trans (ident t.property)

theorem continuousOn_spatialJets_of_timeField {T : ℝ} (hT : 0 ≤ T)
    (A : SmoothTimeField (Icc (0:ℝ) T) Space Space)
    {v : SpaceTime → Space} (hA : ∀ (t : Icc (0:ℝ) T) x, A.field t x = v (t,x)) (n : ℕ) :
    ContinuousOn (fun z : SpaceTime => iteratedFDeriv ℝ n (fun x => v (z.1,x)) z.2)
      (Icc 0 T ×ˢ (univ : Set Space)) := by
  have hEv : Continuous (fun p : (Space →ᵇ (Space [×n]→L[ℝ] Space)) × Space => p.1 p.2) :=
    continuous_eval
  have hP : Continuous (projIcc 0 T hT) := continuous_projIcc
  have h : Continuous (fun z : SpaceTime => A.jet n (projIcc 0 T hT z.1) z.2) :=
    hEv.comp (((A.jet n).continuous.comp (hP.comp continuous_fst)).prodMk continuous_snd)
  apply h.continuousOn.congr
  intro z hz
  change iteratedFDeriv ℝ n (fun x => v (z.1,x)) z.2 =
    A.jet n (projIcc 0 T hT z.1) z.2
  rw [projIcc_of_mem hT hz.1, A.jet_eq]
  exact congrArg (fun f : Space → Space => iteratedFDeriv ℝ n f z.2) (funext (hA ⟨z.1,hz.1⟩)).symm

end ChaplyginBlowup.Acoustic
