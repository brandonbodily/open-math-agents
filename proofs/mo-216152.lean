import OMAStatements.S_mo_216152

-- Problem: Conditions for Mellin inversion (https://mathoverflow.net/questions/216152)
-- Credit: Brandon Bodily (@brandonbodily · https://www.linkedin.com/in/brandon-bodily)
-- Witness: the exponential density f x = b * exp (-(b * x)) with rate b = a ^ (-c).

open MeasureTheory Set in
theorem OMA.solution : type_of% @OMA.S_mo_216152.main := by
  intro a c ha
  set b : ℝ := a ^ (-c) with hbdef
  have hb : 0 < b := Real.rpow_pos_of_pos ha _
  have ha' : (a : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr ha.ne'
  -- total mass
  have hm : ∫ x in Ioi (0 : ℝ), b * Real.exp (-(b * x)) = 1 := by
    have h := Real.integral_rpow_mul_exp_neg_mul_Ioi one_pos hb
    simp only [sub_self, Real.rpow_zero, one_mul, Real.rpow_one, Real.Gamma_one,
      mul_one] at h
    rw [integral_const_mul, h]
    field_simp
  have hint : IntegrableOn (fun x : ℝ => b * Real.exp (-(b * x))) (Ioi 0) := by
    by_contra hcon
    have h0 := integral_undef hcon
    rw [hm] at h0
    exact one_ne_zero h0
  -- the Mellin transform
  have hmel : ∀ s : ℂ, 0 < s.re →
      mellin (fun x : ℝ => ((b * Real.exp (-(b * x)) : ℝ) : ℂ)) s
        = (a : ℂ) ^ ((c : ℂ) * (s - 1)) * Complex.Gamma s := by
    intro s hs
    have h := Complex.integral_cpow_mul_exp_neg_mul_Ioi hs hb
    have e1 : mellin (fun x : ℝ => ((b * Real.exp (-(b * x)) : ℝ) : ℂ)) s
        = (b : ℂ) * ∫ t in Ioi (0 : ℝ), (t : ℂ) ^ (s - 1) * Complex.exp (-((b : ℂ) * t)) := by
      rw [mellin, ← integral_const_mul]
      refine setIntegral_congr_fun measurableSet_Ioi (fun t _ => ?_)
      simp only [smul_eq_mul, Complex.ofReal_mul, Complex.ofReal_exp, Complex.ofReal_neg]
      ring
    have e2 : (1 / (b : ℂ)) = ((a ^ c : ℝ) : ℂ) := by
      rw [hbdef, Real.rpow_neg ha.le]
      push_cast
      simp
    have e3 : (b : ℂ) = (a : ℂ) ^ ((-c : ℝ) : ℂ) := by
      rw [hbdef, Complex.ofReal_cpow ha.le]
    rw [e1, h, e2, ← Complex.cpow_mul_ofReal_nonneg ha.le c s, e3, ← mul_assoc,
      ← Complex.cpow_add _ _ ha']
    congr 2
    push_cast
    ring
  refine ⟨fun x => b * Real.exp (-(b * x)), ?_, fun s hs => ⟨?_, hmel s hs⟩⟩
  · unfold OMA.S_mo_216152.IsProbDensityOnIoi
    refine ⟨?_, fun x _ => mul_nonneg hb.le (Real.exp_pos _).le, hint, hm⟩
    fun_prop
  · have hne : (a : ℂ) ^ ((c : ℂ) * (s - 1)) * Complex.Gamma s ≠ 0 :=
      mul_ne_zero (fun h0 => ha' ((Complex.cpow_eq_zero_iff _ _).mp h0).1)
        (Complex.Gamma_ne_zero_of_re_pos hs)
    by_contra hcon
    apply hne
    rw [← hmel s hs]
    unfold MellinConvergent at hcon
    unfold mellin
    exact integral_undef hcon
