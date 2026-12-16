import Target

private noncomputable def testLambda : ℝ := 3 / 200

private theorem weight_nonnegative (k n : ℕ) :
    0 ≤ photonPairWeight k testLambda n := by
  unfold photonPairWeight testLambda
  positivity

private theorem choose_ratio (k n : ℕ) :
    ((n + 1 + k).choose k : ℝ) * ((n : ℝ) + 1) =
      ((n + k).choose k : ℝ) * ((n : ℝ) + k + 1) := by
  have h := Nat.add_one_mul_choose_eq (n + k) n
  rw [Nat.choose_symm_add (a := n) (b := k)] at h
  rw [show n + k + 1 = n + 1 + k by omega,
    Nat.choose_symm_add (a := n + 1) (b := k)] at h
  rw [add_right_comm (n : ℝ) (k : ℝ) 1]
  exact_mod_cast h.symm.trans (Nat.mul_comm _ _)

private theorem weight_step_le_half (k n : ℕ) (hk : k ≤ 9) (hn : 1 ≤ n) :
    photonPairWeight k testLambda (n + 1) ≤
      (1 / 2 : ℝ) * photonPairWeight k testLambda n := by
  have hn' : (1 : ℝ) ≤ n := by exact_mod_cast hn
  have hk' : (k : ℝ) ≤ 9 := by exact_mod_cast hk
  have hfactor : (n : ℝ) + k + 1 ≤ (11 / 2 : ℝ) * ((n : ℝ) + 1) := by linarith
  have ha : 0 ≤ ((n + k).choose k : ℝ) := by positivity
  have hb : 0 ≤ ((n + 1 + k).choose k : ℝ) := by positivity
  have hchoose : ((n + 1 + k).choose k : ℝ) ≤ (11 / 2 : ℝ) * ((n + k).choose k : ℝ) := by
    apply le_of_mul_le_mul_right ?_ (by positivity : 0 < (n : ℝ) + 1)
    calc
      _ = ((n + k).choose k : ℝ) * ((n : ℝ) + k + 1) := choose_ratio k n
      _ ≤ ((n + k).choose k : ℝ) * ((11 / 2 : ℝ) * ((n : ℝ) + 1)) :=
        mul_le_mul_of_nonneg_left hfactor ha
      _ = _ := by ring
  have hsq : ((n + 1 + k).choose k : ℝ) ^ 2 ≤
      ((11 / 2 : ℝ) * ((n + k).choose k : ℝ)) ^ 2 :=
    pow_le_pow_left₀ hb hchoose _
  have hl : 0 ≤ testLambda := by norm_num [testLambda]
  unfold photonPairWeight
  rw [pow_succ]
  calc
    _ = testLambda ^ n * (testLambda * ((n + 1 + k).choose k : ℝ) ^ 2) := by ring
    _ ≤ testLambda ^ n *
        (testLambda * ((11 / 2 : ℝ) * ((n + k).choose k : ℝ)) ^ 2) :=
      mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left hsq hl) (pow_nonneg hl _)
    _ ≤ _ := by
      rw [mul_pow]
      have hsmall : testLambda * (11 / 2 : ℝ) ^ 2 ≤ 1 / 2 := by norm_num [testLambda]
      calc
        _ = (testLambda * (11 / 2 : ℝ) ^ 2) *
            (testLambda ^ n * ((n + k).choose k : ℝ) ^ 2) := by ring
        _ ≤ _ := mul_le_mul_of_nonneg_right hsmall (mul_nonneg (pow_nonneg hl _) (sq_nonneg _))

private theorem weight_geometric_bound {k : ℕ} (hk : k ≤ 9) {start : ℕ} (hs : 1 ≤ start)
    (n : ℕ) :
    photonPairWeight k testLambda (n + start) ≤
      photonPairWeight k testLambda start * (1 / 2 : ℝ) ^ n := by
  induction n with
  | zero => simp
  | succ n ih =>
    rw [show n + 1 + start = n + start + 1 by omega, pow_succ]
    calc
      _ ≤ (1 / 2 : ℝ) * photonPairWeight k testLambda (n + start) :=
        weight_step_le_half k _ hk (by omega)
      _ ≤ (1 / 2 : ℝ) * (photonPairWeight k testLambda start * (1 / 2 : ℝ) ^ n) :=
        mul_le_mul_of_nonneg_left ih (by norm_num)
      _ = _ := by ring

private theorem weight_tail_summable {k start : ℕ} (hk : k ≤ 9) (hs : 1 ≤ start) :
    Summable (fun n => photonPairWeight k testLambda (n + start)) := by
  apply Summable.of_nonneg_of_le (fun n => weight_nonnegative _ _)
    (weight_geometric_bound hk hs)
  exact (summable_geometric_of_lt_one (by norm_num : 0 ≤ (1 / 2 : ℝ))
    (by norm_num)).mul_left _

private theorem weight_summable {k : ℕ} (hk : k ≤ 9) :
    Summable (photonPairWeight k testLambda) :=
  (summable_nat_add_iff 1).mp (weight_tail_summable hk (by decide))

private theorem normalization_eight_lower :
    (277 / 100 : ℝ) ≤ photonPairNormalization 8 testLambda := by
  have hsum := (weight_summable (k := 8) (by decide)).sum_le_tsum
    (Finset.range 5) (fun n _ => weight_nonnegative 8 n)
  refine le_trans ?_ hsum
  norm_num [Finset.sum_range_succ, photonPairWeight, testLambda, Nat.choose]

private theorem normalization_nine_upper :
    photonPairNormalization 9 testLambda ≤ (17 / 5 : ℝ) := by
  let w := photonPairWeight 9 testLambda
  have hsum : Summable w := weight_summable (by decide)
  have htail := (weight_tail_summable (k := 9) (start := 4) (by decide) (by decide))
  have hgeo := (summable_geometric_of_lt_one (by norm_num : 0 ≤ (1 / 2 : ℝ))
    (by norm_num)).mul_left (w 4)
  have ht : (∑' n : ℕ, w (n + 4)) ≤ w 4 * 2 := by
    refine (htail.tsum_le_tsum (weight_geometric_bound (by decide) (by decide)) hgeo).trans_eq ?_
    rw [tsum_mul_left, tsum_geometric_of_lt_one (by norm_num : 0 ≤ (1 / 2 : ℝ)) (by norm_num)]
    norm_num [w]
  unfold photonPairNormalization
  rw [← hsum.sum_add_tsum_nat_add 4]
  refine (add_le_add_right ht _).trans ?_
  norm_num [w, Finset.sum_range_succ, photonPairWeight, testLambda, Nat.choose]

private theorem spectrum_eight_upper (n : ℕ) :
    photonPairSpectrum 8 testLambda n ≤ (11 / 25 : ℝ) := by
  have hweight : photonPairWeight 8 testLambda n ≤ (243 / 200 : ℝ) := by
    cases n with
    | zero => norm_num [photonPairWeight, testLambda, Nat.choose]
    | succ n =>
      have h := weight_geometric_bound (k := 8) (start := 1) (by decide) (by decide) n
      refine h.trans ?_
      have hp : (1 / 2 : ℝ) ^ n ≤ 1 := pow_le_one₀ (by norm_num) (by norm_num)
      calc
        _ ≤ photonPairWeight 8 testLambda 1 * 1 :=
          mul_le_mul_of_nonneg_left hp (weight_nonnegative _ _)
        _ = _ := by norm_num [photonPairWeight, testLambda, Nat.choose]
  have hpos : 0 < photonPairNormalization 8 testLambda :=
    (by norm_num : 0 < (277 / 100 : ℝ)).trans_le normalization_eight_lower
  unfold photonPairSpectrum
  apply (div_le_iff₀ hpos).2
  linarith [normalization_eight_lower]

private theorem spectrum_nine_lower :
    (11 / 25 : ℝ) < photonPairSpectrum 9 testLambda 1 := by
  have hpos : 0 < photonPairNormalization 9 testLambda := by
    have hsum := (weight_summable (k := 9) (by decide)).le_tsum 0
      (fun n _ => weight_nonnegative 9 n)
    exact (by norm_num [photonPairWeight, testLambda, Nat.choose] :
      0 < photonPairWeight 9 testLambda 0).trans_le hsum
  unfold photonPairSpectrum
  apply (lt_div_iff₀ hpos).2
  have hval : photonPairWeight 9 testLambda 1 = (3 / 2 : ℝ) := by
    norm_num [photonPairWeight, testLambda, Nat.choose]
  linarith [normalization_nine_upper]

theorem wishpool_disproof : ¬ wishpool_target_prop := by
  intro h
  obtain ⟨_, _, _, _, D, hD, _, hrows, haction⟩ :=
    h 8 testLambda (by norm_num [testLambda]) (by norm_num [testLambda])
  obtain ⟨r, hr, hrle⟩ := hrows 1
  have hbound := (haction 1).summable.tsum_le_tsum
    (fun j => mul_le_mul_of_nonneg_left (spectrum_eight_upper j) (hD 1 j))
    (hr.mul_right (11 / 25 : ℝ)).summable
  rw [(haction 1).tsum_eq, (hr.mul_right (11 / 25 : ℝ)).tsum_eq] at hbound
  linarith [spectrum_nine_lower]
