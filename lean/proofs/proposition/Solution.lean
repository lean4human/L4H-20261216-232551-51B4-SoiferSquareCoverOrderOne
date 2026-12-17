import Mathlib
import Target

private theorem upper_cover : canCover37327 1 3 := by
  let a : Fin 3 → ℝ := ![11/20, 1/20, 3/5]
  let b : Fin 3 → ℝ := ![1/20, 11/20, 3/5]
  let c : Fin 3 → ℝ := ![3/5, 3/5, 1]
  let s : Fin 3 → ℝ := ![4/5, 4/5, 0]
  refine ⟨11/10, by norm_num, a, b, c, s, ?_, ?_⟩
  · intro i
    fin_cases i <;> norm_num [c,s]
  · intro x y hx hx' hy hy'
    by_cases hlow : y ≤ 1/10
    · refine ⟨0, ?_⟩
      change |(3/5:ℝ)*(x-11/20)+(4/5:ℝ)*(y-1/20)| ≤ 1/2 ∧
             |(3/5:ℝ)*(y-1/20)-(4/5:ℝ)*(x-11/20)| ≤ 1/2
      exact ⟨abs_le.mpr ⟨by linarith,by linarith⟩, abs_le.mpr ⟨by linarith,by linarith⟩⟩
    · by_cases hleft : x ≤ 1/10
      · refine ⟨1, ?_⟩
        change |(3/5:ℝ)*(x-1/20)+(4/5:ℝ)*(y-11/20)| ≤ 1/2 ∧
               |(3/5:ℝ)*(y-11/20)-(4/5:ℝ)*(x-1/20)| ≤ 1/2
        exact ⟨abs_le.mpr ⟨by linarith,by linarith⟩, abs_le.mpr ⟨by linarith,by linarith⟩⟩
      · refine ⟨2, ?_⟩
        change |1*(x-3/5)+0*(y-3/5)| ≤ 1/2 ∧ |1*(y-3/5)-0*(x-3/5)| ≤ _
        simp only [one_mul, zero_mul, add_zero, sub_zero]
        exact ⟨abs_le.mpr ⟨by linarith,by linarith⟩, abs_le.mpr ⟨by linarith,by linarith⟩⟩

private theorem point_distance {a b c s x y z w : ℝ}
    (hunit : c^2+s^2 = 1) (h₁ : insideUnit37327 a b c s x y)
    (h₂ : insideUnit37327 a b c s z w) : (x-z)^2+(y-w)^2 ≤ 2 := by
  unfold insideUnit37327 at h₁ h₂
  have hA : |c*(x-z)+s*(y-w)| ≤ 1 := by
    apply abs_le.mpr
    have h11 := abs_le.mp h₁.1
    have h21 := abs_le.mp h₂.1
    constructor <;> nlinarith
  have hB : |c*(y-w)-s*(x-z)| ≤ 1 := by
    apply abs_le.mpr
    have h12 := abs_le.mp h₁.2
    have h22 := abs_le.mp h₂.2
    constructor <;> nlinarith
  have hAs : (c*(x-z)+s*(y-w))^2 ≤ (1:ℝ)^2 :=
    sq_le_sq.mpr (by simpa only [abs_one] using hA)
  have hBs : (c*(y-w)-s*(x-z))^2 ≤ (1:ℝ)^2 :=
    sq_le_sq.mpr (by simpa only [abs_one] using hB)
  have heq : (c*(x-z)+s*(y-w))^2+(c*(y-w)-s*(x-z))^2 =
      (c^2+s^2)*((x-z)^2+(y-w)^2) := by ring
  rw [hunit, one_mul] at heq
  linarith

private theorem normalize_directions (a b c s : ℝ) (h : c^2+s^2=1) :
    ∃ p q : ℝ, 0 ≤ p ∧ 0 ≤ q ∧ p^2+q^2=1 ∧
      ∀ x y, insideUnit37327 a b c s x y ↔ insideUnit37327 a b p q x y := by
  by_cases hc : 0 ≤ c <;> by_cases hs : 0 ≤ s
  · exact ⟨c,s,hc,hs,h,fun _ _ => Iff.rfl⟩
  · refine ⟨-s,c,by linarith,hc,by nlinarith,fun x y => ?_⟩
    unfold insideUnit37327
    have h₁ : -s * (x-a) + c*(y-b) = c*(y-b)-s*(x-a) := by ring
    have h₂ : -s * (y-b) - c*(x-a) = -(c*(x-a)+s*(y-b)) := by ring
    rw [h₁,h₂,abs_neg,and_comm]
  · refine ⟨s,-c,hs,by linarith,by nlinarith,fun x y => ?_⟩
    unfold insideUnit37327
    have h₁ : s * (x-a) + -c*(y-b) = -(c*(y-b)-s*(x-a)) := by ring
    have h₂ : s * (y-b) - -c*(x-a) = c*(x-a)+s*(y-b) := by ring
    rw [h₁,h₂,abs_neg,and_comm]
  · refine ⟨-c,-s,by linarith,by linarith,by nlinarith,fun x y => ?_⟩
    unfold insideUnit37327
    have h₁ : -c*(x-a)+ -s*(y-b) = -(c*(x-a)+s*(y-b)) := by ring
    have h₂ : -c*(y-b)- -s*(x-a) = -(c*(y-b)-s*(x-a)) := by ring
    rw [h₁,h₂,abs_neg,abs_neg]

private theorem bottom_reaches {a b c s L : ℝ} (hL : 1 < L)
    (hunit : c^2+s^2=1) (h00 : insideUnit37327 a b c s 0 0)
    (h10 : insideUnit37327 a b c s L 0) :
    ∃ A B : ℝ, 0 ≤ A ∧ 0 ≤ B ∧ A+B < L ∧
      (∀ y, insideUnit37327 a b c s 0 y → y ≤ A) ∧
      (∀ y, insideUnit37327 a b c s L y → y ≤ B) := by
  obtain ⟨p,q,hp,hq,hu,hn⟩ := normalize_directions a b c s hunit
  have hleft := (hn 0 0).mp h00
  have hright := (hn L 0).mp h10
  have left_bound (y : ℝ) (hy : insideUnit37327 a b p q 0 y) : p*y+q*L ≤ 1 := by
    have h₁ := (abs_le.mp hy.2).2
    have h₂ := (abs_le.mp hright.2).1
    nlinarith
  have right_bound (y : ℝ) (hy : insideUnit37327 a b p q L y) : q*y+p*L ≤ 1 := by
    have h₁ := (abs_le.mp hy.1).2
    have h₂ := (abs_le.mp hleft.1).1
    nlinarith
  have hqL : q*L ≤ 1 := by linarith [left_bound 0 hleft]
  have hpL : p*L ≤ 1 := by linarith [right_bound 0 hright]
  have spp : 0 < p := by
    by_contra! he
    have hz : p=0 := le_antisymm he hp
    obtain h | h : q=1 ∨ q = -1 := by
      apply sq_eq_sq_iff_eq_or_eq_neg.mp
      nlinarith
    · rw [h,one_mul] at hqL
      linarith
    · linarith
  have spq : 0 < q := by
    by_contra! he
    have hz : q=0 := le_antisymm he hq
    obtain h | h : p=1 ∨ p = -1 := by
      apply sq_eq_sq_iff_eq_or_eq_neg.mp
      nlinarith
    · rw [h,one_mul] at hpL
      linarith
    · linarith
  let A := (1-q*L)/p
  let B := (1-p*L)/q
  refine ⟨A,B, div_nonneg (by linarith) hp, div_nonneg (by linarith) hq, ?_, ?_, ?_⟩
  · have hp₁ : p ≤ 1 := by
      apply (sq_le_sq₀ hp (by norm_num)).mp
      nlinarith [sq_nonneg q]
    have hq₁ : q ≤ 1 := by
      apply (sq_le_sq₀ hq (by norm_num)).mp
      nlinarith [sq_nonneg p]
    have hpos : 0 < p*q := mul_pos spp spq
    have hid : (A+B)*(p*q)=p+q-L := by
      dsimp [A,B]
      field_simp [spp.ne',spq.ne']
      nlinarith [congrArg (fun r : ℝ => r*L) hu]
    refine lt_of_mul_lt_mul_right ?_ hpos.le
    rw [hid]
    have h₁ := mul_nonneg (sub_nonneg.mpr hp₁) (sub_nonneg.mpr hq₁)
    have h₂ := mul_pos (sub_pos.mpr hL) (show 0 < 1+p*q by linarith)
    nlinarith
  · intro y hy
    apply (le_div_iff₀ spp).mpr
    linarith [left_bound y ((hn _ _).mp hy)]
  · intro y hy
    apply (le_div_iff₀ spq).mpr
    linarith [right_bound y ((hn _ _).mp hy)]

private theorem flip_y (L a b c s x y : ℝ) :
    insideUnit37327 a b c s x y ↔ insideUnit37327 a (L-b) c (-s) x (L-y) := by
  unfold insideUnit37327
  have e₁ : c*(x-a)+(-s)*(L-y-(L-b)) = c*(x-a)+s*(y-b) := by ring
  have e₂ : c*(L-y-(L-b))-(-s)*(x-a) = -(c*(y-b)-s*(x-a)) := by ring
  rw [e₁,e₂,abs_neg]

private theorem swap_xy (a b c s x y : ℝ) :
    insideUnit37327 a b c s x y ↔ insideUnit37327 b a s c y x := by
  unfold insideUnit37327
  have e₁ : s*(y-b)+c*(x-a) = c*(x-a)+s*(y-b) := by ring
  have e₂ : s*(x-a)-c*(y-b) = -(c*(y-b)-s*(x-a)) := by ring
  rw [e₁,e₂,abs_neg]

private theorem two_intervals {L A B : ℝ} (hA : 0 ≤ A) (hB : 0 ≤ B)
    (hcover : ∀ y, 0 ≤ y → y ≤ L → y ≤ A ∨ L-y ≤ B) : L ≤ A+B := by
  by_contra! h
  let y := (A+(L-B))/2
  have hy : A < y := by dsimp [y]; linarith
  have hz : y < L-B := by dsimp [y]; linarith
  rcases hcover y (hA.trans hy.le) (by linarith) with hh | hh <;> linarith

private theorem impossible_rows {L a b c s a' b' c' s' : ℝ} (hL : 1 < L)
    (hunit : c^2+s^2=1) (hunit' : c'^2+s'^2=1)
    (h00 : insideUnit37327 a b c s 0 0) (h10 : insideUnit37327 a b c s L 0)
    (h01 : insideUnit37327 a' b' c' s' 0 L) (h11 : insideUnit37327 a' b' c' s' L L)
    (cov : ∀ x y, 0 ≤ x → x ≤ L → 0 ≤ y → y ≤ L →
      insideUnit37327 a b c s x y ∨ insideUnit37327 a' b' c' s' x y) : False := by
  obtain ⟨P,Q,hP,hQ,hPQ,left,right⟩ := bottom_reaches hL hunit h00 h10
  have hrot : c'^2+(-s')^2=1 := by nlinarith
  have h01' := (flip_y L a' b' c' s' 0 L).mp h01
  have h11' := (flip_y L a' b' c' s' L L).mp h11
  rw [sub_self] at h01' h11'
  obtain ⟨P',Q',hP',hQ',hPQ',left',right'⟩ := bottom_reaches hL hrot h01' h11'
  have hcolLeft : L ≤ P+P' := two_intervals hP hP' fun y hy hyL => by
    rcases cov 0 y le_rfl (by linarith) hy hyL with h | h
    · exact Or.inl (left _ h)
    · exact Or.inr (left' _ ((flip_y L a' b' c' s' 0 y).mp h))
  have hcolRight : L ≤ Q+Q' := two_intervals hQ hQ' fun y hy hyL => by
    rcases cov L y (by linarith) le_rfl hy hyL with h | h
    · exact Or.inl (right _ h)
    · exact Or.inr (right' _ ((flip_y L a' b' c' s' L y).mp h))
  linarith

private theorem lower_cover (m : ℕ) (hm : canCover37327 1 m) : 3 ≤ m := by
  by_contra! hsmall
  obtain ⟨L,hL,a,b,c,s,hunit,cov⟩ := hm
  have hL₀ : 0 ≤ L := by norm_num at hL; linarith
  have hbig : 1 < L := by exact_mod_cast hL
  let inside i := insideUnit37327 (a i) (b i) (c i) (s i)
  have hdiag (i : Fin m) (h00 : inside i 0 0) (h11 : inside i L L) : False := by
    have h := point_distance (hunit i) h00 h11
    nlinarith [sq_nonneg (L-1)]
  have hanti (i : Fin m) (h10 : inside i L 0) (h01 : inside i 0 L) : False := by
    have h := point_distance (hunit i) h10 h01
    nlinarith [sq_nonneg (L-1)]
  obtain ⟨i,hi⟩ := cov 0 0 le_rfl hL₀ le_rfl hL₀
  obtain ⟨j,hj⟩ := cov L L hL₀ le_rfl hL₀ le_rfl
  have hij : i ≠ j := fun he => hdiag i hi (he.symm ▸ hj)
  have eqs (k : Fin m) : k = i ∨ k = j := by
    by_contra! h
    have h₁ : k.val ≠ i.val := fun h' => h.1 (Fin.ext h')
    have h₂ : k.val ≠ j.val := fun h' => h.2 (Fin.ext h')
    have h₃ : i.val ≠ j.val := fun h' => hij (Fin.ext h')
    have hk := k.isLt
    have hi' := i.isLt
    have hj' := j.isLt
    omega
  have each (x y) (hx : 0 ≤ x) (hx' : x ≤ L) (hy : 0 ≤ y) (hy' : y ≤ L) :
      inside i x y ∨ inside j x y := by
    obtain ⟨k,hk⟩ := cov x y hx hx' hy hy'
    rcases eqs k with rfl | rfl
    · exact Or.inl hk
    · exact Or.inr hk
  have hA := each L 0 hL₀ le_rfl le_rfl hL₀
  have hB := each 0 L le_rfl hL₀ hL₀ le_rfl
  rcases hA with h10 | h10
  · have h01 := hB.resolve_left (hanti i h10)
    exact impossible_rows hbig (hunit i) (hunit j) hi h10 h01 hj each
  · have h01 := hB.resolve_right (hanti j h10)
    have hui : (s i)^2+(c i)^2=1 := by linarith [hunit i]
    have huj : (s j)^2+(c j)^2=1 := by linarith [hunit j]
    have swap (k) (x y) := swap_xy (a k) (b k) (c k) (s k) x y
    refine impossible_rows hbig hui huj ((swap i 0 0).mp hi) ((swap i 0 L).mp h01)
      ((swap j L 0).mp h10) ((swap j L L).mp hj) ?_
    intro x y hx hx' hy hy'
    exact (each y x hy hy' hx hx').imp ((swap i y x).mp) ((swap j y x).mp)

theorem wishpool_solution : wishpool_target_prop :=
  ⟨lower_cover, upper_cover⟩
