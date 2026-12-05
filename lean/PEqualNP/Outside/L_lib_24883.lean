import PEqualNP.Defs

namespace PEqualNP.Outside.L_lib_24883

open PEqualNP.UniformTemplate

private theorem testBit_maskOf (N : Nat) (p : Nat → Bool) (t : Nat) :
    (maskOf N p).testBit t = (decide (t < N) && p t) := by
  unfold maskOf
  induction N with
  | zero => simp
  | succ N ih =>
    rw [List.range_succ, List.foldl_append]
    simp only [List.foldl_cons, List.foldl_nil]
    by_cases hp : p N = true
    · simp only [hp, ↓reduceIte]
      rw [Nat.testBit_or, ih, Nat.one_shiftLeft, Nat.testBit_two_pow]
      by_cases h1 : t < N
      · have h2 : ¬ N = t := by omega
        have h3 : t < N + 1 := by omega
        simp [h1, h2, h3]
      · by_cases h2 : N = t
        · subst h2; simp [hp]
        · have h3 : ¬ t < N + 1 := by omega
          simp [h1, h2, h3]
    · simp only [hp, Bool.false_eq_true, ↓reduceIte]
      rw [ih]
      by_cases h1 : t < N
      · have h3 : t < N + 1 := by omega
        simp [h1, h3]
      · by_cases h2 : N = t
        · subst h2; simp at hp; simp [hp]
        · have h3 : ¬ t < N + 1 := by omega
          simp [h1, h3]

private theorem set_last {n t v : ℕ} (hn : 0 < n) (ht : t < n^5) :
    setDig n t 5 v = t % n^4 + v * n^4 := by
  have hp : 0 < n^4 := pow_pos hn _
  have hq : t / n^4 < n := (Nat.div_lt_iff_lt_mul hp).2 (by simpa [pow_succ, Nat.mul_comm] using ht)
  have h := Nat.mod_add_div' t (n^4)
  simp only [setDig,dig,Nat.reduceSub,Nat.mod_eq_of_lt hq]
  exact congrArg (· + v * n^4) (Nat.sub_eq_of_eq_add h.symm)

private theorem inside {n t v : ℕ} (hn : 0 < n) (ht : t < n^5) (hv : v < n) :
    setDig n t 5 v < n^5 := by
  rw [set_last hn ht]
  have hr := Nat.mod_lt t (pow_pos hn 4)
  have hi := Nat.mul_le_mul_right (n^4) (show v+1 ≤ n by omega)
  rw [Nat.add_mul,one_mul] at hi
  rw [show n^5=n*n^4 by ring]
  omega

private theorem high {n t v : ℕ} (hn : 0 < n) (ht : t < n^5) (hv : v < n) :
    dig n (setDig n t 5 v) 5 = v := by
  rw [set_last hn ht]
  simp [dig,Nat.add_mul_div_right _ _ (pow_pos hn 4),Nat.div_eq_of_lt (Nat.mod_lt t (pow_pos hn 4)),Nat.mod_eq_of_lt hv]

private theorem low {n t v a : ℕ} (hn : 0 < n) (ht : t < n^5) (ha : a ≤ 4) :
    dig n (setDig n t 5 v) a = dig n t a := by
  rw [set_last hn ht]
  unfold dig
  let d := n^(a-1)
  have dv : d*n ∣ n^4 := by
    change n^(a-1)*n ∣ n^4
    rw [←pow_succ]
    exact pow_dvd_pow n (by omega)
  change (t % n^4 + v * n^4) / d % n = t / d % n
  rw [←Nat.mod_mul_right_div_self,←Nat.mod_mul_right_div_self t d n]
  have e : (t % n^4 + v*n^4) % (d*n) = t % (d*n) := by
    rw [←Nat.mod_mod_of_dvd (t % n^4 + v*n^4) dv]
    simp [Nat.add_mul_mod_self_right, Nat.mod_mod_of_dvd t dv]
  rw [e]

private def Holds (n w : ℕ) (p : ℕ → Prop) := ∀ t < n^5, w.testBit t = true ↔ p t
private theorem ltH (n a b : ℕ) :
    Holds n (maskOf (n^5) fun t => decide (dig n t a < dig n t b)) (fun t => dig n t a < dig n t b) := by
  intro t ht
  simp [testBit_maskOf,ht]
private theorem eqH (n a b : ℕ) :
    Holds n (maskOf (n^5) fun t => dig n t a == dig n t b) (fun t => dig n t a = dig n t b) := by
  intro t ht
  simp [testBit_maskOf,ht]
private theorem andH {n a b : ℕ} {p q : ℕ → Prop} (h : Holds n a p) (j : Holds n b q) :
    Holds n (a &&& b) (fun t => p t ∧ q t) := by
  intro t ht
  simp only [Nat.testBit_and,Bool.and_eq_true,h t ht,j t ht]
private theorem orH {n a b : ℕ} {p q : ℕ → Prop} (h : Holds n a p) (j : Holds n b q) :
    Holds n (a ||| b) (fun t => p t ∨ q t) := by
  intro t ht
  simp only [Nat.testBit_or,Bool.or_eq_true,h t ht,j t ht]
private theorem notH {n a : ℕ} {p : ℕ → Prop} (h : Holds n a p) :
    Holds n ((2^(n^5)-1) ^^^ a) (fun t => ¬ p t) := by
  intro t ht
  change _ ↔ ¬ p t
  rw [←h t ht,Nat.testBit_xor,Nat.testBit_two_pow_sub_one]
  simp [ht]
private def existsMask (n a : ℕ) := maskOf (n^5) fun t =>
  (List.range n).any fun v => a.testBit (setDig n t 5 v)
private theorem exH {n a : ℕ} {p : ℕ → Prop} (hn : 0 < n) (h : Holds n a p) :
    Holds n (existsMask n a) (fun t => ∃ v < n, p (setDig n t 5 v)) := by
  intro t ht
  simp only [existsMask,testBit_maskOf,decide_eq_true ht,Bool.true_and,List.any_eq_true,List.mem_range]
  exact exists_congr fun v => and_congr_right fun hv => h _ (inside hn ht hv)

private theorem gap {a b n : ℕ} (hb : b < n) :
    (a < b ∧ ¬ ∃ v < n, a < v ∧ v < b) ↔ b = a+1 := by
  constructor
  · rintro ⟨h,none⟩
    by_contra ne
    exact none ⟨a+1,by omega,by omega,by omega⟩
  · intro h
    exact ⟨by omega,by rintro ⟨v,hv,ha,hb'⟩; omega⟩

private theorem pack {n a b c d : ℕ} (hn : 0 < n) (hb : b < n) (hd : d < n) :
    (a*n + b = c*n + d) ↔ a = c ∧ b = d := by
  constructor
  · intro h
    have first := congrArg (fun v => v / n) h
    have last := congrArg (fun v => v % n) h
    simp [Nat.mul_comm a n, Nat.mul_comm c n,Nat.add_comm _ b,Nat.add_comm _ d,Nat.add_mul_div_left _ _ hn,
      Nat.div_eq_of_lt hb,Nat.div_eq_of_lt hd,Nat.mod_eq_of_lt hb,Nat.mod_eq_of_lt hd] at first last
    exact ⟨first,last⟩
  · rintro ⟨rfl,rfl⟩
    rfl

private theorem reversed {n a b c d : ℕ} (ha : a<n) (hb : b<n) (hc : c<n) (hd : d<n) :
    ((a=c+1 ∧ b=0 ∧ d=n-1) ∨ (a=c ∧ b=d+1)) ↔
      (n-1-c)*n+(n-1-d)=(n-1-a)*n+(n-1-b)+1 := by
  by_cases zero : b=0
  · have repl : (n-1-a)*n+(n-1-b)+1=((n-1-a)+1)*n+0 := by rw [Nat.add_mul,one_mul]; omega
    rw [repl,pack (by omega) (by omega) (by omega)]
    omega
  · rw [Nat.add_assoc,pack (by omega) (by omega) (by omega)]
    omega


private def rules : List Rule := [Rule.lt 5 1, Rule.lt 3 5, Rule.and 1 2, Rule.lt 3 1, Rule.ex 5 3, Rule.not 5, Rule.and 4 6, Rule.lt 5 2, Rule.ex 5 8, Rule.not 9, Rule.lt 4 5, Rule.ex 5 11, Rule.not 12, Rule.and 7 10, Rule.and 14 13, Rule.eq 1 3, Rule.lt 5 2, Rule.lt 4 5, Rule.and 17 18, Rule.lt 4 2, Rule.ex 5 19, Rule.not 21, Rule.and 20 22, Rule.and 16 23, Rule.or 15 24]

private def mask1 (n : ℕ) : ℕ := maskOf (n^5) fun t => decide (dig n t 5 < dig n t 1)

private theorem h1 {n : ℕ} (_hn : 0 < n) : Holds n (mask1 n) (fun t => dig n t 5 < dig n t 1) := ltH n 5 1

private def mask2 (n : ℕ) : ℕ := maskOf (n^5) fun t => decide (dig n t 3 < dig n t 5)

private theorem h2 {n : ℕ} (_hn : 0 < n) : Holds n (mask2 n) (fun t => dig n t 3 < dig n t 5) := ltH n 3 5

private def mask3 (n : ℕ) : ℕ := mask1 n &&& mask2 n

private theorem h3 {n : ℕ} (hn : 0 < n) : Holds n (mask3 n) (fun t => (dig n t 5 < dig n t 1) ∧ (dig n t 3 < dig n t 5)) := andH (h1 hn) (h2 hn)

private def mask4 (n : ℕ) : ℕ := maskOf (n^5) fun t => decide (dig n t 3 < dig n t 1)

private theorem h4 {n : ℕ} (_hn : 0 < n) : Holds n (mask4 n) (fun t => dig n t 3 < dig n t 1) := ltH n 3 1

private def mask5 (n : ℕ) : ℕ := existsMask n (mask3 n)

private theorem h5 {n : ℕ} (hn : 0 < n) : Holds n (mask5 n) (fun t => ∃ v < n, v < dig n t 1 ∧ dig n t 3 < v) := by
  intro t ht
  unfold mask5
  rw [(exH hn (h3 hn)) t ht]
  apply exists_congr
  intro v
  apply and_congr_right
  intro hv
  simp only [high hn ht hv,low hn ht (by decide : 1 ≤ 4),low hn ht (by decide : 3 ≤ 4)]

private def mask6 (n : ℕ) : ℕ := (2^(n^5)-1) ^^^ mask5 n

private theorem h6 {n : ℕ} (hn : 0 < n) : Holds n (mask6 n) (fun t => ¬ (∃ v < n, v < dig n t 1 ∧ dig n t 3 < v)) := notH (h5 hn)

private def mask7 (n : ℕ) : ℕ := mask4 n &&& mask6 n

private theorem h7 {n : ℕ} (hn : 0 < n) : Holds n (mask7 n) (fun t => (dig n t 3 < dig n t 1) ∧ (¬ (∃ v < n, v < dig n t 1 ∧ dig n t 3 < v))) := andH (h4 hn) (h6 hn)

private def mask8 (n : ℕ) : ℕ := maskOf (n^5) fun t => decide (dig n t 5 < dig n t 2)

private theorem h8 {n : ℕ} (_hn : 0 < n) : Holds n (mask8 n) (fun t => dig n t 5 < dig n t 2) := ltH n 5 2

private def mask9 (n : ℕ) : ℕ := existsMask n (mask8 n)

private theorem h9 {n : ℕ} (hn : 0 < n) : Holds n (mask9 n) (fun t => ∃ v < n, v < dig n t 2) := by
  intro t ht
  unfold mask9
  rw [(exH hn (h8 hn)) t ht]
  apply exists_congr
  intro v
  apply and_congr_right
  intro hv
  simp only [high hn ht hv,low hn ht (by decide : 2 ≤ 4)]

private def mask10 (n : ℕ) : ℕ := (2^(n^5)-1) ^^^ mask9 n

private theorem h10 {n : ℕ} (hn : 0 < n) : Holds n (mask10 n) (fun t => ¬ (∃ v < n, v < dig n t 2)) := notH (h9 hn)

private def mask11 (n : ℕ) : ℕ := maskOf (n^5) fun t => decide (dig n t 4 < dig n t 5)

private theorem h11 {n : ℕ} (_hn : 0 < n) : Holds n (mask11 n) (fun t => dig n t 4 < dig n t 5) := ltH n 4 5

private def mask12 (n : ℕ) : ℕ := existsMask n (mask11 n)

private theorem h12 {n : ℕ} (hn : 0 < n) : Holds n (mask12 n) (fun t => ∃ v < n, dig n t 4 < v) := by
  intro t ht
  unfold mask12
  rw [(exH hn (h11 hn)) t ht]
  apply exists_congr
  intro v
  apply and_congr_right
  intro hv
  simp only [high hn ht hv,low hn ht (by decide : 4 ≤ 4)]

private def mask13 (n : ℕ) : ℕ := (2^(n^5)-1) ^^^ mask12 n

private theorem h13 {n : ℕ} (hn : 0 < n) : Holds n (mask13 n) (fun t => ¬ (∃ v < n, dig n t 4 < v)) := notH (h12 hn)

private def mask14 (n : ℕ) : ℕ := mask7 n &&& mask10 n

private theorem h14 {n : ℕ} (hn : 0 < n) : Holds n (mask14 n) (fun t => ((dig n t 3 < dig n t 1) ∧ (¬ (∃ v < n, v < dig n t 1 ∧ dig n t 3 < v))) ∧ (¬ (∃ v < n, v < dig n t 2))) := andH (h7 hn) (h10 hn)

private def mask15 (n : ℕ) : ℕ := mask14 n &&& mask13 n

private theorem h15 {n : ℕ} (hn : 0 < n) : Holds n (mask15 n) (fun t => (((dig n t 3 < dig n t 1) ∧ (¬ (∃ v < n, v < dig n t 1 ∧ dig n t 3 < v))) ∧ (¬ (∃ v < n, v < dig n t 2))) ∧ (¬ (∃ v < n, dig n t 4 < v))) := andH (h14 hn) (h13 hn)

private def mask16 (n : ℕ) : ℕ := maskOf (n^5) fun t => dig n t 1 == dig n t 3

private theorem h16 {n : ℕ} (_hn : 0 < n) : Holds n (mask16 n) (fun t => dig n t 1 = dig n t 3) := eqH n 1 3

private def mask17 (n : ℕ) : ℕ := maskOf (n^5) fun t => decide (dig n t 5 < dig n t 2)

private theorem h17 {n : ℕ} (_hn : 0 < n) : Holds n (mask17 n) (fun t => dig n t 5 < dig n t 2) := ltH n 5 2

private def mask18 (n : ℕ) : ℕ := maskOf (n^5) fun t => decide (dig n t 4 < dig n t 5)

private theorem h18 {n : ℕ} (_hn : 0 < n) : Holds n (mask18 n) (fun t => dig n t 4 < dig n t 5) := ltH n 4 5

private def mask19 (n : ℕ) : ℕ := mask17 n &&& mask18 n

private theorem h19 {n : ℕ} (hn : 0 < n) : Holds n (mask19 n) (fun t => (dig n t 5 < dig n t 2) ∧ (dig n t 4 < dig n t 5)) := andH (h17 hn) (h18 hn)

private def mask20 (n : ℕ) : ℕ := maskOf (n^5) fun t => decide (dig n t 4 < dig n t 2)

private theorem h20 {n : ℕ} (_hn : 0 < n) : Holds n (mask20 n) (fun t => dig n t 4 < dig n t 2) := ltH n 4 2

private def mask21 (n : ℕ) : ℕ := existsMask n (mask19 n)

private theorem h21 {n : ℕ} (hn : 0 < n) : Holds n (mask21 n) (fun t => ∃ v < n, v < dig n t 2 ∧ dig n t 4 < v) := by
  intro t ht
  unfold mask21
  rw [(exH hn (h19 hn)) t ht]
  apply exists_congr
  intro v
  apply and_congr_right
  intro hv
  simp only [high hn ht hv,low hn ht (by decide : 2 ≤ 4),low hn ht (by decide : 4 ≤ 4)]

private def mask22 (n : ℕ) : ℕ := (2^(n^5)-1) ^^^ mask21 n

private theorem h22 {n : ℕ} (hn : 0 < n) : Holds n (mask22 n) (fun t => ¬ (∃ v < n, v < dig n t 2 ∧ dig n t 4 < v)) := notH (h21 hn)

private def mask23 (n : ℕ) : ℕ := mask20 n &&& mask22 n

private theorem h23 {n : ℕ} (hn : 0 < n) : Holds n (mask23 n) (fun t => (dig n t 4 < dig n t 2) ∧ (¬ (∃ v < n, v < dig n t 2 ∧ dig n t 4 < v))) := andH (h20 hn) (h22 hn)

private def mask24 (n : ℕ) : ℕ := mask16 n &&& mask23 n

private theorem h24 {n : ℕ} (hn : 0 < n) : Holds n (mask24 n) (fun t => (dig n t 1 = dig n t 3) ∧ ((dig n t 4 < dig n t 2) ∧ (¬ (∃ v < n, v < dig n t 2 ∧ dig n t 4 < v)))) := andH (h16 hn) (h23 hn)

private def mask25 (n : ℕ) : ℕ := mask15 n ||| mask24 n

private theorem h25 {n : ℕ} (hn : 0 < n) : Holds n (mask25 n) (fun t => ((((dig n t 3 < dig n t 1) ∧ (¬ (∃ v < n, v < dig n t 1 ∧ dig n t 3 < v))) ∧ (¬ (∃ v < n, v < dig n t 2))) ∧ (¬ (∃ v < n, dig n t 4 < v))) ∨ ((dig n t 1 = dig n t 3) ∧ ((dig n t 4 < dig n t 2) ∧ (¬ (∃ v < n, v < dig n t 2 ∧ dig n t 4 < v))))) := orH (h15 hn) (h24 hn)

private theorem read1 (n m : ℕ) (s : List ℕ) : evalRule n 5 m s [] (Rule.lt 5 1) = mask1 n := by
  unfold mask1
  simp only [evalRule]

private theorem read2 (n m : ℕ) (s : List ℕ) : evalRule n 5 m s [mask1 n] (Rule.lt 3 5) = mask2 n := by
  unfold mask2
  simp only [evalRule]

private theorem read3 (n m : ℕ) (s : List ℕ) : evalRule n 5 m s [mask1 n, mask2 n] (Rule.and 1 2) = mask3 n := by
  unfold mask3
  simp only [evalRule, getRel, Nat.reduceSub, List.getD_cons_zero, List.getD_cons_succ]

private theorem read4 (n m : ℕ) (s : List ℕ) : evalRule n 5 m s [mask1 n, mask2 n, mask3 n] (Rule.lt 3 1) = mask4 n := by
  unfold mask4
  simp only [evalRule]

private theorem read5 (n m : ℕ) (s : List ℕ) : evalRule n 5 m s [mask1 n, mask2 n, mask3 n, mask4 n] (Rule.ex 5 3) = mask5 n := by
  unfold mask5
  simp only [evalRule,getRel,Nat.reduceSub,List.getD_cons_zero,List.getD_cons_succ,existsMask]

private theorem read6 (n m : ℕ) (s : List ℕ) : evalRule n 5 m s [mask1 n, mask2 n, mask3 n, mask4 n, mask5 n] (Rule.not 5) = mask6 n := by
  unfold mask6
  simp only [evalRule, getRel, Nat.reduceSub, List.getD_cons_zero, List.getD_cons_succ]

private theorem read7 (n m : ℕ) (s : List ℕ) : evalRule n 5 m s [mask1 n, mask2 n, mask3 n, mask4 n, mask5 n, mask6 n] (Rule.and 4 6) = mask7 n := by
  unfold mask7
  simp only [evalRule, getRel, Nat.reduceSub, List.getD_cons_zero, List.getD_cons_succ]

private theorem read8 (n m : ℕ) (s : List ℕ) : evalRule n 5 m s [mask1 n, mask2 n, mask3 n, mask4 n, mask5 n, mask6 n, mask7 n] (Rule.lt 5 2) = mask8 n := by
  unfold mask8
  simp only [evalRule]

private theorem read9 (n m : ℕ) (s : List ℕ) : evalRule n 5 m s [mask1 n, mask2 n, mask3 n, mask4 n, mask5 n, mask6 n, mask7 n, mask8 n] (Rule.ex 5 8) = mask9 n := by
  unfold mask9
  simp only [evalRule,getRel,Nat.reduceSub,List.getD_cons_zero,List.getD_cons_succ,existsMask]

private theorem read10 (n m : ℕ) (s : List ℕ) : evalRule n 5 m s [mask1 n, mask2 n, mask3 n, mask4 n, mask5 n, mask6 n, mask7 n, mask8 n, mask9 n] (Rule.not 9) = mask10 n := by
  unfold mask10
  simp only [evalRule, getRel, Nat.reduceSub, List.getD_cons_zero, List.getD_cons_succ]

private theorem read11 (n m : ℕ) (s : List ℕ) : evalRule n 5 m s [mask1 n, mask2 n, mask3 n, mask4 n, mask5 n, mask6 n, mask7 n, mask8 n, mask9 n, mask10 n] (Rule.lt 4 5) = mask11 n := by
  unfold mask11
  simp only [evalRule]

private theorem read12 (n m : ℕ) (s : List ℕ) : evalRule n 5 m s [mask1 n, mask2 n, mask3 n, mask4 n, mask5 n, mask6 n, mask7 n, mask8 n, mask9 n, mask10 n, mask11 n] (Rule.ex 5 11) = mask12 n := by
  unfold mask12
  simp only [evalRule,getRel,Nat.reduceSub,List.getD_cons_zero,List.getD_cons_succ,existsMask]

private theorem read13 (n m : ℕ) (s : List ℕ) : evalRule n 5 m s [mask1 n, mask2 n, mask3 n, mask4 n, mask5 n, mask6 n, mask7 n, mask8 n, mask9 n, mask10 n, mask11 n, mask12 n] (Rule.not 12) = mask13 n := by
  unfold mask13
  simp only [evalRule, getRel, Nat.reduceSub, List.getD_cons_zero, List.getD_cons_succ]

private theorem read14 (n m : ℕ) (s : List ℕ) : evalRule n 5 m s [mask1 n, mask2 n, mask3 n, mask4 n, mask5 n, mask6 n, mask7 n, mask8 n, mask9 n, mask10 n, mask11 n, mask12 n, mask13 n] (Rule.and 7 10) = mask14 n := by
  unfold mask14
  simp only [evalRule, getRel, Nat.reduceSub, List.getD_cons_zero, List.getD_cons_succ]

private theorem read15 (n m : ℕ) (s : List ℕ) : evalRule n 5 m s [mask1 n, mask2 n, mask3 n, mask4 n, mask5 n, mask6 n, mask7 n, mask8 n, mask9 n, mask10 n, mask11 n, mask12 n, mask13 n, mask14 n] (Rule.and 14 13) = mask15 n := by
  unfold mask15
  simp only [evalRule, getRel, Nat.reduceSub, List.getD_cons_zero, List.getD_cons_succ]

private theorem read16 (n m : ℕ) (s : List ℕ) : evalRule n 5 m s [mask1 n, mask2 n, mask3 n, mask4 n, mask5 n, mask6 n, mask7 n, mask8 n, mask9 n, mask10 n, mask11 n, mask12 n, mask13 n, mask14 n, mask15 n] (Rule.eq 1 3) = mask16 n := by
  unfold mask16
  simp only [evalRule]

private theorem read17 (n m : ℕ) (s : List ℕ) : evalRule n 5 m s [mask1 n, mask2 n, mask3 n, mask4 n, mask5 n, mask6 n, mask7 n, mask8 n, mask9 n, mask10 n, mask11 n, mask12 n, mask13 n, mask14 n, mask15 n, mask16 n] (Rule.lt 5 2) = mask17 n := by
  unfold mask17
  simp only [evalRule]

private theorem read18 (n m : ℕ) (s : List ℕ) : evalRule n 5 m s [mask1 n, mask2 n, mask3 n, mask4 n, mask5 n, mask6 n, mask7 n, mask8 n, mask9 n, mask10 n, mask11 n, mask12 n, mask13 n, mask14 n, mask15 n, mask16 n, mask17 n] (Rule.lt 4 5) = mask18 n := by
  unfold mask18
  simp only [evalRule]

private theorem read19 (n m : ℕ) (s : List ℕ) : evalRule n 5 m s [mask1 n, mask2 n, mask3 n, mask4 n, mask5 n, mask6 n, mask7 n, mask8 n, mask9 n, mask10 n, mask11 n, mask12 n, mask13 n, mask14 n, mask15 n, mask16 n, mask17 n, mask18 n] (Rule.and 17 18) = mask19 n := by
  unfold mask19
  simp only [evalRule, getRel, Nat.reduceSub, List.getD_cons_zero, List.getD_cons_succ]

private theorem read20 (n m : ℕ) (s : List ℕ) : evalRule n 5 m s [mask1 n, mask2 n, mask3 n, mask4 n, mask5 n, mask6 n, mask7 n, mask8 n, mask9 n, mask10 n, mask11 n, mask12 n, mask13 n, mask14 n, mask15 n, mask16 n, mask17 n, mask18 n, mask19 n] (Rule.lt 4 2) = mask20 n := by
  unfold mask20
  simp only [evalRule]

private theorem read21 (n m : ℕ) (s : List ℕ) : evalRule n 5 m s [mask1 n, mask2 n, mask3 n, mask4 n, mask5 n, mask6 n, mask7 n, mask8 n, mask9 n, mask10 n, mask11 n, mask12 n, mask13 n, mask14 n, mask15 n, mask16 n, mask17 n, mask18 n, mask19 n, mask20 n] (Rule.ex 5 19) = mask21 n := by
  unfold mask21
  simp only [evalRule,getRel,Nat.reduceSub,List.getD_cons_zero,List.getD_cons_succ,existsMask]

private theorem read22 (n m : ℕ) (s : List ℕ) : evalRule n 5 m s [mask1 n, mask2 n, mask3 n, mask4 n, mask5 n, mask6 n, mask7 n, mask8 n, mask9 n, mask10 n, mask11 n, mask12 n, mask13 n, mask14 n, mask15 n, mask16 n, mask17 n, mask18 n, mask19 n, mask20 n, mask21 n] (Rule.not 21) = mask22 n := by
  unfold mask22
  simp only [evalRule, getRel, Nat.reduceSub, List.getD_cons_zero, List.getD_cons_succ]

private theorem read23 (n m : ℕ) (s : List ℕ) : evalRule n 5 m s [mask1 n, mask2 n, mask3 n, mask4 n, mask5 n, mask6 n, mask7 n, mask8 n, mask9 n, mask10 n, mask11 n, mask12 n, mask13 n, mask14 n, mask15 n, mask16 n, mask17 n, mask18 n, mask19 n, mask20 n, mask21 n, mask22 n] (Rule.and 20 22) = mask23 n := by
  unfold mask23
  simp only [evalRule, getRel, Nat.reduceSub, List.getD_cons_zero, List.getD_cons_succ]

private theorem read24 (n m : ℕ) (s : List ℕ) : evalRule n 5 m s [mask1 n, mask2 n, mask3 n, mask4 n, mask5 n, mask6 n, mask7 n, mask8 n, mask9 n, mask10 n, mask11 n, mask12 n, mask13 n, mask14 n, mask15 n, mask16 n, mask17 n, mask18 n, mask19 n, mask20 n, mask21 n, mask22 n, mask23 n] (Rule.and 16 23) = mask24 n := by
  unfold mask24
  simp only [evalRule, getRel, Nat.reduceSub, List.getD_cons_zero, List.getD_cons_succ]

private theorem read25 (n m : ℕ) (s : List ℕ) : evalRule n 5 m s [mask1 n, mask2 n, mask3 n, mask4 n, mask5 n, mask6 n, mask7 n, mask8 n, mask9 n, mask10 n, mask11 n, mask12 n, mask13 n, mask14 n, mask15 n, mask16 n, mask17 n, mask18 n, mask19 n, mask20 n, mask21 n, mask22 n, mask23 n, mask24 n] (Rule.or 15 24) = mask25 n := by
  unfold mask25
  simp only [evalRule, getRel, Nat.reduceSub, List.getD_cons_zero, List.getD_cons_succ]

private def validRun (n m : ℕ) (s : List ℕ) : List ℕ → List Rule → List ℕ → Prop
  | _, [], [] => True
  | cur, r :: rs, w :: ws => evalRule n 5 m s cur r = w ∧ validRun n m s (cur ++ [w]) rs ws
  | _, _, _ => False

private theorem run_eq (n m : ℕ) (s cur : List ℕ) (rs : List Rule) (ws : List ℕ)
    (ok : validRun n m s cur rs ws) :
    rs.foldl (fun c r => c ++ [evalRule n 5 m s c r]) cur = cur ++ ws := by
  induction rs generalizing cur ws with
  | nil => cases ws with
           | nil => simp
           | cons _ _ => exact False.elim ok
  | cons r rs ih =>
    cases ws with
    | nil => exact False.elim ok
    | cons w ws =>
      obtain ⟨h,rest⟩ := ok
      rw [List.foldl_cons,h,ih (cur ++ [w]) ws rest]
      simp

private def values (n : ℕ) : List ℕ := [mask1 n, mask2 n, mask3 n, mask4 n, mask5 n, mask6 n, mask7 n, mask8 n, mask9 n, mask10 n, mask11 n, mask12 n, mask13 n, mask14 n, mask15 n, mask16 n, mask17 n, mask18 n, mask19 n, mask20 n, mask21 n, mask22 n, mask23 n, mask24 n, mask25 n]

set_option maxRecDepth 2048 in
private theorem oneRound (n m : ℕ) (s : List ℕ) : round n 5 m rules s = values n := by
  have ok : validRun n m s [] rules (values n) := by
    simp only [rules,values,validRun,List.nil_append,List.cons_append]
    exact ⟨read1 n m s, read2 n m s, read3 n m s, read4 n m s, read5 n m s, read6 n m s, read7 n m s, read8 n m s, read9 n m s, read10 n m s, read11 n m s, read12 n m s, read13 n m s, read14 n m s, read15 n m s, read16 n m s, read17 n m s, read18 n m s, read19 n m s, read20 n m s, read21 n m s, read22 n m s, read23 n m s, read24 n m s, read25 n m s,True.intro⟩
  exact run_eq n m s [] rules (values n) ok

private theorem rounds (n m k : ℕ) (s : List ℕ) :
    getRel (iter n 5 m rules (k+1) s) 25 = mask25 n := by
  induction k generalizing s with
  | zero =>
    change getRel (round n 5 m rules s) 25 = mask25 n
    rw [oneRound]
    rfl
  | succ k ih => exact ih (round n 5 m rules s)


private theorem arithmetic {n a b c d : ℕ} (ha : a<n) (hb : b<n) (hc : c<n) (hd : d<n) :

    (((((c < a) ∧ (¬ (∃ v < n, v < a ∧ c < v))) ∧ (¬ (∃ v < n, v < b))) ∧ (¬ (∃ v < n, d < v))) ∨ ((a = c) ∧ ((d < b) ∧ (¬ (∃ v < n, v < b ∧ d < v))))) ↔
    (n-1-c)*n+(n-1-d)=(n-1-a)*n+(n-1-b)+1 := by

  have minD : (¬ ∃ v < n, v < b) ↔ b=0 := by
    constructor
    · intro h
      by_contra ne
      exact h ⟨0,by omega,by omega⟩
    · rintro rfl ⟨v,_,hv⟩
      omega
  have maxD : (¬ ∃ v < n, d < v) ↔ d=n-1 := by
    constructor
    · intro h
      by_contra ne
      exact h ⟨d+1,by omega,by omega⟩
    · rintro h ⟨v,hv,hv'⟩
      omega
  have g1 : (c<a ∧ ¬ ∃ v<n, v<a ∧ c<v) ↔ a=c+1 := by simpa only [and_comm] using gap (a := c) ha
  have g2 : (d<b ∧ ¬ ∃ v<n, v<b ∧ d<v) ↔ b=d+1 := by
    simpa only [and_comm] using gap (a := d) hb
  rw [minD,maxD,g1,g2]
  rw [←reversed ha hb hc hd]
  tauto
end PEqualNP.Outside.L_lib_24883





theorem PEqualNP.Outside.L_lib_24883 : (∀ n m k : ℕ, 1 ≤ n → 1 ≤ k →
  let T : List PEqualNP.UniformTemplate.Rule := [PEqualNP.UniformTemplate.Rule.lt 5 1, PEqualNP.UniformTemplate.Rule.lt 3 5, PEqualNP.UniformTemplate.Rule.and 1 2, PEqualNP.UniformTemplate.Rule.lt 3 1, PEqualNP.UniformTemplate.Rule.ex 5 3, PEqualNP.UniformTemplate.Rule.not 5, PEqualNP.UniformTemplate.Rule.and 4 6, PEqualNP.UniformTemplate.Rule.lt 5 2, PEqualNP.UniformTemplate.Rule.ex 5 8, PEqualNP.UniformTemplate.Rule.not 9, PEqualNP.UniformTemplate.Rule.lt 4 5, PEqualNP.UniformTemplate.Rule.ex 5 11, PEqualNP.UniformTemplate.Rule.not 12, PEqualNP.UniformTemplate.Rule.and 7 10, PEqualNP.UniformTemplate.Rule.and 14 13, PEqualNP.UniformTemplate.Rule.eq 1 3, PEqualNP.UniformTemplate.Rule.lt 5 2, PEqualNP.UniformTemplate.Rule.lt 4 5, PEqualNP.UniformTemplate.Rule.and 17 18, PEqualNP.UniformTemplate.Rule.lt 4 2, PEqualNP.UniformTemplate.Rule.ex 5 19, PEqualNP.UniformTemplate.Rule.not 21, PEqualNP.UniformTemplate.Rule.and 20 22, PEqualNP.UniformTemplate.Rule.and 16 23, PEqualNP.UniformTemplate.Rule.or 15 24]
  let s : List ℕ := PEqualNP.UniformTemplate.iter n 5 m T k (T.map fun _ => 0)
  ∀ t : ℕ, t < n ^ 5 →
    (Nat.testBit (PEqualNP.UniformTemplate.getRel s 25) t = true ↔ (n - 1 - PEqualNP.UniformTemplate.dig n t 3) * n + (n - 1 - PEqualNP.UniformTemplate.dig n t 4) = (n - 1 - PEqualNP.UniformTemplate.dig n t 1) * n + (n - 1 - PEqualNP.UniformTemplate.dig n t 2) + 1)) := by
  intro n m k hn hk
  change ∀ t < n^5, (PEqualNP.UniformTemplate.getRel (PEqualNP.UniformTemplate.iter n 5 m PEqualNP.Outside.L_lib_24883.rules k _) 25).testBit t = true ↔ _
  obtain ⟨j,rfl⟩ : ∃ j, k = j+1 := ⟨k-1,by omega⟩
  rw [PEqualNP.Outside.L_lib_24883.rounds]
  intro t ht
  rw [(PEqualNP.Outside.L_lib_24883.h25 (by omega : 0<n)) t ht]
  apply PEqualNP.Outside.L_lib_24883.arithmetic <;> exact Nat.mod_lt _ (by omega)
