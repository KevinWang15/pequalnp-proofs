import PEqualNP.Defs
namespace PEqualNP.Outside.L_meta_139307_aux
namespace CliqueCov
open Finset PEqualNP.CircuitLowerBounds
def ones {n : ℕ} (x : Fin n → Bool) : Finset (Fin n) := univ.filter fun i => x i
def weight {n : ℕ} (x : Fin n → Bool) : Fin (n+1) :=
  ⟨(ones x).card, Nat.lt_succ_of_le (by simpa using (Finset.card_le_univ (ones x)))⟩
def negativePin {n : ℕ} (k : ℕ) (i : Fin n) (x : Fin n → Bool) : Bool :=
  decide (k ≤ ((ones x).erase i).card)
theorem negativePin_correct {n : ℕ} (i : Fin n) (x : Fin n → Bool) :
    negativePin (weight x).val i x = !(x i) := by
  have eq : i ∈ ones x ↔ x i = true := by simp [ones]
  cases hx : x i with
  | false =>
    have no : i ∉ ones x := by simp [eq, hx]
    simp [negativePin,weight,Finset.erase_eq_of_notMem no]
  | true =>
    have yes := eq.mpr hx
    have hp : 0 < (ones x).card := card_pos.mpr ⟨i,yes⟩
    have hn : ¬ (ones x).card ≤ ((ones x).erase i).card := by
      rw [card_erase_of_mem yes]; omega
    change decide ((ones x).card ≤ ((ones x).erase i).card) = false
    exact decide_eq_false hn
theorem ones_subset {n : ℕ} {x y : Fin n → Bool} (le : x ≤ y) : ones x ⊆ ones y := by
  intro i hi
  have hx : x i = true := by simpa [ones] using hi
  have h := le i
  simp [ones]
  cases hy : y i with
  | true => rfl
  | false => rw [hx,hy] at h; exact False.elim ((by decide : ¬ true ≤ false) h)
theorem negativePin_mono {n : ℕ} (k : ℕ) (i : Fin n) :
    Monotone (negativePin k i) := by
  intro x y le
  have h := card_le_card (Finset.erase_subset_erase i (ones_subset le))
  unfold negativePin
  by_cases hx : k ≤ ((ones x).erase i).card
  · simp [hx, hx.trans h]
  · simp [hx]
def posGate (op : GateOp) (a b : List Bool) : Bool :=
  match op with
  | .and => a.all id
  | .or => a.any id
  | .not => b.headD true
  | _ => false
def negGate (op : GateOp) (a b : List Bool) : Bool :=
  match op with
  | .and => b.any id
  | .or => b.all id
  | .not => a.headD false
  | _ => false
theorem rails_correct (op : GateOp) (a : List Bool)
    (basis : op = .and ∨ op = .or ∨ op = .not) :
    posGate op a (a.map Bool.not) = op.eval a ∧
    negGate op a (a.map Bool.not) = !(op.eval a) := by
  rcases basis with rfl | rfl | rfl
  · induction a with
    | nil => decide
    | cons x xs ih =>
      obtain ⟨_,ih⟩ := ih
      cases x <;> simp_all [posGate,negGate,GateOp.eval]
  · induction a with
    | nil => decide
    | cons x xs ih =>
      obtain ⟨_,ih⟩ := ih
      cases x <;> simp_all [posGate,negGate,GateOp.eval]
  · cases a <;> simp [posGate,negGate,GateOp.eval]
end CliqueCov
namespace CliqueCov
open PEqualNP.CircuitLowerBounds PEqualNP.MetaComplexity
abbrev Bits (n : ℕ) := Fin n → Bool
def wires {n : ℕ} (G : List Gate) (x : Bits n) := (Circuit.mk G 0).wires (List.ofFn x)
def Good (G : List Gate) := Monotone2 (Circuit.mk G 0)
def Holds {n : ℕ} (G : List Gate) (f : Bits n → Bool) : Prop :=
  ∃ i < n+G.length, ∀ x, (wires G x).getD i false = f x
theorem wires_length {n : ℕ} (G : List Gate) (x : Bits n) :
    (wires G x).length = n+G.length := by
  induction G using List.reverseRecOn with
  | nil => simp [wires,Circuit.wires]
  | append_singleton G g ih =>
    simp only [wires,Circuit.wires] at ih ⊢
    simp only [List.getD_eq_getElem?_getD] at ih
    simp [List.foldl_append,ih,Nat.add_assoc]
theorem wires_snoc {n : ℕ} (G : List Gate) (g : Gate) (x : Bits n) :
    wires (G++[g]) x = wires G x ++ [g.op.eval (g.inputs.map fun i => (wires G x).getD i false)] := by
  simp [wires,Circuit.wires,List.foldl_append]
theorem keep_one {n : ℕ} {G : List Gate} {f : Bits n → Bool} (h : Holds G f) (g : Gate) : Holds (G++[g]) f := by
  obtain ⟨i,hi,ok⟩ := h
  refine ⟨i,by simp; omega,fun x => ?_⟩
  rw [wires_snoc,List.getD_append]
  · exact ok x
  · rwa [wires_length]
theorem keep {n : ℕ} {G H : List Gate} {f : Bits n → Bool} (h : Holds G f)
    (pref : G <+: H) : Holds H f := by
  obtain ⟨S,rfl⟩ := pref
  induction S using List.reverseRecOn with
  | nil => simpa using h
  | append_singleton S g ih => simpa [List.append_assoc] using keep_one ih g
theorem new_wire {n : ℕ} (G : List Gate) (g : Gate) :
    Holds (G++[g]) (fun x : Bits n => g.op.eval (g.inputs.map fun i => (wires G x).getD i false)) := by
  refine ⟨n+G.length,by simp,fun x => ?_⟩
  rw [wires_snoc,List.getD_append_right _ _ _ _ (by simp [wires_length])]
  simp [wires_length]
theorem good_snoc {G : List Gate} (good : Good G) (g : Gate)
    (basis : g.op = .and ∨ g.op = .or) (two : g.inputs.length ≤ 2) : Good (G++[g]) := by
  intro h hh
  rcases List.mem_append.mp hh with old | new
  · exact good h old
  · have eq : h = g := by simpa using new
    subst h
    exact ⟨by simpa using basis,two⟩
theorem combine {n : ℕ} {G : List Gate} {f h : Bits n → Bool} (good : Good G)
    (a : Holds G f) (b : Holds G h) (op : Bool) :
    ∃ H, G <+: H ∧ Good H ∧ H.length = G.length+1 ∧
      Holds H (fun x => if op then f x || h x else f x && h x) := by
  obtain ⟨i,_,hi⟩ := a
  obtain ⟨j,_,hj⟩ := b
  let g : Gate := ⟨if op then .or else .and,[i,j]⟩
  refine ⟨G++[g],⟨[g],rfl⟩,good_snoc good g (by cases op <;> simp [g]) (by simp [g]), by simp, ?_⟩
  have eq : (fun x : Bits n => g.op.eval (g.inputs.map fun i => (wires G x).getD i false)) =
      (fun x => if op then f x || h x else f x && h x) := by
    funext x
    simp only [List.getD_eq_getElem?_getD] at hi hj
    cases op <;> simp [g,GateOp.eval,hi,hj]
  rw [← eq]; exact new_wire G g
end CliqueCov
namespace CliqueCov
open PEqualNP.CircuitLowerBounds PEqualNP.MetaComplexity
def hits {n : ℕ} (L : List (Fin n)) (x : Bits n) : ℕ :=
  (L.filter (fun i => x i)).length
def above {n : ℕ} (L : List (Fin n)) (k : ℕ) : Bits n → Bool :=
  fun x => decide (k ≤ hits L x)
theorem above_cons {n : ℕ} (L : List (Fin n)) (a : Fin n) (k : ℕ) (x : Bits n) :
    above (a::L) (k+1) x = (above L (k+1) x || (x a && above L k x)) := by
  cases hx : x a
  · simp [above,hits,List.filter_cons,hx]
  · have absorb (b : ℕ) : decide (k ≤ b) = (decide (k < b) || decide (k ≤ b)) := by
      by_cases h : k ≤ b
      · simp [h]
      · have h' : ¬ k < b := by omega
        simp [h,h']
    simp [above,hits,hx]
    exact absorb (hits L x)
theorem raw_hold {n : ℕ} (G : List Gate) (a : Fin n) : Holds G (fun x => x a) := by
  apply keep (G := ([] : List Gate)) (H := G) _ List.nil_prefix
  refine ⟨a.val,by simpa using a.isLt,?_⟩
  intro x
  simp [wires,Circuit.wires,List.getD_eq_getElem?_getD,a.isLt]
def initG : List Gate := [⟨.and,[]⟩,⟨.or,[]⟩]
theorem initGood : Good initG := by
  intro g h
  simp only [initG,List.mem_cons,List.not_mem_nil,or_false] at h
  rcases h with rfl | rfl <;> simp
theorem init_true {n : ℕ} : Holds initG (fun _ : Bits n => true) := by
  apply keep_one (G := [⟨.and,[]⟩])
  exact new_wire [] ⟨.and,[]⟩
theorem init_false {n : ℕ} : Holds initG (fun _ : Bits n => false) :=
  new_wire [⟨.and,[]⟩] ⟨.or,[]⟩
theorem addRow {n bound : ℕ} (L : List (Fin n)) (a : Fin n) {G : List Gate} (good : Good G)
    (old : ∀ k ≤ bound, Holds G (above L k)) (m : ℕ) (hm : m ≤ bound) :
    ∃ H, G <+: H ∧ Good H ∧ H.length ≤ G.length + 2*m ∧ ∀ k ≤ m, Holds H (above (a::L) k) := by
  induction m with
  | zero =>
    refine ⟨G,List.prefix_refl _,good,by simp,?_⟩
    intro k hk
    obtain rfl := Nat.eq_zero_of_le_zero hk
    have eq : above (a::L) 0 = above L 0 := by funext x; simp [above]
    rw [eq]; exact old 0 (Nat.zero_le _)
  | succ m ih =>
    obtain ⟨H,pH,Hgood,Hlen,Hout⟩ := ih (by omega)
    obtain ⟨J,pJ,Jgood,Jlen,Jout⟩ := combine Hgood (raw_hold H a)
      (keep (old m (by omega)) pH) false
    obtain ⟨K,pK,Kgood,Klen,Kout⟩ := combine Jgood
      (keep (old (m+1) hm) (pH.trans pJ)) Jout true
    refine ⟨K, pH.trans (pJ.trans pK),Kgood,by omega,?_⟩
    intro k hk
    by_cases small : k ≤ m
    · exact keep (Hout k small) (pJ.trans pK)
    · have eq : k = m+1 := by omega
      subst k
      have eqFun : above (a::L) (m+1) =
          (fun x => above L (m+1) x || (x a && above L m x)) := funext (above_cons L a m)
      rw [eqFun]
      exact Kout
theorem all_thresholds {n : ℕ} (L : List (Fin n)) (bound : ℕ) :
    ∃ G, Good G ∧ G.length ≤ 2+2*bound*L.length ∧ ∀ k ≤ bound, Holds G (above L k) := by
  induction L with
  | nil =>
    refine ⟨initG,initGood,by simp [initG],?_⟩
    intro k _
    cases k with
    | zero =>
      rw [show above ([] : List (Fin n)) 0 = (fun _ => true) by funext x; simp [above]]
      exact init_true
    | succ k =>
      rw [show above ([] : List (Fin n)) (k+1) = (fun _ => false) by funext x; simp [above,hits]]
      exact init_false
  | cons a L ih =>
    obtain ⟨G,good,len,out⟩ := ih
    obtain ⟨H,_,Hgood,Hlen,Hout⟩ := addRow L a good out bound (le_refl _)
    refine ⟨H,Hgood,?_,Hout⟩
    simp only [List.length_cons,Nat.mul_succ]
    omega
end CliqueCov
namespace CliqueCov
open Finset PEqualNP.CircuitLowerBounds PEqualNP.MetaComplexity
theorem extendThresholds {n : ℕ} (L : List (Fin n)) (b : ℕ) (G : List Gate)
    (ok : Good G) (init : initG <+: G) :
    ∃ H, G <+: H ∧ Good H ∧ H.length ≤ G.length+2*b*L.length ∧ ∀ k ≤ b, Holds H (above L k) := by
  induction L with
  | nil =>
    refine ⟨G, List.prefix_refl _, ok,by simp,?_⟩
    intro k _
    cases k with
    | zero =>
      rw [show above ([] : List (Fin n)) 0 = (fun _ => true) by funext x; simp [above]]
      exact keep init_true init
    | succ k =>
      rw [show above ([] : List (Fin n)) (k+1) = (fun _ => false) by funext x; simp [above,hits]]
      exact keep init_false init
  | cons a L ih =>
    obtain ⟨P,pP,gP,len,old⟩ := ih
    obtain ⟨H,pH,gH,cost,out⟩ := addRow L a gP old b (le_refl _)
    refine ⟨H,pP.trans pH,gH,?_,out⟩
    simp only [List.length_cons,Nat.mul_succ]; omega
def bank {n : ℕ} (S : Finset (Fin n)) : List (Fin n) := (List.finRange n).filter (· ∈ S)
theorem bank_bits {n : ℕ} (S : Finset (Fin n)) (x : Bits n) :
    hits (bank S) x = (S ∩ ones x).card := by
  unfold hits bank
  rw [← List.toFinset_card_of_nodup (((List.nodup_finRange n).filter _).filter _)]
  congr 1
  ext i
  simp [ones, List.mem_finRange, and_comm]
theorem bank_length {n : ℕ} (S : Finset (Fin n)) : (bank S).length ≤ n := by
  unfold bank
  exact (List.length_filter_le _ _).trans (by simp)
theorem prep_neg {n : ℕ} (k : ℕ) (L : List (Fin n)) (hk : k ≤ n) :
    ∃ G, initG <+: G ∧ Good G ∧ G.length ≤ 2+2*n*n*L.length ∧
      ∀ i ∈ L, Holds G (negativePin k i) := by
  induction L with
  | nil => exact ⟨initG,List.prefix_refl _,initGood,by simp [initG],by simp⟩
  | cons a L ih =>
    obtain ⟨G,pG,gG,len,pre⟩ := ih
    let S := (univ : Finset (Fin n)).erase a
    obtain ⟨H,pH,gH,clen,allT⟩ := extendThresholds (bank S) n G gG pG
    refine ⟨H,pG.trans pH,gH,?_,?_⟩
    · have le := Nat.mul_le_mul_left (2*n) (bank_length S)
      simp only [List.length_cons,Nat.mul_succ]; omega
    · intro i hi
      rcases List.mem_cons.mp hi with same | old
      · subst i
        have eq : above (bank S) k = negativePin k a := by
          funext x
          unfold above negativePin
          rw [bank_bits]
          have hs : S ∩ ones x = (ones x).erase a := by ext i; simp [S, and_comm]
          rw [hs]
        rw [← eq]; exact allT k hk
      · exact keep (pre i old) pH
end CliqueCov
namespace CliqueCov
open PEqualNP.CircuitLowerBounds PEqualNP.MetaComplexity
def localWire {n : ℕ} (G : List Gate) (k : Fin (n+1)) (f : Bits n → Bool) : Prop :=
  ∃ g, Holds G g ∧ ∀ x, weight x = k → g x = f x
def pairWire {n : ℕ} (G : List Gate) (k : Fin (n+1)) (f : Bits n → Bool) :=
  localWire G k f ∧ localWire G k (fun x => !(f x))
theorem local_keep {n : ℕ} {G H : List Gate} {k : Fin (n+1)} {f : Bits n → Bool}
    (h : localWire G k f) (p : G <+: H) : localWire H k f := by
  obtain ⟨f',v,eq⟩ := h; exact ⟨f', keep v p, eq⟩
theorem pair_keep {n : ℕ} {G H : List Gate} {k : Fin (n+1)} {f : Bits n → Bool}
    (h : pairWire G k f) (p : G <+: H) : pairWire H k f :=
  ⟨local_keep h.1 p,local_keep h.2 p⟩
theorem pair_not {n : ℕ} {G : List Gate} {k : Fin (n+1)} {f : Bits n → Bool}
    (h : pairWire G k f) : pairWire G k (fun x => !(f x)) := by
  refine ⟨h.2,?_⟩
  simpa only [Bool.not_not] using h.1
theorem local_combine {n : ℕ} {G : List Gate} {k : Fin (n+1)} {f h : Bits n → Bool}
    (ok : Good G) (a : localWire G k f) (b : localWire G k h) (op : Bool) :
    ∃ H, G <+: H ∧ Good H ∧ H.length = G.length+1 ∧
      localWire H k (fun x => if op then f x || h x else f x && h x) := by
  obtain ⟨u,ru,hu⟩ := a
  obtain ⟨v,rv,hv⟩ := b
  obtain ⟨H,pH,hH,len,wire⟩ := combine ok ru rv op
  exact ⟨H,pH,hH,len,_,wire,fun x eq => by rw [hu x eq,hv x eq]⟩
theorem pair_combine {n : ℕ} {G : List Gate} {k : Fin (n+1)} {f h : Bits n → Bool}
    (ok : Good G) (a : pairWire G k f) (b : pairWire G k h) (op : Bool) :
    ∃ H, G <+: H ∧ Good H ∧ H.length = G.length+2 ∧
      pairWire H k (fun x => if op then f x || h x else f x && h x) := by
  obtain ⟨I,pI,gI,nI,rI⟩ := local_combine ok a.1 b.1 op
  obtain ⟨J,pJ,gJ,nJ,rJ⟩ := local_combine gI (local_keep a.2 pI) (local_keep b.2 pI) (!op)
  refine ⟨J,pI.trans pJ,gJ,by omega,local_keep rI pJ,?_⟩
  cases op <;> simpa only [Bool.false_eq_true,if_false,Bool.not_false,Bool.not_true,if_true,
    Bool.not_and,Bool.not_or] using rJ
theorem local_constant {n : ℕ} {G : List Gate} (k : Fin (n+1)) (p : initG <+: G) (b : Bool) :
    localWire G k (fun _ => b) := by
  refine ⟨_,?_,fun _ _ => rfl⟩
  cases b
  · exact keep init_false p
  · exact keep init_true p
theorem pair_constant {n : ℕ} {G : List Gate} (k : Fin (n+1)) (p : initG <+: G) (b : Bool) :
    pairWire G k (fun _ => b) := ⟨local_constant k p b,local_constant k p (!b)⟩
end CliqueCov
namespace CliqueCov
open PEqualNP.CircuitLowerBounds PEqualNP.MetaComplexity
theorem eval_pair {n : ℕ} {G : List Gate} (k : Fin (n+1)) (ok : Good G) (init : initG <+: G)
    (f : ℕ → Bits n → Bool) (w : ∀ i, pairWire G k (f i))
    (op : GateOp) (L : List ℕ)
    (basis : op = .and ∨ op = .or ∨ op = .not) (bound : L.length ≤ 2) :
    ∃ H, G <+: H ∧ Good H ∧ H.length ≤ G.length+2 ∧
      pairWire H k (fun x => op.eval (L.map fun i => f i x)) := by
  have stay (g : Bits n → Bool) (hg : pairWire G k g) :
      ∃ H, G <+: H ∧ Good H ∧ H.length ≤ G.length+2 ∧ pairWire H k g :=
    ⟨G,List.prefix_refl _,ok,by omega,hg⟩
  have two (i j : ℕ) (b : Bool) :
      ∃ H, G <+: H ∧ Good H ∧ H.length ≤ G.length+2 ∧
        pairWire H k (fun x => if b then f i x || f j x else f i x && f j x) := by
    obtain ⟨H,h,g,sz,w⟩ := pair_combine ok (w i) (w j) b
    exact ⟨H,h,g,sz.le,w⟩
  rcases basis with rfl | rfl | rfl
  · cases L with
    | nil => exact stay _ (pair_constant k init true)
    | cons i tail =>
      cases tail with
      | nil => simpa [GateOp.eval] using stay _ (w i)
      | cons j tail =>
        cases tail with
        | nil => simpa [GateOp.eval] using two i j false
        | cons a tl => simp at bound
  · cases L with
    | nil => exact stay _ (pair_constant k init false)
    | cons i tail =>
      cases tail with
      | nil => simpa [GateOp.eval] using stay _ (w i)
      | cons j tail =>
        cases tail with
        | nil => simpa [GateOp.eval] using two i j true
        | cons a tl => simp at bound
  · cases L with
    | nil => exact stay _ (pair_constant k init true)
    | cons i tail => exact stay _ (pair_not (w i))
end CliqueCov
namespace CliqueCov
open PEqualNP.CircuitLowerBounds PEqualNP.MetaComplexity
theorem run_pairs {n : ℕ} (k : Fin (n+1)) (G₀ : List Gate) (ok : Good G₀)
    (hinit : initG <+: G₀) (pins : ∀ i : Fin n, Holds G₀ (negativePin k i))
    (S : List Gate) (basis : FanInTwo (Circuit.mk S 0)) :
    ∃ H, G₀ <+: H ∧ Good H ∧ H.length ≤ G₀.length + 2*S.length ∧
      ∀ i : ℕ, pairWire H k (fun x => (wires S x).getD i false) := by
  induction S using List.reverseRecOn with
  | nil =>
    refine ⟨G₀,List.prefix_refl _,ok,by simp,?_⟩
    intro i
    by_cases hi : i < n
    · let j : Fin n := ⟨i,hi⟩
      have eq : (fun x : Bits n => (wires [] x).getD i false) = fun x => x j := by
        funext x; simp [wires,Circuit.wires,List.getD_eq_getElem?_getD,j,hi]
      rw [eq]
      refine ⟨⟨_,raw_hold G₀ j,fun _ _ => rfl⟩,_,pins j,?_⟩
      intro x h
      rw [← h]; exact negativePin_correct j x
    · have eq : (fun x : Bits n => (wires [] x).getD i false) = fun _ => false := by
        funext x; apply List.getD_eq_default; simp [wires_length]; omega
      rw [eq]; exact pair_constant k hinit false
  | append_singleton S g ih =>
    have pre : FanInTwo (Circuit.mk S 0) := fun h hh => basis h (List.mem_append_left _ hh)
    obtain ⟨G,pG,gG,len,pairs⟩ := ih pre
    have gOk := basis g (by simp)
    let v : ℕ → Bits n → Bool := fun i x => (wires S x).getD i false
    obtain ⟨H,pH,gH,nH,last⟩ := eval_pair k gG (hinit.trans pG) v pairs g.op g.inputs
      (by simpa only [Set.mem_insert_iff,Set.mem_singleton_iff] using gOk.1) gOk.2
    refine ⟨H,pG.trans pH,gH,by simp; omega,?_⟩
    intro i
    by_cases old : i < n + S.length
    · have eq : (fun x : Bits n => (wires (S++[g]) x).getD i false) = v i := by
        funext x; rw [wires_snoc,List.getD_append]; rwa [wires_length]
      rw [eq]; exact pair_keep (pairs i) pH
    · by_cases here : i = n+S.length
      · subst i
        have eq : (fun x : Bits n => (wires (S++[g]) x).getD (n+S.length) false) =
            (fun x => g.op.eval (g.inputs.map (fun j => v j x))) := by
          funext x
          rw [wires_snoc,List.getD_append_right _ _ _ _ (by simp [wires_length])]
          simp [wires_length,v]
        rw [eq]; exact last
      · have eq : (fun x : Bits n => (wires (S++[g]) x).getD i false) = fun _ => false := by
          funext x; apply List.getD_eq_default; rw [wires_length]; simp; omega
        rw [eq]; exact pair_constant k (hinit.trans (pG.trans pH)) false
end CliqueCov
namespace CliqueCov
open PEqualNP.CircuitLowerBounds
def computes {n : ℕ} (C : Circuit) : (Fin n → Bool) → Bool := fun x => C.eval (List.ofFn x)
end CliqueCov
namespace CliqueCov
open Finset PEqualNP.CircuitLowerBounds PEqualNP.MetaComplexity
def budget (n s : ℕ) := 2+2*n*n*n+2*s+2*(n+1)*n+1
theorem realize {n : ℕ} {G : List Gate} {f : Bits n → Bool} (g : Good G) (h : Holds G f) :
    ∃ C : Circuit, Monotone2 C ∧ C.size = G.length ∧ computes C = f := by
  obtain ⟨i,_,hi⟩ := h
  exact ⟨⟨G,i⟩,g,rfl,funext hi⟩
theorem compileLayer {n : ℕ} (C : Circuit) (basis : FanInTwo C) (i : Fin (n+1)) :
    ∃ (h : Bits n → Bool) (A B : Circuit),
      (∀ x, weight x = i → h x = computes C x) ∧
      (∀ x, computes A x = (h x && decide (i ≤ weight x))) ∧
      (∀ x, computes B x = (h x && decide (i < weight x))) ∧
      (Monotone2 A ∧ A.size ≤ budget n C.size) ∧
      (Monotone2 B ∧ B.size ≤ budget n C.size) := by
  obtain ⟨G,pG,gG,nG,pins⟩ := prep_neg i.val (List.finRange n) (by omega)
  obtain ⟨H,pH,gH,nH,allW⟩ := run_pairs i G gG pG (fun j => pins j (List.mem_finRange _))
    C.gates basis
  obtain ⟨h,hw,on⟩ := (allW C.output).1
  let full := bank (univ : Finset (Fin n))
  obtain ⟨J,pJ,gJ,nJ,allT⟩ := extendThresholds full (n+1) H gH (pG.trans pH)
  have hwJ := keep hw pJ
  obtain ⟨U,_,gU,nU,wu⟩ := combine gJ hwJ (allT i.val (by omega)) false
  obtain ⟨V,_,gV,nV,wv⟩ := combine gJ hwJ (allT (i.val+1) (by omega)) false
  obtain ⟨A,mA,sA,vA⟩ := realize gU wu
  obtain ⟨B,mB,sB,vB⟩ := realize gV wv
  refine ⟨h,A,B,on,?_,?_,⟨mA,?_⟩,⟨mB,?_⟩⟩
  · intro x
    rw [congrFun vA x]
    simp [above, full, bank_bits, weight, Fin.le_def]
  · intro x
    rw [congrFun vB x]
    simp [above, full, bank_bits, weight, Fin.lt_def]
  · have le := Nat.mul_le_mul_left (2*(n+1)) (bank_length (univ : Finset (Fin n)))
    change A.size ≤ 2+2*n*n*n+2*C.gates.length+2*(n+1)*n+1
    dsimp [full] at nJ; rw [List.length_finRange] at nG; omega
  · have le := Nat.mul_le_mul_left (2*(n+1)) (bank_length (univ : Finset (Fin n)))
    change B.size ≤ 2+2*n*n*n+2*C.gates.length+2*(n+1)*n+1
    dsimp [full] at nJ; rw [List.length_finRange] at nG; omega
end CliqueCov
namespace CliqueCov
open PEqualNP.CircuitLowerBounds PEqualNP.MetaComplexity
def negs (L : List Gate) := PEqualNP.NotBracket.notCount (Circuit.mk L 0)
def Extends (G H : List Gate) (s t : ℕ) := G <+: H ∧
  FanInTwo (Circuit.mk H 0) ∧ H.length ≤ G.length+s ∧ negs H ≤ negs G+t
theorem ext_id {G : List Gate} (ok : FanInTwo (Circuit.mk G 0)) : Extends G G 0 0 :=
  ⟨List.prefix_refl _,ok,by omega,by omega⟩
theorem ext_trans {G H J : List Gate} {a b c d : ℕ}
    (u : Extends G H a b) (v : Extends H J c d) : Extends G J (a+c) (b+d) :=
  ⟨u.1.trans v.1,v.2.1,by have := u.2.2.1; have := v.2.2.1; omega,
    by have := u.2.2.2; have := v.2.2.2; omega⟩
theorem ext_le {G H : List Gate} {a b c d : ℕ} (u : Extends G H a b) (ha : a ≤ c) (hb : b ≤ d) :
    Extends G H c d := ⟨u.1,u.2.1,by have := u.2.2.1; omega,by have := u.2.2.2; omega⟩
theorem snocExt {G : List Gate} (ok : FanInTwo (Circuit.mk G 0)) (g : Gate)
    (valid : g.op ∈ ({.and,.or,.not} : Set GateOp) ∧ g.inputs.length ≤ 2) :
    Extends G (G++[g]) 1 (match g.op with | .not => 1 | _ => 0) := by
  refine ⟨⟨[g],rfl⟩,?_,by simp,?_⟩
  · intro h hh
    rcases List.mem_append.mp hh with old | new
    · exact ok h old
    · simpa using (show h = g by simpa using new) ▸ valid
  · cases hn : g.op <;> simp [negs,PEqualNP.NotBracket.notCount,hn]
theorem addBin {n : ℕ} {f b : Bits n → Bool} {G : List Gate}
    (ok : FanInTwo (Circuit.mk G 0)) (u : Holds G f) (v : Holds G b) (p : Bool) :
    ∃ H, Extends G H 1 0 ∧ Holds H (fun x => if p then f x || b x else f x && b x) := by
  obtain ⟨i,_,hi⟩ := u; obtain ⟨j,_,hj⟩ := v
  let g : Gate := ⟨if p then .or else .and,[i,j]⟩
  have e := snocExt ok g (by cases p <;> simp [g])
  refine ⟨G++[g],by cases p <;> simpa [g] using e,?_⟩
  have eq : (fun x : Bits n => g.op.eval (g.inputs.map fun t => (wires G x).getD t false)) =
      fun x => if p then f x || b x else f x && b x := by
    funext x
    simp only [List.getD_eq_getElem?_getD] at hi hj
    cases p <;> simp [g,GateOp.eval,hi,hj]
  rw [← eq]; exact new_wire G g
theorem addNeg {n : ℕ} {f : Bits n → Bool} {G : List Gate}
    (ok : FanInTwo (Circuit.mk G 0)) (u : Holds G f) :
    ∃ H, Extends G H 1 1 ∧ Holds H (fun x => !(f x)) := by
  obtain ⟨i,_,hi⟩ := u
  let g : Gate := ⟨.not,[i]⟩
  refine ⟨G++[g],by simpa [g] using snocExt ok g (by simp [g]),?_⟩
  have eq : (fun x : Bits n => g.op.eval (g.inputs.map fun t => (wires G x).getD t false)) =
      fun x => !(f x) := by
    funext x; simp only [List.getD_eq_getElem?_getD] at hi; simp [g,GateOp.eval,hi]
  rw [← eq]; exact new_wire G g
theorem batch {α : Type} {n : ℕ} (L : List α) (f : α → Bits n → Bool) {G : List Gate} (s : ℕ)
    (ok : FanInTwo (Circuit.mk G 0)) (mk : ∀ i ∈ L, ∀ H, Extends G H (s*L.length) 0 →
      ∃ J, Extends H J s 0 ∧ Holds J (f i)) :
    ∃ H, Extends G H (s*L.length) 0 ∧ ∀ i ∈ L, Holds H (f i) := by
  induction L with
  | nil => exact ⟨G,by simpa using ext_id ok,by simp⟩
  | cons a L ih =>
    have le : s*L.length ≤ s*(a::L).length := Nat.mul_le_mul_left s (by simp)
    obtain ⟨H,h,ws⟩ := ih (fun i hi J p => mk i (by simp [hi]) J (ext_le p le le_rfl))
    obtain ⟨J,p,wa⟩ := mk a (by simp) H (ext_le h le le_rfl)
    refine ⟨J,by simpa [Nat.mul_succ] using ext_trans h p,?_⟩
    intro i hi
    rcases List.mem_cons.mp hi with rfl | hi
    · exact wa
    · exact keep (ws i hi) p.1
end CliqueCov
namespace CliqueCov
open PEqualNP.CircuitLowerBounds PEqualNP.MetaComplexity
theorem anyW {α : Type} {n : ℕ} (L : List α) (f : α → Bits n → Bool) {G : List Gate}
    (ok : FanInTwo (Circuit.mk G 0)) (z : Holds G (fun _ : Bits n => false))
    (ws : ∀ i ∈ L, Holds G (f i)) :
    ∃ H, Extends G H L.length 0 ∧ Holds H (fun x => L.any (fun i => f i x)) := by
  induction L with
  | nil => exact ⟨G,ext_id ok,z⟩
  | cons a L ih =>
    obtain ⟨H,h,old⟩ := ih (fun i hi => ws i (List.mem_cons_of_mem _ hi))
    obtain ⟨J,p,res⟩ := addBin h.2.1 (keep (ws a (by simp)) h.1) old true
    exact ⟨J,by simpa using ext_trans h p,by simpa using res⟩
def layerBit {n : ℕ} (r : Bits n → ℕ) (v : ℕ) (x : Bits n) := decide (r x=v)
def thresholdBit {n : ℕ} (r : Bits n → ℕ) (v : ℕ) (x : Bits n) := decide (v≤r x)
def oddBit {n : ℕ} (r : Bits n → ℕ) (x : Bits n) := decide (r x % 2 = 1)
def lowTerm {n : ℕ} (r : Bits n → ℕ) (i : ℕ) (x : Bits n) :=
  layerBit (fun y => r y/2) i x && thresholdBit r (2*i+1) x
theorem anyOdd {n : ℕ} (r : Bits n → ℕ) (m : ℕ) (hr : ∀ x, r x < 2*m) :
    (fun x => (List.range m).any (fun i => lowTerm r i x)) = oddBit r := by
  funext x
  apply Bool.eq_iff_iff.mpr
  simp only [List.any_eq_true,List.mem_range,lowTerm,layerBit,thresholdBit,
    oddBit,Bool.and_eq_true,decide_eq_true_eq]
  have := hr x
  constructor
  · rintro ⟨i,_,hi,h⟩; omega
  · intro h; exact ⟨r x/2,by omega,rfl,by omega⟩
theorem decode {n : ℕ} (m : ℕ) (r : Bits n → ℕ) (hr : ∀ x, r x < 2^m)
    (G : List Gate) (ok : FanInTwo (Circuit.mk G 0)) (seed : initG <+: G)
    (th : ∀ i < 2^m, Holds G (thresholdBit r i)) :
    ∃ H, Extends G H (8*m*2^m) m ∧ ∀ i < 2^m, Holds H (layerBit r i) := by
  induction m generalizing r with
  | zero =>
    refine ⟨G,by simpa using ext_id ok,?_⟩
    intro i hi
    have eq : layerBit r i = fun _ => true := by
      funext x
      have := hr x
      simp [layerBit,show r x=i by simp at hi this; omega]
    rw [eq]; exact keep init_true seed
  | succ m ih =>
    let M := 2^m
    have cap : 2^(m+1)=2*M := by simp [M,pow_succ,Nat.mul_comm]
    have hr' (x : Bits n) : r x < 2*M := (hr x).trans_le cap.le
    let half (x : Bits n) := r x/2
    have hhalf (x : Bits n) : half x < M := by have := hr' x; dsimp [half]; omega
    have tHalf (i : ℕ) (hi : i < M) : Holds G (thresholdBit half i) := by
      have eq : thresholdBit half i = thresholdBit r (2*i) := by
        funext x; simp only [thresholdBit,half]; congr 1; apply propext; omega
      rw [eq]; exact th _ (by rw [cap]; omega)
    obtain ⟨A,pA,levels⟩ := ih half hhalf tHalf
    obtain ⟨B,pB,terms⟩ := batch (List.range M) (lowTerm r) 1 pA.2.1 (by
      intro i hi H p
      have small := List.mem_range.mp hi
      exact addBin p.2.1 (keep (levels i small) p.1)
        (keep (th (2*i+1) (by rw [cap]; omega)) (pA.1.trans p.1)) false)
    obtain ⟨D,pD,wbit⟩ := anyW (List.range M) (lowTerm r) pB.2.1
      (keep init_false (seed.trans (pA.1.trans pB.1))) terms
    rw [anyOdd r M hr'] at wbit
    obtain ⟨E,pE,wneg⟩ := addNeg pD.2.1 wbit
    obtain ⟨H,pH,all⟩ := batch (List.range (2*M)) (layerBit r) 1 pE.2.1 (by
      intro i hi J p
      have ib := List.mem_range.mp hi
      have w := keep (levels (i/2) (by change i/2 < M; omega)) (pB.1.trans (pD.1.trans (pE.1.trans p.1)))
      by_cases odd : i%2=1
      · obtain ⟨K,q,b⟩ := addBin p.2.1 w (keep wbit (pE.1.trans p.1)) false
        refine ⟨K,q,?_⟩
        have eq : (fun x => layerBit half (i/2) x && oddBit r x) = layerBit r i := by
          funext x; apply Bool.eq_iff_iff.mpr; simp [layerBit,oddBit,half]; omega
        rw [← eq]; exact b
      · obtain ⟨K,q,b⟩ := addBin p.2.1 w (keep wneg p.1) false
        refine ⟨K,q,?_⟩
        have eq : (fun x => layerBit half (i/2) x && !(oddBit r x)) = layerBit r i := by
          funext x; apply Bool.eq_iff_iff.mpr; simp [layerBit,oddBit,half]; omega
        rw [← eq]; exact b)
    have ext := ext_trans (ext_trans (ext_trans (ext_trans pA pB) pD) pE) pH
    refine ⟨H,ext_le ext ?_ (by omega),?_⟩
    · simp only [List.length_range,one_mul]
      rw [cap]; change 8*m*M+M+M+1+2*M ≤ 8*(m+1)*(2*M)
      have pos : 0 < M := by dsimp [M]; positivity
      nlinarith
    · intro i hi
      exact all i (List.mem_range.mpr (by rwa [← cap]))
end CliqueCov
namespace CliqueCov
open PEqualNP.CircuitLowerBounds PEqualNP.MetaComplexity
theorem embedG {n : ℕ} (G₀ : List Gate) (ok : FanInTwo (Circuit.mk G₀ 0)) (seed : initG <+: G₀)
    (S : List Gate) (mono : Good S) : ∃ G, Extends G₀ G S.length 0 ∧
    ∀ i : ℕ, Holds G (fun x : Bits n => (wires S x).getD i false) := by
  classical
  induction S using List.reverseRecOn with
  | nil =>
    refine ⟨G₀,ext_id ok,?_⟩
    intro i
    by_cases hi : i < n
    · let j : Fin n := ⟨i,hi⟩
      have eq : (fun x : Bits n => (wires [] x).getD i false) = fun x => x j := by
        funext x; simp [wires,Circuit.wires,List.getD_eq_getElem?_getD,hi,j]
      rw [eq]; exact raw_hold G₀ j
    · have eq : (fun x : Bits n => (wires [] x).getD i false) = fun _ => false := by
        funext x; apply List.getD_eq_default; simp [wires_length]; omega
      rw [eq]; exact keep init_false seed
  | append_singleton S g ih =>
    obtain ⟨G,pG,ws⟩ := ih (fun h hh => mono h (List.mem_append_left _ hh))
    choose index bound okWire using ws
    let g' : Gate := ⟨g.op,g.inputs.map index⟩
    obtain ⟨go,gl⟩ := mono g (by simp)
    have go' : g.op = .and ∨ g.op = .or := by simpa using go
    have ex : Extends G (G++[g']) 1 0 := by
      have a := snocExt pG.2.1 g' (by
        refine ⟨?_,by simpa [g'] using gl⟩
        rcases go' with h | h <;> simp [g',h])
      rcases go' with h | h <;> simpa [g',h] using a
    refine ⟨G++[g'],by simpa using ext_trans pG ex,?_⟩
    intro i
    by_cases old : i < n+S.length
    · have eq : (fun x : Bits n => (wires (S++[g]) x).getD i false) = fun x => (wires S x).getD i false := by
        funext x; rw [wires_snoc,List.getD_append]; rwa [wires_length]
      rw [eq]; exact keep_one ⟨index i,bound i,okWire i⟩ g'
    · by_cases here : i=n+S.length
      · subst i
        have eq : (fun x : Bits n => (wires (S++[g]) x).getD (n+S.length) false) =
            fun x => g'.op.eval (g'.inputs.map fun j => (wires G x).getD j false) := by
          funext x
          rw [wires_snoc,List.getD_append_right _ _ _ _ (by simp [wires_length])]
          simp only [wires_length,Nat.sub_self,List.getD_cons_zero]
          congr 1
          simp [g',List.map_map,Function.comp_def]
          intro a _; exact (okWire a x).symm
        rw [eq]; exact new_wire G g'
      · have eq : (fun x : Bits n => (wires (S++[g]) x).getD i false) = fun _ => false := by
          funext x; apply List.getD_eq_default; simp [wires_length]; omega
        rw [eq]; exact keep init_false (seed.trans (pG.1.trans ex.1))
theorem embedMono {n : ℕ} (G : List Gate) (ok : FanInTwo (Circuit.mk G 0)) (seed : initG <+: G)
    (C : Circuit) (mono : Monotone2 C) : ∃ H, Extends G H C.size 0 ∧ Holds H (@computes n C) := by
  obtain ⟨H,p,ws⟩ := embedG (n := n) G ok seed C.gates mono
  exact ⟨H,p,ws C.output⟩
end CliqueCov
namespace CliqueCov
open Finset PEqualNP.CircuitLowerBounds PEqualNP.MetaComplexity
theorem goodLegal {G : List Gate} (h : Good G) : FanInTwo (Circuit.mk G 0) := by
  intro g hg
  obtain ⟨op,len⟩ := h g hg
  exact ⟨by simp only [Set.mem_insert_iff,Set.mem_singleton_iff] at op ⊢; tauto,len⟩
theorem goodZero {G : List Gate} (h : Good G) : negs G=0 := by
  classical
  unfold negs PEqualNP.NotBracket.notCount
  apply List.length_eq_zero_iff.mpr
  apply List.eq_nil_iff_forall_not_mem.mpr
  intro g hg
  obtain ⟨mem,neg⟩ := List.mem_filter.mp hg
  have hop := (h g mem).1
  simp at neg
  simp [neg] at hop
def dlog (n : ℕ) := Nat.clog 2 (n+1)
def inversionBudget (n s : ℕ) :=
  let d := dlog n
  let b := 2^d
  2+2*b*n+8*d*b+(budget n s+1)*(n+1)+(n+1)
theorem logarithmicCircuit {n : ℕ} (C : Circuit) (legal : FanInTwo C) :
    ∃ D : Circuit, FanInTwo D ∧ D.size ≤ inversionBudget n C.size ∧
      PEqualNP.NotBracket.notCount D ≤ dlog n ∧
      ∀ x : Bits n, computes D x = computes C x := by
  let d := dlog n
  let B := 2^d
  have cap : n+1 ≤ B := Nat.le_pow_clog (by decide : 1 < 2) _
  let r (x : Bits n) := (weight x).val
  have hr (x : Bits n) : r x < B := (weight x).isLt.trans_le cap
  let L := bank (univ : Finset (Fin n))
  obtain ⟨G,pG,gG,len,T⟩ := extendThresholds L B initG initGood (List.prefix_refl _)
  have szG : G.length ≤ 2+2*B*n := by
    have bm := Nat.mul_le_mul_left (2*B) (bank_length (univ : Finset (Fin n)))
    change G.length ≤ 2+2*B*L.length at len
    change 2*B*L.length ≤ 2*B*n at bm
    omega
  have th (i : ℕ) (hi : i < B) : Holds G (thresholdBit r i) := by
    have eq : above L i = thresholdBit r i := by
      funext x; simp [above,L,bank_bits,thresholdBit,r,weight]; rfl
    rw [← eq]; exact T i hi.le
  obtain ⟨H,pH,masks⟩ := decode d r hr G (goodLegal gG) pG th
  choose h A F on vals _ ca cf using compileLayer (n := n) C legal
  let val (i : Fin (n+1)) (x : Bits n) := layerBit r i.val x && computes (A i) x
  obtain ⟨J,pJ,out⟩ := batch (List.finRange (n+1)) val (budget n C.size+1) pH.2.1 (by
    intro i hi K p
    obtain ⟨V,v,w⟩ := embedMono (n := n) K p.2.1 (pG.trans (pH.1.trans p.1)) (A i) (ca i).1
    obtain ⟨U,u,z⟩ := addBin v.2.1 (keep (masks i (i.isLt.trans_le cap)) (p.1.trans v.1)) w false
    refine ⟨U,ext_le (ext_trans v u) (by have := (ca i).2; omega) (by omega),z⟩)
  obtain ⟨U,pU,all⟩ := anyW (List.finRange (n+1)) val pJ.2.1
    (keep init_false (pG.trans (pH.1.trans pJ.1))) out
  obtain ⟨o,_,wo⟩ := all
  have ex := ext_trans (ext_trans pH pJ) pU
  refine ⟨⟨U,o⟩,pU.2.1,?_,?_,?_⟩
  · change U.length ≤ 2+2*B*n+8*d*B+(budget n C.size+1)*(n+1)+(n+1)
    have cost := ex.2.2.1
    simp only [List.length_finRange] at cost
    change U.length ≤ G.length+((8*d*B+(budget n C.size+1)*(n+1))+(n+1)) at cost
    omega
  · have hneg := ex.2.2.2
    change negs U ≤ d
    simpa [goodZero gG] using hneg
  · intro x
    change (wires U x).getD o false = _
    rw [wo x]
    apply Bool.eq_iff_iff.mpr
    simp only [List.any_eq_true,val,layerBit,Bool.and_eq_true,decide_eq_true_eq]
    constructor
    · rintro ⟨i,_,eq,yes⟩
      have same : weight x=i := Fin.ext eq
      rw [vals i x,on i x same] at yes
      simpa [same] using yes
    · intro yes
      refine ⟨weight x,List.mem_finRange _,rfl,?_⟩
      simp [vals,on (weight x) x rfl,yes]
end CliqueCov
namespace CliqueCov
theorem logBounds (n : ℕ) : dlog n ≤ n+1 ∧ 2^(dlog n) ≤ 2*(n+1) := by
  constructor
  · exact Nat.clog_le_of_le_pow (Nat.lt_two_pow_self.le)
  · cases n with
    | zero => simp [dlog]
    | succ n =>
      have pos : 0 < dlog (n+1) := Nat.clog_pos (by decide : 1 < 2) (by omega)
      have h := Nat.pow_pred_clog_lt_self 2 (x := n+1+1) (by omega)
      change 2^(dlog (n+1)).pred < n+1+1 at h
      have eq : (dlog (n+1)).pred+1=dlog (n+1) := Nat.succ_pred_eq_of_pos pos
      calc 2^dlog (n+1) = 2^(dlog (n+1)).pred * 2 := by rw [← pow_succ,eq]
           _ ≤ _ := by omega
theorem inversion_poly (n s : ℕ) : inversionBudget n s ≤ 64*(s+n+1)^4 := by
  let u := s+n+1
  have pos : 0 < u := by dsimp [u]; omega
  have ns : n ≤ u := by dsimp [u]; omega
  have nu : n+1 ≤ u := by dsimp [u]; omega
  have su : s ≤ u := by dsimp [u]; omega
  have step (i j : ℕ) (h : i ≤ j) : u^i ≤ u^j := Nat.pow_le_pow_right pos h
  have lu : u ≤ u^3 := by simpa using step 1 3 (by decide)
  have cube : 1 ≤ u^3 := by simpa using step 0 3 (by decide)
  have n2 : n^2 ≤ u^3 := (Nat.pow_le_pow_left ns _).trans (step 2 3 (by decide))
  have n3 : n^3 ≤ u^3 := Nat.pow_le_pow_left ns _
  have bud : budget n s+1 ≤ 12*u^3 := by
    have eq : budget n s+1 = 4 + 2*n^3 + 2*s + 2*n^2 + 2*n := by unfold budget; ring
    rw [eq]; omega
  have mu : dlog n ≤ u := (logBounds n).1.trans nu
  have bu : 2^dlog n ≤ 2*u := (logBounds n).2.trans (Nat.mul_le_mul_left _ nu)
  have f1 := Nat.mul_le_mul (Nat.mul_le_mul_left 2 bu) ns
  have f2 := Nat.mul_le_mul (Nat.mul_le_mul_left 8 mu) bu
  have f3 := Nat.mul_le_mul bud nu
  have f4 := step 2 4 (by decide)
  have cu : 1 ≤ u^4 := cube.trans (step 3 4 (by decide))
  have uu := lu.trans (step 3 4 (by decide))
  unfold inversionBudget
  change 2 + 2 * 2^dlog n * n + 8 * dlog n * 2^dlog n + (budget n s+1)*(n+1)+(n+1) ≤ 64*u^4
  nlinarith only [f1,f2,f3,f4,cu,uu,nu]
end CliqueCov
end PEqualNP.Outside.L_meta_139307_aux
theorem PEqualNP.Outside.L_meta_139307 : (∃ a d : ℕ, ∀ (n : ℕ) (C : PEqualNP.CircuitLowerBounds.Circuit),
  PEqualNP.MetaComplexity.FanInTwo C →
  ∃ D : PEqualNP.CircuitLowerBounds.Circuit,
    PEqualNP.MetaComplexity.FanInTwo D ∧
    D.size ≤ a * (C.size + n + 1) ^ d ∧
    PEqualNP.NotBracket.notCount D ≤ Nat.clog 2 (n + 1) ∧
    ∀ x : List Bool, x.length = n → D.eval x = C.eval x) := by
  refine ⟨64,4,?_⟩
  intro n C ok
  obtain ⟨D,basis,sz,negs,eval⟩ := PEqualNP.Outside.L_meta_139307_aux.CliqueCov.logarithmicCircuit (n := n) C ok
  refine ⟨D,basis,sz.trans (PEqualNP.Outside.L_meta_139307_aux.CliqueCov.inversion_poly _ _),negs,?_⟩
  intro x len
  let bits (j : Fin n) := x[j.val]'(by rw [len]; exact j.isLt)
  have eq : List.ofFn bits = x := by
    apply List.ext_getElem (by simp [len])
    intro i h₁ h₂
    simp [bits]
  simpa only [PEqualNP.Outside.L_meta_139307_aux.CliqueCov.computes,eq] using eval bits
