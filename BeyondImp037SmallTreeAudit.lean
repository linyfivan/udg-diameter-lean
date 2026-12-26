module

public import BeyondImp037SmallEvalAudit
public import BeyondImp037ParamAudit
public import BeyondImp036NPCatalogueAudit
public import LeafInitRamAudit

set_option autoImplicit false
set_option linter.unusedSectionVars false

namespace BeyondImp037SmallTree

open BaselineAudit UDG.Ram Finset BeyondImp037SmallPattern BeyondImp037SmallEval

section Math

@[expose] public def t37Step : List (ℕ × ℕ) → List (ℕ × ℕ)
  | [] => []
  | a :: rest =>
    if a.1 + 1 < a.2 then (a.1, (a.1 + a.2) / 2) :: ((a.1 + a.2) / 2, a.2) :: rest else rest

@[expose] public def t37At (st : List (ℕ × ℕ)) (k : ℕ) : ℕ × ℕ := (t37Step^[k] st).headD (0, 0)

@[expose] public def t37N (lo hi : ℕ) : ℕ := 2 * (hi - lo) - 1

@[expose] public def t37Blk (lo hi v : ℕ) : ℕ × ℕ := t37At [(lo, hi)] (t37N lo hi - 1 - v)

@[expose] public def t37Mid (A : ℕ × ℕ) : ℕ := (A.1 + A.2) / 2

@[expose] public def t37IsLf (lo hi v : ℕ) : Bool :=
  !decide ((t37Blk lo hi v).1 + 1 < (t37Blk lo hi v).2)

@[expose] public def t37C1 (lo hi v : ℕ) : ℕ :=
  if (t37Blk lo hi v).1 + 1 < (t37Blk lo hi v).2 then v - 1 else v

@[expose] public def t37C2 (lo hi v : ℕ) : ℕ :=
  if (t37Blk lo hi v).1 + 1 < (t37Blk lo hi v).2 then
    v - 2 * (t37Mid (t37Blk lo hi v) - (t37Blk lo hi v).1) else v

public theorem t37Step_nil_iter (k : ℕ) : t37Step^[k] [] = [] := by
  induction k with
  | zero => rfl
  | succ k ih => rw [Function.iterate_succ_apply]; exact ih

public theorem t37At_add (st : List (ℕ × ℕ)) (a j : ℕ) :
    t37At st (a + j) = t37At (t37Step^[a] st) j := by
  unfold t37At
  rw [add_comm, Function.iterate_add_apply]

public theorem t37Step_leaf {lo hi : ℕ} (h : ¬ lo + 1 < hi) (rest : List (ℕ × ℕ)) :
    t37Step ((lo, hi) :: rest) = rest := by
  simp [t37Step, h]

public theorem t37Step_int {lo hi : ℕ} (h : lo + 1 < hi) (rest : List (ℕ × ℕ)) :
    t37Step ((lo, hi) :: rest) = (lo, (lo + hi) / 2) :: ((lo + hi) / 2, hi) :: rest := by
  simp [t37Step, h]

public theorem t37_run : ∀ d lo hi, hi - lo ≤ d → lo < hi → ∀ rest : List (ℕ × ℕ),
    t37Step^[2 * (hi - lo) - 1] ((lo, hi) :: rest) = rest ∧
    (List.range (2 * (hi - lo) - 1)).map (t37At ((lo, hi) :: rest)) = treeNodes lo hi := by
  intro d
  induction d with
  | zero => intro lo hi h1 h2; omega
  | succ d ih =>
    intro lo hi hd hlt rest
    by_cases hs : lo + 1 < hi
    · set mid := (lo + hi) / 2 with hmid
      have m1 : lo < mid := by omega
      have m2 : mid < hi := by omega
      obtain ⟨i1, l1⟩ := ih lo mid (by omega) m1 ((mid, hi) :: rest)
      obtain ⟨i2, l2⟩ := ih mid hi (by omega) m2 rest
      have e : 2 * (hi - lo) - 1 = 1 + ((2 * (mid - lo) - 1) + (2 * (hi - mid) - 1)) := by omega
      have st1 : t37Step^[1] ((lo, hi) :: rest) = (lo, mid) :: (mid, hi) :: rest := by
        simp only [Function.iterate_one]; exact t37Step_int hs rest
      refine ⟨?_, ?_⟩
      · rw [e, add_comm 1, Function.iterate_add_apply, st1, add_comm, Function.iterate_add_apply,
          i1, i2]
      · rw [e, List.range_add, List.range_add, treeNodes_of_lt hs, List.map_append,
          List.map_map, List.map_append, List.map_map]
        have h0 : List.map (t37At ((lo, hi) :: rest)) (List.range 1) = [(lo, hi)] := by
          simp [t37At]
        rw [h0]
        have hA : List.map (t37At ((lo, hi) :: rest) ∘ fun x ↦ 1 + x)
            (List.range (2 * (mid - lo) - 1)) = treeNodes lo mid := by
          rw [← l1]
          refine List.map_congr_left fun x _ ↦ ?_
          simp only [Function.comp]
          rw [t37At_add, st1]
        have hB : List.map ((t37At ((lo, hi) :: rest) ∘ fun x ↦ 1 + x) ∘
            fun x ↦ 2 * (mid - lo) - 1 + x) (List.range (2 * (hi - mid) - 1)) =
            treeNodes mid hi := by
          rw [← l2]
          refine List.map_congr_left fun x _ ↦ ?_
          simp only [Function.comp]
          rw [← add_assoc, t37At_add, add_comm 1, Function.iterate_add_apply, st1, i1]
        rw [hA, hB]
        rfl
    · have hb : hi = lo + 1 := by omega
      have e : 2 * (hi - lo) - 1 = 1 := by omega
      refine ⟨?_, ?_⟩
      · rw [e, Function.iterate_one]; exact t37Step_leaf hs rest
      · rw [e, treeNodes_of_le hs]
        simp [t37At]

public theorem t37_map_root {lo hi : ℕ} (h : lo < hi) :
    (List.range (t37N lo hi)).map (t37At [(lo, hi)]) = treeNodes lo hi :=
  (t37_run (hi - lo) lo hi le_rfl h []).2

public theorem t37_iter_root {lo hi : ℕ} (h : lo < hi) : t37Step^[t37N lo hi] [(lo, hi)] = [] :=
  (t37_run (hi - lo) lo hi le_rfl h []).1

public theorem t37_length {lo hi : ℕ} (h : lo < hi) : (treeNodes lo hi).length = t37N lo hi := by
  rw [← t37_map_root h]; simp

public theorem t37At_eq_getElem {lo hi k : ℕ} (h : lo < hi) (hk : k < t37N lo hi) :
    t37At [(lo, hi)] k = (treeNodes lo hi)[k]'(by rw [t37_length h]; exact hk) := by
  simp only [← t37_map_root h, List.getElem_map, List.getElem_range]

public theorem t37At_mem {lo hi k : ℕ} (h : lo < hi) (hk : k < t37N lo hi) :
    t37At [(lo, hi)] k ∈ treeNodes lo hi := by
  rw [t37At_eq_getElem h hk]; exact List.getElem_mem _

public theorem t37At_bounds {lo hi k : ℕ} (h : lo < hi) (hk : k < t37N lo hi) :
    lo ≤ (t37At [(lo, hi)] k).1 ∧ (t37At [(lo, hi)] k).1 < (t37At [(lo, hi)] k).2 ∧
      (t37At [(lo, hi)] k).2 ≤ hi :=
  mem_treeNodes h (t37At_mem h hk)

public theorem t37_lt_of_ne_nil {lo hi j : ℕ} (h : lo < hi)
    (hne : t37Step^[j] [(lo, hi)] ≠ []) : j < t37N lo hi := by
  by_contra hj
  apply hne
  obtain ⟨d, rfl⟩ := Nat.exists_eq_add_of_le (not_lt.mp hj)
  rw [add_comm, Function.iterate_add_apply, t37_iter_root h, t37Step_nil_iter]

public theorem t37_stack_cons {lo hi k : ℕ} (h : lo < hi) (hk : k < t37N lo hi) :
    t37Step^[k] [(lo, hi)] = t37At [(lo, hi)] k :: (t37Step^[k] [(lo, hi)]).tail := by
  have b := t37At_bounds h hk
  unfold t37At at b ⊢
  cases hc : t37Step^[k] [(lo, hi)] with
  | nil => rw [hc] at b; simp at b
  | cons a r => rfl

public theorem t37Blk_map {lo hi : ℕ} (h : lo < hi) :
    (List.range (t37N lo hi)).map (t37Blk lo hi) = (treeNodes lo hi).reverse := by
  apply List.ext_getElem (by simp [t37_length h])
  intro v h1 h2
  simp only [List.length_map, List.length_range] at h1
  rw [List.getElem_map, List.getElem_range, List.getElem_reverse]
  unfold t37Blk
  rw [t37At_eq_getElem h (by omega)]
  congr 1
  rw [t37_length h]

public theorem t37_perm {lo hi : ℕ} (B : ℕ) (h : lo < hi) :
    ((List.range (t37N lo hi)).map fun v ↦ ivl B (t37Blk lo hi v).1 (t37Blk lo hi v).2).Perm
      ((treeNodes lo hi).map fun A ↦ ivl B A.1 A.2) := by
  have e : ((List.range (t37N lo hi)).map fun v ↦ ivl B (t37Blk lo hi v).1 (t37Blk lo hi v).2) =
      ((List.range (t37N lo hi)).map (t37Blk lo hi)).map fun A ↦ ivl B A.1 A.2 := by
    rw [List.map_map]; rfl
  rw [e, t37Blk_map h, List.map_reverse]
  exact List.reverse_perm _

public theorem t37Blk_bounds {lo hi v : ℕ} (h : lo < hi) (hv : v < t37N lo hi) :
    lo ≤ (t37Blk lo hi v).1 ∧ (t37Blk lo hi v).1 < (t37Blk lo hi v).2 ∧
      (t37Blk lo hi v).2 ≤ hi :=
  t37At_bounds h (by omega)

public theorem t37_children {lo hi v : ℕ} (h : lo < hi) (hv : v < t37N lo hi)
    (hint : (t37Blk lo hi v).1 + 1 < (t37Blk lo hi v).2) :
    1 ≤ v ∧ 2 * (t37Mid (t37Blk lo hi v) - (t37Blk lo hi v).1) ≤ v ∧
    2 ≤ 2 * (t37Mid (t37Blk lo hi v) - (t37Blk lo hi v).1) ∧
    t37Blk lo hi (v - 1) = ((t37Blk lo hi v).1, t37Mid (t37Blk lo hi v)) ∧
    t37Blk lo hi (v - 2 * (t37Mid (t37Blk lo hi v) - (t37Blk lo hi v).1)) =
      (t37Mid (t37Blk lo hi v), (t37Blk lo hi v).2) := by
  set k := t37N lo hi - 1 - v with hk
  have hkN : k < t37N lo hi := by omega
  set A := t37Blk lo hi v with hA
  have hAk : A = t37At [(lo, hi)] k := rfl
  set rest := (t37Step^[k] [(lo, hi)]).tail
  have hst : t37Step^[k] [(lo, hi)] = (A.1, A.2) :: rest := t37_stack_cons h hkN
  have hm1 : A.1 < t37Mid A := by unfold t37Mid; omega
  have hm2 : t37Mid A < A.2 := by unfold t37Mid; omega
  have s1 : t37Step^[k + 1] [(lo, hi)] = (A.1, t37Mid A) :: (t37Mid A, A.2) :: rest := by
    rw [Function.iterate_succ_apply', hst, t37Step_int hint]; rfl
  obtain ⟨i1, -⟩ := t37_run (t37Mid A - A.1) A.1 (t37Mid A) le_rfl hm1 ((t37Mid A, A.2) :: rest)
  have s2 : t37Step^[k + 2 * (t37Mid A - A.1)] [(lo, hi)] = (t37Mid A, A.2) :: rest := by
    rw [show k + 2 * (t37Mid A - A.1) = (2 * (t37Mid A - A.1) - 1) + (k + 1) by omega,
      Function.iterate_add_apply, s1, i1]
  have l1 : k + 1 < t37N lo hi := t37_lt_of_ne_nil h (by rw [s1]; simp)
  have l2 : k + 2 * (t37Mid A - A.1) < t37N lo hi := t37_lt_of_ne_nil h (by rw [s2]; simp)
  refine ⟨by omega, by omega, by omega, ?_, ?_⟩
  · unfold t37Blk
    rw [show t37N lo hi - 1 - (v - 1) = k + 1 by omega]
    unfold t37At; rw [s1]; rfl
  · unfold t37Blk
    rw [show t37N lo hi - 1 - (v - 2 * (t37Mid A - A.1)) = k + 2 * (t37Mid A - A.1) by omega]
    unfold t37At; rw [s2]; rfl

@[expose] public def T37Ok (lo hi : ℕ) (st : List (ℕ × ℕ)) : Prop :=
  (∀ e ∈ st, lo ≤ e.1 ∧ e.1 < e.2 ∧ e.2 ≤ hi) ∧ (st.map fun e ↦ e.2 - e.1).sum ≤ hi - lo

public theorem T37Ok.step {lo hi : ℕ} {st : List (ℕ × ℕ)} (h : T37Ok lo hi st) :
    T37Ok lo hi (t37Step st) := by
  obtain ⟨hm, hs⟩ := h
  match st, hm, hs with
  | [], hm, hs => exact ⟨hm, hs⟩
  | a :: rest, hm, hs =>
    have ha := hm a (by simp)
    simp only [List.map_cons, List.sum_cons] at hs
    by_cases hint : a.1 + 1 < a.2
    · simp only [t37Step, hint, ↓reduceIte]
      refine ⟨fun e he ↦ ?_, ?_⟩
      · simp only [List.mem_cons] at he
        rcases he with rfl | rfl | he
        · simp only; omega
        · simp only; omega
        · exact hm e (by simp [he])
      · simp only [List.map_cons, List.sum_cons]; omega
    · simp only [t37Step, hint, ↓reduceIte]
      exact ⟨fun e he ↦ hm e (by simp [he]), by omega⟩

public theorem T37Ok.iter {lo hi : ℕ} (h : lo < hi) (k : ℕ) :
    T37Ok lo hi (t37Step^[k] [(lo, hi)]) := by
  induction k with
  | zero => exact ⟨by simp; omega, by simp⟩
  | succ k ih => rw [Function.iterate_succ_apply']; exact ih.step

public theorem T37Ok.length_le {lo hi : ℕ} {st : List (ℕ × ℕ)} (h : T37Ok lo hi st) :
    st.length ≤ hi - lo := by
  obtain ⟨hm, hs⟩ := h
  have : st.length ≤ (st.map fun e ↦ e.2 - e.1).sum := by
    clear hs
    induction st with
    | nil => simp
    | cons a r ih =>
      simp only [List.length_cons, List.map_cons, List.sum_cons]
      have := hm a (by simp)
      have := ih fun e he ↦ hm e (by simp [he])
      omega
  omega

public theorem t37_stack_le {lo hi : ℕ} (h : lo < hi) (k : ℕ) :
    (t37Step^[k] [(lo, hi)]).length ≤ hi - lo :=
  (T37Ok.iter h k).length_le

public theorem t37_leaf_blk {lo hi v B : ℕ} (h : lo < hi) (hv : v < t37N lo hi)
    (hleaf : t37IsLf lo hi v = true) (i : Fin B) (hi' : (i : ℕ) = (t37Blk lo hi v).1) :
    ivl B (t37Blk lo hi v).1 (t37Blk lo hi v).2 = {i} := by
  have b := t37Blk_bounds h hv
  simp only [t37IsLf, Bool.not_eq_eq_eq_not, Bool.not_true, decide_eq_false_iff_not] at hleaf
  ext j
  simp only [mem_ivl, Finset.mem_singleton]
  constructor
  · intro hj; exact Fin.ext (by omega)
  · rintro rfl; omega

public theorem t37_int_blk {lo hi v B : ℕ} (h : lo < hi) (hv : v < t37N lo hi)
    (hint : t37IsLf lo hi v = false) :
    ivl B (t37Blk lo hi v).1 (t37Blk lo hi v).2 =
      ivl B (t37Blk lo hi (t37C1 lo hi v)).1 (t37Blk lo hi (t37C1 lo hi v)).2 ∪
        ivl B (t37Blk lo hi (t37C2 lo hi v)).1 (t37Blk lo hi (t37C2 lo hi v)).2 ∧
      Disjoint (ivl B (t37Blk lo hi (t37C1 lo hi v)).1 (t37Blk lo hi (t37C1 lo hi v)).2)
        (ivl B (t37Blk lo hi (t37C2 lo hi v)).1 (t37Blk lo hi (t37C2 lo hi v)).2) ∧
      t37C1 lo hi v < v ∧ t37C2 lo hi v < v := by
  simp only [t37IsLf, Bool.not_eq_eq_eq_not, Bool.not_false, decide_eq_true_eq] at hint
  obtain ⟨h1, h2, h3, e1, e2⟩ := t37_children h hv hint
  have b := t37Blk_bounds h hv
  have hm1 : (t37Blk lo hi v).1 ≤ t37Mid (t37Blk lo hi v) := by unfold t37Mid; omega
  have hm2 : t37Mid (t37Blk lo hi v) ≤ (t37Blk lo hi v).2 := by unfold t37Mid; omega
  simp only [t37C1, t37C2, hint, ↓reduceIte, e1, e2]
  refine ⟨(ivl_union hm1 hm2).symm, ?_, by omega, by omega⟩
  rw [Finset.disjoint_left]
  intro x hx hx'
  rw [mem_ivl] at hx hx'
  omega

public theorem t37_blk_nonempty {lo hi v B : ℕ} (h : lo < hi) (hv : v < t37N lo hi)
    (hB : hi ≤ B) : (ivl B (t37Blk lo hi v).1 (t37Blk lo hi v).2).Nonempty := by
  have b := t37Blk_bounds h hv
  exact ivl_nonempty b.2.1 (by omega)

public theorem t37C_lt {lo hi v : ℕ} (hv : v < t37N lo hi) :
    t37C1 lo hi v < t37N lo hi ∧ t37C2 lo hi v < t37N lo hi := by
  unfold t37C1 t37C2
  split_ifs <;> omega

end Math

section Machine

variable {w : ℕ}

public theorem storeConstIndirect37_spec {k ptrSlot p : ℕ} {m : Mem w}
    (ptr : Holds m ptrSlot p) (kFits : k < 2 ^ w := by omega)
    (ptrFits : ptrSlot < 2 ^ w := by omega) :
    MemSpec (storeConstIndirect k ptrSlot) m
      (Writes 4 (cellUpdate m p (.word (BitVec.ofNat w k)))) :=
  .of_exec fun _ _ _ hσ ↦ by subst hσ; exact storeConstIndirect_exec kFits ptrFits ptr

public theorem eval_mul37 (a b : ℕ) :
    evalWordBinary .mul (.word (BitVec.ofNat w a) : Value w) (.word (BitVec.ofNat w b)) =
      some (.word (BitVec.ofNat w (a * b))) := by
  simp [evalWordBinary, BitVec.ofNat_mul_ofNat]

@[expose] public def t37Pop (E : ℕ) : Stmt :=
  .seq (subConstCell (E + 3) E 1)
  (.seq (subConstCell (E + 1) (E + 1) 2)
  (.seq (derefWordCell (E + 1) 0 (E + 4))
  (.seq (derefWordCell (E + 1) 1 (E + 5))
  (.seq (bumpCell (E + 6) (E + 10) (E + 3) 4)
  (.seq (storeWordDeref (E + 4) (E + 6) 0)
  (.seq (storeWordDeref (E + 5) (E + 6) 1)
  (.seq (bumpCell (E + 7) (E + 11) (E + 3) 8)
  (.seq (wordOpCell .mul (E + 8) (E + 3) (E + 12))
  (.seq (bumpCell (E + 8) (E + 13) (E + 8) 1)
  (.seq (storeWordDeref (E + 8) (E + 7) 2)
  (.seq (subCells (E + 9) (E + 5) (E + 4)) (subConstCell (E + 9) (E + 9) 1))))))))))))

@[expose] public def t37Leaf (E : ℕ) : Stmt :=
  .seq (storeConstIndirect 0 (E + 7))
  (.seq (storeWordDeref (E + 8) (E + 7) 5)
  (.seq (storeWordDeref (E + 8) (E + 7) 6)
  (.seq (storeWordDeref (E + 3) (E + 6) 2) (storeWordDeref (E + 3) (E + 6) 3))))

@[expose] public def t37IntA (E : ℕ) : Stmt :=
  .seq (storeConstIndirect 1 (E + 7))
  (.seq (bumpCell (E + 14) (E + 4) (E + 5) 1)
  (.seq (halveCell (E + 14) (E + 14))
  (.seq (subCells (E + 15) (E + 14) (E + 4))
  (.seq (subConstCell (E + 16) (E + 3) 1)
  (.seq (subCells (E + 17) (E + 3) (E + 15))
  (.seq (subCells (E + 17) (E + 17) (E + 15))
  (.seq (storeWordDeref (E + 16) (E + 6) 2)
  (.seq (storeWordDeref (E + 17) (E + 6) 3)
  (.seq (wordOpCell .mul (E + 18) (E + 16) (E + 12))
  (.seq (bumpCell (E + 18) (E + 13) (E + 18) 1)
  (.seq (storeWordDeref (E + 18) (E + 7) 5)
  (.seq (wordOpCell .mul (E + 19) (E + 17) (E + 12))
  (.seq (bumpCell (E + 19) (E + 13) (E + 19) 1) (storeWordDeref (E + 19) (E + 7) 6))))))))))))))

@[expose] public def t37IntB (E : ℕ) : Stmt :=
  .seq (storeWordDeref (E + 14) (E + 1) 0)
  (.seq (storeWordDeref (E + 5) (E + 1) 1)
  (.seq (storeWordDeref (E + 4) (E + 1) 2)
  (.seq (storeWordDeref (E + 14) (E + 1) 3) (addConstCell (E + 1) (E + 1) 4))))

@[expose] public def t37Int (E : ℕ) : Stmt := .seq (t37IntA E) (t37IntB E)

@[expose] public def t37Body (E : ℕ) : Stmt :=
  .seq (t37Pop E) (.seq (iteCell (E + 9) (t37Leaf E) (t37Int E)) (subConstCell E E 1))

@[expose] public def tree37Build (E : ℕ) : Stmt :=
  .seq (copyWordCell (E + 20) (E + 1))
  (.seq (storeWordDeref (E + 21) (E + 1) 0)
  (.seq (storeWordDeref (E + 22) (E + 1) 1)
  (.seq (addConstCell (E + 1) (E + 1) 2)
  (.seq (subCells E (E + 22) (E + 21))
  (.seq (bumpCell E E E 1)
  (.seq (subConstCell E E 1) (whileCell E (t37Body E))))))))

public theorem t37Pop_spec {E SB L v a1 a2 TR NR VB S : ℕ} {m : Mem w}
    (cntC : Holds m E (v + 1)) (spC : Holds m (E + 1) (SB + 2 * (L + 1)))
    (loC : Holds m (SB + 2 * L) a1) (hiC : Holds m (SB + 2 * L + 1) a2)
    (trC : Holds m (E + 10) TR) (nrC : Holds m (E + 11) NR) (sC : Holds m (E + 12) S)
    (vbC : Holds m (E + 13) VB) (h12 : a1 < a2) (a2Lt : a2 < 2 ^ w)
    (lay1 : E + 23 ≤ SB) (lay2 : SB + 2 * L + 2 ≤ TR) (lay3 : TR + 4 * v + 4 ≤ NR)
    (fits : NR + 8 * v + 8 < 2 ^ w) :
    MemSpec (t37Pop E) m fun c m' ↦
      Holds m' (E + 1) (SB + 2 * L) ∧ Holds m' (E + 3) v ∧ Holds m' (E + 4) a1 ∧
      Holds m' (E + 5) a2 ∧ Holds m' (E + 6) (TR + 4 * v) ∧ Holds m' (E + 7) (NR + 8 * v) ∧
      Holds m' (E + 8) (VB + v * S) ∧ Holds m' (E + 9) (a2 - a1 - 1) ∧
      Holds m' (TR + 4 * v) a1 ∧ Holds m' (TR + 4 * v + 1) a2 ∧
      Holds m' (NR + 8 * v + 2) (VB + v * S) ∧
      FrameOn (fun x ↦ (E + 1 ≤ x ∧ x < E + 10) ∨ x = TR + 4 * v ∨ x = TR + 4 * v + 1 ∨
        x = NR + 8 * v + 2) m m' ∧ c = 101 := by
  unfold t37Pop
  mstep subConstCell_spec (a := v + 1) (k := 1) cntC
  mstep subConstCell_spec (a := SB + 2 * (L + 1)) (k := 2) (by vr_read spC)
  mstep derefWordCell_spec (p := SB + 2 * L) (v := BitVec.ofNat w a1) (by vr_val) (by vr_read loC)
  mstep derefWordCell_spec (p := SB + 2 * L) (off := 1) (v := BitVec.ofNat w a2) (by vr_val)
    (by vr_read hiC)
  mstep bumpCell_spec (mult := 4) (a := TR) (b := v) (by vr_read trC) (by vr_val)
  mstep storeWordDeref_spec (p := TR + 4 * v) (off := 0) (v := BitVec.ofNat w a1) (by vr_read)
    (by vr_read)
  mstep storeWordDeref_spec (p := TR + 4 * v) (off := 1) (v := BitVec.ofNat w a2) (by vr_read)
    (by vr_read)
  mstep bumpCell_spec (mult := 8) (a := NR) (b := v) (by vr_read nrC) (by vr_val)
  mstep wordOpCell_spec (va := BitVec.ofNat w v) (vb := BitVec.ofNat w S) (by vr_val)
    (by vr_read sC) (eval_mul37 v S)
  mstep bumpCell_spec (mult := 1) (a := VB) (b := v * S) (by vr_read vbC) (by vr_read)
  mstep storeWordDeref_spec (p := NR + 8 * v) (off := 2) (v := BitVec.ofNat w (VB + 1 * (v * S)))
    (by vr_read) (by vr_read)
  mstep subCells_spec (a := a2) (b := a1) (by vr_read) (by vr_read)
  mlast subConstCell_spec (a := a2 - a1) (k := 1) (by vr_read)
  refine ⟨by vr_val, by vr_val, by vr_val, by vr_val, by vr_val, by vr_val, by vr_val, by vr_val,
    by vr_val, by vr_val, by vr_val, by vr_frame, rfl⟩

public theorem t37LeafBr_spec {E v TR NR X : ℕ} {m : Mem w}
    (vC : Holds m (E + 3) v) (trC : Holds m (E + 6) (TR + 4 * v))
    (nrC : Holds m (E + 7) (NR + 8 * v)) (xC : Holds m (E + 8) X) (dC : Holds m (E + 9) 0)
    (lay1 : E + 23 ≤ TR) (lay3 : TR + 4 * v + 4 ≤ NR) (fits : NR + 8 * v + 8 < 2 ^ w) :
    MemSpec (iteCell (E + 9) (t37Leaf E) (t37Int E)) m fun c m' ↦
      Holds m' (NR + 8 * v) 0 ∧ Holds m' (NR + 8 * v + 5) X ∧ Holds m' (NR + 8 * v + 6) X ∧
      Holds m' (TR + 4 * v + 2) v ∧ Holds m' (TR + 4 * v + 3) v ∧
      FrameOn (fun x ↦ (TR + 4 * v + 2 ≤ x ∧ x < TR + 4 * v + 4) ∨ x = NR + 8 * v ∨
        x = NR + 8 * v + 5 ∨ x = NR + 8 * v + 6) m m' ∧ c ≤ 36 := by
  refine MemSpec.iteCell_zero dC ?_ (by omega)
  unfold t37Leaf
  mstep storeConstIndirect37_spec (k := 0) nrC
  mstep storeWordDeref_spec (p := NR + 8 * v) (off := 5) (v := BitVec.ofNat w X) (by vr_read xC)
    (by vr_read nrC)
  mstep storeWordDeref_spec (p := NR + 8 * v) (off := 6) (v := BitVec.ofNat w X) (by vr_read xC)
    (by vr_read nrC)
  mstep storeWordDeref_spec (p := TR + 4 * v) (off := 2) (v := BitVec.ofNat w v) (by vr_read vC)
    (by vr_read trC)
  mlast storeWordDeref_spec (p := TR + 4 * v) (off := 3) (v := BitVec.ofNat w v) (by vr_read vC)
    (by vr_read trC)
  refine ⟨by vr_val, by vr_val, by vr_val, by vr_val, by vr_val, by vr_frame, by omega⟩

public theorem t37IntA_spec {E v a1 a2 TR NR VB S : ℕ} {m : Mem w}
    (vC : Holds m (E + 3) v) (loC : Holds m (E + 4) a1)
    (hiC : Holds m (E + 5) a2) (trC : Holds m (E + 6) (TR + 4 * v))
    (nrC : Holds m (E + 7) (NR + 8 * v))
    (sC : Holds m (E + 12) S) (vbC : Holds m (E + 13) VB)
    (h12 : a1 + 1 < a2) (a2Lt : a2 + a2 < 2 ^ w) (hv1 : 1 ≤ v)
    (hv2 : 2 * ((a1 + a2) / 2 - a1) ≤ v)
    (lay1 : E + 23 ≤ TR) (lay3 : TR + 4 * v + 4 ≤ NR) (fits : NR + 8 * v + 8 < 2 ^ w) :
    MemSpec (t37IntA E) m fun c m' ↦
      Holds m' (E + 14) ((a1 + a2) / 2) ∧
      Holds m' (TR + 4 * v + 2) (v - 1) ∧
      Holds m' (TR + 4 * v + 3) (v - 2 * ((a1 + a2) / 2 - a1)) ∧
      Holds m' (NR + 8 * v) 1 ∧ Holds m' (NR + 8 * v + 5) (VB + (v - 1) * S) ∧
      Holds m' (NR + 8 * v + 6) (VB + (v - 2 * ((a1 + a2) / 2 - a1)) * S) ∧
      FrameOn (fun x ↦ (E + 14 ≤ x ∧ x < E + 20) ∨
        (TR + 4 * v + 2 ≤ x ∧ x < TR + 4 * v + 4) ∨ x = NR + 8 * v ∨ x = NR + 8 * v + 5 ∨
        x = NR + 8 * v + 6) m m' ∧ c = 103 := by
  unfold t37IntA
  mstep storeConstIndirect37_spec (k := 1) nrC
  mstep bumpCell_spec (mult := 1) (a := a1) (b := a2) (by vr_read loC) (by vr_read hiC)
  mstep halveCell_spec (a := a1 + a2) (by vr_val)
  mstep subCells_spec (a := (a1 + a2) / 2) (b := a1) (by vr_read) (by vr_read loC)
  mstep subConstCell_spec (a := v) (k := 1) (by vr_read vC)
  mstep subCells_spec (a := v) (b := (a1 + a2) / 2 - a1) (by vr_read vC) (by vr_read)
  mstep subCells_spec (a := v - ((a1 + a2) / 2 - a1)) (b := (a1 + a2) / 2 - a1) (by vr_read)
    (by vr_read)
  mstep storeWordDeref_spec (p := TR + 4 * v) (off := 2) (v := BitVec.ofNat w (v - 1))
    (by vr_read) (by vr_read trC)
  mstep storeWordDeref_spec (p := TR + 4 * v) (off := 3)
    (v := BitVec.ofNat w (v - 2 * ((a1 + a2) / 2 - a1))) (by vr_val) (by vr_read trC)
  mstep wordOpCell_spec (va := BitVec.ofNat w (v - 1)) (vb := BitVec.ofNat w S) (by vr_read)
    (by vr_read sC) (eval_mul37 (v - 1) S)
  mstep bumpCell_spec (mult := 1) (a := VB) (b := (v - 1) * S) (by vr_read vbC) (by vr_read)
  mstep storeWordDeref_spec (p := NR + 8 * v) (off := 5)
    (v := BitVec.ofNat w (VB + (v - 1) * S)) (by vr_val) (by vr_read nrC)
  mstep wordOpCell_spec (va := BitVec.ofNat w (v - 2 * ((a1 + a2) / 2 - a1)))
    (vb := BitVec.ofNat w S) (by vr_val) (by vr_read sC)
    (eval_mul37 (v - 2 * ((a1 + a2) / 2 - a1)) S)
  mstep bumpCell_spec (mult := 1) (a := VB) (b := (v - 2 * ((a1 + a2) / 2 - a1)) * S)
    (by vr_read vbC) (by vr_read)
  mlast storeWordDeref_spec (p := NR + 8 * v) (off := 6)
    (v := BitVec.ofNat w (VB + (v - 2 * ((a1 + a2) / 2 - a1)) * S)) (by vr_val) (by vr_read nrC)
  refine ⟨by vr_val, by vr_val, by vr_val, by vr_val, by vr_val, by vr_val, by vr_frame, rfl⟩

public theorem t37IntB_spec {E SB L a1 a2 mid : ℕ} {m : Mem w}
    (spC : Holds m (E + 1) (SB + 2 * L)) (loC : Holds m (E + 4) a1)
    (hiC : Holds m (E + 5) a2) (midC : Holds m (E + 14) mid)
    (lay1 : E + 23 ≤ SB) (fits : SB + 2 * L + 4 < 2 ^ w) :
    MemSpec (t37IntB E) m fun c m' ↦
      Holds m' (E + 1) (SB + 2 * L + 4) ∧
      Holds m' (SB + 2 * L) mid ∧ Holds m' (SB + 2 * L + 1) a2 ∧
      Holds m' (SB + 2 * L + 2) a1 ∧ Holds m' (SB + 2 * L + 3) mid ∧
      FrameOn (fun x ↦ x = E + 1 ∨ (SB + 2 * L ≤ x ∧ x < SB + 2 * L + 4)) m m' ∧ c = 34 := by
  unfold t37IntB
  mstep storeWordDeref_spec (p := SB + 2 * L) (off := 0) (v := BitVec.ofNat w mid)
    midC spC
  mstep storeWordDeref_spec (p := SB + 2 * L) (off := 1) (v := BitVec.ofNat w a2)
    (by vr_read hiC) (by vr_read spC)
  mstep storeWordDeref_spec (p := SB + 2 * L) (off := 2) (v := BitVec.ofNat w a1)
    (by vr_read loC) (by vr_read spC)
  mstep storeWordDeref_spec (p := SB + 2 * L) (off := 3) (v := BitVec.ofNat w mid)
    (by vr_read midC) (by vr_read spC)
  mlast addConstCell_spec (a := SB + 2 * L) (k := 4) (by vr_read spC)
  refine ⟨by vr_val, by vr_val, by vr_val, by vr_val, by vr_val, by vr_frame, rfl⟩

public theorem t37IntBr_spec {E SB L v a1 a2 TR NR VB S : ℕ} {m : Mem w}
    (spC : Holds m (E + 1) (SB + 2 * L)) (vC : Holds m (E + 3) v) (loC : Holds m (E + 4) a1)
    (hiC : Holds m (E + 5) a2) (trC : Holds m (E + 6) (TR + 4 * v))
    (nrC : Holds m (E + 7) (NR + 8 * v)) (dC : Holds m (E + 9) (a2 - a1 - 1))
    (sC : Holds m (E + 12) S) (vbC : Holds m (E + 13) VB)
    (h12 : a1 + 1 < a2) (a2Lt : a2 + a2 < 2 ^ w) (hv1 : 1 ≤ v)
    (hv2 : 2 * ((a1 + a2) / 2 - a1) ≤ v)
    (lay1 : E + 23 ≤ SB) (lay2 : SB + 2 * L + 4 ≤ TR) (lay3 : TR + 4 * v + 4 ≤ NR)
    (fits : NR + 8 * v + 8 < 2 ^ w) :
    MemSpec (iteCell (E + 9) (t37Leaf E) (t37Int E)) m fun c m' ↦
      Holds m' (E + 1) (SB + 2 * L + 4) ∧
      Holds m' (TR + 4 * v + 2) (v - 1) ∧
      Holds m' (TR + 4 * v + 3) (v - 2 * ((a1 + a2) / 2 - a1)) ∧
      Holds m' (NR + 8 * v) 1 ∧ Holds m' (NR + 8 * v + 5) (VB + (v - 1) * S) ∧
      Holds m' (NR + 8 * v + 6) (VB + (v - 2 * ((a1 + a2) / 2 - a1)) * S) ∧
      Holds m' (SB + 2 * L) ((a1 + a2) / 2) ∧ Holds m' (SB + 2 * L + 1) a2 ∧
      Holds m' (SB + 2 * L + 2) a1 ∧ Holds m' (SB + 2 * L + 3) ((a1 + a2) / 2) ∧
      FrameOn (fun x ↦ x = E + 1 ∨ (E + 14 ≤ x ∧ x < E + 20) ∨
        (TR + 4 * v + 2 ≤ x ∧ x < TR + 4 * v + 4) ∨ x = NR + 8 * v ∨ x = NR + 8 * v + 5 ∨
        x = NR + 8 * v + 6 ∨ (SB + 2 * L ≤ x ∧ x < SB + 2 * L + 4)) m m' ∧ c ≤ 140 := by
  refine MemSpec.iteCell_nonzero dC (ofNat_word_ne_zero (by omega) (by omega)) ?_ (by omega)
  unfold t37Int
  refine MemSpec.bind (t37IntA_spec vC loC hiC trC nrC sC vbC h12 a2Lt hv1 hv2 (by omega) lay3
    fits) ?_
  rintro c1 m1 ⟨mid1, t2, t3, n0, n5, n6, f1, hc1⟩
  have rd : ∀ x, x < E + 14 → x < 2 ^ w → m1 (BitVec.ofNat w x) = m (BitVec.ofNat w x) :=
    fun x hx hw ↦ f1.read hw (by omega)
  have sp1 : Holds m1 (E + 1) (SB + 2 * L) := by rw [Holds, rd _ (by omega) (by omega)]; exact spC
  have lo1 : Holds m1 (E + 4) a1 := by rw [Holds, rd _ (by omega) (by omega)]; exact loC
  have hi1 : Holds m1 (E + 5) a2 := by rw [Holds, rd _ (by omega) (by omega)]; exact hiC
  refine MemSpec.mono (t37IntB_spec sp1 lo1 hi1 mid1 lay1 (by omega)) ?_
  rintro c2 m2 ⟨q1, s0, s1, s2, s3, f2, hc2⟩
  have rd2 : ∀ x, x < 2 ^ w → ¬ (x = E + 1 ∨ (SB + 2 * L ≤ x ∧ x < SB + 2 * L + 4)) →
      m2 (BitVec.ofNat w x) = m1 (BitVec.ofNat w x) := fun x hw hx ↦ f2.read hw hx
  refine ⟨q1, ?_, ?_, ?_, ?_, ?_, s0, s1, s2, s3, ?_, by omega⟩
  · rw [Holds, rd2 _ (by omega) (by omega)]; exact t2
  · rw [Holds, rd2 _ (by omega) (by omega)]; exact t3
  · rw [Holds, rd2 _ (by omega) (by omega)]; exact n0
  · rw [Holds, rd2 _ (by omega) (by omega)]; exact n5
  · rw [Holds, rd2 _ (by omega) (by omega)]; exact n6
  · exact (f1.mono fun x hx ↦ by omega).trans (f2.mono fun x hx ↦ by omega)

@[expose] public def tree37W (E SB TR NR lo hi x : ℕ) : Prop :=
  (E ≤ x ∧ x < E + 10) ∨ (E + 14 ≤ x ∧ x < E + 20) ∨ (SB ≤ x ∧ x < SB + 2 * (hi - lo)) ∨
    (TR ≤ x ∧ x < TR + 4 * t37N lo hi) ∨ (NR ≤ x ∧ x < NR + 8 * t37N lo hi)

public structure TreeLay37 (w E SB TR NR lo hi : ℕ) : Prop where
  lt : lo < hi
  hi2 : hi + hi < 2 ^ w
  ctrl : E + 23 ≤ SB
  stk : SB + 2 * (hi - lo) ≤ TR
  room : TR + 4 * t37N lo hi ≤ NR
  fits : NR + 8 * t37N lo hi < 2 ^ w

public structure T37Rec (m : Mem w) (TR NR VB S lo hi v : ℕ) : Prop where
  cLo : Holds m (TR + 4 * v) (t37Blk lo hi v).1
  cHi : Holds m (TR + 4 * v + 1) (t37Blk lo hi v).2
  cC1 : Holds m (TR + 4 * v + 2) (t37C1 lo hi v)
  cC2 : Holds m (TR + 4 * v + 3) (t37C2 lo hi v)
  kind : Holds m (NR + 8 * v) (if t37IsLf lo hi v then 0 else 1)
  vb : Holds m (NR + 8 * v + 2) (VB + v * S)
  vb1 : Holds m (NR + 8 * v + 5) (VB + t37C1 lo hi v * S)
  vb2 : Holds m (NR + 8 * v + 6) (VB + t37C2 lo hi v * S)

public theorem T37Rec.of_frame {W : ℕ → Prop} {m m' : Mem w} {TR NR VB S lo hi v : ℕ}
    (r : T37Rec m TR NR VB S lo hi v) (f : FrameOn W m m') (hTN : TR + 4 * v + 4 ≤ NR)
    (fits : NR + 8 * v + 8 < 2 ^ w)
    (hT : ∀ x, TR + 4 * v ≤ x → x < TR + 4 * v + 4 → ¬ W x)
    (hN : ∀ x, NR + 8 * v ≤ x → x < NR + 8 * v + 8 → ¬ W x) :
    T37Rec m' TR NR VB S lo hi v :=
  ⟨r.cLo.frameOn f (by omega) (hT _ (by omega) (by omega)),
    r.cHi.frameOn f (by omega) (hT _ (by omega) (by omega)),
    r.cC1.frameOn f (by omega) (hT _ (by omega) (by omega)),
    r.cC2.frameOn f (by omega) (hT _ (by omega) (by omega)),
    r.kind.frameOn f (by omega) (hN _ (by omega) (by omega)),
    r.vb.frameOn f (by omega) (hN _ (by omega) (by omega)),
    r.vb1.frameOn f (by omega) (hN _ (by omega) (by omega)),
    r.vb2.frameOn f (by omega) (hN _ (by omega) (by omega))⟩

public structure T37Inv (m0 m : Mem w) (E SB TR NR VB S lo hi i : ℕ) : Prop where
  le : i ≤ t37N lo hi
  cnt : Holds m E i
  sp : Holds m (E + 1) (SB + 2 * (t37Step^[t37N lo hi - i] [(lo, hi)]).length)
  stk : ∀ j, j < (t37Step^[t37N lo hi - i] [(lo, hi)]).length →
    Holds m (SB + 2 * j) ((t37Step^[t37N lo hi - i] [(lo, hi)]).reverse.getD j (0, 0)).1 ∧
    Holds m (SB + 2 * j + 1) ((t37Step^[t37N lo hi - i] [(lo, hi)]).reverse.getD j (0, 0)).2
  recs : ∀ v, i ≤ v → v < t37N lo hi → T37Rec m TR NR VB S lo hi v
  trC : Holds m (E + 10) TR
  nrC : Holds m (E + 11) NR
  sC : Holds m (E + 12) S
  vbC : Holds m (E + 13) VB
  fr : FrameOn (tree37W E SB TR NR lo hi) m0 m

public theorem rev_getD_lt {α : Type*} (a d : α) (rest : List α) {j : ℕ} (h : j < rest.length) :
    (a :: rest).reverse.getD j d = rest.reverse.getD j d := by
  rw [List.reverse_cons, List.getD_append _ _ _ _ (by simpa using h)]

public theorem rev_getD_top {α : Type*} (a d : α) (rest : List α) :
    (a :: rest).reverse.getD rest.length d = a := by
  rw [List.reverse_cons, List.getD_append_right _ _ _ _ (by simp)]
  simp

public theorem t37Body_step {E SB TR NR VB S lo hi i : ℕ} {m0 m : Mem w}
    (lay : TreeLay37 w E SB TR NR lo hi) (I : T37Inv m0 m E SB TR NR VB S lo hi (i + 1)) :
    MemSpec (t37Body E) m fun c m' ↦ T37Inv m0 m' E SB TR NR VB S lo hi i ∧ c ≤ 247 := by
  obtain ⟨hlt, h2, hc, hs, hr, hf⟩ := lay
  obtain ⟨hle, cnt, sp, stk, recs, trC, nrC, sC, vbC, fr⟩ := I
  have hiN : i < t37N lo hi := by omega
  have hk : t37N lo hi - (i + 1) < t37N lo hi := by omega
  obtain ⟨A, hA⟩ : ∃ A, t37Blk lo hi i = A := ⟨_, rfl⟩
  have hAk : t37At [(lo, hi)] (t37N lo hi - (i + 1)) = A := by
    rw [← hA]; unfold t37Blk; congr 1; omega
  have hst0 := t37_stack_cons hlt hk
  rw [hAk] at hst0
  obtain ⟨rest, hst⟩ : ∃ rest, t37Step^[t37N lo hi - (i + 1)] [(lo, hi)] = A :: rest :=
    ⟨_, hst0⟩
  have hst' : t37Step^[t37N lo hi - i] [(lo, hi)] = t37Step (A :: rest) := by
    rw [show t37N lo hi - i = (t37N lo hi - (i + 1)) + 1 by omega,
      Function.iterate_succ_apply', hst]
  have bA := t37Blk_bounds hlt hiN
  rw [hA] at bA
  have cap1 := t37_stack_le hlt (t37N lo hi - (i + 1))
  have cap2 := t37_stack_le hlt (t37N lo hi - i)
  rw [hst] at sp stk cap1
  rw [hst'] at cap2
  simp only [List.length_cons] at sp cap1
  obtain ⟨loC, hiC⟩ := stk rest.length (by simp)
  rw [rev_getD_top] at loC hiC
  have old : ∀ j, j < rest.length →
      Holds m (SB + 2 * j) (rest.reverse.getD j (0, 0)).1 ∧
      Holds m (SB + 2 * j + 1) (rest.reverse.getD j (0, 0)).2 := fun j hj ↦ by
    have := stk j (by simp; omega)
    rwa [rev_getD_lt _ _ _ hj] at this
  have N8 : NR + 8 * i + 8 < 2 ^ w := by omega
  unfold t37Body
  refine MemSpec.bind (t37Pop_spec (v := i) (L := rest.length) cnt sp loC hiC trC nrC sC vbC
    bA.2.1 (by omega) hc (by omega) (by omega) N8) ?_
  rintro c1 m1 ⟨p1, p3, p4, p5, p6, p7, p8, p9, pT0, pT1, pN2, f1, hc1⟩
  have sC1 : Holds m1 (E + 12) S := sC.frameOn f1 (by omega) (by omega)
  have vbC1 : Holds m1 (E + 13) VB := vbC.frameOn f1 (by omega) (by omega)
  have cnt1 : Holds m1 E (i + 1) := cnt.frameOn f1 (by omega) (by omega)
  by_cases hint : A.1 + 1 < A.2
  ·
    have hint' : (t37Blk lo hi i).1 + 1 < (t37Blk lo hi i).2 := by rw [hA]; exact hint
    obtain ⟨ch1, ch2, ch3, -, -⟩ := t37_children hlt hiN hint'
    rw [hA] at ch2 ch3
    have hm : t37Step (A :: rest) = (A.1, t37Mid A) :: (t37Mid A, A.2) :: rest := by
      simp only [t37Step, hint, ↓reduceIte, t37Mid]
    rw [hm] at cap2
    simp only [List.length_cons] at cap2
    have hmid : t37Mid A = (A.1 + A.2) / 2 := rfl
    rw [hmid] at ch2 ch3
    refine MemSpec.bind (t37IntBr_spec (L := rest.length) p1 p3 p4 p5 p6 p7 p9 sC1 vbC1 hint
      (by omega) ch1 ch2 hc (by omega) (by omega) N8) ?_
    rintro c2 m2 ⟨q1, t2, t3, n0, n5, n6, s0, s1, s2, s3, f2, hc2⟩
    have cnt2 : Holds m2 E (i + 1) := cnt1.frameOn f2 (by omega) (by omega)
    refine MemSpec.mono (subConstCell_spec (a := i + 1) (k := 1) cnt2) ?_
    rintro c3 m3 ⟨rfl, rfl⟩
    have f3 : FrameOn (fun x ↦ x = E) m2
        (cellUpdate m2 E (.word (BitVec.ofNat w (i + 1 - 1)))) :=
      FrameOn.update (FrameOn.refl _ _) (by omega) rfl
    have W13 : FrameOn (fun x ↦ (E ≤ x ∧ x < E + 10) ∨ (E + 14 ≤ x ∧ x < E + 20) ∨
        (SB + 2 * rest.length ≤ x ∧ x < SB + 2 * rest.length + 4) ∨
        (TR + 4 * i ≤ x ∧ x < TR + 4 * i + 4) ∨ (NR + 8 * i ≤ x ∧ x < NR + 8 * i + 8)) m
        (cellUpdate m2 E (.word (BitVec.ofNat w (i + 1 - 1)))) :=
      (f1.mono fun x hx ↦ by omega).trans ((f2.mono fun x hx ↦ by omega).trans
        (f3.mono fun x hx ↦ by omega))
    have hN' : t37Step^[t37N lo hi - i] [(lo, hi)] =
        (A.1, (A.1 + A.2) / 2) :: ((A.1 + A.2) / 2, A.2) :: rest := by rw [hst', hm, hmid]
    refine ⟨⟨by omega, by vr_val, ?_, ?_, ?_, trC.frameOn W13 (by omega) (by omega),
      nrC.frameOn W13 (by omega) (by omega), sC.frameOn W13 (by omega) (by omega),
      vbC.frameOn W13 (by omega) (by omega),
      fr.trans (W13.mono fun x hx ↦ by unfold tree37W; omega)⟩, by omega⟩
    · rw [hN']
      have q1' : Holds m2 (E + 1) (SB + 2 * (rest.length + 1 + 1)) := by
        rw [show SB + 2 * (rest.length + 1 + 1) = SB + 2 * rest.length + 4 by omega]; exact q1
      simp only [List.length_cons]
      exact q1'.frameOn f3 (by omega) (by omega)
    · rw [hN']
      intro j hj
      simp only [List.length_cons] at hj
      rcases (show j < rest.length ∨ j = rest.length ∨ j = rest.length + 1 by omega) with
        hj' | rfl | rfl
      · rw [rev_getD_lt _ _ _ (show j < (((A.1 + A.2) / 2, A.2) :: rest).length by simp; omega),
          rev_getD_lt _ _ _ hj']
        obtain ⟨o1, o2⟩ := old j hj'
        exact ⟨o1.frameOn W13 (by omega) (by omega), o2.frameOn W13 (by omega) (by omega)⟩
      · rw [rev_getD_lt _ _ _ (show rest.length < (((A.1 + A.2) / 2, A.2) :: rest).length by simp),
          rev_getD_top]
        exact ⟨s0.frameOn f3 (by omega) (by omega), s1.frameOn f3 (by omega) (by omega)⟩
      · have e := rev_getD_top (A.1, (A.1 + A.2) / 2) ((0 : ℕ), (0 : ℕ))
          (((A.1 + A.2) / 2, A.2) :: rest)
        simp only [List.length_cons] at e
        rw [e, show SB + 2 * (rest.length + 1) = SB + 2 * rest.length + 2 by omega]
        exact ⟨s2.frameOn f3 (by omega) (by omega), s3.frameOn f3 (by omega) (by omega)⟩
    · intro v hv1 hv2
      by_cases hvi : v = i
      · rw [hvi]
        have lf : t37IsLf lo hi i = false := by simp [t37IsLf, hA, hint]
        have e1 : t37C1 lo hi i = i - 1 := by simp only [t37C1, hA, hint, ↓reduceIte]
        have e2 : t37C2 lo hi i = i - 2 * ((A.1 + A.2) / 2 - A.1) := by
          simp only [t37C2, hA, hint, ↓reduceIte, t37Mid]
        refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
        · rw [hA]; exact (pT0.frameOn f2 (by omega) (by omega)).frameOn f3 (by omega) (by omega)
        · rw [hA]; exact (pT1.frameOn f2 (by omega) (by omega)).frameOn f3 (by omega) (by omega)
        · rw [e1]; exact t2.frameOn f3 (by omega) (by omega)
        · rw [e2]; exact t3.frameOn f3 (by omega) (by omega)
        · simp only [lf, Bool.false_eq_true, ↓reduceIte]; exact n0.frameOn f3 (by omega) (by omega)
        · exact (pN2.frameOn f2 (by omega) (by omega)).frameOn f3 (by omega) (by omega)
        · rw [e1]; exact n5.frameOn f3 (by omega) (by omega)
        · rw [e2]; exact n6.frameOn f3 (by omega) (by omega)
      · exact (recs v (by omega) hv2).of_frame W13 (by omega) (by omega)
          (fun x h1 h2 ↦ by omega) (fun x h1 h2 ↦ by omega)
  ·
    have hm : t37Step (A :: rest) = rest := by simp only [t37Step, hint, ↓reduceIte]
    have d0 : Holds m1 (E + 9) 0 := by
      have e : A.2 - A.1 - 1 = 0 := by omega
      rw [e] at p9; exact p9
    refine MemSpec.bind (t37LeafBr_spec p3 p6 p7 p8 d0 (by omega) (by omega) N8) ?_
    rintro c2 m2 ⟨n0, n5, n6, t2, t3, f2, hc2⟩
    have cnt2 : Holds m2 E (i + 1) := cnt1.frameOn f2 (by omega) (by omega)
    refine MemSpec.mono (subConstCell_spec (a := i + 1) (k := 1) cnt2) ?_
    rintro c3 m3 ⟨rfl, rfl⟩
    have f3 : FrameOn (fun x ↦ x = E) m2
        (cellUpdate m2 E (.word (BitVec.ofNat w (i + 1 - 1)))) :=
      FrameOn.update (FrameOn.refl _ _) (by omega) rfl
    have W13 : FrameOn (fun x ↦ (E ≤ x ∧ x < E + 10) ∨
        (TR + 4 * i ≤ x ∧ x < TR + 4 * i + 4) ∨ (NR + 8 * i ≤ x ∧ x < NR + 8 * i + 8)) m
        (cellUpdate m2 E (.word (BitVec.ofNat w (i + 1 - 1)))) :=
      (f1.mono fun x hx ↦ by omega).trans ((f2.mono fun x hx ↦ by omega).trans
        (f3.mono fun x hx ↦ by omega))
    have hN' : t37Step^[t37N lo hi - i] [(lo, hi)] = rest := by rw [hst', hm]
    refine ⟨⟨by omega, by vr_val, ?_, ?_, ?_, trC.frameOn W13 (by omega) (by omega),
      nrC.frameOn W13 (by omega) (by omega), sC.frameOn W13 (by omega) (by omega),
      vbC.frameOn W13 (by omega) (by omega),
      fr.trans (W13.mono fun x hx ↦ by unfold tree37W; omega)⟩, by omega⟩
    · rw [hN']
      exact (p1.frameOn f2 (by omega) (by omega)).frameOn f3 (by omega) (by omega)
    · rw [hN']
      intro j hj
      obtain ⟨o1, o2⟩ := old j hj
      exact ⟨o1.frameOn W13 (by omega) (by omega), o2.frameOn W13 (by omega) (by omega)⟩
    · intro v hv1 hv2
      by_cases hvi : v = i
      · rw [hvi]
        have lf : t37IsLf lo hi i = true := by simp [t37IsLf, hA, hint]
        have e1 : t37C1 lo hi i = i := by simp only [t37C1, hA, hint, ↓reduceIte]
        have e2 : t37C2 lo hi i = i := by simp only [t37C2, hA, hint, ↓reduceIte]
        refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
        · rw [hA]; exact (pT0.frameOn f2 (by omega) (by omega)).frameOn f3 (by omega) (by omega)
        · rw [hA]; exact (pT1.frameOn f2 (by omega) (by omega)).frameOn f3 (by omega) (by omega)
        · rw [e1]; exact t2.frameOn f3 (by omega) (by omega)
        · rw [e2]; exact t3.frameOn f3 (by omega) (by omega)
        · simp only [lf, ↓reduceIte]; exact n0.frameOn f3 (by omega) (by omega)
        · exact (pN2.frameOn f2 (by omega) (by omega)).frameOn f3 (by omega) (by omega)
        · rw [e1]; exact n5.frameOn f3 (by omega) (by omega)
        · rw [e2]; exact n6.frameOn f3 (by omega) (by omega)
      · exact (recs v (by omega) hv2).of_frame W13 (by omega) (by omega)
          (fun x h1 h2 ↦ by omega) (fun x h1 h2 ↦ by omega)

public theorem tree37Build_spec {E SB TR NR VB S lo hi : ℕ} {m : Mem w}
    (lay : TreeLay37 w E SB TR NR lo hi)
    (sbC : Holds m (E + 20) SB) (loC : Holds m (E + 21) lo) (hiC : Holds m (E + 22) hi)
    (trC : Holds m (E + 10) TR) (nrC : Holds m (E + 11) NR) (sC : Holds m (E + 12) S)
    (vbC : Holds m (E + 13) VB) :
    MemSpec (tree37Build E) m fun c m' ↦
      (∀ v, v < t37N lo hi → T37Rec m' TR NR VB S lo hi v) ∧
      FrameOn (tree37W E SB TR NR lo hi) m m' ∧
      c ≤ 251 * t37N lo hi + 48 := by
  have lay' := lay
  obtain ⟨hlt, h2, hc, hs, hr, hf⟩ := lay'
  have hN : t37N lo hi = 2 * (hi - lo) - 1 := rfl
  unfold tree37Build
  mstep copyWordCell_spec (v := BitVec.ofNat w SB) sbC
  mstep storeWordDeref_spec (p := SB) (off := 0) (v := BitVec.ofNat w lo) (by vr_read loC)
    (by vr_read)
  mstep storeWordDeref_spec (p := SB) (off := 1) (v := BitVec.ofNat w hi) (by vr_read hiC)
    (by vr_read)
  mstep addConstCell_spec (a := SB) (k := 2) (by vr_read)
  mstep subCells_spec (a := hi) (b := lo) (by vr_read hiC) (by vr_read loC)
  mstep bumpCell_spec (mult := 1) (a := hi - lo) (b := hi - lo) (by vr_read) (by vr_read)
  mstep subConstCell_spec (a := hi - lo + 1 * (hi - lo)) (k := 1) (by vr_read)
  refine MemSpec.mono (MemSpec.countdown_const (c := 247)
    (fun i m' ↦ T37Inv m m' E SB TR NR VB S lo hi i) (by omega)
    (fun i m' I ↦ ⟨by have := I.le; omega, I.cnt⟩)
    (fun i m' I ↦ t37Body_step lay I) (N := t37N lo hi) ?_) ?_
  · refine ⟨le_rfl, by rw [hN]; vr_val, ?_, ?_, fun v h1 h2 ↦ by omega, by vr_read trC,
      by vr_read nrC, by vr_read sC, by vr_read vbC, ?_⟩
    · rw [Nat.sub_self, Function.iterate_zero_apply]
      simp only [List.length_singleton]
      vr_val
    · rw [Nat.sub_self, Function.iterate_zero_apply]
      intro j hj
      simp only [List.length_singleton, Nat.lt_one_iff] at hj
      subst hj
      simp only [List.reverse_singleton, List.getD_cons_zero, Nat.mul_zero, Nat.add_zero]
      exact ⟨by vr_val, by vr_val⟩
    · refine FrameOn.mono (W := fun x ↦ x = E ∨ x = E + 1 ∨ x = SB + 0 ∨ x = SB + 1) ?_ ?_
      · vr_frame
      · intro x hx; unfold tree37W; omega
  · rintro c m' ⟨I, hc⟩
    exact ⟨fun v hv ↦ I.recs v (by omega) hv, I.fr, by omega⟩

public theorem tree37Build_cost_le {lo hi c : ℕ} (h : lo < hi) (hc : c ≤ 251 * t37N lo hi + 48) :
    c ≤ 502 * (hi - lo) := by
  unfold t37N at hc; omega

public theorem tree37_evFields {m : Mem w} {TR NR VB S lo hi : ℕ} (h : lo < hi)
    (r : ∀ v, v < t37N lo hi → T37Rec m TR NR VB S lo hi v) :
    (∀ v, v < t37N lo hi → Holds m (NR + 8 * v) (if t37IsLf lo hi v then 0 else 1)) ∧
    (∀ v, v < t37N lo hi → Holds m (NR + 8 * v + 2) (VB + v * S)) ∧
    (∀ v, v < t37N lo hi → Holds m (NR + 8 * v + 5) (VB + t37C1 lo hi v * S)) ∧
    (∀ v, v < t37N lo hi → Holds m (NR + 8 * v + 6) (VB + t37C2 lo hi v * S)) ∧
    (∀ v, v < t37N lo hi → t37IsLf lo hi v = false → t37C1 lo hi v < v) ∧
    (∀ v, v < t37N lo hi → t37IsLf lo hi v = false → t37C2 lo hi v < v) :=
  ⟨fun v hv ↦ (r v hv).kind, fun v hv ↦ (r v hv).vb, fun v hv ↦ (r v hv).vb1,
    fun v hv ↦ (r v hv).vb2, fun _ hv hb ↦ (t37_int_blk (B := 0) h hv hb).2.2.1,
    fun _ hv hb ↦ (t37_int_blk (B := 0) h hv hb).2.2.2⟩

public theorem tree37_shape {lo hi B : ℕ} (h : lo < hi) (hB : hi ≤ B) :
    ((List.range (t37N lo hi)).map fun v ↦ ivl B (t37Blk lo hi v).1 (t37Blk lo hi v).2).Perm
      ((treeNodes lo hi).map fun A ↦ ivl B A.1 A.2) ∧
    (∀ v, v < t37N lo hi → t37IsLf lo hi v = true →
      ∃ i : Fin B, (i : ℕ) = (t37Blk lo hi v).1 ∧
        ivl B (t37Blk lo hi v).1 (t37Blk lo hi v).2 = {i}) ∧
    (∀ v, v < t37N lo hi → t37IsLf lo hi v = false →
      ivl B (t37Blk lo hi v).1 (t37Blk lo hi v).2 =
        ivl B (t37Blk lo hi (t37C1 lo hi v)).1 (t37Blk lo hi (t37C1 lo hi v)).2 ∪
          ivl B (t37Blk lo hi (t37C2 lo hi v)).1 (t37Blk lo hi (t37C2 lo hi v)).2 ∧
      (ivl B (t37Blk lo hi (t37C1 lo hi v)).1 (t37Blk lo hi (t37C1 lo hi v)).2).Nonempty ∧
      (ivl B (t37Blk lo hi (t37C2 lo hi v)).1 (t37Blk lo hi (t37C2 lo hi v)).2).Nonempty ∧
      t37C1 lo hi v < v ∧ t37C2 lo hi v < v) := by
  refine ⟨t37_perm B h, fun v hv hb ↦ ?_, fun v hv hb ↦ ?_⟩
  · have b := t37Blk_bounds h hv
    exact ⟨⟨(t37Blk lo hi v).1, by omega⟩, rfl, t37_leaf_blk h hv hb _ rfl⟩
  · obtain ⟨e, -, l1, l2⟩ := t37_int_blk (B := B) h hv hb
    obtain ⟨c1, c2⟩ := t37C_lt (lo := lo) (hi := hi) (v := v) hv
    exact ⟨e, t37_blk_nonempty h c1 hB, t37_blk_nonempty h c2 hB, l1, l2⟩

public theorem tree37_sum_q {n : ℕ} (L : StaticData74 n) (G : SimpleGraph (Fin n)) (Δ : ℕ)
    (i0 : Fin L.B) {top lo hi : ℕ} {rep : ℕ → Fin n} {q : ℕ → ℕ} {lab : ℕ → ℕ → ℕ}
    (h : lo < hi)
    (dict : ∀ v, v < t37N lo hi → IsDict37 top (q v)
      (fun t ↦ projKey L G Δ i0 (ivl L.B (t37Blk lo hi v).1 (t37Blk lo hi v).2) (rep t))
      (lab v)) :
    ∑ v ∈ range (t37N lo hi), q v = treeClassSum L G Δ i0 ((range top).image rep) lo hi :=
  sum_q_eq_treeClassSum L G Δ i0 dict (t37_perm L.B h)

public theorem tree37_bn2 : t37N 0 1 = 1 ∧ t37Blk 0 1 0 = (0, 1) ∧ t37IsLf 0 1 0 = true := by
  decide

public theorem tree37_bn3_three :
    (List.range (t37N 0 3)).map (t37Blk 0 3) = [(2, 3), (1, 2), (1, 3), (0, 1), (0, 3)] ∧
    (List.range (t37N 0 3)).map (t37C1 0 3) = [0, 1, 1, 3, 3] ∧
    (List.range (t37N 0 3)).map (t37C2 0 3) = [0, 1, 0, 3, 2] ∧
    (List.range (t37N 0 3)).map (t37IsLf 0 3) = [true, true, false, true, false] := by
  decide

public theorem tree37_bn3_five :
    (List.range (t37N 0 5)).map (t37Blk 0 5) =
      [(4, 5), (3, 4), (3, 5), (2, 3), (2, 5), (1, 2), (0, 1), (0, 2), (0, 5)] ∧
    (List.range (t37N 0 5)).map (t37C1 0 5) = [0, 1, 1, 3, 3, 5, 6, 6, 7] ∧
    (List.range (t37N 0 5)).map (t37C2 0 5) = [0, 1, 0, 3, 2, 5, 6, 5, 4] := by
  decide

public theorem tree37_bn3_five_rev :
    (List.range (t37N 0 5)).map (t37Blk 0 5) = (treeNodes 0 5).reverse :=
  t37Blk_map (by norm_num)

public theorem tree37Build_realFree (E : ℕ) : (tree37Build E).RealFree = true := rfl

public theorem tree37Build_safe {E : ℕ} {Cat : Catalogue w} {m : Mem w}
    {Q : ℕ → Mem w → Prop} (hs : MemSpec (tree37Build E) m Q) : SafeAtG Cat (tree37Build E) m :=
  SafeAtG.of_realFree_memSpec (tree37Build_realFree E) hs

end Machine

section Inside

open BeyondImp037Param BeyondImp035Partition

public structure InsideEntryAt37 {n : ℕ} (point : UDG.Spec.Input n)
    (m : Mem (wordWidth 96 n)) (L : StaticData74 n) (p : Fin L.count) : Prop where
  st : Static74 m (main37Ctx point L) L
  small : Small35 L (p37Delta n) p
  c128 : Holds m 128 p
  c129 : Holds m 129 (segBase n 27 + 9 * (n + 1))

public theorem insideAddr37 {n : ℕ} (k : ℕ) (hk : k ≤ n) :
    regionBase n .bfsWork ≤ segBase n 27 + 9 * (n + 1) ∧
    segBase n 27 + 9 * (n + 1) + k * k < segBase n 28 ∧
    segBase n 28 < 2 ^ wordWidth 96 n := by
  have fit := segments_fit n
  have q2 := quadratic_le_seg n
  obtain ⟨-, -, -, bB, -⟩ := static74_bases n
  have s27 : segBase n 27 = 27 * seg n := rfl
  have s28 : segBase n 28 = 28 * seg n := rfl
  have kk : k * k ≤ n * n := Nat.mul_le_mul hk hk
  have big : 9 * (n + 1) + n * n + 1 ≤ seg n := by nlinarith
  have pos : 0 < seg n := by omega
  refine ⟨by omega, by omega, by omega⟩

public theorem insideEntry37_adequate {n : ℕ} {point : UDG.Spec.Input n}
    {m : Mem (wordWidth 96 n)} {L : StaticData74 n} {p : Fin L.count}
    (h : InsideEntryAt37 point m L p) :
    regionBase n .bfsWork ≤ segBase n 27 + 9 * (n + 1) ∧
    segBase n 27 + 9 * (n + 1) + (L.piece p).card * (L.piece p).card < 2 ^ wordWidth 96 n ∧
    MemSpec smallInside74 m fun c m' ↦
      (∀ a b (ha : a < (L.piece p).card) (hb : b < (L.piece p).card),
        Holds m' (segBase n 27 + 9 * (n + 1) + a * (L.piece p).card + b)
          (L.inDist (main37Ctx point L).graph p (siMember L p ha) (siMember L p hb))) ∧
      FrameOn (fun x ↦ (130 ≤ x ∧ x < 151) ∨
        (segBase n 27 + 9 * (n + 1) ≤ x ∧
          x < segBase n 27 + 9 * (n + 1) + (L.piece p).card * (L.piece p).card)) m m' ∧
      c ≤ 129 * (L.piece p).card ^ 3 + 103 * (L.piece p).card ^ 2 +
        68 * (L.piece p).card + 109 := by
  have kn : (L.piece p).card ≤ n := (Finset.card_le_univ _).trans (by simp)
  obtain ⟨lo, hi, top⟩ := insideAddr37 (n := n) (L.piece p).card kn
  have xHi : segBase n 27 + 9 * (n + 1) + (L.piece p).card * (L.piece p).card <
      2 ^ wordWidth 96 n := by omega
  exact ⟨lo, xHi, smallInside74_static h.st h.c128 h.c129 lo xHi⟩

public theorem insideEntry37_frame_sub {n : ℕ} {point : UDG.Spec.Input n}
    {m : Mem (wordWidth 96 n)} {L : StaticData74 n} {p : Fin L.count}
    (_h : InsideEntryAt37 point m L p) (x : ℕ)
    (hx : (130 ≤ x ∧ x < 151) ∨ (segBase n 27 + 9 * (n + 1) ≤ x ∧
      x < segBase n 27 + 9 * (n + 1) + (L.piece p).card * (L.piece p).card)) : smWp n x := by
  have kn : (L.piece p).card ≤ n := (Finset.card_le_univ _).trans (by simp)
  obtain ⟨-, hi, -⟩ := insideAddr37 (n := n) (L.piece p).card kn
  have s27 : segBase n 27 ≤ segBase n 27 + 9 * (n + 1) := by omega
  unfold smWp
  omega

public theorem insideEntry37_p_lt {n : ℕ} {point : UDG.Spec.Input n}
    {m : Mem (wordWidth 96 n)} {L : StaticData74 n} {p : Fin L.count}
    (h : InsideEntryAt37 point m L p) : (p : ℕ) < 2 ^ wordWidth 96 n := by
  have pn : (p : ℕ) < n := lt_of_lt_of_le p.isLt h.st.valid.count_le
  obtain ⟨-, hi, top⟩ := insideAddr37 (n := n) 0 (Nat.zero_le n)
  omega

private theorem holds_inj {w a x y : ℕ} {m : Mem w} (hx : Holds m a x) (hy : Holds m a y)
    (xw : x < 2 ^ w) (yw : y < 2 ^ w) : x = y := by
  rw [Holds, hy] at hx
  have := congrArg BitVec.toNat (Value.word.inj (Option.some.inj hx))
  simp only [BitVec.toNat_ofNat, Nat.mod_eq_of_lt xw, Nat.mod_eq_of_lt yw] at this
  exact this.symm

public theorem bn9_piece_mismatch {n : ℕ} {point : UDG.Spec.Input n}
    {m : Mem (wordWidth 96 n)} {L : StaticData74 n} {p : Fin L.count} {q : ℕ}
    (hq : Holds m 128 q) (qw : q < 2 ^ wordWidth 96 n) (hne : q ≠ p) :
    ¬ InsideEntryAt37 point m L p := fun h ↦
  hne (holds_inj hq h.c128 qw (insideEntry37_p_lt h))

public theorem bn9_dest_mismatch {n : ℕ} {point : UDG.Spec.Input n}
    {m : Mem (wordWidth 96 n)} {L : StaticData74 n} {p : Fin L.count} {X : ℕ}
    (hX : Holds m 129 X) (xw : X < 2 ^ wordWidth 96 n)
    (hne : X ≠ segBase n 27 + 9 * (n + 1)) : ¬ InsideEntryAt37 point m L p := fun h ↦ by
  obtain ⟨-, hi, top⟩ := insideAddr37 (n := n) 0 (Nat.zero_le n)
  exact hne (holds_inj hX h.c129 xw (by omega))

public theorem bn10_guard {n : ℕ} {point : UDG.Spec.Input n}
    {m : Mem (wordWidth 96 n)} {L : StaticData74 n} {p : Fin L.count}
    (hg : ¬ Small35 L (p37Delta n) p) : ¬ InsideEntryAt37 point m L p :=
  fun h ↦ hg h.small

@[expose] public def smPieceTail37 : Stmt :=
  .seq (copyWordCell 180 151)
  (.seq (copyWordCell 178 152)
  (.seq (copyWordCell 179 153)
  (.seq (copyWordCell 181 154)
  (.seq smallCross74
  (.seq (wordOpCell .lt 156 208 155) (ccSel 156 155 208))))))

public theorem smPiece_eq_inside37 :
    smPiece = .seq (copyWordCell 180 160)
      (.seq (copyWordCell 177 161)
      (.seq scProgram
      (.seq (copyWordCell 169 181)
      (.seq (copyWordCell 180 128)
      (.seq (copyWordCell 178 129)
      (.seq smallInside74 smPieceTail37)))))) := rfl

public theorem smEntry36_dest {n : ℕ} {point : UDG.Spec.Input n}
    {m : Mem (wordWidth 96 n)} {L : StaticData74 n} {p : Fin L.count} {a : ℕ}
    (h : UDG.Ram.SmEntryAt36 point m L p a) : Holds m 178 (segBase n 27 + 9 * (n + 1)) :=
  h.c178

end Inside

end BeyondImp037SmallTree

#print axioms BeyondImp037SmallTree.t37Step_nil_iter
#print axioms BeyondImp037SmallTree.t37At_add
#print axioms BeyondImp037SmallTree.t37Step_leaf
#print axioms BeyondImp037SmallTree.t37Step_int
#print axioms BeyondImp037SmallTree.t37_run
#print axioms BeyondImp037SmallTree.t37_map_root
#print axioms BeyondImp037SmallTree.t37_iter_root
#print axioms BeyondImp037SmallTree.t37_length
#print axioms BeyondImp037SmallTree.t37At_eq_getElem
#print axioms BeyondImp037SmallTree.t37At_mem
#print axioms BeyondImp037SmallTree.t37At_bounds
#print axioms BeyondImp037SmallTree.t37_lt_of_ne_nil
#print axioms BeyondImp037SmallTree.t37_stack_cons
#print axioms BeyondImp037SmallTree.t37Blk_map
#print axioms BeyondImp037SmallTree.t37_perm
#print axioms BeyondImp037SmallTree.t37Blk_bounds
#print axioms BeyondImp037SmallTree.t37_children
#print axioms BeyondImp037SmallTree.T37Ok.step
#print axioms BeyondImp037SmallTree.T37Ok.iter
#print axioms BeyondImp037SmallTree.T37Ok.length_le
#print axioms BeyondImp037SmallTree.t37_stack_le
#print axioms BeyondImp037SmallTree.t37_leaf_blk
#print axioms BeyondImp037SmallTree.t37_int_blk
#print axioms BeyondImp037SmallTree.t37_blk_nonempty
#print axioms BeyondImp037SmallTree.t37C_lt
#print axioms BeyondImp037SmallTree.storeConstIndirect37_spec
#print axioms BeyondImp037SmallTree.eval_mul37
#print axioms BeyondImp037SmallTree.t37Pop_spec
#print axioms BeyondImp037SmallTree.t37LeafBr_spec
#print axioms BeyondImp037SmallTree.t37IntA_spec
#print axioms BeyondImp037SmallTree.t37IntB_spec
#print axioms BeyondImp037SmallTree.t37IntBr_spec
#print axioms BeyondImp037SmallTree.T37Rec.of_frame
#print axioms BeyondImp037SmallTree.rev_getD_lt
#print axioms BeyondImp037SmallTree.rev_getD_top
#print axioms BeyondImp037SmallTree.t37Body_step
#print axioms BeyondImp037SmallTree.tree37Build_spec
#print axioms BeyondImp037SmallTree.tree37Build_cost_le
#print axioms BeyondImp037SmallTree.tree37_evFields
#print axioms BeyondImp037SmallTree.tree37_shape
#print axioms BeyondImp037SmallTree.tree37_sum_q
#print axioms BeyondImp037SmallTree.tree37_bn2
#print axioms BeyondImp037SmallTree.tree37_bn3_three
#print axioms BeyondImp037SmallTree.tree37_bn3_five
#print axioms BeyondImp037SmallTree.tree37_bn3_five_rev
#print axioms BeyondImp037SmallTree.tree37Build_realFree
#print axioms BeyondImp037SmallTree.tree37Build_safe
#print axioms BeyondImp037SmallTree.insideAddr37
#print axioms BeyondImp037SmallTree.insideEntry37_adequate
#print axioms BeyondImp037SmallTree.insideEntry37_frame_sub
#print axioms BeyondImp037SmallTree.insideEntry37_p_lt
#print axioms BeyondImp037SmallTree.bn9_piece_mismatch
#print axioms BeyondImp037SmallTree.bn9_dest_mismatch
#print axioms BeyondImp037SmallTree.bn10_guard
#print axioms BeyondImp037SmallTree.smPiece_eq_inside37
#print axioms BeyondImp037SmallTree.smEntry36_dest
