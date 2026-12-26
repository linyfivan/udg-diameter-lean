module

public import Total74Audit
public import Boundary74LayerAudit
public import Bfs74SpecAudit

namespace BaselineAudit
open UDG.Ram

@[expose] public noncomputable def bdKey74 {n : ℕ} (G : SimpleGraph (Fin n)) (b : Fin n)
    (t : ℕ) : ℕ :=
  if h : t < n then G.dist b ⟨t, h⟩ else 0

@[expose] public def eqCount74 (key : ℕ → ℕ) (r j : ℕ) : ℕ :=
  ((List.range j).filter (fun x ↦ key x = r)).length

@[expose] public def bdPos74 (key : ℕ → ℕ) (k t : ℕ) : ℕ :=
  bdLayerCount key k (key t) + eqCount74 key (key t) t

public theorem eqCount74_zero (key : ℕ → ℕ) (r : ℕ) : eqCount74 key r 0 = 0 := by
  simp [eqCount74]

public theorem eqCount74_succ (key : ℕ → ℕ) (r j : ℕ) :
    eqCount74 key r (j + 1) = eqCount74 key r j + if key j = r then 1 else 0 := by
  unfold eqCount74
  rw [List.range_succ, List.filter_append, List.length_append]
  by_cases h : key j = r <;> simp [h]

public theorem eqCount74_le (key : ℕ → ℕ) (r j : ℕ) : eqCount74 key r j ≤ j := by
  unfold eqCount74
  exact (List.length_filter_le _ _).trans (by simp)

public theorem eqCount74_eq_card (key : ℕ → ℕ) (r k : ℕ) :
    eqCount74 key r k = ((Finset.range k).filter (fun t ↦ key t = r)).card := by
  unfold eqCount74
  rw [← List.toFinset_card_of_nodup (List.nodup_range.filter _)]
  congr 1
  ext t
  simp

public theorem bdLayerCount74_zero (key : ℕ → ℕ) (k : ℕ) : bdLayerCount key k 0 = 0 := by
  simp [bdLayerCount]

public theorem filter_range_getElem_eqCount74 (key : ℕ → ℕ) {k t : ℕ} (ht : t < k) :
    ∃ h : eqCount74 key (key t) t < ((List.range k).filter (fun x ↦ key x = key t)).length,
      ((List.range k).filter (fun x ↦ key x = key t))[eqCount74 key (key t) t] = t := by
  obtain ⟨c, rfl⟩ : ∃ c, k = t + 1 + c := ⟨k - (t + 1), by omega⟩
  have split : List.range (t + 1 + c) =
      List.range t ++ t :: (List.range c).map (fun x ↦ t + 1 + x) := by
    rw [List.range_add, List.range_succ, List.append_assoc, List.singleton_append]
  rw [split, List.filter_append, List.filter_cons_of_pos (by simp)]
  unfold eqCount74
  refine ⟨by simp, ?_⟩
  rw [List.getElem_append_right (by simp)]
  simp

public theorem IsStableOrder.getElem_bdPos74 {key : ℕ → ℕ} {k : ℕ} {ord : List ℕ}
    (h : IsStableOrder key k ord) {t : ℕ} (ht : t < k) :
    ∃ hp : bdPos74 key k t < ord.length, ord[bdPos74 key k t] = t := by
  obtain ⟨he, ge⟩ := filter_range_getElem_eqCount74 key ht
  have seg := bdLayer_stable_segment h (key t)
  have len := h.length
  have le' := bdLayerCount_le key k (key t + 1)
  have succ := bdLayerCount_succ key k (key t)
  have heS : eqCount74 key (key t) t <
      ((ord.drop (bdLayerCount key k (key t))).take
        (bdLayerCount key k (key t + 1) - bdLayerCount key k (key t))).length := by
    rw [seg]; exact he
  simp only [List.length_take, List.length_drop] at heS
  have hp : bdPos74 key k t < ord.length := by unfold bdPos74; omega
  refine ⟨hp, ?_⟩
  have g := List.getElem_of_eq seg (i := eqCount74 key (key t) t) (by simp; omega)
  rw [ge] at g
  refine Eq.trans ?_ g
  simp [bdPos74, List.getElem_take, List.getElem_drop]

public theorem exists_isStableOrder74 (key : ℕ → ℕ) (k : ℕ) : ∃ ord, IsStableOrder key k ord := by
  obtain ⟨xs, hxs⟩ : ∃ xs, xs = (List.range k).map (fun i ↦ key i * k + i) := ⟨_, rfl⟩
  have xsNodup : xs.Nodup := by
    rw [hxs]
    refine List.Nodup.map_on ?_ List.nodup_range
    intro i hi j hj e
    have := congrArg (· % k) e
    rwa [Nat.add_comm, Nat.add_mul_mod_self_right, Nat.mod_eq_of_lt (List.mem_range.mp hi),
      Nat.add_comm, Nat.add_mul_mod_self_right, Nat.mod_eq_of_lt (List.mem_range.mp hj)] at this
  have perm := List.mergeSort_perm xs (fun a b ↦ decide (a ≤ b))
  have sorted := List.pairwise_mergeSort (le := fun a b ↦ decide (a ≤ b))
    (by intro a b c; simp only [decide_eq_true_eq]; omega)
    (by intro a b; simp only [Bool.or_eq_true, decide_eq_true_eq]; omega)
    xs
  have nd : (xs.mergeSort fun a b ↦ decide (a ≤ b)).Nodup := perm.nodup_iff.mpr xsNodup
  subst hxs
  refine ⟨_, order74_packed_isStableOrder (key := key) perm ?_⟩
  refine (sorted.and nd).imp fun h ↦ ?_
  obtain ⟨h1, h2⟩ := h
  simp only [decide_eq_true_eq] at h1
  omega

public theorem card_dist_lt_eq_bdLayerCount {n : ℕ} (G : SimpleGraph (Fin n)) (b : Fin n)
    (r : ℕ) :
    (Finset.univ.filter fun t : Fin n ↦ G.dist b t < r).card = bdLayerCount (bdKey74 G b) n r := by
  unfold bdLayerCount
  refine Finset.card_bij (fun t _ ↦ (t : ℕ)) ?_ ?_ ?_
  · intro t ht
    simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_range] at ht ⊢
    refine ⟨t.isLt, ?_⟩
    simpa [bdKey74, t.isLt] using ht
  · intro a _ c _ e
    exact Fin.ext e
  · intro t ht
    simp only [Finset.mem_filter, Finset.mem_range] at ht
    refine ⟨⟨t, ht.1⟩, ?_, rfl⟩
    simp only [Finset.mem_filter, Finset.mem_univ, true_and]
    simpa [bdKey74, ht.1] using ht.2

public theorem FrameOn.of_move74 {w C dst len : ℕ} {m m' : Mem w}
    (k : Keeps (C + 4) dst (dst + len) m m') (s : Same 0 C m m') :
    FrameOn (fun a ↦ (C ≤ a ∧ a < C + 4) ∨ (dst ≤ a ∧ a < dst + len)) m m' := by
  intro i fi wi
  simp only [not_or, not_and, not_lt] at wi
  by_cases h : i < C
  · exact s i fi (Nat.zero_le _) h
  · have h1 := wi.1 (by omega)
    by_cases h2 : dst ≤ i
    · exact k i fi h1 (Or.inr (wi.2 h2))
    · exact k i fi h1 (Or.inl (by omega))

@[expose] public def bdZeroBody74 : Stmt :=
  .seq (storeWordDeref 184 181 0) (.seq (addConstCell 181 181 1) (subConstCell 180 180 1))

public theorem bdZeroLoop74_spec {w N Ob : ℕ} {m : Mem w} (ctl : 256 ≤ Ob) (fit : Ob + N < 2 ^ w)
    (cnt : Holds m 180 N) (ptr : Holds m 181 Ob) (zero : Holds m 184 0) :
    MemSpec (whileCell 180 bdZeroBody74) m fun k m' ↦
      (∀ r, r < N → Holds m' (Ob + r) 0) ∧
      FrameOn (fun a ↦ (180 ≤ a ∧ a < 185) ∨ (Ob ≤ a ∧ a < Ob + N)) m m' ∧
      k ≤ 23 * N + 3 := by
  refine MemSpec.mono (MemSpec.countdown_const (c := 19)
    (fun i m' ↦ i ≤ N ∧ Holds m' 180 i ∧ Holds m' 181 (Ob + (N - i)) ∧ Holds m' 184 0 ∧
      (∀ r, r < N - i → Holds m' (Ob + r) 0) ∧
      FrameOn (fun a ↦ (180 ≤ a ∧ a < 185) ∨ (Ob ≤ a ∧ a < Ob + N)) m m')
    (by omega) ?_ ?_ (N := N) ?_) ?_
  · rintro i m' ⟨hle, hc, -⟩
    exact ⟨by omega, hc⟩
  · rintro i m₁ ⟨hle, hcnt, hptr, hz, done, f⟩
    unfold bdZeroBody74
    mstep storeWordDeref_spec (src := 184) (ptrSlot := 181) (off := 0) (p := Ob + (N - (i + 1)))
      hz hptr
    mstep addConstCell_spec (by cell_read)
    mlast subConstCell_spec (by cell_read)
    refine ⟨⟨by omega, by vr_val, by vr_val, by vr_read hz, ?_, ?_⟩, by omega⟩
    · intro r hr
      by_cases h : r = N - (i + 1)
      · subst h
        vr_val
      · have := done r (by omega)
        vr_read this
    · vr_frame
  · exact ⟨le_rfl, cnt, by simpa using ptr, zero, fun r hr ↦ by omega, FrameOn.refl _ _⟩
  · rintro k m' ⟨⟨-, -, -, -, done, f⟩, hk⟩
    exact ⟨fun r hr ↦ done r (by omega), f, by omega⟩

@[expose] public def bdCountBody74 : Stmt :=
  .seq (derefWordCell 181 0 183)
  (.seq (order74OpCells .add 182 185 183)
  (.seq (derefWordCell 182 1 184)
  (.seq (addConstCell 184 184 1)
  (.seq (storeWordDeref 184 182 1)
  (.seq (addConstCell 181 181 1) (subConstCell 180 180 1))))))

public theorem bdCountLoop74_spec {w n Ob Dd : ℕ} {key : ℕ → ℕ} {m : Mem w}
    (ctl : 256 ≤ Ob) (sep : Ob + n + 1 ≤ Dd) (fit : Dd + n < 2 ^ w)
    (keyLt : ∀ t, t < n → key t < n)
    (dCells : ∀ t, t < n → Holds m (Dd + t) (key t))
    (base : Holds m 185 Ob) (cnt : Holds m 180 n) (ptr : Holds m 181 Dd)
    (zeros : ∀ r, r < n + 1 → Holds m (Ob + r) 0) :
    MemSpec (whileCell 180 bdCountBody74) m fun k m' ↦
      Holds m' Ob 0 ∧ (∀ s, s < n → Holds m' (Ob + (s + 1)) (eqCount74 key s n)) ∧
      FrameOn (fun a ↦ (180 ≤ a ∧ a < 185) ∨ (Ob + 1 ≤ a ∧ a < Ob + n + 1)) m m' ∧
      k ≤ 50 * n + 3 := by
  refine MemSpec.mono (MemSpec.countdown_const (c := 46)
    (fun i m' ↦ i ≤ n ∧ Holds m' 180 i ∧ Holds m' 181 (Dd + (n - i)) ∧
      (∀ s, s < n → Holds m' (Ob + (s + 1)) (eqCount74 key s (n - i))) ∧
      FrameOn (fun a ↦ (180 ≤ a ∧ a < 185) ∨ (Ob + 1 ≤ a ∧ a < Ob + n + 1)) m m')
    (by omega) ?_ ?_ (N := n) ?_) ?_
  · rintro i m' ⟨hle, hc, -⟩
    exact ⟨by omega, hc⟩
  · rintro i m₁ ⟨hle, hcnt, hptr, cnts, f⟩
    have ht : n - (i + 1) < n := by omega
    have kt := keyLt _ ht
    have rd : Holds m₁ (Dd + (n - (i + 1)) + 0) (key (n - (i + 1))) := by
      rw [Nat.add_zero, Holds, f.read (by omega) (by omega)]
      exact dCells _ ht
    have rb : Holds m₁ 185 Ob := by
      rw [Holds, f.read (by omega) (by omega)]
      exact base
    have rc : Holds m₁ (Ob + key (n - (i + 1)) + 1)
        (eqCount74 key (key (n - (i + 1))) (n - (i + 1))) := by
      have := cnts (key (n - (i + 1))) kt
      rw [show n - (i + 1 + 0) = n - (i + 1) by omega, ← Nat.add_assoc] at this
      exact this
    unfold bdCountBody74
    mstep derefWordCell_spec hptr rd
    mstep order74AddCells_spec (by vr_read rb) (by cell_read)
    mstep derefWordCell_spec (p := Ob + key (n - (i + 1))) (by cell_read) (by vr_read rc)
    mstep addConstCell_spec (by cell_read)
    mstep storeWordDeref_spec (p := Ob + key (n - (i + 1))) (by cell_read) (by cell_read)
    mstep addConstCell_spec (by cell_read)
    mlast subConstCell_spec (by cell_read)
    refine ⟨⟨by omega, by vr_val, by vr_val, ?_, ?_⟩, by omega⟩
    · intro s hs
      rw [show n - i = n - (i + 1) + 1 by omega, eqCount74_succ]
      by_cases hsk : key (n - (i + 1)) = s
      · subst hsk
        simp only [↓reduceIte]
        rw [← Nat.add_assoc]
        vr_val
      · simp only [hsk, ↓reduceIte, Nat.add_zero]
        have := cnts s hs
        rw [show n - (i + 1 + 0) = n - (i + 1) by omega] at this
        vr_read this
    · vr_frame
  · refine ⟨le_rfl, cnt, by simpa using ptr, fun s hs ↦ ?_, FrameOn.refl _ _⟩
    rw [Nat.sub_self, eqCount74_zero]
    exact zeros (s + 1) (by omega)
  · rintro k m' ⟨⟨-, -, -, cnts, f⟩, hk⟩
    refine ⟨?_, fun s hs ↦ by simpa using cnts s hs, f, by omega⟩
    rw [Holds, f.read (by omega) (by omega)]
    simpa using zeros 0 (by omega)

@[expose] public def bdPrefixBody74 : Stmt :=
  .seq (derefWordCell 181 0 183)
  (.seq (derefWordCell 181 1 184)
  (.seq (order74OpCells .add 184 184 183)
  (.seq (storeWordDeref 184 181 1)
  (.seq (addConstCell 181 181 1) (subConstCell 180 180 1)))))

public theorem bdPrefixLoop74_spec {w n Ob : ℕ} {key : ℕ → ℕ} {m : Mem w}
    (ctl : 256 ≤ Ob) (fit : Ob + n + 1 < 2 ^ w)
    (cnt : Holds m 180 n) (ptr : Holds m 181 Ob) (zero : Holds m Ob 0)
    (eqs : ∀ s, s < n → Holds m (Ob + (s + 1)) (eqCount74 key s n)) :
    MemSpec (whileCell 180 bdPrefixBody74) m fun k m' ↦
      (∀ r, r ≤ n → Holds m' (Ob + r) (bdLayerCount key n r)) ∧
      FrameOn (fun a ↦ (180 ≤ a ∧ a < 185) ∨ (Ob + 1 ≤ a ∧ a < Ob + n + 1)) m m' ∧
      k ≤ 44 * n + 3 := by
  refine MemSpec.mono (MemSpec.countdown_const (c := 40)
    (fun i m' ↦ i ≤ n ∧ Holds m' 180 i ∧ Holds m' 181 (Ob + (n - i)) ∧
      (∀ r, r ≤ n - i → Holds m' (Ob + r) (bdLayerCount key n r)) ∧
      (∀ s, n - i ≤ s → s < n → Holds m' (Ob + (s + 1)) (eqCount74 key s n)) ∧
      FrameOn (fun a ↦ (180 ≤ a ∧ a < 185) ∨ (Ob + 1 ≤ a ∧ a < Ob + n + 1)) m m')
    (by omega) ?_ ?_ (N := n) ?_) ?_
  · rintro i m' ⟨hle, hc, -⟩
    exact ⟨by omega, hc⟩
  · rintro i m₁ ⟨hle, hcnt, hptr, lows, highs, f⟩
    have r0 : Holds m₁ (Ob + (n - (i + 1)) + 0) (bdLayerCount key n (n - (i + 1))) := by
      rw [Nat.add_zero]
      exact lows _ (by omega)
    have r1 : Holds m₁ (Ob + (n - (i + 1)) + 1) (eqCount74 key (n - (i + 1)) n) := by
      rw [Nat.add_assoc]
      exact highs _ (by omega) (by omega)
    have sum : eqCount74 key (n - (i + 1)) n + bdLayerCount key n (n - (i + 1)) =
        bdLayerCount key n (n - (i + 1) + 1) := by
      rw [bdLayerCount_succ, eqCount74_eq_card]
      omega
    unfold bdPrefixBody74
    mstep derefWordCell_spec hptr r0
    mstep derefWordCell_spec (p := Ob + (n - (i + 1))) (by cell_read) (by vr_read r1)
    mstep order74AddCells_spec (by cell_read) (by cell_read)
    mstep storeWordDeref_spec (p := Ob + (n - (i + 1))) (by cell_read) (by cell_read)
    mstep addConstCell_spec (by cell_read)
    mlast subConstCell_spec (by cell_read)
    refine ⟨⟨by omega, by vr_val, by vr_val, ?_, ?_, ?_⟩, by omega⟩
    · intro r hr
      by_cases h : r = n - (i + 1) + 1
      · subst h
        rw [← sum, ← Nat.add_assoc]
        vr_val
      · have := lows r (by omega)
        vr_read this
    · intro s hs1 hs2
      have := highs s (by omega) hs2
      vr_read this
    · vr_frame
  · refine ⟨le_rfl, cnt, by simpa using ptr, fun r hr ↦ ?_, fun s _ hs ↦ eqs s hs,
      FrameOn.refl _ _⟩
    obtain rfl : r = 0 := by omega
    rw [bdLayerCount74_zero, Nat.add_zero]
    exact zero
  · rintro k m' ⟨⟨-, -, -, lows, -, f⟩, hk⟩
    exact ⟨fun r hr ↦ lows r (by omega), f, by omega⟩

@[expose] public def bdPlaceBody74 : Stmt :=
  .seq (derefWordCell 181 0 183)
  (.seq (order74OpCells .add 183 187 183)
  (.seq (derefWordCell 183 0 184)
  (.seq (addConstCell 184 184 1)
  (.seq (storeWordDeref 184 183 0)
  (.seq (order74OpCells .add 183 186 184)
  (.seq (subConstCell 183 183 1)
  (.seq (storeWordDeref 182 183 0)
  (.seq (addConstCell 181 181 1)
  (.seq (addConstCell 182 182 1) (subConstCell 180 180 1))))))))))

public theorem bdPlaceLoop74_spec {w n Pb Lb Dd : ℕ} {key : ℕ → ℕ} {m : Mem w}
    (ctl : 256 ≤ Pb) (sepPL : Pb + n ≤ Lb) (sepLD : Lb + n ≤ Dd) (fit : Dd + n < 2 ^ w)
    (keyLt : ∀ t, t < n → key t < n)
    (posLt : ∀ t, t < n → bdPos74 key n t < n)
    (posInj : ∀ t t', t < n → t' < n → bdPos74 key n t = bdPos74 key n t' → t = t')
    (dCells : ∀ t, t < n → Holds m (Dd + t) (key t))
    (pCells : ∀ r, r < n → Holds m (Pb + r) (bdLayerCount key n r))
    (pb : Holds m 187 Pb) (lb : Holds m 186 Lb) (cnt : Holds m 180 n) (ptr : Holds m 181 Dd)
    (idx : Holds m 182 0) :
    MemSpec (whileCell 180 bdPlaceBody74) m fun k m' ↦
      (∀ t, t < n → Holds m' (Lb + bdPos74 key n t) t) ∧
      FrameOn (fun a ↦ (180 ≤ a ∧ a < 185) ∨ (Pb ≤ a ∧ a < Pb + n) ∨ (Lb ≤ a ∧ a < Lb + n))
        m m' ∧
      k ≤ 76 * n + 3 := by
  refine MemSpec.mono (MemSpec.countdown_const (c := 72)
    (fun i m' ↦ i ≤ n ∧ Holds m' 180 i ∧ Holds m' 181 (Dd + (n - i)) ∧ Holds m' 182 (n - i) ∧
      (∀ r, r < n → Holds m' (Pb + r) (bdLayerCount key n r + eqCount74 key r (n - i))) ∧
      (∀ t, t < n - i → Holds m' (Lb + bdPos74 key n t) t) ∧
      FrameOn (fun a ↦ (180 ≤ a ∧ a < 185) ∨ (Pb ≤ a ∧ a < Pb + n) ∨ (Lb ≤ a ∧ a < Lb + n))
        m m')
    (by omega) ?_ ?_ (N := n) ?_) ?_
  · rintro i m' ⟨hle, hc, -⟩
    exact ⟨by omega, hc⟩
  · rintro i m₁ ⟨hle, hcnt, hptr, hidx, ps, ls, f⟩
    have ht : n - (i + 1) < n := by omega
    have kt := keyLt _ ht
    have pt := posLt _ ht
    have hpos : bdPos74 key n (n - (i + 1)) =
        bdLayerCount key n (key (n - (i + 1))) + eqCount74 key (key (n - (i + 1))) (n - (i + 1)) :=
      rfl
    have rd : Holds m₁ (Dd + (n - (i + 1)) + 0) (key (n - (i + 1))) := by
      rw [Nat.add_zero, Holds, f.read (by omega) (by omega)]
      exact dCells _ ht
    have r187 : Holds m₁ 187 Pb := by
      rw [Holds, f.read (by omega) (by omega)]
      exact pb
    have r186 : Holds m₁ 186 Lb := by
      rw [Holds, f.read (by omega) (by omega)]
      exact lb
    have rP : Holds m₁ (Pb + key (n - (i + 1)) + 0) (bdPos74 key n (n - (i + 1))) := by
      have := ps _ kt
      rw [show n - (i + 1 + 0) = n - (i + 1) by omega] at this
      rw [Nat.add_zero, hpos]
      exact this
    unfold bdPlaceBody74
    mstep derefWordCell_spec hptr rd
    mstep order74AddCells_spec (by vr_read r187) (by cell_read)
    mstep derefWordCell_spec (p := Pb + key (n - (i + 1))) (by cell_read) (by vr_read rP)
    mstep addConstCell_spec (by cell_read)
    mstep storeWordDeref_spec (p := Pb + key (n - (i + 1))) (by cell_read) (by cell_read)
    mstep order74AddCells_spec (by vr_read r186) (by cell_read)
    mstep subConstCell_spec (by cell_read)
    mstep storeWordDeref_spec (p := Lb + (bdPos74 key n (n - (i + 1)) + 1) - 1) (by cell_read)
      (by cell_read)
    mstep addConstCell_spec (by cell_read)
    mstep addConstCell_spec (by cell_read)
    mlast subConstCell_spec (by cell_read)
    refine ⟨⟨by omega, by vr_val, by vr_val, by vr_val, ?_, ?_, ?_⟩, by omega⟩
    · intro r hr
      rw [show n - i = n - (i + 1) + 1 by omega, eqCount74_succ]
      by_cases hrk : key (n - (i + 1)) = r
      · subst hrk
        simp only [↓reduceIte]
        vr_val
      · simp only [hrk, ↓reduceIte, Nat.add_zero]
        have := ps r hr
        rw [show n - (i + 1 + 0) = n - (i + 1) by omega] at this
        vr_read this
    · intro t htl
      by_cases htt : t = n - (i + 1)
      · subst htt
        rw [show Lb + bdPos74 key n (n - (i + 1)) =
          Lb + (bdPos74 key n (n - (i + 1)) + 1) - 1 + 0 by omega]
        vr_val
      · have hne : bdPos74 key n t ≠ bdPos74 key n (n - (i + 1)) := fun e ↦
          htt (posInj _ _ (by omega) ht e)
        have tl := posLt t (by omega)
        have := ls t (by omega)
        vr_read this
    · vr_frame
  · refine ⟨le_rfl, cnt, by simpa using ptr, by simpa using idx, fun r hr ↦ ?_,
      fun t ht ↦ by omega, FrameOn.refl _ _⟩
    rw [Nat.sub_self, eqCount74_zero, Nat.add_zero]
    exact pCells r hr
  · rintro k m' ⟨⟨-, -, -, -, -, ls, f⟩, hk⟩
    exact ⟨fun t ht ↦ ls t (by omega), f, by omega⟩

public theorem supBelow_apDist_eq_ecc {n : ℕ} {G : SimpleGraph (Fin n)} (conn : G.Connected)
    (b : Fin n) : supBelow (apDist G b) n = StaticData74.ecc G b := by
  unfold supBelow StaticData74.ecc
  have e : (Finset.univ.filter fun v : Fin n ↦ (v : ℕ) < n) = Finset.univ := by
    ext v
    simp
  rw [e]
  exact Finset.sup_congr rfl fun v _ ↦ apDist_of_reachable (conn.preconnected b v)

@[expose] public def bdRowHead74 (bfs : Stmt) : Stmt :=
  .seq (addConstCell 183 (dir74Base .staticData) 22)
  (.seq (bumpCell 183 183 dir74N 6)
  (.seq (order74OpCells .add 183 183 176)
  (.seq (derefWordCell 183 0 177)
  (.seq (subCells 178 dir74N dir74N)
  (.seq (subCells 179 dir74N dir74N)
  (.seq (copyWordCell dir74N 180)
  (.seq (addConstCell 181 (dir74Base .bfsWork) 16)
  (.seq (subCells 182 180 180)
  (.seq (whileCell 180 apSeedBody)
  (.seq (storeWordDeref dir74N (dir74Base .bfsWork) 0)
  (.seq bfs
  (.seq (copyWordCell dir74N 180)
  (.seq (addConstCell 181 (dir74Base .bfsWork) 17)
  (.seq (bumpCell 181 181 dir74N 1) (whileCell 180 apScanBody)))))))))))))))

@[expose] public def BdHeadFrame74 (n : ℕ) (a : ℕ) : Prop :=
  a < 128 ∨ (177 ≤ a ∧ a < 185) ∨ (256 ≤ a ∧ a < seg n) ∨
    (regionBase n .bfsWork ≤ a ∧ a < regionBase n .bfsWork + seg n)

public theorem bdRowHead74_spec
    {Ready : ∀ n : ℕ, Section74Context n → Mem (wordWidth 96 n) → Prop}
    {bfs : Stmt} {T : ℕ → ℕ} (hbfs : BfsSeeds74 Ready bfs T)
    {n : ℕ} {ctx : Section74Context n} {m : Mem (wordWidth 96 n)} {i : ℕ} (b : Fin n)
    (dir : Dir74 m n ctx.Δ) (input : InputAt m (regionBase n .input) ctx.point)
    (ready : Ready n ctx m) (conn : ctx.graph.Connected) (hi : i < n)
    (iCell : Holds m 176 i) (bCell : Holds m (regionBase n .staticData + stVec n 6 + i) b) :
    MemSpec (bdRowHead74 bfs) m fun k m' ↦
      (∀ t : Fin n, Holds m' (bfsDist74 n + t) (ctx.graph.dist b t)) ∧
      Holds m' 178 (StaticData74.ecc ctx.graph b) ∧ Holds m' 176 i ∧
      Ready n ctx m' ∧ FrameOn (BdHeadFrame74 n) m m' ∧ k ≤ T n + 87 * n + 100 := by
  obtain ⟨bI, bT, bS, bB, -⟩ := static74_bases n
  have low := low_le_seg n
  have fits := static74_fits n
  have mb := bfs74_mailbox n
  have hN : dir74N = 193 := rfl
  have hdW : dir74Base .bfsWork = 228 := rfl
  have hdS : dir74Base .staticData = 227 := rfl
  have hS6 := static74_cell_lt (stVec_lt (n := n) (k := 6) (by norm_num) hi.le)
  unfold stVec at hS6
  obtain ⟨dN, -, -, -, dB⟩ := id dir
  have dW := dB .bfsWork
  have dS := dB .staticData
  have bC : Holds m (regionBase n .staticData + 22 + 6 * n + i + 0) b := by
    rw [show regionBase n .staticData + 22 + 6 * n + i + 0 =
      regionBase n .staticData + stVec n 6 + i by unfold stVec; omega]
    exact bCell
  unfold bdRowHead74
  mstep addConstCell_spec (by vr_read dS)
  mstep bumpCell_spec (by vr_read) (by vr_read dN)
  mstep order74AddCells_spec (by vr_read) (by vr_read iCell)
  mstep derefWordCell_spec (p := regionBase n .staticData + 22 + 6 * n + i) (by vr_read)
    (by vr_read bC)
  mstep subCells_spec (by vr_read dN) (by vr_read dN)
  mstep subCells_spec (by vr_read dN) (by vr_read dN)
  mstep copyWordCell_spec (by vr_read dN)
  mstep addConstCell_spec (by vr_read dW)
  mstep subCells_spec (by vr_read) (by vr_read)

  refine MemSpec.bind (apSeedLoop_spec (Sd := regionBase n .bfsWork + 16) (si := (b : ℕ))
    b.isLt (by omega) (by omega) (by vr_val) (by vr_val) (by vr_val) (by vr_read)) ?_
  rintro k₄ m₄ ⟨marks, f₄, c₄⟩
  have r176 : Holds m₄ 176 i := by
    unfold Holds
    rw [f₄.read (i := 176) (by omega) (by omega)]
    vr_read iCell
  have r178 : Holds m₄ 178 0 := by
    unfold Holds
    rw [f₄.read (i := 178) (by omega) (by omega)]
    vr_val
  have r179 : Holds m₄ 179 0 := by
    unfold Holds
    rw [f₄.read (i := 179) (by omega) (by omega)]
    vr_val
  have n4 : m₄ (BitVec.ofNat _ dir74N) = some (.word (BitVec.ofNat _ n)) := by
    rw [f₄.read (i := dir74N) (by omega) (by omega)]
    vr_read dN
  have w4 : m₄ (BitVec.ofNat _ (dir74Base .bfsWork)) =
      some (.word (BitVec.ofNat _ (regionBase n .bfsWork))) := by
    rw [f₄.read (i := dir74Base .bfsWork) (by omega) (by omega)]
    vr_read dW
  mstep storeWordDeref_spec (p := regionBase n .bfsWork) n4 w4

  have fA : FrameOn (fun a ↦ (177 ≤ a ∧ a < 185) ∨
      (regionBase n .bfsWork ≤ a ∧ a < regionBase n .bfsWork + 16 + n)) m
      (cellUpdate m₄ (regionBase n .bfsWork + 0) (.word (BitVec.ofNat _ n))) := by
    refine FrameOn.update ?_ (by omega) (by omega)
    refine FrameOn.trans ?_ (f₄.mono fun a h ↦ by omega)
    vr_frame
  have dir₅ : Dir74 (cellUpdate m₄ (regionBase n .bfsWork + 0) (.word (BitVec.ofNat _ n))) n
      ctx.Δ := dir.of_same (fA.same fun a h1 h2 ↦ by
        simp only [low74Dir, cstackBase] at h1 h2; omega) (by unfold cstackBase; omega)
  have input₅ := input.of_frame fA (by omega) (fun a h1 h2 ↦ by omega)
  have ready₅ := hbfs.ready_frame ctx m _ ready
    (fA.same fun a h1 h2 ↦ by simp only [low74Dir, cstackBase] at h1 h2 ⊢; omega)
    (fA.same fun a h1 h2 ↦ by omega) (fA.same fun a h1 h2 ↦ by omega)
    (fA.same fun a h1 h2 ↦ by omega)
  have depth : Holds (cellUpdate m₄ (regionBase n .bfsWork + 0) (.word (BitVec.ofNat _ n)))
      (bfsDepth74 n) n := by
    unfold Holds bfsDepth74
    rw [Nat.add_zero, cellUpdate_same]
  have seedCells : ∀ v : Fin n,
      Holds (cellUpdate m₄ (regionBase n .bfsWork + 0) (.word (BitVec.ofNat _ n)))
        (bfsSeed74 n + v) (if v ∈ ({b} : Finset (Fin n)) then 1 else 0) := by
    intro v
    have mv := marks v
    unfold Holds bfsSeed74
    rw [cellUpdate_other _ _ (by omega) (by omega) (by omega)]
    by_cases hv : (v : ℕ) = b
    · have mem : v ∈ ({b} : Finset (Fin n)) := by simp [Fin.ext_iff, hv]
      have e1 : (if (v : ℕ) = b then 1 else 0) = 1 := by simp [hv]
      simp only [mem, ↓reduceIte]
      rw [e1] at mv
      exact mv
    · have mem : v ∉ ({b} : Finset (Fin n)) := by simp [Fin.ext_iff, hv]
      have e0 : (if (v : ℕ) = b then 1 else 0) = 0 := by simp [hv]
      simp only [mem, ↓reduceIte]
      rw [e0] at mv
      exact mv
  refine MemSpec.bind (hbfs.spec ctx _ {b} n (by omega) dir₅ input₅ ready₅ depth seedCells) ?_
  rintro c₆ m₆ ⟨dist, ready₆, sLow, sMid, sHigh, cB⟩
  have fBfs := FrameOn.of_bfs sLow sMid sHigh
  have dir₆ : Dir74 m₆ n ctx.Δ := dir₅.of_same
    (sLow.mono (by unfold low74Query low74Dir; omega) le_rfl) (by unfold cstackBase; omega)
  obtain ⟨dN6, -, -, -, dB6⟩ := dir₆
  have dW6 := dB6 .bfsWork
  have keep : ∀ a, 176 ≤ a → a < 180 → m₆ (BitVec.ofNat _ a) = m₄ (BitVec.ofNat _ a) := by
    intro a h1 h2
    rw [sLow.read (by omega) (by unfold low74Query; omega) (by unfold cstackBase; omega),
      cellUpdate_other _ _ (by omega) (by omega) (by omega)]
  mstep copyWordCell_spec (by vr_read dN6)
  mstep addConstCell_spec (by vr_read dW6)
  mstep bumpCell_spec (by vr_read) (by vr_read dN6)

  have dCells : ∀ v : Fin n, Holds (cellUpdate (cellUpdate (cellUpdate m₆ 180
      (.word (BitVec.ofNat _ n))) 181 (.word (BitVec.ofNat _ (regionBase n .bfsWork + 17))))
      181 (.word (BitVec.ofNat _ (regionBase n .bfsWork + 17 + 1 * n))))
      (regionBase n .bfsWork + 17 + 1 * n + v) (apDist ctx.graph b v) := by
    intro v
    have dv := dist v
    rw [Finset.coe_singleton] at dv
    simp (disch := omega) only [Holds, cellUpdate_other]
    rw [show regionBase n .bfsWork + 17 + 1 * n + v = bfsDist74 n + v by unfold bfsDist74; omega]
    exact dv
  refine MemSpec.mono (apScanLoop_spec (Dd := regionBase n .bfsWork + 17 + 1 * n)
    (d := apDist ctx.graph b) (M := 0) (F := false) (by omega) (by omega)
    (fun v ↦ apDist_le _ b v) (Nat.zero_le n) (by vr_read dN6) dCells (by vr_val) (by vr_read)
    (by vr_read ((keep 178 (by omega) (by omega)).trans r178))
    (by vr_read ((keep 179 (by omega) (by omega)).trans r179))) ?_
  rintro k₁₀ m₁₀ ⟨mx10, -, f10, c10⟩
  have fC : FrameOn (fun a ↦ 178 ≤ a ∧ a < 185) m₆ m₁₀ := by
    refine FrameOn.trans ?_ (f10.mono fun a h ↦ by omega)
    vr_frame
  refine ⟨fun t ↦ ?_, ?_, ?_, ?_, ?_, by omega⟩
  · have dt := dist t
    rw [Finset.coe_singleton,
      seedDist_singleton_eq_dist_of_le (conn.preconnected b t) (by omega)] at dt
    rw [Holds, fC.read (by unfold bfsDist74; omega) (by unfold bfsDist74; omega)]
    exact dt
  · rw [Nat.zero_max, supBelow_apDist_eq_ecc conn b] at mx10
    exact mx10
  · rw [Holds, fC.read (by omega) (by omega), keep 176 (by omega) (by omega)]
    exact r176
  · exact hbfs.ready_frame ctx m₆ _ ready₆
      (fC.same fun a h1 h2 ↦ by simp only [low74Dir, cstackBase] at h1 h2 ⊢; omega)
      (fC.same fun a h1 h2 ↦ by omega) (fC.same fun a h1 h2 ↦ by omega)
      (fC.same fun a h1 h2 ↦ by unfold bfsPrivate74 at h1; omega)
  · unfold BdHeadFrame74
    exact (fA.mono fun a h ↦ by omega).trans
      ((fBfs.mono fun a h ↦ by omega).trans (fC.mono fun a h ↦ by omega))

@[expose] public def bdRowBases74 : Stmt :=
  .seq (addConstCell 187 (dir74Base .staticData) 60)
  (.seq (bumpCell 187 187 dir74N 44)
  (.seq (order74OpCells .mul 183 176 dir74N)
  (.seq (order74OpCells .add 187 187 183)
  (.seq (order74OpCells .mul 183 dir74N dir74N)
  (.seq (order74OpCells .add 186 187 183)
  (.seq (order74OpCells .add 185 186 183) (order74OpCells .add 185 185 176)))))))

public theorem bdRowBases74_spec {w n S i : ℕ} {m : Mem w} (fits : 256 < 2 ^ w)
    (hN : Holds m dir74N n) (hS : Holds m (dir74Base .staticData) S) (hI : Holds m 176 i) :
    MemSpec bdRowBases74 m fun k m' ↦
      Holds m' 187 (S + stD n + i * n) ∧ Holds m' 186 (S + stL n + i * n) ∧
      Holds m' 185 (S + stO n + i * (n + 1)) ∧
      FrameOn (fun a ↦ 183 ≤ a ∧ a < 188) m m' ∧ k ≤ 100 := by
  have hN' : dir74N = 193 := rfl
  have hS' : dir74Base .staticData = 227 := rfl
  have eD : stD n = 60 + 44 * n := by unfold stD; omega
  have eL : stL n = stD n + n * n := rfl
  have eO : stO n = stL n + n * n := rfl
  have eI : i * (n + 1) = i * n + i := by ring
  unfold bdRowBases74
  mstep addConstCell_spec hS
  mstep bumpCell_spec (by vr_read) (by vr_read hN)
  mstep order74MulCells_spec (by vr_read hI) (by vr_read hN)
  mstep order74AddCells_spec (by vr_read) (by vr_read)
  mstep order74MulCells_spec (by vr_read hN) (by vr_read hN)
  mstep order74AddCells_spec (by vr_read) (by vr_read)
  mstep order74AddCells_spec (by vr_read) (by vr_read)
  mlast order74AddCells_spec (by vr_read) (by vr_read hI)
  refine ⟨by vr_val, by vr_val, by vr_val, by vr_frame, by omega⟩

@[expose] public def bdRowCount74 : Stmt :=
  .seq (addConstCell 180 dir74N 1)
  (.seq (copyWordCell 185 181)
  (.seq (subCells 184 dir74N dir74N)
  (.seq (whileCell 180 bdZeroBody74)
  (.seq (copyWordCell dir74N 180)
  (.seq (addConstCell 181 (dir74Base .bfsWork) 17)
  (.seq (bumpCell 181 181 dir74N 1)
  (.seq (whileCell 180 bdCountBody74)
  (.seq (copyWordCell dir74N 180)
  (.seq (copyWordCell 185 181) (whileCell 180 bdPrefixBody74))))))))))

public theorem bdRowCount74_spec {w n B4 Ob : ℕ} {key : ℕ → ℕ} {m : Mem w}
    (ctl : 256 ≤ Ob) (sep : Ob + n + 1 ≤ B4 + 17 + 1 * n) (fit : B4 + 17 + 1 * n + n < 2 ^ w)
    (keyLt : ∀ t, t < n → key t < n)
    (dCells : ∀ t, t < n → Holds m (B4 + 17 + 1 * n + t) (key t))
    (hN : Holds m dir74N n) (hW : Holds m (dir74Base .bfsWork) B4) (hO : Holds m 185 Ob) :
    MemSpec bdRowCount74 m fun k m' ↦
      (∀ r, r ≤ n → Holds m' (Ob + r) (bdLayerCount key n r)) ∧
      FrameOn (fun a ↦ (180 ≤ a ∧ a < 185) ∨ (Ob ≤ a ∧ a < Ob + n + 1)) m m' ∧
      k ≤ 120 * n + 80 := by
  have hN' : dir74N = 193 := rfl
  have hW' : dir74Base .bfsWork = 228 := rfl
  unfold bdRowCount74
  mstep addConstCell_spec hN
  mstep copyWordCell_spec (by vr_read hO)
  mstep subCells_spec (by vr_read hN) (by vr_read hN)
  refine MemSpec.bind (bdZeroLoop74_spec (N := n + 1) (Ob := Ob) ctl (by omega) (by vr_val)
    (by vr_read) (by vr_val)) ?_
  rintro k₁ m₁ ⟨zeros, f₁, c₁⟩
  have rN : Holds m₁ dir74N n := by
    rw [Holds, f₁.read (by omega) (by omega)]
    vr_read hN
  have rW : Holds m₁ (dir74Base .bfsWork) B4 := by
    rw [Holds, f₁.read (by omega) (by omega)]
    vr_read hW
  have rO : Holds m₁ 185 Ob := by
    rw [Holds, f₁.read (by omega) (by omega)]
    vr_read hO
  have dC₁ : ∀ t, t < n → Holds m₁ (B4 + 17 + 1 * n + t) (key t) := fun t ht ↦ by
    rw [Holds, f₁.read (by omega) (by omega)]
    simp (disch := omega) only [cellUpdate_other]
    exact dCells t ht
  mstep copyWordCell_spec rN
  mstep addConstCell_spec (by vr_read rW)
  mstep bumpCell_spec (by vr_read) (by vr_read rN)
  refine MemSpec.bind (bdCountLoop74_spec (Ob := Ob) (Dd := B4 + 17 + 1 * n) (key := key) ctl sep
    fit keyLt (fun t ht ↦ by simp (disch := omega) only [Holds, cellUpdate_other]; exact dC₁ t ht)
    (by vr_read rO) (by vr_val) (by vr_val)
    (fun r hr ↦ by vr_read (zeros r hr))) ?_
  rintro k₂ m₂ ⟨z0, eqs, f₂, c₂⟩
  have fB : FrameOn (fun a ↦ (180 ≤ a ∧ a < 185) ∨ (Ob ≤ a ∧ a < Ob + n + 1)) m₁ m₂ := by
    refine FrameOn.trans ?_ (f₂.mono fun a h ↦ by omega)
    vr_frame
  have rN₂ : Holds m₂ dir74N n := by
    rw [Holds, fB.read (by omega) (by omega)]
    exact rN
  have rO₂ : Holds m₂ 185 Ob := by
    rw [Holds, fB.read (by omega) (by omega)]
    exact rO
  mstep copyWordCell_spec rN₂
  mstep copyWordCell_spec (by vr_read rO₂)
  refine MemSpec.mono (bdPrefixLoop74_spec (n := n) (Ob := Ob) (key := key) ctl (by omega) (by vr_val) (by vr_val)
    (by vr_read z0) (fun s hs ↦ by vr_read (eqs s hs))) ?_
  rintro k₃ m₃ ⟨lays, f₃, c₃⟩
  refine ⟨lays, ?_, by omega⟩
  have fA : FrameOn (fun a ↦ (180 ≤ a ∧ a < 185) ∨ (Ob ≤ a ∧ a < Ob + n + 1)) m m₁ := by
    refine FrameOn.trans ?_ (f₁.mono fun a h ↦ by omega)
    vr_frame
  have fC : FrameOn (fun a ↦ (180 ≤ a ∧ a < 185) ∨ (Ob ≤ a ∧ a < Ob + n + 1)) m₂ m₃ := by
    refine FrameOn.trans ?_ (f₃.mono fun a h ↦ by omega)
    vr_frame
  exact fA.trans (fB.trans fC)

@[expose] public def bdRowPlace74 : Stmt :=
  .seq (copyWordCell dir74N 180)
  (.seq (copyWordCell 185 181)
  (.seq (copyWordCell 187 182)
  (.seq (moveWordsDown 180)
  (.seq (copyWordCell dir74N 180)
  (.seq (addConstCell 181 (dir74Base .bfsWork) 17)
  (.seq (bumpCell 181 181 dir74N 1)
  (.seq (subCells 182 180 180)
  (.seq (whileCell 180 bdPlaceBody74)
  (.seq (copyWordCell dir74N 180)
  (.seq (addConstCell 181 (dir74Base .bfsWork) 17)
  (.seq (bumpCell 181 181 dir74N 1)
  (.seq (copyWordCell 187 182) (moveWordsDown 180)))))))))))))

public theorem bdRowPlace74_spec {w n B4 Db Lb Ob : ℕ} {key : ℕ → ℕ} {m : Mem w}
    (ctl : 256 ≤ Db) (sepDL : Db + n ≤ Lb) (sepLO : Lb + n ≤ Ob)
    (sepOD : Ob + n + 1 ≤ B4 + 17 + 1 * n) (fit : B4 + 17 + 1 * n + n < 2 ^ w)
    (keyLt : ∀ t, t < n → key t < n)
    (posLt : ∀ t, t < n → bdPos74 key n t < n)
    (posInj : ∀ t t', t < n → t' < n → bdPos74 key n t = bdPos74 key n t' → t = t')
    (dCells : ∀ t, t < n → Holds m (B4 + 17 + 1 * n + t) (key t))
    (oCells : ∀ r, r ≤ n → Holds m (Ob + r) (bdLayerCount key n r))
    (hN : Holds m dir74N n) (hW : Holds m (dir74Base .bfsWork) B4) (hO : Holds m 185 Ob)
    (hL : Holds m 186 Lb) (hD : Holds m 187 Db) :
    MemSpec bdRowPlace74 m fun k m' ↦
      (∀ t, t < n → Holds m' (Lb + bdPos74 key n t) t) ∧
      (∀ t, t < n → Holds m' (Db + t) (key t)) ∧
      FrameOn (fun a ↦ (180 ≤ a ∧ a < 185) ∨ (Db ≤ a ∧ a < Db + n) ∨ (Lb ≤ a ∧ a < Lb + n))
        m m' ∧
      k ≤ 150 * n + 80 := by
  have hN' : dir74N = 193 := rfl
  have hW' : dir74Base .bfsWork = 228 := rfl
  unfold bdRowPlace74
  mstep copyWordCell_spec hN
  mstep copyWordCell_spec (by vr_read hO)
  mstep copyWordCell_spec (by vr_read hD)
  refine MemSpec.bind (moveWordsDown_spec (C := 180) (src := Ob) (dst := Db) (len := n)
    (v := fun j ↦ BitVec.ofNat w (bdLayerCount key n j)) (by omega) (by omega) (by omega)
    (by vr_read) (by vr_read) (by vr_read) (fun j hj ↦ by vr_read (oCells j (by omega)))) ?_
  rintro k₁ m₁ ⟨pos, keeps₁, same₁, c₁⟩
  have f₁ := FrameOn.of_move74 keeps₁ same₁
  have rd₁ : ∀ a, a < 2 ^ w → (a < 180 ∨ 184 ≤ a) → (a < Db ∨ Db + n ≤ a) →
      m₁ (BitVec.ofNat w a) = m (BitVec.ofNat w a) := fun a fa h1 h2 ↦ by
    rw [f₁.read fa (by omega)]
    simp (disch := omega) only [cellUpdate_other]
  have rN₁ : Holds m₁ dir74N n := by
    rw [Holds, rd₁ _ (by omega) (by omega) (by omega)]
    vr_read hN
  have rW₁ : Holds m₁ (dir74Base .bfsWork) B4 := by
    rw [Holds, rd₁ _ (by omega) (by omega) (by omega)]
    vr_read hW
  have rL₁ : Holds m₁ 186 Lb := by
    rw [Holds, rd₁ _ (by omega) (by omega) (by omega)]
    vr_read hL
  have rD₁ : Holds m₁ 187 Db := by
    rw [Holds, rd₁ _ (by omega) (by omega) (by omega)]
    vr_read hD
  have dC₁ : ∀ t, t < n → Holds m₁ (B4 + 17 + 1 * n + t) (key t) := fun t ht ↦ by
    rw [Holds, rd₁ _ (by omega) (by omega) (by omega)]
    exact dCells t ht
  mstep copyWordCell_spec rN₁
  mstep addConstCell_spec (by vr_read rW₁)
  mstep bumpCell_spec (by vr_read) (by vr_read rN₁)
  mstep subCells_spec (by vr_read) (by vr_read)
  refine MemSpec.bind (bdPlaceLoop74_spec (Pb := Db) (Lb := Lb) (Dd := B4 + 17 + 1 * n)
    (key := key) ctl sepDL (by omega) fit keyLt posLt posInj
    (fun t ht ↦ by simp (disch := omega) only [Holds, cellUpdate_other]; exact dC₁ t ht)
    (fun r hr ↦ by vr_read (pos r hr)) (by vr_read rD₁) (by vr_read rL₁) (by vr_val) (by vr_val)
    (by vr_val)) ?_
  rintro k₂ m₂ ⟨ls, f₂, c₂⟩
  have fB : FrameOn (fun a ↦ (180 ≤ a ∧ a < 185) ∨ (Db ≤ a ∧ a < Db + n) ∨
      (Lb ≤ a ∧ a < Lb + n)) m₁ m₂ := by
    refine FrameOn.trans ?_ (f₂.mono fun a h ↦ by omega)
    vr_frame
  have rd₂ : ∀ a, a < 2 ^ w → (a < 180 ∨ 185 ≤ a) → (a < Db ∨ Db + n ≤ a) →
      (a < Lb ∨ Lb + n ≤ a) → m₂ (BitVec.ofNat w a) = m₁ (BitVec.ofNat w a) :=
    fun a fa h1 h2 h3 ↦ fB.read fa (by omega)
  have rN₂ : Holds m₂ dir74N n := by
    rw [Holds, rd₂ _ (by omega) (by omega) (by omega) (by omega)]
    exact rN₁
  have rW₂ : Holds m₂ (dir74Base .bfsWork) B4 := by
    rw [Holds, rd₂ _ (by omega) (by omega) (by omega) (by omega)]
    exact rW₁
  have rD₂ : Holds m₂ 187 Db := by
    rw [Holds, rd₂ _ (by omega) (by omega) (by omega) (by omega)]
    exact rD₁
  have dC₂ : ∀ t, t < n → Holds m₂ (B4 + 17 + 1 * n + t) (key t) := fun t ht ↦ by
    rw [Holds, rd₂ _ (by omega) (by omega) (by omega) (by omega)]
    exact dC₁ t ht
  mstep copyWordCell_spec rN₂
  mstep addConstCell_spec (by vr_read rW₂)
  mstep bumpCell_spec (by vr_read) (by vr_read rN₂)
  mstep copyWordCell_spec (by vr_read rD₂)
  refine MemSpec.mono (moveWordsDown_spec (C := 180) (src := B4 + 17 + 1 * n) (dst := Db)
    (len := n) (v := fun j ↦ BitVec.ofNat w (key j)) (by omega) (by omega) (by omega)
    (by vr_read) (by vr_read) (by vr_read)
    (fun j hj ↦ by simp (disch := omega) only [cellUpdate_other]; exact dC₂ j hj)) ?_
  rintro k₃ m₃ ⟨ds, keeps₃, same₃, c₃⟩
  have f₃ := FrameOn.of_move74 keeps₃ same₃
  refine ⟨fun t ht ↦ ?_, fun t ht ↦ ds t ht, ?_, by omega⟩
  · have := posLt t ht
    rw [Holds, f₃.read (by omega) (by omega)]
    vr_read (ls t ht)
  · have fA : FrameOn (fun a ↦ (180 ≤ a ∧ a < 185) ∨ (Db ≤ a ∧ a < Db + n) ∨
        (Lb ≤ a ∧ a < Lb + n)) m m₁ := by
      refine FrameOn.trans ?_ (f₁.mono fun a h ↦ by omega)
      vr_frame
    have fC : FrameOn (fun a ↦ (180 ≤ a ∧ a < 185) ∨ (Db ≤ a ∧ a < Db + n) ∨
        (Lb ≤ a ∧ a < Lb + n)) m₂ m₃ := by
      refine FrameOn.trans ?_ (f₃.mono fun a h ↦ by omega)
      vr_frame
    exact fA.trans (fB.trans fC)

@[expose] public def bdRow74 (bfs : Stmt) : Stmt :=
  .seq (bdRowHead74 bfs) (.seq bdRowBases74 (.seq bdRowCount74 bdRowPlace74))

@[expose] public def BdRowFrame74 (n i : ℕ) (a : ℕ) : Prop :=
  a < 128 ∨ (177 ≤ a ∧ a < 188) ∨ (256 ≤ a ∧ a < seg n) ∨
    (regionBase n .staticData + stD n + i * n ≤ a ∧
      a < regionBase n .staticData + stD n + i * n + n) ∨
    (regionBase n .staticData + stL n + i * n ≤ a ∧
      a < regionBase n .staticData + stL n + i * n + n) ∨
    (regionBase n .staticData + stO n + i * (n + 1) ≤ a ∧
      a < regionBase n .staticData + stO n + i * (n + 1) + (n + 1)) ∨
    (regionBase n .bfsWork ≤ a ∧ a < regionBase n .bfsWork + seg n)

@[expose] public def BdRow74Post {n : ℕ} (ctx : Section74Context n) (b : Fin n) (i : ℕ)
    (m m' : Mem (wordWidth 96 n)) : Prop :=
  (∀ t : Fin n,
    Holds m' (regionBase n .staticData + stD n + i * n + t) (ctx.graph.dist b t)) ∧
  (∃ ord : List ℕ,
    IsStableOrder (fun t ↦ if h : t < n then ctx.graph.dist b ⟨t, h⟩ else 0) n ord ∧
    ∀ q (h : q < ord.length), Holds m' (regionBase n .staticData + stL n + i * n + q) ord[q]) ∧
  (∀ r, r ≤ n → Holds m' (regionBase n .staticData + stO n + i * (n + 1) + r)
    (Finset.univ.filter fun t ↦ ctx.graph.dist b t < r).card) ∧
  Holds m' 178 (StaticData74.ecc ctx.graph b) ∧ Holds m' 176 i ∧
  FrameOn (BdRowFrame74 n i) m m'

public theorem bdRow74_spec
    {Ready : ∀ n : ℕ, Section74Context n → Mem (wordWidth 96 n) → Prop}
    {bfs : Stmt} {T : ℕ → ℕ} (hbfs : BfsSeeds74 Ready bfs T)
    {n : ℕ} {ctx : Section74Context n} {m : Mem (wordWidth 96 n)} {i : ℕ} (b : Fin n)
    (keep : ∀ m₁ m₂ : Mem (wordWidth 96 n), Ready n ctx m₁ → Same low74Dir cstackBase m₁ m₂ →
      Same (regionBase n .input) (regionBase n .table) m₁ m₂ →
      Same (bfsPrivate74 n) (regionBase n .bfsWork + seg n) m₁ m₂ → Ready n ctx m₂)
    (dir : Dir74 m n ctx.Δ) (input : InputAt m (regionBase n .input) ctx.point)
    (ready : Ready n ctx m) (conn : ctx.graph.Connected) (hi : i < n)
    (iCell : Holds m 176 i) (bCell : Holds m (regionBase n .staticData + stVec n 6 + i) b) :
    MemSpec (bdRow74 bfs) m fun k m' ↦
      BdRow74Post ctx b i m m' ∧ Ready n ctx m' ∧ k ≤ T n + 360 * (n + 1) := by
  obtain ⟨bI, bT, bS, bB, -⟩ := static74_bases n
  have low := low_le_seg n
  have fits := static74_fits n
  have hN : dir74N = 193 := rfl
  have hdW : dir74Base .bfsWork = 228 := rfl
  have hdS : dir74Base .staticData = 227 := rfl
  have eP : bfsPrivate74 n = regionBase n .bfsWork + 16 + 2 * (n + 1) := rfl
  have pv := (bfs74_mailbox n).2.2.2.2
  obtain ⟨dN, -, -, -, dB⟩ := id dir
  have dW := dB .bfsWork
  have dS := dB .staticData
  have nn : n ≤ n * n := Nat.le_mul_self n
  have eI : i * (n + 1) = i * n + i := by ring
  have eL : stL n = stD n + n * n := rfl
  have eO : stO n = stL n + n * n := rfl
  have oLt := static74_cell_lt (stO_cell_lt (n := n) hi le_rfl)
  have eD : stD n = 60 + 44 * n := by unfold stD; omega
  unfold bdRow74
  refine MemSpec.bind (bdRowHead74_spec hbfs b dir input ready conn hi iCell bCell) ?_
  rintro k₁ m₁ ⟨dist₁, ecc₁, i₁, ready₁, f₁, c₁⟩
  have rd₁ : ∀ a, 192 ≤ a → a < 256 → m₁ (BitVec.ofNat _ a) = m (BitVec.ofNat _ a) :=
    fun a h1 h2 ↦ f₁.read (by omega) (by unfold BdHeadFrame74; omega)
  have rN : Holds m₁ dir74N n := by
    rw [Holds, rd₁ _ (by omega) (by omega)]
    exact dN
  have rS : Holds m₁ (dir74Base .staticData) (regionBase n .staticData) := by
    rw [Holds, rd₁ _ (by omega) (by omega)]
    exact dS
  have rW : Holds m₁ (dir74Base .bfsWork) (regionBase n .bfsWork) := by
    rw [Holds, rd₁ _ (by omega) (by omega)]
    exact dW
  refine MemSpec.bind (bdRowBases74_spec (by omega) rN rS i₁) ?_
  rintro k₂ m₂ ⟨d187, d186, d185, f₂, c₂⟩
  have rd₂ : ∀ a, a < 2 ^ wordWidth 96 n → (a < 183 ∨ 188 ≤ a) →
      m₂ (BitVec.ofNat _ a) = m₁ (BitVec.ofNat _ a) := fun a fa h ↦ f₂.read fa (by omega)
  have keyEq : ∀ t (ht : t < n), bdKey74 ctx.graph b t = ctx.graph.dist b ⟨t, ht⟩ := by
    intro t ht
    simp [bdKey74, ht]
  have keyLt : ∀ t, t < n → bdKey74 ctx.graph b t < n := fun t ht ↦ by
    rw [keyEq t ht]
    exact dist_lt_of_reachable (conn.preconnected b _)
  have dC₂ : ∀ t, t < n →
      Holds m₂ (regionBase n .bfsWork + 17 + 1 * n + t) (bdKey74 ctx.graph b t) := by
    intro t ht
    rw [Holds, rd₂ _ (by omega) (by omega), keyEq t ht,
      show regionBase n .bfsWork + 17 + 1 * n + t = bfsDist74 n + (⟨t, ht⟩ : Fin n) by
        unfold bfsDist74; simp only []; omega]
    exact dist₁ ⟨t, ht⟩
  have rN₂ : Holds m₂ dir74N n := by
    rw [Holds, rd₂ _ (by omega) (by omega)]
    exact rN
  have rW₂ : Holds m₂ (dir74Base .bfsWork) (regionBase n .bfsWork) := by
    rw [Holds, rd₂ _ (by omega) (by omega)]
    exact rW
  refine MemSpec.bind (bdRowCount74_spec (B4 := regionBase n .bfsWork)
    (Ob := regionBase n .staticData + stO n + i * (n + 1)) (key := bdKey74 ctx.graph b)
    (by omega) (by omega) (by omega) keyLt dC₂ rN₂ rW₂ d185) ?_
  rintro k₃ m₃ ⟨lays, f₃, c₃⟩
  have rd₃ : ∀ a, a < 2 ^ wordWidth 96 n → (a < 180 ∨ 185 ≤ a) →
      (a < regionBase n .staticData + stO n + i * (n + 1) ∨
        regionBase n .staticData + stO n + i * (n + 1) + n + 1 ≤ a) →
      m₃ (BitVec.ofNat _ a) = m₂ (BitVec.ofNat _ a) := fun a fa h1 h2 ↦ f₃.read fa (by omega)
  have rN₃ : Holds m₃ dir74N n := by
    rw [Holds, rd₃ _ (by omega) (by omega) (by omega)]
    exact rN₂
  have rW₃ : Holds m₃ (dir74Base .bfsWork) (regionBase n .bfsWork) := by
    rw [Holds, rd₃ _ (by omega) (by omega) (by omega)]
    exact rW₂
  have rO₃ : Holds m₃ 185 (regionBase n .staticData + stO n + i * (n + 1)) := by
    rw [Holds, rd₃ _ (by omega) (by omega) (by omega)]
    exact d185
  have rL₃ : Holds m₃ 186 (regionBase n .staticData + stL n + i * n) := by
    rw [Holds, rd₃ _ (by omega) (by omega) (by omega)]
    exact d186
  have rD₃ : Holds m₃ 187 (regionBase n .staticData + stD n + i * n) := by
    rw [Holds, rd₃ _ (by omega) (by omega) (by omega)]
    exact d187
  have dC₃ : ∀ t, t < n →
      Holds m₃ (regionBase n .bfsWork + 17 + 1 * n + t) (bdKey74 ctx.graph b t) := by
    intro t ht
    rw [Holds, rd₃ _ (by omega) (by omega) (by omega)]
    exact dC₂ t ht
  obtain ⟨ord, hord⟩ := exists_isStableOrder74 (bdKey74 ctx.graph b) n
  have posLt : ∀ t, t < n → bdPos74 (bdKey74 ctx.graph b) n t < n := fun t ht ↦ by
    obtain ⟨hp, -⟩ := hord.getElem_bdPos74 ht
    rwa [hord.length] at hp
  have posInj : ∀ t t', t < n → t' < n →
      bdPos74 (bdKey74 ctx.graph b) n t = bdPos74 (bdKey74 ctx.graph b) n t' → t = t' := by
    intro t t' ht ht' e
    obtain ⟨h1, g1⟩ := hord.getElem_bdPos74 ht
    obtain ⟨h2, g2⟩ := hord.getElem_bdPos74 ht'
    calc t = ord[bdPos74 (bdKey74 ctx.graph b) n t] := g1.symm
      _ = ord[bdPos74 (bdKey74 ctx.graph b) n t'] := by simp only [e]
      _ = t' := g2
  refine MemSpec.mono (bdRowPlace74_spec (B4 := regionBase n .bfsWork)
    (Db := regionBase n .staticData + stD n + i * n)
    (Lb := regionBase n .staticData + stL n + i * n)
    (Ob := regionBase n .staticData + stO n + i * (n + 1)) (key := bdKey74 ctx.graph b)
    (by omega) (by omega) (by omega) (by omega) (by omega) keyLt posLt posInj dC₃
    (fun r hr ↦ lays r hr) rN₃ rW₃ rO₃ rL₃ rD₃) ?_
  rintro k₄ m₄ ⟨ls, ds, f₄, c₄⟩
  have rd₄ : ∀ a, a < 2 ^ wordWidth 96 n → (a < 180 ∨ 185 ≤ a) →
      (a < regionBase n .staticData + stD n + i * n ∨
        regionBase n .staticData + stD n + i * n + n ≤ a) →
      (a < regionBase n .staticData + stL n + i * n ∨
        regionBase n .staticData + stL n + i * n + n ≤ a) →
      m₄ (BitVec.ofNat _ a) = m₃ (BitVec.ofNat _ a) :=
    fun a fa h1 h2 h3 ↦ f₄.read fa (by omega)
  have fT : FrameOn (fun a ↦ (180 ≤ a ∧ a < 188) ∨
      (regionBase n .staticData + stD n + i * n ≤ a ∧
        a < regionBase n .staticData + stD n + i * n + n) ∨
      (regionBase n .staticData + stL n + i * n ≤ a ∧
        a < regionBase n .staticData + stL n + i * n + n) ∨
      (regionBase n .staticData + stO n + i * (n + 1) ≤ a ∧
        a < regionBase n .staticData + stO n + i * (n + 1) + (n + 1))) m₁ m₄ :=
    (f₂.mono fun a h ↦ by omega).trans ((f₃.mono fun a h ↦ by omega).trans
      (f₄.mono fun a h ↦ by omega))
  refine ⟨⟨fun t ↦ ?_, ⟨ord, hord, fun q hq ↦ ?_⟩, fun r hr ↦ ?_, ?_, ?_, ?_⟩, ?_, by omega⟩
  · have := ds t t.isLt
    rwa [keyEq t t.isLt] at this
  · have tl : ord[q] < n := bdLayer_stable_lt hord (List.getElem_mem hq)
    obtain ⟨hp, g⟩ := hord.getElem_bdPos74 tl
    have e : bdPos74 (bdKey74 ctx.graph b) n ord[q] = q :=
      (List.Nodup.getElem_inj_iff (bdLayer_stable_nodup hord)).mp g
    have := ls ord[q] tl
    rwa [e] at this
  · rw [card_dist_lt_eq_bdLayerCount, Holds, rd₄ _ (by omega) (by omega) (by omega) (by omega)]
    exact lays r hr
  · rw [Holds, fT.read (by omega) (by omega)]
    exact ecc₁
  · rw [Holds, fT.read (by omega) (by omega)]
    exact i₁
  · unfold BdRowFrame74
    exact (f₁.mono fun a h ↦ by unfold BdHeadFrame74 at h; omega).trans (fT.mono fun a h ↦ by omega)
  · exact keep m₁ m₄ ready₁
      (fT.same fun a h1 h2 ↦ by simp only [low74Dir, cstackBase] at h1 h2 ⊢; omega)
      (fT.same fun a h1 h2 ↦ by omega) (fT.same fun a h1 h2 ↦ by omega)

public theorem bdRow74_core_spec {bfs : Stmt} {T : ℕ → ℕ} (hcore : BfsCore74 bfs T)
    {n : ℕ} {ctx : Section74Context n} {m : Mem (wordWidth 96 n)} {i : ℕ} (b : Fin n)
    (dir : Dir74 m n ctx.Δ) (input : InputAt m (regionBase n .input) ctx.point)
    (ready : BfsReady74 ctx.point m) (conn : ctx.graph.Connected) (hi : i < n)
    (iCell : Holds m 176 i) (bCell : Holds m (regionBase n .staticData + stVec n 6 + i) b) :
    MemSpec (bdRow74 bfs) m fun k m' ↦
      BdRow74Post ctx b i m m' ∧ BfsReady74 ctx.point m' ∧ k ≤ T n + 360 * (n + 1) :=
  bdRow74_spec (Ready := fun _ ctx m ↦ BfsReady74 ctx.point m) hcore.toBfsSeeds74 b
    (fun m₁ m₂ r _ _ priv ↦ by
      have f := bfs74_private_fits n
      have sc := bp74Static_le_cells n
      exact r.of_same (priv.mono le_rfl (by omega)))
    dir input ready conn hi iCell bCell

public theorem BdRow74Post.static_rows {n : ℕ} {ctx : Section74Context n} {L : StaticData74 n}
    {i : Fin L.B} {m m' : Mem (wordWidth 96 n)} (h : BdRow74Post ctx (L.bdAt i) i m m') :
    (∀ t : Fin n, Holds m' (regionBase n .staticData + stD n + (i : ℕ) * n + t)
      (ctx.graph.dist (L.bdAt i) t)) ∧
    (∃ ord : List ℕ,
      IsStableOrder (fun t ↦ if h : t < n then ctx.graph.dist (L.bdAt i) ⟨t, h⟩ else 0) n ord ∧
      ∀ q (h : q < ord.length),
        Holds m' (regionBase n .staticData + stL n + (i : ℕ) * n + q) ord[q]) ∧
    (∀ r, r ≤ n → Holds m' (regionBase n .staticData + stO n + (i : ℕ) * (n + 1) + r)
      (Finset.univ.filter fun t ↦ ctx.graph.dist (L.bdAt i) t < r).card) :=
  ⟨h.1, h.2.1, h.2.2.1⟩

public theorem mul_sep74 {i j c : ℕ} (ne : j ≠ i) : j * c + c ≤ i * c ∨ i * c + c ≤ j * c := by
  rcases Nat.lt_or_gt_of_ne ne with h | h
  · left
    have := Nat.mul_le_mul_right c (show j + 1 ≤ i by omega)
    rw [Nat.add_mul, Nat.one_mul] at this
    exact this
  · right
    have := Nat.mul_le_mul_right c (show i + 1 ≤ j by omega)
    rw [Nat.add_mul, Nat.one_mul] at this
    exact this

public theorem bdRowFrame74_not_low {n i a : ℕ}
    (h : (128 ≤ a ∧ a < 177) ∨ (188 ≤ a ∧ a < 256)) : ¬ BdRowFrame74 n i a := by
  have low := low_le_seg n
  obtain ⟨-, -, bS, bB, -⟩ := static74_bases n
  unfold BdRowFrame74
  omega

public theorem bdRowFrame74_not_input {n i a : ℕ} (h1 : seg n ≤ a)
    (h2 : a < regionBase n .staticData) : ¬ BdRowFrame74 n i a := by
  have low := low_le_seg n
  obtain ⟨-, -, bS, bB, -⟩ := static74_bases n
  unfold BdRowFrame74
  omega

public theorem bdRowFrame74_not_vec {n i a : ℕ} (h1 : regionBase n .staticData ≤ a)
    (h2 : a < regionBase n .staticData + stD n) : ¬ BdRowFrame74 n i a := by
  have low := low_le_seg n
  obtain ⟨-, -, bS, bB, -⟩ := static74_bases n
  have eL : stL n = stD n + n * n := rfl
  have eO : stO n = stL n + n * n := rfl
  have cap := static74Cells_le_seg n
  have eC : static74Cells n = stO n + n * (n + 1) := rfl
  unfold BdRowFrame74
  omega

public theorem bdRowFrame74_not_rows {n i j : ℕ} (hi : i < n) (hj : j < n) (ne : j ≠ i) :
    (∀ t, t < n → ¬ BdRowFrame74 n i (regionBase n .staticData + stD n + j * n + t)) ∧
    (∀ q, q < n → ¬ BdRowFrame74 n i (regionBase n .staticData + stL n + j * n + q)) ∧
    (∀ r, r ≤ n → ¬ BdRowFrame74 n i (regionBase n .staticData + stO n + j * (n + 1) + r)) := by
  have low := low_le_seg n
  obtain ⟨-, -, bS, bB, -⟩ := static74_bases n
  have cap := static74Cells_le_seg n
  have s1 := mul_sep74 (c := n) ne
  have s2 := mul_sep74 (c := n + 1) ne
  have a1 : (i + 1) * n ≤ n * n := Nat.mul_le_mul_right _ hi
  have a2 : (j + 1) * n ≤ n * n := Nat.mul_le_mul_right _ hj
  have a3 : (i + 1) * (n + 1) ≤ n * (n + 1) := Nat.mul_le_mul_right _ hi
  have a4 : (j + 1) * (n + 1) ≤ n * (n + 1) := Nat.mul_le_mul_right _ hj
  rw [Nat.add_mul, Nat.one_mul] at a1 a2 a3 a4
  have eL : stL n = stD n + n * n := rfl
  have eO : stO n = stL n + n * n := rfl
  have eC : static74Cells n = stO n + n * (n + 1) := rfl
  refine ⟨fun t ht ↦ ?_, fun q hq ↦ ?_, fun r hr ↦ ?_⟩ <;> unfold BdRowFrame74 <;> omega

#print axioms eqCount74_zero
#print axioms eqCount74_succ
#print axioms eqCount74_le
#print axioms eqCount74_eq_card
#print axioms bdLayerCount74_zero
#print axioms filter_range_getElem_eqCount74
#print axioms IsStableOrder.getElem_bdPos74
#print axioms exists_isStableOrder74
#print axioms card_dist_lt_eq_bdLayerCount
#print axioms FrameOn.of_move74
#print axioms bdZeroLoop74_spec
#print axioms bdCountLoop74_spec
#print axioms bdPrefixLoop74_spec
#print axioms bdPlaceLoop74_spec
#print axioms supBelow_apDist_eq_ecc
#print axioms bdRowHead74_spec
#print axioms bdRowBases74_spec
#print axioms bdRowCount74_spec
#print axioms bdRowPlace74_spec
#print axioms bdRow74_spec
#print axioms bdRow74_core_spec
#print axioms BdRow74Post.static_rows
#print axioms mul_sep74
#print axioms bdRowFrame74_not_low
#print axioms bdRowFrame74_not_input
#print axioms bdRowFrame74_not_vec
#print axioms bdRowFrame74_not_rows

end BaselineAudit
