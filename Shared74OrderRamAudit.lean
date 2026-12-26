module

public import Shared74KeyAudit
public import Static74Audit
import all RealRam

namespace BaselineAudit
open UDG.Ram

public theorem shared74PackBody_spec {w C k s A B a t j x y : ℕ} {m : Mem w}
    (ctrl : C + 14 ≤ a) (hiAbove : a + k ≤ A) (loAbove : a + k ≤ B)
    (fitsA : A + k < 2 ^ w) (fitsB : B + k < 2 ^ w) (ht : t < k)
    (c0 : m (BitVec.ofNat w C) = some (.word (BitVec.ofNat w k)))
    (c1 : m (BitVec.ofNat w (C + 1)) = some (.word (BitVec.ofNat w s)))
    (c2 : m (BitVec.ofNat w (C + 2)) = some (.word (BitVec.ofNat w A)))
    (c3 : m (BitVec.ofNat w (C + 3)) = some (.word (BitVec.ofNat w B)))
    (c5 : m (BitVec.ofNat w (C + 5)) = some (.word (BitVec.ofNat w a)))
    (c8 : m (BitVec.ofNat w (C + 8)) = some (.word (BitVec.ofNat w (j + 1))))
    (c9 : m (BitVec.ofNat w (C + 9)) = some (.word (BitVec.ofNat w t)))
    (rA : m (BitVec.ofNat w (A + t)) = some (.word (BitVec.ofNat w x)))
    (rB : m (BitVec.ofNat w (B + t)) = some (.word (BitVec.ofNat w y))) :
    MemSpec (order74PackBody C) m fun c m' ↦
      m' (BitVec.ofNat w (C + 8)) = some (.word (BitVec.ofNat w j)) ∧
      m' (BitVec.ofNat w (C + 9)) = some (.word (BitVec.ofNat w (t + 1))) ∧
      m' (BitVec.ofNat w (a + t)) = some (.word (BitVec.ofNat w ((x * s + y) * k + t))) ∧
      Keeps (C + 14) (a + t) (a + t + 1) m m' ∧ Same 0 (C + 8) m m' ∧ c ≤ 82 := by
  unfold order74PackBody
  mstep order74AddCells_spec c2 c9
  mstep derefWordCell_spec (p := A + t) (by cell_read) (by cell_read)
  mstep order74MulCells_spec (by cell_read) (by cell_read)
  mstep order74AddCells_spec (by cell_read) (by cell_read)
  mstep derefWordCell_spec (p := B + t) (by cell_read) (by cell_read)
  mstep order74AddCells_spec (by cell_read) (by cell_read)
  mstep order74MulCells_spec (by cell_read) (by cell_read)
  mstep order74AddCells_spec (by cell_read) (by cell_read)
  mstep order74AddCells_spec (by cell_read) (by cell_read)
  mstep storeWordDeref_spec (p := a + t) (by cell_read) (by cell_read)
  mstep addConstCell_spec (by cell_read)
  mlast subConstCell_spec (by cell_read)
  refine ⟨by cell_read, by cell_read, by cell_read, ?_, ?_, by omega⟩
  · intro i fi ci wi
    cell_read
  · intro i fi li ui
    cell_read

public theorem shared74Pack_spec {w C k s A B a : ℕ} {hi lo : ℕ → ℕ} {m : Mem w}
    (ctrl : C + 14 ≤ a) (hiAbove : a + k ≤ A) (loAbove : a + k ≤ B)
    (fitsA : A + k < 2 ^ w) (fitsB : B + k < 2 ^ w)
    (kCell : m (BitVec.ofNat w C) = some (.word (BitVec.ofNat w k)))
    (sCell : m (BitVec.ofNat w (C + 1)) = some (.word (BitVec.ofNat w s)))
    (ACell : m (BitVec.ofNat w (C + 2)) = some (.word (BitVec.ofNat w A)))
    (BCell : m (BitVec.ofNat w (C + 3)) = some (.word (BitVec.ofNat w B)))
    (aCell : m (BitVec.ofNat w (C + 5)) = some (.word (BitVec.ofNat w a)))
    (hiVals : ∀ i, i < k → m (BitVec.ofNat w (A + i)) = some (.word (BitVec.ofNat w (hi i))))
    (loVals : ∀ i, i < k → m (BitVec.ofNat w (B + i)) = some (.word (BitVec.ofNat w (lo i)))) :
    MemSpec (order74Pack C) m fun c m' ↦
      (∀ t, t < k → m' (BitVec.ofNat w (a + t)) =
        some (.word (BitVec.ofNat w ((hi t * s + lo t) * k + t)))) ∧
      Keeps (C + 14) a (a + k) m m' ∧ Same 0 (C + 8) m m' ∧ c ≤ 86 * k + 14 := by
  unfold order74Pack
  mstep copyWordCell_spec kCell
  mstep order74OpCells_spec (r := BitVec.ofNat w 0) (by cell_read) (by cell_read)
    (by simp [evalWordBinary])
  refine MemSpec.mono (MemSpec.countdown_const (c := 82)
    (fun j m' ↦ j ≤ k ∧ m' (BitVec.ofNat w (C + 8)) = some (.word (BitVec.ofNat w j)) ∧
      m' (BitVec.ofNat w (C + 9)) = some (.word (BitVec.ofNat w (k - j))) ∧
      (∀ t, t < k - j → m' (BitVec.ofNat w (a + t)) =
        some (.word (BitVec.ofNat w ((hi t * s + lo t) * k + t)))) ∧
      Keeps (C + 14) a (a + (k - j)) m m' ∧ Same 0 (C + 8) m m') (by omega) ?_ ?_ (N := k) ?_) ?_
  · rintro i m' ⟨hi, hc, -⟩
    exact ⟨by omega, hc⟩
  · rintro j m₁ ⟨hj, hc, hcur, done, f, same⟩
    generalize ht : k - (j + 1) = t at hcur done f
    have rd (i : ℕ) (hi : i < C + 8) : m₁ (BitVec.ofNat w i) = m (BitVec.ofNat w i) :=
      same.read (by omega) (by omega) hi
    have rA : m₁ (BitVec.ofNat w (A + t)) = some (.word (BitVec.ofNat w (hi t))) := by
      rw [f.read (by omega) (by omega) (Or.inr (by omega))]; exact hiVals t (by omega)
    have rB : m₁ (BitVec.ofNat w (B + t)) = some (.word (BitVec.ofNat w (lo t))) := by
      rw [f.read (by omega) (by omega) (Or.inr (by omega))]; exact loVals t (by omega)
    refine MemSpec.mono (shared74PackBody_spec ctrl hiAbove loAbove fitsA fitsB (by omega)
      ((rd _ (by omega)).trans kCell) ((rd _ (by omega)).trans sCell)
      ((rd _ (by omega)).trans ACell) ((rd _ (by omega)).trans BCell)
      ((rd _ (by omega)).trans aCell) hc hcur rA rB) ?_
    rintro c m₂ ⟨d8, d9, dat, f2, s2, cost⟩
    refine ⟨⟨by omega, d8, by rwa [show k - j = t + 1 by omega], ?_, ?_, same.trans s2⟩, cost⟩
    · intro u hu
      by_cases hut : u = t
      · subst hut; exact dat
      · rw [f2.read (by omega) (by omega) (by omega)]; exact done u (by omega)
    · exact (f.mono le_rfl le_rfl (by omega)).trans (f2.mono le_rfl (by omega) (by omega))
  · refine ⟨le_rfl, by cell_read, by cell_read [Nat.sub_self], fun t ht ↦ by omega, ?_, ?_⟩
    · intro i fi ci wi
      cell_read
    · intro i fi li ui
      cell_read
  · rintro c m' ⟨⟨-, -, -, done, f, same⟩, cost⟩
    exact ⟨fun t ht ↦ done t (by omega), by simpa using f, same, by omega⟩

public theorem shared74Sort_spec {w C k s A B R a b out : ℕ} {hi lo : ℕ → ℕ} {m : Mem w}
    (ctrl : C + 15 ≤ a) (bufs : a + k + 3 ≤ b) (hiAbove : b + k + 2 ≤ A)
    (loAbove : b + k + 2 ≤ B) (hiOut : A + k ≤ out) (loOut : B + k ≤ out)
    (fits : out + 3 * k < 2 ^ w) (digits : R ≤ w)
    (keysFit : ∀ i, i < k → (hi i * s + lo i) * k + i < 2 ^ R)
    (kCell : m (BitVec.ofNat w C) = some (.word (BitVec.ofNat w k)))
    (sCell : m (BitVec.ofNat w (C + 1)) = some (.word (BitVec.ofNat w s)))
    (ACell : m (BitVec.ofNat w (C + 2)) = some (.word (BitVec.ofNat w A)))
    (BCell : m (BitVec.ofNat w (C + 3)) = some (.word (BitVec.ofNat w B)))
    (RCell : m (BitVec.ofNat w (C + 4)) = some (.word (BitVec.ofNat w R)))
    (aCell : m (BitVec.ofNat w (C + 5)) = some (.word (BitVec.ofNat w a)))
    (bCell : m (BitVec.ofNat w (C + 6)) = some (.word (BitVec.ofNat w b)))
    (outCell : m (BitVec.ofNat w (C + 7)) = some (.word (BitVec.ofNat w out)))
    (hiVals : ∀ i, i < k → m (BitVec.ofNat w (A + i)) = some (.word (BitVec.ofNat w (hi i))))
    (loVals : ∀ i, i < k → m (BitVec.ofNat w (B + i)) = some (.word (BitVec.ofNat w (lo i)))) :
    MemSpec (order74SortProgram C) m fun c m' ↦
      ∃ ord : List ℕ, IsStableOrder (fun i ↦ hi i * s + lo i) k ord ∧
        (∀ r (h : r < ord.length),
          m' (BitVec.ofNat w (out + r)) = some (.word (BitVec.ofNat w ord[r])) ∧
          m' (BitVec.ofNat w (out + k + ord[r])) = some (.word (BitVec.ofNat w r)) ∧
          m' (BitVec.ofNat w (out + 2 * k + r)) =
            some (.word (BitVec.ofNat w (hi ord[r] * s + lo ord[r])))) ∧
        Same 0 (C + 8) m m' ∧
        (∀ i, i < 2 ^ w → C + 14 ≤ i → (i < a - 1 ∨ b + k + 2 ≤ i) →
          (i < out ∨ out + 3 * k ≤ i) → m' (BitVec.ofNat w i) = m (BitVec.ofNat w i)) ∧
        c ≤ (20 * k + 23) * R + 186 * k + 41 := by
  obtain ⟨xs, hxs⟩ : ∃ xs, xs = (List.range k).map (fun i ↦ (hi i * s + lo i) * k + i) :=
    ⟨_, rfl⟩
  have xsLen : xs.length = k := by simp [hxs]
  have pow : 2 ^ R ≤ 2 ^ w := Nat.pow_le_pow_right (by norm_num) digits
  have xsFit : ∀ x ∈ xs, x < 2 ^ R := by
    intro x hx
    rw [hxs] at hx
    obtain ⟨i, hi, rfl⟩ := List.mem_map.mp hx
    exact keysFit i (List.mem_range.mp hi)
  have xsNodup : xs.Nodup := by
    rw [hxs]
    refine List.Nodup.map_on ?_ List.nodup_range
    intro i hi j hj e
    have := congrArg (· % k) e
    rwa [Nat.add_comm, Nat.add_mul_mod_self_right, Nat.mod_eq_of_lt (List.mem_range.mp hi),
      Nat.add_comm, Nat.add_mul_mod_self_right, Nat.mod_eq_of_lt (List.mem_range.mp hj)] at this
  obtain ⟨perm, sorted⟩ := radixSortPositions_correct R xsFit xsNodup
  obtain ⟨S, hS⟩ : ∃ S, S = radixSortPositions R xs := ⟨_, rfl⟩
  rw [← hS] at perm sorted
  have SLen : S.length = k := perm.length_eq.trans xsLen
  have SNodup : S.Nodup := perm.nodup_iff.mpr xsNodup
  have mem (r : ℕ) (hr : r < k) :
      S[r]'(by omega) ∈ (List.range k).map (fun i ↦ (fun i ↦ hi i * s + lo i) i * k + i) := by
    have h := perm.mem_iff.mp (List.getElem_mem (l := S) (n := r) (by omega))
    subst hxs
    exact h
  unfold order74SortProgram
  refine MemSpec.bind (shared74Pack_spec (hi := hi) (lo := lo) (by omega) (by omega) (by omega)
    (by omega) (by omega) kCell sCell ACell BCell aCell hiVals loVals) ?_
  rintro c₁ m₁ ⟨packed, f₁, same₁, cost₁⟩
  have rd₁ (i : ℕ) (hi : i < C + 8) : m₁ (BitVec.ofNat w i) = m (BitVec.ofNat w i) :=
    same₁.read (by omega) (by omega) hi
  have data : PositionWords a xs m₁ := by
    intro j hj
    have hjk : j < k := by omega
    subst hxs
    simpa using packed j hjk
  refine MemSpec.bind (order74Radix_spec (xs := xs) xsLen (by omega) bufs (by omega) digits
    (fun x hx ↦ lt_of_lt_of_le (xsFit x hx) pow) ((rd₁ _ (by omega)).trans kCell)
    ((rd₁ _ (by omega)).trans RCell) ((rd₁ _ (by omega)).trans aCell)
    ((rd₁ _ (by omega)).trans bCell) data) ?_
  rintro c₂ m₂ ⟨c13, sortedData, f₂, same₂, cost₂⟩
  rw [← hS] at sortedData
  generalize hF : (if R % 2 = 0 then a else b) = F at c13 sortedData
  have hFa : a ≤ F := by subst hF; split <;> omega
  have hFb : F ≤ b := by subst hF; split <;> omega
  have rd₂ (i : ℕ) (hi : i < C + 8) : m₂ (BitVec.ofNat w i) = m (BitVec.ofNat w i) :=
    (same₂.read (by omega) (by omega) (by omega)).trans (rd₁ i hi)
  refine MemSpec.mono (order74Unpack_spec (v := fun r ↦ S.getD r 0) (F := F) (by omega)
    (by omega) fits ((rd₂ _ (by omega)).trans kCell) ((rd₂ _ (by omega)).trans outCell) c13
    ?_ ?_ ?_) ?_
  · intro r hr
    simp only [List.getD_eq_getElem _ _ (show r < S.length by omega)]
    exact sortedData r (by omega)
  · intro r hr
    simp only [List.getD_eq_getElem _ _ (show r < S.length by omega)]
    exact lt_of_lt_of_le (xsFit _ (perm.mem_iff.mp (List.getElem_mem _))) pow
  · intro r r' hr hr' e
    simp only [List.getD_eq_getElem _ _ (show r < S.length by omega),
      List.getD_eq_getElem _ _ (show r' < S.length by omega)] at e
    obtain ⟨-, -, e1⟩ := order74_mem_packed (mem r hr)
    obtain ⟨-, -, e2⟩ := order74_mem_packed (mem r' hr')
    have eq : S[r]'(by omega) = S[r']'(by omega) := by rw [e1, e2, e]
    exact (List.Nodup.getElem_inj_iff SNodup).mp eq
  · rintro c₃ m₃ ⟨outs, f₃, same₃, cost₃⟩
    refine ⟨S.map (· % k), order74_packed_isStableOrder (key := fun i ↦ hi i * s + lo i)
      (by rw [← hxs]; exact perm) sorted, ?_, ?_, ?_, by omega⟩
    · intro r hr
      have hrk : r < k := by simpa [SLen] using hr
      obtain ⟨o1, o2, o3⟩ := outs r hrk
      simp only [List.getD_eq_getElem _ _ (show r < S.length by omega)] at o1 o2 o3
      obtain ⟨-, dk, -⟩ := order74_mem_packed (mem r hrk)
      simp only [List.getElem_map]
      refine ⟨o1, o2, ?_⟩
      rw [o3, dk]
    · exact (same₁.trans (same₂.mono le_rfl (by omega))).trans same₃
    · intro i fi ci w1 w2
      rw [f₃.read fi ci w2, f₂.read fi ci w1, f₁.read fi ci (by omega)]

@[expose] public def shared74OrderSetup (C : ℕ) : Stmt :=
  .seq (copyWordCell dir74N C)
  (.seq (copyWordCell dir74N (C + 1))
  (.seq (order74OpCells .add (C + 4) dir74Clog dir74Clog)
  (.seq (order74OpCells .add (C + 4) (C + 4) dir74Clog)
  (.seq (addConstCell (C + 5) (dir74Base .sort) 1)
  (.seq (order74OpCells .add (C + 6) (C + 5) C) (addConstCell (C + 6) (C + 6) 3))))))

@[expose] public def shared74OrderProgram (C : ℕ) : Stmt :=
  .seq (shared74OrderSetup C) (order74SortProgram C)

public theorem shared74OrderSetup_spec {w C n ℓ S : ℕ} {m : Mem w}
    (ctrl : C + 14 ≤ low74Dir) (big : cstackBase ≤ 2 ^ w)
    (nCell : Holds m dir74N n) (ℓCell : Holds m dir74Clog ℓ)
    (SCell : Holds m (dir74Base .sort) S) :
    MemSpec (shared74OrderSetup C) m fun c m' ↦
      Holds m' C n ∧ Holds m' (C + 1) n ∧ Holds m' (C + 4) (3 * ℓ) ∧
      Holds m' (C + 5) (S + 1) ∧ Holds m' (C + 6) (S + 1 + n + 3) ∧
      Same 0 C m m' ∧ Keeps (C + 2) (C + 4) (C + 7) m m' ∧ c = 41 := by
  unfold low74Dir at ctrl
  unfold cstackBase at big
  unfold shared74OrderSetup
  rw [show dir74N = 193 from rfl, show dir74Clog = 194 from rfl,
    show dir74Base .sort = 231 from rfl] at *
  mstep copyWordCell_spec (dst := C) nCell
  mstep copyWordCell_spec (dst := C + 1) (by cell_read)
  mstep order74AddCells_spec (by cell_read) (by cell_read)
  mstep order74AddCells_spec (by cell_read) (by cell_read)
  mstep addConstCell_spec (k := 1) (by cell_read)
  mstep order74AddCells_spec (by cell_read) (by cell_read)
  mlast addConstCell_spec (k := 3) (by cell_read)
  unfold Holds
  refine ⟨by cell_read, by cell_read, by cell_read [show 3 * ℓ = ℓ + ℓ + ℓ by omega],
    by cell_read, by cell_read, ?_, ?_, rfl⟩
  · intro i fi li ui
    cell_read
  · intro i fi ci wi
    cell_read

@[expose] public def Shared74OrderOut {w : ℕ} (m : Mem w) (n out : ℕ) (hi lo : ℕ → ℕ)
    {ord : List ℕ} (sorted : IsStableOrder (fun i ↦ hi i * n + lo i) n ord) : Prop :=
  (∀ r : Fin n, Holds m (out + (r : ℕ)) (sorted.equiv r : ℕ)) ∧
  (∀ x : Fin n, Holds m (out + n + (x : ℕ)) (sorted.equiv.symm x : ℕ)) ∧
  (∀ r : Fin n, Holds m (out + 2 * n + (r : ℕ))
    (hi (sorted.equiv r : ℕ) * n + lo (sorted.equiv r : ℕ)))

public theorem shared74OrderOut_of_list {w n out : ℕ} {hi lo : ℕ → ℕ} {m : Mem w}
    {ord : List ℕ} (sorted : IsStableOrder (fun i ↦ hi i * n + lo i) n ord)
    (outs : ∀ r (h : r < ord.length),
      Holds m (out + r) ord[r] ∧ Holds m (out + n + ord[r]) r ∧
      Holds m (out + 2 * n + r) (hi ord[r] * n + lo ord[r])) :
    Shared74OrderOut m n out hi lo sorted := by
  refine ⟨fun r ↦ ?_, fun x ↦ ?_, fun r ↦ ?_⟩
  · have hr : (r : ℕ) < ord.length := by rw [sorted.length]; exact r.isLt
    rw [sorted.equiv_apply]
    exact (outs r hr).1
  · have hr : ((sorted.equiv.symm x : Fin n) : ℕ) < ord.length := by
      rw [sorted.length]; exact (sorted.equiv.symm x).isLt
    have e : ord[((sorted.equiv.symm x : Fin n) : ℕ)] = (x : ℕ) := by
      rw [← sorted.equiv_apply, Equiv.apply_symm_apply]
    have h := (outs _ hr).2.1
    rwa [e] at h
  · have hr : (r : ℕ) < ord.length := by rw [sorted.length]; exact r.isLt
    rw [sorted.equiv_apply]
    exact (outs r hr).2.2

public theorem shared74_keysFit {n : ℕ} {hi lo : ℕ → ℕ} (hiFit : ∀ i, i < n → hi i < n)
    (loFit : ∀ i, i < n → lo i < n) (i : ℕ) (hi' : i < n) :
    (hi i * n + lo i) * n + i < 2 ^ (3 * Nat.clog 2 (n + 2)) := by
  have hn : n < 2 ^ Nat.clog 2 (n + 2) := by
    have := Nat.le_pow_clog (b := 2) (by norm_num) (n + 2)
    omega
  have key : hi i * n + lo i < n * n := lexKey_lt_sq (hiFit i hi') (loFit i hi')
  have packed : (hi i * n + lo i) * n + i < n * n * n + 0 :=
    lexKey_lt_of_fst_lt (f' := 0) hi' key
  have cube : n * n * n ≤ 2 ^ (3 * Nat.clog 2 (n + 2)) := by
    rw [show 3 * Nat.clog 2 (n + 2) = Nat.clog 2 (n + 2) + Nat.clog 2 (n + 2) +
      Nat.clog 2 (n + 2) by omega, pow_add, pow_add]
    exact Nat.mul_le_mul (Nat.mul_le_mul hn.le hn.le) hn.le
  omega

public theorem shared74Order_spec {w C n Δ A B out : ℕ} {hi lo : ℕ → ℕ} {m : Mem w}
    (hw : w = wordWidth 96 n) (dir : Dir74 m n Δ) (ctrl : C + 14 ≤ low74Dir)
    (hiIn : regionBase n .views ≤ A) (loIn : regionBase n .views ≤ B)
    (hiOut : A + n ≤ out) (loOut : B + n ≤ out)
    (outIn : out + 3 * n ≤ regionBase n .views + seg n)
    (hiFit : ∀ i, i < n → hi i < n) (loFit : ∀ i, i < n → lo i < n)
    (ACell : Holds m (C + 2) A) (BCell : Holds m (C + 3) B) (outCell : Holds m (C + 7) out)
    (hiVals : ∀ i, i < n → Holds m (A + i) (hi i))
    (loVals : ∀ i, i < n → Holds m (B + i) (lo i)) :
    MemSpec (shared74OrderProgram C) m fun c m' ↦
      ∃ (ord : List ℕ) (sorted : IsStableOrder (fun i ↦ hi i * n + lo i) n ord),
        Shared74OrderOut m' n out hi lo sorted ∧
        Same 0 C m m' ∧ Holds m' (C + 2) A ∧ Holds m' (C + 3) B ∧ Holds m' (C + 7) out ∧
        Keeps (C + 14) (regionBase n .sort) (out + 3 * n) m m' ∧
        Same (regionBase n .views) out m m' ∧ Dir74 m' n Δ ∧
        c ≤ 229 * (n + 1) * (3 * Nat.clog 2 (n + 2) + 1) := by
  have ctrl' := ctrl
  unfold low74Dir at ctrl'
  have low := low_le_seg n
  have cap : 5 * n + 6 < seg n := by
    have := quadratic_le_seg n
    nlinarith
  have hLS : regionBase n .lowStack + seg n ≤ regionBase n .sort :=
    regionBase_le (by simp [Region74.index])
  have hL0 : regionBase n .lowStack = 0 := by simp [regionBase, segBase, Region74.index]
  have hSV : regionBase n .sort + seg n ≤ regionBase n .views :=
    regionBase_le (by simp [Region74.index])
  have hVP : regionBase n .views + seg n ≤ regionBase n .persist :=
    regionBase_le (by simp [Region74.index])
  have hP : regionBase n .persist < 2 ^ w := hw ▸ regionBase_lt n .persist
  have digits : 3 * Nat.clog 2 (n + 2) ≤ w := by
    rw [hw]; unfold wordWidth; omega
  have dirCopy := dir
  obtain ⟨dN, dC, -, -, dB⟩ := dirCopy
  generalize hS : regionBase n .sort = S at *
  generalize hV : regionBase n .views = V at *
  generalize hℓ : Nat.clog 2 (n + 2) = ℓ at *
  have hS256 : 256 + n ≤ S := by omega
  have hTop : V + seg n < 2 ^ w := by omega
  unfold shared74OrderProgram
  refine MemSpec.bind (shared74OrderSetup_spec (w := w) ctrl
    (by unfold cstackBase; omega) dN dC (hS ▸ dB .sort)) ?_
  rintro c₁ m₁ ⟨kC, sC, RC, aC, bC, same₁, keep₁, cost₁⟩
  have kept (i : ℕ) (fi : i < 2 ^ w) (hi : C + 7 ≤ i) :
      m₁ (BitVec.ofNat w i) = m (BitVec.ofNat w i) := keep₁.read fi (by omega) (Or.inr hi)
  refine MemSpec.mono (shared74Sort_spec (a := S + 1) (b := S + 1 + n + 3) (out := out)
    (A := A) (B := B) (k := n) (s := n) (R := 3 * ℓ) (hi := hi) (lo := lo)
    (by omega) (by omega) (by omega) (by omega) hiOut loOut (by omega) digits
    (fun i h ↦ hℓ ▸ shared74_keysFit hiFit loFit i h) kC sC
    (by rw [keep₁.read (by omega) (by omega) (Or.inl (by omega))]; exact ACell)
    (by rw [keep₁.read (by omega) (by omega) (Or.inl (by omega))]; exact BCell) RC aC bC
    ((kept _ (by omega) (by omega)).trans outCell)
    (fun i h ↦ (kept _ (by omega) (by omega)).trans (hiVals i h))
    (fun i h ↦ (kept _ (by omega) (by omega)).trans (loVals i h))) ?_
  rintro c₂ m₂ ⟨ord, sorted, outs, same₂, frame₂, cost₂⟩
  have back (i : ℕ) (fi : i < 2 ^ w) (ci : C + 14 ≤ i) (wi : i < S ∨ out + 3 * n ≤ i) :
      m₂ (BitVec.ofNat w i) = m (BitVec.ofNat w i) := by
    rw [frame₂ i fi ci (by omega) (by omega)]
    exact keep₁.read fi (by omega) (Or.inr (by omega))
  have keepAll : Keeps (C + 14) S (out + 3 * n) m m₂ := fun i fi ci wi ↦ back i fi ci wi
  refine ⟨ord, sorted, shared74OrderOut_of_list sorted outs, ?_, ?_, ?_, ?_, keepAll, ?_, ?_, ?_⟩
  · exact same₁.trans (same₂.mono le_rfl (by omega))
  · exact (same₂.read (by omega) (by omega) (by omega)).trans
      ((keep₁.read (by omega) (by omega) (Or.inl (by omega))).trans ACell)
  · exact (same₂.read (by omega) (by omega) (by omega)).trans
      ((keep₁.read (by omega) (by omega) (Or.inl (by omega))).trans BCell)
  · exact (same₂.read (by omega) (by omega) (by omega)).trans
      ((kept _ (by omega) (by omega)).trans outCell)
  · intro i fi li ui
    rw [frame₂ i fi (by omega) (Or.inr (by omega)) (Or.inl ui)]
    exact keep₁.read fi (by omega) (Or.inr (by omega))
  · exact dir.of_same (keepAll.same (by unfold low74Dir; omega)
      (Or.inl (by unfold cstackBase; omega))) (by unfold cstackBase; omega)
  · have : (20 * n + 23) * (3 * ℓ) + 186 * n + 41 + 41 ≤ 229 * (n + 1) * (3 * ℓ + 1) := by
      nlinarith [Nat.zero_le (n * (3 * ℓ))]
    omega

public theorem shared74Order_static {w C n A B out : ℕ} {hi lo : ℕ → ℕ} {m : Mem w}
    {ctx : Section74Context n} {L : StaticData74 n}
    (hw : w = wordWidth 96 n) (h : Static74 m ctx L) (ctrl : C + 14 ≤ low74Dir)
    (hiIn : regionBase n .views ≤ A) (loIn : regionBase n .views ≤ B)
    (hiOut : A + n ≤ out) (loOut : B + n ≤ out)
    (outIn : out + 3 * n ≤ regionBase n .views + seg n)
    (hiFit : ∀ i, i < n → hi i < n) (loFit : ∀ i, i < n → lo i < n)
    (ACell : Holds m (C + 2) A) (BCell : Holds m (C + 3) B) (outCell : Holds m (C + 7) out)
    (hiVals : ∀ i, i < n → Holds m (A + i) (hi i))
    (loVals : ∀ i, i < n → Holds m (B + i) (lo i)) :
    MemSpec (shared74OrderProgram C) m fun c m' ↦
      ∃ (ord : List ℕ) (sorted : IsStableOrder (fun i ↦ hi i * n + lo i) n ord),
        Shared74OrderOut m' n out hi lo sorted ∧
        Same 0 C m m' ∧ Holds m' (C + 2) A ∧ Holds m' (C + 3) B ∧ Holds m' (C + 7) out ∧
        Keeps (C + 14) (regionBase n .sort) (out + 3 * n) m m' ∧
        Same (regionBase n .views) out m m' ∧ Static74 m' ctx L ∧
        c ≤ 229 * (n + 1) * (3 * Nat.clog 2 (n + 2) + 1) := by
  have fits : regionBase n .bfsWork ≤ 2 ^ w := by
    have := static74_fits n
    rw [hw]; omega
  have hBS : regionBase n .bfsWork + seg n ≤ regionBase n .sort :=
    regionBase_le (by simp [Region74.index])
  refine MemSpec.mono (shared74Order_spec hw h.dirs.dir ctrl hiIn loIn hiOut loOut outIn
    hiFit loFit ACell BCell outCell hiVals loVals) ?_
  rintro c m' ⟨ord, sorted, outs, s0, a2, a3, a7, keep, sameV, -, cost⟩
  exact ⟨ord, sorted, outs, s0, a2, a3, a7, keep, sameV,
    h.of_keeps_above fits keep ctrl (by omega), cost⟩

public theorem shared74OrderStep_spec {w C n Δ A B out mm : ℕ} {m : Mem w}
    (tag : Fin mm → RoundRowFamily) (draw : Fin mm → Bool) (matrix : Fin mm → Fin n → Bool)
    (step : RoundConversion) {coarseView fineView : RoundPathView}
    (views : step.views = (coarseView, fineView) ∨ step.views = (fineView, coarseView))
    (nested : coarseView.families ⊆ fineView.families)
    {coarseBlocks fineBlocks : List (List (Fin n → Bool))} {coarseIdx fineIdx : List (Fin mm)}
    (coarseRows : SampleRowList (viewSample tag draw coarseView) matrix coarseIdx
      coarseBlocks.flatten)
    (fineRows : SampleRowList (viewSample tag draw fineView) matrix fineIdx fineBlocks.flatten)
    {hi lo : ℕ → ℕ}
    (hiEq : ∀ x : Fin n, hi x.val = refineMembershipRows (fun _ ↦ 0) coarseBlocks.flatten x)
    (loEq : ∀ x : Fin n, lo x.val = refineMembershipRows (fun _ ↦ 0) fineBlocks.flatten x)
    (hw : w = wordWidth 96 n) (dir : Dir74 m n Δ) (ctrl : C + 14 ≤ low74Dir)
    (hiIn : regionBase n .views ≤ A) (loIn : regionBase n .views ≤ B)
    (hiOut : A + n ≤ out) (loOut : B + n ≤ out)
    (outIn : out + 3 * n ≤ regionBase n .views + seg n)
    (ACell : Holds m (C + 2) A) (BCell : Holds m (C + 3) B) (outCell : Holds m (C + 7) out)
    (hiVals : ∀ i, i < n → Holds m (A + i) (hi i))
    (loVals : ∀ i, i < n → Holds m (B + i) (lo i)) :
    MemSpec (shared74OrderProgram C) m fun c m' ↦
      ∃ (ord : List ℕ) (sorted : IsStableOrder (fun i ↦ hi i * n + lo i) n ord),
        Shared74OrderOut m' n out hi lo sorted ∧
        ((Respects (viewSample tag draw coarseView) (fun i r ↦ matrix i (sorted.equiv r)) ∧
            Respects (viewSample tag draw fineView) (fun i r ↦ matrix i (sorted.equiv r))) ∧
          (Respects (viewSample tag draw coarseView)
              (fun i r ↦ matrix i (sorted.equiv.symm.symm r)) ∧
            Respects (viewSample tag draw fineView)
              (fun i r ↦ matrix i (sorted.equiv.symm.symm r)))) ∧
        (∀ d : ConversionLegData n, d.shared = sorted.equiv.symm →
          Respects (viewSample tag draw step.views.1) (fun i x ↦ matrix i (d.shared.symm x)) ∧
            Respects (viewSample tag draw step.views.2)
              (fun i x ↦ matrix i (d.shared.symm x))) ∧
        Same 0 C m m' ∧ Holds m' (C + 2) A ∧ Holds m' (C + 3) B ∧ Holds m' (C + 7) out ∧
        Keeps (C + 14) (regionBase n .sort) (out + 3 * n) m m' ∧
        Same (regionBase n .views) out m m' ∧ Dir74 m' n Δ ∧
        c ≤ 229 * (n + 1) * (3 * Nat.clog 2 (n + 2) + 1) := by
  have hiFit : ∀ i, i < n → hi i < n := fun i h ↦ by
    have e := hiEq ⟨i, h⟩
    simp only at e
    rw [e]
    exact refineMembershipRows_zero_lt _ _
  have loFit : ∀ i, i < n → lo i < n := fun i h ↦ by
    have e := loEq ⟨i, h⟩
    simp only at e
    rw [e]
    exact refineMembershipRows_zero_lt _ _
  refine MemSpec.mono (shared74Order_spec hw dir ctrl hiIn loIn hiOut loOut outIn
    hiFit loFit ACell BCell outCell hiVals loVals) ?_
  rintro c m' ⟨ord, sorted, outs, rest⟩
  exact ⟨ord, sorted, outs,
    shared74Order_respects tag draw matrix nested coarseRows fineRows hiEq loEq sorted,
    fun d hd ↦ shared74Order_legData_shared tag draw matrix step views nested coarseRows
      fineRows hiEq loEq sorted d hd, rest⟩

#print axioms shared74PackBody_spec
#print axioms shared74Pack_spec
#print axioms shared74Sort_spec
#print axioms shared74OrderSetup_spec
#print axioms shared74OrderOut_of_list
#print axioms shared74_keysFit
#print axioms shared74Order_spec
#print axioms shared74Order_static
#print axioms shared74OrderStep_spec

end BaselineAudit
