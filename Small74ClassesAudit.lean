module

public import Small74LogicAudit
public import Ldd74TablesAudit

namespace BaselineAudit
open UDG.Ram
open Finset

section Math

@[expose] public def scOut (pc : ℕ → ℕ) (p t : ℕ) : ℕ := if pc t = p then 0 else 1

@[expose] public def scLo (n : ℕ) (dR : ℕ → ℕ → ℕ) (pc : ℕ → ℕ) (p i0 j t : ℕ) : ℕ :=
  (dR (i0 + j) t + n - dR i0 t) * scOut pc p t

public structure ScGood (n : ℕ) (out : ℕ → ℕ) (lo : ℕ → ℕ → ℕ) (j : ℕ) (lab : ℕ → ℕ) :
    Prop where
  lt : ∀ t < n, lab t < n
  inEq : ∀ t t', t < n → t' < n → out t = 0 → out t' = 0 → lab t = lab t'
  inLe : ∀ t t', t < n → t' < n → out t ≠ 0 → out t' = 0 → lab t' ≤ lab t
  outIff : ∀ t t', t < n → t' < n → out t ≠ 0 → out t' ≠ 0 →
    (lab t = lab t' ↔ ∀ j' < j, lo j' t = lo j' t')

public structure ScDense (n : ℕ) (out : ℕ → ℕ) (lo : ℕ → ℕ → ℕ) (j : ℕ) (lab : ℕ → ℕ)
    (top : ℕ) : Prop where
  good : ScGood n out lo j lab
  inZero : ∀ t < n, out t = 0 → lab t = 0
  outRange : ∀ t < n, out t ≠ 0 → 1 ≤ lab t ∧ lab t ≤ top
  dense : ∀ c, 1 ≤ c → c ≤ top → ∃ t < n, out t ≠ 0 ∧ lab t = c
  topLt : top < n

@[expose] public def scKey (n : ℕ) (lo : ℕ → ℕ → ℕ) (j : ℕ) (lab : ℕ → ℕ) (t : ℕ) : ℕ :=
  lab t * (2 * n) + lo j t

@[expose] public noncomputable def scCuts (n : ℕ) (lo : ℕ → ℕ → ℕ) (j : ℕ) (lab : ℕ → ℕ) :
    Finset ℕ :=
  (range n).image (scKey n lo j lab)

@[expose] public noncomputable def scNext (n : ℕ) (lo : ℕ → ℕ → ℕ) (j : ℕ) (lab : ℕ → ℕ)
    (t : ℕ) : ℕ :=
  rankCutIndex (scCuts n lo j lab) (scKey n lo j lab t)

public theorem sc_init {n : ℕ} {out : ℕ → ℕ} {lo : ℕ → ℕ → ℕ} (hn : 0 < n) :
    ScGood n out lo 0 (fun _ ↦ 0) :=
  ⟨fun _ _ ↦ hn, fun _ _ _ _ _ _ ↦ rfl, fun _ _ _ _ _ _ ↦ le_rfl,
    fun _ _ _ _ _ _ ↦ ⟨fun _ _ h ↦ absurd h (Nat.not_lt_zero _), fun _ ↦ rfl⟩⟩

public theorem sc_lex_eq {s a b x y : ℕ} (ha : a < s) (hb : b < s)
    (h : x * s + a = y * s + b) : x = y ∧ a = b := by
  rcases lt_trichotomy x y with c | c | c
  · have : (x + 1) * s ≤ y * s := Nat.mul_le_mul_right _ c
    nlinarith
  · subst c
    exact ⟨rfl, by omega⟩
  · have : (y + 1) * s ≤ x * s := Nat.mul_le_mul_right _ c
    nlinarith

public theorem sc_round {n j : ℕ} {out : ℕ → ℕ} {lo : ℕ → ℕ → ℕ} {lab : ℕ → ℕ}
    (g : ScGood n out lo j lab) (hin : ∃ t < n, out t = 0)
    (loIn : ∀ t < n, out t = 0 → lo j t = 0)
    (loOut : ∀ t < n, out t ≠ 0 → 1 ≤ lo j t ∧ lo j t < 2 * n) :
    ScDense n out lo (j + 1) (scNext n lo j lab) ((scCuts n lo j lab).card - 1) := by
  obtain ⟨tin, htin, otin⟩ := hin
  have hn : 0 < n := by omega
  have loLt : ∀ t < n, lo j t < 2 * n := fun t ht ↦ by
    by_cases o : out t = 0
    · rw [loIn t ht o]; omega
    · exact (loOut t ht o).2
  have mem : ∀ t < n, scKey n lo j lab t ∈ scCuts n lo j lab := fun t ht ↦
    mem_image_of_mem _ (mem_range.mpr ht)
  have keq : ∀ t t', t < n → t' < n →
      (scKey n lo j lab t = scKey n lo j lab t' ↔ lab t = lab t' ∧ lo j t = lo j t') := by
    intro t t' ht ht'
    constructor
    · intro e
      exact sc_lex_eq (loLt t ht) (loLt t' ht') e
    · rintro ⟨e1, e2⟩
      unfold scKey
      rw [e1, e2]
  have ieq : ∀ t t', t < n → t' < n →
      (scNext n lo j lab t = scNext n lo j lab t' ↔
        scKey n lo j lab t = scKey n lo j lab t') := by
    intro t t' ht ht'
    unfold scNext
    constructor
    · intro e
      exact le_antisymm ((rankCutIndex_le_iff (mem t ht) (mem t' ht')).mp e.le)
        ((rankCutIndex_le_iff (mem t' ht') (mem t ht)).mp e.ge)
    · intro e
      rw [e]
  have kmin : ∀ t < n, scKey n lo j lab tin ≤ scKey n lo j lab t := by
    intro t ht
    unfold scKey
    rw [loIn tin htin otin]
    by_cases o : out t = 0
    · rw [loIn t ht o, g.inEq tin t htin ht otin o]
    · have := Nat.mul_le_mul_right (2 * n) (g.inLe t tin ht htin o otin)
      omega
  have klt : ∀ t < n, out t ≠ 0 → scKey n lo j lab tin < scKey n lo j lab t := by
    intro t ht o
    unfold scKey
    rw [loIn tin htin otin]
    have := Nat.mul_le_mul_right (2 * n) (g.inLe t tin ht htin o otin)
    have := (loOut t ht o).1
    omega
  have izero : ∀ t < n, out t = 0 → scNext n lo j lab t = 0 := by
    intro t ht o
    have e : scKey n lo j lab t = scKey n lo j lab tin :=
      (keq t tin ht htin).mpr ⟨g.inEq t tin ht htin o otin, by rw [loIn t ht o, loIn tin htin otin]⟩
    unfold scNext
    rw [e]
    refine rankCutIndex_eq_zero (mem tin htin) fun c hc ↦ ?_
    obtain ⟨t', ht', rfl⟩ := mem_image.mp hc
    exact kmin t' (mem_range.mp ht')
  have ilt : ∀ t < n, scNext n lo j lab t < (scCuts n lo j lab).card := fun t ht ↦
    rankCutIndex_lt_card (mem t ht)
  have cardLe : (scCuts n lo j lab).card ≤ n := card_image_le.trans (by simp)
  refine ⟨⟨fun t ht ↦ lt_of_lt_of_le (ilt t ht) cardLe, ?_, ?_, ?_⟩, izero, ?_, ?_, ?_⟩
  · intro t t' ht ht' o o'
    rw [izero t ht o, izero t' ht' o']
  · intro t t' ht ht' o o'
    rw [izero t' ht' o']
    exact Nat.zero_le _
  · intro t t' ht ht' o o'
    rw [ieq t t' ht ht', keq t t' ht ht', g.outIff t t' ht ht' o o']
    constructor
    · rintro ⟨a, b⟩ j' hj'
      rcases Nat.lt_succ_iff_lt_or_eq.mp hj' with h | h
      · exact a j' h
      · rw [h]; exact b
    · intro a
      exact ⟨fun j' hj' ↦ a j' (by omega), a j (by omega)⟩
  · intro t ht o
    have l : scNext n lo j lab tin < scNext n lo j lab t :=
      (rankCutIndex_lt_iff (mem tin htin) (mem t ht)).mpr (klt t ht o)
    have z := izero tin htin otin
    have := ilt t ht
    omega
  · intro c c1 c2
    have hc : c < (scCuts n lo j lab).card := by
      have := ilt tin htin
      omega
    obtain ⟨cm, ci⟩ := rankCutValue_mem_index hc
    obtain ⟨t, ht, e⟩ := mem_image.mp cm
    have ht' : t < n := mem_range.mp ht
    have lab_t : scNext n lo j lab t = c := by unfold scNext; rw [e, ci]
    refine ⟨t, ht', fun o ↦ ?_, lab_t⟩
    rw [izero t ht' o] at lab_t
    omega
  · have := ilt tin htin
    omega

public theorem sc_image_ord {n : ℕ} {ord : List ℕ} (hp : ord.Perm (List.range n)) (K : ℕ → ℕ) :
    (range n).image (fun r ↦ K (ord.getD r 0)) = (range n).image K := by
  ext x
  simp only [mem_image, mem_range]
  constructor
  · rintro ⟨r, hr, rfl⟩
    exact ⟨_, ord_getD_lt hp hr, rfl⟩
  · rintro ⟨t, ht, rfl⟩
    have tm : t ∈ ord := hp.mem_iff.mpr (List.mem_range.mpr ht)
    obtain ⟨r, hr, e⟩ := List.mem_iff_getElem.mp tm
    have len := ord74_length hp
    refine ⟨r, by omega, ?_⟩
    rw [List.getD_eq_getElem _ _ hr, e]

public theorem sc_ord_surj {n : ℕ} {ord : List ℕ} (hp : ord.Perm (List.range n)) {t : ℕ}
    (ht : t < n) : ∃ r < n, ord.getD r 0 = t := by
  have tm : t ∈ ord := hp.mem_iff.mpr (List.mem_range.mpr ht)
  obtain ⟨r, hr, e⟩ := List.mem_iff_getElem.mp tm
  have len := ord74_length hp
  exact ⟨r, by omega, by rw [List.getD_eq_getElem _ _ hr, e]⟩

public theorem sc_ord_inj {n : ℕ} {ord : List ℕ} (hp : ord.Perm (List.range n)) {r r' : ℕ}
    (hr : r < n) (hr' : r' < n) (e : ord.getD r 0 = ord.getD r' 0) : r = r' := by
  have len := ord74_length hp
  have nd : ord.Nodup := hp.nodup_iff.mpr List.nodup_range
  rw [List.getD_eq_getElem _ _ (by omega), List.getD_eq_getElem _ _ (by omega)] at e
  exact (List.Nodup.getElem_inj_iff nd).mp e

public theorem sc_dense_eq {n j : ℕ} {lo : ℕ → ℕ → ℕ} {lab : ℕ → ℕ} {ord : List ℕ}
    (hp : ord.Perm (List.range n)) {r : ℕ} :
    tbDense (fun r ↦ scKey n lo j lab (ord.getD r 0)) n r =
      scNext n lo j lab (ord.getD r 0) := by
  unfold tbDense scNext tbCuts scCuts
  rw [sc_image_ord hp]

public theorem sc_mono {n j : ℕ} {lo : ℕ → ℕ → ℕ} {lab : ℕ → ℕ} {ord : List ℕ}
    (hs : IsStableOrder (scKey n lo j lab) n ord) :
    TbMono (fun r ↦ scKey n lo j lab (ord.getD r 0)) n := by
  intro r r' le lt
  rcases Nat.eq_or_lt_of_le le with e | e
  · rw [e]
  · have := tb_sorted hs e lt
    unfold StableBefore at this
    dsimp only at this ⊢
    omega

public theorem sc_count_eq {n j : ℕ} {lo : ℕ → ℕ → ℕ} {lab : ℕ → ℕ} {ord : List ℕ}
    (hs : IsStableOrder (scKey n lo j lab) n ord) (hn : 0 < n) :
    tbK (fun r ↦ scKey n lo j lab (ord.getD r 0)) n n = (scCuts n lo j lab).card := by
  have last := tbDense_last (sc_mono hs) hn
  unfold tbK
  rw [ite_eq_right (show ¬ n = 0 by omega), last]
  unfold tbCuts scCuts
  rw [sc_image_ord hs.1]

public theorem sc_select {n : ℕ} {lab dv : ℕ → ℕ} {ord : List ℕ}
    (hs : IsStableOrder (fun i ↦ lab i * (2 * n) + dv i) n ord)
    {c : ℕ} (hc : ∃ t < n, lab t = c) :
    ∃ r < n, lab (ord.getD r 0) = c ∧
      (∀ r'', r < r'' → r'' < n → lab (ord.getD r'' 0) ≠ lab (ord.getD r 0)) ∧
      ∀ t < n, lab t = c → dv t ≤ dv (ord.getD r 0) := by
  classical
  obtain ⟨t0, ht0, e0⟩ := hc
  obtain ⟨q0, hq0, eq0⟩ := sc_ord_surj hs.1 ht0
  obtain ⟨S, hS⟩ : ∃ S : Finset ℕ, S = (range n).filter (fun r ↦ lab (ord.getD r 0) = c) :=
    ⟨_, rfl⟩
  have memS : ∀ r, r ∈ S ↔ r < n ∧ lab (ord.getD r 0) = c := by
    intro r
    rw [hS, mem_filter, mem_range]
  have ne : S.Nonempty := ⟨q0, (memS q0).mpr ⟨hq0, by rw [eq0, e0]⟩⟩
  have hmem := S.max'_mem ne
  have hle : ∀ x ∈ S, x ≤ S.max' ne := fun x hx ↦ S.le_max' x hx
  generalize S.max' ne = r at hmem hle
  obtain ⟨hrn, hrc⟩ := (memS r).mp hmem
  refine ⟨r, hrn, hrc, ?_, ?_⟩
  · intro r'' h1 h2 e
    have := hle r'' ((memS r'').mpr ⟨h2, by rw [e, hrc]⟩)
    omega
  · intro t ht e
    obtain ⟨q, hq, eq⟩ := sc_ord_surj hs.1 ht
    have hqr : q ≤ r := hle q ((memS q).mpr ⟨hq, by rw [eq, e]⟩)
    rcases Nat.eq_or_lt_of_le hqr with h | h
    · exact le_of_eq (by rw [← eq, h])
    · have sb := tb_sorted hs h hrn
      unfold StableBefore at sb
      dsimp only at sb
      rw [eq, e, hrc] at sb
      omega

public theorem sc_keys_fit {n ℓ x y i : ℕ} (hl : n + 2 ≤ 2 ^ ℓ) (hx : x < n) (hy : y < 2 * n)
    (hi : i < n) : (x * (2 * n) + y) * n + i < 2 ^ (3 * ℓ + 2) := by
  have h1 : x * (2 * n) + y < 2 * n * n := by nlinarith
  have h2 : (x * (2 * n) + y) * n + i < 2 * (n * n * n) := by nlinarith
  have e : 2 ^ (3 * ℓ + 2) = 4 * (2 ^ ℓ * 2 ^ ℓ * 2 ^ ℓ) := by
    rw [pow_add, show 3 * ℓ = ℓ * 3 by ring, pow_mul]; ring
  have h3 : n * n * n ≤ 2 ^ ℓ * 2 ^ ℓ * 2 ^ ℓ := by
    have a : n ≤ 2 ^ ℓ := by omega
    exact Nat.mul_le_mul (Nat.mul_le_mul a a) a
  omega

end Math

section Bodies

variable {w : ℕ}

@[expose] public def scClearBody : Stmt :=
  .seq (order74OpCells .add 155 161 143)
  (.seq (storeWordDeref 156 155 0)
  (.seq (addConstCell 143 143 1) (subConstCell 142 142 1)))

public theorem scClearBody_spec {j t W : ℕ} {m : Mem w} (lay : 256 ≤ W) (fits : W + t < 2 ^ w)
    (c142 : Holds m 142 (j + 1)) (c143 : Holds m 143 t) (c156 : Holds m 156 0)
    (c161 : Holds m 161 W) :
    MemSpec scClearBody m fun k m' ↦
      Holds m' (W + t) 0 ∧ Holds m' 142 j ∧ Holds m' 143 (t + 1) ∧
      FrameOn (fun a ↦ a = 142 ∨ a = 143 ∨ a = 155 ∨ a = W + t) m m' ∧ k ≤ 30 := by
  unfold scClearBody
  mstep order74AddCells_spec c161 c143
  mstep storeWordDeref_spec (off := 0) (p := W + t) (by vr_read c156) (by cell_read)
  mstep addConstCell_spec (a := t) (by vr_read c143)
  mlast subConstCell_spec (a := j + 1) (by vr_read c142)
  refine ⟨by vr_read, by vr_val, by vr_val, by vr_frame, by omega⟩

@[expose] public def scFillBody : Stmt :=
  .seq (order74OpCells .add 155 167 143)
  (.seq (derefWordCell 155 0 156)
  (.seq (order74OpCells .add 155 166 143)
  (.seq (derefWordCell 155 0 157)
  (.seq (order74OpCells .add 156 156 dir74N)
  (.seq (subCells 156 156 157)
  (.seq (order74OpCells .add 155 168 143)
  (.seq (derefWordCell 155 0 158)
  (.seq (order74OpCells .lt 159 158 160)
  (.seq (order74OpCells .lt 158 160 158)
  (.seq (order74OpCells .add 159 159 158)
  (.seq (order74OpCells .mul 156 156 159)
  (.seq (order74OpCells .add 155 165 143)
  (.seq (storeWordDeref 156 155 0)
  (.seq (addConstCell 143 143 1) (subConstCell 142 142 1)))))))))))))))

public theorem scFillBody_spec {n j t LO D0 Di Pz p x y q : ℕ} {m : Mem w}
    (fits : LO + t < 2 ^ w) (big : 256 ≤ LO) (bDi : 256 ≤ Di) (bD0 : 256 ≤ D0)
    (bPz : 256 ≤ Pz) (fDi : Di + t < 2 ^ w) (fD0 : D0 + t < 2 ^ w) (fPz : Pz + t < 2 ^ w)
    (hy : y ≤ x + n) (yLt : y < 2 ^ w) (qLt : q < 2 ^ w) (pLt : p < 2 ^ w)
    (cN : Holds m dir74N n) (c142 : Holds m 142 (j + 1)) (c143 : Holds m 143 t)
    (c160 : Holds m 160 p) (c165 : Holds m 165 LO) (c166 : Holds m 166 D0)
    (c167 : Holds m 167 Di) (c168 : Holds m 168 Pz)
    (rx : Holds m (Di + t) x) (ry : Holds m (D0 + t) y) (rq : Holds m (Pz + t) q) :
    MemSpec scFillBody m fun k m' ↦
      Holds m' (LO + t) ((x + n - y) * ((if q < p then 1 else 0) + (if p < q then 1 else 0))) ∧
      Holds m' 142 j ∧ Holds m' 143 (t + 1) ∧
      FrameOn (fun a ↦ a = 142 ∨ a = 143 ∨ (155 ≤ a ∧ a < 160) ∨ a = LO + t) m m' ∧
      k ≤ 120 := by
  have hN : dir74N = 193 := rfl
  unfold scFillBody
  mstep order74AddCells_spec c167 c143
  mstep derefWordCell_spec (off := 0) (p := Di + t) (by cell_read) (by vr_read rx)
  mstep order74AddCells_spec (a := D0) (b := t) (by vr_read c166) (by vr_read c143)
  mstep derefWordCell_spec (off := 0) (p := D0 + t) (by cell_read) (by vr_read ry)
  mstep order74AddCells_spec (a := x) (b := n) (by cell_read) (by vr_read cN)
  mstep subCells_spec (a := x + n) (b := y) (by cell_read) (by cell_read)
  mstep order74AddCells_spec (a := Pz) (b := t) (by vr_read c168) (by vr_read c143)
  mstep derefWordCell_spec (off := 0) (p := Pz + t) (by cell_read) (by vr_read rq)
  mstep dict74LtCells_spec (a := q) (b := p) (e := if q < p then 1 else 0) (by vr_read)
    (by vr_read c160) qLt pLt rfl
  mstep dict74LtCells_spec (a := p) (b := q) (e := if p < q then 1 else 0) (by vr_read c160)
    (by vr_read) pLt qLt rfl
  mstep order74AddCells_spec (a := if q < p then 1 else 0) (b := if p < q then 1 else 0)
    (by cell_read) (by cell_read)
  mstep order74MulCells_spec (a := x + n - y)
    (b := (if q < p then 1 else 0) + (if p < q then 1 else 0)) (by cell_read) (by cell_read)
  mstep order74AddCells_spec (a := LO) (b := t) (by vr_read c165) (by vr_read c143)
  mstep storeWordDeref_spec (off := 0) (p := LO + t) (by cell_read) (by cell_read)
  mstep addConstCell_spec (a := t) (by vr_read c143)
  mlast subConstCell_spec (a := j + 1) (by vr_read c142)
  refine ⟨by vr_read, by vr_val, by vr_val, by vr_frame, by omega⟩

@[expose] public def scScanTail : Stmt :=
  .seq (order74OpCells .add 155 164 148)
  (.seq (storeWordDeref 151 155 0)
  (.seq (addConstCell 143 143 1) (subConstCell 142 142 1)))

@[expose] public def scScanBody : Stmt := .seq tbScanA scScanTail

public theorem scScanTail_spec {j t LAB v g : ℕ} {m : Mem w} (lay : 256 ≤ LAB)
    (fits : LAB + v < 2 ^ w) (c142 : Holds m 142 (j + 1)) (c143 : Holds m 143 t)
    (c148 : Holds m 148 v) (c151 : Holds m 151 g) (c164 : Holds m 164 LAB) :
    MemSpec scScanTail m fun k m' ↦
      Holds m' (LAB + v) g ∧ Holds m' 143 (t + 1) ∧ Holds m' 142 j ∧
      FrameOn (fun a ↦ a = 142 ∨ a = 143 ∨ a = 155 ∨ a = LAB + v) m m' ∧ k ≤ 30 := by
  unfold scScanTail
  mstep order74AddCells_spec c164 c148
  mstep storeWordDeref_spec (off := 0) (p := LAB + v) (by vr_read c151) (by cell_read)
  mstep addConstCell_spec (a := t) (by vr_read c143)
  mlast subConstCell_spec (a := j + 1) (by vr_read c142)
  refine ⟨by vr_read, by vr_val, by vr_val, by vr_frame, by omega⟩

@[expose] public def scLastBody : Stmt :=
  .seq (order74OpCells .add 155 144 143)
  (.seq (derefWordCell 155 0 148)
  (.seq (order74OpCells .add 155 164 148)
  (.seq (derefWordCell 155 0 149)
  (.seq (order74OpCells .add 155 170 149)
  (.seq (storeWordDeref 148 155 0)
  (.seq (addConstCell 143 143 1) (subConstCell 142 142 1)))))))

public theorem scLastBody_spec {j t out LAB R0 v g : ℕ} {m : Mem w} (lay : 256 ≤ out)
    (layL : 256 ≤ LAB) (layR : 256 ≤ R0) (fo : out + t < 2 ^ w) (fL : LAB + v < 2 ^ w)
    (fR : R0 + g < 2 ^ w) (c142 : Holds m 142 (j + 1)) (c143 : Holds m 143 t)
    (c144 : Holds m 144 out) (c164 : Holds m 164 LAB) (c170 : Holds m 170 R0)
    (rv : Holds m (out + t) v) (rg : Holds m (LAB + v) g) :
    MemSpec scLastBody m fun k m' ↦
      Holds m' (R0 + g) v ∧ Holds m' 142 j ∧ Holds m' 143 (t + 1) ∧
      FrameOn (fun a ↦ a = 142 ∨ a = 143 ∨ a = 148 ∨ a = 149 ∨ a = 155 ∨ a = R0 + g) m m' ∧
      k ≤ 60 := by
  unfold scLastBody
  mstep order74AddCells_spec c144 c143
  mstep derefWordCell_spec (off := 0) (p := out + t) (by cell_read) (by vr_read rv)
  mstep order74AddCells_spec (a := LAB) (b := v) (by vr_read c164) (by cell_read)
  mstep derefWordCell_spec (off := 0) (p := LAB + v) (by cell_read) (by vr_read rg)
  mstep order74AddCells_spec (a := R0) (b := g) (by vr_read c170) (by cell_read)
  mstep storeWordDeref_spec (off := 0) (p := R0 + g) (by cell_read) (by cell_read)
  mstep addConstCell_spec (a := t) (by vr_read c143)
  mlast subConstCell_spec (a := j + 1) (by vr_read c142)
  refine ⟨by vr_read, by vr_val, by vr_val, by vr_frame, by omega⟩

end Bodies

section Loops

variable {w : ℕ}

@[expose] public def scClearSetup : Stmt :=
  .seq (copyWordCell dir74N 142) (.seq (storeConstCell 0 143) (storeConstCell 0 156))

@[expose] public def ScClearInv (n W : ℕ) (m0 : Mem w) (j : ℕ) (m : Mem w) : Prop :=
  j ≤ n ∧ Holds m 142 j ∧ Holds m 143 (n - j) ∧ Holds m 156 0 ∧
  (∀ t < n - j, Holds m (W + t) 0) ∧
  FrameOn (fun a ↦ a = 142 ∨ a = 143 ∨ a = 155 ∨ a = 156 ∨ (W ≤ a ∧ a < W + n)) m0 m

public theorem scClearStep {n W : ℕ} {m0 : Mem w} (lay : 256 ≤ W) (fits : W + n < 2 ^ w)
    (c161 : Holds m0 161 W) (j : ℕ) (m : Mem w) (inv : ScClearInv n W m0 (j + 1) m) :
    MemSpec scClearBody m fun k m' ↦ ScClearInv n W m0 j m' ∧ k ≤ 30 := by
  obtain ⟨hj, c142, c143, c156, done, frame⟩ := inv
  generalize ht : n - (j + 1) = t at c143 done
  have nt : n - j = t + 1 := by omega
  refine MemSpec.mono (scClearBody_spec (j := j) (t := t) lay (by omega) c142 c143 c156
    (ldHolds_of_frame frame c161 (by omega) (by omega))) ?_
  rintro k m' ⟨v, s142, s143, f, kk⟩
  refine ⟨⟨by omega, s142, by rw [nt]; exact s143,
    ldHolds_of_frame f c156 (by omega) (by omega), ?_,
    frame.trans (f.mono fun a ha ↦ by omega)⟩, kk⟩
  rw [nt]
  intro t' ht'
  by_cases e : t' = t
  · subst e; exact v
  · exact ldHolds_of_frame f (done t' (by omega)) (by omega) (by omega)

public theorem scClear_spec {n W : ℕ} {m : Mem w} (lay : 256 ≤ W) (fits : W + n < 2 ^ w)
    (cN : Holds m dir74N n) (c161 : Holds m 161 W) :
    MemSpec (.seq scClearSetup (whileCell 142 scClearBody)) m fun k m' ↦
      (∀ t < n, Holds m' (W + t) 0) ∧
      FrameOn (fun a ↦ a = 142 ∨ a = 143 ∨ a = 155 ∨ a = 156 ∨ (W ≤ a ∧ a < W + n)) m m' ∧
      k ≤ 34 * n + 20 := by
  have hN : dir74N = 193 := rfl
  refine MemSpec.bind (Q₁ := fun k m' ↦ ScClearInv n W m n m' ∧ k ≤ 10) ?_ ?_
  · unfold scClearSetup
    mstep copyWordCell_spec cN
    mstep storeConstCell_spec
    mlast storeConstCell_spec
    exact ⟨⟨le_rfl, by vr_val, by vr_val, by vr_val, fun t ht ↦ by omega, by vr_frame⟩,
      by omega⟩
  · rintro k₁ m₁ ⟨start, k₁le⟩
    refine MemSpec.mono (MemSpec.countdown_const (c := 30) (ScClearInv n W m) (by omega)
      (fun i m' h ↦ ⟨by have := h.1; omega, h.2.1⟩)
      (fun j m' h ↦ scClearStep lay fits c161 j m' h) start) ?_
    rintro k₂ m₂ ⟨⟨-, -, -, -, done, frame⟩, k₂le⟩
    exact ⟨fun t ht ↦ done t (by omega), frame, by omega⟩

@[expose] public def scFillSetup : Stmt := .seq (copyWordCell dir74N 142) (storeConstCell 0 143)

@[expose] public def scFillVal (n : ℕ) (xv yv qv : ℕ → ℕ) (p t : ℕ) : ℕ :=
  (xv t + n - yv t) * ((if qv t < p then 1 else 0) + (if p < qv t then 1 else 0))

public structure ScFillPre (n LO D0 Di Pz p : ℕ) (xv yv qv : ℕ → ℕ) (m0 : Mem w) : Prop where
  bLO : 256 ≤ LO
  bD0 : 256 ≤ D0
  bDi : 256 ≤ Di
  bPz : 256 ≤ Pz
  lD0 : D0 + n ≤ LO
  lDi : Di + n ≤ LO
  lPz : Pz + n ≤ LO
  fits : LO + n < 2 ^ w
  pLt : p < 2 ^ w
  bnd : ∀ t < n, yv t ≤ xv t + n ∧ yv t < 2 ^ w ∧ qv t < 2 ^ w
  cN : Holds m0 dir74N n
  c160 : Holds m0 160 p
  c165 : Holds m0 165 LO
  c166 : Holds m0 166 D0
  c167 : Holds m0 167 Di
  c168 : Holds m0 168 Pz
  data : ∀ t < n, Holds m0 (Di + t) (xv t) ∧ Holds m0 (D0 + t) (yv t) ∧ Holds m0 (Pz + t) (qv t)

@[expose] public def ScFillInv (n LO : ℕ) (val : ℕ → ℕ) (m0 : Mem w) (j : ℕ) (m : Mem w) :
    Prop :=
  j ≤ n ∧ Holds m 142 j ∧ Holds m 143 (n - j) ∧ (∀ t < n - j, Holds m (LO + t) (val t)) ∧
  FrameOn (fun a ↦ a = 142 ∨ a = 143 ∨ (155 ≤ a ∧ a < 160) ∨ (LO ≤ a ∧ a < LO + n)) m0 m

public theorem scFillStep {n LO D0 Di Pz p : ℕ} {xv yv qv : ℕ → ℕ} {m0 : Mem w}
    (pre : ScFillPre n LO D0 Di Pz p xv yv qv m0) (j : ℕ) (m : Mem w)
    (inv : ScFillInv n LO (scFillVal n xv yv qv p) m0 (j + 1) m) :
    MemSpec scFillBody m fun k m' ↦ ScFillInv n LO (scFillVal n xv yv qv p) m0 j m' ∧
      k ≤ 120 := by
  obtain ⟨bLO, bD0, bDi, bPz, lD0, lDi, lPz, fits, pLt, bnd, cN, c160, c165, c166, c167, c168,
    data⟩ := pre
  obtain ⟨hj, c142, c143, done, frame⟩ := inv
  generalize ht : n - (j + 1) = t at c143 done
  have htn : t < n := by omega
  have nt : n - j = t + 1 := by omega
  have hN : dir74N = 193 := rfl
  have rd : ∀ a v, a < 2 ^ w →
      ¬ (a = 142 ∨ a = 143 ∨ (155 ≤ a ∧ a < 160) ∨ (LO ≤ a ∧ a < LO + n)) →
      Holds m0 a v → Holds m a v := fun a v fa na h0 ↦ ldHolds_of_frame frame h0 fa na
  obtain ⟨dx, dy, dq⟩ := data t htn
  obtain ⟨hy, yLt, qLt⟩ := bnd t htn
  refine MemSpec.mono (scFillBody_spec (j := j) (t := t) (by omega) bLO bDi bD0 bPz (by omega)
    (by omega) (by omega) hy yLt qLt pLt (rd _ _ (by omega) (by omega) cN) c142 c143
    (rd _ _ (by omega) (by omega) c160) (rd _ _ (by omega) (by omega) c165)
    (rd _ _ (by omega) (by omega) c166) (rd _ _ (by omega) (by omega) c167)
    (rd _ _ (by omega) (by omega) c168) (rd _ _ (by omega) (by omega) dx)
    (rd _ _ (by omega) (by omega) dy) (rd _ _ (by omega) (by omega) dq)) ?_
  rintro k m' ⟨v, s142, s143, f, kk⟩
  refine ⟨⟨by omega, s142, by rw [nt]; exact s143, ?_,
    frame.trans (f.mono fun a ha ↦ by omega)⟩, kk⟩
  rw [nt]
  intro t' ht'
  by_cases e : t' = t
  · subst e; exact v
  · exact ldHolds_of_frame f (done t' (by omega)) (by omega) (by omega)

public theorem scFill_spec {n LO D0 Di Pz p : ℕ} {xv yv qv : ℕ → ℕ} {m : Mem w}
    (pre : ScFillPre n LO D0 Di Pz p xv yv qv m) :
    MemSpec (.seq scFillSetup (whileCell 142 scFillBody)) m fun k m' ↦
      (∀ t < n, Holds m' (LO + t) (scFillVal n xv yv qv p t)) ∧
      FrameOn (fun a ↦ a = 142 ∨ a = 143 ∨ (155 ≤ a ∧ a < 160) ∨ (LO ≤ a ∧ a < LO + n)) m m' ∧
      k ≤ 124 * n + 15 := by
  have hN : dir74N = 193 := rfl
  have bLO := pre.bLO
  have fits := pre.fits
  refine MemSpec.bind (Q₁ := fun k m' ↦
    ScFillInv n LO (scFillVal n xv yv qv p) m n m' ∧ k ≤ 10) ?_ ?_
  · unfold scFillSetup
    mstep copyWordCell_spec pre.cN
    mlast storeConstCell_spec
    exact ⟨⟨le_rfl, by vr_val, by vr_val, fun t ht ↦ by omega, by vr_frame⟩, by omega⟩
  · rintro k₁ m₁ ⟨start, k₁le⟩
    refine MemSpec.mono (MemSpec.countdown_const (c := 120)
      (ScFillInv n LO (scFillVal n xv yv qv p) m) (by omega)
      (fun i m' h ↦ ⟨by have := h.1; omega, h.2.1⟩)
      (fun j m' h ↦ scFillStep pre j m' h) start) ?_
    rintro k₂ m₂ ⟨⟨-, -, -, done, frame⟩, k₂le⟩
    exact ⟨fun t ht ↦ done t (by omega), frame, by omega⟩

@[expose] public def scScanSetup : Stmt :=
  .seq (copyWordCell dir74N 142)
  (.seq (storeConstCell 0 143)
  (.seq (storeConstCell 0 145) (order74OpCells .mul 146 129 dir74N)))

public structure ScScanPre (n LAB out : ℕ) (ov ks : ℕ → ℕ) (m0 : Mem w) : Prop where
  lay : 256 ≤ LAB
  below : LAB + n ≤ out
  fits : out + 3 * n < 2 ^ w
  mono : TbMono ks n
  big : ∀ r < n, ks r < 2 * n * n
  Lfit : 2 * n * n < 2 ^ w
  ovLt : ∀ r < n, ov r < n
  ovInj : ∀ r r', r < n → r' < n → ov r = ov r' → r = r'
  cN : Holds m0 dir74N n
  c129 : Holds m0 129 (2 * n)
  c144 : Holds m0 144 out
  c164 : Holds m0 164 LAB
  data : ∀ r < n, Holds m0 (out + r) (ov r) ∧ Holds m0 (out + 2 * n + r) (ks r)

@[expose] public def ScScanInv (n LAB : ℕ) (ov ks : ℕ → ℕ) (m0 : Mem w) (j : ℕ) (m : Mem w) :
    Prop :=
  j ≤ n ∧ Holds m 142 j ∧ Holds m 143 (n - j) ∧ Holds m 145 (tbK ks n (n - j)) ∧
  Holds m 146 (tbLast ks (2 * n * n) (n - j)) ∧
  (∀ r < n - j, Holds m (LAB + ov r) (tbDense ks n r)) ∧
  FrameOn (fun a ↦ a = 142 ∨ a = 143 ∨ (145 ≤ a ∧ a < 156) ∨ (LAB ≤ a ∧ a < LAB + n)) m0 m

public theorem scScanStep {n LAB out : ℕ} {ov ks : ℕ → ℕ} {m0 : Mem w}
    (pre : ScScanPre n LAB out ov ks m0) (j : ℕ) (m : Mem w)
    (inv : ScScanInv n LAB ov ks m0 (j + 1) m) :
    MemSpec scScanBody m fun k m' ↦ ScScanInv n LAB ov ks m0 j m' ∧ k ≤ 110 := by
  obtain ⟨lay, below, fits, mono, big, Lfit, ovLt, ovInj, cN, c129, c144, c164, data⟩ := pre
  obtain ⟨hj, c142, c143, c145, c146, ranks, frame⟩ := inv
  generalize ht : n - (j + 1) = t at c143 c145 c146 ranks
  have htn : t < n := by omega
  have nt : n - j = t + 1 := by omega
  have hN : dir74N = 193 := rfl
  obtain ⟨eK, eq1⟩ := tbScan_step mono big htn
  generalize he : (if ks t = tbLast ks (2 * n * n) t then 1 else 0) = e at eK eq1
  have hv := ovLt t htn
  have keyLt : ks t < 2 ^ w := by have := big t htn; omega
  have lastLt : tbLast ks (2 * n * n) t < 2 ^ w := by
    unfold tbLast; split
    · exact Lfit
    · have := big (t - 1) (by omega); omega
  have rd : ∀ a v, a < 2 ^ w →
      ¬ (a = 142 ∨ a = 143 ∨ (145 ≤ a ∧ a < 156) ∨ (LAB ≤ a ∧ a < LAB + n)) →
      Holds m0 a v → Holds m a v := fun a v fa na h0 ↦ ldHolds_of_frame frame h0 fa na
  obtain ⟨dv, dk⟩ := data t htn
  have rv := rd (out + t) _ (by omega) (by omega) dv
  have rk : Holds m (out + t + n + n) (ks t) := by
    have := rd (out + 2 * n + t) _ (by omega) (by omega) dk
    rwa [show out + 2 * n + t = out + t + n + n by ring] at this
  have hK : tbK ks n t - e = tbDense ks n t := by omega
  unfold scScanBody
  refine MemSpec.bind (tbScanA_spec (n := n) (r := t) (v := ov t) (key := ks t)
    (last := tbLast ks (2 * n * n) t) (K := tbK ks n t) (e := e) (by omega) (by omega) keyLt
    lastLt he.symm eK (rd _ _ (by omega) (by omega) cN) c143
    (rd _ _ (by omega) (by omega) c144) c145 c146 rv rk) ?_
  rintro k₁ m₁ ⟨a145, a146, a148, -, -, a151, fa, ka⟩
  rw [hK] at a151
  have ra : ∀ a v, a < 2 ^ w → ¬ (a = 145 ∨ a = 146 ∨ (148 ≤ a ∧ a < 152) ∨ a = 155) →
      Holds m a v → Holds m₁ a v := fun a v fa' na h0 ↦ ldHolds_of_frame fa h0 fa' na
  refine MemSpec.mono (scScanTail_spec (j := j) (t := t) (LAB := LAB) (v := ov t)
    (g := tbDense ks n t) lay (by omega) (ra 142 _ (by omega) (by omega) c142)
    (ra 143 _ (by omega) (by omega) c143) a148 a151
    (ra 164 _ (by omega) (by omega) (rd 164 _ (by omega) (by omega) c164))) ?_
  rintro k₂ m₂ ⟨s1, s143, s142, fb, kb⟩
  have rb : ∀ a v, a < 2 ^ w → ¬ (a = 142 ∨ a = 143 ∨ a = 155 ∨ a = LAB + ov t) →
      Holds m₁ a v → Holds m₂ a v := fun a v fa' na h0 ↦ ldHolds_of_frame fb h0 fa' na
  refine ⟨⟨by omega, s142, by rw [nt]; exact s143, ?_, ?_, ?_, ?_⟩, by omega⟩
  · rw [nt]
    have : tbK ks n (t + 1) = tbK ks n t + 1 - e := by rw [eq1]; simp [tbK]
    rw [this]
    exact rb 145 _ (by omega) (by omega) a145
  · rw [nt]
    have : tbLast ks (2 * n * n) (t + 1) = ks t := by simp [tbLast]
    rw [this]
    exact rb 146 _ (by omega) (by omega) a146
  · rw [nt]
    intro r' hr'
    by_cases er : r' = t
    · subst er; exact s1
    · have ovne : ov r' ≠ ov t := fun e ↦ er (ovInj r' t (by omega) htn e)
      have hr'n := ovLt r' (by omega)
      exact rb _ _ (by omega) (by omega) (ra _ _ (by omega) (by omega) (ranks r' (by omega)))
  · exact frame.trans ((fa.mono fun x hx ↦ by omega).trans (fb.mono fun x hx ↦ by omega))

public theorem scScan_spec {n LAB out : ℕ} {ov ks : ℕ → ℕ} {m : Mem w}
    (pre : ScScanPre n LAB out ov ks m) :
    MemSpec (.seq scScanSetup (whileCell 142 scScanBody)) m fun k m' ↦
      (∀ r < n, Holds m' (LAB + ov r) (tbDense ks n r)) ∧ Holds m' 145 (tbK ks n n) ∧
      FrameOn (fun a ↦ a = 142 ∨ a = 143 ∨ (145 ≤ a ∧ a < 156) ∨ (LAB ≤ a ∧ a < LAB + n))
        m m' ∧
      k ≤ 114 * n + 30 := by
  have hN : dir74N = 193 := rfl
  have lay := pre.lay
  have below := pre.below
  have fits := pre.fits
  refine MemSpec.bind (Q₁ := fun k m' ↦ ScScanInv n LAB ov ks m n m' ∧ k ≤ 20) ?_ ?_
  · unfold scScanSetup
    mstep copyWordCell_spec pre.cN
    mstep storeConstCell_spec
    mstep storeConstCell_spec
    mlast order74MulCells_spec (a := 2 * n) (b := n) (by vr_read pre.c129) (by vr_read pre.cN)
    have k0 : tbK ks n (n - n) = 0 := by simp [tbK]
    have l0 : tbLast ks (2 * n * n) (n - n) = 2 * n * n := by simp [tbLast]
    refine ⟨⟨le_rfl, by vr_val, by vr_val, by rw [k0]; vr_val, by rw [l0]; vr_read,
      fun r hr ↦ by omega, by vr_frame⟩, by omega⟩
  · rintro k₁ m₁ ⟨start, k₁le⟩
    refine MemSpec.mono (MemSpec.countdown_const (c := 110) (ScScanInv n LAB ov ks m)
      (by omega) (fun i m' h ↦ ⟨by have := h.1; omega, h.2.1⟩)
      (fun j m' h ↦ scScanStep pre j m' h) start) ?_
    rintro k₂ m₂ ⟨⟨-, -, -, c145, -, ranks, frame⟩, k₂le⟩
    refine ⟨fun r hr ↦ ranks r (by omega), by rw [Nat.sub_zero] at c145; exact c145, frame,
      by omega⟩

@[expose] public def scLastSetup : Stmt := .seq (copyWordCell dir74N 142) (storeConstCell 0 143)

public structure ScLastPre (n LAB out R0 : ℕ) (ov lb : ℕ → ℕ) (m0 : Mem w) : Prop where
  lay : 256 ≤ LAB
  below1 : LAB + n ≤ out
  below2 : out + n ≤ R0
  fits : R0 + n < 2 ^ w
  ovLt : ∀ r < n, ov r < n
  lbLt : ∀ t < n, lb t < n
  cN : Holds m0 dir74N n
  c144 : Holds m0 144 out
  c164 : Holds m0 164 LAB
  c170 : Holds m0 170 R0
  data : ∀ r < n, Holds m0 (out + r) (ov r)
  labs : ∀ t < n, Holds m0 (LAB + t) (lb t)

@[expose] public def ScLastInv (n R0 : ℕ) (ov lb : ℕ → ℕ) (m0 : Mem w) (j : ℕ) (m : Mem w) :
    Prop :=
  j ≤ n ∧ Holds m 142 j ∧ Holds m 143 (n - j) ∧
  (∀ r' < n - j, (∀ r'', r' < r'' → r'' < n - j → lb (ov r'') ≠ lb (ov r')) →
    Holds m (R0 + lb (ov r')) (ov r')) ∧
  FrameOn (fun a ↦ a = 142 ∨ a = 143 ∨ a = 148 ∨ a = 149 ∨ a = 155 ∨ (R0 ≤ a ∧ a < R0 + n))
    m0 m

public theorem scLastStep {n LAB out R0 : ℕ} {ov lb : ℕ → ℕ} {m0 : Mem w}
    (pre : ScLastPre n LAB out R0 ov lb m0) (j : ℕ) (m : Mem w)
    (inv : ScLastInv n R0 ov lb m0 (j + 1) m) :
    MemSpec scLastBody m fun k m' ↦ ScLastInv n R0 ov lb m0 j m' ∧ k ≤ 60 := by
  obtain ⟨lay, below1, below2, fits, ovLt, lbLt, cN, c144, c164, c170, data, labs⟩ := pre
  obtain ⟨hj, c142, c143, done, frame⟩ := inv
  generalize ht : n - (j + 1) = t at c143 done
  have htn : t < n := by omega
  have nt : n - j = t + 1 := by omega
  have hv := ovLt t htn
  have hg := lbLt (ov t) hv
  have rd : ∀ a v, a < 2 ^ w → ¬ (a = 142 ∨ a = 143 ∨ a = 148 ∨ a = 149 ∨ a = 155 ∨
      (R0 ≤ a ∧ a < R0 + n)) → Holds m0 a v → Holds m a v :=
    fun a v fa na h0 ↦ ldHolds_of_frame frame h0 fa na
  refine MemSpec.mono (scLastBody_spec (j := j) (t := t) (out := out) (LAB := LAB) (R0 := R0)
    (v := ov t) (g := lb (ov t)) (by omega) lay (by omega) (by omega) (by omega) (by omega)
    c142 c143 (rd _ _ (by omega) (by omega) c144) (rd _ _ (by omega) (by omega) c164)
    (rd _ _ (by omega) (by omega) c170) (rd _ _ (by omega) (by omega) (data t htn))
    (rd _ _ (by omega) (by omega) (labs (ov t) hv))) ?_
  rintro k m' ⟨s1, s142, s143, f, kk⟩
  refine ⟨⟨by omega, s142, by rw [nt]; exact s143, ?_,
    frame.trans (f.mono fun a ha ↦ by omega)⟩, kk⟩
  rw [nt]
  intro r' hr' last
  by_cases e : r' = t
  · subst e; exact s1
  · have ne : lb (ov t) ≠ lb (ov r') := last t (by omega) (by omega)
    have hr'n := ovLt r' (by omega)
    have hg' := lbLt (ov r') hr'n
    exact ldHolds_of_frame f (done r' (by omega) fun r'' h1 h2 ↦ last r'' h1 (by omega))
      (by omega) (by omega)

public theorem scLast_spec {n LAB out R0 : ℕ} {ov lb : ℕ → ℕ} {m : Mem w}
    (pre : ScLastPre n LAB out R0 ov lb m) :
    MemSpec (.seq scLastSetup (whileCell 142 scLastBody)) m fun k m' ↦
      (∀ r' < n, (∀ r'', r' < r'' → r'' < n → lb (ov r'') ≠ lb (ov r')) →
        Holds m' (R0 + lb (ov r')) (ov r')) ∧
      FrameOn (fun a ↦ a = 142 ∨ a = 143 ∨ a = 148 ∨ a = 149 ∨ a = 155 ∨
        (R0 ≤ a ∧ a < R0 + n)) m m' ∧
      k ≤ 64 * n + 15 := by
  have hN : dir74N = 193 := rfl
  have lay := pre.lay
  have below1 := pre.below1
  have below2 := pre.below2
  have fits := pre.fits
  refine MemSpec.bind (Q₁ := fun k m' ↦ ScLastInv n R0 ov lb m n m' ∧ k ≤ 10) ?_ ?_
  · unfold scLastSetup
    mstep copyWordCell_spec pre.cN
    mlast storeConstCell_spec
    exact ⟨⟨le_rfl, by vr_val, by vr_val, fun r hr ↦ by omega, by vr_frame⟩, by omega⟩
  · rintro k₁ m₁ ⟨start, k₁le⟩
    refine MemSpec.mono (MemSpec.countdown_const (c := 60) (ScLastInv n R0 ov lb m)
      (by omega) (fun i m' h ↦ ⟨by have := h.1; omega, h.2.1⟩)
      (fun j m' h ↦ scLastStep pre j m' h) start) ?_
    rintro k₂ m₂ ⟨⟨-, -, -, done, frame⟩, k₂le⟩
    exact ⟨fun r' hr' last ↦ done r' (by omega) fun r'' h1 h2 ↦ last r'' h1 (by omega), frame,
      by omega⟩

public theorem scSort_spec {n W A B ℓ s : ℕ} {hi lo : ℕ → ℕ} {m : Mem w}
    (lay : 256 ≤ A) (layB : 256 ≤ B) (hA : A + n + 1 ≤ W + 2 * n + 3)
    (hB : B + n + 1 ≤ W + 2 * n + 3) (fits : W + 9 * (n + 1) < 2 ^ w) (digits : 3 * ℓ + 2 ≤ w)
    (keysFit : ∀ i < n, (hi i * s + lo i) * n + i < 2 ^ (3 * ℓ + 2))
    (c128 : Holds m 128 n) (c129 : Holds m 129 s) (c130 : Holds m 130 A)
    (c131 : Holds m 131 B) (c132 : Holds m 132 (3 * ℓ + 2))
    (c133 : Holds m 133 (W + 2 * n + 3)) (c134 : Holds m 134 (W + 3 * n + 6))
    (c135 : Holds m 135 (W + 4 * n + 8))
    (hiVals : ∀ i < n, Holds m (A + i) (hi i)) (loVals : ∀ i < n, Holds m (B + i) (lo i)) :
    MemSpec (order74SortProgram 128) m fun k m' ↦
      ∃ ord : List ℕ, IsStableOrder (fun i ↦ hi i * s + lo i) n ord ∧
        (∀ r < n, Holds m' (W + 4 * n + 8 + r) (ord.getD r 0) ∧
          Holds m' (W + 4 * n + 8 + 2 * n + r) (hi (ord.getD r 0) * s + lo (ord.getD r 0))) ∧
        FrameOn (fun x ↦ (136 ≤ x ∧ x < 142) ∨ (W + 2 * n + 2 ≤ x ∧ x < W + 8 * n + 8)) m m' ∧
        k ≤ 229 * (n + 1) * (3 * ℓ + 3) := by
  refine MemSpec.mono (order74Sort_spec (C := 128) (k := n) (s := s) (A := A) (B := B)
    (R := 3 * ℓ + 2) (a := W + 2 * n + 3) (b := W + 3 * n + 6) (out := W + 4 * n + 8)
    (hi := hi) (lo := lo) (by omega) (by omega) (by omega) (by omega) (by omega) (by omega)
    (by omega) digits keysFit c128 c129 c130 c131 c132 c133 c134 c135 hiVals loVals) ?_
  rintro k m' ⟨ord, hord, outs, same, frame, kle⟩
  have len := ord74_length hord.1
  refine ⟨ord, hord, fun r hr ↦ ?_, ?_, ?_⟩
  · obtain ⟨o1, -, o3⟩ := outs r (by omega)
    rw [List.getD_eq_getElem _ _ (by omega)]
    exact ⟨o1, o3⟩
  · intro i fi ni
    by_cases lo136 : i < 136
    · exact same.read fi (by omega) lo136
    · exact frame i fi (by omega) (by omega) (by omega)
  · have : (20 * n + 23) * (3 * ℓ + 2) + 186 * n + 41 ≤ 229 * (n + 1) * (3 * ℓ + 3) := by
      nlinarith
    omega

end Loops

section RoundMath

public theorem sc_key_lt {n x y : ℕ} (hx : x < n) (hy : y < 2 * n) :
    x * (2 * n) + y < 2 * n * n := by
  nlinarith

public theorem sc_sq_fit {n ℓ w : ℕ} (hl : n + 2 ≤ 2 ^ ℓ) (digits : 3 * ℓ + 2 ≤ w) :
    2 * n * n < 2 ^ w := by
  have a : n ≤ 2 ^ ℓ := by omega
  have h3 : n * n ≤ 2 ^ ℓ * 2 ^ ℓ := Nat.mul_le_mul a a
  have h4 : 2 ^ ℓ * 2 ^ ℓ ≤ 2 ^ ℓ * 2 ^ ℓ * 2 ^ ℓ :=
    Nat.le_mul_of_pos_right _ (Nat.two_pow_pos ℓ)
  have e : 2 ^ (3 * ℓ + 2) = 4 * (2 ^ ℓ * 2 ^ ℓ * 2 ^ ℓ) := by
    rw [pow_add, show 3 * ℓ = ℓ * 3 by ring, pow_mul]; ring
  have p := Nat.pow_le_pow_right (show 0 < 2 by norm_num) digits
  have e2 : 2 * n * n = 2 * (n * n) := by ring
  have pos := Nat.two_pow_pos w
  omega

public theorem sc_fillVal_eq {n i0 d p : ℕ} {dR : ℕ → ℕ → ℕ} {pc : ℕ → ℕ} (t : ℕ) :
    scFillVal n (dR (i0 + d)) (dR i0) pc p t = scLo n dR pc p i0 d t := by
  unfold scFillVal scLo scOut
  congr 1
  split_ifs <;> omega

public theorem sc_lo_in {n i0 d p : ℕ} {dR : ℕ → ℕ → ℕ} {pc : ℕ → ℕ} {t : ℕ}
    (o : scOut pc p t = 0) : scLo n dR pc p i0 d t = 0 := by
  unfold scLo
  rw [o, Nat.mul_zero]

public theorem sc_lo_out {n i0 d p : ℕ} {dR : ℕ → ℕ → ℕ} {pc : ℕ → ℕ} {t : ℕ}
    (o : scOut pc p t ≠ 0) (h0 : dR i0 t < n) (h1 : dR (i0 + d) t < n) :
    1 ≤ scLo n dR pc p i0 d t ∧ scLo n dR pc p i0 d t < 2 * n := by
  have o1 : scOut pc p t = 1 := by
    unfold scOut at o ⊢
    split_ifs at o ⊢ <;> omega
  unfold scLo
  rw [o1, Nat.mul_one]
  omega

public theorem sc_lo_lt {n i0 d p : ℕ} {dR : ℕ → ℕ → ℕ} {pc : ℕ → ℕ} {t : ℕ} (hn : 0 < n)
    (h0 : dR i0 t < n) (h1 : dR (i0 + d) t < n) : scLo n dR pc p i0 d t < 2 * n := by
  by_cases o : scOut pc p t = 0
  · rw [sc_lo_in o]; omega
  · exact (sc_lo_out o h0 h1).2

end RoundMath

section Rounds

variable {w : ℕ}

@[expose] public def scRoundTail : Stmt :=
  .seq (subConstCell 169 145 1)
  (.seq (order74OpCells .add 167 167 dir74N) (subConstCell 163 163 1))

@[expose] public def scRound : Stmt :=
  .seq (.seq scFillSetup (whileCell 142 scFillBody))
  (.seq (order74SortProgram 128)
  (.seq (.seq scScanSetup (whileCell 142 scScanBody)) scRoundTail))

@[expose] public def scFinal : Stmt :=
  .seq (copyWordCell 166 131)
  (.seq (order74SortProgram 128) (.seq scLastSetup (whileCell 142 scLastBody)))

public theorem scRoundTail_spec {n j K Di : ℕ} {m : Mem w} (hK : 1 ≤ K) (fits : 256 < 2 ^ w)
    (cN : Holds m dir74N n) (c145 : Holds m 145 K) (c163 : Holds m 163 (j + 1))
    (c167 : Holds m 167 Di) :
    MemSpec scRoundTail m fun k m' ↦
      Holds m' 169 (K - 1) ∧ Holds m' 167 (Di + n) ∧ Holds m' 163 j ∧
      FrameOn (fun a ↦ a = 163 ∨ a = 167 ∨ a = 169) m m' ∧ k ≤ 20 := by
  have hN : dir74N = 193 := rfl
  unfold scRoundTail
  mstep subConstCell_spec (a := K) (by vr_read c145)
  mstep order74AddCells_spec (a := Di) (b := n) (by vr_read c167) (by vr_read cN)
  mlast subConstCell_spec (a := j + 1) (by vr_read c163)
  refine ⟨by vr_read, by vr_read, by vr_val, by vr_frame, by omega⟩

public structure ScPre (n W Dz Pz p i0 M ℓ : ℕ) (dR : ℕ → ℕ → ℕ) (pc : ℕ → ℕ) (m0 : Mem w) :
    Prop where
  hn : 0 < n
  hM : 1 ≤ M ∧ M ≤ n
  lay : 256 ≤ Dz
  layP : 256 ≤ Pz
  Pb : Pz + n ≤ W
  Db : Dz + (i0 + M) * n ≤ W
  fits : W + 9 * (n + 1) < 2 ^ w
  hl : n + 2 ≤ 2 ^ ℓ
  digits : 3 * ℓ + 2 ≤ w
  pLe : p ≤ n
  dLt : ∀ i < i0 + M, ∀ t < n, dR i t < n
  pcLe : ∀ t < n, pc t ≤ n
  inside : ∃ t < n, pc t = p
  cN : Holds m0 dir74N n
  c128 : Holds m0 128 n
  c129 : Holds m0 129 (2 * n)
  c130 : Holds m0 130 W
  c131 : Holds m0 131 (W + n + 1)
  c132 : Holds m0 132 (3 * ℓ + 2)
  c133 : Holds m0 133 (W + 2 * n + 3)
  c134 : Holds m0 134 (W + 3 * n + 6)
  c135 : Holds m0 135 (W + 4 * n + 8)
  c144 : Holds m0 144 (W + 4 * n + 8)
  c160 : Holds m0 160 p
  c164 : Holds m0 164 W
  c165 : Holds m0 165 (W + n + 1)
  c166 : Holds m0 166 (Dz + i0 * n)
  c168 : Holds m0 168 Pz
  c170 : Holds m0 170 (W + 8 * n + 8)
  dData : ∀ i < i0 + M, ∀ t < n, Holds m0 (Dz + i * n + t) (dR i t)
  pData : ∀ t < n, Holds m0 (Pz + t) (pc t)

@[expose] public def scRoundW (n W : ℕ) (x : ℕ) : Prop :=
  (136 ≤ x ∧ x < 144) ∨ (145 ≤ x ∧ x < 160) ∨ x = 163 ∨ x = 167 ∨ x = 169 ∨
    (W ≤ x ∧ x < W + 8 * n + 8)

@[expose] public def ScRoundInv (n W Dz i0 M : ℕ) (dR : ℕ → ℕ → ℕ) (pc : ℕ → ℕ) (p : ℕ)
    (m0 : Mem w) (j : ℕ) (m : Mem w) : Prop :=
  j ≤ M ∧ Holds m 163 j ∧ Holds m 167 (Dz + (i0 + (M - j)) * n) ∧
  (∃ lab : ℕ → ℕ, (∀ t < n, Holds m (W + t) (lab t)) ∧
    ScGood n (scOut pc p) (scLo n dR pc p i0) (M - j) lab ∧
    (j < M → ∃ top, Holds m 169 top ∧
      ScDense n (scOut pc p) (scLo n dR pc p i0) (M - j) lab top)) ∧
  FrameOn (scRoundW n W) m0 m

public theorem scRoundStep {n W Dz Pz p i0 M ℓ : ℕ} {dR : ℕ → ℕ → ℕ} {pc : ℕ → ℕ}
    {m0 : Mem w} (pre : ScPre n W Dz Pz p i0 M ℓ dR pc m0) (j : ℕ) (m : Mem w)
    (inv : ScRoundInv n W Dz i0 M dR pc p m0 (j + 1) m) :
    MemSpec scRound m fun k m' ↦ ScRoundInv n W Dz i0 M dR pc p m0 j m' ∧
      k ≤ 1000 * ((n + 1) * (ℓ + 1)) := by
  obtain ⟨hn, ⟨hM1, hMn⟩, lay, layP, Pb, Db, fits, hl, digits, pLe, dLt, pcLe, inside, cN, c128,
    c129, c130, c131, c132, c133, c134, c135, c144, c160, c164, c165, c166, c168, c170, dData,
    pData⟩ := pre
  obtain ⟨hj, c163, c167, ⟨lab, labs, good, -⟩, frame⟩ := inv
  generalize hd : M - (j + 1) = d at c167 good
  have hdM : d < M := by omega
  have nd : M - j = d + 1 := by omega
  have hN : dir74N = 193 := rfl
  have mulA : (i0 + d) * n + n ≤ (i0 + M) * n := by
    have := Nat.mul_le_mul_right n (show i0 + d + 1 ≤ i0 + M by omega)
    rw [Nat.add_mul, one_mul] at this
    omega
  have mulB : i0 * n + n ≤ (i0 + M) * n := by
    have := Nat.mul_le_mul_right n (show i0 + 1 ≤ i0 + M by omega)
    rw [Nat.add_mul, one_mul] at this
    omega
  have rd : ∀ a v, a < 2 ^ w → ¬ scRoundW n W a → Holds m0 a v → Holds m a v :=
    fun a v fa na h0 ↦ ldHolds_of_frame frame h0 fa na
  have dl : ∀ t < n, dR i0 t < n := fun t ht ↦ dLt i0 (by omega) t ht
  have dl' : ∀ t < n, dR (i0 + d) t < n := fun t ht ↦ dLt (i0 + d) (by omega) t ht
  have labLt : ∀ t < n, lab t < n := good.lt
  have loLt : ∀ t < n, scLo n dR pc p i0 d t < 2 * n := fun t ht ↦ sc_lo_lt hn (dl t ht) (dl' t ht)
  have sq := sc_sq_fit hl digits
  unfold scRound

  refine MemSpec.bind (scFill_spec (n := n) (LO := W + n + 1) (D0 := Dz + i0 * n)
    (Di := Dz + (i0 + d) * n) (Pz := Pz) (p := p) (xv := dR (i0 + d)) (yv := dR i0) (qv := pc)
    ⟨by omega, by omega, by omega, layP, by omega, by omega, by omega, by omega, by omega,
      fun t ht ↦ ⟨by have := dl t ht; omega, by have := dl t ht; omega,
        by have := pcLe t ht; omega⟩,
      rd _ _ (by omega) (by unfold scRoundW; omega) cN,
      rd _ _ (by omega) (by unfold scRoundW; omega) c160,
      rd _ _ (by omega) (by unfold scRoundW; omega) c165,
      rd _ _ (by omega) (by unfold scRoundW; omega) c166, c167,
      rd _ _ (by omega) (by unfold scRoundW; omega) c168,
      fun t ht ↦ ⟨rd _ _ (by omega) (by unfold scRoundW; omega) (dData (i0 + d) (by omega) t ht),
        rd _ _ (by omega) (by unfold scRoundW; omega) (dData i0 (by omega) t ht),
        rd _ _ (by omega) (by unfold scRoundW; omega) (pData t ht)⟩⟩) ?_
  rintro k₁ m₁ ⟨fill, f₁, k₁le⟩
  have r1 : ∀ a v, a < 2 ^ w → ¬ scRoundW n W a → Holds m0 a v → Holds m₁ a v :=
    fun a v fa na h0 ↦ ldHolds_of_frame f₁ (rd a v fa na h0) fa
      (by unfold scRoundW at na; omega)

  refine MemSpec.bind (scSort_spec (n := n) (W := W) (A := W) (B := W + n + 1) (ℓ := ℓ)
    (s := 2 * n) (hi := lab) (lo := scLo n dR pc p i0 d) (by omega) (by omega) (by omega)
    (by omega) fits digits (fun i hi ↦ sc_keys_fit hl (labLt i hi) (loLt i hi) hi)
    (r1 _ _ (by omega) (by unfold scRoundW; omega) c128)
    (r1 _ _ (by omega) (by unfold scRoundW; omega) c129)
    (r1 _ _ (by omega) (by unfold scRoundW; omega) c130)
    (r1 _ _ (by omega) (by unfold scRoundW; omega) c131)
    (r1 _ _ (by omega) (by unfold scRoundW; omega) c132)
    (r1 _ _ (by omega) (by unfold scRoundW; omega) c133)
    (r1 _ _ (by omega) (by unfold scRoundW; omega) c134)
    (r1 _ _ (by omega) (by unfold scRoundW; omega) c135)
    (fun i hi ↦ ldHolds_of_frame f₁ (labs i hi) (by omega) (by omega))
    (fun i hi ↦ by have := fill i hi; rwa [sc_fillVal_eq] at this)) ?_
  rintro k₂ m₂ ⟨ord, hord, outs, f₂, k₂le⟩
  have hord' : IsStableOrder (scKey n (scLo n dR pc p i0) d lab) n ord := hord
  have r2 : ∀ a v, a < 2 ^ w → ¬ scRoundW n W a → Holds m0 a v → Holds m₂ a v :=
    fun a v fa na h0 ↦ ldHolds_of_frame f₂ (r1 a v fa na h0) fa
      (by unfold scRoundW at na; omega)

  refine MemSpec.bind (scScan_spec (n := n) (LAB := W) (out := W + 4 * n + 8)
    (ov := fun r ↦ ord.getD r 0)
    (ks := fun r ↦ scKey n (scLo n dR pc p i0) d lab (ord.getD r 0))
    ⟨by omega, by omega, by omega, sc_mono hord',
      fun r hr ↦ sc_key_lt (labLt _ (ord_getD_lt hord.1 hr)) (loLt _ (ord_getD_lt hord.1 hr)),
      sq, fun r hr ↦ ord_getD_lt hord.1 hr, fun r r' hr hr' e ↦ sc_ord_inj hord.1 hr hr' e,
      r2 _ _ (by omega) (by unfold scRoundW; omega) cN,
      r2 _ _ (by omega) (by unfold scRoundW; omega) c129,
      r2 _ _ (by omega) (by unfold scRoundW; omega) c144,
      r2 _ _ (by omega) (by unfold scRoundW; omega) c164, fun r hr ↦ outs r hr⟩) ?_
  rintro k₃ m₃ ⟨ranks, c145, f₃, k₃le⟩
  have r3 : ∀ a v, a < 2 ^ w → ¬ (a = 142 ∨ a = 143 ∨ (145 ≤ a ∧ a < 156) ∨
      (W ≤ a ∧ a < W + n)) → Holds m₂ a v → Holds m₃ a v :=
    fun a v fa na h0 ↦ ldHolds_of_frame f₃ h0 fa na
  have cnt := sc_count_eq hord' hn
  have cpos : 1 ≤ (scCuts n (scLo n dR pc p i0) d lab).card := by
    obtain ⟨t, ht, -⟩ := inside
    exact Finset.card_pos.mpr ⟨_, mem_image_of_mem _ (mem_range.mpr ht)⟩
  rw [cnt] at c145

  refine MemSpec.mono (scRoundTail_spec (n := n) (j := j)
    (K := (scCuts n (scLo n dR pc p i0) d lab).card) (Di := Dz + (i0 + d) * n) cpos
    (by omega) (r3 _ _ (by omega) (by omega) (r2 _ _ (by omega) (by unfold scRoundW; omega) cN))
    c145
    (r3 _ _ (by omega) (by omega) (ldHolds_of_frame f₂ (ldHolds_of_frame f₁ c163 (by omega)
      (by omega)) (by omega) (by omega)))
    (r3 _ _ (by omega) (by omega) (ldHolds_of_frame f₂ (ldHolds_of_frame f₁ c167 (by omega)
      (by omega)) (by omega) (by omega)))) ?_
  rintro k₄ m₄ ⟨t169, t167, t163, f₄, k₄le⟩
  have dense := sc_round good
    (by obtain ⟨t, ht, e⟩ := inside; exact ⟨t, ht, by unfold scOut; simp [e]⟩)
    (fun t ht o ↦ sc_lo_in o) (fun t ht o ↦ sc_lo_out o (dl t ht) (dl' t ht))
  have e167 : Dz + (i0 + (M - j)) * n = Dz + (i0 + d) * n + n := by rw [nd]; ring
  refine ⟨⟨by omega, t163, by rw [e167]; exact t167,
    ⟨scNext n (scLo n dR pc p i0) d lab, ?_, by rw [nd]; exact dense.good,
      fun _ ↦ ⟨_, t169, by rw [nd]; exact dense⟩⟩, ?_⟩, ?_⟩
  · intro t ht
    obtain ⟨r, hr, e⟩ := sc_ord_surj hord.1 ht
    have h3 : Holds m₃ (W + ord.getD r 0)
        (tbDense (fun r ↦ scKey n (scLo n dR pc p i0) d lab (ord.getD r 0)) n r) := ranks r hr
    rw [sc_dense_eq hord.1, e] at h3
    exact ldHolds_of_frame f₄ h3 (by omega) (by omega)
  · refine frame.trans ((((f₁.mono fun x hx ↦ ?_).trans (f₂.mono fun x hx ↦ ?_)).trans
      (f₃.mono fun x hx ↦ ?_)).trans (f₄.mono fun x hx ↦ ?_)) <;> unfold scRoundW <;> omega
  · have e : 229 * (n + 1) * (3 * ℓ + 3) = 687 * ((n + 1) * (ℓ + 1)) := by ring
    have : n + 1 ≤ (n + 1) * (ℓ + 1) := Nat.le_mul_of_pos_right _ (by omega)
    omega

public theorem scRounds_spec {n W Dz Pz p i0 M ℓ : ℕ} {dR : ℕ → ℕ → ℕ} {pc : ℕ → ℕ}
    {m0 : Mem w} (pre : ScPre n W Dz Pz p i0 M ℓ dR pc m0) (c163 : Holds m0 163 M)
    (c167 : Holds m0 167 (Dz + i0 * n)) (zeros : ∀ t < n, Holds m0 (W + t) 0) :
    MemSpec (whileCell 163 scRound) m0 fun k m' ↦
      ScRoundInv n W Dz i0 M dR pc p m0 0 m' ∧
      k ≤ (1000 * ((n + 1) * (ℓ + 1)) + 4) * M + 3 := by
  have fits := pre.fits
  have hM := pre.hM
  have Pb := pre.Pb
  have layP := pre.layP
  refine MemSpec.countdown_const (c := 1000 * ((n + 1) * (ℓ + 1)))
    (ScRoundInv n W Dz i0 M dR pc p m0) (by omega)
    (fun i m' h ↦ ⟨by have := h.1; omega, h.2.1⟩) (fun j m' h ↦ scRoundStep pre j m' h)
    ⟨le_rfl, c163, by rw [Nat.sub_self, Nat.add_zero]; exact c167,
      ⟨fun _ ↦ 0, zeros, by rw [Nat.sub_self]; exact sc_init pre.hn,
        fun h ↦ absurd h (lt_irrefl M)⟩, FrameOn.refl _ _⟩

public theorem scFinal_spec {n W Dz Pz p i0 M ℓ : ℕ} {dR : ℕ → ℕ → ℕ} {pc : ℕ → ℕ}
    {m0 m : Mem w} (pre : ScPre n W Dz Pz p i0 M ℓ dR pc m0)
    (frame : FrameOn (scRoundW n W) m0 m) {lab : ℕ → ℕ} {top : ℕ}
    (labs : ∀ t < n, Holds m (W + t) (lab t))
    (dense : ScDense n (scOut pc p) (scLo n dR pc p i0) M lab top) :
    MemSpec scFinal m fun k m' ↦
      (∀ c, 1 ≤ c → c ≤ top → ∃ v < n, Holds m' (W + 8 * n + 8 + c) v ∧ lab v = c ∧
        ∀ t < n, lab t = c → dR i0 t ≤ dR i0 v) ∧
      FrameOn (fun x ↦ x = 131 ∨ (136 ≤ x ∧ x < 160) ∨
        (W + 2 * n + 2 ≤ x ∧ x < W + 9 * (n + 1))) m m' ∧
      k ≤ 229 * (n + 1) * (3 * ℓ + 3) + 64 * n + 20 := by
  obtain ⟨hn, ⟨hM1, hMn⟩, lay, layP, Pb, Db, fits, hl, digits, pLe, dLt, pcLe, inside, cN, c128,
    c129, c130, c131, c132, c133, c134, c135, c144, c160, c164, c165, c166, c168, c170, dData,
    pData⟩ := pre
  have hN : dir74N = 193 := rfl
  have mulB : i0 * n + n ≤ (i0 + M) * n := by
    have := Nat.mul_le_mul_right n (show i0 + 1 ≤ i0 + M by omega)
    rw [Nat.add_mul, one_mul] at this
    omega
  have rd : ∀ a v, a < 2 ^ w → ¬ scRoundW n W a → Holds m0 a v → Holds m a v :=
    fun a v fa na h0 ↦ ldHolds_of_frame frame h0 fa na
  have dl : ∀ t < n, dR i0 t < n := fun t ht ↦ dLt i0 (by omega) t ht
  have labLt : ∀ t < n, lab t < n := dense.good.lt
  unfold scFinal
  mstep copyWordCell_spec (rd _ _ (by omega) (by unfold scRoundW; omega) c166)
  refine MemSpec.bind (scSort_spec (n := n) (W := W) (A := W) (B := Dz + i0 * n) (ℓ := ℓ)
    (s := 2 * n) (hi := lab) (lo := dR i0) (by omega) (by omega) (by omega) (by omega) fits
    digits (fun i hi ↦ sc_keys_fit hl (labLt i hi) (by have := dl i hi; omega) hi)
    (by vr_read (rd _ _ (by omega) (by unfold scRoundW; omega) c128))
    (by vr_read (rd _ _ (by omega) (by unfold scRoundW; omega) c129))
    (by vr_read (rd _ _ (by omega) (by unfold scRoundW; omega) c130))
    (by vr_read)
    (by vr_read (rd _ _ (by omega) (by unfold scRoundW; omega) c132))
    (by vr_read (rd _ _ (by omega) (by unfold scRoundW; omega) c133))
    (by vr_read (rd _ _ (by omega) (by unfold scRoundW; omega) c134))
    (by vr_read (rd _ _ (by omega) (by unfold scRoundW; omega) c135))
    (fun i hi ↦ by vr_read (labs i hi))
    (fun i hi ↦ by
      vr_read (rd _ _ (by omega) (by unfold scRoundW; omega) (dData i0 (by omega) i hi)))) ?_
  rintro k₂ m₂ ⟨ord, hord, outs, f₂, k₂le⟩
  have R : ∀ a v, a < 2 ^ w → a ≠ 131 →
      ¬ ((136 ≤ a ∧ a < 142) ∨ (W + 2 * n + 2 ≤ a ∧ a < W + 8 * n + 8)) →
      Holds m a v → Holds m₂ a v := fun a v fa n1 n2 h0 ↦
    ldHolds_of_frame f₂ (by vr_read h0) fa n2
  refine MemSpec.mono (scLast_spec (n := n) (LAB := W) (out := W + 4 * n + 8)
    (R0 := W + 8 * n + 8) (ov := fun r ↦ ord.getD r 0) (lb := lab)
    ⟨by omega, by omega, by omega, by omega, fun r hr ↦ ord_getD_lt hord.1 hr, labLt,
      R _ _ (by omega) (by omega) (by omega) (rd _ _ (by omega) (by unfold scRoundW; omega) cN),
      R _ _ (by omega) (by omega) (by omega) (rd _ _ (by omega) (by unfold scRoundW; omega) c144),
      R _ _ (by omega) (by omega) (by omega) (rd _ _ (by omega) (by unfold scRoundW; omega) c164),
      R _ _ (by omega) (by omega) (by omega) (rd _ _ (by omega) (by unfold scRoundW; omega) c170),
      fun r hr ↦ (outs r hr).1,
      fun t ht ↦ R _ _ (by omega) (by omega) (by omega) (labs t ht)⟩) ?_
  rintro k₃ m₃ ⟨sel, f₃, k₃le⟩
  refine ⟨?_, ?_, by omega⟩
  · intro c c1 c2
    obtain ⟨t, ht, -, e⟩ := dense.dense c c1 c2
    obtain ⟨r, hr, lr, lastr, dom⟩ := sc_select hord ⟨t, ht, e⟩
    have h3 : Holds m₃ (W + 8 * n + 8 + lab (ord.getD r 0)) (ord.getD r 0) := sel r hr lastr
    rw [lr] at h3
    exact ⟨ord.getD r 0, ord_getD_lt hord.1 hr, h3, lr, dom⟩
  · have f₁ : FrameOn (fun x ↦ x = 131 ∨ (136 ≤ x ∧ x < 160) ∨
        (W + 2 * n + 2 ≤ x ∧ x < W + 9 * (n + 1))) m
        (cellUpdate m 131 (.word (BitVec.ofNat w (Dz + i0 * n)))) :=
      FrameOn.update (FrameOn.refl _ _) (by omega) (by omega)
    exact (f₁.trans (f₂.mono fun x hx ↦ by omega)).trans (f₃.mono fun x hx ↦ by omega)

end Rounds

section Program

variable {w : ℕ}

@[expose] public def scSetupA : Stmt :=
  .seq (addConstCell 175 dir74N 1)
  (.seq (bumpCell 168 227 175 1)
  (.seq (addConstCell 168 168 16)
  (.seq (bumpCell 155 227 175 13)
  (.seq (addConstCell 155 155 16)
  (.seq (order74OpCells .add 155 155 160)
  (.seq (derefWordCell 155 0 162)
  (.seq (bumpCell 155 227 175 14)
  (.seq (addConstCell 155 155 16)
  (.seq (order74OpCells .add 155 155 160)
  (.seq (derefWordCell 155 0 163)
  (.seq (bumpCell 166 227 175 44)
  (.seq (addConstCell 166 166 16)
  (.seq (order74OpCells .mul 174 162 dir74N)
  (.seq (order74OpCells .add 166 166 174) (copyWordCell 166 167)))))))))))))))

@[expose] public def scSetupB : Stmt :=
  .seq (copyWordCell 161 164)
  (.seq (bumpCell 165 161 175 1)
  (.seq (bumpCell 170 161 175 8)
  (.seq (copyWordCell dir74N 128)
  (.seq (order74OpCells .add 129 dir74N dir74N)
  (.seq (copyWordCell 161 130)
  (.seq (copyWordCell 165 131)
  (.seq (storeConstCell 0 132)
  (.seq (bumpCell 132 132 dir74Clog 3)
  (.seq (addConstCell 132 132 2)
  (.seq (bumpCell 133 161 175 2)
  (.seq (addConstCell 133 133 1)
  (.seq (bumpCell 134 161 175 3)
  (.seq (addConstCell 134 134 3)
  (.seq (bumpCell 135 161 175 4)
  (.seq (addConstCell 135 135 4) (copyWordCell 135 144))))))))))))))))

@[expose] public def scProgram : Stmt :=
  .seq (.seq scClearSetup (whileCell 142 scClearBody))
  (.seq scSetupA (.seq scSetupB (.seq (whileCell 163 scRound) scFinal)))

public theorem scSetupA_spec {n S p i0 M : ℕ} {m : Mem w} (lay : 256 ≤ S) (hp : p ≤ n)
    (fits : S + 45 * (n + 1) + 16 + n * n < 2 ^ w)
    (cN : Holds m dir74N n) (cS : Holds m 227 S) (c160 : Holds m 160 p)
    (rs : Holds m (S + 13 * (n + 1) + 16 + p) i0)
    (rc : Holds m (S + 14 * (n + 1) + 16 + p) M) :
    MemSpec scSetupA m fun k m' ↦
      Holds m' 175 (n + 1) ∧ Holds m' 168 (S + 1 * (n + 1) + 16) ∧ Holds m' 162 i0 ∧
      Holds m' 163 M ∧ Holds m' 166 (S + 44 * (n + 1) + 16 + i0 * n) ∧
      Holds m' 167 (S + 44 * (n + 1) + 16 + i0 * n) ∧
      FrameOn (fun a ↦ a = 155 ∨ a = 162 ∨ a = 163 ∨ (166 ≤ a ∧ a ≤ 168) ∨ a = 174 ∨
        a = 175) m m' ∧ k ≤ 200 := by
  have hN : dir74N = 193 := rfl
  unfold scSetupA
  mstep addConstCell_spec (a := n) cN
  mstep bumpCell_spec (a := S) (b := n + 1) (by vr_read cS) (by cell_read)
  mstep addConstCell_spec (a := S + 1 * (n + 1)) (by cell_read)
  mstep bumpCell_spec (a := S) (b := n + 1) (by vr_read cS) (by cell_read)
  mstep addConstCell_spec (a := S + 13 * (n + 1)) (by cell_read)
  mstep order74AddCells_spec (a := S + 13 * (n + 1) + 16) (b := p) (by cell_read)
    (by vr_read c160)
  mstep derefWordCell_spec (off := 0) (p := S + 13 * (n + 1) + 16 + p) (by cell_read)
    (by vr_read rs)
  mstep bumpCell_spec (a := S) (b := n + 1) (by vr_read cS) (by cell_read)
  mstep addConstCell_spec (a := S + 14 * (n + 1)) (by cell_read)
  mstep order74AddCells_spec (a := S + 14 * (n + 1) + 16) (b := p) (by cell_read)
    (by vr_read c160)
  mstep derefWordCell_spec (off := 0) (p := S + 14 * (n + 1) + 16 + p) (by cell_read)
    (by vr_read rc)
  mstep bumpCell_spec (a := S) (b := n + 1) (by vr_read cS) (by cell_read)
  mstep addConstCell_spec (a := S + 44 * (n + 1)) (by cell_read)
  mstep order74MulCells_spec (a := i0) (b := n) (by cell_read) (by vr_read cN)
  mstep order74AddCells_spec (a := S + 44 * (n + 1) + 16) (b := i0 * n) (by cell_read)
    (by cell_read)
  mlast copyWordCell_spec (by cell_read)
  refine ⟨by vr_read, by vr_read, by vr_read, by vr_read, by vr_read, by vr_read, by vr_frame,
    by omega⟩

public theorem scSetupB_spec {n W ℓ : ℕ} {m : Mem w} (lay : 256 ≤ W)
    (fits : W + 9 * (n + 1) < 2 ^ w) (cN : Holds m dir74N n) (cL : Holds m dir74Clog ℓ)
    (c161 : Holds m 161 W) (c175 : Holds m 175 (n + 1)) :
    MemSpec scSetupB m fun k m' ↦
      Holds m' 164 W ∧ Holds m' 165 (W + n + 1) ∧ Holds m' 170 (W + 8 * n + 8) ∧
      Holds m' 128 n ∧ Holds m' 129 (2 * n) ∧ Holds m' 130 W ∧ Holds m' 131 (W + n + 1) ∧
      Holds m' 132 (3 * ℓ + 2) ∧ Holds m' 133 (W + 2 * n + 3) ∧
      Holds m' 134 (W + 3 * n + 6) ∧ Holds m' 135 (W + 4 * n + 8) ∧
      Holds m' 144 (W + 4 * n + 8) ∧
      FrameOn (fun a ↦ (128 ≤ a ∧ a < 136) ∨ a = 144 ∨ a = 164 ∨ a = 165 ∨ a = 170) m m' ∧
      k ≤ 200 := by
  have hN : dir74N = 193 := rfl
  have hL : dir74Clog = 194 := rfl
  unfold scSetupB
  mstep copyWordCell_spec c161
  mstep bumpCell_spec (a := W) (b := n + 1) (by vr_read c161) (by vr_read c175)
  mstep bumpCell_spec (a := W) (b := n + 1) (by vr_read c161) (by vr_read c175)
  mstep copyWordCell_spec (by vr_read cN)
  mstep order74AddCells_spec (a := n) (b := n) (by vr_read cN) (by vr_read cN)
  mstep copyWordCell_spec (by vr_read c161)
  mstep copyWordCell_spec (by cell_read)
  mstep storeConstCell_spec
  mstep bumpCell_spec (a := 0) (b := ℓ) (by cell_read) (by vr_read cL)
  mstep addConstCell_spec (a := 0 + 3 * ℓ) (by cell_read)
  mstep bumpCell_spec (a := W) (b := n + 1) (by vr_read c161) (by vr_read c175)
  mstep addConstCell_spec (a := W + 2 * (n + 1)) (by cell_read)
  mstep bumpCell_spec (a := W) (b := n + 1) (by vr_read c161) (by vr_read c175)
  mstep addConstCell_spec (a := W + 3 * (n + 1)) (by cell_read)
  mstep bumpCell_spec (a := W) (b := n + 1) (by vr_read c161) (by vr_read c175)
  mstep addConstCell_spec (a := W + 4 * (n + 1)) (by cell_read)
  mlast copyWordCell_spec (by cell_read)
  refine ⟨by vr_val, by vr_val, by vr_val, by vr_val, by vr_val, by vr_val, by vr_val, by vr_val,
    by vr_val, by vr_val, by vr_val, by vr_val, by vr_frame, by omega⟩

public theorem scProgram_run {n W S p i0 M ℓ : ℕ} {dR : ℕ → ℕ → ℕ} {pc : ℕ → ℕ} {m : Mem w}
    (hn : 0 < n) (hM : 1 ≤ M) (hiM : i0 + M ≤ n) (lay : 256 ≤ S)
    (layW : S + 45 * (n + 1) + 16 + n * n ≤ W) (fits : W + 9 * (n + 1) < 2 ^ w)
    (hl : n + 2 ≤ 2 ^ ℓ) (digits : 3 * ℓ + 2 ≤ w) (hp : p ≤ n)
    (dLt : ∀ i < i0 + M, ∀ t < n, dR i t < n) (pcLe : ∀ t < n, pc t ≤ n)
    (inside : ∃ t < n, pc t = p)
    (cN : Holds m dir74N n) (cL : Holds m dir74Clog ℓ) (cS : Holds m 227 S)
    (c160 : Holds m 160 p) (c161 : Holds m 161 W)
    (rs : Holds m (S + 13 * (n + 1) + 16 + p) i0) (rc : Holds m (S + 14 * (n + 1) + 16 + p) M)
    (dData : ∀ i < i0 + M, ∀ t < n, Holds m (S + 44 * (n + 1) + 16 + i * n + t) (dR i t))
    (pData : ∀ t < n, Holds m (S + 1 * (n + 1) + 16 + t) (pc t)) :
    MemSpec scProgram m fun k m' ↦
      ∃ lab : ℕ → ℕ, ∃ top : ℕ, ScDense n (scOut pc p) (scLo n dR pc p i0) M lab top ∧
        Holds m' 169 top ∧
        (∀ c, 1 ≤ c → c ≤ top → ∃ v < n, Holds m' (W + 8 * n + 8 + c) v ∧ lab v = c ∧
          ∀ t < n, lab t = c → dR i0 t ≤ dR i0 v) ∧
        FrameOn (fun x ↦ (128 ≤ x ∧ x < 176) ∨ (W ≤ x ∧ x < W + 9 * (n + 1))) m m' ∧
        k ≤ 2000 * (M * ((n + 1) * (ℓ + 1))) + 2000 := by
  have hN : dir74N = 193 := rfl
  have hL : dir74Clog = 194 := rfl
  have nn : (i0 + M) * n ≤ n * n := Nat.mul_le_mul_right _ hiM
  unfold scProgram
  refine MemSpec.bind (scClear_spec (n := n) (W := W) (by omega) (by omega) cN c161) ?_
  rintro k₁ m₁ ⟨zeros, f₁, k₁le⟩
  have r1 : ∀ a v, a < 2 ^ w → ¬ (a = 142 ∨ a = 143 ∨ a = 155 ∨ a = 156 ∨
      (W ≤ a ∧ a < W + n)) → Holds m a v → Holds m₁ a v :=
    fun a v fa na h0 ↦ ldHolds_of_frame f₁ h0 fa na
  refine MemSpec.bind (scSetupA_spec (n := n) (S := S) (p := p) (i0 := i0) (M := M) lay hp
    (by omega) (r1 _ _ (by omega) (by omega) cN) (r1 _ _ (by omega) (by omega) cS)
    (r1 _ _ (by omega) (by omega) c160) (r1 _ _ (by omega) (by omega) rs)
    (r1 _ _ (by omega) (by omega) rc)) ?_
  rintro k₂ m₂ ⟨a175, a168, a162, a163, a166, a167, f₂, k₂le⟩
  have r2 : ∀ a v, a < 2 ^ w → ¬ (a = 155 ∨ a = 162 ∨ a = 163 ∨ (166 ≤ a ∧ a ≤ 168) ∨
      a = 174 ∨ a = 175) → Holds m₁ a v → Holds m₂ a v :=
    fun a v fa na h0 ↦ ldHolds_of_frame f₂ h0 fa na
  refine MemSpec.bind (scSetupB_spec (n := n) (W := W) (ℓ := ℓ) (by omega) fits
    (r2 _ _ (by omega) (by omega) (r1 _ _ (by omega) (by omega) cN))
    (r2 _ _ (by omega) (by omega) (r1 _ _ (by omega) (by omega) cL))
    (r2 _ _ (by omega) (by omega) (r1 _ _ (by omega) (by omega) c161)) a175) ?_
  rintro k₃ m₃ ⟨b164, b165, b170, b128, b129, b130, b131, b132, b133, b134, b135, b144, f₃,
    k₃le⟩
  have r3 : ∀ a v, a < 2 ^ w → ¬ ((128 ≤ a ∧ a < 136) ∨ a = 144 ∨ a = 164 ∨ a = 165 ∨
      a = 170) → Holds m₂ a v → Holds m₃ a v :=
    fun a v fa na h0 ↦ ldHolds_of_frame f₃ h0 fa na
  have R : ∀ a v, a < 2 ^ w → 256 ≤ a → a < W → Holds m a v → Holds m₃ a v :=
    fun a v fa h1 h2 h0 ↦ r3 a v fa (by omega) (r2 a v fa (by omega) (r1 a v fa (by omega) h0))
  have pre : ScPre n W (S + 44 * (n + 1) + 16) (S + 1 * (n + 1) + 16) p i0 M ℓ dR pc m₃ :=
    ⟨hn, ⟨hM, by omega⟩, by omega, by omega, by omega, by omega, fits, hl, digits, hp, dLt,
      pcLe, inside, r3 _ _ (by omega) (by omega) (r2 _ _ (by omega) (by omega)
        (r1 _ _ (by omega) (by omega) cN)),
      b128, b129, b130, b131, b132, b133, b134, b135, b144,
      r3 _ _ (by omega) (by omega) (r2 _ _ (by omega) (by omega)
        (r1 _ _ (by omega) (by omega) c160)),
      b164, b165, r3 _ _ (by omega) (by omega) a166, r3 _ _ (by omega) (by omega) a168, b170,
      fun i hi t ht ↦ by
        have h1 := Nat.mul_le_mul_right n (show i + 1 ≤ i0 + M by omega)
        rw [Nat.add_mul, one_mul] at h1
        exact R _ _ (by omega) (by omega) (by omega) (dData i hi t ht),
      fun t ht ↦ R _ _ (by omega) (by omega) (by omega) (pData t ht)⟩
  refine MemSpec.bind (scRounds_spec pre (r3 _ _ (by omega) (by omega) a163)
    (r3 _ _ (by omega) (by omega) a167)
    (fun t ht ↦ r3 _ _ (by omega) (by omega) (r2 _ _ (by omega) (by omega) (zeros t ht)))) ?_
  rintro k₄ m₄ ⟨⟨-, -, -, ⟨lab, labs, -, hdense⟩, frame⟩, k₄le⟩
  obtain ⟨top, c169, dense⟩ := hdense (by omega)
  rw [Nat.sub_zero] at dense
  refine MemSpec.mono (scFinal_spec pre frame labs dense) ?_
  rintro k₅ m₅ ⟨sel, f₅, k₅le⟩
  refine ⟨lab, top, dense, ldHolds_of_frame f₅ c169 (by omega) (by omega), sel, ?_, ?_⟩
  · refine (((f₁.mono fun x hx ↦ ?_).trans (f₂.mono fun x hx ↦ ?_)).trans
      (f₃.mono fun x hx ↦ ?_)).trans ((frame.mono fun x hx ↦ ?_).trans (f₅.mono fun x hx ↦ ?_))
    all_goals first | omega | (unfold scRoundW at hx; omega)
  · have e1 : (1000 * ((n + 1) * (ℓ + 1)) + 4) * M =
        1000 * (M * ((n + 1) * (ℓ + 1))) + 4 * M := by ring
    have e2 : 229 * (n + 1) * (3 * ℓ + 3) = 687 * ((n + 1) * (ℓ + 1)) := by ring
    have hX : n + 1 ≤ (n + 1) * (ℓ + 1) := Nat.le_mul_of_pos_right _ (by omega)
    have hY : (n + 1) * (ℓ + 1) ≤ M * ((n + 1) * (ℓ + 1)) := Nat.le_mul_of_pos_left _ hM
    omega

end Program

section Link

@[expose] public noncomputable def scD {n : ℕ} (G : SimpleGraph (Fin n)) (L : StaticData74 n)
    (i t : ℕ) : ℕ :=
  if h : i < L.B ∧ t < n then G.dist (L.bdAt ⟨i, h.1⟩) ⟨t, h.2⟩ else 0

@[expose] public def scPc {n : ℕ} (L : StaticData74 n) (t : ℕ) : ℕ :=
  if h : t < n then (L.pieceOf ⟨t, h⟩ : ℕ) else 0

public theorem sc_D_fin {n : ℕ} {G : SimpleGraph (Fin n)} {L : StaticData74 n} (i : Fin L.B)
    (t : Fin n) : scD G L i t = G.dist (L.bdAt i) t := by
  simp [scD, i.isLt, t.isLt]

public theorem sc_out_zero_iff {n : ℕ} {L : StaticData74 n} {p : Fin L.count} (x : Fin n) :
    scOut (scPc L) p x = 0 ↔ L.pieceOf x = p := by
  by_cases e : L.pieceOf x = p
  · simp [scOut, scPc, x.isLt, e]
  · have e' : (L.pieceOf x : ℕ) ≠ p := fun h ↦ e (Fin.ext h)
    simp [scOut, scPc, x.isLt, e', e]

public theorem sc_bd_le {n : ℕ} (L : StaticData74 n) (p : Fin L.count) :
    L.pieceBdStart p + L.pieceBdCount p ≤ L.B := by
  unfold StaticData74.pieceBdStart StaticData74.pieceBdCount
  rw [← Finset.card_union_of_disjoint
    (Finset.disjoint_filter.mpr fun j _ h1 h2 ↦ (ne_of_lt h1) h2)]
  exact (Finset.card_le_univ _).trans (by simp)

public theorem sc_lo_eq_iff {n Δ : ℕ} {G : SimpleGraph (Fin n)} {L : StaticData74 n}
    (hc : G.Connected) (hclose : ∀ s, G.dist (L.rep (L.pieceOf s)) s ≤ Δ) {p : Fin L.count}
    {i0 i : Fin L.B} (hi0 : i0 ∈ L.pieceBd p) (hi : i ∈ L.pieceBd p) {j : ℕ}
    (hij : (i : ℕ) = i0 + j) {t t' : Fin n} (ht : L.pieceOf t ≠ p) (ht' : L.pieceOf t' ≠ p) :
    scLo n (scD G L) (scPc L) p i0 j t = scLo n (scD G L) (scPc L) p i0 j t' ↔
      L.classKey G Δ i0 i t = L.classKey G Δ i0 i t' := by
  have o : ∀ x : Fin n, L.pieceOf x ≠ p → scOut (scPc L) p x = 1 := by
    intro x hx
    have := (sc_out_zero_iff (L := L) (p := p) x).not.mpr hx
    unfold scOut at this ⊢
    split_ifs at this ⊢ <;> omega
  have dI : ∀ x : Fin n, scD G L (i0 + j) x = G.dist (L.bdAt i) x := by
    intro x
    rw [← hij]
    exact sc_D_fin i x
  unfold scLo
  rw [o t ht, o t' ht', dI, dI, sc_D_fin, sc_D_fin, Nat.mul_one, Nat.mul_one]
  have a := L.classKey_add hc hclose hi0 hi t
  have a' := L.classKey_add hc hclose hi0 hi t'
  have b := StaticData74.dist_lt_of_connected hc (L.bdAt i0) t
  have b' := StaticData74.dist_lt_of_connected hc (L.bdAt i0) t'
  unfold StaticData74.classKey at a a' ⊢
  omega

public theorem sc_keys_iff {n Δ : ℕ} {G : SimpleGraph (Fin n)} {L : StaticData74 n}
    (hc : G.Connected) (hclose : ∀ s, G.dist (L.rep (L.pieceOf s)) s ≤ Δ)
    (hs : Monotone (L.pieceOf ∘ L.bdAt)) {p : Fin L.count} {i0 : Fin L.B}
    (hi0 : (i0 : ℕ) = L.pieceBdStart p) (hi0m : i0 ∈ L.pieceBd p) {t t' : Fin n}
    (ht : L.pieceOf t ≠ p) (ht' : L.pieceOf t' ≠ p) :
    (∀ j < L.pieceBdCount p,
      scLo n (scD G L) (scPc L) p i0 j t = scLo n (scD G L) (scPc L) p i0 j t') ↔
      ∀ i ∈ L.pieceBd p, L.classKey G Δ i0 i t = L.classKey G Δ i0 i t' := by
  constructor
  · intro h i hi
    obtain ⟨h1, h2⟩ := (L.mem_pieceBd_iff hs).mp hi
    exact (sc_lo_eq_iff hc hclose hi0m hi (j := i - i0) (by omega) ht ht').mp
      (h _ (by omega))
  · intro h j hj
    have hb : (i0 : ℕ) + j < L.B := by have := sc_bd_le L p; omega
    have hi : (⟨i0 + j, hb⟩ : Fin L.B) ∈ L.pieceBd p :=
      (L.mem_pieceBd_iff hs).mpr (by constructor <;> simp <;> omega)
    exact (sc_lo_eq_iff hc hclose hi0m hi (j := j) rfl ht ht').mpr (h _ hi)

public theorem scProgram_spec {n : ℕ} {ctx : Section74Context n} {L : StaticData74 n}
    {m : Mem (wordWidth 96 n)} (h : Static74 m ctx L) (p : Fin L.count) (i0 : Fin L.B)
    (hi0 : (i0 : ℕ) = L.pieceBdStart p) {W : ℕ} (hW : segBase n 27 ≤ W)
    (hW' : W + 9 * (n + 1) ≤ segBase n 28) (c160 : Holds m 160 p) (c161 : Holds m 161 W) :
    MemSpec scProgram m fun k m' ↦
      ∃ top : ℕ, ∃ rep : Fin top → Fin n,
        Holds m' 169 top ∧ (∀ c : Fin top, Holds m' (W + 8 * n + 9 + c) (rep c)) ∧
        L.RepCover ctx.graph ctx.Δ p i0 (univ.image rep) ∧
        (∀ c c' : Fin top, (∀ i ∈ L.pieceBd p, L.classKey ctx.graph ctx.Δ i0 i (rep c) =
          L.classKey ctx.graph ctx.Δ i0 i (rep c')) → c = c') ∧
        top ≤ L.classCount ctx.graph ctx.Δ p i0 ∧
        FrameOn (fun x ↦ (128 ≤ x ∧ x < 176) ∨ (W ≤ x ∧ x < W + 9 * (n + 1))) m m' ∧
        k ≤ 2000 * (L.pieceBdCount p * ((n + 1) * (Nat.clog 2 (n + 2) + 1))) + 2000 := by
  obtain ⟨hc, -, hclose⟩ := h.small_hyps
  have v := h.valid
  obtain ⟨cN, cL, -, -, cR⟩ := h.dirs.dir
  have cS : Holds m 227 (regionBase n .staticData) := cR .staticData
  obtain ⟨cntN, BN, -⟩ := h.sizes
  have hM : 1 ≤ L.pieceBdCount p := by
    rw [L.pieceBdCount_eq]
    exact Finset.card_pos.mpr (L.pieceBd_nonempty v.rep_bd v.rep_mem p)
  have hiB := sc_bd_le L p
  have hi0m : i0 ∈ L.pieceBd p := (L.mem_pieceBd_iff v.bd_sorted).mpr ⟨by omega, by omega⟩
  have hn : 0 < n := by have := i0.isLt; omega
  have hp : (p : ℕ) ≤ n := by have := p.isLt; omega
  obtain ⟨bI, bT, bS, bB, -⟩ := static74_bases n
  have fit := segments_fit n
  have s27 : segBase n 27 = 27 * seg n := rfl
  have s28 : segBase n 28 = 28 * seg n := rfl
  have cells := static74Cells_le_seg n
  have ceq := static74Cells_eq n
  have e2 : n ^ 2 = n * n := sq n
  have nn1 : 1 ≤ n * n := Nat.mul_pos hn hn
  have segpos : 0 < seg n := by unfold seg; positivity
  have hl : n + 2 ≤ 2 ^ Nat.clog 2 (n + 2) := Nat.le_pow_clog (by norm_num) _
  have lpos : 0 < Nat.clog 2 (n + 2) := Nat.clog_pos (by norm_num) (by omega)
  have digits : 3 * Nat.clog 2 (n + 2) + 2 ≤ wordWidth 96 n := dict74_digits n
  refine MemSpec.mono (scProgram_run (w := wordWidth 96 n) (n := n) (W := W)
    (S := regionBase n .staticData) (p := p) (i0 := i0) (M := L.pieceBdCount p)
    (ℓ := Nat.clog 2 (n + 2)) (dR := scD ctx.graph L) (pc := scPc L) hn hM (by omega)
    (by omega) (by omega) (by omega) hl digits hp ?_ ?_ ?_ cN cL cS c160 c161 ?_ ?_ ?_ ?_) ?_
  · intro i hi t ht
    unfold scD
    split
    · exact StaticData74.dist_lt_of_connected hc _ _
    · exact hn
  · intro t ht
    unfold scPc
    simp only [ht, ↓reduceDIte]
    have := (L.pieceOf ⟨t, ht⟩).isLt
    omega
  · refine ⟨L.bdAt i0, (L.bdAt i0).isLt, ?_⟩
    simp [scPc, (L.bdAt i0).isLt, (L.mem_pieceBd).mp hi0m]
  · have e : regionBase n .staticData + 13 * (n + 1) + 16 + (p : ℕ) =
        regionBase n .staticData + stVec n 13 + p := by unfold stVec; ring
    rw [e, hi0]
    exact h.pBdStart p
  · have e : regionBase n .staticData + 14 * (n + 1) + 16 + (p : ℕ) =
        regionBase n .staticData + stVec n 14 + p := by unfold stVec; ring
    rw [e]
    exact h.pBdCount p
  · intro i hi t ht
    have hb : i < L.B := by omega
    have e : regionBase n .staticData + 44 * (n + 1) + 16 + i * n + t =
        regionBase n .staticData + stD n + i * n + t := by unfold stD; ring
    rw [e]
    unfold scD
    simp only [hb, ht, and_self, ↓reduceDIte]
    exact h.dist ⟨i, hb⟩ ⟨t, ht⟩
  · intro t ht
    have e : regionBase n .staticData + 1 * (n + 1) + 16 + t =
        regionBase n .staticData + stVec n 1 + t := by unfold stVec; ring
    rw [e]
    unfold scPc
    simp only [ht, ↓reduceDIte]
    exact h.pieceOf ⟨t, ht⟩
  rintro k m' ⟨lab, top, dense, c169, sel, frame, cost⟩
  have outNe : ∀ x : Fin n, scOut (scPc L) p x ≠ 0 ↔ L.pieceOf x ≠ p :=
    fun x ↦ (sc_out_zero_iff x).not
  have hrep : ∀ c : Fin top, ∃ v : Fin n, Holds m' (W + 8 * n + 9 + c) v ∧ lab v = c + 1 ∧
      ∀ t < n, lab t = c + 1 → scD ctx.graph L i0 t ≤ scD ctx.graph L i0 v := by
    intro c
    have := c.isLt
    obtain ⟨v, hv, hold, lv, dom⟩ := sel (c + 1) (by omega) (by omega)
    refine ⟨⟨v, hv⟩, ?_, lv, dom⟩
    rw [show W + 8 * n + 9 + (c : ℕ) = W + 8 * n + 8 + (c + 1) by omega]
    exact hold
  choose rep hrep using hrep
  have keys : ∀ x y : Fin n, L.pieceOf x ≠ p → L.pieceOf y ≠ p →
      (lab x = lab y ↔ ∀ i ∈ L.pieceBd p,
        L.classKey ctx.graph ctx.Δ i0 i x = L.classKey ctx.graph ctx.Δ i0 i y) :=
    fun x y hx hy ↦
      (dense.good.outIff x y x.isLt y.isLt ((outNe x).mpr hx) ((outNe y).mpr hy)).trans
        (sc_keys_iff hc hclose v.bd_sorted hi0 hi0m hx hy)
  have repOut : ∀ c, L.pieceOf (rep c) ≠ p := by
    intro c e
    have z := dense.inZero (rep c) (rep c).isLt ((sc_out_zero_iff (rep c)).mpr e)
    have := (hrep c).2.1
    omega
  have distinct : ∀ c c' : Fin top, (∀ i ∈ L.pieceBd p,
      L.classKey ctx.graph ctx.Δ i0 i (rep c) = L.classKey ctx.graph ctx.Δ i0 i (rep c')) →
      c = c' := by
    intro c c' e
    have := (keys (rep c) (rep c') (repOut c) (repOut c')).mpr e
    rw [(hrep c).2.1, (hrep c').2.1] at this
    exact Fin.ext (by omega)
  have repInj : Function.Injective rep := fun c c' e ↦ distinct c c' fun i _ ↦ by rw [e]
  have cover : L.RepCover ctx.graph ctx.Δ p i0 (univ.image rep) := by
    refine ⟨fun r hr ↦ ?_, fun t ht ↦ ?_⟩
    · obtain ⟨c, -, rfl⟩ := mem_image.mp hr
      exact repOut c
    · obtain ⟨l1, l2⟩ := dense.outRange t t.isLt ((outNe t).mpr ht)
      obtain ⟨c, hcv⟩ : ∃ c : Fin top, (c : ℕ) = lab t - 1 := ⟨⟨lab t - 1, by omega⟩, rfl⟩
      refine ⟨rep c, mem_image_of_mem _ (mem_univ _), ?_, ?_⟩
      · have h2 := (hrep c).2.1
        exact (keys _ t (repOut c) ht).mp (by omega)
      · have := (hrep c).2.2 t t.isLt (by omega)
        rwa [sc_D_fin, sc_D_fin] at this
  have card : (univ.image rep).card = top := by
    rw [card_image_of_injective _ repInj, card_univ, Fintype.card_fin]
  have hcc := L.card_le_classCount (G := ctx.graph) (Δ := ctx.Δ) (p := p) (i0 := i0)
    (R := univ.image rep) (fun r hr ↦ cover.1 r hr) (fun r hr r' hr' e ↦ by
      obtain ⟨c, -, rfl⟩ := mem_image.mp hr
      obtain ⟨c', -, rfl⟩ := mem_image.mp hr'
      rw [distinct c c' e])
  rw [card] at hcc
  exact ⟨top, rep, c169, fun c ↦ (hrep c).1, cover, distinct, hcc, frame, cost⟩

public theorem scProgram_static {n : ℕ} {ctx : Section74Context n} {L : StaticData74 n}
    {m m' : Mem (wordWidth 96 n)} (h : Static74 m ctx L) {W : ℕ} (hW : segBase n 27 ≤ W)
    (frame : FrameOn (fun x ↦ (128 ≤ x ∧ x < 176) ∨ (W ≤ x ∧ x < W + 9 * (n + 1))) m m') :
    Static74 m' ctx L ∧ Same 176 192 m m' := by
  obtain ⟨bI, bT, bS, bB, -⟩ := static74_bases n
  have fit := segments_fit n
  have s27 : segBase n 27 = 27 * seg n := rfl
  have low := low_le_seg n
  refine ⟨h.of_same (by omega) (frame.same fun i h1 h2 ↦ ?_) (frame.same fun i h1 h2 ↦ ?_)
    (frame.same fun i h1 h2 ↦ ?_), frame.same fun i h1 h2 ↦ ?_⟩
  · have : low74Dir = 192 := rfl
    have : cstackBase = 256 := rfl
    omega
  · omega
  · omega
  · omega

end Link

#print axioms sc_init
#print axioms sc_lex_eq
#print axioms sc_round
#print axioms sc_image_ord
#print axioms sc_ord_surj
#print axioms sc_ord_inj
#print axioms sc_dense_eq
#print axioms sc_mono
#print axioms sc_count_eq
#print axioms sc_select
#print axioms sc_keys_fit
#print axioms scClearBody_spec
#print axioms scFillBody_spec
#print axioms scScanTail_spec
#print axioms scLastBody_spec
#print axioms scClearStep
#print axioms scClear_spec
#print axioms scFillStep
#print axioms scFill_spec
#print axioms scScanStep
#print axioms scScan_spec
#print axioms scLastStep
#print axioms scLast_spec
#print axioms scSort_spec
#print axioms sc_key_lt
#print axioms sc_sq_fit
#print axioms sc_fillVal_eq
#print axioms sc_lo_in
#print axioms sc_lo_out
#print axioms sc_lo_lt
#print axioms scRoundTail_spec
#print axioms scRoundStep
#print axioms scRounds_spec
#print axioms scFinal_spec
#print axioms scSetupA_spec
#print axioms scSetupB_spec
#print axioms scProgram_run
#print axioms sc_D_fin
#print axioms sc_out_zero_iff
#print axioms sc_bd_le
#print axioms sc_lo_eq_iff
#print axioms sc_keys_iff
#print axioms scProgram_spec
#print axioms scProgram_static

end BaselineAudit
