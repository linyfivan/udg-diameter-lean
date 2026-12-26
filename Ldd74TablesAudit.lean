module

public import Ldd74CarveAudit
public import Geom74DictAudit

namespace BaselineAudit
open UDG.Ram
open Finset

section TbGeneric

public theorem rankCutIndex_eq_card_lt {S : Finset ℕ} {x : ℕ} (hx : x ∈ S) :
    rankCutIndex S x = (S.filter (· < x)).card := by
  have e : S.filter (· < x) = (range (rankCutIndex S x)).image (rankCutValue S) := by
    ext y
    simp only [mem_filter, mem_image, mem_range]
    constructor
    · rintro ⟨hy, lt⟩
      exact ⟨rankCutIndex S y, (rankCutIndex_lt_iff hy hx).mpr lt, rankCutValue_rankCutIndex hy⟩
    · rintro ⟨j, hj, rfl⟩
      have hjc : j < S.card := lt_trans hj (rankCutIndex_lt_card hx)
      obtain ⟨mem, idx⟩ := rankCutValue_mem_index hjc
      refine ⟨mem, (rankCutIndex_lt_iff mem hx).mp ?_⟩
      rw [idx]
      exact hj
  rw [e, card_image_of_injOn, card_range]
  intro a ha b hb hab
  have ha' : a < S.card := lt_trans (mem_range.mp (mem_coe.mp ha)) (rankCutIndex_lt_card hx)
  have hb' : b < S.card := lt_trans (mem_range.mp (mem_coe.mp hb)) (rankCutIndex_lt_card hx)
  rw [← (rankCutValue_mem_index ha').2, ← (rankCutValue_mem_index hb').2]
  exact congrArg (rankCutIndex S) hab

@[expose] public def tbEq (D : ℕ → ℕ) (t d : ℕ) : ℕ :=
  ∑ r ∈ range t, if D r = d then 1 else 0

@[expose] public def tbLt (D : ℕ → ℕ) (t d : ℕ) : ℕ :=
  ∑ r ∈ range t, if D r < d then 1 else 0

@[expose] public def TbMono (D : ℕ → ℕ) (N : ℕ) : Prop :=
  ∀ r r', r ≤ r' → r' < N → D r ≤ D r'

variable {D : ℕ → ℕ}

public theorem tbEq_succ (t d : ℕ) : tbEq D (t + 1) d = tbEq D t d + if D t = d then 1 else 0 :=
  sum_range_succ _ _

public theorem tbLt_succ (t d : ℕ) : tbLt D (t + 1) d = tbLt D t d + if D t < d then 1 else 0 :=
  sum_range_succ _ _

public theorem tbLt_add_eq {t d : ℕ} (below : ∀ r < t, D r ≤ d) : tbLt D t d + tbEq D t d = t := by
  induction t with
  | zero => simp [tbLt, tbEq]
  | succ t ih =>
    rw [tbLt_succ, tbEq_succ]
    have := ih (fun r hr ↦ below r (by omega))
    have b := below t (by omega)
    split_ifs <;> omega

public theorem tbEq_eq_zero {t d : ℕ} (below : ∀ r < t, D r < d) : tbEq D t d = 0 := by
  unfold tbEq
  apply sum_eq_zero
  intro r hr
  have := below r (mem_range.mp hr)
  rw [ite_eq_right (by omega)]

public theorem tbLt_le (t d : ℕ) : tbLt D t d ≤ t := by
  induction t with
  | zero => simp [tbLt]
  | succ t ih => rw [tbLt_succ]; split_ifs <;> omega

public theorem tbLt_full {t d : ℕ} (all : ∀ r < t, D r < d) : tbLt D t d = t := by
  induction t with
  | zero => simp [tbLt]
  | succ t ih =>
    rw [tbLt_succ, ih (fun r hr ↦ all r (by omega)), ite_eq_left (all t (by omega))]

public theorem tbLt_stable {t d : ℕ} (k : ℕ) (none : ∀ r, t ≤ r → r < t + k → ¬ D r < d) :
    tbLt D (t + k) d = tbLt D t d := by
  induction k with
  | zero => rfl
  | succ k ih =>
    rw [← Nat.add_assoc, tbLt_succ, ih (fun r h1 h2 ↦ none r h1 (by omega)),
      ite_eq_right (none (t + k) (by omega) (by omega)), Nat.add_zero]

public theorem tbLt_mono {t t' d : ℕ} (h : t ≤ t') : tbLt D t d ≤ tbLt D t' d := by
  obtain ⟨k, rfl⟩ := Nat.exists_eq_add_of_le h
  induction k with
  | zero => exact le_rfl
  | succ k ih => rw [← Nat.add_assoc, tbLt_succ]; omega

public theorem tbLt_iff {N t d : ℕ} (mono : TbMono D N) (ht : t < N) :
    t < tbLt D N d ↔ D t < d := by
  constructor
  · intro lt
    by_contra ge
    have none : ∀ r, t ≤ r → r < t + (N - t) → ¬ D r < d := fun r h1 h2 hr ↦
      ge (lt_of_le_of_lt (mono t r h1 (by omega)) hr)
    have := tbLt_stable (D := D) (t := t) (d := d) (N - t) none
    rw [show t + (N - t) = N by omega] at this
    have := tbLt_le (D := D) t d
    omega
  · intro lt
    have all : ∀ r < t + 1, D r < d := fun r hr ↦ lt_of_le_of_lt (mono r t (by omega) ht) lt
    have := tbLt_full all
    have := tbLt_mono (D := D) (d := d) (show t + 1 ≤ N by omega)
    omega

@[expose] public def tbRunLast (D : ℕ → ℕ) (M t : ℕ) : ℕ := if t = 0 then M else D (t - 1)

@[expose] public def tbRunLen (D : ℕ → ℕ) (t : ℕ) : ℕ := if t = 0 then 0 else tbEq D t (D (t - 1))

public theorem tbRun_step {N M t : ℕ} (mono : TbMono D N) (big : ∀ r < N, D r < M) (ht : t < N) :
    tbRunLen D t * (if D t = tbRunLast D M t then 1 else 0) + 1 = tbEq D (t + 1) (D t) ∧
      tbLt D (t + 1) (D t) + tbEq D (t + 1) (D t) = t + 1 := by
  refine ⟨?_, tbLt_add_eq (fun r hr ↦ mono r t (by omega) ht)⟩
  rcases t with _ | s
  · have b := big 0 ht
    have ne : ¬ D 0 = tbRunLast D M 0 := by simp only [tbRunLast, ↓reduceIte]; omega
    rw [ite_eq_right ne, tbEq_succ]
    simp [tbEq]
  · have hl : tbRunLast D M (s + 1) = D s := by simp [tbRunLast]
    have hL : tbRunLen D (s + 1) = tbEq D (s + 1) (D s) := by simp [tbRunLen]
    rw [hl, hL, tbEq_succ (s + 1) (D (s + 1)), ite_eq_left rfl]
    by_cases eq : D (s + 1) = D s
    · rw [ite_eq_left eq, eq]
      omega
    · have lt : D s < D (s + 1) := lt_of_le_of_ne (mono s (s + 1) (by omega) ht) (Ne.symm eq)
      have z : tbEq D (s + 1) (D (s + 1)) = 0 :=
        tbEq_eq_zero fun r hr ↦ lt_of_le_of_lt (mono r s (by omega) (by omega)) lt
      rw [ite_eq_right eq, z, Nat.mul_zero]

public theorem tbRun_old {N t t' : ℕ} (mono : TbMono D N) (ht : t < N) (ht' : t' < t)
    (ne : D t' ≠ D t) :
    tbEq D (t + 1) (D t') = tbEq D t (D t') ∧ tbLt D (t + 1) (D t') = tbLt D t (D t') := by
  have le := mono t' t ht'.le ht
  rw [tbEq_succ, tbLt_succ, ite_eq_right (fun e ↦ ne e.symm), ite_eq_right (by omega)]
  exact ⟨rfl, rfl⟩

@[expose] public noncomputable def tbCuts (ks : ℕ → ℕ) (n : ℕ) : Finset ℕ := (range n).image ks

@[expose] public noncomputable def tbDense (ks : ℕ → ℕ) (n r : ℕ) : ℕ :=
  rankCutIndex (tbCuts ks n) (ks r)

variable {ks : ℕ → ℕ} {n : ℕ}

public theorem tbCuts_mem {r : ℕ} (hr : r < n) : ks r ∈ tbCuts ks n :=
  mem_image_of_mem _ (mem_range.mpr hr)

public theorem tbCuts_card_le : (tbCuts ks n).card ≤ n :=
  card_image_le.trans (by simp)

public theorem tbDense_le_iff {r r' : ℕ} (hr : r < n) (hr' : r' < n) :
    tbDense ks n r ≤ tbDense ks n r' ↔ ks r ≤ ks r' :=
  rankCutIndex_le_iff (tbCuts_mem hr) (tbCuts_mem hr')

public theorem tbDense_eq_iff {r r' : ℕ} (hr : r < n) (hr' : r' < n) :
    tbDense ks n r = tbDense ks n r' ↔ ks r = ks r' := by
  constructor
  · intro e
    exact le_antisymm ((tbDense_le_iff hr hr').mp e.le) ((tbDense_le_iff hr' hr).mp e.ge)
  · intro e
    unfold tbDense
    rw [e]

public theorem tbDense_lt_card {r : ℕ} (hr : r < n) : tbDense ks n r < (tbCuts ks n).card :=
  rankCutIndex_lt_card (tbCuts_mem hr)

public theorem tbDense_mono (mono : TbMono ks n) : TbMono (tbDense ks n) n :=
  fun r r' le lt ↦ (tbDense_le_iff (by omega) lt).mpr (mono r r' le lt)

public theorem tbDense_first (mono : TbMono ks n) (hn : 0 < n) : tbDense ks n 0 = 0 :=
  rankCutIndex_eq_zero (tbCuts_mem hn) fun c hc ↦ by
    obtain ⟨r, hr, rfl⟩ := mem_image.mp hc
    exact mono 0 r (Nat.zero_le _) (mem_range.mp hr)

public theorem tbDense_next (mono : TbMono ks n) {r : ℕ} (hr : r + 1 < n)
    (ne : ks r ≠ ks (r + 1)) : tbDense ks n (r + 1) = tbDense ks n r + 1 := by
  have le := mono r (r + 1) (by omega) hr
  refine rankCutIndex_succ (tbCuts_mem (by omega)) (tbCuts_mem hr) (by omega) ?_
  intro c hc lt
  obtain ⟨s, hs', rfl⟩ := mem_image.mp hc
  have hs : s < n := mem_range.mp hs'
  by_cases h : s ≤ r
  · exact absurd (mono s r h (by omega)) (by omega)
  · exact mono (r + 1) s (by omega) hs

public theorem tbDense_last (mono : TbMono ks n) (hn : 0 < n) :
    tbDense ks n (n - 1) + 1 = (tbCuts ks n).card :=
  rankCutIndex_add_one_eq_card (tbCuts_mem (by omega)) fun c hc ↦ by
    obtain ⟨r, hr, rfl⟩ := mem_image.mp hc
    exact mono r (n - 1) (by have := mem_range.mp hr; omega) (by omega)

public theorem tbDense_surj {c : ℕ} (hc : c < (tbCuts ks n).card) :
    ∃ r < n, tbDense ks n r = c := by
  obtain ⟨mem, idx⟩ := rankCutValue_mem_index hc
  obtain ⟨r, hr, e⟩ := mem_image.mp mem
  exact ⟨r, mem_range.mp hr, by unfold tbDense; rw [e, idx]⟩

@[expose] public noncomputable def tbK (ks : ℕ → ℕ) (n t : ℕ) : ℕ :=
  if t = 0 then 0 else tbDense ks n (t - 1) + 1

@[expose] public def tbLast (ks : ℕ → ℕ) (L t : ℕ) : ℕ := if t = 0 then L else ks (t - 1)

public theorem tbScan_step (mono : TbMono ks n) {L t : ℕ} (big : ∀ r < n, ks r < L)
    (ht : t < n) :
    (if ks t = tbLast ks L t then 1 else 0) ≤ tbK ks n t ∧
      tbK ks n t + 1 - (if ks t = tbLast ks L t then 1 else 0) = tbDense ks n t + 1 := by
  rcases t with _ | s
  · have h0 := tbDense_first mono ht
    have b := big 0 ht
    have ne : ks 0 ≠ tbLast ks L 0 := by simp only [tbLast, ↓reduceIte]; omega
    rw [ite_eq_right ne]
    simp [tbK, h0]
  · have hl : tbLast ks L (s + 1) = ks s := by simp [tbLast]
    have hK : tbK ks n (s + 1) = tbDense ks n s + 1 := by simp [tbK]
    rw [hl, hK]
    by_cases eq : ks (s + 1) = ks s
    · have dd : tbDense ks n (s + 1) = tbDense ks n s := by unfold tbDense; rw [eq]
      rw [ite_eq_left eq, dd]
      omega
    · have dd := tbDense_next mono ht (Ne.symm eq)
      rw [ite_eq_right eq, dd]
      omega

@[expose] public def tbBc (bd : ℕ → Bool) (t : ℕ) : ℕ := ∑ r ∈ range t, if bd r then 1 else 0

@[expose] public def tbBdSet (bd : ℕ → Bool) (n : ℕ) : Finset ℕ :=
  (range n).filter fun r ↦ bd r = true

variable {bd : ℕ → Bool}

public theorem tbBc_succ (t : ℕ) : tbBc bd (t + 1) = tbBc bd t + if bd t then 1 else 0 :=
  sum_range_succ _ _

public theorem tbBc_le (t : ℕ) : tbBc bd t ≤ t := by
  induction t with
  | zero => simp [tbBc]
  | succ t ih => rw [tbBc_succ]; split_ifs <;> omega

public theorem tbBc_eq_card (t : ℕ) : tbBc bd t = ((range t).filter fun r ↦ bd r = true).card := by
  rw [card_filter]
  rfl

public theorem tbBc_n : tbBc bd n = (tbBdSet bd n).card := tbBc_eq_card n

public theorem tbBdSet_index {r : ℕ} (hr : r < n) (hb : bd r = true) :
    rankCutIndex (tbBdSet bd n) r = tbBc bd r := by
  have mem : r ∈ tbBdSet bd n := mem_filter.mpr ⟨mem_range.mpr hr, hb⟩
  rw [rankCutIndex_eq_card_lt mem, tbBc_eq_card]
  congr 1
  ext x
  simp only [tbBdSet, mem_filter, mem_range]
  constructor
  · rintro ⟨⟨-, b⟩, lt⟩
    exact ⟨lt, b⟩
  · rintro ⟨lt, b⟩
    exact ⟨⟨by omega, b⟩, lt⟩

public theorem sum_range_ord {ord : List ℕ} (h : ord.Perm (List.range n)) (F : ℕ → ℕ) :
    ∑ r ∈ range n, F (ord.getD r 0) = ∑ v ∈ range n, F v := by
  rw [← Fin.sum_univ_eq_sum_range (fun r ↦ F (ord.getD r 0)),
    ← Fin.sum_univ_eq_sum_range F]
  have e : ∀ i : Fin n, F (ord.getD i 0) = F (ordEquiv74 h i) := fun i ↦ by
    rw [ordEquiv74_val]
  simp_rw [e]
  exact Equiv.sum_comp (ordEquiv74 h) (fun v : Fin n ↦ F v)

@[expose] public def finExt {N : ℕ} (f : Fin N → ℕ) (i : ℕ) : ℕ := if h : i < N then f ⟨i, h⟩ else 0

public theorem card_filter_fin {N : ℕ} (f : Fin N → ℕ) (P : ℕ → Prop) [DecidablePred P] :
    (univ.filter fun i : Fin N ↦ P (f i)).card =
      ∑ r ∈ range N, if P (finExt f r) then 1 else 0 := by
  rw [card_filter, ← Fin.sum_univ_eq_sum_range (fun r ↦ if P (finExt f r) then 1 else 0)]
  refine sum_congr rfl fun i _ ↦ ?_
  simp [finExt, i.isLt]

public theorem card_filter_fin_lt {N K : ℕ} (f : Fin N → Fin K) (p : Fin K) :
    (univ.filter fun i : Fin N ↦ f i < p).card =
      ∑ r ∈ range N, if finExt (fun i ↦ (f i : ℕ)) r < (p : ℕ) then 1 else 0 := by
  rw [card_filter, ← Fin.sum_univ_eq_sum_range
    (fun r ↦ if finExt (fun i ↦ (f i : ℕ)) r < (p : ℕ) then 1 else 0)]
  refine sum_congr rfl fun i _ ↦ ?_
  have ex : finExt (fun i ↦ (f i : ℕ)) i = (f i : ℕ) := by simp only [finExt, i.isLt, ↓reduceDIte, Fin.eta]
  rw [ex]
  by_cases hlt : f i < p
  · rw [ite_eq_left hlt, ite_eq_left (Fin.lt_def.mp hlt)]
  · rw [ite_eq_right hlt, ite_eq_right (fun e ↦ hlt (Fin.lt_def.mpr e))]

public theorem card_filter_fin_eq {N K : ℕ} (f : Fin N → Fin K) (p : Fin K) :
    (univ.filter fun i : Fin N ↦ f i = p).card =
      ∑ r ∈ range N, if finExt (fun i ↦ (f i : ℕ)) r = (p : ℕ) then 1 else 0 := by
  rw [card_filter, ← Fin.sum_univ_eq_sum_range
    (fun r ↦ if finExt (fun i ↦ (f i : ℕ)) r = (p : ℕ) then 1 else 0)]
  refine sum_congr rfl fun i _ ↦ ?_
  have ex : finExt (fun i ↦ (f i : ℕ)) i = (f i : ℕ) := by simp only [finExt, i.isLt, ↓reduceDIte, Fin.eta]
  rw [ex]
  by_cases he : f i = p
  · rw [ite_eq_left he, ite_eq_left (congrArg Fin.val he)]
  · rw [ite_eq_right he, ite_eq_right (fun e ↦ he (Fin.ext e))]

end TbGeneric

section Tables

variable {n : ℕ} {G : SimpleGraph (Fin n)} {Δ ℓ : ℕ}

@[expose] public noncomputable def tbHi (C : Carve74 n) (h : C.Valid G Δ ℓ) (i : ℕ) : ℕ :=
  if hi : i < n then (C.pieceOf h ⟨i, hi⟩ : ℕ) else 0

@[expose] public def tbLo (D : CellDict74 n) (i : ℕ) : ℕ :=
  if hi : i < n then (D.cellOf ⟨i, hi⟩ : ℕ) else 0

@[expose] public noncomputable def tbKey (C : Carve74 n) (h : C.Valid G Δ ℓ) (D : CellDict74 n)
    (i : ℕ) : ℕ :=
  tbHi C h i * n + tbLo D i

@[expose] public noncomputable def tbBdV (G : SimpleGraph (Fin n)) (C : Carve74 n) (i : ℕ) :
    Bool :=
  if hi : i < n then decide (⟨i, hi⟩ ∈ C.bdOut G) else false

@[expose] public noncomputable def tbKs (C : Carve74 n) (h : C.Valid G Δ ℓ) (D : CellDict74 n)
    (ord : List ℕ) (r : ℕ) : ℕ :=
  tbKey C h D (ord.getD r 0)

@[expose] public noncomputable def tbBdR (G : SimpleGraph (Fin n)) (C : Carve74 n)
    (ord : List ℕ) (r : ℕ) : Bool :=
  tbBdV G C (ord.getD r 0)

public theorem ord_getD_lt {ord : List ℕ} (hp : ord.Perm (List.range n)) {r : ℕ} (hr : r < n) :
    ord.getD r 0 < n := by
  rw [List.getD_eq_getElem _ _ (by rw [ord74_length hp]; exact hr)]
  exact ord74_lt hp _

public theorem tbBdSet_lt {bd : ℕ → Bool} {x : ℕ} (hx : x ∈ tbBdSet bd n) : x < n :=
  mem_range.mp (mem_filter.mp hx).1

@[expose] public noncomputable def tbBdAt (G : SimpleGraph (Fin n)) (C : Carve74 n)
    {ord : List ℕ} (hp : ord.Perm (List.range n))
    (i : Fin (tbBdSet (tbBdR G C ord) n).card) : Fin n :=
  ⟨ord.getD (rankCutValue (tbBdSet (tbBdR G C ord) n) i) 0,
    ord_getD_lt hp (tbBdSet_lt (rankCutValue_mem_index i.isLt).1)⟩

@[expose] public noncomputable def tbBdStart (G : SimpleGraph (Fin n)) (C : Carve74 n)
    (h : C.Valid G Δ ℓ) {ord : List ℕ} (hp : ord.Perm (List.range n)) (p : Fin C.k) : ℕ :=
  (univ.filter fun i : Fin (tbBdSet (tbBdR G C ord) n).card ↦
    C.pieceOf h (tbBdAt G C hp i) < p).card

public theorem tbKey_mem_cuts (C : Carve74 n) (h : C.Valid G Δ ℓ) (D : CellDict74 n)
    {ord : List ℕ} (hp : ord.Perm (List.range n)) (v : Fin n) :
    tbKey C h D v ∈ tbCuts (tbKs C h D ord) n := by
  obtain ⟨r, hr, e⟩ := ord74_exists hp v
  refine mem_image.mpr ⟨r, mem_range.mpr hr, ?_⟩
  unfold tbKs
  rw [e]

@[expose] public noncomputable def tbStatic (G : SimpleGraph (Fin n)) (C : Carve74 n)
    (h : C.Valid G Δ ℓ) (D : CellDict74 n) {ord : List ℕ}
    (hs : IsStableOrder (tbKey C h D) n ord) : StaticData74 n where
  count := C.k
  pieceOf := C.pieceOf h
  rep p := if hp : tbBdStart G C h hs.1 p < (tbBdSet (tbBdR G C ord) n).card
    then tbBdAt G C hs.1 ⟨_, hp⟩ else C.seed p
  B := (tbBdSet (tbBdR G C ord) n).card
  bdAt := tbBdAt G C hs.1
  member := ordEquiv74 hs.1
  G := (tbCuts (tbKs C h D ord) n).card
  grpOf v := ⟨rankCutIndex (tbCuts (tbKs C h D ord) n) (tbKey C h D v),
    rankCutIndex_lt_card (tbKey_mem_cuts C h D hs.1 v)⟩

variable (C : Carve74 n) (h : C.Valid G Δ ℓ) (D : CellDict74 n)

public theorem tbHi_fin (v : Fin n) : tbHi C h v = C.pieceOf h v := by
  simp [tbHi, v.isLt]

public theorem tbLo_fin (v : Fin n) : tbLo D v = D.cellOf v := by
  simp [tbLo, v.isLt]

public theorem tbBdV_fin (v : Fin n) : tbBdV G C v = decide (v ∈ C.bdOut G) := by
  simp [tbBdV, v.isLt]

public theorem carve_k_le {C' : Carve74 n} (h' : C'.Valid G Δ ℓ) : C'.k ≤ n := by
  have surj : Function.Surjective (C'.pieceOf h') := fun i ↦
    ⟨C'.seed i, (C'.pieceOf_eq_iff h').mpr (C'.seed_mem_piece i)⟩
  simpa using Fintype.card_le_of_surjective _ surj

public theorem tbHi_lt (i : ℕ) (hi : i < n) : tbHi C h i < n := by
  have := carve_k_le h
  simp only [tbHi, hi, ↓reduceDIte]
  have := (C.pieceOf h ⟨i, hi⟩).isLt
  omega

public theorem tbLo_lt (hDC : D.C ≤ n) (i : ℕ) (hi : i < n) : tbLo D i < n := by
  simp only [tbLo, hi, ↓reduceDIte]
  have := (D.cellOf ⟨i, hi⟩).isLt
  omega

public theorem tbKey_div (hDC : D.C ≤ n) {i : ℕ} (hi : i < n) :
    tbKey C h D i / n = tbHi C h i ∧ tbKey C h D i % n = tbLo D i := by
  have lo := tbLo_lt D hDC i hi
  unfold tbKey
  constructor
  · rw [Nat.add_comm, Nat.add_mul_div_right _ _ (by omega), Nat.div_eq_of_lt lo, Nat.zero_add]
  · rw [Nat.add_comm, Nat.add_mul_mod_self_right, Nat.mod_eq_of_lt lo]

public theorem tbKey_lt (hDC : D.C ≤ n) {i : ℕ} (hi : i < n) : tbKey C h D i < n * n := by
  have a := tbHi_lt C h i hi
  have b := tbLo_lt D hDC i hi
  unfold tbKey
  have : tbHi C h i * n + n ≤ n * n := by
    have := Nat.mul_le_mul_right n (show tbHi C h i + 1 ≤ n by omega)
    rw [Nat.add_mul, one_mul] at this
    linarith
  omega

public theorem tbHi_le_of_key (hDC : D.C ≤ n) {i j : ℕ} (hi : i < n) (hj : j < n)
    (le : tbKey C h D i ≤ tbKey C h D j) : tbHi C h i ≤ tbHi C h j := by
  rw [← (tbKey_div C h D hDC hi).1, ← (tbKey_div C h D hDC hj).1]
  exact Nat.div_le_div_right le

public theorem tbKey_eq_iff (hDC : D.C ≤ n) {i j : ℕ} (hi : i < n) (hj : j < n) :
    tbKey C h D i = tbKey C h D j ↔ tbHi C h i = tbHi C h j ∧ tbLo D i = tbLo D j := by
  constructor
  · intro e
    obtain ⟨a1, a2⟩ := tbKey_div C h D hDC hi
    obtain ⟨b1, b2⟩ := tbKey_div C h D hDC hj
    rw [e] at a1 a2
    exact ⟨a1.symm.trans b1, a2.symm.trans b2⟩
  · rintro ⟨e1, e2⟩
    unfold tbKey
    rw [e1, e2]

variable {C h D} {ord : List ℕ}

public theorem tb_sorted {key : ℕ → ℕ} (hs : IsStableOrder key n ord) {r r' : ℕ} (lt : r < r')
    (hr' : r' < n) : StableBefore key (ord.getD r 0) (ord.getD r' 0) := by
  have len := ord74_length hs.1
  have p := List.pairwise_iff_getElem.mp hs.2 r r' (by omega) (by omega) lt
  rw [List.getD_eq_getElem _ _ (by omega), List.getD_eq_getElem _ _ (by omega)]
  exact p

public theorem tbKs_mono (hs : IsStableOrder (tbKey C h D) n ord) : TbMono (tbKs C h D ord) n := by
  intro r r' le lt
  rcases Nat.eq_or_lt_of_le le with e | e
  · rw [e]
  · have := tb_sorted hs e lt
    unfold StableBefore at this
    unfold tbKs
    omega

public theorem tbKs_hi_mono (hDC : D.C ≤ n) (hs : IsStableOrder (tbKey C h D) n ord) :
    TbMono (fun r ↦ tbHi C h (ord.getD r 0)) n := fun r r' le lt ↦
  tbHi_le_of_key C h D hDC (ord_getD_lt hs.1 (by omega)) (ord_getD_lt hs.1 lt)
    (tbKs_mono hs r r' le lt)

public theorem tbKs_hi_eq (hDC : D.C ≤ n) (hs : IsStableOrder (tbKey C h D) n ord) {r r' : ℕ}
    (hr : r < n) (hr' : r' < n) (e : tbKs C h D ord r = tbKs C h D ord r') :
    tbHi C h (ord.getD r 0) = tbHi C h (ord.getD r' 0) :=
  ((tbKey_eq_iff C h D hDC (ord_getD_lt hs.1 hr) (ord_getD_lt hs.1 hr')).mp e).1

public theorem tbStatic_member (hs : IsStableOrder (tbKey C h D) n ord) (i : Fin n) :
    (((tbStatic G C h D hs).member i : Fin n) : ℕ) = ord.getD i 0 :=
  ordEquiv74_val hs.1 i

public theorem tbStatic_memberPos (hs : IsStableOrder (tbKey C h D) n ord) {r : ℕ} (hr : r < n) :
    (((tbStatic G C h D hs).member.symm ⟨ord.getD r 0, ord_getD_lt hs.1 hr⟩ : Fin n) : ℕ) = r := by
  have e : (tbStatic G C h D hs).member ⟨r, hr⟩ = ⟨ord.getD r 0, ord_getD_lt hs.1 hr⟩ :=
    Fin.ext (tbStatic_member hs ⟨r, hr⟩)
  rw [← e, Equiv.symm_apply_apply]

public theorem tbStatic_grpOf (hs : IsStableOrder (tbKey C h D) n ord) {r : ℕ} (hr : r < n) :
    (((tbStatic G C h D hs).grpOf ⟨ord.getD r 0, ord_getD_lt hs.1 hr⟩ : Fin _) : ℕ) =
      tbDense (tbKs C h D ord) n r :=
  rfl

public theorem tbStatic_grpOf_member (hs : IsStableOrder (tbKey C h D) n ord) (i : Fin n) :
    (((tbStatic G C h D hs).grpOf ((tbStatic G C h D hs).member i) : Fin _) : ℕ) =
      tbDense (tbKs C h D ord) n i := by
  have e : (tbStatic G C h D hs).member i = ⟨ord.getD i 0, ord_getD_lt hs.1 i.isLt⟩ :=
    Fin.ext (tbStatic_member hs i)
  rw [e]
  rfl

public theorem tbBdR_of_mem {bd : ℕ → Bool} {x : ℕ} (hx : x ∈ tbBdSet bd n) : bd x = true :=
  (mem_filter.mp hx).2

public theorem tbStatic_bd (hs : IsStableOrder (tbKey C h D) n ord) :
    (tbStatic G C h D hs).bd = C.bdOut G := by
  ext v
  rw [StaticData74.mem_bd]
  constructor
  · rintro ⟨i, rfl⟩
    have mem := (rankCutValue_mem_index (show (i : ℕ) < (tbBdSet (tbBdR G C ord) n).card from i.isLt)).1
    have b := tbBdR_of_mem mem
    change tbBdV G C (ord.getD (rankCutValue (tbBdSet (tbBdR G C ord) n) i) 0) = true at b
    have e := tbBdV_fin (G := G) C (tbBdAt G C hs.1 i)
    change tbBdV G C (ord.getD (rankCutValue (tbBdSet (tbBdR G C ord) n) i) 0) = _ at e
    rw [b] at e
    exact of_decide_eq_true e.symm
  · intro hv
    obtain ⟨r, hr, e⟩ := ord74_exists hs.1 v
    have b : tbBdR G C ord r = true := by
      unfold tbBdR
      rw [e, tbBdV_fin]
      exact decide_eq_true hv
    have mem : r ∈ tbBdSet (tbBdR G C ord) n := mem_filter.mpr ⟨mem_range.mpr hr, b⟩
    refine ⟨⟨_, rankCutIndex_lt_card mem⟩, Fin.ext ?_⟩
    show ord.getD (rankCutValue _ (rankCutIndex _ r)) 0 = v
    rw [rankCutValue_rankCutIndex mem, e]

public theorem tbStatic_bd_inj (hs : IsStableOrder (tbKey C h D) n ord) :
    Function.Injective (tbStatic G C h D hs).bdAt := by
  intro i j e
  have e' := congrArg Fin.val e
  change ord.getD (rankCutValue _ i) 0 = ord.getD (rankCutValue _ j) 0 at e'
  have mi := (rankCutValue_mem_index (show (i : ℕ) < (tbBdSet (tbBdR G C ord) n).card from i.isLt))
  have mj := (rankCutValue_mem_index (show (j : ℕ) < (tbBdSet (tbBdR G C ord) n).card from j.isLt))
  have li := tbBdSet_lt mi.1
  have lj := tbBdSet_lt mj.1
  have len := ord74_length hs.1
  have nd : ord.Nodup := hs.1.nodup_iff.mpr List.nodup_range
  rw [List.getD_eq_getElem _ _ (by omega), List.getD_eq_getElem _ _ (by omega)] at e'
  have := (List.Nodup.getElem_inj_iff nd).mp e'
  exact Fin.ext (by rw [← mi.2, ← mj.2, this])

@[expose] public noncomputable def tbBP (C : Carve74 n) (h : C.Valid G Δ ℓ) (ord : List ℕ)
    (S : Finset ℕ) (i : ℕ) : ℕ :=
  tbHi C h (ord.getD (rankCutValue S i) 0)

public theorem tbBP_mono (hDC : D.C ≤ n) (hs : IsStableOrder (tbKey C h D) n ord) :
    TbMono (tbBP C h ord (tbBdSet (tbBdR G C ord) n)) (tbBdSet (tbBdR G C ord) n).card := by
  intro i j le lt
  have mj := (rankCutValue_mem_index lt).1
  have le' : rankCutValue (tbBdSet (tbBdR G C ord) n) i ≤
      rankCutValue (tbBdSet (tbBdR G C ord) n) j := by
    rcases Nat.eq_or_lt_of_le le with e | e
    · rw [e]
    · exact (rankCutValue_lt e lt).le
  exact tbKs_hi_mono hDC hs _ _ le' (tbBdSet_lt mj)

public theorem tbStatic_bdAt_piece (hs : IsStableOrder (tbKey C h D) n ord)
    (i : Fin (tbStatic G C h D hs).B) :
    (((tbStatic G C h D hs).pieceOf ((tbStatic G C h D hs).bdAt i) : Fin _) : ℕ) =
      tbBP C h ord (tbBdSet (tbBdR G C ord) n) i := by
  show (C.pieceOf h (tbBdAt G C hs.1 i) : ℕ) = _
  rw [← tbHi_fin]
  rfl

public theorem tbStatic_bd_sorted (hDC : D.C ≤ n) (hs : IsStableOrder (tbKey C h D) n ord) :
    Monotone ((tbStatic G C h D hs).pieceOf ∘ (tbStatic G C h D hs).bdAt) := by
  intro i j le
  rw [Function.comp_apply, Function.comp_apply, Fin.le_iff_val_le_val, tbStatic_bdAt_piece,
    tbStatic_bdAt_piece]
  exact tbBP_mono hDC hs i j le j.isLt

public theorem tbStatic_bdIndexSucc (hs : IsStableOrder (tbKey C h D) n ord) {r : ℕ}
    (hr : r < n) :
    (tbStatic G C h D hs).bdIndexSucc ⟨ord.getD r 0, ord_getD_lt hs.1 hr⟩ =
      if tbBdR G C ord r then tbBc (tbBdR G C ord) r + 1 else 0 := by
  by_cases b : tbBdR G C ord r = true
  · rw [ite_eq_left b]
    have mem : r ∈ tbBdSet (tbBdR G C ord) n := mem_filter.mpr ⟨mem_range.mpr hr, b⟩
    have e : (tbStatic G C h D hs).bdAt ⟨_, rankCutIndex_lt_card mem⟩ =
        ⟨ord.getD r 0, ord_getD_lt hs.1 hr⟩ := by
      apply Fin.ext
      show ord.getD (rankCutValue _ (rankCutIndex _ r)) 0 = _
      rw [rankCutValue_rankCutIndex mem]
    rw [← e, StaticData74.bdIndexSucc_bdAt _ (tbStatic_bd_inj hs)]
    show rankCutIndex _ r + 1 = _
    rw [tbBdSet_index hr b]
  · rw [ite_eq_right b]
    apply StaticData74.bdIndexSucc_of_not_mem
    rw [tbStatic_bd]
    intro hv
    apply b
    unfold tbBdR
    rw [show ord.getD r 0 = ((⟨ord.getD r 0, ord_getD_lt hs.1 hr⟩ : Fin n) : ℕ) from rfl,
      tbBdV_fin]
    exact decide_eq_true hv

public theorem tbStatic_pieceBdStart (hs : IsStableOrder (tbKey C h D) n ord) (p : Fin (tbStatic G C h D hs).count) :
    (tbStatic G C h D hs).pieceBdStart p =
      tbLt (tbBP C h ord (tbBdSet (tbBdR G C ord) n)) (tbBdSet (tbBdR G C ord) n).card p := by
  unfold StaticData74.pieceBdStart
  rw [card_filter_fin_lt]
  unfold tbLt
  refine sum_congr rfl fun r hr ↦ ?_
  have hr' := mem_range.mp hr
  rw [finExt, dite_eq_left (show r < (tbStatic G C h D hs).B from hr')]
  rw [tbStatic_bdAt_piece]

public theorem tbStatic_pieceBdCount (hs : IsStableOrder (tbKey C h D) n ord) (p : Fin (tbStatic G C h D hs).count) :
    (tbStatic G C h D hs).pieceBdCount p =
      tbEq (tbBP C h ord (tbBdSet (tbBdR G C ord) n)) (tbBdSet (tbBdR G C ord) n).card p := by
  unfold StaticData74.pieceBdCount
  rw [card_filter_fin_eq]
  unfold tbEq
  refine sum_congr rfl fun r hr ↦ ?_
  have hr' := mem_range.mp hr
  rw [finExt, dite_eq_left (show r < (tbStatic G C h D hs).B from hr')]
  rw [tbStatic_bdAt_piece]

public theorem tbStatic_bdStart_spec (hDC : D.C ≤ n) (hs : IsStableOrder (tbKey C h D) n ord)
    (hc : G.Connected) (p : Fin (tbStatic G C h D hs).count) :
    (tbStatic G C h D hs).pieceBdStart p < (tbStatic G C h D hs).B ∧
      tbBP C h ord (tbBdSet (tbBdR G C ord) n) ((tbStatic G C h D hs).pieceBdStart p) = p := by
  obtain ⟨v, hv, hvp⟩ := C.exists_bdOut_of_connected h hc p
  rw [← tbStatic_bd hs, StaticData74.mem_bd] at hv
  obtain ⟨j, rfl⟩ := hv
  have hj := tbStatic_bdAt_piece hs j
  rw [show (tbStatic G C h D hs).pieceOf = C.pieceOf h from rfl, hvp] at hj
  have mono := tbBP_mono (G := G) hDC hs
  rw [tbStatic_pieceBdStart]
  have iffj := tbLt_iff (d := p) mono j.isLt
  have ge : tbLt (tbBP C h ord (tbBdSet (tbBdR G C ord) n)) (tbBdSet (tbBdR G C ord) n).card p ≤
      j := by
    by_contra lt
    have := iffj.mp (by omega)
    rw [← hj] at this
    exact lt_irrefl _ this
  set s := tbLt (tbBP C h ord (tbBdSet (tbBdR G C ord) n)) (tbBdSet (tbBdR G C ord) n).card p
  have sB : s < (tbBdSet (tbBdR G C ord) n).card := lt_of_le_of_lt ge j.isLt
  refine ⟨sB, ?_⟩
  have notlt := (tbLt_iff (d := p) mono sB).not.mp (lt_irrefl s)
  have le := mono s j ge j.isLt
  omega

public theorem tbStatic_rep (hDC : D.C ≤ n) (hs : IsStableOrder (tbKey C h D) n ord)
    (hc : G.Connected) (p : Fin (tbStatic G C h D hs).count) :
    ∃ hp : (tbStatic G C h D hs).pieceBdStart p < (tbStatic G C h D hs).B,
      (tbStatic G C h D hs).rep p = (tbStatic G C h D hs).bdAt ⟨_, hp⟩ := by
  obtain ⟨lt, -⟩ := tbStatic_bdStart_spec hDC hs hc p
  refine ⟨lt, ?_⟩
  show (if hp : tbBdStart G C h hs.1 p < (tbBdSet (tbBdR G C ord) n).card
    then tbBdAt G C hs.1 ⟨_, hp⟩ else C.seed p) = _
  exact dite_eq_left lt

public theorem tbStatic_valid {point : Fin n → ℝ × ℝ} {C : Carve74 n}
    {h : C.Valid (thresholdGraph point 1) Δ ℓ} {D : CellDict74 n} (hD : D.Valid point)
    (hs : IsStableOrder (tbKey C h D) n ord) (hc : (thresholdGraph point 1).Connected)
    (hΔ : 24 * ℓ ≤ Δ) (hn : n < 2 ^ ℓ) :
    (tbStatic (thresholdGraph point 1) C h D hs).Valid point Δ := by
  have hDC := hD.C_le
  have hp : ∀ v, ((tbStatic (thresholdGraph point 1) C h D hs).pieceOf v : ℕ) = C.pieceOf h v :=
    fun v ↦ rfl
  have rep_mem : ∀ p, (tbStatic (thresholdGraph point 1) C h D hs).pieceOf
      ((tbStatic (thresholdGraph point 1) C h D hs).rep p) = p := by
    intro p
    obtain ⟨lt, e⟩ := tbStatic_rep hDC hs hc p
    obtain ⟨-, q⟩ := tbStatic_bdStart_spec hDC hs hc p
    rw [e]
    apply Fin.ext
    rw [tbStatic_bdAt_piece]
    exact q
  have grp : ∀ u : Fin n, (((tbStatic (thresholdGraph point 1) C h D hs).grpOf u : Fin _) : ℕ) =
      rankCutIndex (tbCuts (tbKs C h D ord) n) (tbKey C h D u) := fun u ↦ rfl
  have mem : ∀ u : Fin n, tbKey C h D u ∈ tbCuts (tbKs C h D ord) n :=
    fun u ↦ tbKey_mem_cuts C h D hs.1 u
  refine ⟨hc, tbStatic_bd_inj hs, tbStatic_bd_sorted hDC hs, rep_mem, ?_, ?_, ?_, ?_, ?_, ?_,
    ?_, ?_⟩
  · intro p
    obtain ⟨lt, e⟩ := tbStatic_rep hDC hs hc p
    rw [e, StaticData74.mem_bd]
    exact ⟨_, rfl⟩
  · exact C.static_closed h (tbStatic_bd hs) hp
  · exact C.static_close h hΔ hn hp rep_mem
  · intro u v
    rw [Fin.ext_iff, grp, grp]
    constructor
    · intro e
      have ke : tbKey C h D u = tbKey C h D v :=
        le_antisymm ((rankCutIndex_le_iff (mem u) (mem v)).mp e.le)
          ((rankCutIndex_le_iff (mem v) (mem u)).mp e.ge)
      obtain ⟨e1, e2⟩ := (tbKey_eq_iff C h D hDC u.isLt v.isLt).mp ke
      rw [tbHi_fin, tbHi_fin] at e1
      rw [tbLo_fin, tbLo_fin] at e2
      exact ⟨Fin.ext e1, (hD.cellOf_eq_iff u v).mp (Fin.ext e2)⟩
    · rintro ⟨e1, e2⟩
      have ke : tbKey C h D u = tbKey C h D v := by
        refine (tbKey_eq_iff C h D hDC u.isLt v.isLt).mpr ⟨?_, ?_⟩
        · rw [tbHi_fin, tbHi_fin]
          exact congrArg Fin.val e1
        · rw [tbLo_fin, tbLo_fin]
          exact congrArg Fin.val ((hD.cellOf_eq_iff u v).mpr e2)
      rw [ke]
  · intro g
    obtain ⟨r, hr, e⟩ := tbDense_surj (ks := tbKs C h D ord) g.isLt
    exact ⟨⟨ord.getD r 0, ord_getD_lt hs.1 hr⟩, Fin.ext e⟩
  · intro i j le
    rw [Function.comp_apply, Function.comp_apply, Fin.le_iff_val_le_val, tbStatic_grpOf_member,
      tbStatic_grpOf_member]
    exact tbDense_mono (tbKs_mono hs) i j le j.isLt
  · intro u v le
    rw [Fin.le_iff_val_le_val, grp, grp] at le
    have ke := (rankCutIndex_le_iff (mem u) (mem v)).mp le
    rw [Fin.le_iff_val_le_val, hp, hp, ← tbHi_fin, ← tbHi_fin]
    exact tbHi_le_of_key C h D hDC u.isLt v.isLt ke
  · intro i j lt e
    have e' := congrArg Fin.val e
    rw [tbStatic_grpOf_member, tbStatic_grpOf_member,
      tbDense_eq_iff i.isLt j.isLt] at e'
    have sb := tb_sorted hs lt j.isLt
    unfold StableBefore at sb
    unfold tbKs at e'
    rw [Fin.lt_def, tbStatic_member, tbStatic_member]
    omega

@[expose] public noncomputable def tbGPf (ks ov pc : ℕ → ℕ) (n g : ℕ) : ℕ :=
  open Classical in
  if hg : ∃ r, r < n ∧ tbDense ks n r = g then pc (ov (Classical.choose hg)) else 0

public theorem tbGPf_dense {ks ov pc : ℕ → ℕ}
    (pcons : ∀ r r', r < n → r' < n → ks r = ks r' → pc (ov r) = pc (ov r')) {r : ℕ}
    (hr : r < n) : tbGPf ks ov pc n (tbDense ks n r) = pc (ov r) := by
  have ex : ∃ r', r' < n ∧ tbDense ks n r' = tbDense ks n r := ⟨r, hr, rfl⟩
  unfold tbGPf
  rw [dite_eq_left ex]
  obtain ⟨h1, h2⟩ := Classical.choose_spec ex
  exact pcons _ _ h1 hr ((tbDense_eq_iff h1 hr).mp h2)

public theorem tbGPf_mono {ks ov pc : ℕ → ℕ} (mono : TbMono ks n)
    (pcMono : TbMono (fun r ↦ pc (ov r)) n)
    (pcons : ∀ r r', r < n → r' < n → ks r = ks r' → pc (ov r) = pc (ov r')) :
    TbMono (tbGPf ks ov pc n) (tbCuts ks n).card := by
  intro g g' le lt
  obtain ⟨r, hr, rfl⟩ := tbDense_surj (ks := ks) (lt_of_le_of_lt le lt)
  obtain ⟨r', hr', rfl⟩ := tbDense_surj (ks := ks) lt
  rw [tbGPf_dense pcons hr, tbGPf_dense pcons hr']
  have kle := (tbDense_le_iff hr hr').mp le
  rcases le_or_gt r r' with h1 | h1
  · exact pcMono r r' h1 hr'
  · have := mono r' r h1.le hr
    rw [pcons r r' hr hr' (by omega)]

public theorem tbStatic_pieceStart (hs : IsStableOrder (tbKey C h D) n ord)
    (p : Fin (tbStatic G C h D hs).count) :
    (tbStatic G C h D hs).pieceStart p = tbLt (fun r ↦ tbHi C h (ord.getD r 0)) n p := by
  unfold StaticData74.pieceStart
  rw [card_filter_fin_lt]
  unfold tbLt
  exact (sum_range_ord hs.1 (fun v ↦ if finExt (fun i ↦ (C.pieceOf h i : ℕ)) v < (p : ℕ)
    then 1 else 0)).symm

public theorem tbStatic_pieceCard (hs : IsStableOrder (tbKey C h D) n ord)
    (p : Fin (tbStatic G C h D hs).count) :
    ((tbStatic G C h D hs).piece p).card = tbEq (fun r ↦ tbHi C h (ord.getD r 0)) n p := by
  unfold StaticData74.piece
  rw [card_filter_fin_eq]
  unfold tbEq
  exact (sum_range_ord hs.1 (fun v ↦ if finExt (fun i ↦ (C.pieceOf h i : ℕ)) v = (p : ℕ)
    then 1 else 0)).symm

public theorem tbStatic_grpOf_ext (hs : IsStableOrder (tbKey C h D) n ord) {r : ℕ} (hr : r < n) :
    finExt (fun i ↦ ((tbStatic G C h D hs).grpOf i : ℕ)) (ord.getD r 0) =
      tbDense (tbKs C h D ord) n r := by
  unfold finExt
  rw [dite_eq_left (ord_getD_lt hs.1 hr)]
  rfl

public theorem tbStatic_groupStart (hs : IsStableOrder (tbKey C h D) n ord)
    (g : Fin (tbStatic G C h D hs).G) :
    (tbStatic G C h D hs).groupStart g = tbLt (tbDense (tbKs C h D ord) n) n g := by
  unfold StaticData74.groupStart
  rw [card_filter_fin_lt, ← sum_range_ord hs.1]
  unfold tbLt
  refine sum_congr rfl fun r hr ↦ ?_
  rw [tbStatic_grpOf_ext hs (mem_range.mp hr)]

public theorem tbStatic_groupSize (hs : IsStableOrder (tbKey C h D) n ord)
    (g : Fin (tbStatic G C h D hs).G) :
    (tbStatic G C h D hs).groupSize g = tbEq (tbDense (tbKs C h D ord) n) n g := by
  unfold StaticData74.groupSize
  rw [card_filter_fin_eq, ← sum_range_ord hs.1]
  unfold tbEq
  refine sum_congr rfl fun r hr ↦ ?_
  rw [tbStatic_grpOf_ext hs (mem_range.mp hr)]

public theorem tbStatic_grp_piece_iff (hDC : D.C ≤ n) (hs : IsStableOrder (tbKey C h D) n ord)
    (g : Fin (tbStatic G C h D hs).G) (P : ℕ → Prop) :
    (∃ v, (tbStatic G C h D hs).grpOf v = g ∧ P ((tbStatic G C h D hs).pieceOf v : ℕ)) ↔
      P (tbGPf (tbKs C h D ord) (fun r ↦ ord.getD r 0) (tbHi C h) n g) := by
  have pcons : ∀ r r', r < n → r' < n → tbKs C h D ord r = tbKs C h D ord r' →
      tbHi C h (ord.getD r 0) = tbHi C h (ord.getD r' 0) := fun r r' hr hr' e ↦
    tbKs_hi_eq hDC hs hr hr' e
  constructor
  · rintro ⟨v, hv, pv⟩
    obtain ⟨r, hr, e⟩ := ord74_exists hs.1 v
    have hv' : tbDense (tbKs C h D ord) n r = g := by
      rw [← tbStatic_grpOf (G := G) hs hr, ← hv]
      congr 2
      exact Fin.ext e
    rw [← hv', tbGPf_dense pcons hr]
    have : tbHi C h (ord.getD r 0) = ((tbStatic G C h D hs).pieceOf v : ℕ) := by
      rw [e, tbHi_fin]
      rfl
    rw [this]
    exact pv
  · intro pg
    obtain ⟨r, hr, e⟩ := tbDense_surj (ks := tbKs C h D ord) g.isLt
    refine ⟨⟨ord.getD r 0, ord_getD_lt hs.1 hr⟩, Fin.ext ?_, ?_⟩
    · rw [tbStatic_grpOf hs hr, e]
    · rw [← e, tbGPf_dense pcons hr] at pg
      have : (((tbStatic G C h D hs).pieceOf ⟨ord.getD r 0, ord_getD_lt hs.1 hr⟩ : Fin _) : ℕ) =
          tbHi C h (ord.getD r 0) := by
        exact (tbHi_fin C h ⟨ord.getD r 0, ord_getD_lt hs.1 hr⟩).symm
      rw [this]
      exact pg

public theorem tbStatic_pieceGrpStart (hDC : D.C ≤ n) (hs : IsStableOrder (tbKey C h D) n ord)
    (p : Fin (tbStatic G C h D hs).count) :
    (tbStatic G C h D hs).pieceGrpStart p =
      tbLt (tbGPf (tbKs C h D ord) (fun r ↦ ord.getD r 0) (tbHi C h) n)
        (tbStatic G C h D hs).G p := by
  unfold StaticData74.pieceGrpStart
  have e : (univ.filter fun g : Fin (tbStatic G C h D hs).G ↦ ∃ v,
      (tbStatic G C h D hs).grpOf v = g ∧ (tbStatic G C h D hs).pieceOf v < p) =
      (univ.filter fun g : Fin (tbStatic G C h D hs).G ↦
        tbGPf (tbKs C h D ord) (fun r ↦ ord.getD r 0) (tbHi C h) n g < p) := by
    ext g
    simp only [mem_filter, mem_univ, true_and]
    rw [← tbStatic_grp_piece_iff hDC hs g (· < (p : ℕ))]
    simp only [Fin.lt_def]
  rw [e, card_filter_fin (fun g : Fin (tbStatic G C h D hs).G ↦
    tbGPf (tbKs C h D ord) (fun r ↦ ord.getD r 0) (tbHi C h) n g) (· < (p : ℕ))]
  unfold tbLt
  refine sum_congr rfl fun r hr ↦ ?_
  simp only [finExt, mem_range.mp hr, ↓reduceDIte]

public theorem tbStatic_pieceGrpCount (hDC : D.C ≤ n) (hs : IsStableOrder (tbKey C h D) n ord)
    (p : Fin (tbStatic G C h D hs).count) :
    (tbStatic G C h D hs).pieceGrpCount p =
      tbEq (tbGPf (tbKs C h D ord) (fun r ↦ ord.getD r 0) (tbHi C h) n)
        (tbStatic G C h D hs).G p := by
  unfold StaticData74.pieceGrpCount
  have e : (univ.filter fun g : Fin (tbStatic G C h D hs).G ↦ ∃ v,
      (tbStatic G C h D hs).grpOf v = g ∧ (tbStatic G C h D hs).pieceOf v = p) =
      (univ.filter fun g : Fin (tbStatic G C h D hs).G ↦
        tbGPf (tbKs C h D ord) (fun r ↦ ord.getD r 0) (tbHi C h) n g = p) := by
    ext g
    simp only [mem_filter, mem_univ, true_and]
    rw [← tbStatic_grp_piece_iff hDC hs g (· = (p : ℕ))]
    simp only [Fin.ext_iff]
  rw [e, card_filter_fin (fun g : Fin (tbStatic G C h D hs).G ↦
    tbGPf (tbKs C h D ord) (fun r ↦ ord.getD r 0) (tbHi C h) n g) (· = (p : ℕ))]
  unfold tbEq
  refine sum_congr rfl fun r hr ↦ ?_
  simp only [finExt, mem_range.mp hr, ↓reduceDIte]

public theorem tb_patch_bool (C : Carve74 n) (v : Fin n) :
    ((decide ((univ.filter fun u ↦ decide (u ∈ C.bdRaw G) = true).card = 0) &&
      decide (C.k = 1) && decide ((v : ℕ) = 0)) || decide (v ∈ C.bdRaw G)) =
      decide (v ∈ C.bdOut G) := by
  have e1 : (univ.filter fun u ↦ decide (u ∈ C.bdRaw G) = true) = C.bdRaw G := by
    ext u; simp
  rw [e1]
  unfold Carve74.bdOut
  by_cases hk : C.k = 1
  · by_cases hb : C.bdRaw G = ∅
    · rw [ite_eq_left ⟨hk, hb⟩, hb]
      simp [hk]
    · rw [ite_eq_right (fun c ↦ hb c.2)]
      have : (C.bdRaw G).card ≠ 0 := by rwa [Ne, card_eq_zero]
      simp [this]
  · rw [ite_eq_right (fun c ↦ hk c.1)]
    simp [hk]

public theorem tbStatic_B_mul_le (hs : IsStableOrder (tbKey C h D) n ord) (hn : n < 2 ^ ℓ)
    (hΔn : Δ ≤ n) : (tbStatic G C h D hs).B * Δ ≤ 24 * n * ℓ :=
  C.static_B_mul_le h hn hΔn (tbStatic_bd_inj hs) (tbStatic_bd hs)

end Tables

section RunLoop

@[expose] public def tbRunBody : Stmt :=
  .seq (order74OpCells .add 151 144 143)
  (.seq (derefWordCell 151 0 149)
  (.seq (order74OpCells .eq 150 149 147)
  (.seq (order74OpCells .mul 148 148 150)
  (.seq (addConstCell 148 148 1)
  (.seq (copyWordCell 149 147)
  (.seq (order74OpCells .add 151 146 149)
  (.seq (storeWordDeref 148 151 0)
  (.seq (addConstCell 152 143 1)
  (.seq (subCells 152 152 148)
  (.seq (order74OpCells .add 151 145 149)
  (.seq (storeWordDeref 152 151 0)
  (.seq (addConstCell 143 143 1) (subConstCell 142 142 1)))))))))))))

public theorem tbRunBody_spec {w j t Db Sb Zb last run d e : ℕ} {m : Mem w}
    (lay : 153 ≤ Sb) (lay2 : Sb + d < Zb) (dbLow : 153 ≤ Db) (fits : Zb + d < 2 ^ w)
    (dbFit : Db + t < 2 ^ w)
    (_tFit : t + 1 < 2 ^ w) (dLt : d < 2 ^ w) (lastLt : last < 2 ^ w)
    (he : e = if d = last then 1 else 0) (runLe : run * e + 1 ≤ t + 1)
    (c142 : Holds m 142 (j + 1)) (c143 : Holds m 143 t) (c144 : Holds m 144 Db)
    (c145 : Holds m 145 Sb) (c146 : Holds m 146 Zb) (c147 : Holds m 147 last)
    (c148 : Holds m 148 run) (cd : Holds m (Db + t) d) :
    MemSpec tbRunBody m fun k m' ↦
      Holds m' 142 j ∧ Holds m' 143 (t + 1) ∧ Holds m' 147 d ∧ Holds m' 148 (run * e + 1) ∧
      Holds m' (Zb + d) (run * e + 1) ∧ Holds m' (Sb + d) (t + 1 - (run * e + 1)) ∧
      FrameOn (fun x ↦ x = 142 ∨ x = 143 ∨ (147 ≤ x ∧ x < 153) ∨ x = Zb + d ∨ x = Sb + d) m m' ∧
      k ≤ 100 := by
  have e1 : e ≤ 1 := by rw [he]; split <;> omega
  unfold tbRunBody
  mstep order74AddCells_spec c144 c143
  mstep derefWordCell_spec (off := 0) (p := Db + t) (by cell_read) (by vr_read cd)
  mstep dict74EqCells_spec (a := d) (b := last) (by cell_read [Holds]) (by cell_read [Holds])
    dLt lastLt he
  mstep order74MulCells_spec (a := run) (b := e) (by cell_read) (by cell_read)
  mstep addConstCell_spec (by cell_read)
  mstep copyWordCell_spec (by cell_read)
  mstep order74AddCells_spec (a := Zb) (b := d) (by cell_read) (by cell_read)
  mstep storeWordDeref_spec (off := 0) (p := Zb + d) (by cell_read) (by cell_read)
  mstep addConstCell_spec (a := t) (by cell_read)
  mstep subCells_spec (a := t + 1) (b := run * e + 1) (by cell_read) (by cell_read)
  mstep order74AddCells_spec (a := Sb) (b := d) (by cell_read) (by cell_read)
  mstep storeWordDeref_spec (off := 0) (p := Sb + d) (by cell_read) (by cell_read)
  mstep addConstCell_spec (a := t) (by cell_read)
  mlast subConstCell_spec (a := j + 1) (by cell_read)
  refine ⟨by cell_read [Holds], by cell_read [Holds], by cell_read [Holds], by cell_read [Holds],
    by cell_read [Holds], by cell_read [Holds], by vr_frame, by omega⟩

@[expose] public def TbRunInv {w : ℕ} (D : ℕ → ℕ) (N M Sb Zb : ℕ) (m0 : Mem w) (j : ℕ)
    (m : Mem w) : Prop :=
  j ≤ N ∧ Holds m 142 j ∧ Holds m 143 (N - j) ∧ Holds m 147 (tbRunLast D M (N - j)) ∧
  Holds m 148 (tbRunLen D (N - j)) ∧
  (∀ t < N - j, Holds m (Zb + D t) (tbEq D (N - j) (D t)) ∧
    Holds m (Sb + D t) (tbLt D (N - j) (D t))) ∧
  FrameOn (fun x ↦ x = 142 ∨ x = 143 ∨ (147 ≤ x ∧ x < 153) ∨ (Sb ≤ x ∧ x < Sb + M) ∨
    (Zb ≤ x ∧ x < Zb + M)) m0 m

public theorem tbRunStep {w : ℕ} {D : ℕ → ℕ} {N M Db Sb Zb : ℕ} {m0 : Mem w}
    (lay : 153 ≤ Sb) (lay2 : Sb + M ≤ Zb) (lay3 : Zb + M ≤ Db) (fits : Db + N < 2 ^ w)
    (mono : TbMono D N) (big : ∀ t < N, D t < M)
    (c144 : Holds m0 144 Db) (c145 : Holds m0 145 Sb) (c146 : Holds m0 146 Zb)
    (data : ∀ t < N, Holds m0 (Db + t) (D t))
    (j : ℕ) (m : Mem w) (inv : TbRunInv D N M Sb Zb m0 (j + 1) m) :
    MemSpec tbRunBody m fun k m' ↦ TbRunInv D N M Sb Zb m0 j m' ∧ k ≤ 100 := by
  obtain ⟨hj, c142, c143, c147, c148, cells, frame⟩ := inv
  generalize ht : N - (j + 1) = t at c143 c147 c148 cells
  have htN : t < N := by omega
  have nt : N - j = t + 1 := by omega
  obtain ⟨st1, st2⟩ := tbRun_step mono big htN
  have dM := big t htN
  have lastLt : tbRunLast D M t < 2 ^ w := by
    unfold tbRunLast; split
    · omega
    · have := big (t - 1) (by omega); omega
  have rd : ∀ a v, a < 2 ^ w → ¬ (a = 142 ∨ a = 143 ∨ (147 ≤ a ∧ a < 153) ∨
      (Sb ≤ a ∧ a < Sb + M) ∨ (Zb ≤ a ∧ a < Zb + M)) → Holds m0 a v → Holds m a v :=
    fun a v fa na h0 ↦ ldHolds_of_frame frame h0 fa na
  refine MemSpec.mono (tbRunBody_spec (j := j) (t := t) (d := D t) (last := tbRunLast D M t)
    (run := tbRunLen D t) (e := if D t = tbRunLast D M t then 1 else 0) lay (by omega) (by omega) (by omega)
    (by omega) (by omega) (by omega) lastLt rfl (by omega) c142 c143
    (rd _ _ (by omega) (by omega) c144) (rd _ _ (by omega) (by omega) c145)
    (rd _ _ (by omega) (by omega) c146) c147 c148 (rd _ _ (by omega) (by omega) (data t htN))) ?_
  rintro k m' ⟨d142, d143, d147, d148, dZ, dS, fr, cost⟩
  rw [st1] at d148 dZ dS
  rw [show t + 1 - tbEq D (t + 1) (D t) = tbLt D (t + 1) (D t) by omega] at dS
  refine ⟨⟨by omega, d142, by rw [nt]; exact d143, ?_, ?_, ?_, ?_⟩, cost⟩
  · rw [nt]
    simpa [tbRunLast] using d147
  · rw [nt]
    simpa [tbRunLen] using d148
  · rw [nt]
    intro t' ht'
    by_cases eq : D t' = D t
    · rw [eq]
      exact ⟨dZ, dS⟩
    · have tne : t' ≠ t := fun e ↦ eq (by rw [e])
      obtain ⟨o1, o2⟩ := cells t' (by omega)
      obtain ⟨e1, e2⟩ := tbRun_old mono htN (show t' < t by omega) eq
      have b1 := big t' (by omega)
      rw [e1, e2]
      have ne1 : D t' ≠ D t := eq
      exact ⟨ldHolds_of_frame fr o1 (by omega) (by omega),
        ldHolds_of_frame fr o2 (by omega) (by omega)⟩
  · exact frame.trans (fr.mono fun x hx ↦ by omega)

public theorem tbRunLoop_spec {w : ℕ} {D : ℕ → ℕ} {N M Db Sb Zb : ℕ} {m : Mem w}
    (lay : 153 ≤ Sb) (lay2 : Sb + M ≤ Zb) (lay3 : Zb + M ≤ Db) (fits : Db + N < 2 ^ w)
    (mono : TbMono D N) (big : ∀ t < N, D t < M)
    (c142 : Holds m 142 N) (c143 : Holds m 143 0) (c144 : Holds m 144 Db)
    (c145 : Holds m 145 Sb) (c146 : Holds m 146 Zb) (c147 : Holds m 147 M)
    (c148 : Holds m 148 0) (data : ∀ t < N, Holds m (Db + t) (D t)) :
    MemSpec (whileCell 142 tbRunBody) m fun k m' ↦
      (∀ t < N, Holds m' (Zb + D t) (tbEq D N (D t)) ∧ Holds m' (Sb + D t) (tbLt D N (D t))) ∧
      FrameOn (fun x ↦ x = 142 ∨ x = 143 ∨ (147 ≤ x ∧ x < 153) ∨ (Sb ≤ x ∧ x < Sb + M) ∨
        (Zb ≤ x ∧ x < Zb + M)) m m' ∧ k ≤ 104 * N + 3 := by
  refine MemSpec.mono (MemSpec.countdown_const (c := 100) (TbRunInv D N M Sb Zb m) (by omega)
    (fun i m' h ↦ ⟨by have := h.1; omega, h.2.1⟩)
    (fun j m' h ↦ tbRunStep lay lay2 lay3 fits mono big c144 c145 c146 data j m' h)
    (N := N) ⟨le_rfl, c142, by rw [Nat.sub_self]; exact c143,
      by rw [Nat.sub_self]; exact c147, by rw [Nat.sub_self]; exact c148,
      fun t ht ↦ by omega, FrameOn.refl _ _⟩) ?_
  rintro k m' ⟨⟨-, -, -, -, -, cells, fr⟩, hk⟩
  rw [Nat.sub_zero] at cells
  exact ⟨cells, fr, by omega⟩

end RunLoop

section RepLoop

@[expose] public def tbRepBody : Stmt :=
  .seq (derefWordCell 143 0 147)
  (.seq (storeWordDeref 147 144 0)
  (.seq (order74OpCells .add 148 146 147)
  (.seq (derefWordCell 148 0 149)
  (.seq (storeWordDeref 149 145 0)
  (.seq (addConstCell 143 143 1)
  (.seq (addConstCell 144 144 1)
  (.seq (addConstCell 145 145 1) (subConstCell 142 142 1))))))))

@[expose] public def TbRepInv {w : ℕ} (K Pb Ib Rb _Lb : ℕ) (st lst : ℕ → ℕ) (m0 : Mem w) (j : ℕ)
    (m : Mem w) : Prop :=
  j ≤ K ∧ Holds m 142 j ∧ Holds m 143 (Pb + (K - j)) ∧ Holds m 144 (Ib + (K - j)) ∧
  Holds m 145 (Rb + (K - j)) ∧
  (∀ q < K - j, Holds m (Ib + q) (st q) ∧ Holds m (Rb + q) (lst (st q))) ∧
  FrameOn (fun x ↦ (142 ≤ x ∧ x < 146) ∨ (147 ≤ x ∧ x < 150) ∨ (Ib ≤ x ∧ x < Ib + K) ∨ (Rb ≤ x ∧ x < Rb + K)) m0 m

public theorem tbRepStep {w K Pb Ib Rb Lb B : ℕ} {st lst : ℕ → ℕ} {m0 : Mem w}
    (lay : 150 ≤ Lb) (lay1 : Lb + B ≤ Rb) (lay2 : Rb + K ≤ Ib) (lay3 : Ib + K ≤ Pb)
    (fits : Pb + K < 2 ^ w)
    (stB : ∀ q < K, st q < B) (c146 : Holds m0 146 Lb)
    (pData : ∀ q < K, Holds m0 (Pb + q) (st q)) (lData : ∀ i < B, Holds m0 (Lb + i) (lst i))
    (j : ℕ) (m : Mem w) (inv : TbRepInv K Pb Ib Rb Lb st lst m0 (j + 1) m) :
    MemSpec tbRepBody m fun k m' ↦ TbRepInv K Pb Ib Rb Lb st lst m0 j m' ∧ k ≤ 80 := by
  obtain ⟨hj, c142, c143, c144, c145, cells, frame⟩ := inv
  generalize hq : K - (j + 1) = q at c143 c144 c145 cells
  have hqK : q < K := by omega
  have nq : K - j = q + 1 := by omega
  have sq := stB q hqK
  have rd : ∀ a v, a < 2 ^ w → ¬ ((142 ≤ a ∧ a < 146) ∨ (147 ≤ a ∧ a < 150) ∨ (Ib ≤ a ∧ a < Ib + K) ∨
      (Rb ≤ a ∧ a < Rb + K)) → Holds m0 a v → Holds m a v :=
    fun a v fa na h0 ↦ ldHolds_of_frame frame h0 fa na
  have rP := rd _ _ (by omega) (by omega) (pData q hqK)
  have rL := rd _ _ (by omega) (by omega) (lData (st q) sq)
  have r146 := rd _ _ (by omega) (by omega) c146
  unfold tbRepBody
  mstep derefWordCell_spec (off := 0) (p := Pb + q) c143 (by vr_read rP)
  mstep storeWordDeref_spec (off := 0) (p := Ib + q) (by cell_read) (by vr_read c144)
  mstep order74AddCells_spec (a := Lb) (b := st q) (by vr_read r146) (by cell_read)
  mstep derefWordCell_spec (off := 0) (p := Lb + st q) (by cell_read) (by vr_read rL)
  mstep storeWordDeref_spec (off := 0) (p := Rb + q) (by cell_read) (by vr_read c145)
  mstep addConstCell_spec (a := Pb + q) (by vr_read c143)
  mstep addConstCell_spec (a := Ib + q) (by vr_read c144)
  mstep addConstCell_spec (a := Rb + q) (by vr_read c145)
  mlast subConstCell_spec (a := j + 1) (by vr_read c142)
  refine ⟨⟨by omega, by vr_val, by rw [nq]; vr_val, by rw [nq]; vr_val, by rw [nq]; vr_val,
    ?_, ?_⟩, by omega⟩
  · rw [nq]
    intro q' hq'
    by_cases e : q' = q
    · subst e
      exact ⟨by vr_val, by vr_val⟩
    · obtain ⟨o1, o2⟩ := cells q' (by omega)
      exact ⟨by vr_read o1, by vr_read o2⟩
  · refine FrameOn.trans frame ?_
    vr_frame

public theorem tbRepLoop_spec {w K Pb Ib Rb Lb B : ℕ} {st lst : ℕ → ℕ} {m : Mem w}
    (lay : 150 ≤ Lb) (lay1 : Lb + B ≤ Rb) (lay2 : Rb + K ≤ Ib) (lay3 : Ib + K ≤ Pb)
    (fits : Pb + K < 2 ^ w)
    (stB : ∀ q < K, st q < B) (c142 : Holds m 142 K) (c143 : Holds m 143 Pb)
    (c144 : Holds m 144 Ib) (c145 : Holds m 145 Rb) (c146 : Holds m 146 Lb)
    (pData : ∀ q < K, Holds m (Pb + q) (st q)) (lData : ∀ i < B, Holds m (Lb + i) (lst i)) :
    MemSpec (whileCell 142 tbRepBody) m fun k m' ↦
      (∀ q < K, Holds m' (Ib + q) (st q) ∧ Holds m' (Rb + q) (lst (st q))) ∧
      FrameOn (fun x ↦ (142 ≤ x ∧ x < 146) ∨ (147 ≤ x ∧ x < 150) ∨ (Ib ≤ x ∧ x < Ib + K) ∨ (Rb ≤ x ∧ x < Rb + K))
        m m' ∧ k ≤ 84 * K + 3 := by
  refine MemSpec.mono (MemSpec.countdown_const (c := 80) (TbRepInv K Pb Ib Rb Lb st lst m)
    (by omega) (fun i m' h ↦ ⟨by have := h.1; omega, h.2.1⟩)
    (fun j m' h ↦ tbRepStep lay lay1 lay2 lay3 fits stB c146 pData lData j m' h)
    (N := K) ⟨le_rfl, c142, by rw [Nat.sub_self, Nat.add_zero]; exact c143,
      by rw [Nat.sub_self, Nat.add_zero]; exact c144, by rw [Nat.sub_self, Nat.add_zero]; exact c145,
      fun q hq ↦ by omega, FrameOn.refl _ _⟩) ?_
  rintro k m' ⟨⟨-, -, -, -, -, cells, fr⟩, hk⟩
  rw [Nat.sub_zero] at cells
  exact ⟨cells, fr, by omega⟩

end RepLoop

section Scan

@[expose] public def tbScanA : Stmt :=
  .seq (order74OpCells .add 155 144 143)
  (.seq (derefWordCell 155 0 148)
  (.seq (order74OpCells .add 155 155 dir74N)
  (.seq (order74OpCells .add 155 155 dir74N)
  (.seq (derefWordCell 155 0 149)
  (.seq (order74OpCells .eq 150 149 146)
  (.seq (addConstCell 145 145 1)
  (.seq (subCells 145 145 150)
  (.seq (copyWordCell 149 146) (subConstCell 151 145 1)))))))))

@[expose] public def tbScanB : Stmt :=
  .seq (order74OpCells .add 155 166 148)
  (.seq (derefWordCell 155 0 152)
  (.seq (order74OpCells .add 155 167 148)
  (.seq (derefWordCell 155 0 153)
  (.seq (order74OpCells .add 154 147 153) (order74OpCells .mul 154 154 153)))))

@[expose] public def tbScanC : Stmt :=
  .seq (order74OpCells .add 155 158 143) (.seq (storeWordDeref 148 155 0)
  (.seq (order74OpCells .add 155 162 143) (.seq (storeWordDeref 152 155 0)
  (.seq (order74OpCells .add 155 163 143) (.seq (storeWordDeref 151 155 0)
  (.seq (order74OpCells .add 155 159 148) (.seq (storeWordDeref 143 155 0)
  (.seq (order74OpCells .add 155 160 148) (.seq (storeWordDeref 151 155 0)
  (.seq (order74OpCells .add 155 156 148) (.seq (storeWordDeref 152 155 0)
  (.seq (order74OpCells .add 155 157 148) (.seq (storeWordDeref 154 155 0)
  (.seq (order74OpCells .add 155 165 151) (.seq (storeWordDeref 152 155 0)
  (.seq (order74OpCells .add 155 161 147) (.seq (storeWordDeref 148 155 0)
  (.seq (order74OpCells .add 155 164 147) (.seq (storeWordDeref 152 155 0)
  (.seq (order74OpCells .add 147 147 153)
  (.seq (addConstCell 143 143 1) (subConstCell 142 142 1))))))))))))))))))))))

@[expose] public def tbScanBody : Stmt := .seq tbScanA (.seq tbScanB tbScanC)

public theorem tbScanA_spec {w n out K last r v key e : ℕ} {m : Mem w}
    (lay : 256 ≤ out) (fits : out + r + n + n < 2 ^ w) (keyLt : key < 2 ^ w)
    (lastLt : last < 2 ^ w) (he : e = if key = last then 1 else 0) (eK : e ≤ K)
    (cN : Holds m dir74N n) (c143 : Holds m 143 r) (c144 : Holds m 144 out)
    (c145 : Holds m 145 K) (c146 : Holds m 146 last) (rv : Holds m (out + r) v)
    (rk : Holds m (out + r + n + n) key) :
    MemSpec tbScanA m fun c m' ↦
      Holds m' 145 (K + 1 - e) ∧ Holds m' 146 key ∧ Holds m' 148 v ∧ Holds m' 149 key ∧
      Holds m' 150 e ∧ Holds m' 151 (K - e) ∧
      FrameOn (fun x ↦ x = 145 ∨ x = 146 ∨ (148 ≤ x ∧ x < 152) ∨ x = 155) m m' ∧ c ≤ 80 := by
  have hN : dir74N = 193 := rfl
  have e1 : e ≤ 1 := by rw [he]; split <;> omega
  have hc : K + 1 - e - 1 = K - e := by omega
  unfold tbScanA
  mstep order74AddCells_spec c144 c143
  mstep derefWordCell_spec (off := 0) (p := out + r) (by cell_read) (by vr_read rv)
  mstep order74AddCells_spec (a := out + r) (b := n) (by cell_read) (by vr_read cN)
  mstep order74AddCells_spec (a := out + r + n) (b := n) (by cell_read) (by vr_read cN)
  mstep derefWordCell_spec (off := 0) (p := out + r + n + n) (by cell_read) (by vr_read rk)
  mstep dict74EqCells_spec (a := key) (b := last) (by vr_read) (by vr_read c146) keyLt lastLt he
  mstep addConstCell_spec (a := K) (by vr_read c145)
  mstep subCells_spec (a := K + 1) (b := e) (by cell_read) (by cell_read)
  mstep copyWordCell_spec (by cell_read)
  mlast subConstCell_spec (a := K + 1 - e) (by cell_read)
  refine ⟨by cell_read [Holds], by cell_read [Holds], by cell_read [Holds], by cell_read [Holds],
    by cell_read [Holds], by cell_read [Holds, hc], by vr_frame, by omega⟩

public theorem tbScanB_spec {w Rp Rb v bc p b : ℕ} {m : Mem w}
    (lay : 168 ≤ Rp) (lay2 : 168 ≤ Rb) (f1 : Rp + v < 2 ^ w) (f2 : Rb + v < 2 ^ w)
    (c147 : Holds m 147 bc) (c148 : Holds m 148 v) (c166 : Holds m 166 Rp)
    (c167 : Holds m 167 Rb) (rp : Holds m (Rp + v) p) (rb : Holds m (Rb + v) b) :
    MemSpec tbScanB m fun c m' ↦
      Holds m' 152 p ∧ Holds m' 153 b ∧ Holds m' 154 ((bc + b) * b) ∧
      FrameOn (fun x ↦ 152 ≤ x ∧ x < 156) m m' ∧ c ≤ 50 := by
  unfold tbScanB
  mstep order74AddCells_spec c166 c148
  mstep derefWordCell_spec (off := 0) (p := Rp + v) (by cell_read) (by vr_read rp)
  mstep order74AddCells_spec (a := Rb) (b := v) (by vr_read c167) (by vr_read c148)
  mstep derefWordCell_spec (off := 0) (p := Rb + v) (by cell_read) (by vr_read rb)
  mstep order74AddCells_spec (a := bc) (b := b) (by vr_read c147) (by cell_read)
  mlast order74MulCells_spec (a := bc + b) (b := b) (by cell_read) (by cell_read)
  refine ⟨by cell_read [Holds], by cell_read [Holds], by cell_read [Holds], by vr_frame,
    by omega⟩

public theorem tbScanC_spec {w n S16 R j r bc v g p b bix : ℕ} {m : Mem w}
    (lay : 168 ≤ S16) (lay1 : S16 + 20 * (n + 1) ≤ R) (fits : R + 13 * (n + 1) < 2 ^ w)
    (hr : r < n) (hv : v < n) (hg : g < n) (hbc : bc < n)
    (c142 : Holds m 142 (j + 1)) (c143 : Holds m 143 r) (c147 : Holds m 147 bc)
    (c148 : Holds m 148 v) (c151 : Holds m 151 g) (c152 : Holds m 152 p)
    (c153 : Holds m 153 b) (c154 : Holds m 154 bix)
    (c156 : Holds m 156 (S16 + (n + 1))) (c157 : Holds m 157 (S16 + 2 * (n + 1)))
    (c158 : Holds m 158 (S16 + 3 * (n + 1))) (c159 : Holds m 159 (S16 + 4 * (n + 1)))
    (c160 : Holds m 160 (S16 + 5 * (n + 1))) (c161 : Holds m 161 (S16 + 6 * (n + 1)))
    (c162 : Holds m 162 (R + 9 * (n + 1))) (c163 : Holds m 163 (R + 10 * (n + 1)))
    (c164 : Holds m 164 (R + 11 * (n + 1))) (c165 : Holds m 165 (R + 12 * (n + 1))) :
    MemSpec tbScanC m fun k m' ↦
      Holds m' (S16 + 3 * (n + 1) + r) v ∧ Holds m' (R + 9 * (n + 1) + r) p ∧
      Holds m' (R + 10 * (n + 1) + r) g ∧ Holds m' (S16 + 4 * (n + 1) + v) r ∧
      Holds m' (S16 + 5 * (n + 1) + v) g ∧ Holds m' (S16 + (n + 1) + v) p ∧
      Holds m' (S16 + 2 * (n + 1) + v) bix ∧ Holds m' (R + 12 * (n + 1) + g) p ∧
      Holds m' (S16 + 6 * (n + 1) + bc) v ∧ Holds m' (R + 11 * (n + 1) + bc) p ∧
      Holds m' 147 (bc + b) ∧ Holds m' 143 (r + 1) ∧ Holds m' 142 j ∧
      FrameOn (fun x ↦ x = 142 ∨ x = 143 ∨ x = 147 ∨ x = 155 ∨ x = S16 + 3 * (n + 1) + r ∨
        x = R + 9 * (n + 1) + r ∨ x = R + 10 * (n + 1) + r ∨ x = S16 + 4 * (n + 1) + v ∨
        x = S16 + 5 * (n + 1) + v ∨ x = S16 + (n + 1) + v ∨ x = S16 + 2 * (n + 1) + v ∨
        x = R + 12 * (n + 1) + g ∨ x = S16 + 6 * (n + 1) + bc ∨ x = R + 11 * (n + 1) + bc)
        m m' ∧ k ≤ 200 := by
  unfold tbScanC
  mstep order74AddCells_spec c158 c143
  mstep storeWordDeref_spec (off := 0) (p := S16 + 3 * (n + 1) + r) (by vr_read c148)
    (by cell_read)
  mstep order74AddCells_spec (a := R + 9 * (n + 1)) (b := r) (by vr_read c162) (by vr_read c143)
  mstep storeWordDeref_spec (off := 0) (p := R + 9 * (n + 1) + r) (by vr_read c152)
    (by cell_read)
  mstep order74AddCells_spec (a := R + 10 * (n + 1)) (b := r) (by vr_read c163)
    (by vr_read c143)
  mstep storeWordDeref_spec (off := 0) (p := R + 10 * (n + 1) + r) (by vr_read c151)
    (by cell_read)
  mstep order74AddCells_spec (a := S16 + 4 * (n + 1)) (b := v) (by vr_read c159)
    (by vr_read c148)
  mstep storeWordDeref_spec (off := 0) (p := S16 + 4 * (n + 1) + v) (by vr_read c143)
    (by cell_read)
  mstep order74AddCells_spec (a := S16 + 5 * (n + 1)) (b := v) (by vr_read c160)
    (by vr_read c148)
  mstep storeWordDeref_spec (off := 0) (p := S16 + 5 * (n + 1) + v) (by vr_read c151)
    (by cell_read)
  mstep order74AddCells_spec (a := S16 + (n + 1)) (b := v) (by vr_read c156) (by vr_read c148)
  mstep storeWordDeref_spec (off := 0) (p := S16 + (n + 1) + v) (by vr_read c152)
    (by cell_read)
  mstep order74AddCells_spec (a := S16 + 2 * (n + 1)) (b := v) (by vr_read c157)
    (by vr_read c148)
  mstep storeWordDeref_spec (off := 0) (p := S16 + 2 * (n + 1) + v) (by vr_read c154)
    (by cell_read)
  mstep order74AddCells_spec (a := R + 12 * (n + 1)) (b := g) (by vr_read c165)
    (by vr_read c151)
  mstep storeWordDeref_spec (off := 0) (p := R + 12 * (n + 1) + g) (by vr_read c152)
    (by cell_read)
  mstep order74AddCells_spec (a := S16 + 6 * (n + 1)) (b := bc) (by vr_read c161)
    (by vr_read c147)
  mstep storeWordDeref_spec (off := 0) (p := S16 + 6 * (n + 1) + bc) (by vr_read c148)
    (by cell_read)
  mstep order74AddCells_spec (a := R + 11 * (n + 1)) (b := bc) (by vr_read c164)
    (by vr_read c147)
  mstep storeWordDeref_spec (off := 0) (p := R + 11 * (n + 1) + bc) (by vr_read c152)
    (by cell_read)
  mstep order74AddCells_spec (a := bc) (b := b) (by vr_read c147) (by vr_read c153)
  mstep addConstCell_spec (a := r) (by vr_read c143)
  mlast subConstCell_spec (a := j + 1) (by vr_read c142)
  refine ⟨by vr_val, by vr_val, by vr_val, by vr_val, by vr_val, by vr_val, by vr_val, by vr_val,
    by vr_val, by vr_val, by vr_val, by vr_val, by vr_val, by vr_frame, by omega⟩

@[expose] public def TbScanInv {w : ℕ} (n S16 R L : ℕ) (ov ks pc : ℕ → ℕ) (br : ℕ → Bool)
    (m0 : Mem w) (j : ℕ) (m : Mem w) : Prop :=
  j ≤ n ∧ Holds m 142 j ∧ Holds m 143 (n - j) ∧ Holds m 145 (tbK ks n (n - j)) ∧
  Holds m 146 (tbLast ks L (n - j)) ∧ Holds m 147 (tbBc br (n - j)) ∧
  (∀ r < n - j, Holds m (S16 + 3 * (n + 1) + r) (ov r) ∧
    Holds m (R + 9 * (n + 1) + r) (pc (ov r)) ∧
    Holds m (R + 10 * (n + 1) + r) (tbDense ks n r) ∧ Holds m (S16 + 4 * (n + 1) + ov r) r ∧
    Holds m (S16 + 5 * (n + 1) + ov r) (tbDense ks n r) ∧
    Holds m (S16 + (n + 1) + ov r) (pc (ov r)) ∧
    Holds m (S16 + 2 * (n + 1) + ov r) (if br r then tbBc br r + 1 else 0) ∧
    Holds m (R + 12 * (n + 1) + tbDense ks n r) (pc (ov r))) ∧
  (∀ i < tbBc br (n - j),
    Holds m (S16 + 6 * (n + 1) + i) (ov (rankCutValue (tbBdSet br n) i)) ∧
    Holds m (R + 11 * (n + 1) + i) (pc (ov (rankCutValue (tbBdSet br n) i)))) ∧
  FrameOn (fun x ↦ x = 142 ∨ x = 143 ∨ (145 ≤ x ∧ x < 156) ∨
    (S16 + (n + 1) ≤ x ∧ x < S16 + 7 * (n + 1)) ∨ (R + 9 * (n + 1) ≤ x ∧ x < R + 13 * (n + 1)))
    m0 m

public structure TbScanPre {w : ℕ} (n S16 R out L : ℕ) (ov ks pc : ℕ → ℕ) (br : ℕ → Bool)
    (m0 : Mem w) : Prop where
  lay : 256 ≤ S16
  lay1 : S16 + 20 * (n + 1) ≤ R
  lay2 : R + 3 * (n + 1) ≤ out
  lay3 : out + 3 * n ≤ R + 9 * (n + 1)
  fits : R + 13 * (n + 1) < 2 ^ w
  mono : TbMono ks n
  big : ∀ r < n, ks r < L
  Lfit : L < 2 ^ w
  ovLt : ∀ r < n, ov r < n
  ovInj : ∀ r r', r < n → r' < n → ov r = ov r' → r = r'
  pcons : ∀ r r', r < n → r' < n → ks r = ks r' → pc (ov r) = pc (ov r')
  cN : Holds m0 dir74N n
  c144 : Holds m0 144 out
  c156 : Holds m0 156 (S16 + (n + 1))
  c157 : Holds m0 157 (S16 + 2 * (n + 1))
  c158 : Holds m0 158 (S16 + 3 * (n + 1))
  c159 : Holds m0 159 (S16 + 4 * (n + 1))
  c160 : Holds m0 160 (S16 + 5 * (n + 1))
  c161 : Holds m0 161 (S16 + 6 * (n + 1))
  c162 : Holds m0 162 (R + 9 * (n + 1))
  c163 : Holds m0 163 (R + 10 * (n + 1))
  c164 : Holds m0 164 (R + 11 * (n + 1))
  c165 : Holds m0 165 (R + 12 * (n + 1))
  c166 : Holds m0 166 R
  c167 : Holds m0 167 (R + (n + 1))
  data : ∀ r < n, Holds m0 (out + r) (ov r) ∧ Holds m0 (out + 2 * n + r) (ks r) ∧
    Holds m0 (R + (n + 1) + ov r) (if br r then 1 else 0)
  pdata : ∀ v < n, Holds m0 (R + v) (pc v)

public theorem tbScanStep {w n S16 R out L : ℕ} {ov ks pc : ℕ → ℕ} {br : ℕ → Bool}
    {m0 : Mem w} (pre : TbScanPre n S16 R out L ov ks pc br m0) (j : ℕ) (m : Mem w)
    (inv : TbScanInv n S16 R L ov ks pc br m0 (j + 1) m) :
    MemSpec tbScanBody m fun k m' ↦ TbScanInv n S16 R L ov ks pc br m0 j m' ∧ k ≤ 400 := by
  obtain ⟨lay, lay1, lay2, lay3, fits, mono, big, Lfit, ovLt, ovInj, pcons, cN, c144, c156, c157,
    c158, c159, c160, c161, c162, c163, c164, c165, c166, c167, data, pdata⟩ := pre
  obtain ⟨hj, c142, c143, c145, c146, c147, ranks, bds, frame⟩ := inv
  generalize ht : n - (j + 1) = t at c143 c145 c146 c147 ranks bds
  have htn : t < n := by omega
  have nt : n - j = t + 1 := by omega
  have hN : dir74N = 193 := rfl
  obtain ⟨eK, eq1⟩ := tbScan_step mono big htn
  generalize he : (if ks t = tbLast ks L t then 1 else 0) = e at eK eq1
  have e1 : e ≤ 1 := by rw [← he]; split <;> omega
  have hv := ovLt t htn
  have gLt : tbDense ks n t < n := lt_of_lt_of_le (tbDense_lt_card htn) tbCuts_card_le
  have bcLe := tbBc_le (bd := br) t
  have keyLt : ks t < 2 ^ w := by have := big t htn; omega
  have lastLt : tbLast ks L t < 2 ^ w := by
    unfold tbLast; split
    · exact Lfit
    · have := big (t - 1) (by omega); omega
  have rd : ∀ a v, a < 2 ^ w → ¬ (a = 142 ∨ a = 143 ∨ (145 ≤ a ∧ a < 156) ∨
      (S16 + (n + 1) ≤ a ∧ a < S16 + 7 * (n + 1)) ∨
      (R + 9 * (n + 1) ≤ a ∧ a < R + 13 * (n + 1))) → Holds m0 a v → Holds m a v :=
    fun a v fa na h0 ↦ ldHolds_of_frame frame h0 fa na
  obtain ⟨dv, dk, db⟩ := data t htn
  have rv := rd (out + t) _ (by omega) (by omega) dv
  have rk : Holds m (out + t + n + n) (ks t) := by
    have := rd (out + 2 * n + t) _ (by omega) (by omega) dk
    rwa [show out + 2 * n + t = out + t + n + n by ring] at this
  have rN := rd dir74N _ (by omega) (by omega) cN
  have r144 := rd 144 _ (by omega) (by omega) c144
  have hK : tbK ks n t - e = tbDense ks n t := by omega
  unfold tbScanBody
  refine MemSpec.bind (tbScanA_spec (n := n) (r := t) (v := ov t) (key := ks t)
    (last := tbLast ks L t) (K := tbK ks n t) (e := e) (by omega) (by omega) keyLt lastLt
    he.symm eK rN c143 r144 c145 c146 rv rk) ?_
  rintro k₁ m₁ ⟨a145, a146, a148, a149, a150, a151, fa, ka⟩
  rw [hK] at a151
  have ra : ∀ a v, a < 2 ^ w → ¬ (a = 145 ∨ a = 146 ∨ (148 ≤ a ∧ a < 152) ∨ a = 155) →
      Holds m a v → Holds m₁ a v := fun a v fa' na h0 ↦ ldHolds_of_frame fa h0 fa' na
  have rp := ra (R + ov t) _ (by omega) (by omega)
    (rd (R + ov t) _ (by omega) (by omega) (pdata (ov t) hv))
  have rb := ra (R + (n + 1) + ov t) _ (by omega) (by omega)
    (rd (R + (n + 1) + ov t) _ (by omega) (by omega) db)
  refine MemSpec.bind (tbScanB_spec (Rp := R) (Rb := R + (n + 1)) (v := ov t) (bc := tbBc br t)
    (by omega) (by omega) (by omega) (by omega)
    (ra 147 _ (by omega) (by omega) c147) a148
    (ra 166 _ (by omega) (by omega) (rd 166 _ (by omega) (by omega) c166))
    (ra 167 _ (by omega) (by omega) (rd 167 _ (by omega) (by omega) c167)) rp rb) ?_
  rintro k₂ m₂ ⟨b152, b153, b154, fb, kb⟩
  have rb2 : ∀ a v, a < 2 ^ w → ¬ (152 ≤ a ∧ a < 156) → Holds m₁ a v → Holds m₂ a v :=
    fun a v fa' na h0 ↦ ldHolds_of_frame fb h0 fa' na
  have r12 : ∀ a v, a < 2 ^ w → ¬ (a = 142 ∨ a = 143 ∨ (145 ≤ a ∧ a < 156) ∨
      (S16 + (n + 1) ≤ a ∧ a < S16 + 7 * (n + 1)) ∨
      (R + 9 * (n + 1) ≤ a ∧ a < R + 13 * (n + 1))) → Holds m0 a v → Holds m₂ a v :=
    fun a v fa' na h0 ↦ rb2 a v fa' (by omega) (ra a v fa' (by omega) (rd a v fa' na h0))
  refine MemSpec.mono (tbScanC_spec (n := n) (S16 := S16) (R := R) (j := j) (r := t)
    (bc := tbBc br t) (v := ov t) (g := tbDense ks n t) (p := pc (ov t))
    (b := if br t then 1 else 0) (by omega) lay1 fits htn hv gLt (by omega)
    (rb2 142 _ (by omega) (by omega) (ra 142 _ (by omega) (by omega) c142))
    (rb2 143 _ (by omega) (by omega) (ra 143 _ (by omega) (by omega) c143))
    (rb2 147 _ (by omega) (by omega) (ra 147 _ (by omega) (by omega) c147))
    (rb2 148 _ (by omega) (by omega) a148) (rb2 151 _ (by omega) (by omega) a151) b152 b153 b154
    (r12 156 _ (by omega) (by omega) c156) (r12 157 _ (by omega) (by omega) c157)
    (r12 158 _ (by omega) (by omega) c158) (r12 159 _ (by omega) (by omega) c159)
    (r12 160 _ (by omega) (by omega) c160) (r12 161 _ (by omega) (by omega) c161)
    (r12 162 _ (by omega) (by omega) c162) (r12 163 _ (by omega) (by omega) c163)
    (r12 164 _ (by omega) (by omega) c164) (r12 165 _ (by omega) (by omega) c165)) ?_
  rintro k₃ m₃ ⟨s1, s2, s3, s4, s5, s6, s7, s8, s9, s10, s147, s143, s142, fc, kc⟩
  have rc : ∀ a v, a < 2 ^ w → ¬ (a = 142 ∨ a = 143 ∨ a = 147 ∨ a = 155 ∨
      a = S16 + 3 * (n + 1) + t ∨ a = R + 9 * (n + 1) + t ∨ a = R + 10 * (n + 1) + t ∨
      a = S16 + 4 * (n + 1) + ov t ∨ a = S16 + 5 * (n + 1) + ov t ∨ a = S16 + (n + 1) + ov t ∨
      a = S16 + 2 * (n + 1) + ov t ∨ a = R + 12 * (n + 1) + tbDense ks n t ∨
      a = S16 + 6 * (n + 1) + tbBc br t ∨ a = R + 11 * (n + 1) + tbBc br t) →
      Holds m₂ a v → Holds m₃ a v := fun a v fa' na h0 ↦ ldHolds_of_frame fc h0 fa' na
  have tr : ∀ a v, a < 2 ^ w → ¬ (a = 142 ∨ a = 143 ∨ (145 ≤ a ∧ a < 156)) →
      ¬ (a = S16 + 3 * (n + 1) + t ∨ a = R + 9 * (n + 1) + t ∨ a = R + 10 * (n + 1) + t ∨
      a = S16 + 4 * (n + 1) + ov t ∨ a = S16 + 5 * (n + 1) + ov t ∨ a = S16 + (n + 1) + ov t ∨
      a = S16 + 2 * (n + 1) + ov t ∨ a = R + 12 * (n + 1) + tbDense ks n t ∨
      a = S16 + 6 * (n + 1) + tbBc br t ∨ a = R + 11 * (n + 1) + tbBc br t) →
      Holds m a v → Holds m₃ a v := fun a v fa' n1 n2 h0 ↦
    rc a v fa' (by omega) (rb2 a v fa' (by omega) (ra a v fa' (by omega) h0))
  have bcS : tbBc br (t + 1) = tbBc br t + (if br t then 1 else 0) := tbBc_succ t
  have bix : (tbBc br t + (if br t then 1 else 0)) * (if br t then 1 else 0) =
      if br t then tbBc br t + 1 else 0 := by split <;> simp
  rw [bix] at s7
  refine ⟨⟨by omega, s142, by rw [nt]; exact s143, ?_, ?_, ?_, ?_, ?_, ?_⟩, by omega⟩
  · rw [nt]
    have : tbK ks n (t + 1) = tbK ks n t + 1 - e := by
      rw [eq1]; simp [tbK]
    rw [this]
    exact rc 145 _ (by omega) (by omega) (rb2 145 _ (by omega) (by omega) a145)
  · rw [nt]
    have : tbLast ks L (t + 1) = ks t := by simp [tbLast]
    rw [this]
    exact rc 146 _ (by omega) (by omega) (rb2 146 _ (by omega) (by omega) a146)
  · rw [nt, bcS]
    exact s147
  · rw [nt]
    intro r' hr'
    by_cases er : r' = t
    · subst er
      exact ⟨s1, s2, s3, s4, s5, s6, s7, s8⟩
    · have hr't : r' < t := by omega
      obtain ⟨o1, o2, o3, o4, o5, o6, o7, o8⟩ := ranks r' hr't
      have ovr := ovLt r' (by omega)
      have ovne : ov r' ≠ ov t := fun e ↦ er (ovInj r' t (by omega) htn e)
      have gr : tbDense ks n r' < n :=
        lt_of_lt_of_le (tbDense_lt_card (by omega)) tbCuts_card_le
      refine ⟨tr _ _ (by omega) (by omega) (by omega) o1, tr _ _ (by omega) (by omega) (by omega) o2,
        tr _ _ (by omega) (by omega) (by omega) o3, tr _ _ (by omega) (by omega) (by omega) o4,
        tr _ _ (by omega) (by omega) (by omega) o5, tr _ _ (by omega) (by omega) (by omega) o6,
        tr _ _ (by omega) (by omega) (by omega) o7, ?_⟩
      by_cases eg : tbDense ks n r' = tbDense ks n t
      · rw [eg, pcons r' t (by omega) htn ((tbDense_eq_iff (by omega) htn).mp eg)]
        exact s8
      · exact tr _ _ (by omega) (by omega) (by omega) o8
  · rw [nt, bcS]
    intro i hi
    by_cases ei : i < tbBc br t
    · obtain ⟨o1, o2⟩ := bds i ei
      exact ⟨tr _ _ (by omega) (by omega) (by omega) o1, tr _ _ (by omega) (by omega) (by omega) o2⟩
    · have bt : br t = true := by
        by_contra nb
        rw [ite_eq_right nb] at hi
        omega
      have ie : i = tbBc br t := by rw [ite_eq_left bt] at hi; omega
      have mem : t ∈ tbBdSet br n := mem_filter.mpr ⟨mem_range.mpr htn, bt⟩
      have val : rankCutValue (tbBdSet br n) i = t := by
        rw [ie, ← tbBdSet_index htn bt, rankCutValue_rankCutIndex mem]
      rw [val, ie]
      exact ⟨s9, s10⟩
  · refine frame.trans (((fa.mono fun x hx ↦ by omega).trans (fb.mono fun x hx ↦ by omega)).trans
      (fc.mono fun x hx ↦ by omega))

public theorem tbScanLoop_spec {w n S16 R out L : ℕ} {ov ks pc : ℕ → ℕ} {br : ℕ → Bool}
    {m : Mem w} (pre : TbScanPre n S16 R out L ov ks pc br m)
    (c142 : Holds m 142 n) (c143 : Holds m 143 0) (c145 : Holds m 145 0) (c146 : Holds m 146 L)
    (c147 : Holds m 147 0) :
    MemSpec (whileCell 142 tbScanBody) m fun k m' ↦
      TbScanInv n S16 R L ov ks pc br m 0 m' ∧ k ≤ 404 * n + 3 := by
  refine MemSpec.mono (MemSpec.countdown_const (c := 400) (TbScanInv n S16 R L ov ks pc br m)
    (by have := pre.fits; have := pre.lay; have := pre.lay1; omega) (fun i m' h ↦ ⟨by have := h.1; have := pre.fits; omega, h.2.1⟩)
    (fun j m' h ↦ tbScanStep pre j m' h) (N := n)
    ⟨le_rfl, c142, by rw [Nat.sub_self]; exact c143, by rw [Nat.sub_self]; exact c145,
      by rw [Nat.sub_self]; exact c146, by rw [Nat.sub_self]; exact c147,
      fun r hr ↦ by omega, fun i hi ↦ by simp [tbBc] at hi, FrameOn.refl _ _⟩) ?_
  rintro k m' ⟨h, hk⟩
  exact ⟨h, by omega⟩

end Scan

section Phases

public theorem tbDir74_of_frame {w n Δ : ℕ} {W : ℕ → Prop} {m m' : Mem w} (d : Dir74 m n Δ)
    (f : FrameOn W m m') (fits : 256 ≤ 2 ^ w)
    (off : ∀ i, (192 ≤ i ∧ i < 197) ∨ (224 ≤ i ∧ i < 256) → ¬ W i) : Dir74 m' n Δ := by
  obtain ⟨dn, dc, ds, dd, db⟩ := d
  refine ⟨?_, ?_, ?_, ?_, fun r ↦ ?_⟩
  · rw [f.read (by unfold dir74N; omega) (off _ (by unfold dir74N; omega))]; exact dn
  · rw [f.read (by unfold dir74Clog; omega) (off _ (by unfold dir74Clog; omega))]; exact dc
  · rw [f.read (by unfold dir74Seg; omega) (off _ (by unfold dir74Seg; omega))]; exact ds
  · rw [f.read (by unfold dir74Delta; omega) (off _ (by unfold dir74Delta; omega))]; exact dd
  · have := r.index_lt
    unfold region74Count at this
    rw [f.read (by unfold dir74Base; omega) (off _ (by unfold dir74Base; omega))]
    exact db r

@[expose] public def tbSetup : Stmt :=
  .seq (addConstCell 176 (dir74Base .staticData) 16)
  (.seq (storeConstCell 0 178)
  (.seq (bumpCell 178 178 dir74Seg 27) (addConstCell 179 dir74N 1)))

public theorem tbSetup_spec {n Δ : ℕ} {m : Mem (wordWidth 96 n)} (dir : Dir74 m n Δ) :
    MemSpec tbSetup m fun k m' ↦ Holds m' 176 (regionBase n .staticData + 16) ∧
      Holds m' 178 (segBase n 27) ∧ Holds m' 179 (n + 1) ∧
      FrameOn (fun x ↦ x = 176 ∨ x = 178 ∨ x = 179) m m' ∧ k ≤ 60 := by
  obtain ⟨hR, h28, bB, big, -⟩ := ld_layout n
  have low := low_le_seg n
  have hN : dir74N = 193 := rfl
  have hSg : dir74Seg = 195 := rfl
  have hS : dir74Base .staticData = 227 := rfl
  obtain ⟨dN, -, dS, -, dB⟩ := id dir
  have dSt := dB .staticData
  obtain ⟨-, -, bS, -, -⟩ := static74_bases n
  unfold tbSetup
  mstep addConstCell_spec (by vr_read dSt)
  mstep storeConstCell_spec
  mstep bumpCell_spec (a := 0) (b := seg n) (by cell_read) (by vr_read dS)
  mlast addConstCell_spec (by vr_read dN)
  refine ⟨by vr_val, ?_, by vr_val, by vr_frame, by omega⟩
  rw [hR]
  vr_val

@[expose] public def tbPatchA : Stmt :=
  .seq (subCells 185 dir74N dir74N) (.seq (addConstCell 180 dir74N 1) (bumpCell 181 178 179 2))

@[expose] public def tbPatchB : Stmt :=
  .seq (copyWordCell dir74N 180) (.seq (bumpCell 181 178 179 1) (bumpCell 182 178 179 2))

@[expose] public def tbPatchC : Stmt :=
  .seq (derefWordCell 182 1 183)
  (.seq (storeConstCell 0 186)
  (.seq (order74OpCells .eq 184 183 186)
  (.seq (storeConstCell 1 186)
  (.seq (order74OpCells .eq 185 177 186)
  (.seq (order74OpCells .and 184 184 185)
  (.seq (bumpCell 187 178 179 1) (iteCell 184 skipStmt (storeWordDeref 186 187 0))))))))

@[expose] public def tbPatch : Stmt :=
  .seq tbPatchA (.seq (whileCell 180 ldClearBody) (.seq tbPatchB
    (.seq (whileCell 180 ldCountBody) tbPatchC)))

public theorem tbPatchA_spec {w n R : ℕ} {m : Mem w} (fits : R + 3 * (n + 1) < 2 ^ w)
    (lay : 256 ≤ R) (nCell : Holds m dir74N n) (c178 : Holds m 178 R)
    (c179 : Holds m 179 (n + 1)) :
    MemSpec tbPatchA m fun k m' ↦ Holds m' 185 0 ∧ Holds m' 180 (n + 1) ∧
      Holds m' 181 (R + 2 * (n + 1)) ∧ FrameOn (fun x ↦ x = 180 ∨ x = 181 ∨ x = 185) m m' ∧
      k ≤ 30 := by
  have hN : dir74N = 193 := rfl
  unfold tbPatchA
  mstep subCells_spec (a := n) (b := n) (by vr_read nCell) (by vr_read nCell)
  mstep addConstCell_spec (a := n) (by vr_read nCell)
  mlast bumpCell_spec (a := R) (b := n + 1) (by vr_read c178) (by vr_read c179)
  exact ⟨by vr_val, by vr_val, by vr_val, by vr_frame, by omega⟩

public theorem tbPatchB_spec {w n R : ℕ} {m : Mem w} (fits : R + 3 * (n + 1) < 2 ^ w)
    (lay : 256 ≤ R) (nCell : Holds m dir74N n) (c178 : Holds m 178 R)
    (c179 : Holds m 179 (n + 1)) :
    MemSpec tbPatchB m fun k m' ↦ Holds m' 180 n ∧ Holds m' 181 (R + (n + 1)) ∧
      Holds m' 182 (R + 2 * (n + 1)) ∧ FrameOn (fun x ↦ 180 ≤ x ∧ x < 183) m m' ∧ k ≤ 30 := by
  have hN : dir74N = 193 := rfl
  unfold tbPatchB
  mstep copyWordCell_spec (by vr_read nCell)
  mstep bumpCell_spec (a := R) (b := n + 1) (by vr_read c178) (by vr_read c179)
  mlast bumpCell_spec (a := R) (b := n + 1) (by vr_read c178) (by vr_read c179)
  exact ⟨by vr_val, by vr_val, by vr_val, by vr_frame, by omega⟩

public theorem tbPatchC_spec {w n R K cnt y : ℕ} {m : Mem w} (fits : R + 3 * (n + 1) < 2 ^ w)
    (lay : 256 ≤ R) (cntLt : cnt < 2 ^ w) (kLt : K < 2 ^ w)
    (c177 : Holds m 177 K) (c178 : Holds m 178 R) (c179 : Holds m 179 (n + 1))
    (c182 : Holds m 182 (R + 2 * (n + 1))) (cntCell : Holds m (R + 2 * (n + 1) + 1) cnt)
    (old : Holds m (R + (n + 1)) y) :
    MemSpec tbPatchC m fun k m' ↦
      Holds m' (R + (n + 1)) (if decide (cnt = 0) && decide (K = 1) then 1 else y) ∧
      FrameOn (fun x ↦ (183 ≤ x ∧ x < 188) ∨ x = R + (n + 1)) m m' ∧ k ≤ 100 := by
  unfold tbPatchC
  mstep derefWordCell_spec (off := 1) (p := R + 2 * (n + 1)) c182 (by vr_read cntCell)
  mstep storeConstCell_spec
  mstep order74OpCells_spec (op := .eq) (by cell_read) (by cell_read)
    (evalWordBinary_eq_ofNat (w := w) (a := cnt) (b := 0) cntLt (by omega))
  mstep storeConstCell_spec
  mstep order74OpCells_spec (op := .eq) (by vr_read c177) (by cell_read)
    (evalWordBinary_eq_ofNat (w := w) (a := K) (b := 1) kLt (by omega))
  mstep order74OpCells_spec (op := .and) (by cell_read) (by cell_read)
    (evalWordBinary_and_bitWord w _ _)
  mstep bumpCell_spec (a := R) (b := n + 1) (by vr_read c178) (by vr_read c179)
  refine MemSpec.mono (ldCondStore_spec (x := 1) (y := y) (p := R + (n + 1))
    (c := decide (cnt = 0) && decide (K = 1)) (by cell_read) (by vr_val)
    (by vr_val) (by vr_read old) (by omega) (by omega) (by omega) (by omega)) ?_
  rintro k m' ⟨rfl, hk⟩
  refine ⟨by vr_val, by vr_frame, by omega⟩

public theorem tbPatch_spec {w n K R : ℕ} {m : Mem w} {braw : Fin n → Bool} (hn : 0 < n)
    (lay : 256 ≤ R) (fits : R + 3 * (n + 1) < 2 ^ w) (hK : K ≤ n)
    (nCell : Holds m dir74N n) (c177 : Holds m 177 K) (c178 : Holds m 178 R)
    (c179 : Holds m 179 (n + 1))
    (bArr : ∀ v : Fin n, Holds m (R + (n + 1) + v) (if braw v then 1 else 0)) :
    MemSpec tbPatch m fun k m' ↦
      (∀ v : Fin n, Holds m' (R + (n + 1) + v)
        (if (decide ((univ.filter fun u ↦ braw u = true).card = 0) && decide (K = 1) &&
          decide ((v : ℕ) = 0)) || braw v then 1 else 0)) ∧
      FrameOn (fun x ↦ (180 ≤ x ∧ x < 188) ∨ (R + (n + 1) ≤ x ∧ x < R + 3 * (n + 1))) m m' ∧
      k ≤ 100 * n + 300 := by
  have hN : dir74N = 193 := rfl
  unfold tbPatch
  refine MemSpec.bind (tbPatchA_spec fits lay nCell c178 c179) ?_
  rintro k₁ m₁ ⟨a185, a180, a181, fa, ka⟩
  refine MemSpec.bind (ldClearLoop_spec (N := n + 1) (Cb := R + 2 * (n + 1)) (by omega)
    (by omega) a185 a180 a181) ?_
  rintro k₂ m₂ ⟨clr, fb, kb⟩
  have W2 : ∀ a v, a < 2 ^ w → ¬ (180 ≤ a ∧ a < 182) → (a < R + 2 * (n + 1) ∨
      R + 2 * (n + 1) + (n + 1) ≤ a) → a ≠ 185 → Holds m a v → Holds m₂ a v :=
    fun a v fa' n1 n2 n3 h0 ↦ ldHolds_of_frame fb (ldHolds_of_frame fa h0 fa' (by omega)) fa'
      (by omega)
  refine MemSpec.bind (tbPatchB_spec fits lay (W2 _ _ (by omega) (by omega) (by omega) (by omega)
    nCell) (W2 _ _ (by omega) (by omega) (by omega) (by omega) c178)
    (W2 _ _ (by omega) (by omega) (by omega) (by omega) c179)) ?_
  rintro k₃ m₃ ⟨c180, c181, c182, fc, kc⟩
  have W3 : ∀ a v, a < 2 ^ w → ¬ (180 ≤ a ∧ a < 183) → Holds m₂ a v → Holds m₃ a v :=
    fun a v fa' n1 h0 ↦ ldHolds_of_frame fc h0 fa' n1
  refine MemSpec.bind (ldCountLoop_spec (n := n) (Db := R + (n + 1)) (Cb := R + 2 * (n + 1))
    (f := fun v ↦ if braw v then 1 else 0) (by omega) (by omega) (by omega)
    (fun v ↦ by split <;> omega)
    (fun v ↦ W3 _ _ (by omega) (by omega)
      (W2 _ _ (by omega) (by omega) (by omega) (by omega) (bArr v)))
    (fun d hd ↦ W3 _ _ (by omega) (by omega) (clr d (by omega))) c180 c181 c182) ?_
  rintro k₄ m₄ ⟨cnt, fd, kd⟩
  have W4 : ∀ a v, a < 2 ^ w → ¬ ((180 ≤ a ∧ a < 182) ∨ (183 ≤ a ∧ a < 186) ∨
      (R + 2 * (n + 1) ≤ a ∧ a < R + 2 * (n + 1) + n + 1)) → Holds m₃ a v → Holds m₄ a v :=
    fun a v fa' n1 h0 ↦ ldHolds_of_frame fd h0 fa' n1
  have all : ∀ a v, a < 2 ^ w → a ≠ 185 → ¬ (180 ≤ a ∧ a < 186) →
      (a < R + 2 * (n + 1) ∨ R + 3 * (n + 1) ≤ a) → Holds m a v → Holds m₄ a v :=
    fun a v fa' n0 n1 n2 h0 ↦ W4 a v fa' (by omega) (W3 a v fa' (by omega)
      (W2 a v fa' (by omega) (by omega) n0 h0))
  have v0 := bArr ⟨0, hn⟩
  simp only [Nat.add_zero] at v0
  have cntEq1 : cntEq (fun v ↦ if braw v then 1 else 0) 1 =
      (univ.filter fun u ↦ braw u = true).card := by
    unfold cntEq
    congr 1
    ext u
    simp only [mem_filter, mem_univ, true_and]
    split <;> simp_all
  have cntLe := cntEq_le (fun v ↦ if braw v then 1 else 0) 1
  refine MemSpec.mono (tbPatchC_spec (K := K) (cnt := (univ.filter fun u ↦ braw u = true).card)
    (y := if braw ⟨0, hn⟩ then 1 else 0) fits lay (by omega) (by omega)
    (all _ _ (by omega) (by omega) (by omega) (by omega) c177)
    (all _ _ (by omega) (by omega) (by omega) (by omega) c178)
    (all _ _ (by omega) (by omega) (by omega) (by omega) c179)
    (W4 _ _ (by omega) (by omega) c182) (by rw [← cntEq1]; exact cnt 1 (by omega))
    (all _ _ (by omega) (by omega) (by omega) (by omega) v0)) ?_
  rintro k₅ m₅ ⟨b0, fe, ke⟩
  generalize hc : (decide ((univ.filter fun u ↦ braw u = true).card = 0) && decide (K = 1)) = c
    at b0
  refine ⟨fun v ↦ ?_, ?_, by omega⟩
  · by_cases hv : (v : ℕ) = 0
    · have e : v = ⟨0, hn⟩ := Fin.ext hv
      subst e
      have addr : R + (n + 1) + ((⟨0, hn⟩ : Fin n) : ℕ) = R + (n + 1) := by simp
      have dz : decide (((⟨0, hn⟩ : Fin n) : ℕ) = 0) = true := by simp
      rw [addr, dz, Bool.and_true]
      cases c
      · rw [ite_eq_right Bool.false_ne_true] at b0
        rw [Bool.false_or]
        exact b0
      · rw [ite_eq_left rfl] at b0
        rw [Bool.true_or, ite_eq_left rfl]
        exact b0
    · have keep : Holds m₄ (R + (n + 1) + v) (if braw v then 1 else 0) :=
        all _ _ (by omega) (by omega) (by omega) (by omega) (bArr v)
      have e : (c && decide ((v : ℕ) = 0)) = false := by simp [hv]
      rw [e, Bool.false_or]
      exact ldHolds_of_frame fe keep (by omega) (by omega)
  · refine ((((fa.mono fun x hx ↦ by omega).trans (fb.mono fun x hx ↦ by omega)).trans
      (fc.mono fun x hx ↦ by omega)).trans (fd.mono fun x hx ↦ by omega)).trans
      (fe.mono fun x hx ↦ by omega)

@[expose] public def tbOut (n : ℕ) : ℕ := segBase n 27 + 3 * (n + 1) + 2 * n + 6

@[expose] public def tbSortSetup : Stmt :=
  .seq (copyWordCell dir74N 128)
  (.seq (copyWordCell dir74N 129)
  (.seq (copyWordCell 178 130)
  (.seq (bumpCell 131 (dir74Base .bfsWork) 179 2)
  (.seq (addConstCell 131 131 48)
  (.seq (storeConstCell 0 132)
  (.seq (bumpCell 132 132 dir74Clog 3)
  (.seq (addConstCell 132 132 2)
  (.seq (bumpCell 133 178 179 3)
  (.seq (addConstCell 133 133 1)
  (.seq (bumpCell 134 133 dir74N 1)
  (.seq (addConstCell 134 134 3)
  (.seq (bumpCell 135 134 dir74N 1) (addConstCell 135 135 2)))))))))))))

public theorem tbSortSetup_spec {w n R B4 ℓ : ℕ} {m : Mem w}
    (fits : R + 13 * (n + 1) < 2 ^ w) (lay : 256 ≤ R) (_b4 : B4 + 2 * (n + 1) + 48 < 2 ^ w)
    (_lfit : 3 * ℓ + 2 < 2 ^ w) (nCell : Holds m dir74N n) (lCell : Holds m dir74Clog ℓ)
    (bCell : Holds m (dir74Base .bfsWork) B4) (c178 : Holds m 178 R)
    (c179 : Holds m 179 (n + 1)) :
    MemSpec tbSortSetup m fun k m' ↦
      Holds m' 128 n ∧ Holds m' 129 n ∧ Holds m' 130 R ∧ Holds m' 131 (B4 + 2 * (n + 1) + 48) ∧
      Holds m' 132 (3 * ℓ + 2) ∧ Holds m' 133 (R + 3 * (n + 1) + 1) ∧
      Holds m' 134 (R + 3 * (n + 1) + 1 + n + 3) ∧
      Holds m' 135 (R + 3 * (n + 1) + 1 + n + 3 + n + 2) ∧
      FrameOn (fun x ↦ 128 ≤ x ∧ x < 136) m m' ∧ k ≤ 150 := by
  have hN : dir74N = 193 := rfl
  have hL : dir74Clog = 194 := rfl
  have hB : dir74Base .bfsWork = 228 := rfl
  unfold tbSortSetup
  mstep copyWordCell_spec (by vr_read nCell)
  mstep copyWordCell_spec (by vr_read nCell)
  mstep copyWordCell_spec (by vr_read c178)
  mstep bumpCell_spec (a := B4) (b := n + 1) (by vr_read bCell) (by vr_read c179)
  mstep addConstCell_spec (by cell_read)
  mstep storeConstCell_spec
  mstep bumpCell_spec (a := 0) (b := ℓ) (by cell_read) (by vr_read lCell)
  mstep addConstCell_spec (by cell_read)
  mstep bumpCell_spec (a := R) (b := n + 1) (by vr_read c178) (by vr_read c179)
  mstep addConstCell_spec (by cell_read)
  mstep bumpCell_spec (a := R + 3 * (n + 1) + 1) (b := n) (by cell_read) (by vr_read nCell)
  mstep addConstCell_spec (by cell_read)
  mstep bumpCell_spec (a := R + 3 * (n + 1) + 1 + n + 3) (b := n) (by cell_read)
    (by vr_read nCell)
  mlast addConstCell_spec (by cell_read)
  exact ⟨by vr_val, by vr_val, by vr_val, by vr_val, by vr_val, by vr_val, by vr_val, by vr_val,
    by vr_frame, by omega⟩

public theorem tbSort_spec {w n R B4 ℓ : ℕ} {hi lo : ℕ → ℕ} {m : Mem w}
    (fits : R + 13 * (n + 1) < 2 ^ w) (lay : 256 ≤ R) (b4lay : 256 ≤ B4)
    (b4 : B4 + 2 * (n + 1) + 48 + n < R) (digits : 3 * ℓ + 2 ≤ w)
    (keysFit : ∀ i, i < n → (hi i * n + lo i) * n + i < 2 ^ (3 * ℓ + 2))
    (nCell : Holds m dir74N n) (lCell : Holds m dir74Clog ℓ)
    (bCell : Holds m (dir74Base .bfsWork) B4) (c178 : Holds m 178 R)
    (c179 : Holds m 179 (n + 1))
    (hiVals : ∀ i, i < n → Holds m (R + i) (hi i))
    (loVals : ∀ i, i < n → Holds m (B4 + 2 * (n + 1) + 48 + i) (lo i)) :
    MemSpec (.seq tbSortSetup (order74SortProgram 128)) m fun k m' ↦
      ∃ ord : List ℕ, IsStableOrder (fun i ↦ hi i * n + lo i) n ord ∧
        (∀ r < n, Holds m' (R + 3 * (n + 1) + 2 * n + 6 + r) (ord.getD r 0) ∧
          Holds m' (R + 3 * (n + 1) + 2 * n + 6 + 2 * n + r)
            (hi (ord.getD r 0) * n + lo (ord.getD r 0))) ∧
        Holds m' 135 (R + 3 * (n + 1) + 2 * n + 6) ∧
        FrameOn (fun x ↦ (128 ≤ x ∧ x < 142) ∨ (R + 3 * (n + 1) ≤ x ∧ x < R + 9 * (n + 1)))
          m m' ∧ k ≤ 229 * (n + 1) * (3 * ℓ + 3) + 200 := by
  have lw : 3 * ℓ + 2 < 2 ^ w := lt_of_lt_of_le (Nat.lt_two_pow_self) (Nat.pow_le_pow_right
    (by norm_num) digits)
  refine MemSpec.bind (tbSortSetup_spec fits lay (by omega) lw nCell lCell bCell c178 c179) ?_
  rintro k₁ m₁ ⟨s128, s129, s130, s131, s132, s133, s134, s135, f₁, k₁le⟩
  have rd : ∀ a v, a < 2 ^ w → ¬ (128 ≤ a ∧ a < 136) → Holds m a v → Holds m₁ a v :=
    fun a v fa na h0 ↦ ldHolds_of_frame f₁ h0 fa na
  refine MemSpec.mono (order74Sort_spec (C := 128) (k := n) (s := n) (A := R)
    (B := B4 + 2 * (n + 1) + 48) (R := 3 * ℓ + 2) (a := R + 3 * (n + 1) + 1)
    (b := R + 3 * (n + 1) + 1 + n + 3) (out := R + 3 * (n + 1) + 1 + n + 3 + n + 2) (hi := hi)
    (lo := lo) (by omega) (by omega) (by omega) (by omega) (by omega) (by omega) (by omega) digits
    keysFit s128 s129 s130 s131 s132 s133 s134 s135
    (fun i hi' ↦ rd _ _ (by omega) (by omega) (hiVals i hi'))
    (fun i hi' ↦ rd _ _ (by omega) (by omega) (loVals i hi'))) ?_
  rintro k₂ m₂ ⟨ord, hord, outs, same, frame, k₂le⟩
  have len := ord74_length hord.1
  refine ⟨ord, hord, fun r hr ↦ ?_, ?_, ?_, ?_⟩
  · obtain ⟨o1, -, o3⟩ := outs r (by omega)
    rw [List.getD_eq_getElem _ _ (by omega)]
    refine ⟨?_, ?_⟩
    · rw [show R + 3 * (n + 1) + 2 * n + 6 + r = R + 3 * (n + 1) + 1 + n + 3 + n + 2 + r by ring]
      exact o1
    · rw [show R + 3 * (n + 1) + 2 * n + 6 + 2 * n + r =
        R + 3 * (n + 1) + 1 + n + 3 + n + 2 + 2 * n + r by ring]
      exact o3
  · have := same.read (i := 135) (by omega) (by omega) (by omega)
    rw [Holds, this, show R + 3 * (n + 1) + 2 * n + 6 = R + 3 * (n + 1) + 1 + n + 3 + n + 2 by
      ring]
    exact s135
  · intro i fi ni
    by_cases lo136 : i < 136
    · rw [same.read fi (by omega) lo136]
      exact f₁ i fi (by omega)
    · rw [frame i fi (by omega) (by omega) (by omega)]
      exact f₁ i fi (by omega)
  · have : (20 * n + 23) * (3 * ℓ + 2) + 186 * n + 41 ≤ 229 * (n + 1) * (3 * ℓ + 3) := by
      nlinarith
    omega

@[expose] public def tbScanSetup : Stmt :=
  .seq (copyWordCell dir74N 142)
  (.seq (storeConstCell 0 143)
  (.seq (copyWordCell 135 144)
  (.seq (storeConstCell 0 145)
  (.seq (order74OpCells .mul 146 dir74N dir74N)
  (.seq (storeConstCell 0 147)
  (.seq (bumpCell 156 176 179 1)
  (.seq (bumpCell 157 176 179 2)
  (.seq (bumpCell 158 176 179 3)
  (.seq (bumpCell 159 176 179 4)
  (.seq (bumpCell 160 176 179 5)
  (.seq (bumpCell 161 176 179 6)
  (.seq (bumpCell 162 178 179 9)
  (.seq (bumpCell 163 178 179 10)
  (.seq (bumpCell 164 178 179 11)
  (.seq (bumpCell 165 178 179 12)
  (.seq (copyWordCell 178 166) (bumpCell 167 178 179 1)))))))))))))))))

@[expose] public def tbScanFinish : Stmt := .seq (copyWordCell 147 187) (copyWordCell 145 188)

public theorem tbScanSetup_spec {w n S16 R out : ℕ} {m : Mem w} (lay : 256 ≤ S16)
    (lay1 : S16 + 20 * (n + 1) ≤ R) (fits : R + 13 * (n + 1) < 2 ^ w) (_nn : n * n < 2 ^ w)
    (_outLt : out < 2 ^ w) (nCell : Holds m dir74N n) (c135 : Holds m 135 out)
    (c176 : Holds m 176 S16) (c178 : Holds m 178 R) (c179 : Holds m 179 (n + 1)) :
    MemSpec tbScanSetup m fun k m' ↦
      Holds m' 142 n ∧ Holds m' 143 0 ∧ Holds m' 144 out ∧ Holds m' 145 0 ∧
      Holds m' 146 (n * n) ∧ Holds m' 147 0 ∧
      Holds m' 156 (S16 + (n + 1)) ∧ Holds m' 157 (S16 + 2 * (n + 1)) ∧
      Holds m' 158 (S16 + 3 * (n + 1)) ∧ Holds m' 159 (S16 + 4 * (n + 1)) ∧
      Holds m' 160 (S16 + 5 * (n + 1)) ∧ Holds m' 161 (S16 + 6 * (n + 1)) ∧
      Holds m' 162 (R + 9 * (n + 1)) ∧ Holds m' 163 (R + 10 * (n + 1)) ∧
      Holds m' 164 (R + 11 * (n + 1)) ∧ Holds m' 165 (R + 12 * (n + 1)) ∧
      Holds m' 166 R ∧ Holds m' 167 (R + (n + 1)) ∧
      FrameOn (fun x ↦ 142 ≤ x ∧ x < 168) m m' ∧ k ≤ 300 := by
  have hN : dir74N = 193 := rfl
  unfold tbScanSetup
  mstep copyWordCell_spec (by vr_read nCell)
  mstep storeConstCell_spec
  mstep copyWordCell_spec (by vr_read c135)
  mstep storeConstCell_spec
  mstep order74MulCells_spec (a := n) (b := n) (by vr_read nCell) (by vr_read nCell)
  mstep storeConstCell_spec
  mstep bumpCell_spec (a := S16) (b := n + 1) (by vr_read c176) (by vr_read c179)
  mstep bumpCell_spec (a := S16) (b := n + 1) (by vr_read c176) (by vr_read c179)
  mstep bumpCell_spec (a := S16) (b := n + 1) (by vr_read c176) (by vr_read c179)
  mstep bumpCell_spec (a := S16) (b := n + 1) (by vr_read c176) (by vr_read c179)
  mstep bumpCell_spec (a := S16) (b := n + 1) (by vr_read c176) (by vr_read c179)
  mstep bumpCell_spec (a := S16) (b := n + 1) (by vr_read c176) (by vr_read c179)
  mstep bumpCell_spec (a := R) (b := n + 1) (by vr_read c178) (by vr_read c179)
  mstep bumpCell_spec (a := R) (b := n + 1) (by vr_read c178) (by vr_read c179)
  mstep bumpCell_spec (a := R) (b := n + 1) (by vr_read c178) (by vr_read c179)
  mstep bumpCell_spec (a := R) (b := n + 1) (by vr_read c178) (by vr_read c179)
  mstep copyWordCell_spec (by vr_read c178)
  mlast bumpCell_spec (a := R) (b := n + 1) (by vr_read c178) (by vr_read c179)
  exact ⟨by vr_val, by vr_val, by vr_val, by vr_val, by vr_val, by vr_val, by vr_val, by vr_val,
    by vr_val, by vr_val, by vr_val, by vr_val, by vr_val, by vr_val, by vr_val, by vr_val,
    by vr_val, by vr_val, by vr_frame, by omega⟩

public theorem tbMid_spec {w n S16 R out : ℕ} {ov ks pc : ℕ → ℕ} {br : ℕ → Bool} {m : Mem w}
    (hn : 0 < n) (lay : 256 ≤ S16) (lay1 : S16 + 20 * (n + 1) ≤ R)
    (lay2 : R + 3 * (n + 1) ≤ out) (lay3 : out + 3 * n ≤ R + 9 * (n + 1))
    (fits : R + 13 * (n + 1) < 2 ^ w) (nn : n * n < 2 ^ w)
    (mono : TbMono ks n) (big : ∀ r < n, ks r < n * n) (ovLt : ∀ r < n, ov r < n)
    (ovInj : ∀ r r', r < n → r' < n → ov r = ov r' → r = r')
    (pcons : ∀ r r', r < n → r' < n → ks r = ks r' → pc (ov r) = pc (ov r'))
    (nCell : Holds m dir74N n) (c135 : Holds m 135 out) (c176 : Holds m 176 S16)
    (c178 : Holds m 178 R) (c179 : Holds m 179 (n + 1))
    (data : ∀ r < n, Holds m (out + r) (ov r) ∧ Holds m (out + 2 * n + r) (ks r) ∧
      Holds m (R + (n + 1) + ov r) (if br r then 1 else 0))
    (pdata : ∀ v < n, Holds m (R + v) (pc v)) :
    MemSpec (.seq tbScanSetup (.seq (whileCell 142 tbScanBody) tbScanFinish)) m fun k m' ↦
      (∀ r < n, Holds m' (S16 + 3 * (n + 1) + r) (ov r) ∧
        Holds m' (R + 9 * (n + 1) + r) (pc (ov r)) ∧
        Holds m' (R + 10 * (n + 1) + r) (tbDense ks n r) ∧
        Holds m' (S16 + 4 * (n + 1) + ov r) r ∧
        Holds m' (S16 + 5 * (n + 1) + ov r) (tbDense ks n r) ∧
        Holds m' (S16 + (n + 1) + ov r) (pc (ov r)) ∧
        Holds m' (S16 + 2 * (n + 1) + ov r) (if br r then tbBc br r + 1 else 0) ∧
        Holds m' (R + 12 * (n + 1) + tbDense ks n r) (pc (ov r))) ∧
      (∀ i < tbBc br n,
        Holds m' (S16 + 6 * (n + 1) + i) (ov (rankCutValue (tbBdSet br n) i)) ∧
        Holds m' (R + 11 * (n + 1) + i) (pc (ov (rankCutValue (tbBdSet br n) i)))) ∧
      Holds m' 187 (tbBc br n) ∧ Holds m' 188 (tbCuts ks n).card ∧
      FrameOn (fun x ↦ (142 ≤ x ∧ x < 168) ∨ (187 ≤ x ∧ x < 189) ∨
        (S16 + (n + 1) ≤ x ∧ x < S16 + 7 * (n + 1)) ∨
        (R + 9 * (n + 1) ≤ x ∧ x < R + 13 * (n + 1))) m m' ∧
      k ≤ 404 * n + 400 := by
  have hN : dir74N = 193 := rfl
  refine MemSpec.bind (tbScanSetup_spec lay lay1 fits nn (by omega) nCell c135 c176 c178 c179) ?_
  rintro k₁ m₁ ⟨s142, s143, s144, s145, s146, s147, s156, s157, s158, s159, s160, s161, s162,
    s163, s164, s165, s166, s167, f₁, k₁le⟩
  have rd : ∀ a v, a < 2 ^ w → ¬ (142 ≤ a ∧ a < 168) → Holds m a v → Holds m₁ a v :=
    fun a v fa na h0 ↦ ldHolds_of_frame f₁ h0 fa na
  have pre : TbScanPre n S16 R out (n * n) ov ks pc br m₁ :=
    ⟨lay, lay1, lay2, lay3, fits, mono, big, nn, ovLt, ovInj, pcons,
      rd _ _ (by omega) (by omega) nCell, s144, s156, s157, s158, s159, s160, s161, s162, s163,
      s164, s165, s166, s167, fun r hr ↦ ⟨rd _ _ (by omega) (by omega) (data r hr).1,
        rd _ _ (by omega) (by omega) (data r hr).2.1,
        rd _ _ (by have := ovLt r hr; omega) (by have := ovLt r hr; omega) (data r hr).2.2⟩,
      fun v hv ↦ rd _ _ (by omega) (by omega) (pdata v hv)⟩
  refine MemSpec.bind (tbScanLoop_spec pre s142 s143 s145 s146 s147) ?_
  rintro k₂ m₂ ⟨inv, k₂le⟩
  obtain ⟨-, -, -, i145, -, i147, ranks, bds, f₂⟩ := inv
  rw [Nat.sub_zero] at i145 i147 ranks bds
  unfold tbScanFinish
  mstep copyWordCell_spec (by vr_read i147)
  mlast copyWordCell_spec (by vr_read i145)
  have hG : tbK ks n n = (tbCuts ks n).card := by
    unfold tbK
    rw [ite_eq_right (by omega)]
    exact tbDense_last mono hn
  refine ⟨fun r hr ↦ ?_, fun i hi ↦ ?_, by vr_val, by rw [← hG]; vr_val, ?_, by omega⟩
  · obtain ⟨o1, o2, o3, o4, o5, o6, o7, o8⟩ := ranks r hr
    have := ovLt r hr
    have gl : tbDense ks n r < n := lt_of_lt_of_le (tbDense_lt_card hr) tbCuts_card_le
    have bl := tbBc_le (bd := br) r
    exact ⟨by vr_read o1, by vr_read o2, by vr_read o3, by vr_read o4, by vr_read o5,
      by vr_read o6, by vr_read o7, by vr_read o8⟩
  · obtain ⟨o1, o2⟩ := bds i hi
    have := tbBc_le (bd := br) n
    exact ⟨by vr_read o1, by vr_read o2⟩
  · refine (f₁.mono fun x hx ↦ by omega).trans ((f₂.mono fun x hx ↦ by omega).trans ?_)
    vr_frame

@[expose] public def tbRunPhase (nCell dbm sk zk : ℕ) : Stmt :=
  .seq (copyWordCell nCell 142)
  (.seq (storeConstCell 0 143)
  (.seq (bumpCell 144 178 179 dbm)
  (.seq (bumpCell 145 176 179 sk)
  (.seq (bumpCell 146 176 179 zk)
  (.seq (copyWordCell dir74N 147)
  (.seq (storeConstCell 0 148) (whileCell 142 tbRunBody)))))))

public theorem tbRunPhase_spec {w n N S16 R Db Sb Zb nCell dbm sk zk : ℕ} {D : ℕ → ℕ}
    {m : Mem w} (eDb : R + dbm * (n + 1) = Db) (eSb : S16 + sk * (n + 1) = Sb)
    (eZb : S16 + zk * (n + 1) = Zb) (lay : 256 ≤ Sb) (lay2 : Sb + n ≤ Zb) (lay3 : Zb + n ≤ Db)
    (fits : Db + N < 2 ^ w) (ncl : 168 ≤ nCell) (ncl2 : nCell < 256) (hdbm : dbm ≤ 20)
    (hsk : sk ≤ 20) (hzk : zk ≤ 20)
    (mono : TbMono D N) (big : ∀ t < N, D t < n)
    (nCell' : Holds m dir74N n) (cN : Holds m nCell N) (c176 : Holds m 176 S16)
    (c178 : Holds m 178 R) (c179 : Holds m 179 (n + 1))
    (data : ∀ t < N, Holds m (Db + t) (D t)) :
    MemSpec (tbRunPhase nCell dbm sk zk) m fun k m' ↦
      (∀ t < N, Holds m' (Zb + D t) (tbEq D N (D t)) ∧ Holds m' (Sb + D t) (tbLt D N (D t))) ∧
      FrameOn (fun x ↦ (142 ≤ x ∧ x < 153) ∨ (Sb ≤ x ∧ x < Sb + n) ∨ (Zb ≤ x ∧ x < Zb + n))
        m m' ∧ k ≤ 104 * N + 100 := by
  have hN : dir74N = 193 := rfl
  unfold tbRunPhase
  mstep copyWordCell_spec (by vr_read cN)
  mstep storeConstCell_spec
  mstep bumpCell_spec (a := R) (b := n + 1) (by vr_read c178) (by vr_read c179)
  mstep bumpCell_spec (a := S16) (b := n + 1) (by vr_read c176) (by vr_read c179)
  mstep bumpCell_spec (a := S16) (b := n + 1) (by vr_read c176) (by vr_read c179)
  mstep copyWordCell_spec (by vr_read nCell')
  mstep storeConstCell_spec
  have h144 : Holds (cellUpdate (cellUpdate (cellUpdate (cellUpdate (cellUpdate (cellUpdate
      (cellUpdate m 142 (.word (BitVec.ofNat w N))) 143 (.word (BitVec.ofNat w 0)))
      144 (.word (BitVec.ofNat w (R + dbm * (n + 1))))) 145
      (.word (BitVec.ofNat w (S16 + sk * (n + 1))))) 146
      (.word (BitVec.ofNat w (S16 + zk * (n + 1))))) 147 (.word (BitVec.ofNat w n))) 148
      (.word (BitVec.ofNat w 0))) 144 Db := by
    rw [← eDb]; vr_val
  have h145 : Holds (cellUpdate (cellUpdate (cellUpdate (cellUpdate (cellUpdate (cellUpdate
      (cellUpdate m 142 (.word (BitVec.ofNat w N))) 143 (.word (BitVec.ofNat w 0)))
      144 (.word (BitVec.ofNat w (R + dbm * (n + 1))))) 145
      (.word (BitVec.ofNat w (S16 + sk * (n + 1))))) 146
      (.word (BitVec.ofNat w (S16 + zk * (n + 1))))) 147 (.word (BitVec.ofNat w n))) 148
      (.word (BitVec.ofNat w 0))) 145 Sb := by
    rw [← eSb]; vr_val
  have h146 : Holds (cellUpdate (cellUpdate (cellUpdate (cellUpdate (cellUpdate (cellUpdate
      (cellUpdate m 142 (.word (BitVec.ofNat w N))) 143 (.word (BitVec.ofNat w 0)))
      144 (.word (BitVec.ofNat w (R + dbm * (n + 1))))) 145
      (.word (BitVec.ofNat w (S16 + sk * (n + 1))))) 146
      (.word (BitVec.ofNat w (S16 + zk * (n + 1))))) 147 (.word (BitVec.ofNat w n))) 148
      (.word (BitVec.ofNat w 0))) 146 Zb := by
    rw [← eZb]; vr_val
  refine MemSpec.mono (tbRunLoop_spec (D := D) (N := N) (M := n) (by omega) (by omega) lay3 fits mono big
    (by vr_val) (by vr_val) h144 h145 h146 (by vr_val) (by vr_val)
    (fun t ht ↦ by vr_read (data t ht))) ?_
  rintro k m' ⟨cells, fr, hk⟩
  refine ⟨cells, ?_, by omega⟩
  refine FrameOn.trans ?_ (fr.mono fun x hx ↦ by omega)
  vr_frame

@[expose] public def tbRepPhase : Stmt :=
  .seq (copyWordCell 177 142)
  (.seq (bumpCell 143 176 179 13)
  (.seq (bumpCell 144 176 179 10)
  (.seq (bumpCell 145 176 179 9)
  (.seq (bumpCell 146 176 179 6) (whileCell 142 tbRepBody)))))

public theorem tbRepPhase_spec {w n S16 K B : ℕ} {st lst : ℕ → ℕ} {m : Mem w}
    (lay : 256 ≤ S16) (fits : S16 + 20 * (n + 1) < 2 ^ w) (hK : K ≤ n) (hB : B ≤ n)
    (stB : ∀ q < K, st q < B)
    (c176 : Holds m 176 S16) (c177 : Holds m 177 K) (c179 : Holds m 179 (n + 1))
    (pData : ∀ q < K, Holds m (S16 + 13 * (n + 1) + q) (st q))
    (lData : ∀ i < B, Holds m (S16 + 6 * (n + 1) + i) (lst i)) :
    MemSpec tbRepPhase m fun k m' ↦
      (∀ q < K, Holds m' (S16 + 10 * (n + 1) + q) (st q) ∧
        Holds m' (S16 + 9 * (n + 1) + q) (lst (st q))) ∧
      FrameOn (fun x ↦ (142 ≤ x ∧ x < 150) ∨ (S16 + 9 * (n + 1) ≤ x ∧ x < S16 + 11 * (n + 1)))
        m m' ∧ k ≤ 84 * K + 100 := by
  unfold tbRepPhase
  mstep copyWordCell_spec (by vr_read c177)
  mstep bumpCell_spec (a := S16) (b := n + 1) (by vr_read c176) (by vr_read c179)
  mstep bumpCell_spec (a := S16) (b := n + 1) (by vr_read c176) (by vr_read c179)
  mstep bumpCell_spec (a := S16) (b := n + 1) (by vr_read c176) (by vr_read c179)
  mstep bumpCell_spec (a := S16) (b := n + 1) (by vr_read c176) (by vr_read c179)
  refine MemSpec.mono (tbRepLoop_spec (K := K) (B := B) (Pb := S16 + 13 * (n + 1))
    (Ib := S16 + 10 * (n + 1)) (Rb := S16 + 9 * (n + 1)) (Lb := S16 + 6 * (n + 1)) (st := st)
    (lst := lst) (by omega) (by omega) (by omega) (by omega) (by omega) stB (by vr_val)
    (by vr_val) (by vr_val) (by vr_val) (by vr_val) (fun q hq ↦ by vr_read (pData q hq))
    (fun i hi ↦ by vr_read (lData i hi))) ?_
  rintro k m' ⟨cells, fr, hk⟩
  refine ⟨cells, ?_, by omega⟩
  refine FrameOn.trans ?_ (fr.mono fun x hx ↦ by omega)
  vr_frame

@[expose] public def tbDirWrite : Stmt :=
  .seq (copyWordCell 177 dir74Pieces) (.seq (copyWordCell 187 dir74Bd)
    (copyWordCell 188 dir74Groups))

public theorem tbDirWrite_spec {w K B G : ℕ} {m : Mem w} (fits : 256 ≤ 2 ^ w)
    (c177 : Holds m 177 K) (c187 : Holds m 187 B) (c188 : Holds m 188 G) :
    MemSpec tbDirWrite m fun k m' ↦ Holds m' dir74Pieces K ∧ Holds m' dir74Bd B ∧
      Holds m' dir74Groups G ∧ FrameOn (fun x ↦ 204 ≤ x ∧ x < 207) m m' ∧ k ≤ 20 := by
  have h1 : dir74Pieces = 204 := rfl
  have h2 : dir74Bd = 205 := rfl
  have h3 : dir74Groups = 206 := rfl
  unfold tbDirWrite
  mstep copyWordCell_spec (by vr_read c177)
  mstep copyWordCell_spec (by vr_read c187)
  mlast copyWordCell_spec (by vr_read c188)
  exact ⟨by vr_read, by vr_read, by vr_read, by vr_frame, by omega⟩

@[expose] public def tbTail : Stmt :=
  .seq (tbRunPhase dir74N 9 7 8) (.seq (tbRunPhase 187 11 13 14) (.seq (tbRunPhase 188 12 15 16)
  (.seq (tbRunPhase dir74N 10 17 18) (.seq tbRepPhase tbDirWrite))))

public theorem tbTail_spec {w n S16 R K B G : ℕ} {D1 D2 D3 D4 lst : ℕ → ℕ} {m : Mem w}
    (lay : 256 ≤ S16) (lay1 : S16 + 20 * (n + 1) ≤ R) (fits : R + 13 * (n + 1) < 2 ^ w)
    (hK : K ≤ n) (hB : B ≤ n) (hG : G ≤ n)
    (m1 : TbMono D1 n) (m2 : TbMono D2 B) (m3 : TbMono D3 G) (m4 : TbMono D4 n)
    (b1 : ∀ t < n, D1 t < n) (b2 : ∀ t < B, D2 t < n) (b3 : ∀ t < G, D3 t < n)
    (b4 : ∀ t < n, D4 t < n) (cover2 : ∀ q < K, ∃ t < B, D2 t = q)
    (nCell : Holds m dir74N n) (c176 : Holds m 176 S16) (c177 : Holds m 177 K)
    (c178 : Holds m 178 R) (c179 : Holds m 179 (n + 1)) (c187 : Holds m 187 B)
    (c188 : Holds m 188 G)
    (a1 : ∀ t < n, Holds m (R + 9 * (n + 1) + t) (D1 t))
    (a2 : ∀ t < B, Holds m (R + 11 * (n + 1) + t) (D2 t))
    (a3 : ∀ t < G, Holds m (R + 12 * (n + 1) + t) (D3 t))
    (a4 : ∀ t < n, Holds m (R + 10 * (n + 1) + t) (D4 t))
    (lData : ∀ i < B, Holds m (S16 + 6 * (n + 1) + i) (lst i)) :
    MemSpec tbTail m fun k m' ↦
      (∀ t < n, Holds m' (S16 + 8 * (n + 1) + D1 t) (tbEq D1 n (D1 t)) ∧
        Holds m' (S16 + 7 * (n + 1) + D1 t) (tbLt D1 n (D1 t))) ∧
      (∀ t < B, Holds m' (S16 + 14 * (n + 1) + D2 t) (tbEq D2 B (D2 t)) ∧
        Holds m' (S16 + 13 * (n + 1) + D2 t) (tbLt D2 B (D2 t))) ∧
      (∀ t < G, Holds m' (S16 + 16 * (n + 1) + D3 t) (tbEq D3 G (D3 t)) ∧
        Holds m' (S16 + 15 * (n + 1) + D3 t) (tbLt D3 G (D3 t))) ∧
      (∀ t < n, Holds m' (S16 + 18 * (n + 1) + D4 t) (tbEq D4 n (D4 t)) ∧
        Holds m' (S16 + 17 * (n + 1) + D4 t) (tbLt D4 n (D4 t))) ∧
      (∀ q < K, Holds m' (S16 + 10 * (n + 1) + q) (tbLt D2 B q) ∧
        Holds m' (S16 + 9 * (n + 1) + q) (lst (tbLt D2 B q))) ∧
      Holds m' dir74Pieces K ∧ Holds m' dir74Bd B ∧ Holds m' dir74Groups G ∧
      FrameOn (fun x ↦ (142 ≤ x ∧ x < 153) ∨ (204 ≤ x ∧ x < 207) ∨
        (S16 + 7 * (n + 1) ≤ x ∧ x < S16 + 11 * (n + 1)) ∨
        (S16 + 13 * (n + 1) ≤ x ∧ x < S16 + 19 * (n + 1))) m m' ∧
      k ≤ 104 * (2 * n + B + G) + 84 * K + 1000 := by
  have hN : dir74N = 193 := rfl
  have w256 : 256 ≤ 2 ^ w := by omega
  unfold tbTail

  refine MemSpec.bind (tbRunPhase_spec (N := n) (D := D1) (Db := R + 9 * (n + 1))
    (Sb := S16 + 7 * (n + 1)) (Zb := S16 + 8 * (n + 1)) rfl rfl rfl (by omega) (by omega)
    (by omega) (by omega) (by omega) (by omega) (by norm_num) (by norm_num) (by norm_num) m1 b1
    nCell nCell c176 c178 c179 a1) ?_
  rintro k₁ m₁ ⟨r1, f₁, k₁le⟩
  have t1 : ∀ a v, a < 2 ^ w → ¬ ((142 ≤ a ∧ a < 153) ∨ (204 ≤ a ∧ a < 207) ∨
      (S16 + 7 * (n + 1) ≤ a ∧ a < S16 + 11 * (n + 1)) ∨
      (S16 + 13 * (n + 1) ≤ a ∧ a < S16 + 19 * (n + 1))) → Holds m a v → Holds m₁ a v :=
    fun a v fa na h0 ↦ ldHolds_of_frame f₁ h0 fa (by omega)

  refine MemSpec.bind (tbRunPhase_spec (N := B) (D := D2) (Db := R + 11 * (n + 1))
    (Sb := S16 + 13 * (n + 1)) (Zb := S16 + 14 * (n + 1)) rfl rfl rfl (by omega) (by omega)
    (by omega) (by omega) (by omega) (by omega) (by norm_num) (by norm_num) (by norm_num) m2 b2
    (t1 _ _ (by omega) (by omega) nCell) (t1 _ _ (by omega) (by omega) c187)
    (t1 _ _ (by omega) (by omega) c176) (t1 _ _ (by omega) (by omega) c178)
    (t1 _ _ (by omega) (by omega) c179)
    (fun t ht ↦ t1 _ _ (by omega) (by omega) (a2 t ht))) ?_
  rintro k₂ m₂ ⟨r2, f₂, k₂le⟩
  have t2 : ∀ a v, a < 2 ^ w → ¬ ((142 ≤ a ∧ a < 153) ∨ (204 ≤ a ∧ a < 207) ∨
      (S16 + 7 * (n + 1) ≤ a ∧ a < S16 + 11 * (n + 1)) ∨
      (S16 + 13 * (n + 1) ≤ a ∧ a < S16 + 19 * (n + 1))) → Holds m a v → Holds m₂ a v :=
    fun a v fa na h0 ↦ ldHolds_of_frame f₂ (t1 a v fa na h0) fa (by omega)

  refine MemSpec.bind (tbRunPhase_spec (N := G) (D := D3) (Db := R + 12 * (n + 1))
    (Sb := S16 + 15 * (n + 1)) (Zb := S16 + 16 * (n + 1)) rfl rfl rfl (by omega) (by omega)
    (by omega) (by omega) (by omega) (by omega) (by norm_num) (by norm_num) (by norm_num) m3 b3
    (t2 _ _ (by omega) (by omega) nCell) (t2 _ _ (by omega) (by omega) c188)
    (t2 _ _ (by omega) (by omega) c176) (t2 _ _ (by omega) (by omega) c178)
    (t2 _ _ (by omega) (by omega) c179)
    (fun t ht ↦ t2 _ _ (by omega) (by omega) (a3 t ht))) ?_
  rintro k₃ m₃ ⟨r3, f₃, k₃le⟩
  have t3 : ∀ a v, a < 2 ^ w → ¬ ((142 ≤ a ∧ a < 153) ∨ (204 ≤ a ∧ a < 207) ∨
      (S16 + 7 * (n + 1) ≤ a ∧ a < S16 + 11 * (n + 1)) ∨
      (S16 + 13 * (n + 1) ≤ a ∧ a < S16 + 19 * (n + 1))) → Holds m a v → Holds m₃ a v :=
    fun a v fa na h0 ↦ ldHolds_of_frame f₃ (t2 a v fa na h0) fa (by omega)

  refine MemSpec.bind (tbRunPhase_spec (N := n) (D := D4) (Db := R + 10 * (n + 1))
    (Sb := S16 + 17 * (n + 1)) (Zb := S16 + 18 * (n + 1)) rfl rfl rfl (by omega) (by omega)
    (by omega) (by omega) (by omega) (by omega) (by norm_num) (by norm_num) (by norm_num) m4 b4
    (t3 _ _ (by omega) (by omega) nCell) (t3 _ _ (by omega) (by omega) nCell)
    (t3 _ _ (by omega) (by omega) c176) (t3 _ _ (by omega) (by omega) c178)
    (t3 _ _ (by omega) (by omega) c179)
    (fun t ht ↦ t3 _ _ (by omega) (by omega) (a4 t ht))) ?_
  rintro k₄ m₄ ⟨r4, f₄, k₄le⟩
  have t4 : ∀ a v, a < 2 ^ w → ¬ ((142 ≤ a ∧ a < 153) ∨ (204 ≤ a ∧ a < 207) ∨
      (S16 + 7 * (n + 1) ≤ a ∧ a < S16 + 11 * (n + 1)) ∨
      (S16 + 13 * (n + 1) ≤ a ∧ a < S16 + 19 * (n + 1))) → Holds m a v → Holds m₄ a v :=
    fun a v fa na h0 ↦ ldHolds_of_frame f₄ (t3 a v fa na h0) fa (by omega)

  have st : ∀ q < K, Holds m₄ (S16 + 13 * (n + 1) + q) (tbLt D2 B q) := by
    intro q hq
    obtain ⟨t, ht, e⟩ := cover2 q hq
    have h := (r2 t ht).2
    rw [e] at h
    have bq : q < n := by have := b2 t ht; omega
    exact ldHolds_of_frame f₄ (ldHolds_of_frame f₃ h (by omega) (by omega)) (by omega) (by omega)
  have stB : ∀ q < K, tbLt D2 B q < B := by
    intro q hq
    obtain ⟨t, ht, e⟩ := cover2 q hq
    have := (tbLt_iff (d := q) m2 ht).not.mpr (by omega)
    omega
  refine MemSpec.bind (tbRepPhase_spec (st := fun q ↦ tbLt D2 B q) (lst := lst) lay (by omega)
    hK hB stB (t4 _ _ (by omega) (by omega) c176) (t4 _ _ (by omega) (by omega) c177)
    (t4 _ _ (by omega) (by omega) c179) st
    (fun i hi ↦ t4 _ _ (by omega) (by omega) (lData i hi))) ?_
  rintro k₅ m₅ ⟨rp, f₅, k₅le⟩
  refine MemSpec.mono (tbDirWrite_spec (K := K) (B := B) (G := G) w256
    (ldHolds_of_frame f₅ (t4 _ _ (by omega) (by omega) c177) (by omega) (by omega))
    (ldHolds_of_frame f₅ (t4 _ _ (by omega) (by omega) c187) (by omega) (by omega))
    (ldHolds_of_frame f₅ (t4 _ _ (by omega) (by omega) c188) (by omega) (by omega))) ?_
  rintro k₆ m₆ ⟨d1, d2, d3, f₆, k₆le⟩
  have h6 : ∀ a v, a < 2 ^ w → ¬ (204 ≤ a ∧ a < 207) → Holds m₅ a v → Holds m₆ a v :=
    fun a v fa na h0 ↦ ldHolds_of_frame f₆ h0 fa na
  have h5 : ∀ a v, a < 2 ^ w → ¬ (142 ≤ a ∧ a < 150) →
      ¬ (S16 + 9 * (n + 1) ≤ a ∧ a < S16 + 11 * (n + 1)) → ¬ (204 ≤ a ∧ a < 207) →
      Holds m₄ a v → Holds m₆ a v :=
    fun a v fa n1 n2 n3 h0 ↦ h6 a v fa n3 (ldHolds_of_frame f₅ h0 fa (by omega))
  refine ⟨fun t ht ↦ ?_, fun t ht ↦ ?_, fun t ht ↦ ?_, fun t ht ↦ ?_, fun q hq ↦ ?_, d1, d2, d3,
    ?_, by omega⟩
  · have := b1 t ht
    obtain ⟨o1, o2⟩ := r1 t ht
    have p1 : ∀ a v, a < 2 ^ w → (S16 + 7 * (n + 1) ≤ a ∧ a < S16 + 9 * (n + 1)) →
        Holds m₁ a v → Holds m₆ a v := fun a v fa ha h0 ↦
      h5 a v fa (by omega) (by omega) (by omega) (ldHolds_of_frame f₄ (ldHolds_of_frame f₃
        (ldHolds_of_frame f₂ h0 fa (by omega)) fa (by omega)) fa (by omega))
    exact ⟨p1 _ _ (by omega) (by omega) o1, p1 _ _ (by omega) (by omega) o2⟩
  · have := b2 t ht
    obtain ⟨o1, o2⟩ := r2 t ht
    have p2 : ∀ a v, a < 2 ^ w → (S16 + 13 * (n + 1) ≤ a ∧ a < S16 + 15 * (n + 1)) →
        Holds m₂ a v → Holds m₆ a v := fun a v fa ha h0 ↦
      h5 a v fa (by omega) (by omega) (by omega) (ldHolds_of_frame f₄ (ldHolds_of_frame f₃
        h0 fa (by omega)) fa (by omega))
    exact ⟨p2 _ _ (by omega) (by omega) o1, p2 _ _ (by omega) (by omega) o2⟩
  · have := b3 t ht
    obtain ⟨o1, o2⟩ := r3 t ht
    have p3 : ∀ a v, a < 2 ^ w → (S16 + 15 * (n + 1) ≤ a ∧ a < S16 + 17 * (n + 1)) →
        Holds m₃ a v → Holds m₆ a v := fun a v fa ha h0 ↦
      h5 a v fa (by omega) (by omega) (by omega) (ldHolds_of_frame f₄ h0 fa (by omega))
    exact ⟨p3 _ _ (by omega) (by omega) o1, p3 _ _ (by omega) (by omega) o2⟩
  · have := b4 t ht
    obtain ⟨o1, o2⟩ := r4 t ht
    exact ⟨h5 _ _ (by omega) (by omega) (by omega) (by omega) o1,
      h5 _ _ (by omega) (by omega) (by omega) (by omega) o2⟩
  · obtain ⟨o1, o2⟩ := rp q hq
    exact ⟨h6 _ _ (by omega) (by omega) o1, h6 _ _ (by omega) (by omega) o2⟩
  · refine ((((((f₁.mono fun x hx ↦ by omega).trans (f₂.mono fun x hx ↦ by omega)).trans
      (f₃.mono fun x hx ↦ by omega)).trans (f₄.mono fun x hx ↦ by omega)).trans
      (f₅.mono fun x hx ↦ by omega)).trans (f₆.mono fun x hx ↦ by omega))

end Phases

section Main

@[expose] public def tbFront : Stmt :=
  .seq tbSetup (.seq tbPatch (.seq tbSortSetup (order74SortProgram 128)))

@[expose] public def tbMid : Stmt := .seq tbScanSetup (.seq (whileCell 142 tbScanBody) tbScanFinish)

@[expose] public def ldd74Tables : Stmt := .seq tbFront (.seq tbMid tbTail)

@[expose] public def Ldd74TablesFrame (n : ℕ) (x : ℕ) : Prop :=
  (128 ≤ x ∧ x < 192) ∨ (204 ≤ x ∧ x < 207) ∨
    (regionBase n .staticData + stVec n 1 ≤ x ∧ x < regionBase n .staticData + stVec n 11) ∨
    (regionBase n .staticData + stVec n 13 ≤ x ∧ x < regionBase n .staticData + stVec n 19) ∨
    (segBase n 27 + (n + 1) ≤ x ∧ x < segBase n 27 + 13 * (n + 1))

public structure Ldd74StaticAt {w : ℕ} (m : Mem w) {n : ℕ} (L : StaticData74 n) : Prop where
  pieceOf : ∀ v : Fin n, Holds m (regionBase n .staticData + stVec n 1 + v) (L.pieceOf v)
  bdIdx : ∀ v : Fin n, Holds m (regionBase n .staticData + stVec n 2 + v) (L.bdIndexSucc v)
  member : ∀ i : Fin n, Holds m (regionBase n .staticData + stVec n 3 + i) (L.member i)
  memberPos : ∀ v : Fin n,
    Holds m (regionBase n .staticData + stVec n 4 + v) (L.member.symm v)
  grpOf : ∀ v : Fin n, Holds m (regionBase n .staticData + stVec n 5 + v) (L.grpOf v)
  bdList : ∀ i : Fin L.B, Holds m (regionBase n .staticData + stVec n 6 + i) (L.bdAt i)
  pStart : ∀ p : Fin L.count,
    Holds m (regionBase n .staticData + stVec n 7 + p) (L.pieceStart p)
  pSize : ∀ p : Fin L.count,
    Holds m (regionBase n .staticData + stVec n 8 + p) (L.piece p).card
  pRep : ∀ p : Fin L.count, Holds m (regionBase n .staticData + stVec n 9 + p) (L.rep p)
  pRepIdx : ∀ p : Fin L.count,
    Holds m (regionBase n .staticData + stVec n 10 + p) (L.bdIndexSucc (L.rep p) - 1)
  pBdStart : ∀ p : Fin L.count,
    Holds m (regionBase n .staticData + stVec n 13 + p) (L.pieceBdStart p)
  pBdCount : ∀ p : Fin L.count,
    Holds m (regionBase n .staticData + stVec n 14 + p) (L.pieceBdCount p)
  pGrpStart : ∀ p : Fin L.count,
    Holds m (regionBase n .staticData + stVec n 15 + p) (L.pieceGrpStart p)
  pGrpCount : ∀ p : Fin L.count,
    Holds m (regionBase n .staticData + stVec n 16 + p) (L.pieceGrpCount p)
  grpStart : ∀ g : Fin L.G,
    Holds m (regionBase n .staticData + stVec n 17 + g) (L.groupStart g)
  grpSize : ∀ g : Fin L.G,
    Holds m (regionBase n .staticData + stVec n 18 + g) (L.groupSize g)
  pieces : Holds m dir74Pieces L.count
  bdCount : Holds m dir74Bd L.B
  groups : Holds m dir74Groups L.G

public theorem tb_addr (n S k i : ℕ) : S + stVec n k + i = S + 16 + k * (n + 1) + i := by
  unfold stVec
  ring

public theorem tbFront_spec {n Δd : ℕ} {G : SimpleGraph (Fin n)} {Δ ℓ : ℕ} {C : Carve74 n}
    (h : C.Valid G Δ ℓ) {D : CellDict74 n} (hDC : D.C ≤ n) {m : Mem (wordWidth 96 n)}
    (hn : 0 < n) (dir : Dir74 m n Δd) (dict : BfsDictAt m D)
    (pArr : ∀ v : Fin n, Holds m (segBase n 27 + v) (C.pieceOf h v))
    (bArr : ∀ v : Fin n, Holds m (segBase n 27 + (n + 1) + v)
      (if decide (v ∈ C.bdRaw G) then 1 else 0))
    (kCell : Holds m 177 C.k) :
    MemSpec tbFront m fun k m' ↦
      ∃ ord : List ℕ, ∃ _ : IsStableOrder (tbKey C h D) n ord,
        (∀ r < n, Holds m' (tbOut n + r) (ord.getD r 0) ∧
          Holds m' (tbOut n + 2 * n + r) (tbKs C h D ord r) ∧
          Holds m' (segBase n 27 + (n + 1) + ord.getD r 0)
            (if tbBdR G C ord r then 1 else 0)) ∧
        (∀ v < n, Holds m' (segBase n 27 + v) (tbHi C h v)) ∧
        Holds m' 135 (tbOut n) ∧ Holds m' 176 (regionBase n .staticData + 16) ∧
        Holds m' 177 C.k ∧ Holds m' 178 (segBase n 27) ∧ Holds m' 179 (n + 1) ∧
        Holds m' dir74N n ∧
        FrameOn (fun x ↦ (128 ≤ x ∧ x < 142) ∨ (176 ≤ x ∧ x < 188) ∨
          (segBase n 27 + (n + 1) ≤ x ∧ x < segBase n 27 + 9 * (n + 1))) m m' ∧
        k ≤ 229 * (n + 1) * (3 * Nat.clog 2 (n + 2) + 3) + 100 * n + 600 := by
  obtain ⟨hR, h28, bB, -, nlt⟩ := ld_layout n
  have low := low_le_seg n
  obtain ⟨-, -, bS, bB', -⟩ := static74_bases n
  have q := quadratic_le_seg n
  have sq : 40 * (n + 1) + 300 ≤ seg n := by nlinarith
  have hN : dir74N = 193 := rfl
  have hL : dir74Clog = 194 := rfl
  have hB : dir74Base .bfsWork = 228 := rfl
  have kle := carve_k_le h
  obtain ⟨dN, dC, -, -, dBase⟩ := id dir
  have dW := dBase .bfsWork
  unfold tbFront
  refine MemSpec.bind (tbSetup_spec dir) ?_
  rintro k₀ m₀ ⟨s176, s178, s179, f₀, k₀le⟩
  have r0 : ∀ a v, a < 2 ^ wordWidth 96 n → ¬ (a = 176 ∨ a = 178 ∨ a = 179) → Holds m a v →
      Holds m₀ a v := fun a v fa na h0 ↦ ldHolds_of_frame f₀ h0 fa na
  refine MemSpec.bind (tbPatch_spec (braw := fun v ↦ decide (v ∈ C.bdRaw G)) (K := C.k) hn
    (by omega) (by omega) kle (r0 _ _ (by omega) (by omega) dN)
    (r0 _ _ (by omega) (by omega) kCell) s178 s179
    (fun v ↦ r0 _ _ (by omega) (by omega) (bArr v))) ?_
  rintro k₁ m₁ ⟨patched, f₁, k₁le⟩
  have r1 : ∀ a v, a < 2 ^ wordWidth 96 n → ¬ (a = 176 ∨ a = 178 ∨ a = 179) →
      ¬ ((180 ≤ a ∧ a < 188) ∨ (segBase n 27 + (n + 1) ≤ a ∧ a < segBase n 27 + 3 * (n + 1))) →
      Holds m a v → Holds m₁ a v := fun a v fa n0 n1 h0 ↦
    ldHolds_of_frame f₁ (r0 a v fa n0 h0) fa n1
  have h3 : ∀ i < n, (tbHi C h i * n + tbLo D i) * n + i < 2 ^ (3 * Nat.clog 2 (n + 2) + 2) := by
    intro i hi
    have k := tbKey_lt C h D hDC hi
    have c1 : n ^ 3 < (2 ^ Nat.clog 2 (n + 2)) ^ 3 := Nat.pow_lt_pow_left nlt (by norm_num)
    have c2 : (2 ^ Nat.clog 2 (n + 2)) ^ 3 = 2 ^ (3 * Nat.clog 2 (n + 2)) := by
      rw [← pow_mul, mul_comm]
    have c3 : 2 ^ (3 * Nat.clog 2 (n + 2)) ≤ 2 ^ (3 * Nat.clog 2 (n + 2) + 2) :=
      Nat.pow_le_pow_right (by norm_num) (by omega)
    have c4 : (tbKey C h D i + 1) * n ≤ n * n * n := Nat.mul_le_mul_right n k
    have c5 : n ^ 3 = n * n * n := by ring
    unfold tbKey at c4
    nlinarith
  have pBase : bfsPrivate74 n + bp74CellOf n = regionBase n .bfsWork + 2 * (n + 1) + 48 := by
    unfold bfsPrivate74 bp74CellOf; ring
  refine MemSpec.mono (tbSort_spec (R := segBase n 27) (B4 := regionBase n .bfsWork)
    (ℓ := Nat.clog 2 (n + 2)) (hi := tbHi C h) (lo := tbLo D) (by omega) (by omega) (by omega)
    (by omega) (by have := dict74_digits n; omega) h3
    (r1 _ _ (by omega) (by omega) (by omega) dN) (r1 _ _ (by omega) (by omega) (by omega) dC)
    (r1 _ _ (by omega) (by omega) (by omega) dW)
    (ldHolds_of_frame f₁ s178 (by omega) (by omega))
    (ldHolds_of_frame f₁ s179 (by omega) (by omega))
    (fun i hi ↦ by
      have := r1 _ _ (by omega) (by omega) (by omega) (pArr ⟨i, hi⟩)
      rwa [← tbHi_fin C h ⟨i, hi⟩] at this)
    (fun i hi ↦ by
      have := dict.cellOf ⟨i, hi⟩
      rw [pBase, ← tbLo_fin D ⟨i, hi⟩] at this
      exact r1 _ _ (by omega) (by omega) (by omega) this)) ?_
  rintro k₂ m₂ ⟨ord, hord, outs, s135, f₂, k₂le⟩
  have hs : IsStableOrder (tbKey C h D) n ord := hord
  have r2 : ∀ a v, a < 2 ^ wordWidth 96 n →
      ¬ ((128 ≤ a ∧ a < 142) ∨ (segBase n 27 + 3 * (n + 1) ≤ a ∧ a < segBase n 27 + 9 * (n + 1))) →
      Holds m₁ a v → Holds m₂ a v := fun a v fa na h0 ↦ ldHolds_of_frame f₂ h0 fa na
  refine ⟨ord, hs, fun r hr ↦ ?_, fun v hv ↦ ?_, s135, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · have hv := ord_getD_lt hs.1 hr
    obtain ⟨o1, o2⟩ := outs r hr
    refine ⟨o1, o2, ?_⟩
    have b := patched ⟨ord.getD r 0, hv⟩
    rw [tb_patch_bool (G := G) C] at b
    have e : tbBdR G C ord r = decide ((⟨ord.getD r 0, hv⟩ : Fin n) ∈ C.bdOut G) := by
      unfold tbBdR
      exact tbBdV_fin (G := G) C ⟨ord.getD r 0, hv⟩
    rw [e]
    exact r2 _ _ (by omega) (by omega) b
  · have := r1 _ _ (by omega) (by omega) (by omega) (pArr ⟨v, hv⟩)
    rw [← tbHi_fin C h ⟨v, hv⟩] at this
    exact r2 _ _ (by omega) (by omega) this
  · exact r2 _ _ (by omega) (by omega) (ldHolds_of_frame f₁ s176 (by omega) (by omega))
  · exact r2 _ _ (by omega) (by omega) (r1 _ _ (by omega) (by omega) (by omega) kCell)
  · exact r2 _ _ (by omega) (by omega) (ldHolds_of_frame f₁ s178 (by omega) (by omega))
  · exact r2 _ _ (by omega) (by omega) (ldHolds_of_frame f₁ s179 (by omega) (by omega))
  · exact r2 _ _ (by omega) (by omega) (r1 _ _ (by omega) (by omega) (by omega) dN)
  · refine (((f₀.mono fun x hx ↦ by omega).trans (f₁.mono fun x hx ↦ by omega)).trans
      (f₂.mono fun x hx ↦ by omega))
  · omega

public theorem tbMain_spec {n Δ ℓ Δd : ℕ} {point : Fin n → ℝ × ℝ} {C : Carve74 n}
    (h : C.Valid (thresholdGraph point 1) Δ ℓ) {D : CellDict74 n} (hD : D.Valid point)
    {m : Mem (wordWidth 96 n)} (hn : 0 < n) (hΔ : 24 * ℓ ≤ Δ) (hnℓ : n < 2 ^ ℓ) (hΔn : Δ ≤ n)
    (hc : (thresholdGraph point 1).Connected) (dir : Dir74 m n Δd) (dict : BfsDictAt m D)
    (pArr : ∀ v : Fin n, Holds m (segBase n 27 + v) (C.pieceOf h v))
    (bArr : ∀ v : Fin n, Holds m (segBase n 27 + (n + 1) + v)
      (if decide (v ∈ C.bdRaw (thresholdGraph point 1)) then 1 else 0))
    (kCell : Holds m 177 C.k) :
    MemSpec ldd74Tables m fun k m' ↦ ∃ L : StaticData74 n,
      L.count = C.k ∧ (∀ v, (L.pieceOf v : ℕ) = C.pieceOf h v) ∧
      L.bd = C.bdOut (thresholdGraph point 1) ∧ L.Valid point Δ ∧ L.B * Δ ≤ 24 * n * ℓ ∧
      Ldd74StaticAt m' L ∧ FrameOn (Ldd74TablesFrame n) m m' ∧
      k ≤ 229 * (n + 1) * (3 * Nat.clog 2 (n + 2) + 3) + 1100 * (n + 1) + 2000 := by
  have hDC := hD.C_le
  obtain ⟨hR, h28, -, -, -⟩ := ld_layout n
  have low := low_le_seg n
  obtain ⟨-, -, bS, -, -⟩ := static74_bases n
  have q := quadratic_le_seg n
  have sq : 40 * (n + 1) + 300 ≤ seg n := by nlinarith
  have nn : n * n < 2 ^ wordWidth 96 n := by nlinarith
  have hN : dir74N = 193 := rfl
  have kle := carve_k_le h
  unfold ldd74Tables
  refine MemSpec.bind (tbFront_spec h hDC hn dir dict pArr bArr kCell) ?_
  rintro k₁ m₁ ⟨ord, hs, outs, parr, c135, c176, c177, c178, c179, cN, f₁, k₁le⟩
  have len := ord74_length hs.1
  have nd : ord.Nodup := hs.1.nodup_iff.mpr List.nodup_range
  have ovLt : ∀ r < n, ord.getD r 0 < n := fun r hr ↦ ord_getD_lt hs.1 hr
  have ovInj : ∀ r r', r < n → r' < n → ord.getD r 0 = ord.getD r' 0 → r = r' := by
    intro r r' hr hr' e
    rw [List.getD_eq_getElem _ _ (by omega), List.getD_eq_getElem _ _ (by omega)] at e
    exact (List.Nodup.getElem_inj_iff nd).mp e
  have pcons : ∀ r r', r < n → r' < n → tbKs C h D ord r = tbKs C h D ord r' →
      tbHi C h (ord.getD r 0) = tbHi C h (ord.getD r' 0) :=
    fun r r' hr hr' e ↦ tbKs_hi_eq hDC hs hr hr' e
  have big : ∀ r < n, tbKs C h D ord r < n * n := fun r hr ↦ tbKey_lt C h D hDC (ovLt r hr)
  unfold tbMid
  refine MemSpec.bind (tbMid_spec (S16 := regionBase n .staticData + 16) (R := segBase n 27)
    (out := tbOut n) (ov := fun r ↦ ord.getD r 0) (ks := tbKs C h D ord) (pc := tbHi C h)
    (br := tbBdR (thresholdGraph point 1) C ord) hn (by omega) (by omega)
    (by unfold tbOut; omega) (by unfold tbOut; omega) (by omega) nn (tbKs_mono hs) big ovLt
    ovInj pcons cN c135 c176 c178 c179 (fun r hr ↦ outs r hr) parr) ?_
  rintro k₂ m₂ ⟨ranks, bds, c187, c188, f₂, k₂le⟩
  rw [tbBc_n] at c187 bds
  have Bn : (tbBdSet (tbBdR (thresholdGraph point 1) C ord) n).card ≤ n := by
    unfold tbBdSet; exact (card_filter_le _ _).trans (by simp)
  have hG : (tbCuts (tbKs C h D ord) n).card ≤ n := tbCuts_card_le
  have t2 : ∀ a v, a < 2 ^ wordWidth 96 n → ¬ ((142 ≤ a ∧ a < 168) ∨ (187 ≤ a ∧ a < 189) ∨
      (regionBase n .staticData + 16 + (n + 1) ≤ a ∧
        a < regionBase n .staticData + 16 + 7 * (n + 1)) ∨
      (segBase n 27 + 9 * (n + 1) ≤ a ∧ a < segBase n 27 + 13 * (n + 1))) →
      Holds m₁ a v → Holds m₂ a v := fun a v fa na h0 ↦ ldHolds_of_frame f₂ h0 fa na
  have pc_mono := tbGPf_mono (tbKs_mono hs) (tbKs_hi_mono hDC hs) pcons
  refine MemSpec.mono (tbTail_spec (S16 := regionBase n .staticData + 16) (R := segBase n 27)
    (K := C.k) (B := (tbBdSet (tbBdR (thresholdGraph point 1) C ord) n).card)
    (G := (tbCuts (tbKs C h D ord) n).card) (D1 := fun r ↦ tbHi C h (ord.getD r 0))
    (D2 := tbBP C h ord (tbBdSet (tbBdR (thresholdGraph point 1) C ord) n))
    (D3 := tbGPf (tbKs C h D ord) (fun r ↦ ord.getD r 0) (tbHi C h) n)
    (D4 := tbDense (tbKs C h D ord) n)
    (lst := fun i ↦ ord.getD (rankCutValue (tbBdSet (tbBdR (thresholdGraph point 1) C ord) n) i) 0)
    (by omega) (by omega) (by omega) kle Bn hG (tbKs_hi_mono hDC hs) (tbBP_mono hDC hs) pc_mono
    (tbDense_mono (tbKs_mono hs))
    (fun t ht ↦ tbHi_lt C h _ (ovLt t ht))
    (fun t ht ↦ tbHi_lt C h _ (ovLt _ (tbBdSet_lt (rankCutValue_mem_index ht).1)))
    (fun t ht ↦ by
      obtain ⟨r, hr, rfl⟩ := tbDense_surj (ks := tbKs C h D ord) ht
      rw [tbGPf_dense pcons hr]
      exact tbHi_lt C h _ (ovLt r hr))
    (fun t ht ↦ lt_of_lt_of_le (tbDense_lt_card ht) hG)
    (fun q hq ↦ by
      obtain ⟨lt, e⟩ := tbStatic_bdStart_spec (G := thresholdGraph point 1) hDC hs hc ⟨q, hq⟩
      exact ⟨_, lt, e⟩)
    (t2 _ _ (by omega) (by omega) cN) (t2 _ _ (by omega) (by omega) c176)
    (t2 _ _ (by omega) (by omega) c177) (t2 _ _ (by omega) (by omega) c178)
    (t2 _ _ (by omega) (by omega) c179) c187 c188
    (fun t ht ↦ (ranks t ht).2.1) (fun t ht ↦ (bds t ht).2)
    (fun t ht ↦ by
      obtain ⟨r, hr, rfl⟩ := tbDense_surj (ks := tbKs C h D ord) ht
      rw [tbGPf_dense pcons hr]
      exact (ranks r hr).2.2.2.2.2.2.2)
    (fun t ht ↦ (ranks t ht).2.2.1) (fun i hi ↦ (bds i hi).1)) ?_
  rintro k₃ m₃ ⟨o1, o2, o3, o4, o5, d204, d205, d206, f₃, k₃le⟩
  have t3 : ∀ a v, a < 2 ^ wordWidth 96 n → ¬ ((142 ≤ a ∧ a < 153) ∨ (204 ≤ a ∧ a < 207) ∨
      (regionBase n .staticData + 16 + 7 * (n + 1) ≤ a ∧
        a < regionBase n .staticData + 16 + 11 * (n + 1)) ∨
      (regionBase n .staticData + 16 + 13 * (n + 1) ≤ a ∧
        a < regionBase n .staticData + 16 + 19 * (n + 1))) →
      Holds m₂ a v → Holds m₃ a v := fun a v fa na h0 ↦ ldHolds_of_frame f₃ h0 fa na
  have seedr : ∀ p : Fin C.k, ∃ r < n, tbHi C h (ord.getD r 0) = p := by
    intro p
    obtain ⟨r, hr, e⟩ := ord74_exists hs.1 (C.seed p)
    refine ⟨r, hr, ?_⟩
    rw [e, tbHi_fin]
    exact congrArg Fin.val ((C.pieceOf_eq_iff h).mpr (C.seed_mem_piece p))
  refine ⟨tbStatic (thresholdGraph point 1) C h D hs, rfl, fun v ↦ rfl, tbStatic_bd hs,
    tbStatic_valid hD hs hc hΔ hnℓ, tbStatic_B_mul_le hs hnℓ hΔn, ⟨fun v ↦ ?_, fun v ↦ ?_,
    fun i ↦ ?_, fun v ↦ ?_, fun v ↦ ?_, fun i ↦ ?_, fun p ↦ ?_, fun p ↦ ?_, fun p ↦ ?_,
    fun p ↦ ?_, fun p ↦ ?_, fun p ↦ ?_, fun p ↦ ?_, fun p ↦ ?_, fun g ↦ ?_, fun g ↦ ?_, d204,
    d205, d206⟩, ?_, by omega⟩
  ·
    obtain ⟨r, hr, e⟩ := ord74_exists hs.1 v
    obtain rfl : v = ⟨ord.getD r 0, ovLt r hr⟩ := Fin.ext e.symm
    have := ovLt r hr
    rw [tb_addr, one_mul, show (((tbStatic (thresholdGraph point 1) C h D hs).pieceOf
      ⟨ord.getD r 0, ovLt r hr⟩ : Fin _) : ℕ) = tbHi C h (ord.getD r 0) from
        (tbHi_fin C h ⟨ord.getD r 0, ovLt r hr⟩).symm]
    exact t3 _ _ (by omega) (by omega) (ranks r hr).2.2.2.2.2.1
  ·
    obtain ⟨r, hr, e⟩ := ord74_exists hs.1 v
    obtain rfl : v = ⟨ord.getD r 0, ovLt r hr⟩ := Fin.ext e.symm
    have := ovLt r hr
    rw [tb_addr, tbStatic_bdIndexSucc hs hr]
    exact t3 _ _ (by omega) (by omega) (ranks r hr).2.2.2.2.2.2.1
  ·
    rw [tb_addr, tbStatic_member]
    exact t3 _ _ (by omega) (by omega) (ranks i i.isLt).1
  ·
    obtain ⟨r, hr, e⟩ := ord74_exists hs.1 v
    obtain rfl : v = ⟨ord.getD r 0, ovLt r hr⟩ := Fin.ext e.symm
    have := ovLt r hr
    rw [tb_addr, tbStatic_memberPos hs hr]
    exact t3 _ _ (by omega) (by omega) (ranks r hr).2.2.2.1
  ·
    obtain ⟨r, hr, e⟩ := ord74_exists hs.1 v
    obtain rfl : v = ⟨ord.getD r 0, ovLt r hr⟩ := Fin.ext e.symm
    have := ovLt r hr
    rw [tb_addr, tbStatic_grpOf hs hr]
    exact t3 _ _ (by omega) (by omega) (ranks r hr).2.2.2.2.1
  ·
    have hi : (i : ℕ) < (tbBdSet (tbBdR (thresholdGraph point 1) C ord) n).card := i.isLt
    rw [tb_addr]
    exact t3 _ _ (by omega) (by omega) (bds i hi).1
  ·
    obtain ⟨r, hr, e1⟩ := seedr p
    have h1 := (o1 r hr).2
    rw [e1] at h1
    rw [tb_addr, tbStatic_pieceStart hs p]
    exact h1
  ·
    obtain ⟨r, hr, e1⟩ := seedr p
    have h1 := (o1 r hr).1
    rw [e1] at h1
    rw [tb_addr, tbStatic_pieceCard hs p]
    exact h1
  ·
    obtain ⟨lt, e⟩ := tbStatic_rep hDC hs hc p
    have h1 := (o5 p p.isLt).2
    rw [tb_addr, e]
    rw [← tbStatic_pieceBdStart hs p] at h1
    exact h1
  ·
    obtain ⟨lt, e⟩ := tbStatic_rep hDC hs hc p
    have h1 := (o5 p p.isLt).1
    rw [← tbStatic_pieceBdStart hs p] at h1
    rw [tb_addr, e, StaticData74.bdIndexSucc_bdAt _ (tbStatic_bd_inj hs), Nat.add_sub_cancel]
    exact h1
  ·
    obtain ⟨lt, eq⟩ := tbStatic_bdStart_spec hDC hs hc p
    have h1 := (o2 _ lt).2
    rw [eq] at h1
    rw [tb_addr, tbStatic_pieceBdStart hs p]
    exact h1
  ·
    obtain ⟨lt, eq⟩ := tbStatic_bdStart_spec hDC hs hc p
    have h1 := (o2 _ lt).1
    rw [eq] at h1
    rw [tb_addr, tbStatic_pieceBdCount hs p]
    exact h1
  ·
    obtain ⟨r, hr, e1⟩ := seedr p
    have h1 := (o3 _ (tbDense_lt_card (ks := tbKs C h D ord) hr)).2
    rw [tbGPf_dense pcons hr, e1] at h1
    rw [tb_addr, tbStatic_pieceGrpStart hDC hs p]
    exact h1
  ·
    obtain ⟨r, hr, e1⟩ := seedr p
    have h1 := (o3 _ (tbDense_lt_card (ks := tbKs C h D ord) hr)).1
    rw [tbGPf_dense pcons hr, e1] at h1
    rw [tb_addr, tbStatic_pieceGrpCount hDC hs p]
    exact h1
  ·
    obtain ⟨r, hr, eg⟩ := tbDense_surj (ks := tbKs C h D ord) g.isLt
    have h1 := (o4 r hr).2
    rw [eg] at h1
    rw [tb_addr, tbStatic_groupStart hs g]
    exact h1
  ·
    obtain ⟨r, hr, eg⟩ := tbDense_surj (ks := tbKs C h D ord) g.isLt
    have h1 := (o4 r hr).1
    rw [eg] at h1
    rw [tb_addr, tbStatic_groupSize hs g]
    exact h1
  · refine ((f₁.mono fun x hx ↦ ?_).trans (f₂.mono fun x hx ↦ ?_)).trans
      (f₃.mono fun x hx ↦ ?_) <;> (unfold Ldd74TablesFrame stVec; omega)

public theorem ldd74Tables_spec {n : ℕ} {ctx : Section74Context n} {m : Mem (wordWidth 96 n)}
    (dir : Dir74 m n ctx.Δ) (input : InputAt m (regionBase n .input) ctx.point)
    (ready : BfsReady74 ctx.point m)
    (hΔ : 24 * Nat.clog 2 (n + 2) ≤ ctx.Δ) (hΔn : ctx.Δ ≤ n) (hc : ctx.graph.Connected)
    (pArr : ∀ v : Fin n, Holds m (segBase n 27 + v)
      ((canonical ctx.graph ctx.Δ (Nat.clog 2 (n + 2))).pieceOf
        (canonical_valid ctx.graph ctx.Δ (Nat.clog 2 (n + 2))) v))
    (bArr : ∀ v : Fin n, m (BitVec.ofNat _ (segBase n 27 + (n + 1) + v)) =
      some (.word (bitWord _ (decide
        (v ∈ (canonical ctx.graph ctx.Δ (Nat.clog 2 (n + 2))).bdRaw ctx.graph)))))
    (kCell : Holds m 177 (canonK ctx.graph ctx.Δ (Nat.clog 2 (n + 2)))) :
    MemSpec ldd74Tables m fun k m' ↦ ∃ L : StaticData74 n,
      L.count = canonK ctx.graph ctx.Δ (Nat.clog 2 (n + 2)) ∧
      (∀ v, (L.pieceOf v : ℕ) = (canonical ctx.graph ctx.Δ (Nat.clog 2 (n + 2))).pieceOf
        (canonical_valid ctx.graph ctx.Δ (Nat.clog 2 (n + 2))) v) ∧
      L.bd = (canonical ctx.graph ctx.Δ (Nat.clog 2 (n + 2))).bdOut ctx.graph ∧
      L.Valid ctx.point ctx.Δ ∧ L.B * ctx.Δ ≤ 24 * n * Nat.clog 2 (n + 2) ∧
      Ldd74StaticAt m' L ∧ BfsReady74 ctx.point m' ∧ Dir74 m' n ctx.Δ ∧
      InputAt m' (regionBase n .input) ctx.point ∧ FrameOn (Ldd74TablesFrame n) m m' ∧
      k ≤ 229 * (n + 1) * (3 * Nat.clog 2 (n + 2) + 3) + 1100 * (n + 1) + 2000 := by
  obtain ⟨hR, h28, bB, -, hnℓ⟩ := ld_layout n
  have low := low_le_seg n
  obtain ⟨bI, -, bS, bB', -⟩ := static74_bases n
  have q := quadratic_le_seg n
  have sq : 40 * (n + 1) + 300 ≤ seg n := by nlinarith
  have fit := segments_fit n
  have pf := bfs74_private_fits n
  have sc := bp74Static_le_cells n
  have hl : 1 ≤ Nat.clog 2 (n + 2) := Nat.clog_pos (by norm_num) (by omega)
  have hn : 0 < n := by omega
  obtain ⟨D, hD, dict⟩ := ready
  refine MemSpec.mono (tbMain_spec (point := ctx.point) (D := D)
    (h := canonical_valid ctx.graph ctx.Δ (Nat.clog 2 (n + 2))) hD hn hΔ hnℓ hΔn hc dir dict pArr
    (fun v ↦ ldBit_holds (bArr v)) kCell) ?_
  rintro k m' ⟨L, e1, e2, e3, e4, e5, e6, fr, hk⟩
  have hP : bfsPrivate74 n = regionBase n .bfsWork + 16 + 2 * (n + 1) := rfl
  refine ⟨L, e1, e2, e3, e4, e5, e6, ?_, ?_, ?_, fr, hk⟩
  · refine BfsReady74.of_same ⟨D, hD, dict⟩ (fr.same fun x h1 h2 ↦ ?_)
    unfold Ldd74TablesFrame stVec
    omega
  · exact tbDir74_of_frame dir fr (by omega) fun i hi ↦ by unfold Ldd74TablesFrame stVec; omega
  · exact input.of_frame fr (by omega) fun i h1 h2 ↦ by unfold Ldd74TablesFrame stVec; omega

end Main

end BaselineAudit
#print axioms BaselineAudit.rankCutIndex_eq_card_lt
#print axioms BaselineAudit.tbEq_succ
#print axioms BaselineAudit.tbLt_succ
#print axioms BaselineAudit.tbLt_add_eq
#print axioms BaselineAudit.tbEq_eq_zero
#print axioms BaselineAudit.tbLt_le
#print axioms BaselineAudit.tbLt_full
#print axioms BaselineAudit.tbLt_stable
#print axioms BaselineAudit.tbLt_mono
#print axioms BaselineAudit.tbLt_iff
#print axioms BaselineAudit.tbRun_step
#print axioms BaselineAudit.tbRun_old
#print axioms BaselineAudit.tbCuts_mem
#print axioms BaselineAudit.tbCuts_card_le
#print axioms BaselineAudit.tbDense_le_iff
#print axioms BaselineAudit.tbDense_eq_iff
#print axioms BaselineAudit.tbDense_lt_card
#print axioms BaselineAudit.tbDense_mono
#print axioms BaselineAudit.tbDense_first
#print axioms BaselineAudit.tbDense_next
#print axioms BaselineAudit.tbDense_last
#print axioms BaselineAudit.tbDense_surj
#print axioms BaselineAudit.tbScan_step
#print axioms BaselineAudit.tbBc_succ
#print axioms BaselineAudit.tbBc_le
#print axioms BaselineAudit.tbBc_eq_card
#print axioms BaselineAudit.tbBc_n
#print axioms BaselineAudit.tbBdSet_index
#print axioms BaselineAudit.sum_range_ord
#print axioms BaselineAudit.card_filter_fin
#print axioms BaselineAudit.card_filter_fin_lt
#print axioms BaselineAudit.card_filter_fin_eq
#print axioms BaselineAudit.ord_getD_lt
#print axioms BaselineAudit.tbBdSet_lt
#print axioms BaselineAudit.tbKey_mem_cuts
#print axioms BaselineAudit.tbHi_fin
#print axioms BaselineAudit.tbLo_fin
#print axioms BaselineAudit.tbBdV_fin
#print axioms BaselineAudit.carve_k_le
#print axioms BaselineAudit.tbHi_lt
#print axioms BaselineAudit.tbLo_lt
#print axioms BaselineAudit.tbKey_div
#print axioms BaselineAudit.tbKey_lt
#print axioms BaselineAudit.tbHi_le_of_key
#print axioms BaselineAudit.tbKey_eq_iff
#print axioms BaselineAudit.tb_sorted
#print axioms BaselineAudit.tbKs_mono
#print axioms BaselineAudit.tbKs_hi_mono
#print axioms BaselineAudit.tbKs_hi_eq
#print axioms BaselineAudit.tbStatic_member
#print axioms BaselineAudit.tbStatic_memberPos
#print axioms BaselineAudit.tbStatic_grpOf
#print axioms BaselineAudit.tbStatic_grpOf_member
#print axioms BaselineAudit.tbBdR_of_mem
#print axioms BaselineAudit.tbStatic_bd
#print axioms BaselineAudit.tbStatic_bd_inj
#print axioms BaselineAudit.tbBP_mono
#print axioms BaselineAudit.tbStatic_bdAt_piece
#print axioms BaselineAudit.tbStatic_bd_sorted
#print axioms BaselineAudit.tbStatic_bdIndexSucc
#print axioms BaselineAudit.tbStatic_pieceBdStart
#print axioms BaselineAudit.tbStatic_pieceBdCount
#print axioms BaselineAudit.tbStatic_bdStart_spec
#print axioms BaselineAudit.tbStatic_rep
#print axioms BaselineAudit.tbStatic_valid
#print axioms BaselineAudit.tbGPf_dense
#print axioms BaselineAudit.tbGPf_mono
#print axioms BaselineAudit.tbStatic_pieceStart
#print axioms BaselineAudit.tbStatic_pieceCard
#print axioms BaselineAudit.tbStatic_grpOf_ext
#print axioms BaselineAudit.tbStatic_groupStart
#print axioms BaselineAudit.tbStatic_groupSize
#print axioms BaselineAudit.tbStatic_grp_piece_iff
#print axioms BaselineAudit.tbStatic_pieceGrpStart
#print axioms BaselineAudit.tbStatic_pieceGrpCount
#print axioms BaselineAudit.tb_patch_bool
#print axioms BaselineAudit.tbStatic_B_mul_le
#print axioms BaselineAudit.tbRunBody_spec
#print axioms BaselineAudit.tbRunStep
#print axioms BaselineAudit.tbRunLoop_spec
#print axioms BaselineAudit.tbRepStep
#print axioms BaselineAudit.tbRepLoop_spec
#print axioms BaselineAudit.tbScanA_spec
#print axioms BaselineAudit.tbScanB_spec
#print axioms BaselineAudit.tbScanC_spec
#print axioms BaselineAudit.tbScanStep
#print axioms BaselineAudit.tbScanLoop_spec
#print axioms BaselineAudit.tbDir74_of_frame
#print axioms BaselineAudit.tbSetup_spec
#print axioms BaselineAudit.tbPatchA_spec
#print axioms BaselineAudit.tbPatchB_spec
#print axioms BaselineAudit.tbPatchC_spec
#print axioms BaselineAudit.tbPatch_spec
#print axioms BaselineAudit.tbSortSetup_spec
#print axioms BaselineAudit.tbSort_spec
#print axioms BaselineAudit.tbScanSetup_spec
#print axioms BaselineAudit.tbMid_spec
#print axioms BaselineAudit.tbRunPhase_spec
#print axioms BaselineAudit.tbRepPhase_spec
#print axioms BaselineAudit.tbDirWrite_spec
#print axioms BaselineAudit.tbTail_spec
#print axioms BaselineAudit.tb_addr
#print axioms BaselineAudit.tbFront_spec
#print axioms BaselineAudit.tbMain_spec
#print axioms BaselineAudit.ldd74Tables_spec
