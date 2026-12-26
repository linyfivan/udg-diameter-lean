module

public import Imp12ConvDiffRamAudit
public import Imp12ConvEventsRamAudit
import all RealRam

namespace ImproveAudit

open BaselineAudit UDG.Ram Finset

public structure CvLay where
  n : ℕ
  N : ℕ
  N' : ℕ
  M : ℕ
  q : ℕ
  H : ℕ
  R : ℕ
  z : ℕ
  cap : ℕ
  LA : ℕ
  MA : ℕ
  RB : ℕ
  Tb : ℕ
  SD : ℕ
  P : ℕ
  CBl : ℕ
  CBm : ℕ
  L0 : ℕ
  HA : ℕ
  LO : ℕ
  ta : ℕ
  tb : ℕ
  tout : ℕ
  LT : ℕ
  SB : ℕ
  EB : ℕ
  a4 : ℕ
  b4 : ℕ
  out4 : ℕ
  OB4 : ℕ
  X5 : ℕ
  LT' : ℕ
  SB' : ℕ
  EB6 : ℕ
  a8 : ℕ
  b8 : ℕ
  out8 : ℕ
  OB8 : ℕ
  HD : ℕ
  OR : ℕ

@[expose] public def CvLay.K (L : CvLay) : ℕ := (L.q + 1) * 2 ^ L.H

@[expose] public def cvStatic (L : CvLay) : ℕ → Option ℕ
  | 0 => some L.M
  | 8 => some L.N' | 9 => some L.MA | 10 => some 0 | 13 => some L.P
  | 14 => some L.N | 15 => some L.LA | 16 => some L.CBl | 17 => some L.RB | 20 => some L.q
  | 21 => some L.N' | 22 => some L.MA | 23 => some L.CBm | 24 => some L.RB | 27 => some L.q
  | 31 => some (L.K + 2) | 32 => some L.R | 33 => some L.HA | 34 => some L.LO
  | 35 => some L.ta | 36 => some L.tb | 37 => some L.tout | 52 => some L.K | 53 => some L.L0
  | 54 => some 0 | 55 => some (L.q * L.M) | 56 => some L.Tb | 57 => some L.M
  | 58 => some (2 ^ L.H) | 59 => some L.L0 | 64 => some L.H
  | 66 => some L.SB | 67 => some L.LT | 68 => some (L.N + 2) | 69 => some 0 | 70 => some L.EB
  | 81 => some L.H | 82 => some L.q | 84 => some (L.N + 1) | 85 => some L.CBl
  | 86 => some (L.H + 1) | 87 => some L.LT | 88 => some L.L0 | 89 => some L.K
  | 90 => some L.M | 91 => some L.SD | 92 => some (L.N + 2)
  | 100 => some 0 | 101 => some L.EB | 102 => some L.EB | 103 => some L.R | 104 => some L.a4
  | 105 => some L.b4 | 106 => some L.out4 | 115 => some L.OB4
  | 126 => some L.OB4 | 127 => some L.X5
  | 132 => some L.SB' | 133 => some L.LT' | 134 => some (L.N' + 2) | 135 => some 0
  | 136 => some L.EB6 | 147 => some L.H | 148 => some L.q | 150 => some (L.N' + 1)
  | 151 => some L.CBm | 152 => some (L.H + 1) | 153 => some L.LT' | 154 => some L.L0
  | 155 => some L.K
  | 157 => some L.X5 | 158 => some (L.N + 2) | 159 => some (L.N' + 2) | 160 => some L.LA
  | 161 => some L.P | 162 => some L.N'
  | 170 => some 0 | 171 => some L.EB6 | 172 => some L.EB6 | 173 => some L.R | 174 => some L.a8
  | 175 => some L.b8 | 176 => some L.out8 | 185 => some L.OB8
  | 195 => some L.M | 197 => some L.OB8 | 198 => some (L.N' + 2) | 199 => some L.HD
  | 200 => some L.OR
  | 207 => some L.N' | 208 => some L.MA | 209 => some L.z | 212 => some L.P
  | _ => none

@[expose] public def CvCtrl {w : ℕ} (C : ℕ) (L : CvLay) (m : Mem w) : Prop :=
  ∀ j v, cvStatic L j = some v → m (BitVec.ofNat w (C + j)) = some (.word (BitVec.ofNat w v))

section CvMath

public theorem cv_flat_length (W M : ℕ) (X : ℕ → List ℕ) :
    ((List.range M).flatMap (fun s => packRow W s (X s))).length =
      ∑ s ∈ range M, (X s).length := by
  induction M with
  | zero => simp
  | succ M ih =>
    rw [List.range_succ, List.flatMap_append, List.length_append, ih, Finset.sum_range_succ]
    simp [packRow]

public theorem cv_flat_mem {W M x : ℕ} {X : ℕ → List ℕ} (hX : ∀ t, ∀ e ∈ X t, e < W)
    (h : x ∈ (List.range M).flatMap (fun s => packRow W s (X s))) :
    x / W < M ∧ x < M * W ∧ x % W ∈ X (x / W) := by
  simp only [List.mem_flatMap, List.mem_range, packRow, List.mem_map] at h
  obtain ⟨t, ht, e, he, rfl⟩ := h
  have hew := hX t e he
  rw [pack_div hew, pack_mod hew]
  refine ⟨ht, ?_, he⟩
  have : (t + 1) * W ≤ M * W := Nat.mul_le_mul_right _ ht
  rw [Nat.succ_mul] at this
  omega

public theorem cv_predRow_length (σ : ℕ → ℕ) (N : ℕ) (pr : ℕ → ℕ) (F : ℕ → Finset ℕ) (s : ℕ) :
    (dfPredRow σ N pr F s).length = (bd (predPos σ N pr (F s))).card := by
  unfold dfPredRow
  rw [length_filter_range]
  congr 1
  ext i
  simp only [mem_filter, mem_range]
  exact ⟨fun h => h.2, fun h => ⟨mem_range.mp (bd_subset_range (posSet_subset _ _ _) h), h⟩⟩

public theorem cv_card_bd_pos_le (σ : ℕ → ℕ) (N : ℕ) (p : ℕ → Prop) [DecidablePred p] :
    (bd (posSet σ N p)).card ≤ N + 1 := by
  have := card_le_card (bd_subset_range (posSet_subset σ N p))
  simpa using this

public theorem cv_predList_length {σ : ℕ → ℕ} {N : ℕ} {pr : ℕ → ℕ} {F : ℕ → Finset ℕ} {H M : ℕ}
    (hMH : M ≤ 2 ^ H) (hF : ∀ s, M ≤ s → F s = ∅) :
    (dfPredList σ N pr F H (N + 2)).length = ∑ s ∈ range M, (bd (predPos σ N pr (F s))).card := by
  rw [(dfPredList_perm (W := N + 2) (by omega) hMH hF).length_eq, cv_flat_length]
  exact Finset.sum_congr rfl fun s _ => cv_predRow_length σ N pr F s

public theorem cv_predList_le {σ : ℕ → ℕ} {N : ℕ} {pr : ℕ → ℕ} {F : ℕ → Finset ℕ} {H M : ℕ}
    (hMH : M ≤ 2 ^ H) (hF : ∀ s, M ≤ s → F s = ∅) :
    (dfPredList σ N pr F H (N + 2)).length ≤ M * (N + 1) := by
  rw [cv_predList_length hMH hF]
  calc ∑ s ∈ range M, (bd (predPos σ N pr (F s))).card ≤ ∑ _s ∈ range M, (N + 1) :=
        Finset.sum_le_sum fun s _ => cv_card_bd_pos_le σ N _
    _ = M * (N + 1) := by simp

public theorem cv_predList_mem {σ : ℕ → ℕ} {N : ℕ} {pr : ℕ → ℕ} {F : ℕ → Finset ℕ} {H M x : ℕ}
    (hMH : M ≤ 2 ^ H) (hF : ∀ s, M ≤ s → F s = ∅)
    (hx : x ∈ dfPredList σ N pr F H (N + 2)) : x / (N + 2) < M ∧ x < M * (N + 2) := by
  have := cv_flat_mem (fun t => dfPredRow_lt (show N < N + 2 by omega) t)
    ((dfPredList_perm (W := N + 2) (by omega) hMH hF).subset hx)
  exact ⟨this.1, this.2.1⟩

@[expose] public def cvTrunc (runs : ℕ → List (ℕ × ℕ)) (M : ℕ) (t : ℕ) : List (ℕ × ℕ) :=
  if t < M then runs t else []

public theorem cv_rowEvents_trunc (W : ℕ) (runs : ℕ → List (ℕ × ℕ)) (M : ℕ) :
    evRowEvents W runs M = evRowEvents W (cvTrunc runs M) M := by
  unfold evRowEvents
  refine List.flatMap_congr fun s hs => ?_
  simp [cvTrunc, List.mem_range.mp hs]

public theorem cv_endpoint_lt {runs : List (ℕ × ℕ)} {S : Finset ℕ} {N e : ℕ}
    (hc : CanonicalRuns runs) (hs : runSet runs = (S : Set ℕ)) (hS : S ⊆ range N)
    (he : e ∈ runEndpoints runs) : e < N + 1 := by
  rw [runEndpoints_eq_sort hc hs, Finset.mem_sort] at he
  exact mem_range.mp (bd_subset_range hS he)

public theorem cv_runs_length {runs : List (ℕ × ℕ)} {S : Finset ℕ}
    (hc : CanonicalRuns runs) (hs : runSet runs = (S : Set ℕ)) :
    2 * runs.length = (bd S).card := by
  rw [← runEndpoints_length, runEndpoints_eq_sort hc hs, Finset.length_sort]

end CvMath

public structure CvData where
  lam : ℕ → ℕ
  mu : ℕ → ℕ
  rid : ℕ → ℕ
  rv : ℕ → ℕ
  F : ℕ → Finset ℕ
  T : ℕ → Bool
  ptr : ℕ → ℕ
  runs : ℕ → List (ℕ × ℕ)

@[expose] public abbrev CvData.pr (D : CvData) : ℕ → ℕ := fun x => D.rv (D.rid x)

public structure CvSem (L : CvLay) (D : CvData) : Prop where
  lamLt : ∀ i, i < L.N → D.lam i < L.n
  lamInj : ∀ i i', i < L.N → i' < L.N → D.lam i = D.lam i' → i = i'
  muDistinct : ∀ i j, i < L.N' → j < L.N' → D.mu i = D.mu j → i = j
  muIn : ∀ j, j < L.N' → ∃ i, i < L.N ∧ D.lam i = D.mu j
  hid : ∀ i, i < L.N → D.rid (D.lam i) < L.q
  hok : RepTableOk D.T L.M L.q D.rv D.F
  hF : ∀ s, L.M ≤ s → D.F s = ∅
  canon : ∀ s, s < L.M → CanonicalRuns (D.runs s)
  runSetEq : ∀ s, s < L.M → runSet (D.runs s) = (exactPos D.lam L.N (D.F s) : Set ℕ)
  zGe : L.N' ≤ L.z
  hH : L.H = Nat.clog 2 L.M

@[expose] public def cvPredL (L : CvLay) (D : CvData) : List ℕ :=
  dfPredList D.lam L.N D.pr D.F L.H (L.N + 2)
@[expose] public def cvEvL (L : CvLay) (D : CvData) : List ℕ := evRowEvents (L.N + 2) D.runs L.M
@[expose] public def cvL4 (L : CvLay) (D : CvData) : List ℕ := cvPredL L D ++ cvEvL L D
@[expose] public def cvO4 (L : CvLay) (D : CvData) : List ℕ := (oddPart (cvL4 L D)).sort
@[expose] public def cvEx (L : CvLay) (D : CvData) : List ℕ :=
  evExpandPairs (fun r => (cvO4 L D).getD r 0) ((cvO4 L D).length / 2)
@[expose] public noncomputable def cvPos (L : CvLay) (D : CvData) : ℕ → ℕ := invPosFn D.mu L.N' L.z
@[expose] public def cvPredM (L : CvLay) (D : CvData) : List ℕ :=
  dfPredList D.mu L.N' D.pr D.F L.H (L.N' + 2)
@[expose] public noncomputable def cvTg (L : CvLay) (D : CvData) : List ℕ :=
  evToggleList (L.N + 2) (L.N' + 2) L.N' D.lam (cvPos L D) (fun t => (cvEx L D).getD t 0)
    (cvEx L D).length
@[expose] public noncomputable def cvL8 (L : CvLay) (D : CvData) : List ℕ := cvPredM L D ++ cvTg L D
@[expose] public noncomputable def cvO8 (L : CvLay) (D : CvData) : List ℕ := (oddPart (cvL8 L D)).sort

@[expose] public def cvE (L : CvLay) (D : CvData) : ℕ :=
  ∑ s ∈ range L.M, (excPos D.lam L.N D.pr (D.F s)).card

@[expose] public def cvLsrc (L : CvLay) (D : CvData) : ℕ := evRunTotal D.runs L.M

@[expose] public def cvLtgt (L : CvLay) (D : CvData) : ℕ :=
  ∑ s ∈ range L.M, (starts (exactPos D.mu L.N' (D.F s))).card

section CvSemantics

variable {L : CvLay} {D : CvData}

public theorem cv_MH (S : CvSem L D) : L.M ≤ 2 ^ L.H := by
  rw [S.hH]; exact Nat.le_pow_clog (by norm_num) _

public theorem cv_oddPart_card_le (l : List ℕ) : (oddPart l).card ≤ l.length :=
  (card_le_card (filter_subset _ _)).trans (List.toFinset_card_le l)

public theorem cv_mem_of_oddPart {l : List ℕ} {x : ℕ} (h : x ∈ oddPart l) : x ∈ l := by
  rw [mem_oddPart] at h
  exact List.count_pos_iff.mp (by omega)

public theorem cv_getD_mem {l : List ℕ} {r : ℕ} (h : r < l.length) : l.getD r 0 ∈ l := by
  rw [List.getD_eq_getElem _ _ h]; exact List.getElem_mem h

public theorem cv_sort_props (K : Finset ℕ) :
    K.sort.Pairwise (· < ·) ∧ (∀ y, y ∈ K.sort ↔ y ∈ K) ∧
      (List.range K.sort.length).map (fun r => K.sort.getD r 0) = K.sort :=
  ⟨(sortedLT_sort K).pairwise, fun y => mem_sort _, evMap_getD _⟩

public theorem cv_endpoints_lt (S : CvSem L D) :
    ∀ t, ∀ e ∈ runEndpoints (cvTrunc D.runs L.M t), e < L.N + 2 := by
  intro t e he
  unfold cvTrunc at he
  split at he
  · have := cv_endpoint_lt (S.canon t (by assumption)) (S.runSetEq t (by assumption))
      (posSet_subset _ _ _) he
    omega
  · simp at he

public theorem cv_l4_perm (S : CvSem L D) :
    (cvL4 L D).Perm ((List.range L.M).flatMap (fun t => packRow (L.N + 2) t
        (dfPredRow D.lam L.N D.pr D.F t)) ++
      (List.range L.M).flatMap (fun t => packRow (L.N + 2) t
        (runEndpoints (cvTrunc D.runs L.M t)))) := by
  unfold cvL4 cvPredL cvEvL
  rw [cv_rowEvents_trunc]
  exact (dfPredList_perm (by omega) (cv_MH S) S.hF).append_right _

public theorem cv_l4_mem (S : CvSem L D) {x : ℕ} (hx : x ∈ cvL4 L D) :
    x / (L.N + 2) < L.M ∧ x < L.M * (L.N + 2) := by
  rcases List.mem_append.mp ((cv_l4_perm S).subset hx) with h | h
  · have := cv_flat_mem (fun t => dfPredRow_lt (show L.N < L.N + 2 by omega) t) h
    exact ⟨this.1, this.2.1⟩
  · have := cv_flat_mem (cv_endpoints_lt S) h
    exact ⟨this.1, this.2.1⟩

public theorem cv_rows4 (S : CvSem L D) : ∀ s, s < L.M →
    rowSlice (L.N + 2) s (oddPart (cvL4 L D)) = bd (excPos D.lam L.N D.pr (D.F s)) := by
  intro s hs
  have e : cvTrunc D.runs L.M s = D.runs s := by simp [cvTrunc, hs]
  refine step4_rowSlice (by omega) (fun t => dfPredRow_lt (show L.N < L.N + 2 by omega) t)
    (cv_endpoints_lt S) (cv_l4_perm S) hs (dfPredRow_nodup _ _ _ _ _) (mem_dfPredRow _ _ _ _ _)
    (by rw [e]; exact S.canon s hs) (by rw [e]; exact S.runSetEq s hs)

public theorem cv_O4_mem (S : CvSem L D) {x : ℕ} (hx : x ∈ cvO4 L D) :
    x / (L.N + 2) < L.M ∧ x < L.M * (L.N + 2) := by
  unfold cvO4 at hx
  exact cv_l4_mem S (cv_mem_of_oddPart ((mem_sort _).mp hx))

public theorem cv_ex_eq (S : CvSem L D) :
    cvEx L D = (List.range L.M).flatMap (fun s => packRow (L.N + 2) s
      (excPos D.lam L.N D.pr (D.F s)).sort) := by
  obtain ⟨ps, pm, pg⟩ := cv_sort_props (oddPart (cvL4 L D))
  unfold cvEx
  refine evExpand_bd (l := cvL4 L D) (by omega) ?_ ?_ ?_ (cv_rows4 S)
  · unfold cvO4; rw [pg]; exact ps
  · unfold cvO4; rw [pg]; exact pm
  · intro r hr
    exact (cv_O4_mem S (cv_getD_mem (by simpa using hr))).1

public theorem cv_exc_lt (σ : ℕ → ℕ) (N : ℕ) (pr : ℕ → ℕ) (F : Finset ℕ) :
    ∀ e ∈ (excPos σ N pr F).sort, e < N := fun e he =>
  mem_range.mp (posSet_subset _ _ _ ((mem_sort _).mp he))

public theorem cv_ex_length (S : CvSem L D) : (cvEx L D).length = cvE L D := by
  rw [cv_ex_eq S, cv_flat_length]
  exact Finset.sum_congr rfl fun s _ => Finset.length_sort _

public theorem cv_ex_mem (S : CvSem L D) {x : ℕ} (hx : x ∈ cvEx L D) :
    x % (L.N + 2) < L.N ∧ x < L.M * (L.N + 2) := by
  rw [cv_ex_eq S] at hx
  have := cv_flat_mem (fun t e he => by have := cv_exc_lt D.lam L.N D.pr (D.F t) e he; omega) hx
  exact ⟨cv_exc_lt _ _ _ _ _ this.2.2, this.2.1⟩

@[expose] public noncomputable def cvTgRow (L : CvLay) (D : CvData) (s : ℕ) : List ℕ :=
  (excPos D.lam L.N D.pr (D.F s)).sort.flatMap (evTg L.N' D.lam (cvPos L D))

public theorem cv_tg_eq (S : CvSem L D) :
    cvTg L D = (List.range L.M).flatMap (fun s => packRow (L.N' + 2) s (cvTgRow L D s)) ∧
      ∀ s, (cvTgRow L D s).Perm
        ((((excPos D.lam L.N D.pr (D.F s)).filter (fun i => cvPos L D (D.lam i) < L.N')).toList.map
          (fun i => cvPos L D (D.lam i))).flatMap (fun e => [e, e + 1])) := by
  obtain ⟨ps, pm, pg⟩ := cv_sort_props (oddPart (cvL4 L D))
  unfold cvTg cvEx
  refine evStep57 (l := cvL4 L D) (by omega) ?_ ?_ ?_ (cv_rows4 S)
    (fun s i hi => by have := mem_range.mp (posSet_subset D.lam L.N (IsExc D.pr (D.F s)) hi); omega)
  · unfold cvO4; rw [pg]; exact ps
  · unfold cvO4; rw [pg]; exact pm
  · intro r hr
    exact (cv_O4_mem S (cv_getD_mem (by simpa using hr))).1

public theorem cv_tgRow_lt (s : ℕ) : ∀ e ∈ cvTgRow L D s, e < L.N' + 2 := by
  intro e he
  simp only [cvTgRow, List.mem_flatMap] at he
  obtain ⟨i, -, hi⟩ := he
  unfold evTg at hi
  split at hi
  · simp at hi; omega
  · simp at hi

public theorem cv_l8_perm (S : CvSem L D) :
    (cvL8 L D).Perm ((List.range L.M).flatMap (fun t => packRow (L.N' + 2) t
        (dfPredRow D.mu L.N' D.pr D.F t)) ++
      (List.range L.M).flatMap (fun t => packRow (L.N' + 2) t (cvTgRow L D t))) := by
  unfold cvL8 cvPredM
  rw [(cv_tg_eq S).1]
  exact (dfPredList_perm (by omega) (cv_MH S) S.hF).append_right _

public theorem cv_l8_mem (S : CvSem L D) {x : ℕ} (hx : x ∈ cvL8 L D) :
    x / (L.N' + 2) < L.M ∧ x < L.M * (L.N' + 2) := by
  rcases List.mem_append.mp ((cv_l8_perm S).subset hx) with h | h
  · have := cv_flat_mem (fun t => dfPredRow_lt (show L.N' < L.N' + 2 by omega) t) h
    exact ⟨this.1, this.2.1⟩
  · have := cv_flat_mem (cv_tgRow_lt (L := L) (D := D)) h
    exact ⟨this.1, this.2.1⟩

public theorem cv_subGround (S : CvSem L D) : SubGround D.lam D.mu L.N L.N' (cvPos L D) :=
  invPos_subGround S.zGe S.muDistinct S.lamInj S.muIn

public theorem cv_rows8 (S : CvSem L D) : ∀ s, s < L.M →
    rowSlice (L.N' + 2) s (oddPart (cvL8 L D)) = bd (exactPos D.mu L.N' (D.F s)) := by
  intro s hs
  exact step8_rowSlice (cv_subGround S) D.pr (by omega)
    (fun t => dfPredRow_lt (show L.N' < L.N' + 2 by omega) t) (cv_tgRow_lt (L := L) (D := D))
    (cv_l8_perm S) hs (dfPredRow_nodup _ _ _ _ _) (mem_dfPredRow _ _ _ _ _) (bd_excPos _ _ _ _)
    ((cv_tg_eq S).2 s)

public theorem cv_O8_mem (S : CvSem L D) {x : ℕ} (hx : x ∈ cvO8 L D) :
    x / (L.N' + 2) < L.M ∧ x < L.M * (L.N' + 2) := by
  unfold cvO8 at hx
  exact cv_l8_mem S (cv_mem_of_oddPart ((mem_sort _).mp hx))

public theorem cv_N'_le (S : CvSem L D) : L.N' ≤ L.N := by
  have h1 : ((range L.N').image D.mu).card = L.N' := by
    rw [card_image_of_injOn (fun i hi j hj e => S.muDistinct i j (mem_range.mp hi)
      (mem_range.mp hj) e), card_range]
  have h2 : (range L.N').image D.mu ⊆ (range L.N).image D.lam := by
    intro x hx
    obtain ⟨j, hj, rfl⟩ := mem_image.mp hx
    obtain ⟨i, hi, e⟩ := S.muIn j (mem_range.mp hj)
    exact mem_image.mpr ⟨i, mem_range.mpr hi, e⟩
  have := (card_le_card h2).trans card_image_le
  rw [h1, card_range] at this
  exact this

public theorem cv_predL_le (S : CvSem L D) : (cvPredL L D).length ≤ L.M * (L.N + 1) :=
  cv_predList_le (cv_MH S) S.hF

public theorem cv_predM_le (S : CvSem L D) : (cvPredM L D).length ≤ L.M * (L.N' + 1) :=
  cv_predList_le (cv_MH S) S.hF

public theorem cv_bdExact_eq (S : CvSem L D) :
    ∑ s ∈ range L.M, (bd (exactPos D.lam L.N (D.F s))).card = 2 * cvLsrc L D := by
  unfold cvLsrc evRunTotal
  rw [Finset.mul_sum]
  exact Finset.sum_congr rfl fun s hs =>
    (cv_runs_length (S.canon s (mem_range.mp hs)) (S.runSetEq s (mem_range.mp hs))).symm

public theorem cv_predL_le_runs (S : CvSem L D) :
    (cvPredL L D).length ≤ 2 * cvLsrc L D + 2 * cvE L D := by
  unfold cvPredL
  rw [cv_predList_length (cv_MH S) S.hF]
  refine (sum_bd_predPos_le _ _ _ _ _).trans ?_
  rw [Finset.sum_add_distrib, cv_bdExact_eq S, ← Finset.mul_sum]
  rfl

public theorem cv_evL_length : (cvEvL L D).length = 2 * cvLsrc L D :=
  evRowEvents_length _ _ _

public theorem cv_Lsrc_le (S : CvSem L D) : 2 * cvLsrc L D ≤ L.M * (L.N + 1) := by
  rw [← cv_bdExact_eq S]
  calc ∑ s ∈ range L.M, (bd (exactPos D.lam L.N (D.F s))).card ≤ ∑ _s ∈ range L.M, (L.N + 1) :=
        Finset.sum_le_sum fun s _ => cv_card_bd_pos_le _ _ _
    _ = L.M * (L.N + 1) := by simp

public theorem cv_E_le : cvE L D ≤ L.M * L.N := by
  unfold cvE
  calc ∑ s ∈ range L.M, (excPos D.lam L.N D.pr (D.F s)).card ≤ ∑ _s ∈ range L.M, L.N :=
        Finset.sum_le_sum fun s _ => by
          have := card_le_card (posSet_subset D.lam L.N (IsExc D.pr (D.F s)))
          rw [card_range] at this
          exact this
    _ = L.M * L.N := by simp

public theorem cv_predM_le_runs (S : CvSem L D) :
    (cvPredM L D).length ≤ 2 * cvLtgt L D + 2 * cvE L D := by
  unfold cvPredM
  rw [cv_predList_length (cv_MH S) S.hF]
  refine (sum_bd_predPos_le _ _ _ _ _).trans ?_
  rw [Finset.sum_add_distrib, ← Finset.mul_sum]
  have h1 : ∑ s ∈ range L.M, (bd (exactPos D.mu L.N' (D.F s))).card = 2 * cvLtgt L D := by
    unfold cvLtgt; rw [Finset.mul_sum]
    exact Finset.sum_congr rfl fun s _ => card_bd_eq _
  have h2 : ∑ s ∈ range L.M, (excPos D.mu L.N' D.pr (D.F s)).card ≤ cvE L D :=
    Finset.sum_le_sum fun s _ => card_excPos_sub_le (cv_subGround S) _ _
  omega

public theorem cv_tg_le (S : CvSem L D) : (cvTg L D).length ≤ 2 * cvE L D := by
  unfold cvTg
  rw [← cv_ex_length S]
  exact evToggleList_length_le _ _ _ _ _ _ _

public theorem cv_O4_le : (cvO4 L D).length ≤ (cvL4 L D).length := by
  unfold cvO4; rw [Finset.length_sort]; exact cv_oddPart_card_le _

public theorem cv_O8_le : (cvO8 L D).length ≤ (cvL8 L D).length := by
  unfold cvO8; rw [Finset.length_sort]; exact cv_oddPart_card_le _

end CvSemantics

public structure CvChain (w C : ℕ) (L : CvLay) : Prop where
  c0 : C + 213 ≤ L.LA
  c1 : L.LA + L.N ≤ L.MA
  c2 : L.MA + L.N' ≤ L.RB
  c3 : L.RB + L.n ≤ L.Tb
  c4 : L.Tb + L.q * L.M ≤ L.SD
  c5 : L.SD + 2 * L.M ≤ L.P
  c6 : L.P + L.n ≤ L.CBl
  c7 : L.CBl + L.N + 1 ≤ L.CBm
  c8 : L.CBm + L.N' + 1 ≤ L.L0
  c9 : L.L0 + 2 * L.K ≤ L.HA
  c10 : L.HA + L.K + 1 ≤ L.LO
  c11 : L.LO + L.K + 1 ≤ L.ta
  c12 : L.ta + L.K + 3 ≤ L.tb
  c13 : L.tb + L.K + 2 ≤ L.tout
  c14 : L.tout + 3 * L.K ≤ L.LT
  c15 : L.LT + L.H + 1 ≤ L.SB
  c16 : L.SB + 4 * (L.H + 1) ≤ L.EB
  c17 : L.EB + L.cap + 1 ≤ L.a4
  c18 : L.a4 + L.cap + 3 ≤ L.b4
  c19 : L.b4 + L.cap + 2 ≤ L.out4
  c20 : L.out4 + 3 * L.cap ≤ L.OB4
  c21 : L.OB4 + L.cap + 1 ≤ L.X5
  c22 : L.X5 + L.cap ≤ L.LT'
  c23 : L.LT' + L.H + 1 ≤ L.SB'
  c24 : L.SB' + 4 * (L.H + 1) ≤ L.EB6
  c25 : L.EB6 + 3 * L.cap + 1 ≤ L.a8
  c26 : L.a8 + L.cap + 3 ≤ L.b8
  c27 : L.b8 + L.cap + 2 ≤ L.out8
  c28 : L.out8 + 3 * L.cap ≤ L.OB8
  c29 : L.OB8 + L.cap + 1 ≤ L.HD
  c30 : L.HD + 2 * L.M ≤ L.OR
  c31 : L.OR + 3 * L.cap < 2 ^ w
  c32 : 3 * (L.M * (L.N + 2)) ≤ L.cap
  c33 : L.z < 2 ^ w
  c34 : L.R ≤ w
  c35 : (L.M * (L.N + 2) + 1) * L.cap ≤ 2 ^ L.R
  c36 : (L.K + 2) * (L.K + 2) * L.K ≤ 2 ^ L.R

public structure CvMem (w C : ℕ) (L : CvLay) (D : CvData) (m : Mem w) : Prop where
  ctrl : CvCtrl C L m
  lamCells : ∀ i, i < L.N → m (BitVec.ofNat w (L.LA + i)) = some (.word (BitVec.ofNat w (D.lam i)))
  muCells : ∀ j, j < L.N' → m (BitVec.ofNat w (L.MA + j)) = some (.word (BitVec.ofNat w (D.mu j)))
  ridCells : ∀ v, v < L.n → m (BitVec.ofNat w (L.RB + v)) = some (.word (BitVec.ofNat w (D.rid v)))
  tabCells : ∀ t, t < L.q * L.M →
    m (BitVec.ofNat w (L.Tb + t)) = some (.word (BitVec.ofNat w (D.T t).toNat))
  dir : ∀ s, s < L.M →
    m (BitVec.ofNat w (L.SD + 2 * s)) = some (.word (BitVec.ofNat w (D.ptr s))) ∧
    m (BitVec.ofNat w (L.SD + 2 * s + 1)) = some (.word (BitVec.ofNat w (D.runs s).length))
  data : ∀ s, s < L.M → RunPairWords m (D.ptr s) (D.runs s)
  runsAt : ∀ s, s < L.M → C + 213 ≤ D.ptr s ∧ D.ptr s + 3 * (D.runs s).length ≤ L.P
  clean : CleanWords L.P L.n L.z m

public theorem cvc {w C v a : ℕ} {L : CvLay} {m : Mem w} (hc : CvCtrl C L m) (j : ℕ)
    (hj : cvStatic L j = some v) (e : a = C + j := by omega) :
    m (BitVec.ofNat w a) = some (.word (BitVec.ofNat w v)) := by
  subst e; exact hc j v hj

public theorem cvs {w C v a lo hi : ℕ} {L : CvLay} {m0 m : Mem w} (hc : CvCtrl C L m0)
    (sm : Same lo hi m0 m) (j : ℕ) (hj : cvStatic L j = some v) (e : a = C + j := by omega)
    (h1 : lo ≤ a := by omega) (h2 : a < hi := by omega) (fa : a < 2 ^ w := by omega) :
    m (BitVec.ofNat w a) = some (.word (BitVec.ofNat w v)) :=
  (sm.read fa h1 h2).trans (cvc hc j hj e)

public theorem cv_frame_step {w C B c lo hi P TOP : ℕ} {m0 m m' : Mem w}
    (k0 : Keeps (C + 213) P TOP m0 m) (s0 : Same 0 C m0 m) (f0 : Same (C + B + c) (C + 213) m0 m)
    (k1 : Keeps (C + B + c) lo hi m m') (s1 : Same 0 (C + B) m m')
    (hP : C + 213 ≤ P) (hlo : P ≤ lo) (hhi : hi ≤ TOP) (hBc : B + c ≤ 213) :
    Keeps (C + 213) P TOP m0 m' ∧ Same 0 C m0 m' ∧ Same (C + B + c) (C + 213) m0 m' :=
  ⟨k0.trans (k1.mono (by omega) hlo hhi), s0.trans (s1.mono le_rfl (by omega)),
    f0.trans (k1.same le_rfl (Or.inl (by omega)))⟩

@[expose] public def CvTree (w : ℕ) (L : CvLay) (D : CvData) (m : Mem w) : Prop :=
  ∃ ids : ℕ → ℕ → ℕ, ∀ h, h ≤ L.H →
    (∀ t, t < (L.q + 1) * 2 ^ (L.H - h) →
      m (BitVec.ofNat w (levelBase L.L0 (L.q + 1) L.H h + t)) =
        some (.word (BitVec.ofNat w (ids h t))) ∧ ids h t < L.K + 2) ∧
    CanonicalAt (fun j : Fin (L.q + 1) ↦ tableVec D.T L.M L.q j.val) L.H h
      (fun j o ↦ ids h (j.val * 2 ^ (L.H - h) + o))

public theorem cvTree_same {w : ℕ} {L : CvLay} {D : CvData} {m m' : Mem w} (t : CvTree w L D m)
    (sm : Same L.P (L.L0 + 2 * L.K) m m') (hP : L.P ≤ L.L0) (fits : L.L0 + 2 * L.K ≤ 2 ^ w) :
    CvTree w L D m' := by
  obtain ⟨ids, hids⟩ := t
  refine ⟨ids, fun h hh => ⟨fun x hx => ?_, (hids h hh).2⟩⟩
  have e := levelBase_end (L0 := L.L0) (Q := L.q + 1) (H := L.H) h hh
  have l := le_levelBase (L0 := L.L0) (Q := L.q + 1) (H := L.H) h
  have hK : L.K = (L.q + 1) * 2 ^ L.H := rfl
  refine ⟨(sm.read (by omega) (by omega) (by omega)).trans ((hids h hh).1 x hx).1,
    ((hids h hh).1 x hx).2⟩

@[expose] public def cvSegA (C : ℕ) : Stmt :=
  .seq (invPosProgram (C + 8)) (.seq (dfGatherProgram (C + 14))
    (.seq (dfGatherProgram (C + 21)) (canonTreeProgram (C + 28))))

public theorem cvSegA_spec {w C : ℕ} {L : CvLay} {D : CvData} {m0 : Mem w}
    (hc : CvChain w C L) (S : CvSem L D) (hm : CvMem w C L D m0) (hM : 0 < L.M) :
    MemSpec (cvSegA C) m0 fun k m ↦
      Keeps (C + 213) L.P (L.OR + 3 * L.cap) m0 m ∧ Same 0 C m0 m ∧
      Same (C + 65) (C + 213) m0 m ∧
      InvPosWords L.P L.n L.z L.N' D.mu m ∧
      (∀ i, i ≤ L.N → m (BitVec.ofNat w (L.CBl + i)) =
        some (.word (BitVec.ofNat w (clsAt D.lam L.N L.q D.rid i)))) ∧
      (∀ i, i ≤ L.N' → m (BitVec.ofNat w (L.CBm + i)) =
        some (.word (BitVec.ofNat w (clsAt D.mu L.N' L.q D.rid i)))) ∧
      CvTree w L D m ∧
      k ≤ 44 * L.N' + 51 * L.N + 51 * L.N' + 23 + (86 * L.R + 1103) * (L.M + L.M * L.q) := by
  obtain ⟨c0, c1, c2, c3, c4, c5, c6, c7, c8, c9, c10, c11, c12, c13, c14, c15, c16, c17, c18,
    c19, c20, c21, c22, c23, c24, c25, c26, c27, c28, c29, c30, c31, c32, c33, c34, c35, c36⟩ := hc
  have hK : L.K = (L.q + 1) * 2 ^ L.H := rfl
  have muLt : ∀ j, j < L.N' → D.mu j < L.n := fun j hj => by
    obtain ⟨i, hi, e⟩ := S.muIn j hj; rw [← e]; exact S.lamLt i hi
  have ctl := hm.ctrl
  unfold cvSegA
  refine MemSpec.bind (invPosProgram_spec (C := C + 8) (A := L.MA) (P := L.P) (N := L.N')
    (n := L.n) (z := L.z) (ids := D.mu) (by omega) (by omega) (by omega) muLt S.muDistinct
    hm.clean (cvc ctl 8 rfl) (cvc ctl 9 rfl) (cvc ctl 10 rfl)
    (cvc ctl 13 rfl) hm.muCells) ?_
  rintro k1 m1 ⟨inv1, kp1, s1, ck1⟩
  obtain ⟨K1, S1, F1⟩ := cv_frame_step (B := 8) (c := 6) (Keeps.refl (C + 213) L.P (L.OR + 3 * L.cap) m0) (Same.refl _ _ m0)
    (Same.refl _ _ m0) kp1 s1
    (by omega) le_rfl (by omega) (by omega)
  refine MemSpec.bind (dfGather_spec (G := C + 14) (A := L.LA) (RB := L.RB) (CB := L.CBl)
    (N := L.N) (n := L.n) (q := L.q) (ids := D.lam) (rid := D.rid) (by omega) (by omega)
    (by omega) (by omega) (by omega) S.lamLt
    (cvs ctl F1 14 rfl)
    (cvs ctl F1 15 rfl)
    (cvs ctl F1 16 rfl)
    (cvs ctl F1 17 rfl)
    (cvs ctl F1 20 rfl)
    (fun j hj => (K1.read (by omega) (by omega) (Or.inl (by omega))).trans (hm.lamCells j hj))
    (fun v hv => (K1.read (by omega) (by omega) (Or.inl (by omega))).trans (hm.ridCells v hv)))
    ?_
  rintro k2 m2 ⟨cl2, kp2, s2, ck2⟩
  obtain ⟨K2, S2, F2⟩ := cv_frame_step (B := 14) (c := 7) K1 S1 (F1.mono (by omega) le_rfl) kp2 s2
    (by omega) (by omega) (by omega) (by omega)
  refine MemSpec.bind (dfGather_spec (G := C + 21) (A := L.MA) (RB := L.RB) (CB := L.CBm)
    (N := L.N') (n := L.n) (q := L.q) (ids := D.mu) (rid := D.rid) (by omega) (by omega)
    (by omega) (by omega) (by omega) muLt
    (cvs ctl F2 21 rfl)
    (cvs ctl F2 22 rfl)
    (cvs ctl F2 23 rfl)
    (cvs ctl F2 24 rfl)
    (cvs ctl F2 27 rfl)
    (fun j hj => (K2.read (by omega) (by omega) (Or.inl (by omega))).trans (hm.muCells j hj))
    (fun v hv => (K2.read (by omega) (by omega) (Or.inl (by omega))).trans (hm.ridCells v hv)))
    ?_
  rintro k3 m3 ⟨cl3, kp3, s3, ck3⟩
  obtain ⟨K3, S3, F3⟩ := cv_frame_step (B := 21) (c := 7) K2 S2 (F2.mono (by omega) le_rfl) kp3 s3 (by omega) (by omega) (by omega) (by omega)
  have Mlt : L.M ≤ 2 ^ L.H := cv_MH S
  have Kge : 1 ≤ L.K := Nat.mul_pos (by omega) (Nat.two_pow_pos _)
  refine MemSpec.mono (canonTree_spec (C := C + 28) (Tb := L.Tb) (L0 := L.L0) (M := L.M)
    (q := L.q) (H := L.H) (s := L.K + 2) (R := L.R) (HA := L.HA) (LA := L.LO) (a := L.ta)
    (b := L.tb) (out := L.tout) (K := L.K) (T := D.T) hM S.hH hK (by omega) (by omega)
    (by omega) (by omega) (by omega) (by omega) (by omega) (by omega) c34 (by omega) (by omega)
    (by rw [show L.K + 2 = L.K + 2 from rfl]; exact c36)
    (cvs ctl F3 31 rfl)
    (cvs ctl F3 32 rfl)
    (cvs ctl F3 33 rfl)
    (cvs ctl F3 34 rfl)
    (cvs ctl F3 35 rfl)
    (cvs ctl F3 36 rfl)
    (cvs ctl F3 37 rfl)
    (cvs ctl F3 52 rfl)
    (cvs ctl F3 53 rfl)
    (cvs ctl F3 54 rfl)
    (cvs ctl F3 55 rfl)
    (cvs ctl F3 56 rfl)
    (cvs ctl F3 57 rfl)
    (cvs ctl F3 58 rfl)
    (cvs ctl F3 59 rfl)
    (cvs ctl F3 64 rfl)
    (fun t ht => (K3.read (by omega) (by omega) (Or.inl (by omega))).trans (hm.tabCells t ht)))
    ?_
  rintro k4 m4 ⟨ids, -, hids, kp4, s4, ck4⟩
  obtain ⟨K4, S4, F4⟩ := cv_frame_step (B := 28) (c := 37) K3 S3 (F3.mono (by omega) le_rfl) kp4 s4 (by omega) (by omega) (by omega) (by omega)

  have same34 : Same L.P L.L0 m3 m4 := kp4.same (by omega) (Or.inl le_rfl)
  have same23 : Same L.P L.CBm m2 m3 := kp3.same (by omega) (Or.inl le_rfl)
  have same12 : Same L.P L.CBl m1 m2 := kp2.same (by omega) (Or.inl le_rfl)
  refine ⟨K4, S4, F4.mono (by omega) le_rfl, fun p hp => ?_, fun i hi => ?_, fun i hi => ?_,
    ⟨ids, hids⟩, by omega⟩
  · rw [same34.read (by omega) (by omega) (by omega), same23.read (by omega) (by omega) (by omega),
      same12.read (by omega) (by omega) (by omega)]
    exact inv1 p hp
  · rw [same34.read (by omega) (by omega) (by omega), same23.read (by omega) (by omega) (by omega)]
    exact cl2 i hi
  · rw [same34.read (by omega) (by omega) (by omega)]
    exact cl3 i hi

public theorem cvu {w a b : ℕ} {m : Mem w} {v x : Value w} (h : m (BitVec.ofNat w a) = some x)
    (ne : a ≠ b := by omega) (fa : a < 2 ^ w := by omega) (fb : b < 2 ^ w := by omega) :
    BaselineAudit.cellUpdate m b v (BitVec.ofNat w a) = some x := by
  rw [cellUpdate_other _ _ fa fb ne]; exact h

public theorem cvw {w a b : ℕ} {m : Mem w} {v : Value w} (e : a = b := by omega) :
    BaselineAudit.cellUpdate m b v (BitVec.ofNat w a) = some v := by
  subst e; exact cellUpdate_same _ _ _

public theorem cv_sub_spec {w : ℕ} {m : Mem w} {dst aSlot bSlot a b v : ℕ}
    (aCell : m (BitVec.ofNat w aSlot) = some (.word (BitVec.ofNat w a)))
    (bCell : m (BitVec.ofNat w bSlot) = some (.word (BitVec.ofNat w b))) (hv : a - b = v)
    (aFits : aSlot < 2 ^ w := by omega) (bFits : bSlot < 2 ^ w := by omega)
    (dstFits : dst < 2 ^ w := by omega) (bLt : b < 2 ^ w := by omega) (le : b ≤ a := by omega) :
    MemSpec (subCells dst aSlot bSlot) m
      (Writes 7 (BaselineAudit.cellUpdate m dst (.word (BitVec.ofNat w v)))) := by
  subst hv; exact subCells_spec aCell bCell

public theorem cv_bump_spec {w : ℕ} {m : Mem w} {dst aSlot bSlot mult a b v : ℕ}
    (aCell : m (BitVec.ofNat w aSlot) = some (.word (BitVec.ofNat w a)))
    (bCell : m (BitVec.ofNat w bSlot) = some (.word (BitVec.ofNat w b))) (hv : a + mult * b = v)
    (twoFits : 2 < 2 ^ w := by omega) (aFits : aSlot < 2 ^ w := by omega)
    (bFits : bSlot < 2 ^ w := by omega) (dstFits : dst < 2 ^ w := by omega) :
    MemSpec (bumpCell dst aSlot bSlot mult) m
      (Writes (mult + 7) (BaselineAudit.cellUpdate m dst (.word (BitVec.ofNat w v)))) := by
  subst hv; exact bumpCell_spec aCell bCell

public theorem cv_pw_get {w b i : ℕ} {l : List ℕ} {m : Mem w} (pw : PositionWords b l m)
    (hi : i < l.length) :
    m (BitVec.ofNat w (b + i)) = some (.word (BitVec.ofNat w (l.getD i 0))) := by
  rw [List.getD_eq_getElem _ _ hi]; exact pw i hi

public theorem cv_keyfit {x k i B cap R : ℕ} (hx : x < B) (hk : k ≤ cap) (hi : i < k)
    (h : (B + 1) * cap ≤ 2 ^ R) : (x * 0 + x) * k + i < 2 ^ R := by
  simp only [Nat.mul_zero, Nat.zero_add]
  have h1 : x * k ≤ x * cap := Nat.mul_le_mul_left _ hk
  have h2 : x * cap + cap ≤ (B + 1) * cap := by nlinarith
  omega

public theorem cv_predL_sum {L : CvLay} {D : CvData} (S : CvSem L D) :
    ∑ s ∈ range (2 ^ L.H), (bd (predPos D.lam L.N D.pr (D.F s))).card = (cvPredL L D).length := by
  unfold cvPredL
  rw [cv_predList_length (cv_MH S) S.hF]
  symm
  refine Finset.sum_subset (range_subset_range.mpr (cv_MH S)) fun s _ hns => ?_
  rw [S.hF s (by simpa using hns)]
  simp [predPos, posSet]

public theorem cv_predM_sum {L : CvLay} {D : CvData} (S : CvSem L D) :
    ∑ s ∈ range (2 ^ L.H), (bd (predPos D.mu L.N' D.pr (D.F s))).card = (cvPredM L D).length := by
  unfold cvPredM
  rw [cv_predList_length (cv_MH S) S.hF]
  symm
  refine Finset.sum_subset (range_subset_range.mpr (cv_MH S)) fun s _ hns => ?_
  rw [S.hF s (by simpa using hns)]
  simp [predPos, posSet]

@[expose] public def cvSegB1 (C : ℕ) : Stmt :=
  .seq (dfScanProgram (C + 65)) (.seq (copyWordCell (C + 70) (C + 93)) (runsToEventsProgram (C + 90)))

@[expose] public def cvSegB2 (C : ℕ) : Stmt :=
  .seq (subCells (C + 99) (C + 93) (C + 101))
  (.seq (copyWordCell (C + 99) (C + 113))
  (.seq (bumpCell (C + 114) (C + 106) (C + 99) 2)
  (evSortOddProgram (C + 99))))

@[expose] public def cvSegB (C : ℕ) : Stmt := .seq (cvSegB1 C) (cvSegB2 C)

@[expose] public def cvCostB1 (L : CvLay) (D : CvData) : ℕ :=
  215 * (2 * L.H * (cvPredL L D).length + (L.N + 1)) + 77 * (L.N + 1) + 36 * (L.H + 1) + 6 +
    (64 * cvLsrc L D + 40 * L.M + 10) + 4

@[expose] public def cvCostB2 (L : CvLay) (D : CvData) : ℕ :=
  ((20 * (cvL4 L D).length + 23) * L.R + 255 * (cvL4 L D).length + 86) + 20

public theorem cvSegB1_spec {w C : ℕ} {L : CvLay} {D : CvData} {m0 m : Mem w}
    (hc : CvChain w C L) (S : CvSem L D) (hm : CvMem w C L D m0)
    (K0 : Keeps (C + 213) L.P (L.OR + 3 * L.cap) m0 m) (S0 : Same 0 C m0 m)
    (F0 : Same (C + 65) (C + 213) m0 m)
    (cls : ∀ i, i ≤ L.N → m (BitVec.ofNat w (L.CBl + i)) =
      some (.word (BitVec.ofNat w (clsAt D.lam L.N L.q D.rid i))))
    (tr : CvTree w L D m) :
    MemSpec (cvSegB1 C) m fun k m' ↦
      Keeps (C + 213) L.P (L.OR + 3 * L.cap) m0 m' ∧ Same 0 C m0 m' ∧
      Same (C + 99) (C + 213) m0 m' ∧ Same L.P (L.L0 + 2 * L.K) m m' ∧
      PositionWords L.EB (cvL4 L D) m' ∧
      m' (BitVec.ofNat w (C + 93)) =
        some (.word (BitVec.ofNat w (L.EB + (cvPredL L D).length + 2 * cvLsrc L D))) ∧
      k ≤ cvCostB1 L D := by
  obtain ⟨c0, c1, c2, c3, c4, c5, c6, c7, c8, c9, c10, c11, c12, c13, c14, c15, c16, c17, c18,
    c19, c20, c21, c22, c23, c24, c25, c26, c27, c28, c29, c30, c31, c32, c33, c34, c35, c36⟩ := hc
  have hK : L.K = (L.q + 1) * 2 ^ L.H := rfl
  have ctl := hm.ctrl
  have Kge : 1 ≤ L.K := Nat.mul_pos (by omega) (Nat.two_pow_pos _)
  have pRw : 2 ^ L.R ≤ 2 ^ w := Nat.pow_le_pow_right (by norm_num) c34
  have idFit : L.K + 2 ≤ 2 ^ w := by
    have : L.K + 2 ≤ (L.K + 2) * (L.K + 2) * L.K :=
      (Nat.le_mul_of_pos_right _ (by omega)).trans (Nat.le_mul_of_pos_right _ Kge)
    omega
  have hpl : (cvPredL L D).length ≤ L.M * (L.N + 1) := cv_predL_le S
  have hpl' : (dfPredList D.lam L.N (fun x => D.rv (D.rid x)) D.F L.H (L.N + 2)).length ≤
      L.M * (L.N + 1) := hpl
  have hLs : 2 * cvLsrc L D ≤ L.M * (L.N + 1) := cv_Lsrc_le S
  have eL : cvLsrc L D = evRunTotal D.runs L.M := rfl
  have hMN : L.M * (L.N + 2) = L.M * (L.N + 1) + L.M := by ring
  obtain ⟨ids, hids⟩ := tr
  unfold cvSegB1

  refine MemSpec.bind (dfScanPred_spec (D := C + 65) (CB := L.CBl) (LT := L.LT) (SB := L.SB)
    (EB := L.EB) (W := L.N + 2) (N := L.N) (H := L.H) (q := L.q) (M := L.M) (L0 := L.L0)
    (sId := L.K + 2) (T := D.T) (ids := ids) (rv := D.rv) (F := D.F) (σ := D.lam)
    (repId := D.rid) S.hok S.hid S.hF hids idFit (by omega) (by omega) (by omega) (by omega)
    (by omega) (by omega)
    (cvs ctl F0 66 rfl) (cvs ctl F0 67 rfl) (cvs ctl F0 68 rfl) (cvs ctl F0 69 rfl)
    (cvs ctl F0 70 rfl) (cvs ctl F0 81 rfl) (cvs ctl F0 82 rfl) (cvs ctl F0 84 rfl)
    (cvs ctl F0 85 rfl) (cvs ctl F0 86 rfl) (cvs ctl F0 87 rfl) (cvs ctl F0 88 rfl)
    (cvs ctl F0 89 rfl) cls) ?_
  rintro k5 m5 ⟨pw5, h5, kp5, s5, ck5⟩
  replace pw5 : PositionWords L.EB (cvPredL L D) m5 := pw5
  replace h5 : m5 (BitVec.ofNat w (C + 70)) =
      some (.word (BitVec.ofNat w (L.EB + (cvPredL L D).length))) := h5
  obtain ⟨K5, S5, F5⟩ := cv_frame_step (B := 65) (c := 25) K0 S0 (F0.mono (by omega) le_rfl) kp5
    s5 (by omega) (by omega) (by omega) (by omega)

  refine MemSpec.bind (copyWordCell_spec (src := C + 70) (dst := C + 93) h5) ?_
  rintro k6 m6 ⟨rfl, rfl⟩
  have K6 := K5.update (a := C + 93)
    (v := .word (BitVec.ofNat w (L.EB + (cvPredL L D).length))) (by omega) (Or.inl (by omega))
  have S6 := S5.update (a := C + 93)
    (v := .word (BitVec.ofNat w (L.EB + (cvPredL L D).length))) (by omega) (Or.inr (by omega))
  have F6 : Same (C + 99) (C + 213) m0 _ := (F5.mono (by omega) le_rfl).update (a := C + 93)
    (v := .word (BitVec.ofNat w (L.EB + (cvPredL L D).length))) (by omega) (Or.inl (by omega))

  refine MemSpec.mono (runsToEventsProgram_spec (C := C + 90) (D := L.SD)
    (EB := L.EB + (cvPredL L D).length) (W := L.N + 2) (M := L.M) (ptr := D.ptr) (runs := D.runs)
    (by omega) (by omega) (fun s hs => by have := hm.runsAt s hs; omega) (by omega)
    (cvu (cvs ctl F5 90 rfl)) (cvu (cvs ctl F5 91 rfl)) (cvu (cvs ctl F5 92 rfl)) cvw
    (fun s hs => ⟨(K6.read (by omega) (by omega) (Or.inl (by omega))).trans (hm.dir s hs).1,
      (K6.read (by omega) (by omega) (Or.inl (by omega))).trans (hm.dir s hs).2⟩)
    (fun s hs => evRPW_frame (hm.data s hs) fun a h1 h2 => by
      have := hm.runsAt s hs
      exact K6.read (by omega) (by omega) (Or.inl (by omega)))) ?_
  rintro k7 m7 ⟨pw7, -, h7, kp7, s7, ck7⟩
  obtain ⟨K7, S7, F7⟩ := cv_frame_step (B := 90) (c := 9) K6 S6 F6 kp7 s7 (by omega) (by omega)
    (by omega) (by omega)
  have pw7a : PositionWords L.EB (cvPredL L D) m7 := evPW_frame pw5 fun j hj => by
    rw [kp7.read (by omega) (by omega) (Or.inl (by omega)),
      cellUpdate_other _ _ (by omega) (by omega) (by omega)]
  refine ⟨K7, S7, F7, ?_, positionWords_append pw7a pw7,
    by rw [show C + 93 = C + 90 + 3 by omega, eL]; exact h7, ?_⟩
  · have a1 : Same L.P (L.L0 + 2 * L.K) m m5 := kp5.same (by omega) (Or.inl (by omega))
    have a2 := a1.update (a := C + 93)
      (v := .word (BitVec.ofNat w (L.EB + (cvPredL L D).length))) (by omega) (Or.inl (by omega))
    exact a2.trans (kp7.same (by omega) (Or.inl (by omega)))
  · have e5 := cv_predL_sum S
    rw [e5] at ck5
    unfold cvCostB1
    rw [← eL] at ck7
    omega

public theorem cvSegB2_spec {w C : ℕ} {L : CvLay} {D : CvData} {m0 m : Mem w}
    (hc : CvChain w C L) (S : CvSem L D) (hm : CvMem w C L D m0)
    (K0 : Keeps (C + 213) L.P (L.OR + 3 * L.cap) m0 m) (S0 : Same 0 C m0 m)
    (F0 : Same (C + 99) (C + 213) m0 m)
    (pw4 : PositionWords L.EB (cvL4 L D) m)
    (h93 : m (BitVec.ofNat w (C + 93)) =
        some (.word (BitVec.ofNat w (L.EB + (cvPredL L D).length + 2 * cvLsrc L D)))) :
    MemSpec (cvSegB2 C) m fun k m' ↦
      Keeps (C + 213) L.P (L.OR + 3 * L.cap) m0 m' ∧ Same 0 C m0 m' ∧
      Same (C + 124) (C + 213) m0 m' ∧ Same L.P (L.L0 + 2 * L.K) m m' ∧
      PositionWords L.OB4 (cvO4 L D) m' ∧
      m' (BitVec.ofNat w (C + 123)) = some (.word (BitVec.ofNat w (cvO4 L D).length)) ∧
      k ≤ cvCostB2 L D := by
  obtain ⟨c0, c1, c2, c3, c4, c5, c6, c7, c8, c9, c10, c11, c12, c13, c14, c15, c16, c17, c18,
    c19, c20, c21, c22, c23, c24, c25, c26, c27, c28, c29, c30, c31, c32, c33, c34, c35, c36⟩ := hc
  have hK : L.K = (L.q + 1) * 2 ^ L.H := rfl
  have ctl := hm.ctrl
  have hpl : (cvPredL L D).length ≤ L.M * (L.N + 1) := cv_predL_le S
  have hLs : 2 * cvLsrc L D ≤ L.M * (L.N + 1) := cv_Lsrc_le S
  have hMN : L.M * (L.N + 2) = L.M * (L.N + 1) + L.M := by ring
  have hk4 : (cvL4 L D).length = (cvPredL L D).length + 2 * cvLsrc L D := by
    unfold cvL4; rw [List.length_append, cv_evL_length]
  have hk4c : (cvL4 L D).length ≤ L.cap := by omega
  unfold cvSegB2
  refine MemSpec.bind (cv_sub_spec (dst := C + 99) (aSlot := C + 93) (bSlot := C + 101)
    (v := (cvL4 L D).length) h93 (cvs ctl F0 101 rfl) (by omega)) ?_
  rintro k8 m8 ⟨rfl, rfl⟩
  refine MemSpec.bind (copyWordCell_spec (src := C + 99) (dst := C + 113) cvw) ?_
  rintro k9 m9 ⟨rfl, rfl⟩
  refine MemSpec.bind (cv_bump_spec (dst := C + 114) (aSlot := C + 106) (bSlot := C + 99)
    (mult := 2) (v := L.out4 + 2 * (cvL4 L D).length) (cvu (cvu (cvs ctl F0 106 rfl)))
    (cvu cvw) rfl) ?_
  rintro k10 m10 ⟨rfl, rfl⟩
  refine MemSpec.mono (evSortOdd_spec (C := C + 99) (k := (cvL4 L D).length) (s := 0)
    (A := L.EB) (B := L.EB) (R := L.R) (a := L.a4) (b := L.b4) (out := L.out4) (OB := L.OB4)
    (hi := fun i => (cvL4 L D).getD i 0) (lo := fun i => (cvL4 L D).getD i 0)
    (by omega) (by omega) (by omega) (by omega) (by omega) (by omega) (by omega) (by omega) c34
    (fun i hi => cv_keyfit (B := L.M * (L.N + 2)) (cv_l4_mem S (cv_getD_mem hi)).2 hk4c hi c35)
    (cvu (cvu cvw)) (cvu (cvu (cvu (cvs ctl F0 100 rfl))))
    (cvu (cvu (cvu (cvs ctl F0 101 rfl)))) (cvu (cvu (cvu (cvs ctl F0 102 rfl))))
    (cvu (cvu (cvu (cvs ctl F0 103 rfl)))) (cvu (cvu (cvu (cvs ctl F0 104 rfl))))
    (cvu (cvu (cvu (cvs ctl F0 105 rfl)))) (cvu (cvu (cvu (cvs ctl F0 106 rfl))))
    (cvu cvw) cvw (cvu (cvu (cvu (cvs ctl F0 115 rfl))))
    (fun i hi => cvu (cvu (cvu (cv_pw_get pw4 hi))))
    (fun i hi => cvu (cvu (cvu (cv_pw_get pw4 hi))))) ?_
  rintro kS mS ⟨O, hO, -, -, pwO, lenO, kpS, sS, ckS⟩
  have eO : O = cvO4 L D := by
    rw [hO]; unfold cvO4; congr 2
    simp only [Nat.mul_zero, Nat.zero_add]
    exact evMap_getD _
  subst eO
  have K10 := ((K0.update (a := C + 99) (v := .word (BitVec.ofNat w (cvL4 L D).length))
    (by omega) (Or.inl (by omega))).update (a := C + 113)
    (v := .word (BitVec.ofNat w (cvL4 L D).length)) (by omega) (Or.inl (by omega))).update
    (a := C + 114) (v := .word (BitVec.ofNat w (L.out4 + 2 * (cvL4 L D).length))) (by omega)
    (Or.inl (by omega))
  have S10 := ((S0.update (a := C + 99) (v := .word (BitVec.ofNat w (cvL4 L D).length))
    (by omega) (Or.inr (by omega))).update (a := C + 113)
    (v := .word (BitVec.ofNat w (cvL4 L D).length)) (by omega) (Or.inr (by omega))).update
    (a := C + 114) (v := .word (BitVec.ofNat w (L.out4 + 2 * (cvL4 L D).length))) (by omega)
    (Or.inr (by omega))
  have F10 := (((F0.mono (lo' := C + 124) (by omega) le_rfl).update (a := C + 99)
    (v := .word (BitVec.ofNat w (cvL4 L D).length))
    (by omega) (Or.inl (by omega))).update (a := C + 113)
    (v := .word (BitVec.ofNat w (cvL4 L D).length)) (by omega) (Or.inl (by omega))).update
    (a := C + 114) (v := .word (BitVec.ofNat w (L.out4 + 2 * (cvL4 L D).length))) (by omega)
    (Or.inl (by omega))
  obtain ⟨KS, SS, FS⟩ := cv_frame_step (B := 99) (c := 25) K10 S10 F10 kpS
    (sS.mono le_rfl (by omega)) (by omega) (by omega) (by omega) (by omega)
  refine ⟨KS, SS, FS, ?_, pwO, by rw [show C + 123 = C + 99 + 24 by omega]; exact lenO, ?_⟩
  · have a4 := (((Same.refl L.P (L.L0 + 2 * L.K) m).update (a := C + 99)
      (v := .word (BitVec.ofNat w (cvL4 L D).length))
      (by omega) (Or.inl (by omega))).update (a := C + 113)
      (v := .word (BitVec.ofNat w (cvL4 L D).length)) (by omega) (Or.inl (by omega))).update
      (a := C + 114) (v := .word (BitVec.ofNat w (L.out4 + 2 * (cvL4 L D).length))) (by omega)
      (Or.inl (by omega))
    exact a4.trans (kpS.same (by omega) (Or.inl (by omega)))
  · unfold cvCostB2
    omega

public theorem cv_WR {w C : ℕ} {L : CvLay} (hc : CvChain w C L) (hM : 0 < L.M) :
    L.M * (L.N + 2) < 2 ^ L.R ∧ 2 ^ L.R ≤ 2 ^ w := by
  have c32 := hc.c32
  have c35 := hc.c35
  have h1 : 1 ≤ L.M * (L.N + 2) := Nat.mul_pos hM (by omega)
  have h2 : L.M * (L.N + 2) + 1 ≤ (L.M * (L.N + 2) + 1) * L.cap :=
    Nat.le_mul_of_pos_right _ (by omega)
  exact ⟨by omega, Nat.pow_le_pow_right (by norm_num) hc.c34⟩

public theorem invPosFn_cases (ids : ℕ → ℕ) (N z p : ℕ) :
    invPosFn ids N z p < N ∨ invPosFn ids N z p = z := by
  classical
  unfold invPosFn
  split
  · rename_i h; exact Or.inl (Nat.find_spec h).1
  · exact Or.inr rfl

@[expose] public def cvSegC1 (C : ℕ) : Stmt :=
  .seq (copyWordCell (C + 123) (C + 125)) (expandPairsProgram (C + 124))

@[expose] public def cvSegC3 (C : ℕ) : Stmt :=
  .seq (subCells (C + 156) (C + 127) (C + 157))
  (.seq (copyWordCell (C + 136) (C + 163)) (toggleProgram (C + 156)))

public theorem cvSegC1_spec {w C : ℕ} {L : CvLay} {D : CvData} {m0 m : Mem w}
    (hc : CvChain w C L) (S : CvSem L D) (hm : CvMem w C L D m0) (hM : 0 < L.M)
    (K0 : Keeps (C + 213) L.P (L.OR + 3 * L.cap) m0 m) (S0 : Same 0 C m0 m)
    (F0 : Same (C + 124) (C + 213) m0 m)
    (pw : PositionWords L.OB4 (cvO4 L D) m)
    (h123 : m (BitVec.ofNat w (C + 123)) = some (.word (BitVec.ofNat w (cvO4 L D).length))) :
    MemSpec (cvSegC1 C) m fun k m' ↦
      Keeps (C + 213) L.P (L.OR + 3 * L.cap) m0 m' ∧ Same 0 C m0 m' ∧
      Same (C + 131) (C + 213) m0 m' ∧ Same L.P L.X5 m m' ∧
      PositionWords L.X5 (cvEx L D) m' ∧
      m' (BitVec.ofNat w (C + 127)) = some (.word (BitVec.ofNat w (L.X5 + (cvEx L D).length))) ∧
      k ≤ 4 + (29 * (cvEx L D).length + 40 * ((cvO4 L D).length / 2) + 9) := by
  obtain ⟨WR, Rw⟩ := cv_WR hc hM
  obtain ⟨c0, c1, c2, c3, c4, c5, c6, c7, c8, c9, c10, c11, c12, c13, c14, c15, c16, c17, c18,
    c19, c20, c21, c22, c23, c24, c25, c26, c27, c28, c29, c30, c31, c32, c33, c34, c35, c36⟩ := hc
  have ctl := hm.ctrl
  have hpl : (cvPredL L D).length ≤ L.M * (L.N + 1) := cv_predL_le S
  have hLs : 2 * cvLsrc L D ≤ L.M * (L.N + 1) := cv_Lsrc_le S
  have hMN : L.M * (L.N + 2) = L.M * (L.N + 1) + L.M := by ring
  have hMN' : L.M * (L.N + 1) = L.M * L.N + L.M := by ring
  have hk4 : (cvL4 L D).length = (cvPredL L D).length + 2 * cvLsrc L D := by
    unfold cvL4; rw [List.length_append, cv_evL_length]
  have hO4 := cv_O4_le (L := L) (D := D)
  have hE := cv_E_le (L := L) (D := D)
  have hEx := cv_ex_length S
  obtain ⟨ps, -, pg⟩ := cv_sort_props (oddPart (cvL4 L D))
  have psO : ((List.range (cvO4 L D).length).map (fun r => (cvO4 L D).getD r 0)).Pairwise
      (· < ·) := by unfold cvO4; rw [pg]; exact ps
  unfold cvSegC1
  refine MemSpec.bind (copyWordCell_spec (src := C + 123) (dst := C + 125) h123) ?_
  rintro k1 m1 ⟨rfl, rfl⟩
  refine MemSpec.mono (expandPairsProgram_spec (C := C + 124) (K := L.OB4)
    (L := (cvO4 L D).length) (EB := L.X5) (key := fun r => (cvO4 L D).getD r 0)
    (by omega) (by omega) (by unfold cvEx at hEx; omega)
    (fun r hr => by have := (cv_O4_mem S (cv_getD_mem hr)).2; omega)
    (fun u hu => le_of_lt (evSorted_lt psO (by omega) (by omega)))
    cvw (cvu (cvs ctl F0 126 rfl)) (cvu (cvs ctl F0 127 rfl))
    (fun r hr => cvu (cv_pw_get pw hr))) ?_
  rintro k2 m2 ⟨pw2, h2, kp2, s2, ck2⟩
  have K1 := K0.update (a := C + 125) (v := .word (BitVec.ofNat w (cvO4 L D).length)) (by omega)
    (Or.inl (by omega))
  have S1 := S0.update (a := C + 125) (v := .word (BitVec.ofNat w (cvO4 L D).length)) (by omega)
    (Or.inr (by omega))
  have F1 := (F0.mono (lo' := C + 131) (by omega) le_rfl).update (a := C + 125)
    (v := .word (BitVec.ofNat w (cvO4 L D).length)) (by omega) (Or.inl (by omega))
  obtain ⟨K2, S2, F2⟩ := cv_frame_step (B := 124) (c := 7) K1 S1 F1 kp2 s2 (by omega) (by omega)
    (by unfold cvEx at hEx; omega) (by omega)
  refine ⟨K2, S2, F2, ?_, pw2, by rw [show C + 127 = C + 124 + 3 by omega]; exact h2, ?_⟩
  · exact ((Same.refl L.P L.X5 m).update (a := C + 125)
      (v := .word (BitVec.ofNat w (cvO4 L D).length)) (by omega) (Or.inl (by omega))).trans
      (kp2.same (by omega) (Or.inl le_rfl))
  · have e : (cvEx L D).length = (evExpandPairs (fun r => (cvO4 L D).getD r 0)
        ((cvO4 L D).length / 2)).length := rfl
    omega

public theorem cvSegC2_spec {w C : ℕ} {L : CvLay} {D : CvData} {m0 m : Mem w}
    (hc : CvChain w C L) (S : CvSem L D) (hm : CvMem w C L D m0)
    (K0 : Keeps (C + 213) L.P (L.OR + 3 * L.cap) m0 m) (S0 : Same 0 C m0 m)
    (F0 : Same (C + 131) (C + 213) m0 m)
    (cls : ∀ i, i ≤ L.N' → m (BitVec.ofNat w (L.CBm + i)) =
      some (.word (BitVec.ofNat w (clsAt D.mu L.N' L.q D.rid i))))
    (tr : CvTree w L D m) :
    MemSpec (dfScanProgram (C + 131)) m fun k m' ↦
      Keeps (C + 213) L.P (L.OR + 3 * L.cap) m0 m' ∧ Same 0 C m0 m' ∧
      Same (C + 156) (C + 213) m0 m' ∧ Same L.P L.LT' m m' ∧ Same 0 (C + 131) m m' ∧
      PositionWords L.EB6 (cvPredM L D) m' ∧
      m' (BitVec.ofNat w (C + 136)) =
        some (.word (BitVec.ofNat w (L.EB6 + (cvPredM L D).length))) ∧
      k ≤ 215 * (2 * L.H * (cvPredM L D).length + (L.N' + 1)) + 77 * (L.N' + 1) +
        36 * (L.H + 1) + 6 := by
  obtain ⟨c0, c1, c2, c3, c4, c5, c6, c7, c8, c9, c10, c11, c12, c13, c14, c15, c16, c17, c18,
    c19, c20, c21, c22, c23, c24, c25, c26, c27, c28, c29, c30, c31, c32, c33, c34, c35, c36⟩ := hc
  have hK : L.K = (L.q + 1) * 2 ^ L.H := rfl
  have ctl := hm.ctrl
  have Kge : 1 ≤ L.K := Nat.mul_pos (by omega) (Nat.two_pow_pos _)
  have pRw : 2 ^ L.R ≤ 2 ^ w := Nat.pow_le_pow_right (by norm_num) c34
  have idFit : L.K + 2 ≤ 2 ^ w := by
    have : L.K + 2 ≤ (L.K + 2) * (L.K + 2) * L.K :=
      (Nat.le_mul_of_pos_right _ (by omega)).trans (Nat.le_mul_of_pos_right _ Kge)
    omega
  have hN' := cv_N'_le S
  have hpm : (cvPredM L D).length ≤ L.M * (L.N' + 1) := cv_predM_le S
  have hpm' : (dfPredList D.mu L.N' (fun x => D.rv (D.rid x)) D.F L.H (L.N' + 2)).length ≤
      L.M * (L.N' + 1) := hpm
  have hMN : L.M * (L.N' + 1) ≤ L.M * (L.N + 2) := Nat.mul_le_mul_left _ (by omega)
  have hidm : ∀ j, j < L.N' → D.rid (D.mu j) < L.q := fun j hj => by
    obtain ⟨i, hi, e⟩ := S.muIn j hj; rw [← e]; exact S.hid i hi
  obtain ⟨ids, hids⟩ := tr
  refine MemSpec.mono (dfScanPred_spec (D := C + 131) (CB := L.CBm) (LT := L.LT') (SB := L.SB')
    (EB := L.EB6) (W := L.N' + 2) (N := L.N') (H := L.H) (q := L.q) (M := L.M) (L0 := L.L0)
    (sId := L.K + 2) (T := D.T) (ids := ids) (rv := D.rv) (F := D.F) (σ := D.mu)
    (repId := D.rid) S.hok hidm S.hF hids idFit (by omega) (by omega) (by omega) (by omega)
    (by omega) (by omega)
    (cvs ctl F0 132 rfl) (cvs ctl F0 133 rfl) (cvs ctl F0 134 rfl) (cvs ctl F0 135 rfl)
    (cvs ctl F0 136 rfl) (cvs ctl F0 147 rfl) (cvs ctl F0 148 rfl) (cvs ctl F0 150 rfl)
    (cvs ctl F0 151 rfl) (cvs ctl F0 152 rfl) (cvs ctl F0 153 rfl) (cvs ctl F0 154 rfl)
    (cvs ctl F0 155 rfl) cls) ?_
  rintro k5 m5 ⟨pw5, h5, kp5, s5, ck5⟩
  obtain ⟨K5, S5, F5⟩ := cv_frame_step (B := 131) (c := 25) K0 S0 (F0.mono (by omega) le_rfl) kp5
    s5 (by omega) (by omega) (by omega) (by omega)
  refine ⟨K5, S5, F5, kp5.same (by omega) (Or.inl le_rfl), s5, pw5,
    by rw [show C + 136 = C + 131 + 5 by omega]; exact h5, ?_⟩
  have e5 := cv_predM_sum S
  rw [e5] at ck5
  exact ck5

public theorem cvSegC3_spec {w C : ℕ} {L : CvLay} {D : CvData} {m0 m : Mem w}
    (hc : CvChain w C L) (S : CvSem L D) (hm : CvMem w C L D m0) (hM : 0 < L.M)
    (K0 : Keeps (C + 213) L.P (L.OR + 3 * L.cap) m0 m) (S0 : Same 0 C m0 m)
    (F0 : Same (C + 156) (C + 213) m0 m)
    (inv : InvPosWords L.P L.n L.z L.N' D.mu m)
    (pwX : PositionWords L.X5 (cvEx L D) m)
    (h127 : m (BitVec.ofNat w (C + 127)) = some (.word (BitVec.ofNat w (L.X5 + (cvEx L D).length))))
    (pwP : PositionWords L.EB6 (cvPredM L D) m)
    (h136 : m (BitVec.ofNat w (C + 136)) =
      some (.word (BitVec.ofNat w (L.EB6 + (cvPredM L D).length)))) :
    MemSpec (cvSegC3 C) m fun k m' ↦
      Keeps (C + 213) L.P (L.OR + 3 * L.cap) m0 m' ∧ Same 0 C m0 m' ∧
      Same (C + 169) (C + 213) m0 m' ∧ Same L.P (L.EB6 + (cvPredM L D).length) m m' ∧
      PositionWords L.EB6 (cvL8 L D) m' ∧
      m' (BitVec.ofNat w (C + 163)) = some (.word (BitVec.ofNat w (L.EB6 + (cvL8 L D).length))) ∧
      k ≤ 14 + 120 * (cvEx L D).length := by
  obtain ⟨WR, Rw⟩ := cv_WR hc hM
  obtain ⟨c0, c1, c2, c3, c4, c5, c6, c7, c8, c9, c10, c11, c12, c13, c14, c15, c16, c17, c18,
    c19, c20, c21, c22, c23, c24, c25, c26, c27, c28, c29, c30, c31, c32, c33, c34, c35, c36⟩ := hc
  have ctl := hm.ctrl
  have hN' := cv_N'_le S
  have hpm : (cvPredM L D).length ≤ L.M * (L.N' + 1) := cv_predM_le S
  have hMN : L.M * (L.N' + 1) ≤ L.M * (L.N + 2) := Nat.mul_le_mul_left _ (by omega)
  have hMN' : L.M * (L.N + 2) = L.M * L.N + 2 * L.M := by ring
  have hE := cv_E_le (L := L) (D := D)
  have hEx := cv_ex_length S
  unfold cvSegC3
  refine MemSpec.bind (cv_sub_spec (dst := C + 156) (aSlot := C + 127) (bSlot := C + 157)
    (v := (cvEx L D).length) h127 (cvs ctl F0 157 rfl) (by omega)) ?_
  rintro k1 m1 ⟨rfl, rfl⟩
  refine MemSpec.bind (copyWordCell_spec (src := C + 136) (dst := C + 163) (cvu h136)) ?_
  rintro k2 m2 ⟨rfl, rfl⟩
  refine MemSpec.mono (toggleProgram_spec (C := C + 156) (X := L.X5) (k := (cvEx L D).length)
    (LA := L.LA) (N := L.N) (P := L.P) (n := L.n) (TB := L.EB6 + (cvPredM L D).length)
    (W := L.N + 2) (W' := L.N' + 2) (N' := L.N') (v := fun t => (cvEx L D).getD t 0)
    (lam := D.lam) (pos := cvPos L D)
    (by omega) (by omega) (by omega) (by omega) (by omega) (by omega) (by omega) (by omega)
    (by omega) (by omega)
    (fun t ht => by have := (cv_ex_mem S (cv_getD_mem ht)).2; omega)
    (fun t ht => (cv_ex_mem S (cv_getD_mem ht)).1) S.lamLt
    (fun p _ => by
      rcases invPosFn_cases D.mu L.N' L.z p with h | h
      · show invPosFn D.mu L.N' L.z p < 2 ^ w; omega
      · show invPosFn D.mu L.N' L.z p < 2 ^ w; omega)
    (fun t ht => cvu (cvu (cv_pw_get pwX ht)))
    (fun i hi => cvu (cvu ((K0.read (by omega) (by omega) (Or.inl (by omega))).trans
      (hm.lamCells i hi))))
    (fun p hp => cvu (cvu (inv p hp)))
    (cvu cvw) (cvu (cvu (cvs ctl F0 157 rfl))) (cvu (cvu (cvs ctl F0 158 rfl)))
    (cvu (cvu (cvs ctl F0 159 rfl))) (cvu (cvu (cvs ctl F0 160 rfl)))
    (cvu (cvu (cvs ctl F0 161 rfl))) (cvu (cvu (cvs ctl F0 162 rfl))) cvw) ?_
  rintro k3 m3 ⟨pw3, h3, kp3, s3, ck3⟩
  have K2 := (K0.update (a := C + 156) (v := .word (BitVec.ofNat w (cvEx L D).length)) (by omega)
    (Or.inl (by omega))).update (a := C + 163)
    (v := .word (BitVec.ofNat w (L.EB6 + (cvPredM L D).length))) (by omega) (Or.inl (by omega))
  have S2 := (S0.update (a := C + 156) (v := .word (BitVec.ofNat w (cvEx L D).length)) (by omega)
    (Or.inr (by omega))).update (a := C + 163)
    (v := .word (BitVec.ofNat w (L.EB6 + (cvPredM L D).length))) (by omega) (Or.inr (by omega))
  have F2 := ((F0.mono (lo' := C + 169) (by omega) le_rfl).update (a := C + 156)
    (v := .word (BitVec.ofNat w (cvEx L D).length)) (by omega)
    (Or.inl (by omega))).update (a := C + 163)
    (v := .word (BitVec.ofNat w (L.EB6 + (cvPredM L D).length))) (by omega) (Or.inl (by omega))
  obtain ⟨K3, S3, F3⟩ := cv_frame_step (B := 156) (c := 13) K2 S2 F2 kp3 s3 (by omega) (by omega)
    (by omega) (by omega)
  have A2 := ((Same.refl L.P (L.EB6 + (cvPredM L D).length) m).update (a := C + 156)
    (v := .word (BitVec.ofNat w (cvEx L D).length)) (by omega)
    (Or.inl (by omega))).update (a := C + 163)
    (v := .word (BitVec.ofNat w (L.EB6 + (cvPredM L D).length))) (by omega) (Or.inl (by omega))
  have A3 := A2.trans (kp3.same (by omega) (Or.inl le_rfl))
  have pwP3 : PositionWords L.EB6 (cvPredM L D) m3 := evPW_frame pwP fun j hj =>
    A3.read (by omega) (by omega) (by omega)
  have eL8 : (cvL8 L D).length = (cvPredM L D).length + (cvTg L D).length := by
    unfold cvL8; rw [List.length_append]
  refine ⟨K3, S3, F3, A3, positionWords_append pwP3 pw3, ?_, by omega⟩
  rw [show C + 163 = C + 156 + 7 by omega, eL8, ← Nat.add_assoc]
  exact h3

@[expose] public def cvSegD1 (C : ℕ) : Stmt :=
  .seq (subCells (C + 169) (C + 163) (C + 171))
  (.seq (copyWordCell (C + 169) (C + 183))
  (.seq (bumpCell (C + 184) (C + 176) (C + 169) 2)
  (evSortOddProgram (C + 169))))

@[expose] public def cvSegD2 (C : ℕ) : Stmt :=
  .seq (copyWordCell (C + 193) (C + 196))
  (.seq (decodeRowsProgram (C + 194)) (invPosClearProgram (C + 207)))

@[expose] public noncomputable def cvCostD1 (L : CvLay) (D : CvData) : ℕ :=
  ((20 * (cvL8 L D).length + 23) * L.R + 255 * (cvL8 L D).length + 86) + 20

public theorem cv_L8_le {w C : ℕ} {L : CvLay} {D : CvData} (hc : CvChain w C L) (S : CvSem L D) :
    (cvL8 L D).length ≤ L.cap := by
  have c32 := hc.c32
  have hN' := cv_N'_le S
  have hpm : (cvPredM L D).length ≤ L.M * (L.N' + 1) := cv_predM_le S
  have hMN : L.M * (L.N' + 1) ≤ L.M * (L.N + 1) := Nat.mul_le_mul_left _ (by omega)
  have hMN' : L.M * (L.N + 2) = L.M * L.N + 2 * L.M := by ring
  have hMN'' : L.M * (L.N + 1) = L.M * L.N + L.M := by ring
  have hE := cv_E_le (L := L) (D := D)
  have htg := cv_tg_le S
  have eL8 : (cvL8 L D).length = (cvPredM L D).length + (cvTg L D).length := by
    unfold cvL8; rw [List.length_append]
  omega

public theorem cvSegD1_spec {w C : ℕ} {L : CvLay} {D : CvData} {m0 m : Mem w}
    (hc : CvChain w C L) (S : CvSem L D) (hm : CvMem w C L D m0)
    (K0 : Keeps (C + 213) L.P (L.OR + 3 * L.cap) m0 m) (S0 : Same 0 C m0 m)
    (F0 : Same (C + 169) (C + 213) m0 m)
    (pw8 : PositionWords L.EB6 (cvL8 L D) m)
    (h163 : m (BitVec.ofNat w (C + 163)) =
        some (.word (BitVec.ofNat w (L.EB6 + (cvL8 L D).length)))) :
    MemSpec (cvSegD1 C) m fun k m' ↦
      Keeps (C + 213) L.P (L.OR + 3 * L.cap) m0 m' ∧ Same 0 C m0 m' ∧
      Same (C + 194) (C + 213) m0 m' ∧ Same L.P L.EB6 m m' ∧
      PositionWords L.OB8 (cvO8 L D) m' ∧
      m' (BitVec.ofNat w (C + 193)) = some (.word (BitVec.ofNat w (cvO8 L D).length)) ∧
      k ≤ cvCostD1 L D := by
  have hk8c := cv_L8_le hc S
  have hN' := cv_N'_le S
  obtain ⟨c0, c1, c2, c3, c4, c5, c6, c7, c8, c9, c10, c11, c12, c13, c14, c15, c16, c17, c18,
    c19, c20, c21, c22, c23, c24, c25, c26, c27, c28, c29, c30, c31, c32, c33, c34, c35, c36⟩ := hc
  have ctl := hm.ctrl
  have hMN : L.M * (L.N' + 2) ≤ L.M * (L.N + 2) := Nat.mul_le_mul_left _ (by omega)
  unfold cvSegD1
  refine MemSpec.bind (cv_sub_spec (dst := C + 169) (aSlot := C + 163) (bSlot := C + 171)
    (v := (cvL8 L D).length) h163 (cvs ctl F0 171 rfl) (by omega)) ?_
  rintro k8 m8 ⟨rfl, rfl⟩
  refine MemSpec.bind (copyWordCell_spec (src := C + 169) (dst := C + 183) cvw) ?_
  rintro k9 m9 ⟨rfl, rfl⟩
  refine MemSpec.bind (cv_bump_spec (dst := C + 184) (aSlot := C + 176) (bSlot := C + 169)
    (mult := 2) (v := L.out8 + 2 * (cvL8 L D).length) (cvu (cvu (cvs ctl F0 176 rfl)))
    (cvu cvw) rfl) ?_
  rintro k10 m10 ⟨rfl, rfl⟩
  refine MemSpec.mono (evSortOdd_spec (C := C + 169) (k := (cvL8 L D).length) (s := 0)
    (A := L.EB6) (B := L.EB6) (R := L.R) (a := L.a8) (b := L.b8) (out := L.out8) (OB := L.OB8)
    (hi := fun i => (cvL8 L D).getD i 0) (lo := fun i => (cvL8 L D).getD i 0)
    (by omega) (by omega) (by omega) (by omega) (by omega) (by omega) (by omega) (by omega) c34
    (fun i hi => cv_keyfit (B := L.M * (L.N + 2))
      (by have := (cv_l8_mem S (cv_getD_mem hi)).2; omega) hk8c hi c35)
    (cvu (cvu cvw)) (cvu (cvu (cvu (cvs ctl F0 170 rfl))))
    (cvu (cvu (cvu (cvs ctl F0 171 rfl)))) (cvu (cvu (cvu (cvs ctl F0 172 rfl))))
    (cvu (cvu (cvu (cvs ctl F0 173 rfl)))) (cvu (cvu (cvu (cvs ctl F0 174 rfl))))
    (cvu (cvu (cvu (cvs ctl F0 175 rfl)))) (cvu (cvu (cvu (cvs ctl F0 176 rfl))))
    (cvu cvw) cvw (cvu (cvu (cvu (cvs ctl F0 185 rfl))))
    (fun i hi => cvu (cvu (cvu (cv_pw_get pw8 hi))))
    (fun i hi => cvu (cvu (cvu (cv_pw_get pw8 hi))))) ?_
  rintro kS mS ⟨O, hO, -, -, pwO, lenO, kpS, sS, ckS⟩
  have eO : O = cvO8 L D := by
    rw [hO]; unfold cvO8; congr 2
    simp only [Nat.mul_zero, Nat.zero_add]
    exact evMap_getD _
  subst eO
  have K10 := ((K0.update (a := C + 169) (v := .word (BitVec.ofNat w (cvL8 L D).length))
    (by omega) (Or.inl (by omega))).update (a := C + 183)
    (v := .word (BitVec.ofNat w (cvL8 L D).length)) (by omega) (Or.inl (by omega))).update
    (a := C + 184) (v := .word (BitVec.ofNat w (L.out8 + 2 * (cvL8 L D).length))) (by omega)
    (Or.inl (by omega))
  have S10 := ((S0.update (a := C + 169) (v := .word (BitVec.ofNat w (cvL8 L D).length))
    (by omega) (Or.inr (by omega))).update (a := C + 183)
    (v := .word (BitVec.ofNat w (cvL8 L D).length)) (by omega) (Or.inr (by omega))).update
    (a := C + 184) (v := .word (BitVec.ofNat w (L.out8 + 2 * (cvL8 L D).length))) (by omega)
    (Or.inr (by omega))
  have F10 := (((F0.mono (lo' := C + 194) (by omega) le_rfl).update (a := C + 169)
    (v := .word (BitVec.ofNat w (cvL8 L D).length))
    (by omega) (Or.inl (by omega))).update (a := C + 183)
    (v := .word (BitVec.ofNat w (cvL8 L D).length)) (by omega) (Or.inl (by omega))).update
    (a := C + 184) (v := .word (BitVec.ofNat w (L.out8 + 2 * (cvL8 L D).length))) (by omega)
    (Or.inl (by omega))
  obtain ⟨KS, SS, FS⟩ := cv_frame_step (B := 169) (c := 25) K10 S10 F10 kpS
    (sS.mono le_rfl (by omega)) (by omega) (by omega) (by omega) (by omega)
  refine ⟨KS, SS, FS, ?_, pwO, by rw [show C + 193 = C + 169 + 24 by omega]; exact lenO, ?_⟩
  · have a4 := (((Same.refl L.P L.EB6 m).update (a := C + 169)
      (v := .word (BitVec.ofNat w (cvL8 L D).length))
      (by omega) (Or.inl (by omega))).update (a := C + 183)
      (v := .word (BitVec.ofNat w (cvL8 L D).length)) (by omega) (Or.inl (by omega))).update
      (a := C + 184) (v := .word (BitVec.ofNat w (L.out8 + 2 * (cvL8 L D).length))) (by omega)
      (Or.inl (by omega))
    exact a4.trans (kpS.same (by omega) (Or.inl (by omega)))
  · unfold cvCostD1
    omega

@[expose] public def CvOut (w : ℕ) (L : CvLay) (D : CvData) (m : Mem w) : Prop :=
  ∀ s, s < L.M → ∃ p : ℕ,
    m (BitVec.ofNat w (L.HD + 2 * s)) = some (.word (BitVec.ofNat w p)) ∧
    m (BitVec.ofNat w (L.HD + 2 * s + 1)) =
      some (.word (BitVec.ofNat w (starts (exactPos D.mu L.N' (D.F s))).card)) ∧
    RunPairWords m p ((starts (exactPos D.mu L.N' (D.F s))).sort.map
      (fun p => (p, gapAfter (exactPos D.mu L.N' (D.F s)) p))) ∧
    CanonicalRuns ((starts (exactPos D.mu L.N' (D.F s))).sort.map
      (fun p => (p, gapAfter (exactPos D.mu L.N' (D.F s)) p))) ∧
    runSet ((starts (exactPos D.mu L.N' (D.F s))).sort.map
      (fun p => (p, gapAfter (exactPos D.mu L.N' (D.F s)) p))) =
      (exactPos D.mu L.N' (D.F s) : Set ℕ) ∧
    L.OR ≤ p ∧ p + 3 * (starts (exactPos D.mu L.N' (D.F s))).card ≤ L.OR + 3 * L.cap

public theorem cv_rowStart_mono (key : ℕ → ℕ) (W P : ℕ) {s M : ℕ} (h : s ≤ M) :
    evRowStart key W P s ≤ evRowStart key W P M :=
  Finset.sum_le_sum_of_subset (range_subset_range.mpr h)

public theorem cvSegD2_spec {w C : ℕ} {L : CvLay} {D : CvData} {m0 m : Mem w}
    (hc : CvChain w C L) (S : CvSem L D) (hm : CvMem w C L D m0) (hM : 0 < L.M)
    (K0 : Keeps (C + 213) L.P (L.OR + 3 * L.cap) m0 m) (S0 : Same 0 C m0 m)
    (F0 : Same (C + 194) (C + 213) m0 m)
    (inv : InvPosWords L.P L.n L.z L.N' D.mu m)
    (pwO : PositionWords L.OB8 (cvO8 L D) m)
    (h193 : m (BitVec.ofNat w (C + 193)) = some (.word (BitVec.ofNat w (cvO8 L D).length))) :
    MemSpec (cvSegD2 C) m fun k m' ↦
      Keeps (C + 213) L.P (L.OR + 3 * L.cap) m0 m' ∧ Same 0 C m0 m' ∧
      CleanWords L.P L.n L.z m' ∧ CvOut w L D m' ∧
      k ≤ 4 + (63 * L.M + 105 * ((cvO8 L D).length / 2) + 50) + (44 * L.N' + 3) := by
  have hk8c := cv_L8_le hc S
  have hN' := cv_N'_le S
  obtain ⟨WR, Rw⟩ := cv_WR hc hM
  obtain ⟨c0, c1, c2, c3, c4, c5, c6, c7, c8, c9, c10, c11, c12, c13, c14, c15, c16, c17, c18,
    c19, c20, c21, c22, c23, c24, c25, c26, c27, c28, c29, c30, c31, c32, c33, c34, c35, c36⟩ := hc
  have ctl := hm.ctrl
  have hMN : L.M * (L.N' + 2) ≤ L.M * (L.N + 2) := Nat.mul_le_mul_left _ (by omega)
  have hO8 := cv_O8_le (L := L) (D := D)
  have muLt : ∀ j, j < L.N' → D.mu j < L.n := fun j hj => by
    obtain ⟨i, hi, e⟩ := S.muIn j hj; rw [← e]; exact S.lamLt i hi
  obtain ⟨ps, pm, pg⟩ := cv_sort_props (oddPart (cvL8 L D))
  have psO : ((List.range (cvO8 L D).length).map (fun r => (cvO8 L D).getD r 0)).Pairwise
      (· < ·) := by unfold cvO8; rw [pg]; exact ps
  have pmO : ∀ x, x ∈ (List.range (cvO8 L D).length).map (fun r => (cvO8 L D).getD r 0) ↔
      x ∈ oddPart (cvL8 L D) := by unfold cvO8; rw [pg]; exact pm
  unfold cvSegD2
  refine MemSpec.bind (copyWordCell_spec (src := C + 193) (dst := C + 196) h193) ?_
  rintro k1 m1 ⟨rfl, rfl⟩
  refine MemSpec.bind (decodeRowsProgram_spec (C := C + 194) (K := L.OB8)
    (L := (cvO8 L D).length) (HD := L.HD) (OR := L.OR) (M := L.M) (W := L.N' + 2)
    (key := fun r => (cvO8 L D).getD r 0)
    (by omega) (by omega) (by omega) (by omega) (by omega) (by omega)
    (fun r hr => by have := (cv_O8_mem S (cv_getD_mem hr)).2; omega)
    (fun u hu => (cv_O8_mem S (cv_getD_mem (show 2 * u < (cvO8 L D).length by omega))).1)
    (fun r hr => cvu (cv_pw_get pwO hr))
    (cvu (cvs ctl F0 195 rfl)) cvw (cvu (cvs ctl F0 197 rfl)) (cvu (cvs ctl F0 198 rfl))
    (cvu (cvs ctl F0 199 rfl)) (cvu (cvs ctl F0 200 rfl))) ?_
  rintro k2 m2 ⟨runsOut, heads, kp2, s2, ck2⟩
  have K1 := K0.update (a := C + 196) (v := .word (BitVec.ofNat w (cvO8 L D).length)) (by omega)
    (Or.inl (by omega))
  have S1 := S0.update (a := C + 196) (v := .word (BitVec.ofNat w (cvO8 L D).length)) (by omega)
    (Or.inr (by omega))
  have F1 := (F0.mono (lo' := C + 207) (by omega) le_rfl).update (a := C + 196)
    (v := .word (BitVec.ofNat w (cvO8 L D).length)) (by omega) (Or.inl (by omega))
  obtain ⟨K2, S2, F2⟩ := cv_frame_step (B := 194) (c := 13) K1 S1 F1 kp2 s2 (by omega) (by omega)
    (by omega) (by omega)

  have A2 : Same L.P (L.P + L.n) m m2 :=
    ((Same.refl L.P (L.P + L.n) m).update (a := C + 196)
      (v := .word (BitVec.ofNat w (cvO8 L D).length)) (by omega) (Or.inl (by omega))).trans
      (kp2.same (by omega) (Or.inl (by omega)))
  refine MemSpec.mono (invPosClearProgram_spec (C := C + 207) (A := L.MA) (P := L.P) (N := L.N')
    (n := L.n) (z := L.z) (ids := D.mu) (by omega) (by omega) (by omega) muLt S.muDistinct
    (fun p hp hne => (A2.read (by omega) (by omega) (by omega)).trans (inv.others p hp hne))
    (cvs ctl F2 207 rfl) (cvs ctl F2 208 rfl) (cvs ctl F2 209 rfl) (cvs ctl F2 212 rfl)
    (fun j hj => (K2.read (by omega) (by omega) (Or.inl (by omega))).trans (hm.muCells j hj))) ?_
  rintro k3 m3 ⟨clean3, kp3, s3, ck3⟩
  obtain ⟨K3, S3, -⟩ := cv_frame_step (B := 207) (c := 6) K2 S2 (F2.mono (by omega) le_rfl) kp3 s3
    (by omega) le_rfl (by omega) (by omega)
  refine ⟨K3, S3, clean3, fun s hs => ?_, by omega⟩
  obtain ⟨rpw, cnt, can, un⟩ := evDecode_bd (l := cvL8 L D)
    (T := fun s => exactPos D.mu L.N' (D.F s)) (by omega) (by omega) psO pmO
    (fun r hr => (cv_O8_mem S (cv_getD_mem hr)).1) (cv_rows8 S) runsOut hs
  obtain ⟨hd0, hd1⟩ := heads s hs
  have st := cv_rowStart_mono (fun r => (cvO8 L D).getD r 0) (L.N' + 2) ((cvO8 L D).length / 2)
    (show s + 1 ≤ L.M by omega)
  have stL := evRowStart_le (fun r => (cvO8 L D).getD r 0) (L.N' + 2) ((cvO8 L D).length / 2) L.M
  rw [evRowStart_succ, cnt] at st
  have hlen : ((starts (exactPos D.mu L.N' (D.F s))).sort.map
      (fun p => (p, gapAfter (exactPos D.mu L.N' (D.F s)) p))).length =
      (starts (exactPos D.mu L.N' (D.F s))).card := by simp
  refine ⟨L.OR + 3 * evRowStart (fun r => (cvO8 L D).getD r 0) (L.N' + 2)
    ((cvO8 L D).length / 2) s, ?_, ?_, ?_, can, un, by omega, by omega⟩
  · rw [kp3.read (by omega) (by omega) (Or.inr (by omega))]; exact hd0
  · rw [kp3.read (by omega) (by omega) (Or.inr (by omega)), hd1, cnt]
  · exact evRPW_frame rpw fun a h1 h2 => kp3.read (by omega) (by omega) (Or.inr (by omega))

@[expose] public def cvH1 (C : ℕ) : Stmt := .seq (cvSegA C) (.seq (cvSegB1 C) (cvSegB2 C))
@[expose] public def cvH2a (C : ℕ) : Stmt :=
  .seq (cvSegC1 C) (.seq (dfScanProgram (C + 131)) (cvSegC3 C))
@[expose] public def cvH2b (C : ℕ) : Stmt := .seq (cvSegD1 C) (cvSegD2 C)

@[expose] public def cvBody (C : ℕ) : Stmt := .seq (cvH1 C) (.seq (cvH2a C) (cvH2b C))

@[expose] public def convProgram (C : ℕ) : Stmt := iteCell C (.prim (.wordConst 7 0)) (cvBody C)

@[expose] public def cvCostA (L : CvLay) : ℕ :=
  44 * L.N' + 51 * L.N + 51 * L.N' + 23 + (86 * L.R + 1103) * (L.M + L.M * L.q)

@[expose] public def cvCostC (L : CvLay) (D : CvData) : ℕ :=
  (4 + (29 * (cvEx L D).length + 40 * ((cvO4 L D).length / 2) + 9)) +
    (215 * (2 * L.H * (cvPredM L D).length + (L.N' + 1)) + 77 * (L.N' + 1) +
      36 * (L.H + 1) + 6) + (14 + 120 * (cvEx L D).length)

@[expose] public noncomputable def cvCostD (L : CvLay) (D : CvData) : ℕ :=
  cvCostD1 L D + (4 + (63 * L.M + 105 * ((cvO8 L D).length / 2) + 50) + (44 * L.N' + 3))

public theorem cvH1_spec {w C : ℕ} {L : CvLay} {D : CvData} {m0 : Mem w}
    (hc : CvChain w C L) (S : CvSem L D) (hm : CvMem w C L D m0) (hM : 0 < L.M) :
    MemSpec (cvH1 C) m0 fun k m ↦
      Keeps (C + 213) L.P (L.OR + 3 * L.cap) m0 m ∧ Same 0 C m0 m ∧
      Same (C + 124) (C + 213) m0 m ∧ InvPosWords L.P L.n L.z L.N' D.mu m ∧
      (∀ i, i ≤ L.N' → m (BitVec.ofNat w (L.CBm + i)) =
        some (.word (BitVec.ofNat w (clsAt D.mu L.N' L.q D.rid i)))) ∧
      CvTree w L D m ∧ PositionWords L.OB4 (cvO4 L D) m ∧
      m (BitVec.ofNat w (C + 123)) = some (.word (BitVec.ofNat w (cvO4 L D).length)) ∧
      k ≤ cvCostA L + cvCostB1 L D + cvCostB2 L D := by
  unfold cvH1
  refine MemSpec.bind (cvSegA_spec hc S hm hM) ?_
  rintro k1 m1 ⟨K1, S1, F1, inv1, cl1, cm1, tr1, ck1⟩
  refine MemSpec.bind (cvSegB1_spec hc S hm K1 S1 F1 cl1 tr1) ?_
  rintro k2 m2 ⟨K2, S2, F2, A2, pw2, h2, ck2⟩
  refine MemSpec.mono (cvSegB2_spec hc S hm K2 S2 F2 pw2 h2) ?_
  rintro k3 m3 ⟨K3, S3, F3, A3, pw3, h3, ck3⟩
  have A := A2.trans A3
  obtain ⟨c0, c1, c2, c3, c4, c5, c6, c7, c8, c9, c10, c11, c12, c13, c14, c15, c16, c17, c18,
    c19, c20, c21, c22, c23, c24, c25, c26, c27, c28, c29, c30, c31, c32, c33, c34, c35, c36⟩ := hc
  refine ⟨K3, S3, F3, fun p hp => (A.read (by omega) (by omega) (by omega)).trans (inv1 p hp),
    fun i hi => (A.read (by omega) (by omega) (by omega)).trans (cm1 i hi),
    cvTree_same tr1 A (by omega) (by omega), pw3, h3, ?_⟩
  unfold cvCostA; omega

public theorem cvH2a_spec {w C : ℕ} {L : CvLay} {D : CvData} {m0 m : Mem w}
    (hc : CvChain w C L) (S : CvSem L D) (hm : CvMem w C L D m0) (hM : 0 < L.M)
    (K0 : Keeps (C + 213) L.P (L.OR + 3 * L.cap) m0 m) (S0 : Same 0 C m0 m)
    (F0 : Same (C + 124) (C + 213) m0 m) (inv : InvPosWords L.P L.n L.z L.N' D.mu m)
    (cm : ∀ i, i ≤ L.N' → m (BitVec.ofNat w (L.CBm + i)) =
      some (.word (BitVec.ofNat w (clsAt D.mu L.N' L.q D.rid i))))
    (tr : CvTree w L D m) (pw : PositionWords L.OB4 (cvO4 L D) m)
    (h123 : m (BitVec.ofNat w (C + 123)) = some (.word (BitVec.ofNat w (cvO4 L D).length))) :
    MemSpec (cvH2a C) m fun k m' ↦
      Keeps (C + 213) L.P (L.OR + 3 * L.cap) m0 m' ∧ Same 0 C m0 m' ∧
      Same (C + 169) (C + 213) m0 m' ∧ InvPosWords L.P L.n L.z L.N' D.mu m' ∧
      PositionWords L.EB6 (cvL8 L D) m' ∧
      m' (BitVec.ofNat w (C + 163)) = some (.word (BitVec.ofNat w (L.EB6 + (cvL8 L D).length))) ∧
      k ≤ cvCostC L D := by
  have hE := cv_E_le (L := L) (D := D)
  have hEx := cv_ex_length S
  unfold cvH2a
  refine MemSpec.bind (cvSegC1_spec hc S hm hM K0 S0 F0 pw h123) ?_
  rintro k1 m1 ⟨K1, S1, F1, A1, pwX, h127, ck1⟩
  have hc' := hc
  obtain ⟨c0, c1, c2, c3, c4, c5, c6, c7, c8, c9, c10, c11, c12, c13, c14, c15, c16, c17, c18,
    c19, c20, c21, c22, c23, c24, c25, c26, c27, c28, c29, c30, c31, c32, c33, c34, c35, c36⟩ := hc'
  have hMN : L.M * (L.N + 2) = L.M * L.N + 2 * L.M := by ring
  refine MemSpec.bind (cvSegC2_spec hc S hm K1 S1 F1
    (fun i hi => (A1.read (by omega) (by omega) (by omega)).trans (cm i hi))
    (cvTree_same tr (A1.mono le_rfl (by omega)) (by omega) (by omega))) ?_
  rintro k2 m2 ⟨K2, S2, F2, A2, Z2, pwP, h136, ck2⟩
  refine MemSpec.mono (cvSegC3_spec hc S hm hM K2 S2 F2
    (fun p hp => ((A2.read (by omega) (by omega) (by omega)).trans
      (A1.read (by omega) (by omega) (by omega))).trans (inv p hp))
    (evPW_frame pwX fun j hj => A2.read (by omega) (by omega) (by omega))
    ((Z2.read (by omega) (by omega) (by omega)).trans h127) pwP h136) ?_
  rintro k3 m3 ⟨K3, S3, F3, A3, pw8, h163, ck3⟩
  have hpm : (cvPredM L D).length ≤ L.M * (L.N' + 1) := cv_predM_le S
  refine ⟨K3, S3, F3, fun p hp => (((A3.read (by omega) (by omega) (by omega)).trans
      (A2.read (by omega) (by omega) (by omega))).trans
      (A1.read (by omega) (by omega) (by omega))).trans (inv p hp), pw8, h163, ?_⟩
  unfold cvCostC; omega

public theorem cvH2b_spec {w C : ℕ} {L : CvLay} {D : CvData} {m0 m : Mem w}
    (hc : CvChain w C L) (S : CvSem L D) (hm : CvMem w C L D m0) (hM : 0 < L.M)
    (K0 : Keeps (C + 213) L.P (L.OR + 3 * L.cap) m0 m) (S0 : Same 0 C m0 m)
    (F0 : Same (C + 169) (C + 213) m0 m) (inv : InvPosWords L.P L.n L.z L.N' D.mu m)
    (pw8 : PositionWords L.EB6 (cvL8 L D) m)
    (h163 : m (BitVec.ofNat w (C + 163)) =
        some (.word (BitVec.ofNat w (L.EB6 + (cvL8 L D).length)))) :
    MemSpec (cvH2b C) m fun k m' ↦
      Keeps (C + 213) L.P (L.OR + 3 * L.cap) m0 m' ∧ Same 0 C m0 m' ∧
      CleanWords L.P L.n L.z m' ∧ CvOut w L D m' ∧ k ≤ cvCostD L D := by
  unfold cvH2b
  refine MemSpec.bind (cvSegD1_spec hc S hm K0 S0 F0 pw8 h163) ?_
  rintro k1 m1 ⟨K1, S1, F1, A1, pwO, h193, ck1⟩
  have hc' := hc
  obtain ⟨c0, c1, c2, c3, c4, c5, c6, c7, c8, c9, c10, c11, c12, c13, c14, c15, c16, c17, c18,
    c19, c20, c21, c22, c23, c24, c25, c26, c27, c28, c29, c30, c31, c32, c33, c34, c35, c36⟩ := hc'
  refine MemSpec.mono (cvSegD2_spec hc S hm hM K1 S1 F1
    (fun p hp => (A1.read (by omega) (by omega) (by omega)).trans (inv p hp)) pwO h193) ?_
  rintro k2 m2 ⟨K2, S2, cl2, out2, ck2⟩
  exact ⟨K2, S2, cl2, out2, by unfold cvCostD; omega⟩

public theorem cvBody_spec {w C : ℕ} {L : CvLay} {D : CvData} {m0 : Mem w}
    (hc : CvChain w C L) (S : CvSem L D) (hm : CvMem w C L D m0) (hM : 0 < L.M) :
    MemSpec (cvBody C) m0 fun k m ↦
      Keeps (C + 213) L.P (L.OR + 3 * L.cap) m0 m ∧ Same 0 C m0 m ∧
      CleanWords L.P L.n L.z m ∧ CvOut w L D m ∧
      k ≤ cvCostA L + cvCostB1 L D + cvCostB2 L D + cvCostC L D + cvCostD L D := by
  unfold cvBody
  refine MemSpec.bind (cvH1_spec hc S hm hM) ?_
  rintro k1 m1 ⟨K1, S1, F1, inv1, cm1, tr1, pw1, h1, ck1⟩
  refine MemSpec.bind (cvH2a_spec hc S hm hM K1 S1 F1 inv1 cm1 tr1 pw1 h1) ?_
  rintro k2 m2 ⟨K2, S2, F2, inv2, pw2, h2, ck2⟩
  refine MemSpec.mono (cvH2b_spec hc S hm hM K2 S2 F2 inv2 pw2 h2) ?_
  rintro k3 m3 ⟨K3, S3, cl3, out3, ck3⟩
  exact ⟨K3, S3, cl3, out3, by omega⟩

@[expose] public def cvSize (L : CvLay) (D : CvData) : ℕ :=
  1 + L.N + L.M + L.M * L.q + cvLsrc L D + cvLtgt L D + cvE L D

public theorem cvCost_le {L : CvLay} {D : CvData} (S : CvSem L D) :
    cvCostA L + cvCostB1 L D + cvCostB2 L D + cvCostC L D + cvCostD L D + 5 ≤
      10000 * (L.R + L.H + 1) * cvSize L D := by
  have hN' := cv_N'_le S
  have hpl := cv_predL_le_runs S
  have hk4 : (cvL4 L D).length = (cvPredL L D).length + 2 * cvLsrc L D := by
    unfold cvL4; rw [List.length_append, cv_evL_length]
  have hEx := cv_ex_length S
  have hO4 := cv_O4_le (L := L) (D := D)
  have hpm := cv_predM_le_runs S
  have htg := cv_tg_le S
  have hk8 : (cvL8 L D).length = (cvPredM L D).length + (cvTg L D).length := by
    unfold cvL8; rw [List.length_append]
  have hO8 := cv_O8_le (L := L) (D := D)
  generalize hP : cvSize L D = P
  have hPdef : P = 1 + L.N + L.M + L.M * L.q + cvLsrc L D + cvLtgt L D + cvE L D := by
    rw [← hP]; rfl
  generalize hX : L.R + L.H + 1 = X
  have hP1 : 1 ≤ P := by omega
  have hX1 : 1 ≤ X := by omega
  have hYP : P ≤ X * P := Nat.le_mul_of_pos_left _ (by omega)
  have hYX : X ≤ X * P := Nat.le_mul_of_pos_right _ (by omega)
  have t1 : (86 * L.R + 1103) * (L.M + L.M * L.q) ≤ 1103 * (X * P) := by
    calc (86 * L.R + 1103) * (L.M + L.M * L.q) ≤ (1103 * X) * P :=
          Nat.mul_le_mul (by omega) (by omega)
      _ = 1103 * (X * P) := by ring
  have t2 : 2 * L.H * (cvPredL L D).length ≤ 4 * (X * P) := by
    calc 2 * L.H * (cvPredL L D).length = 2 * (L.H * (cvPredL L D).length) := by ring
      _ ≤ 2 * (X * (2 * P)) := Nat.mul_le_mul_left _ (Nat.mul_le_mul (by omega) (by omega))
      _ = 4 * (X * P) := by ring
  have t3 : (20 * (cvL4 L D).length + 23) * L.R ≤ 103 * (X * P) := by
    calc (20 * (cvL4 L D).length + 23) * L.R ≤ (103 * P) * X :=
          Nat.mul_le_mul (by omega) (by omega)
      _ = 103 * (X * P) := by ring
  have t4 : 2 * L.H * (cvPredM L D).length ≤ 4 * (X * P) := by
    calc 2 * L.H * (cvPredM L D).length = 2 * (L.H * (cvPredM L D).length) := by ring
      _ ≤ 2 * (X * (2 * P)) := Nat.mul_le_mul_left _ (Nat.mul_le_mul (by omega) (by omega))
      _ = 4 * (X * P) := by ring
  have t5 : (20 * (cvL8 L D).length + 23) * L.R ≤ 103 * (X * P) := by
    calc (20 * (cvL8 L D).length + 23) * L.R ≤ (103 * P) * X :=
          Nat.mul_le_mul (by omega) (by omega)
      _ = 103 * (X * P) := by ring
  have e : 10000 * X * P = 10000 * (X * P) := by ring
  rw [e]
  unfold cvCostA cvCostB1 cvCostB2 cvCostC cvCostD cvCostD1
  omega

public theorem cv_keyRoom {n N M q H R : ℕ} (hR : R = 8 * Nat.clog 2 (n + 2) + 8)
    (hN : N ≤ n) (hMn : M ≤ n) (hq : q ≤ n) (hH : H = Nat.clog 2 M) (hM : 0 < M) :
    R ≤ wordWidth 96 n ∧ (M * (N + 2) + 1) * (3 * (M * (N + 2))) ≤ 2 ^ R ∧
      ((q + 1) * 2 ^ H + 2) * ((q + 1) * 2 ^ H + 2) * ((q + 1) * 2 ^ H) ≤ 2 ^ R := by
  have hc1 : 1 ≤ Nat.clog 2 (n + 2) := Nat.clog_pos (by norm_num) (by omega)
  have hw : R ≤ wordWidth 96 n := by unfold wordWidth; omega
  have hB : n + 2 ≤ 2 ^ Nat.clog 2 (n + 2) := Nat.le_pow_clog (by norm_num) _
  have hpow : 2 ^ H < 2 * M := by rw [hH]; exact two_pow_clog_lt hM
  have h8 : (n + 2) ^ 8 ≤ 2 ^ (8 * Nat.clog 2 (n + 2)) := by
    rw [show 8 * Nat.clog 2 (n + 2) = Nat.clog 2 (n + 2) * 8 by ring, pow_mul]
    exact Nat.pow_le_pow_left hB 8
  have hR' : 2 ^ R = 2 ^ (8 * Nat.clog 2 (n + 2)) * 256 := by rw [hR, pow_add]; norm_num
  generalize 2 ^ (8 * Nat.clog 2 (n + 2)) = Z at h8 hR'
  generalize hQ : n + 2 = Q at h8
  generalize hT : Q * Q = T
  have hT8 : Q ^ 8 = T * T * T * T := by rw [← hT]; ring
  have hQ2 : 2 ≤ Q := by omega
  have hT4 : 4 ≤ T := by rw [← hT]; nlinarith
  have hRT : 256 * (T * T * T * T) ≤ 2 ^ R := by rw [hR', ← hT8]; omega
  refine ⟨hw, ?_, ?_⟩
  · have hA : M * (N + 2) ≤ T := by rw [← hT]; exact Nat.mul_le_mul (by omega) (by omega)
    calc (M * (N + 2) + 1) * (3 * (M * (N + 2))) ≤ (2 * T) * (3 * T) :=
          Nat.mul_le_mul (by omega) (by omega)
      _ = 6 * (T * T) := by ring
      _ ≤ 256 * (T * T * T * T) := by
        have e : T * T * T * T = T * T * (T * T) := by ring
        have h1 : 1 ≤ T * T := Nat.one_le_iff_ne_zero.mpr (by positivity)
        have := Nat.le_mul_of_pos_right (T * T) h1
        rw [e]; omega
      _ ≤ 2 ^ R := hRT
  · have hK : (q + 1) * 2 ^ H ≤ 2 * T := by
      calc (q + 1) * 2 ^ H ≤ Q * (2 * Q) := Nat.mul_le_mul (by omega) (by omega)
        _ = 2 * T := by rw [← hT]; ring
    generalize (q + 1) * 2 ^ H = K at hK ⊢
    calc (K + 2) * (K + 2) * K ≤ (3 * T) * (3 * T) * (2 * T) :=
          Nat.mul_le_mul (Nat.mul_le_mul (by omega) (by omega)) hK
      _ = 18 * (T * T * T) := by ring
      _ ≤ 256 * (T * T * T * T) := by
        have := Nat.le_mul_of_pos_right (T * T * T) (show 0 < T by omega)
        omega
      _ ≤ 2 ^ R := hRT

public theorem convProgram_spec {w C : ℕ} {L : CvLay} {D : CvData} {m0 : Mem w}
    (hc : CvChain w C L) (S : CvSem L D) (hm : CvMem w C L D m0) :
    MemSpec (convProgram C) m0 fun k m ↦
      Keeps (C + 213) L.P (L.OR + 3 * L.cap) m0 m ∧ Same 0 C m0 m ∧
      CleanWords L.P L.n L.z m ∧ CvOut w L D m ∧
      k ≤ 10000 * (L.R + L.H + 1) * cvSize L D := by
  have hcost := cvCost_le S
  have hc' := hc
  obtain ⟨c0, c1, c2, c3, c4, c5, c6, c7, c8, c9, c10, c11, c12, c13, c14, c15, c16, c17, c18,
    c19, c20, c21, c22, c23, c24, c25, c26, c27, c28, c29, c30, c31, c32, c33, c34, c35, c36⟩ := hc'
  have m0c : m0 (BitVec.ofNat w C) = some (.word (BitVec.ofNat w L.M)) := cvc hm.ctrl 0 rfl
  unfold convProgram
  by_cases hM : L.M = 0
  · rw [hM] at m0c
    refine MemSpec.iteCell_zero (by simpa using m0c) ?_ (by omega)
    refine MemSpec.mono (wordConst_spec 7 (by omega)) ?_
    rintro k m ⟨rfl, rfl⟩
    exact ⟨Keeps.refl _ _ _ _, Same.refl _ _ _, hm.clean, fun s hs => absurd hs (by omega),
      by omega⟩
  · refine MemSpec.iteCell_nonzero m0c (ofNat_word_ne_zero (by omega) (by omega)) ?_ (by omega)
    refine MemSpec.mono (cvBody_spec hc S hm (by omega)) ?_
    rintro k m ⟨K, S', cl, out, ck⟩
    exact ⟨K, S', cl, out, by omega⟩

#print axioms cv_flat_length
#print axioms cv_flat_mem
#print axioms cv_predRow_length
#print axioms cv_card_bd_pos_le
#print axioms cv_predList_length
#print axioms cv_predList_le
#print axioms cv_predList_mem
#print axioms cv_rowEvents_trunc
#print axioms cv_endpoint_lt
#print axioms cv_runs_length
#print axioms cv_MH
#print axioms cv_oddPart_card_le
#print axioms cv_mem_of_oddPart
#print axioms cv_getD_mem
#print axioms cv_sort_props
#print axioms cv_endpoints_lt
#print axioms cv_l4_perm
#print axioms cv_l4_mem
#print axioms cv_rows4
#print axioms cv_O4_mem
#print axioms cv_ex_eq
#print axioms cv_exc_lt
#print axioms cv_ex_length
#print axioms cv_ex_mem
#print axioms cv_tg_eq
#print axioms cv_tgRow_lt
#print axioms cv_l8_perm
#print axioms cv_l8_mem
#print axioms cv_subGround
#print axioms cv_rows8
#print axioms cv_O8_mem
#print axioms cv_N'_le
#print axioms cv_predL_le
#print axioms cv_predM_le
#print axioms cv_bdExact_eq
#print axioms cv_predL_le_runs
#print axioms cv_evL_length
#print axioms cv_Lsrc_le
#print axioms cv_E_le
#print axioms cv_predM_le_runs
#print axioms cv_tg_le
#print axioms cv_O4_le
#print axioms cv_O8_le
#print axioms cvc
#print axioms cvs
#print axioms cv_frame_step
#print axioms cvTree_same
#print axioms cvSegA_spec
#print axioms cvu
#print axioms cvw
#print axioms cv_sub_spec
#print axioms cv_bump_spec
#print axioms cv_pw_get
#print axioms cv_keyfit
#print axioms cv_predL_sum
#print axioms cv_predM_sum
#print axioms cvSegB1_spec
#print axioms cvSegB2_spec
#print axioms cv_WR
#print axioms invPosFn_cases
#print axioms cvSegC1_spec
#print axioms cvSegC2_spec
#print axioms cvSegC3_spec
#print axioms cv_L8_le
#print axioms cvSegD1_spec
#print axioms cv_rowStart_mono
#print axioms cvSegD2_spec
#print axioms cvH1_spec
#print axioms cvH2a_spec
#print axioms cvH2b_spec
#print axioms cvBody_spec
#print axioms cvCost_le
#print axioms cv_keyRoom
#print axioms convProgram_spec

end ImproveAudit
