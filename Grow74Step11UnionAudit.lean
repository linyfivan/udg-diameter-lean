module

public import Round74SpecAudit
public import Leg74LoopAudit

namespace BaselineAudit
open UDG.Ram
open scoped BigOperators

private theorem s11_sweepFrom_length (cur : ℕ × ℕ) (rest : List (ℕ × ℕ)) :
    (sweepFrom cur rest).length ≤ rest.length + 1 := by
  induction rest generalizing cur with
  | nil => simp [sweepFrom]
  | cons r rest ih =>
    by_cases h : r.1 ≤ cur.2
    · have := ih (cur.1, max cur.2 r.2)
      simp only [sweepFrom, h, ↓reduceIte, List.length_cons]
      omega
    · have := ih r
      simp only [sweepFrom, h, ↓reduceIte, List.length_cons]
      omega

public theorem step11_unionRuns_length (as bs : List (ℕ × ℕ)) :
    (unionRuns as bs).length ≤ as.length + bs.length := by
  have hm : (mergeRuns as bs).length = as.length + bs.length := by
    simp [mergeRuns, List.length_merge]
  unfold unionRuns
  cases h : mergeRuns as bs with
  | nil => simp [sweepRuns]
  | cons r rest =>
    rw [h] at hm
    have := s11_sweepFrom_length r rest
    simp only [sweepRuns]
    simp only [List.length_cons] at hm
    omega

public theorem step11_unionRuns_stop_le {as bs : List (ℕ × ℕ)} {K : ℕ} (ha : CanonicalRuns as)
    (hb : CanonicalRuns bs) (ea : ∀ x ∈ as, x.2 ≤ K) (eb : ∀ x ∈ bs, x.2 ≤ K) :
    ∀ x ∈ unionRuns as bs, x.2 ≤ K := by
  obtain ⟨can, cover, -⟩ := unionRuns_canonical ha hb
  intro x hx
  have pos := can.1 x hx
  have mem : x.2 - 1 ∈ runSet (unionRuns as bs) := ⟨x, hx, by omega, by omega⟩
  rw [cover] at mem
  rcases mem with ⟨r, hr, -, h2⟩ | ⟨r, hr, -, h2⟩
  · have := ea r hr
    omega
  · have := eb r hr
    omega

public theorem step11_localRuns_union {n : ℕ} {ord : Fin n ≃ Fin n} {g : Finset (Fin n)}
    {X Y : Set (Fin n)} {as bs out : List (ℕ × ℕ)} (hX : LocalRuns ord g X as)
    (hY : LocalRuns ord g Y bs) (hu : runSet out = runSet as ∪ runSet bs) :
    LocalRuns ord g (X ∪ Y) out := by
  unfold LocalRuns at hX hY ⊢
  rw [hX, hY, hu, Set.preimage_union, Set.inter_union_distrib_left]

@[expose] public def step11Row74 {n : ℕ} (L : StaticData74 n) (a b : Fin n → List (ℕ × ℕ))
    (v : Fin n) : List (ℕ × ℕ) :=
  if v ∈ L.bd then [] else unionRuns (a v) (b v)

@[expose] public def step11Pc {n : ℕ} (L : StaticData74 n) (p : Fin L.count) (f : Fin n → ℕ)
    (t : ℕ) : ℕ :=
  if hh : L.pieceStart p + t < n then f (L.member ⟨L.pieceStart p + t, hh⟩) else 0

@[expose] public def step11Cost1 {n : ℕ} (L : StaticData74 n) (a b : Fin n → List (ℕ × ℕ))
    (v : Fin n) : ℕ :=
  if v ∈ L.bd then 200 else 170 * ((a v).length + (b v).length) + 400

private theorem s11_sum {n : ℕ} {L : StaticData74 n} {point : Fin n → ℝ × ℝ} {Δ : ℕ}
    (h : L.Valid point Δ) (p : Fin L.count) (f : Fin n → ℕ) :
    ∑ i ∈ Finset.range (L.piece p).card,
        (step11Pc L p f ((L.piece p).card - (i + 1)) + 4) =
      ∑ v ∈ L.piece p, f v + 4 * (L.piece p).card := by
  have reflect : ∑ i ∈ Finset.range (L.piece p).card,
      step11Pc L p f ((L.piece p).card - (i + 1)) =
      ∑ t ∈ Finset.range (L.piece p).card, step11Pc L p f t := by
    rw [← Finset.sum_range_reflect (step11Pc L p f) (L.piece p).card]
    exact Finset.sum_congr rfl (fun i _ ↦ by congr 1; omega)
  have pieceSum := StaticData74.sum_piece_positions h p f
  rw [Finset.sum_add_distrib, reflect, Finset.sum_const, Finset.card_range, smul_eq_mul]
  unfold step11Pc
  rw [pieceSum]
  omega

private theorem s11_sum_lengths_le (c : ℕ) :
    ∀ l : List (List (ℕ × ℕ)), (∀ r ∈ l, r.length ≤ c) → (l.map List.length).sum ≤ l.length * c
  | [], _ => by simp
  | r :: l, h => by
    simp only [List.map_cons, List.sum_cons, List.length_cons]
    have := s11_sum_lengths_le c l (fun x hx ↦ h x (by simp [hx]))
    have := h r (by simp)
    rw [Nat.succ_mul]
    omega

private theorem s11_bdIndexSucc_le {n : ℕ} (L : StaticData74 n) (v : Fin n) :
    L.bdIndexSucc v ≤ L.B := by
  unfold StaticData74.bdIndexSucc
  split_ifs with h
  · exact (Classical.choose h).isLt
  · exact Nat.zero_le _

private theorem s11_frame_of {w c C lo hi : ℕ} {m m' : Mem w} {W : ℕ → Prop}
    (k : Keeps c lo hi m m') (s : Same 0 C m m')
    (hW : ∀ i, (C ≤ i ∧ i < c) ∨ (lo ≤ i ∧ i < hi) → W i) : FrameOn W m m' := by
  intro i fi wi
  by_cases h1 : i < C
  · exact s.read fi (Nat.zero_le _) h1
  · refine k.read fi ?_ ?_
    · by_contra h2
      exact wi (hW i (Or.inl ⟨by omega, by omega⟩))
    · by_contra h2
      exact wi (hW i (Or.inr ⟨by omega, by omega⟩))

private theorem s11_hold {w a x : ℕ} {W : ℕ → Prop} {m m' : Mem w} (f : FrameOn W m m')
    (h : Holds m a x) (fa : a < 2 ^ w) (wa : ¬ W a) : Holds m' a x :=
  (f.read fa wa).trans h

@[expose] public def s11Prologue : Stmt :=
  .seq (addConstCell 145 193 1) (.seq (bumpCell 146 227 145 3) (.seq (bumpCell 146 146 161 1)
  (.seq (derefWordCell 146 16 147) (.seq (bumpCell 148 227 145 2) (.seq (bumpCell 148 148 147 1)
  (.seq (derefWordCell 148 16 149) (subCells 150 161 162)))))))

@[expose] public def s11LocASet : Stmt :=
  .seq (copyWordCell 164 132) (.seq (copyWordCell 163 133) (copyWordCell 150 134))

@[expose] public def s11LocA : Stmt :=
  .seq s11LocASet (.seq (rowListLocate 128) (.seq (copyWordCell 128 146) (copyWordCell 129 147)))

@[expose] public def s11LocB : Stmt :=
  .seq (copyWordCell 165 132) (.seq (rowListLocate 128) (.seq (copyWordCell 128 131)
  (.seq (copyWordCell 129 132) (.seq (copyWordCell 146 129) (.seq (copyWordCell 147 130)
    (copyWordCell 167 133))))))

@[expose] public def s11Merge : Stmt :=
  .seq s11LocA (.seq s11LocB (.seq (unionRunsProgram 128) (copyWordCell 134 136)))

@[expose] public def s11Empty : Stmt := subCells 136 163 163

@[expose] public def s11ListSet (iCell : ℕ) : Stmt :=
  .seq (copyWordCell 168 132) (.seq (copyWordCell 163 133) (.seq (copyWordCell iCell 134)
    (copyWordCell 167 135)))

@[expose] public def s11Body : Stmt :=
  .seq s11Prologue (.seq (iteCell 149 s11Merge s11Empty) (.seq (s11ListSet 150)
  (.seq (rowListAppend 128) (.seq (addConstCell 161 161 1) (subConstCell 160 160 1)))))

@[expose] public def s11CopyBody : Stmt :=
  .seq (s11ListSet 161) (.seq (rowListRead 128) (.seq (copyWordCell 166 132)
  (.seq (rowListAppend 128) (.seq (addConstCell 161 161 1) (subConstCell 160 160 1)))))

@[expose] public def s11SetupA : Stmt :=
  .seq (addConstCell 145 193 1) (.seq (bumpCell 146 227 145 7) (.seq (bumpCell 146 146 178 1)
  (.seq (derefWordCell 146 16 162) (.seq (bumpCell 146 146 145 1)
  (.seq (derefWordCell 146 16 163) (.seq (copyWordCell 163 160) (.seq (copyWordCell 162 161)
  (.seq (copyWordCell 242 164) (.seq (copyWordCell 243 165) (.seq (copyWordCell 244 166)
  (.seq (copyWordCell 236 167) (.seq (bumpCell 168 167 145 3) (.seq (copyWordCell 168 132)
    (copyWordCell 163 133))))))))))))))

@[expose] public def s11SetupB : Stmt := .seq (copyWordCell 166 132) (copyWordCell 163 133)

@[expose] public def s11SetupC : Stmt := .seq (copyWordCell 163 160) (subCells 161 163 163)

@[expose] public def step11Union74 : Stmt :=
  .seq s11SetupA (.seq (rowListInit 128) (.seq (whileCell 160 s11Body) (.seq s11SetupB
    (.seq (rowListInit 128) (.seq s11SetupC (whileCell 160 s11CopyBody))))))

private theorem s11Prologue_spec {w n S pos ps v bdv : ℕ} {m : Mem w}
    (big : 256 ≤ S) (fit : S + 4 * (n + 1) + 16 < 2 ^ w) (hpos : pos < n) (hv : v < n)
    (hps : ps ≤ pos)
    (cn : Holds m 193 n) (cS : Holds m 227 S) (cpos : Holds m 161 pos) (cps : Holds m 162 ps)
    (cv : Holds m (S + 3 * (n + 1) + pos + 16) v) (cb : Holds m (S + 2 * (n + 1) + v + 16) bdv) :
    MemSpec s11Prologue m fun k m' ↦
      Holds m' 149 bdv ∧ Holds m' 150 (pos - ps) ∧
      FrameOn (fun a ↦ 145 ≤ a ∧ a < 151) m m' ∧ k = 62 := by
  unfold s11Prologue
  mstep addConstCell_spec (a := n) cn
  mstep bumpCell_spec (mult := 3) (a := S) (b := n + 1) (by cell_read) (by cell_read)
  mstep bumpCell_spec (mult := 1) (a := S + 3 * (n + 1)) (b := pos) (by cell_read) (by cell_read)
  mstep derefWordCell_spec (off := 16) (p := S + 3 * (n + 1) + pos) (by cell_read) (by cell_read)
  mstep bumpCell_spec (mult := 2) (a := S) (b := n + 1) (by cell_read) (by cell_read)
  mstep bumpCell_spec (mult := 1) (a := S + 2 * (n + 1)) (b := v) (by cell_read) (by cell_read)
  mstep derefWordCell_spec (off := 16) (p := S + 2 * (n + 1) + v) (by cell_read) (by cell_read)
  mlast subCells_spec (a := pos) (b := ps) (by cell_read) (by cell_read)
  exact ⟨by vr_read, by vr_read, by vr_frame, rfl⟩

private theorem s11LocASet_spec {w P i SA : ℕ} {m : Mem w} (big : 256 < 2 ^ w)
    (c150 : Holds m 150 i) (c163 : Holds m 163 P) (c164 : Holds m 164 SA) :
    MemSpec s11LocASet m fun k m' ↦
      Holds m' 132 SA ∧ Holds m' 133 P ∧ Holds m' 134 i ∧
      FrameOn (fun a ↦ 132 ≤ a ∧ a < 135) m m' ∧ k = 12 := by
  unfold s11LocASet
  mstep copyWordCell_spec c164
  mstep copyWordCell_spec (by vr_read c163)
  mlast copyWordCell_spec (by vr_read c150)
  exact ⟨by vr_read, by vr_read, by vr_read, by vr_frame, rfl⟩

private theorem s11LocA_spec {w P i SA : ℕ} {rows : List (List (ℕ × ℕ))} {m : Mem w}
    (big : 256 ≤ SA) (list : RowListBuild74 m SA P rows) (hi : i < rows.length)
    (c150 : Holds m 150 i) (c163 : Holds m 163 P) (c164 : Holds m 164 SA) :
    MemSpec s11LocA m fun k m' ↦
      Holds m' 146 rows[i].length ∧ Holds m' 147 (SA + P + 1 + 3 * runsBefore rows i) ∧
      Holds m' 133 P ∧ Holds m' 134 i ∧ FrameOn (fun a ↦ 128 ≤ a ∧ a < 148) m m' ∧ k = 73 := by
  have fitL := list.2.1
  unfold s11LocA
  refine MemSpec.bind (s11LocASet_spec (by omega) c150 c163 c164) ?_
  rintro k₀ m₀ ⟨s132, s133, s134, f₀, rfl⟩
  refine MemSpec.bind (rowListLocate_spec (C := 128) (b := SA) (k := P) (i := i) (by omega)
    (list.of_same (f₀.same fun j l u ↦ by omega)) hi s132 s133 s134) ?_
  rintro k₁ m₁ ⟨cnt, start, -, keep₁, mid₁, same₁, rfl⟩
  have h133 : Holds m₁ 133 P := (mid₁.read (i := 133) (by omega) (by omega) (by omega)).trans s133
  have h134 : Holds m₁ 134 i := (mid₁.read (i := 134) (by omega) (by omega) (by omega)).trans s134
  have f₁ : FrameOn (fun a ↦ 128 ≤ a ∧ a < 148) m m₁ :=
    (f₀.mono fun j h ↦ by omega).trans (s11_frame_of keep₁ same₁ fun j h ↦ by omega)
  mstep copyWordCell_spec cnt
  mlast copyWordCell_spec (by vr_read start)
  exact ⟨by vr_read, by vr_read, by vr_read h133, by vr_read h134, by vr_frame, rfl⟩

private theorem s11LocB_spec {w P i SB ca aa lb : ℕ} {rows : List (List (ℕ × ℕ))} {m : Mem w}
    (big : 256 ≤ SB) (list : RowListBuild74 m SB P rows) (hi : i < rows.length)
    (c133 : Holds m 133 P) (c134 : Holds m 134 i) (c165 : Holds m 165 SB)
    (c146 : Holds m 146 ca) (c147 : Holds m 147 aa) (c167 : Holds m 167 lb) :
    MemSpec s11LocB m fun k m' ↦
      Holds m' 129 ca ∧ Holds m' 130 aa ∧ Holds m' 131 rows[i].length ∧
      Holds m' 132 (SB + P + 1 + 3 * runsBefore rows i) ∧ Holds m' 133 lb ∧
      FrameOn (fun a ↦ 128 ≤ a ∧ a < 140) m m' ∧ k = 77 := by
  have fitL := list.2.1
  unfold s11LocB
  mstep copyWordCell_spec c165
  refine MemSpec.bind (rowListLocate_spec (C := 128) (b := SB) (k := P) (i := i) (by omega)
    (list.of_same (by rl_same)) hi (show Holds _ 132 SB by vr_read)
    (show Holds _ 133 P by vr_read c133) (show Holds _ 134 i by vr_read c134)) ?_
  rintro k₁ m₁ ⟨cnt, start, -, keep₁, mid₁, same₁, rfl⟩
  have f₁ := s11_frame_of (W := fun a ↦ 128 ≤ a ∧ a < 140) keep₁ same₁ fun j h ↦ by omega
  have h146 : Holds m₁ 146 ca := s11_hold f₁ (by vr_read c146) (by omega) (by omega)
  have h147 : Holds m₁ 147 aa := s11_hold f₁ (by vr_read c147) (by omega) (by omega)
  have h167 : Holds m₁ 167 lb := s11_hold f₁ (by vr_read c167) (by omega) (by omega)
  mstep copyWordCell_spec cnt
  mstep copyWordCell_spec (by vr_read start)
  mstep copyWordCell_spec (by vr_read h146)
  mstep copyWordCell_spec (by vr_read h147)
  mlast copyWordCell_spec (by vr_read h167)
  refine ⟨by vr_read, by vr_read, by vr_read, by vr_read, by vr_read, ?_, rfl⟩
  refine FrameOn.trans (FrameOn.update (FrameOn.refl _ _) (by omega) (by omega))
    ((f₁.mono fun j h ↦ h).trans ?_)
  vr_frame

private theorem s11Merge_spec {w P i SA SB lb : ℕ} {rowsA rowsB : List (List (ℕ × ℕ))}
    {ra rb : List (ℕ × ℕ)} {m : Mem w} (lbLow : 256 ≤ lb)
    (listA : RowListBuild74 m SA P rowsA) (listB : RowListBuild74 m SB P rowsB)
    (hiA : i < rowsA.length) (hiB : i < rowsB.length) (hra : rowsA[i] = ra)
    (hrb : rowsB[i] = rb) (capA : lb + 3 * (ra.length + rb.length) ≤ SA)
    (capB : lb + 3 * (ra.length + rb.length) ≤ SB)
    (c150 : Holds m 150 i) (c163 : Holds m 163 P) (c164 : Holds m 164 SA)
    (c165 : Holds m 165 SB) (c167 : Holds m 167 lb) :
    MemSpec s11Merge m fun k m' ↦
      RunPairWords m' lb (unionRuns ra rb) ∧ Holds m' 136 (unionRuns ra rb).length ∧
      FrameOn (fun a ↦ (128 ≤ a ∧ a < 148) ∨ (lb ≤ a ∧ a < lb + 3 * (ra.length + rb.length)))
        m m' ∧
      k ≤ 120 * (ra.length + rb.length) + 172 := by
  have fitA := listA.2.1
  have fitB := listB.2.1
  have eA := runsBefore_succ hiA
  have mA := runsBefore_mono (rows := rowsA) (show i + 1 ≤ rowsA.length by omega)
  have eB := runsBefore_succ hiB
  have mB := runsBefore_mono (rows := rowsB) (show i + 1 ≤ rowsB.length by omega)
  rw [hra] at eA
  rw [hrb] at eB
  have hl := step11_unionRuns_length ra rb
  unfold s11Merge
  refine MemSpec.bind (s11LocA_spec (by omega) listA hiA c150 c163 c164) ?_
  rintro k₁ m₁ ⟨a146, a147, a133, a134, f₁, rfl⟩
  rw [hra] at a146
  refine MemSpec.bind (s11LocB_spec (by omega) (listB.of_same (f₁.same fun j l u ↦ by omega)) hiB
    a133 a134 (s11_hold f₁ c165 (by omega) (by omega)) a146 a147
    (s11_hold f₁ c167 (by omega) (by omega))) ?_
  rintro k₂ m₂ ⟨b129, b130, b131, b132, b133, f₂, rfl⟩
  rw [hrb] at b131
  have wa : RunPairWords m₂ (SA + P + 1 + 3 * runsBefore rowsA i) ra := by
    rw [← hra]
    exact runPairWords_of_same (listA.row hiA) ((f₁.same fun j l u ↦ by omega).trans
      (f₂.same fun j l u ↦ by omega)) (by rw [hra]; omega)
  have wb : RunPairWords m₂ (SB + P + 1 + 3 * runsBefore rowsB i) rb := by
    rw [← hrb]
    exact runPairWords_of_same (listB.row hiB) ((f₁.same fun j l u ↦ by omega).trans
      (f₂.same fun j l u ↦ by omega)) (by rw [hrb]; omega)
  refine MemSpec.bind (unionRunsProgram_spec_above (C := 128) (p := lb) (by omega) (by omega)
    (by omega) (by omega) (by omega) b129 b130 b131 b132 b133 wa wb) ?_
  rintro k₃ m₃ ⟨words, -, cnt, -, -, keep₃, same₃, cost₃⟩
  mlast copyWordCell_spec cnt
  refine ⟨runPairWords_of_same words ((Same.refl _ _ _).update (by omega) (Or.inl (by omega)))
    (by omega), by vr_read, ?_, by omega⟩
  refine FrameOn.update ?_ (by omega) (by omega)
  exact (f₁.mono fun j h ↦ by omega).trans ((f₂.mono fun j h ↦ by omega).trans
    (s11_frame_of keep₃ same₃ fun j h ↦ by omega))

private theorem s11Empty_spec {w P : ℕ} {m : Mem w} (fit : 256 < 2 ^ w) (pFit : P < 2 ^ w)
    (c163 : Holds m 163 P) :
    MemSpec s11Empty m fun k m' ↦ Holds m' 136 0 ∧ FrameOn (fun a ↦ a = 136) m m' ∧ k = 7 := by
  unfold s11Empty
  refine MemSpec.mono (subCells_spec c163 c163) ?_
  rintro k m' ⟨rfl, rfl⟩
  exact ⟨by vr_val, FrameOn.update (FrameOn.refl _ _) (by omega) rfl, rfl⟩

private theorem s11Branch_spec {w n P i SA SB lb bdv : ℕ} {rowsA rowsB : List (List (ℕ × ℕ))}
    {ra rb out : List (ℕ × ℕ)} {m : Mem w} (lbLow : 256 ≤ lb) (layA : lb + 3 * (n + 1) ≤ SA)
    (layB : SA ≤ SB) (listA : RowListBuild74 m SA P rowsA) (listB : RowListBuild74 m SB P rowsB)
    (hiA : i < rowsA.length) (hiB : i < rowsB.length) (hra : rowsA[i] = ra)
    (hrb : rowsB[i] = rb) (int : bdv = 0 → ra.length + rb.length ≤ n + 1)
    (bdvFit : bdv < 2 ^ w) (hout : out = if bdv = 0 then unionRuns ra rb else [])
    (c149 : Holds m 149 bdv) (c150 : Holds m 150 i) (c163 : Holds m 163 P)
    (c164 : Holds m 164 SA) (c165 : Holds m 165 SB) (c167 : Holds m 167 lb) :
    MemSpec (iteCell 149 s11Merge s11Empty) m fun k m' ↦
      RunPairWords m' lb out ∧ Holds m' 136 out.length ∧
      out.length ≤ (if bdv = 0 then ra.length + rb.length else 0) ∧
      FrameOn (fun a ↦ (128 ≤ a ∧ a < 148) ∨ (lb ≤ a ∧ a < lb + 3 * (n + 1))) m m' ∧
      k ≤ (if bdv = 0 then 120 * (ra.length + rb.length) + 176 else 10) := by
  have fitA := listA.2.1
  have pLe := listA.1
  by_cases hb : bdv = 0
  · simp only [hb, ↓reduceIte] at hout ⊢
    subst hout
    have hl := int hb
    have hu := step11_unionRuns_length ra rb
    subst hb
    refine MemSpec.iteCell_zero c149 (MemSpec.mono (s11Merge_spec lbLow listA listB hiA hiB hra
      hrb (by omega) (by omega) c150 c163 c164 c165 c167) ?_) (by omega)
    rintro k m' ⟨words, cnt, f, cost⟩
    exact ⟨words, cnt, hu, f.mono fun j h ↦ by omega, by omega⟩
  · simp only [hb, ↓reduceIte] at hout ⊢
    subst hout
    refine MemSpec.iteCell_nonzero c149 (ofNat_word_ne_zero (Nat.pos_of_ne_zero hb) bdvFit)
      (MemSpec.mono (s11Empty_spec (P := P) (by omega) (by omega) c163) ?_) (by omega)
    rintro k m' ⟨cnt, f, rfl⟩
    exact ⟨trivial, cnt, le_rfl, f.mono fun j h ↦ by omega, le_rfl⟩

private theorem s11ListSet_spec {w iCell D P i lb : ℕ} {m : Mem w} (big : 256 < 2 ^ w)
    (hI : 136 ≤ iCell) (hI' : iCell < 256)
    (h168 : Holds m 168 D) (h163 : Holds m 163 P) (hi : Holds m iCell i)
    (h167 : Holds m 167 lb) :
    MemSpec (s11ListSet iCell) m fun k m' ↦
      Holds m' 132 D ∧ Holds m' 133 P ∧ Holds m' 134 i ∧ Holds m' 135 lb ∧
      FrameOn (fun a ↦ 132 ≤ a ∧ a < 136) m m' ∧ k = 16 := by
  unfold s11ListSet
  mstep copyWordCell_spec h168
  mstep copyWordCell_spec (by vr_read h163)
  mstep copyWordCell_spec (by vr_read hi)
  mlast copyWordCell_spec (by vr_read h167)
  exact ⟨by vr_read, by vr_read, by vr_read, by vr_read, by vr_frame, rfl⟩

private theorem s11Body_spec {w n S P ps pos i j v bdv lb SA SB D Dhi : ℕ}
    {rowsA rowsB pre : List (List (ℕ × ℕ))} {ra rb out : List (ℕ × ℕ)} {m : Mem w}
    (big : 256 ≤ S) (Sfit : S + 4 * (n + 1) + 16 < 2 ^ w) (Shi : S + 4 * (n + 1) + 16 ≤ lb)
    (hpos : pos < n) (hv : v < n) (hps : ps ≤ pos) (hidx : pos - ps = i)
    (bdvFit : bdv < 2 ^ w) (_jFit : j + 1 < 2 ^ w)
    (layD : lb + 3 * (n + 1) ≤ D) (layA : Dhi ≤ SA) (layB : SA ≤ SB) (DhiFit : Dhi < 2 ^ w)
    (listA : RowListBuild74 m SA P rowsA) (listB : RowListBuild74 m SB P rowsB)
    (hiA : i < rowsA.length) (hiB : i < rowsB.length) (hra : rowsA[i] = ra)
    (hrb : rowsB[i] = rb) (int : bdv = 0 → ra.length + rb.length ≤ n + 1)
    (hout : out = if bdv = 0 then unionRuns ra rb else [])
    (dest : RowListBuild74 m D P pre) (hpre : pre.length = i) (room : i < P)
    (win : D + P + 1 + 3 * (runsBefore pre pre.length + (n + 1)) ≤ Dhi)
    (h160 : Holds m 160 (j + 1)) (h161 : Holds m 161 pos) (h162 : Holds m 162 ps)
    (h163 : Holds m 163 P) (h164 : Holds m 164 SA) (h165 : Holds m 165 SB)
    (h167 : Holds m 167 lb) (h168 : Holds m 168 D) (cn : Holds m 193 n) (cS : Holds m 227 S)
    (cv : Holds m (S + 3 * (n + 1) + pos + 16) v)
    (cb : Holds m (S + 2 * (n + 1) + v + 16) bdv) :
    MemSpec s11Body m fun k m' ↦
      RowListBuild74 m' D P (pre ++ [out]) ∧ Holds m' 160 j ∧ Holds m' 161 (pos + 1) ∧
      FrameOn (fun x ↦ (128 ≤ x ∧ x < 162) ∨ (lb ≤ x ∧ x < Dhi)) m m' ∧
      k ≤ (if bdv = 0 then 170 * (ra.length + rb.length) + 400 else 200) := by
  have fitA := listA.2.1
  have fitB := listB.2.1
  have pLe := listA.1
  have lbLow : 256 ≤ lb := by omega
  unfold s11Body
  refine MemSpec.bind (s11Prologue_spec big Sfit hpos hv hps cn cS h161 h162 cv cb) ?_
  rintro k₁ m₁ ⟨c149, c150, f₁, rfl⟩
  rw [hidx] at c150
  refine MemSpec.bind (s11Branch_spec (n := n) lbLow (by omega) layB
    (listA.of_same (f₁.same fun x l r ↦ by omega)) (listB.of_same (f₁.same fun x l r ↦ by omega))
    hiA hiB hra hrb int bdvFit hout c149 c150 (s11_hold f₁ h163 (by omega) (by omega))
    (s11_hold f₁ h164 (by omega) (by omega)) (s11_hold f₁ h165 (by omega) (by omega))
    (s11_hold f₁ h167 (by omega) (by omega))) ?_
  rintro k₂ m₂ ⟨words, cnt, len, f₂, cost₂⟩
  have lenN : out.length ≤ n + 1 := by
    by_cases hb : bdv = 0
    · simp only [hb, ↓reduceIte] at len
      exact len.trans (int hb)
    · simp only [hb, ↓reduceIte] at len
      omega
  refine MemSpec.bind (s11ListSet_spec (iCell := 150) (by omega) (by omega) (by omega)
    (s11_hold f₂ (s11_hold f₁ h168 (by omega) (by omega)) (by omega) (by omega))
    (s11_hold f₂ (s11_hold f₁ h163 (by omega) (by omega)) (by omega) (by omega))
    (s11_hold f₂ c150 (by omega) (by omega))
    (s11_hold f₂ (s11_hold f₁ h167 (by omega) (by omega)) (by omega) (by omega))) ?_
  rintro k₃ m₃ ⟨s132, s133, s134, s135, f₃, rfl⟩
  rw [← hpre] at s134
  refine MemSpec.bind (rowListAppend_spec_below (C := 128) (s := lb) (b := D) (k := P)
    (rows := pre) (row := out) (by omega) (by omega) (by omega) (by omega)
    (dest.of_same (((f₁.same fun x l r ↦ by omega).trans (f₂.same fun x l r ↦ by omega)).trans
      (f₃.same fun x l r ↦ by omega)))
    (runPairWords_of_same words (f₃.same fun x l r ↦ by omega) (by omega))
    s132 s133 s134 s135 (s11_hold f₃ cnt (by omega) (by omega))) ?_
  rintro k₄ m₄ ⟨dest₄, -, -, -, -, -, -, keep₄, same₄, cost₄⟩
  have f₄ := s11_frame_of (W := fun x ↦ (128 ≤ x ∧ x < 140) ∨ (D ≤ x ∧ x < Dhi)) keep₄ same₄
    fun x h ↦ by omega
  have g161 : Holds m₄ 161 pos := s11_hold f₄ (s11_hold f₃ (s11_hold f₂ (s11_hold f₁ h161
    (by omega) (by omega)) (by omega) (by omega)) (by omega) (by omega)) (by omega) (by omega)
  have g160 : Holds m₄ 160 (j + 1) := s11_hold f₄ (s11_hold f₃ (s11_hold f₂ (s11_hold f₁ h160
    (by omega) (by omega)) (by omega) (by omega)) (by omega) (by omega)) (by omega) (by omega)
  mstep addConstCell_spec g161
  mlast subConstCell_spec (a := j + 1) (k := 1) (by vr_read g160)
  refine ⟨dest₄.of_same (by rl_same), by vr_val, by vr_val, ?_, ?_⟩
  · refine FrameOn.update (FrameOn.update ?_ (by omega) (by omega)) (by omega)
      (by omega)
    exact (f₁.mono fun x h ↦ by omega).trans ((f₂.mono fun x h ↦ by omega).trans
      ((f₃.mono fun x h ↦ by omega).trans (f₄.mono fun x h ↦ by omega)))
  · by_cases hb : bdv = 0
    · simp only [hb, ↓reduceIte] at cost₂ len ⊢
      omega
    · simp only [hb, ↓reduceIte] at cost₂ len ⊢
      omega

private theorem s11CopyBody_spec {w n P i j lb D SU SUhi : ℕ}
    {rows pre : List (List (ℕ × ℕ))} {m : Mem w} (lbLow : 256 ≤ lb)
    (layD : lb + 3 * (n + 1) ≤ D) (src : RowListBuild74 m D P rows) (hi : i < rows.length)
    (rlen : rows[i].length ≤ n + 1) (layU : D + P + 1 + 3 * runsBefore rows rows.length ≤ SU)
    (dest : RowListBuild74 m SU P pre) (hpre : pre.length = i) (room : i < P)
    (win : SU + P + 1 + 3 * (runsBefore pre pre.length + rows[i].length) ≤ SUhi)
    (hiFit : SUhi < 2 ^ w) (jFit : j + 1 < 2 ^ w)
    (h160 : Holds m 160 (j + 1)) (h161 : Holds m 161 i) (h163 : Holds m 163 P)
    (h166 : Holds m 166 SU) (h167 : Holds m 167 lb) (h168 : Holds m 168 D) :
    MemSpec s11CopyBody m fun k m' ↦
      RowListBuild74 m' SU P (pre ++ [rows[i]]) ∧ Holds m' 160 j ∧ Holds m' 161 (i + 1) ∧
      FrameOn (fun x ↦ (128 ≤ x ∧ x < 162) ∨ (lb ≤ x ∧ x < lb + 3 * (n + 1)) ∨
        (SU ≤ x ∧ x < SUhi)) m m' ∧
      k ≤ 100 * rows[i].length + 200 := by
  have fitD := src.2.1
  have pLe := src.1
  have eR := runsBefore_succ hi
  have mR := runsBefore_mono (rows := rows) (show i + 1 ≤ rows.length by omega)
  unfold s11CopyBody
  refine MemSpec.bind (s11ListSet_spec (iCell := 161) (by omega) (by omega) (by omega) h168 h163
    h161 h167) ?_
  rintro k₁ m₁ ⟨s132, s133, s134, s135, f₁, rfl⟩
  refine MemSpec.bind (rowListRead_spec_below (C := 128) (d := lb) (b := D) (k := P) (i := i)
    (by omega) (src.of_same (f₁.same fun x l r ↦ by omega)) hi (by omega) s132 s133 s134
    s135) ?_
  rintro k₂ m₂ ⟨words, cnt, -, -, b5, b6, b7, keep₂, same₂, cost₂⟩
  have f₂ := s11_frame_of (W := fun x ↦ (128 ≤ x ∧ x < 140) ∨ (lb ≤ x ∧ x < lb + 3 * (n + 1)))
    keep₂ same₂ fun x h ↦ by omega
  have g166 : Holds m₂ 166 SU :=
    s11_hold f₂ (s11_hold f₁ h166 (by omega) (by omega)) (by omega) (by omega)
  have g161 : Holds m₂ 161 i :=
    s11_hold f₂ (s11_hold f₁ h161 (by omega) (by omega)) (by omega) (by omega)
  have g160 : Holds m₂ 160 (j + 1) :=
    s11_hold f₂ (s11_hold f₁ h160 (by omega) (by omega)) (by omega) (by omega)
  mstep copyWordCell_spec g166
  refine MemSpec.bind (rowListAppend_spec_below (C := 128) (s := lb) (b := SU) (k := P)
    (rows := pre) (row := rows[i]) (by omega) (by omega) (by omega) (by omega)
    (dest.of_same ((f₁.same fun x l r ↦ by omega).trans ((f₂.same fun x l r ↦ by omega).trans
      ((Same.refl _ _ _).update (by omega) (Or.inl (by omega))))))
    (runPairWords_of_same words ((Same.refl _ _ _).update (by omega) (Or.inl (by omega)))
      (by omega))
    (show Holds _ 132 SU by vr_read) (show Holds _ 133 P by vr_read b5)
    (show Holds _ 134 pre.length by rw [hpre]; vr_read b6) (show Holds _ 135 lb by vr_read b7)
    (show Holds _ 136 rows[i].length by vr_read cnt)) ?_
  rintro k₃ m₃ ⟨dest₃, -, -, -, -, -, -, keep₃, same₃, cost₃⟩
  have f₃ := s11_frame_of (W := fun x ↦ (128 ≤ x ∧ x < 140) ∨ (SU ≤ x ∧ x < SUhi))
    keep₃ same₃ fun x h ↦ by omega
  have k161 : Holds m₃ 161 i :=
    s11_hold f₃ (show Holds _ 161 i by vr_read g161) (by omega) (by omega)
  have k160 : Holds m₃ 160 (j + 1) :=
    s11_hold f₃ (show Holds _ 160 (j + 1) by vr_read g160) (by omega) (by omega)
  mstep addConstCell_spec k161
  mlast subConstCell_spec (a := j + 1) (k := 1) (by vr_read k160)
  refine ⟨dest₃.of_same (by rl_same), by vr_val, by vr_val, ?_, by omega⟩
  refine FrameOn.update (FrameOn.update ?_ (by omega) (by omega)) (by omega)
    (by omega)
  refine (f₁.mono fun x h ↦ by omega).trans ((f₂.mono fun x h ↦ by omega).trans ?_)
  exact FrameOn.trans (FrameOn.update (FrameOn.refl _ _) (by omega) (by omega))
    (f₃.mono fun x h ↦ by omega)

private theorem s11SetupA_spec {w n S p ps P SA SB SU lb : ℕ} {m : Mem w}
    (big : 256 ≤ S) (fitS : S + 8 * (n + 1) + p + 16 < 2 ^ w)
    (_lbFit : lb + 3 * (n + 1) < 2 ^ w) (_SAfit : SA < 2 ^ w) (_SBfit : SB < 2 ^ w)
    (_SUfit : SU < 2 ^ w) (_psFit : ps < 2 ^ w) (_PFit : P < 2 ^ w)
    (cn : Holds m 193 n) (cS : Holds m 227 S) (cp : Holds m 178 p)
    (cA : Holds m 242 SA) (cB : Holds m 243 SB) (cU : Holds m 244 SU) (cL : Holds m 236 lb)
    (rps : Holds m (S + 7 * (n + 1) + p + 16) ps)
    (rpz : Holds m (S + 7 * (n + 1) + p + (n + 1) + 16) P) :
    MemSpec s11SetupA m fun k m' ↦
      Holds m' 160 P ∧ Holds m' 161 ps ∧ Holds m' 162 ps ∧ Holds m' 163 P ∧
      Holds m' 164 SA ∧ Holds m' 165 SB ∧ Holds m' 166 SU ∧ Holds m' 167 lb ∧
      Holds m' 168 (lb + 3 * (n + 1)) ∧ Holds m' 132 (lb + 3 * (n + 1)) ∧ Holds m' 133 P ∧
      FrameOn (fun a ↦ 128 ≤ a ∧ a < 176) m m' ∧ k ≤ 100 := by
  unfold s11SetupA
  mstep addConstCell_spec (a := n) cn
  mstep bumpCell_spec (mult := 7) (a := S) (b := n + 1) (by cell_read) (by cell_read)
  mstep bumpCell_spec (mult := 1) (a := S + 7 * (n + 1)) (b := p) (by cell_read) (by cell_read)
  mstep derefWordCell_spec (off := 16) (p := S + 7 * (n + 1) + p) (by cell_read) (by cell_read)
  mstep bumpCell_spec (mult := 1) (a := S + 7 * (n + 1) + p) (b := n + 1) (by cell_read)
    (by cell_read)
  mstep derefWordCell_spec (off := 16) (p := S + 7 * (n + 1) + p + (n + 1)) (by cell_read)
    (by cell_read)
  mstep copyWordCell_spec (by cell_read)
  mstep copyWordCell_spec (by cell_read)
  mstep copyWordCell_spec (by cell_read)
  mstep copyWordCell_spec (by cell_read)
  mstep copyWordCell_spec (by cell_read)
  mstep copyWordCell_spec (by cell_read)
  mstep bumpCell_spec (mult := 3) (a := lb) (b := n + 1) (by cell_read) (by cell_read)
  mstep copyWordCell_spec (by cell_read)
  mlast copyWordCell_spec (by cell_read)
  exact ⟨by vr_read, by vr_read, by vr_read, by vr_read, by vr_read, by vr_read, by vr_read,
    by vr_read, by vr_read, by vr_read, by vr_read, by vr_frame, by omega⟩

private theorem s11SetupB_spec {w SU P : ℕ} {m : Mem w} (big : 256 < 2 ^ w)
    (h166 : Holds m 166 SU) (h163 : Holds m 163 P) :
    MemSpec s11SetupB m fun k m' ↦
      Holds m' 132 SU ∧ Holds m' 133 P ∧ FrameOn (fun a ↦ 132 ≤ a ∧ a < 134) m m' ∧ k = 8 := by
  unfold s11SetupB
  mstep copyWordCell_spec h166
  mlast copyWordCell_spec (by vr_read h163)
  exact ⟨by vr_read, by vr_read, by vr_frame, rfl⟩

private theorem s11SetupC_spec {w P : ℕ} {m : Mem w} (big : 256 < 2 ^ w) (pFit : P < 2 ^ w)
    (h163 : Holds m 163 P) :
    MemSpec s11SetupC m fun k m' ↦
      Holds m' 160 P ∧ Holds m' 161 0 ∧ Holds m' 163 P ∧
      FrameOn (fun a ↦ 160 ≤ a ∧ a < 162) m m' ∧ k = 11 := by
  unfold s11SetupC
  mstep copyWordCell_spec h163
  mlast subCells_spec (a := P) (b := P) (by vr_read h163) (by vr_read h163)
  exact ⟨by vr_read, by vr_val, by vr_read h163, by vr_frame, rfl⟩

private theorem s11_row_len {n : ℕ} {L : StaticData74 n} {a b : Fin n → List (ℕ × ℕ)}
    {Q : Finset (Fin n)} (int : ∀ v ∈ Q \ L.bd, (a v).length + (b v).length ≤ n + 1)
    {v : Fin n} (hv : v ∈ Q) : (step11Row74 L a b v).length ≤ n + 1 := by
  unfold step11Row74
  by_cases hm : v ∈ L.bd
  · simp [hm]
  · simp only [hm, ↓reduceIte]
    exact (step11_unionRuns_length _ _).trans (int v (Finset.mem_sdiff.mpr ⟨hv, hm⟩))

private theorem s11Rows_spec {n : ℕ} {L : StaticData74 n} {point : Fin n → ℝ × ℝ} {Δ : ℕ}
    (valid : L.Valid point Δ) {w S lb SA SB D Dhi : ℕ} {m : Mem w}
    (p : Fin L.count) (a b : Fin n → List (ℕ × ℕ))
    (int : ∀ v ∈ L.piece p \ L.bd, (a v).length + (b v).length ≤ n + 1)
    (big : 256 ≤ S) (Shi : S + 4 * (n + 1) + 16 ≤ lb) (bN : L.B ≤ n)
    (layD : lb + 3 * (n + 1) ≤ D) (win : D + n + 1 + 3 * (n * (n + 1)) ≤ Dhi)
    (layA : Dhi ≤ SA) (layB : SA ≤ SB) (DhiFit : Dhi < 2 ^ w)
    (listA : RowList74 m SA (L.pieceRows74 p a)) (listB : RowList74 m SB (L.pieceRows74 p b))
    (cmem : ∀ i : Fin n, Holds m (S + 3 * (n + 1) + i + 16) (L.member i))
    (cbd : ∀ v : Fin n, Holds m (S + 2 * (n + 1) + v + 16) (L.bdIndexSucc v))
    (c160 : Holds m 160 (L.piece p).card) (c161 : Holds m 161 (L.pieceStart p))
    (c162 : Holds m 162 (L.pieceStart p)) (c163 : Holds m 163 (L.piece p).card)
    (c164 : Holds m 164 SA) (c165 : Holds m 165 SB) (c167 : Holds m 167 lb)
    (c168 : Holds m 168 D) (cn : Holds m 193 n) (cS : Holds m 227 S)
    (dest : RowListBuild74 m D (L.piece p).card []) :
    MemSpec (whileCell 160 s11Body) m fun k m' ↦
      RowList74 m' D (L.pieceRows74 p (step11Row74 L a b)) ∧
      FrameOn (fun x ↦ (128 ≤ x ∧ x < 162) ∨ (lb ≤ x ∧ x < Dhi)) m m' ∧
      k ≤ ∑ i ∈ Finset.range (L.piece p).card,
        (step11Pc L p (step11Cost1 L a b) ((L.piece p).card - (i + 1)) + 4) + 3 := by
  have PS := L.pieceStart_add_card_le p
  have lenA : (L.pieceRows74 p a).length = (L.piece p).card := L.pieceRows74_length p a
  have lenB : (L.pieceRows74 p b).length = (L.piece p).card := L.pieceRows74_length p b
  have lenU : (L.pieceRows74 p (step11Row74 L a b)).length = (L.piece p).card :=
    L.pieceRows74_length p _
  have lA : RowListBuild74 m SA (L.piece p).card (L.pieceRows74 p a) := by
    have h : RowListBuild74 m SA (L.pieceRows74 p a).length (L.pieceRows74 p a) := listA
    rwa [lenA] at h
  have lB : RowListBuild74 m SB (L.piece p).card (L.pieceRows74 p b) := by
    have h : RowListBuild74 m SB (L.pieceRows74 p b).length (L.pieceRows74 p b) := listB
    rwa [lenB] at h
  have fitA := lA.2.1
  have fitB := lB.2.1
  have Sfit : S + 4 * (n + 1) + 16 < 2 ^ w := by omega
  have nn : n * (n + 1) = n * n + n := by ring
  refine MemSpec.mono (MemSpec.countdown (N := (L.piece p).card)
    (cost := fun i ↦ step11Pc L p (step11Cost1 L a b) ((L.piece p).card - (i + 1)))
    (fun j m' ↦ j ≤ (L.piece p).card ∧ Holds m' 160 j ∧
      Holds m' 161 (L.pieceStart p + ((L.piece p).card - j)) ∧
      RowListBuild74 m' D (L.piece p).card
        ((L.pieceRows74 p (step11Row74 L a b)).take ((L.piece p).card - j)) ∧
      (∀ r ∈ (L.pieceRows74 p (step11Row74 L a b)).take ((L.piece p).card - j),
        r.length ≤ n + 1) ∧
      FrameOn (fun x ↦ (128 ≤ x ∧ x < 162) ∨ (lb ≤ x ∧ x < Dhi)) m m')
    (by omega) (fun j m' h ↦ ⟨by have := h.1; omega, h.2.1⟩) ?_
    ⟨le_rfl, c160, by simpa using c161, by simpa using dest, by simp, FrameOn.refl _ _⟩) ?_
  · rintro j m₁ ⟨hj, h160, h161, dest1, lens1, f1⟩
    have hpos : L.pieceStart p + ((L.piece p).card - (j + 1)) < n := by omega
    have vPiece : L.member ⟨L.pieceStart p + ((L.piece p).card - (j + 1)), hpos⟩ ∈ L.piece p := by
      rw [L.mem_piece]
      exact (valid.member_pieceOf_eq_iff p _).mpr ⟨by dsimp only; omega,
        by dsimp only; omega⟩
    have hrowA : (L.pieceRows74 p a)[(L.piece p).card - (j + 1)]'(by omega) =
        a (L.member ⟨L.pieceStart p + ((L.piece p).card - (j + 1)), hpos⟩) := by
      rw [L.pieceRows74_getElem p a]
    have hrowB : (L.pieceRows74 p b)[(L.piece p).card - (j + 1)]'(by omega) =
        b (L.member ⟨L.pieceStart p + ((L.piece p).card - (j + 1)), hpos⟩) := by
      rw [L.pieceRows74_getElem p b]
    have hrowU : (L.pieceRows74 p (step11Row74 L a b))[(L.piece p).card - (j + 1)]'(by omega) =
        step11Row74 L a b (L.member ⟨L.pieceStart p + ((L.piece p).card - (j + 1)), hpos⟩) := by
      rw [L.pieceRows74_getElem p (step11Row74 L a b)]
    have cv : Holds m (S + 3 * (n + 1) + (L.pieceStart p + ((L.piece p).card - (j + 1))) + 16)
        (L.member ⟨L.pieceStart p + ((L.piece p).card - (j + 1)), hpos⟩) :=
      cmem ⟨L.pieceStart p + ((L.piece p).card - (j + 1)), hpos⟩
    obtain ⟨v, hvdef⟩ : ∃ v, L.member ⟨L.pieceStart p + ((L.piece p).card - (j + 1)), hpos⟩ = v :=
      ⟨_, rfl⟩
    rw [hvdef] at vPiece hrowA hrowB hrowU cv
    have vLt := v.isLt
    have cb := cbd v
    have bdLe := s11_bdIndexSucc_le L v
    have int' : L.bdIndexSucc v = 0 → (a v).length + (b v).length ≤ n + 1 := fun hb ↦
      int v (Finset.mem_sdiff.mpr ⟨vPiece, fun hm ↦ by
        have := L.bdIndexSucc_pos_iff.mpr hm
        omega⟩)
    have hout : step11Row74 L a b v =
        if L.bdIndexSucc v = 0 then unionRuns (a v) (b v) else [] := by
      unfold step11Row74
      by_cases hm : v ∈ L.bd
      · have := L.bdIndexSucc_pos_iff.mpr hm
        have hne : L.bdIndexSucc v ≠ 0 := by omega
        simp only [hm, hne, ↓reduceIte]
      · have h0 : L.bdIndexSucc v = 0 := by
          by_contra h
          exact hm (L.bdIndexSucc_pos_iff.mp (Nat.pos_of_ne_zero h))
        simp only [hm, h0, ↓reduceIte]
    have preLen : ((L.pieceRows74 p (step11Row74 L a b)).take
        ((L.piece p).card - (j + 1))).length = (L.piece p).card - (j + 1) := by
      rw [List.length_take, lenU]
      omega
    have rbLe : runsBefore ((L.pieceRows74 p (step11Row74 L a b)).take
        ((L.piece p).card - (j + 1))) ((L.pieceRows74 p (step11Row74 L a b)).take
        ((L.piece p).card - (j + 1))).length ≤ ((L.piece p).card - (j + 1)) * (n + 1) := by
      rw [runsBefore_length]
      have := s11_sum_lengths_le (n + 1) _ lens1
      rw [preLen] at this
      exact this
    have mulLe : ((L.piece p).card - (j + 1) + 1) * (n + 1) ≤ n * (n + 1) :=
      Nat.mul_le_mul_right _ (by omega)
    rw [Nat.succ_mul] at mulLe
    refine MemSpec.mono (s11Body_spec (i := (L.piece p).card - (j + 1)) (j := j)
      (pre := (L.pieceRows74 p (step11Row74 L a b)).take ((L.piece p).card - (j + 1)))
      (out := step11Row74 L a b v)
      big Sfit Shi hpos vLt (by omega) (by omega) (by omega) (by omega) layD layA layB DhiFit
      (lA.of_same (f1.same fun x l r ↦ by omega)) (lB.of_same (f1.same fun x l r ↦ by omega))
      (by omega) (by omega) hrowA hrowB int' hout dest1 preLen (by omega) (by omega)
      h160 h161 (s11_hold f1 c162 (by omega) (by omega)) (s11_hold f1 c163 (by omega) (by omega))
      (s11_hold f1 c164 (by omega) (by omega)) (s11_hold f1 c165 (by omega) (by omega))
      (s11_hold f1 c167 (by omega) (by omega)) (s11_hold f1 c168 (by omega) (by omega))
      (s11_hold f1 cn (by omega) (by omega)) (s11_hold f1 cS (by omega) (by omega))
      (s11_hold f1 cv (by omega) (by omega)) (s11_hold f1 cb (by omega) (by omega))) ?_
    rintro k m₂ ⟨dest2, c160', c161', f2, cost2⟩
    have takeEq : (L.pieceRows74 p (step11Row74 L a b)).take ((L.piece p).card - j) =
        (L.pieceRows74 p (step11Row74 L a b)).take ((L.piece p).card - (j + 1)) ++
          [step11Row74 L a b v] := by
      rw [show (L.piece p).card - j = (L.piece p).card - (j + 1) + 1 by omega,
        List.take_succ_eq_append_getElem (by omega), hrowU]
    refine ⟨⟨by omega, c160', ?_, by rw [takeEq]; exact dest2, ?_, f1.trans f2⟩, ?_⟩
    · rw [show L.pieceStart p + ((L.piece p).card - j) =
        L.pieceStart p + ((L.piece p).card - (j + 1)) + 1 by omega]
      exact c161'
    · rw [takeEq]
      intro r hr
      rcases List.mem_append.mp hr with hr | hr
      · exact lens1 r hr
      · rw [List.mem_singleton.mp hr]
        exact s11_row_len int vPiece
    · show k ≤ step11Pc L p (step11Cost1 L a b) ((L.piece p).card - (j + 1))
      simp only [step11Pc, hpos, ↓reduceDIte, hvdef, step11Cost1]
      by_cases hm : v ∈ L.bd
      · have := L.bdIndexSucc_pos_iff.mpr hm
        have hne : L.bdIndexSucc v ≠ 0 := by omega
        simp only [hm, hne, ↓reduceIte] at cost2 ⊢
        exact cost2
      · have h0 : L.bdIndexSucc v = 0 := by
          by_contra h
          exact hm (L.bdIndexSucc_pos_iff.mp (Nat.pos_of_ne_zero h))
        simp only [hm, h0, ↓reduceIte] at cost2 ⊢
        exact cost2
  · rintro k m' ⟨⟨-, -, -, dest', -, f'⟩, hk⟩
    refine ⟨?_, f', hk⟩
    have e : (L.pieceRows74 p (step11Row74 L a b)).take ((L.piece p).card - 0) =
        L.pieceRows74 p (step11Row74 L a b) := by
      rw [Nat.sub_zero]
      exact List.take_of_length_le (by rw [lenU])
    rw [e] at dest'
    show RowListBuild74 m' D (L.pieceRows74 p (step11Row74 L a b)).length _
    rw [lenU]
    exact dest'

private theorem s11Copy_spec {n : ℕ} {L : StaticData74 n} {w lb D SU SUhi : ℕ} {m : Mem w}
    (p : Fin L.count) (u : Fin n → List (ℕ × ℕ))
    (ulen : ∀ r ∈ L.pieceRows74 p u, r.length ≤ n + 1)
    (lbLow : 256 ≤ lb) (layD : lb + 3 * (n + 1) ≤ D)
    (layU : D + n + 1 + 3 * (n * (n + 1)) ≤ SU)
    (win : SU + n + 1 + 3 * (n * (n + 1)) ≤ SUhi) (hiFit : SUhi < 2 ^ w)
    (src : RowList74 m D (L.pieceRows74 p u))
    (c160 : Holds m 160 (L.piece p).card) (c161 : Holds m 161 0)
    (c163 : Holds m 163 (L.piece p).card) (c166 : Holds m 166 SU) (c167 : Holds m 167 lb)
    (c168 : Holds m 168 D) (dest : RowListBuild74 m SU (L.piece p).card []) :
    MemSpec (whileCell 160 s11CopyBody) m fun k m' ↦
      RowList74 m' SU (L.pieceRows74 p u) ∧
      FrameOn (fun x ↦ (128 ≤ x ∧ x < 162) ∨ (lb ≤ x ∧ x < lb + 3 * (n + 1)) ∨
        (SU ≤ x ∧ x < SUhi)) m m' ∧
      k ≤ ∑ i ∈ Finset.range (L.piece p).card,
        (step11Pc L p (fun v ↦ 100 * (u v).length + 200) ((L.piece p).card - (i + 1)) + 4) +
          3 := by
  have PS := L.pieceStart_add_card_le p
  have hPn : (L.piece p).card ≤ n := by omega
  have lenU : (L.pieceRows74 p u).length = (L.piece p).card := L.pieceRows74_length p u
  have sR : RowListBuild74 m D (L.piece p).card (L.pieceRows74 p u) := by
    have h : RowListBuild74 m D (L.pieceRows74 p u).length (L.pieceRows74 p u) := src
    rwa [lenU] at h
  have nn : n * (n + 1) = n * n + n := by ring
  have rbAll : runsBefore (L.pieceRows74 p u) (L.pieceRows74 p u).length ≤ n * (n + 1) := by
    rw [runsBefore_length]
    have := s11_sum_lengths_le (n + 1) _ ulen
    rw [lenU] at this
    exact this.trans (Nat.mul_le_mul_right _ hPn)
  refine MemSpec.mono (MemSpec.countdown (N := (L.piece p).card)
    (cost := fun i ↦ step11Pc L p (fun v ↦ 100 * (u v).length + 200)
      ((L.piece p).card - (i + 1)))
    (fun j m' ↦ j ≤ (L.piece p).card ∧ Holds m' 160 j ∧ Holds m' 161 ((L.piece p).card - j) ∧
      RowListBuild74 m' SU (L.piece p).card ((L.pieceRows74 p u).take ((L.piece p).card - j)) ∧
      FrameOn (fun x ↦ (128 ≤ x ∧ x < 162) ∨ (lb ≤ x ∧ x < lb + 3 * (n + 1)) ∨
        (SU ≤ x ∧ x < SUhi)) m m')
    (by omega) (fun j m' h ↦ ⟨by have := h.1; omega, h.2.1⟩) ?_
    ⟨le_rfl, c160, by simpa using c161, by simpa using dest, FrameOn.refl _ _⟩) ?_
  · rintro j m₁ ⟨hj, h160, h161, dest1, f1⟩
    have hpos : L.pieceStart p + ((L.piece p).card - (j + 1)) < n := by omega
    have hrow : (L.pieceRows74 p u)[(L.piece p).card - (j + 1)]'(by omega) =
        u (L.member ⟨L.pieceStart p + ((L.piece p).card - (j + 1)), hpos⟩) := by
      rw [L.pieceRows74_getElem p u]
    have rlen : ((L.pieceRows74 p u)[(L.piece p).card - (j + 1)]'(by omega)).length ≤ n + 1 :=
      ulen _ (by apply List.getElem_mem)
    have preLen : ((L.pieceRows74 p u).take ((L.piece p).card - (j + 1))).length =
        (L.piece p).card - (j + 1) := by
      rw [List.length_take, lenU]
      omega
    have lens1 : ∀ r ∈ (L.pieceRows74 p u).take ((L.piece p).card - (j + 1)), r.length ≤ n + 1 :=
      fun r hr ↦ ulen r (List.mem_of_mem_take hr)
    have rbLe : runsBefore ((L.pieceRows74 p u).take ((L.piece p).card - (j + 1)))
        ((L.pieceRows74 p u).take ((L.piece p).card - (j + 1))).length ≤
        ((L.piece p).card - (j + 1)) * (n + 1) := by
      rw [runsBefore_length]
      have := s11_sum_lengths_le (n + 1) _ lens1
      rw [preLen] at this
      exact this
    have mulLe : ((L.piece p).card - (j + 1) + 1) * (n + 1) ≤ n * (n + 1) :=
      Nat.mul_le_mul_right _ (by omega)
    rw [Nat.succ_mul] at mulLe
    refine MemSpec.mono (s11CopyBody_spec (n := n) (i := (L.piece p).card - (j + 1)) (j := j)
      (SUhi := SUhi) lbLow layD (sR.of_same (f1.same fun x l r ↦ by omega)) (by omega) rlen
      (by omega) dest1 preLen (by omega) (by omega) hiFit (by omega) h160 h161
      (s11_hold f1 c163 (by omega) (by omega)) (s11_hold f1 c166 (by omega) (by omega))
      (s11_hold f1 c167 (by omega) (by omega)) (s11_hold f1 c168 (by omega) (by omega))) ?_
    rintro k m₂ ⟨dest2, c160', c161', f2, cost2⟩
    have takeEq : (L.pieceRows74 p u).take ((L.piece p).card - j) =
        (L.pieceRows74 p u).take ((L.piece p).card - (j + 1)) ++
          [(L.pieceRows74 p u)[(L.piece p).card - (j + 1)]'(by omega)] := by
      rw [show (L.piece p).card - j = (L.piece p).card - (j + 1) + 1 by omega,
        List.take_succ_eq_append_getElem (by omega)]
    refine ⟨⟨by omega, c160', ?_, by rw [takeEq]; exact dest2, f1.trans f2⟩, ?_⟩
    · rw [show (L.piece p).card - j = (L.piece p).card - (j + 1) + 1 by omega]
      exact c161'
    · show k ≤ step11Pc L p (fun v ↦ 100 * (u v).length + 200) ((L.piece p).card - (j + 1))
      simp only [step11Pc, hpos, ↓reduceDIte]
      rw [hrow] at cost2
      exact cost2
  · rintro k m' ⟨⟨-, -, -, dest', f'⟩, hk⟩
    refine ⟨?_, f', hk⟩
    have e : (L.pieceRows74 p u).take ((L.piece p).card - 0) = L.pieceRows74 p u := by
      rw [Nat.sub_zero]
      exact List.take_of_length_le (by rw [lenU])
    rw [e] at dest'
    show RowListBuild74 m' SU (L.pieceRows74 p u).length _
    rw [lenU]
    exact dest'

public theorem step11Union74_spec : Grow74Step11UnionSpec step11Union74 1000 1000 := by
  intro n ctx L p ord a b X Y m _hp st listA listB hA hB c178 _c175
  obtain ⟨bI, bT, bS, bB, -⟩ := static74_bases n
  have quad := quadratic_le_seg n
  have low := low_le_seg n
  have fit := segments_fit n
  have sq : (n + 2) ^ 2 = n * n + 4 * n + 4 := by ring
  have nn : n * (n + 1) = n * n + n := by ring
  have lbE : regionBase n .leg = 12 * seg n := rfl
  have saE : slotBase74 n 5 = 18 * seg n := rfl
  have sbE : slotBase74 n 6 = 19 * seg n := rfl
  have suE : slotBase74 n 7 = 20 * seg n := rfl
  obtain ⟨dn, -, -, -, db⟩ := st.dirs.dir
  have dn' : Holds m 193 n := dn
  have d227 : Holds m 227 (regionBase n .staticData) := db .staticData
  have d236 : Holds m 236 (regionBase n .leg) := db .leg
  have d242 : Holds m 242 (slotBase74 n 5) := db (.slot 5)
  have d243 : Holds m 243 (slotBase74 n 6) := db (.slot 6)
  have d244 : Holds m 244 (slotBase74 n 7) := db (.slot 7)
  have c178' : Holds m 178 p := c178
  obtain ⟨cN, bN, -⟩ := st.sizes
  have pLt : (p : ℕ) < n := p.isLt.trans_le cN
  have PS := L.pieceStart_add_card_le p
  have rps : Holds m (regionBase n .staticData + 7 * (n + 1) + p + 16) (L.pieceStart p) := by
    have := st.pStart p
    unfold stVec at this
    rwa [show regionBase n .staticData + (16 + 7 * (n + 1)) + (p : ℕ) =
      regionBase n .staticData + 7 * (n + 1) + p + 16 by ring] at this
  have rpz : Holds m (regionBase n .staticData + 7 * (n + 1) + p + (n + 1) + 16)
      (L.piece p).card := by
    have := st.pSize p
    unfold stVec at this
    rwa [show regionBase n .staticData + (16 + 8 * (n + 1)) + (p : ℕ) =
      regionBase n .staticData + 7 * (n + 1) + p + (n + 1) + 16 by ring] at this
  have cmem : ∀ i : Fin n, Holds m (regionBase n .staticData + 3 * (n + 1) + i + 16)
      (L.member i) := fun i ↦ by
    have := st.member i
    unfold stVec at this
    rwa [show regionBase n .staticData + (16 + 3 * (n + 1)) + (i : ℕ) =
      regionBase n .staticData + 3 * (n + 1) + i + 16 by ring] at this
  have cbd : ∀ v : Fin n, Holds m (regionBase n .staticData + 2 * (n + 1) + v + 16)
      (L.bdIndexSucc v) := fun v ↦ by
    have := st.bdIdx v
    unfold stVec at this
    rwa [show regionBase n .staticData + (16 + 2 * (n + 1)) + (v : ℕ) =
      regionBase n .staticData + 2 * (n + 1) + v + 16 by ring] at this
  have hR : (pieceGround74 ctx L p).card ≤ n := by
    simpa using Finset.card_le_univ (pieceGround74 ctx L p)
  have int : ∀ v ∈ L.piece p \ L.bd, (a v).length + (b v).length ≤ n + 1 := by
    intro v hv
    have h1 := canonicalRuns_length_le (hA v hv).1 (hA v hv).2.1
    have h2 := canonicalRuns_length_le (hB v hv).1 (hB v hv).2.1
    have h3 : 2 * (((pieceGround74 ctx L p).card + 1) / 2) ≤ (pieceGround74 ctx L p).card + 1 :=
      Nat.mul_div_le _ 2
    omega

  unfold step11Union74
  refine MemSpec.bind (s11SetupA_spec (S := regionBase n .staticData) (lb := regionBase n .leg)
    (by omega) (by omega) (by omega) (by omega) (by omega) (by omega) (by omega) (by omega)
    dn' d227 c178' d242 d243 d244 d236 rps rpz) ?_
  rintro k₁ m₁ ⟨a160, a161, a162, a163, a164, a165, a166, a167, a168, a132, a133, f₁, cost₁⟩

  refine MemSpec.bind (rowListInit_spec (C := 128) (b := regionBase n .leg + 3 * (n + 1))
    (k := (L.piece p).card) (by omega) (by omega) a132 a133) ?_
  rintro k₂ m₂ ⟨init₂, -, -, -, keep₂, same₂, rfl⟩
  have f₂ := s11_frame_of (W := fun x ↦ (128 ≤ x ∧ x < 140) ∨
    (regionBase n .leg + 3 * (n + 1) ≤ x ∧ x < regionBase n .leg + 3 * (n + 1) + 1))
    keep₂ same₂ fun x h ↦ by omega
  have up2 : ∀ a x, Holds m₁ a x → 140 ≤ a → a < regionBase n .leg → Holds m₂ a x :=
    fun a x h l r ↦ s11_hold f₂ h (by omega) (by omega)
  have up12 : ∀ a x, Holds m a x → 176 ≤ a → a < regionBase n .leg → Holds m₂ a x :=
    fun a x h l r ↦ up2 a x (s11_hold f₁ h (by omega) (by omega)) (by omega) r

  refine MemSpec.bind (s11Rows_spec st.valid (S := regionBase n .staticData)
    (lb := regionBase n .leg) (SA := slotBase74 n 5) (SB := slotBase74 n 6)
    (D := regionBase n .leg + 3 * (n + 1))
    (Dhi := regionBase n .leg + 3 * (n + 1) + n + 1 + 3 * (n * (n + 1))) p a b int
    (by omega) (by omega) bN le_rfl le_rfl (by omega) (by omega) (by omega)
    (listA.of_same ((f₁.same fun x l r ↦ by omega).trans (f₂.same fun x l r ↦ by omega)))
    (listB.of_same ((f₁.same fun x l r ↦ by omega).trans (f₂.same fun x l r ↦ by omega)))
    (fun i ↦ have := i.isLt; up12 _ _ (cmem i) (by omega) (by omega))
    (fun v ↦ have := v.isLt; up12 _ _ (cbd v) (by omega) (by omega))
    (up2 _ _ a160 (by omega) (by omega)) (up2 _ _ a161 (by omega) (by omega))
    (up2 _ _ a162 (by omega) (by omega)) (up2 _ _ a163 (by omega) (by omega))
    (up2 _ _ a164 (by omega) (by omega)) (up2 _ _ a165 (by omega) (by omega))
    (up2 _ _ a167 (by omega) (by omega)) (up2 _ _ a168 (by omega) (by omega))
    (up12 _ _ dn' (by omega) (by omega)) (up12 _ _ d227 (by omega) (by omega)) init₂) ?_
  rintro k₃ m₃ ⟨rowsD, f₃, cost₃⟩
  have up23 : ∀ a x, Holds m₂ a x → 162 ≤ a → a < regionBase n .leg → Holds m₃ a x :=
    fun a x h l r ↦ s11_hold f₃ h (by omega) (by omega)

  refine MemSpec.bind (s11SetupB_spec (by omega)
    (up23 _ _ (up2 _ _ a166 (by omega) (by omega)) (by omega) (by omega))
    (up23 _ _ (up2 _ _ a163 (by omega) (by omega)) (by omega) (by omega))) ?_
  rintro k₄ m₄ ⟨b132, b133, f₄, rfl⟩
  refine MemSpec.bind (rowListInit_spec (C := 128) (b := slotBase74 n 7)
    (k := (L.piece p).card) (by omega) (by omega) b132 b133) ?_
  rintro k₅ m₅ ⟨init₅, -, -, -, keep₅, same₅, rfl⟩
  have f₅ := s11_frame_of (W := fun x ↦ (128 ≤ x ∧ x < 140) ∨
    (slotBase74 n 7 ≤ x ∧ x < slotBase74 n 7 + 1)) keep₅ same₅ fun x h ↦ by omega
  have up35 : ∀ a x, Holds m₃ a x → 140 ≤ a → a < regionBase n .leg → Holds m₅ a x :=
    fun a x h l r ↦ s11_hold f₅ (s11_hold f₄ h (by omega) (by omega)) (by omega) (by omega)

  refine MemSpec.bind (s11SetupC_spec (P := (L.piece p).card) (by omega) (by omega)
    (up35 _ _ (up23 _ _ (up2 _ _ a163 (by omega) (by omega)) (by omega) (by omega))
      (by omega) (by omega))) ?_
  rintro k₆ m₆ ⟨e160, e161, e163, f₆, rfl⟩
  have up36 : ∀ a x, Holds m₃ a x → 162 ≤ a → a < regionBase n .leg → Holds m₆ a x :=
    fun a x h l r ↦ s11_hold f₆ (up35 a x h (by omega) r) (by omega) (by omega)

  have ulen : ∀ r ∈ L.pieceRows74 p (step11Row74 L a b), r.length ≤ n + 1 := by
    intro r hr
    simp only [StaticData74.pieceRows74, List.mem_map, List.mem_range] at hr
    obtain ⟨t, ht, rfl⟩ := hr
    split_ifs with hh
    · exact s11_row_len int ((L.mem_piece).mpr ((st.valid.member_pieceOf_eq_iff p _).mpr
        ⟨by dsimp only; omega, by dsimp only; omega⟩))
    · simp
  have lenU : (L.pieceRows74 p (step11Row74 L a b)).length = (L.piece p).card :=
    L.pieceRows74_length p _
  have rbU : runsBefore (L.pieceRows74 p (step11Row74 L a b))
      (L.pieceRows74 p (step11Row74 L a b)).length ≤ n * (n + 1) := by
    rw [runsBefore_length]
    have := s11_sum_lengths_le (n + 1) _ ulen
    rw [lenU] at this
    exact this.trans (Nat.mul_le_mul_right _ (by omega))
  have cellsU : rowListCells (L.pieceRows74 p (step11Row74 L a b)) ≤
      n + 1 + 3 * (n * (n + 1)) := by
    unfold rowListCells
    omega
  have src : RowList74 m₆ (regionBase n .leg + 3 * (n + 1))
      (L.pieceRows74 p (step11Row74 L a b)) :=
    rowsD.of_same (((f₄.same fun x l r ↦ by omega).trans (f₅.same fun x l r ↦ by omega)).trans
      (f₆.same fun x l r ↦ by omega))
  refine MemSpec.mono (s11Copy_spec p (step11Row74 L a b) ulen (lb := regionBase n .leg)
    (D := regionBase n .leg + 3 * (n + 1)) (SU := slotBase74 n 7)
    (SUhi := slotBase74 n 7 + n + 1 + 3 * (n * (n + 1))) (by omega) le_rfl (by omega) le_rfl
    (by omega) src e160 e161 e163
    (up36 _ _ (up23 _ _ (up2 _ _ a166 (by omega) (by omega)) (by omega) (by omega))
      (by omega) (by omega))
    (up36 _ _ (up23 _ _ (up2 _ _ a167 (by omega) (by omega)) (by omega) (by omega))
      (by omega) (by omega))
    (up36 _ _ (up23 _ _ (up2 _ _ a168 (by omega) (by omega)) (by omega) (by omega))
      (by omega) (by omega))
    (init₅.of_same (f₆.same fun x l r ↦ by omega))) ?_
  rintro k₇ m₇ ⟨rowsU, f₇, cost₇⟩
  have fAll : FrameOn (fun x ↦ x < 176 ∨
      (regionBase n .leg ≤ x ∧ x < regionBase n .leg + seg n) ∨
      (slotBase74 n 7 ≤ x ∧ x < slotBase74 n 7 + seg n)) m m₇ :=
    (f₁.mono fun x h ↦ by omega).trans ((f₂.mono fun x h ↦ by omega).trans
      ((f₃.mono fun x h ↦ by omega).trans ((f₄.mono fun x h ↦ by omega).trans
      ((f₅.mono fun x h ↦ by omega).trans ((f₆.mono fun x h ↦ by omega).trans
      (f₇.mono fun x h ↦ by omega))))))
  refine ⟨fun v ↦ 1000 * ((a v).length + (b v).length + 1), step11Row74 L a b, ?_, ?_, rowsU,
    ?_, fAll, ?_⟩
  · intro v hv
    have hv' : v ∉ L.bd := (Finset.mem_sdiff.mp hv).2
    have e : step11Row74 L a b v = unionRuns (a v) (b v) := by simp [step11Row74, hv']
    obtain ⟨canA, endA, locA⟩ := hA v hv
    obtain ⟨canB, endB, locB⟩ := hB v hv
    obtain ⟨can, cover, -⟩ := unionRuns_canonical canA canB
    rw [e]
    exact ⟨le_rfl, can, step11_unionRuns_stop_le canA canB endA endB,
      step11_localRuns_union locA locB cover⟩
  · intro v hv
    simp [step11Row74, (Finset.mem_inter.mp hv).2]
  · have sf := static74_fits n
    refine st.of_frameOn (by omega) fAll (fun i l r _ ↦ ?_) (fun i l r ↦ by omega)
      (fun i l r ↦ by omega)
    unfold low74Dir at l
    unfold cstackBase at r
    omega
  · rw [s11_sum st.valid p] at cost₃ cost₇
    have pw : ∀ v ∈ L.piece p, step11Cost1 L a b v + (100 * (step11Row74 L a b v).length + 200) ≤
        (if v ∈ L.piece p \ L.bd then 1000 * ((a v).length + (b v).length + 1) else 0) + 400 := by
      intro v hv
      unfold step11Cost1
      by_cases hm : v ∈ L.bd
      · have e : step11Row74 L a b v = [] := by simp [step11Row74, hm]
        have hn : v ∉ L.piece p \ L.bd := fun h ↦ (Finset.mem_sdiff.mp h).2 hm
        simp only [hm, hn, e, ↓reduceIte, List.length_nil]
        omega
      · have e : step11Row74 L a b v = unionRuns (a v) (b v) := by simp [step11Row74, hm]
        have hin : v ∈ L.piece p \ L.bd := Finset.mem_sdiff.mpr ⟨hv, hm⟩
        have hl := step11_unionRuns_length (a v) (b v)
        simp only [hm, hin, e, ↓reduceIte]
        omega
    have sumLe := Finset.sum_le_sum pw
    have e1 : ∑ v ∈ L.piece p, (step11Cost1 L a b v +
        (100 * (step11Row74 L a b v).length + 200)) = ∑ v ∈ L.piece p, step11Cost1 L a b v +
        ∑ v ∈ L.piece p, (100 * (step11Row74 L a b v).length + 200) := Finset.sum_add_distrib
    have e2 : ∑ v ∈ L.piece p, ((if v ∈ L.piece p \ L.bd then
        1000 * ((a v).length + (b v).length + 1) else 0) + 400) =
        ∑ v ∈ L.piece p \ L.bd, 1000 * ((a v).length + (b v).length + 1) +
          (L.piece p).card * 400 := by
      rw [Finset.sum_add_distrib, Finset.sum_ite_mem,
        Finset.inter_eq_right.mpr Finset.sdiff_subset, Finset.sum_const, smul_eq_mul]
    rw [e1, e2] at sumLe
    beta_reduce
    omega

public theorem step11_unionBound74 {n : ℕ} {ctx : Section74Context n} {L : StaticData74 n}
    {j : ℕ} {draw : Fin ((2 * ctx.σ + 1) * n) → Bool} (K : RoundConsts74)
    (r : RoundRun74 ctx L j draw) (i : ℕ) (p : Fin L.count) (v : Fin n) (hK : K.cU = 1000) :
    1000 * ((legOut74 r (.previousToAuxiliary (i + 1)) true p v).length +
      (legOut74 r (.typedToAuxiliary (i + 1)) true p v).length + 1) = unionBound74 K r i p v := by
  unfold unionBound74
  rw [hK]

#print axioms step11_unionRuns_length
#print axioms step11_unionRuns_stop_le
#print axioms step11_localRuns_union
#print axioms s11_sum
#print axioms s11Prologue_spec
#print axioms s11LocA_spec
#print axioms s11LocB_spec
#print axioms s11Merge_spec
#print axioms s11Branch_spec
#print axioms s11ListSet_spec
#print axioms s11Body_spec
#print axioms s11CopyBody_spec
#print axioms s11SetupA_spec
#print axioms s11Rows_spec
#print axioms s11Copy_spec
#print axioms step11Union74_spec
#print axioms step11_unionBound74

end BaselineAudit
