module

public import Imp13ConvAudit
public import Imp13ChargeAudit
public import Piece74RestrictRamAudit

namespace ImproveAudit

open BaselineAudit UDG.Ram Finset

section Data

variable {n : ℕ}

@[expose] public def c31Pos (ord : Fin n ≃ Fin n) (G : Finset (Fin n)) (i : ℕ) : ℕ :=
  ((restrictOrder ord G).map Fin.val).getD i 0

@[expose] public def c31Row (bitRow : Fin n → Fin n → Bool) (c : ℕ) : Finset ℕ :=
  if h : c < n then (univ.filter fun x : Fin n ↦ bitRow ⟨c, h⟩ x = true).image Fin.val else ∅

@[expose] public def c31Cen (cs : List (Fin n)) (t : ℕ) : ℕ := (cs.map Fin.val).getD t 0

@[expose] public def c31F (bitRow : Fin n → Fin n → Bool) (cs : List (Fin n)) (t : ℕ) :
    Finset ℕ :=
  if t < cs.length then c31Row bitRow (c31Cen cs t) else ∅

@[expose] public def c31Runs (cs : List (Fin n)) (rowIn : Fin n → List (ℕ × ℕ)) (t : ℕ) :
    List (ℕ × ℕ) :=
  if h : t < cs.length then rowIn cs[t] else []

@[expose] public def c31Rid (rid : Fin n → ℕ) (x : ℕ) : ℕ := if h : x < n then rid ⟨x, h⟩ else 0

@[expose] public def c31Rv (reps : List (Fin n)) (a : ℕ) : ℕ := (reps.map Fin.val).getD a 0

@[expose] public def c31Bit {q : ℕ} (reps : List (Fin n)) (hq : reps.length = q)
    (bitRow : Fin n → Fin n → Bool) (a : Fin q) (c : Fin n) : Bool :=
  bitRow c (reps[(a : ℕ)]'(by rw [hq]; exact a.isLt))

@[expose] public def c31Data (so ta : Fin n ≃ Fin n) (G : Finset (Fin n)) (rid : Fin n → ℕ)
    (reps : List (Fin n)) {q : ℕ} (hq : reps.length = q) (bitRow : Fin n → Fin n → Bool)
    (cs : List (Fin n)) (rowIn : Fin n → List (ℕ × ℕ)) (ptr : ℕ → ℕ) : CvData where
  lam := c31Pos so G
  mu := c31Pos ta G
  rid := c31Rid rid
  rv := c31Rv reps
  F := c31F bitRow cs
  T := glGatherT cs.length (glBitN (c31Bit reps hq bitRow)) (c31Cen cs)
  ptr := ptr
  runs := c31Runs cs rowIn

public theorem c31Pos_eq (ord : Fin n ≃ Fin n) (G : Finset (Fin n)) {i : ℕ}
    (h : i < (restrictOrder ord G).length) :
    c31Pos ord G i = ((restrictOrder ord G)[i] : ℕ) := by
  simp [c31Pos, List.getD_eq_getElem?_getD, h]

public theorem c31Cen_eq (cs : List (Fin n)) {t : ℕ} (h : t < cs.length) :
    c31Cen cs t = (cs[t] : ℕ) := by
  simp [c31Cen, List.getD_eq_getElem?_getD, h]

public theorem c31_mem_row (bitRow : Fin n → Fin n → Bool) (v x : Fin n) :
    (x : ℕ) ∈ c31Row bitRow v ↔ bitRow v x = true := by
  simp [c31Row, v.isLt, Fin.val_inj]

public theorem c31F_eq (bitRow : Fin n → Fin n → Bool) (cs : List (Fin n)) {t : ℕ}
    (h : t < cs.length) : c31F bitRow cs t = c31Row bitRow (cs[t] : ℕ) := by
  simp only [c31F, h, ↓reduceIte, c31Cen_eq cs h]

public theorem c31_listPos_map (p : ℕ → Bool) (l : List (Fin n)) :
    listPos p (l.map Fin.val) = listPos (fun x ↦ p x.val) l := by
  ext k
  simp only [mem_listPos, atPos, List.getElem?_map, Option.any_map]

public theorem c31_exactPos (ord : Fin n ≃ Fin n) (G : Finset (Fin n)) (S : Finset ℕ) :
    exactPos (c31Pos ord G) G.card S =
      listPos (fun x : Fin n ↦ decide ((x : ℕ) ∈ S)) (restrictOrder ord G) := by
  have hl : ((restrictOrder ord G).map Fin.val).length = G.card := by
    simp [restrictOrder_length]
  rw [← hl, exactPos_eq_listPos S (fun i h ↦ ?_), c31_listPos_map]
  rw [List.length_map] at h
  rw [c31Pos_eq ord G h, List.getElem_map]

public theorem c31_localRuns_of_runSet {ord : Fin n ≃ Fin n} {G : Finset (Fin n)}
    {X : Set (Fin n)} {runs : List (ℕ × ℕ)} (p : Fin n → Bool)
    (hp : ∀ x ∈ G, p x = true ↔ x ∈ X) (hXG : X ⊆ ↑G)
    (hs : runSet runs = ↑(listPos p (restrictOrder ord G))) : LocalRuns ord G X runs := by
  unfold LocalRuns
  rw [hs]
  ext x
  simp only [Set.mem_inter_iff, Finset.mem_coe, Set.mem_preimage]
  constructor
  · intro hx
    have xg : x ∈ G := hXG hx
    refine ⟨xg, mem_listPos.mpr ?_⟩
    have h := restrictOrder_getElem?_localRank ord G xg
    simp only [atPos, h, Option.any_some]
    exact (hp x xg).mpr hx
  · rintro ⟨xg, xm⟩
    have h := restrictOrder_getElem?_localRank ord G xg
    have := mem_listPos.mp xm
    simp only [atPos, h, Option.any_some] at this
    exact (hp x xg).mp this

public theorem c31_stop_le {ord : Fin n ≃ Fin n} {G : Finset (Fin n)} {runs : List (ℕ × ℕ)}
    (p : Fin n → Bool) (pos : ∀ r ∈ runs, r.1 < r.2)
    (hs : runSet runs = ↑(listPos p (restrictOrder ord G))) : ∀ r ∈ runs, r.2 ≤ G.card := by
  refine cg_stop_le_of_runSet_lt pos fun k hk ↦ ?_
  rw [hs] at hk
  have := mem_range.mp (listPos_subset_range _ _ hk)
  rwa [restrictOrder_length] at this

public theorem c31_hp {G : Finset (Fin n)} {bitRow : Fin n → Fin n → Bool} {X : Set (Fin n)}
    {v : Fin n} (hX : X = {x | bitRow v x = true} ∩ ↑G) :
    ∀ x ∈ G, decide ((x : ℕ) ∈ c31Row bitRow v) = true ↔ x ∈ X := by
  intro x xg
  rw [hX, decide_eq_true_iff, c31_mem_row]
  simp [xg]

public theorem c31_sem {so ta : Fin n ≃ Fin n} {G : Finset (Fin n)} {rid : Fin n → ℕ}
    {reps : List (Fin n)} {q : ℕ} (hq : reps.length = q) {bitRow : Fin n → Fin n → Bool}
    {cs : List (Fin n)} {rowIn : Fin n → List (ℕ × ℕ)} {ptr : ℕ → ℕ} {X : Fin n → Set (Fin n)}
    (f LA MA : ℕ) (hrid : ∀ x, rid x < q) (hX : ∀ v, X v = {x | bitRow v x = true} ∩ ↑G)
    (canon : ∀ v ∈ cs, CanonicalRuns (rowIn v))
    (stop : ∀ v ∈ cs, ∀ r ∈ rowIn v, r.2 ≤ G.card)
    (loc : ∀ v ∈ cs, LocalRuns so G (X v) (rowIn v)) :
    CvSem (cwLay n (seg n) (lg31 n) f G.card G.card cs.length q LA MA)
      (c31Data so ta G rid reps hq bitRow cs rowIn ptr) := by
  have lenS := restrictOrder_length so G
  have lenT := restrictOrder_length ta G
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, rfl⟩
  · intro i (hi : i < G.card)
    show c31Pos so G i < n
    rw [c31Pos_eq so G (by omega)]
    exact Fin.isLt _
  · intro i i' (hi : i < G.card) (hi' : i' < G.card) h
    change c31Pos so G i = c31Pos so G i' at h
    rw [c31Pos_eq so G (by omega), c31Pos_eq so G (by omega), Fin.val_inj] at h
    exact (cg_restrictOrder_nodup so G).getElem_inj_iff.mp h
  · intro i i' (hi : i < G.card) (hi' : i' < G.card) h
    change c31Pos ta G i = c31Pos ta G i' at h
    rw [c31Pos_eq ta G (by omega), c31Pos_eq ta G (by omega), Fin.val_inj] at h
    exact (cg_restrictOrder_nodup ta G).getElem_inj_iff.mp h
  · intro j (hj : j < G.card)
    have hjT : j < (restrictOrder ta G).length := by omega
    have xg : (restrictOrder ta G)[j] ∈ G :=
      (mem_restrictOrder ta G _).mp (List.getElem_mem hjT)
    obtain ⟨i, hi, e⟩ := List.mem_iff_getElem.mp ((mem_restrictOrder so G _).mpr xg)
    refine ⟨i, (by rw [← lenS]; exact hi : i < G.card), ?_⟩
    show c31Pos so G i = c31Pos ta G j
    rw [c31Pos_eq so G hi, c31Pos_eq ta G hjT, e]
  · intro i (hi : i < G.card)
    show c31Rid rid (c31Pos so G i) < q
    rw [c31Pos_eq so G (by omega)]
    simp only [c31Rid, Fin.isLt, ↓reduceDIte, Fin.eta]
    exact hrid _
  · intro a (ha : a < q) s (hs : s < cs.length)
    show glGatherT cs.length (glBitN (c31Bit reps hq bitRow)) (c31Cen cs) (a * cs.length + s) =
      decide (c31Rv reps a ∈ c31F bitRow cs s)
    refine (glGatherT_entry (glBitN (c31Bit reps hq bitRow)) (c31Cen cs) (a := a) hs).trans ?_
    simp only [c31F_eq _ _ hs, c31Cen_eq _ hs]
    have ha' : a < reps.length := by omega
    have hrv : c31Rv reps a = (reps[a] : ℕ) := by
      simp [c31Rv, List.getD_eq_getElem?_getD, ha']
    rw [hrv]
    simp only [c31_mem_row]
    simp only [glBitN, ha, Fin.isLt, and_self, ↓reduceDIte, c31Bit, Fin.eta]
    simp
  · intro s (hs : cs.length ≤ s)
    show c31F bitRow cs s = ∅
    simp only [c31F, show ¬ s < cs.length by omega, ↓reduceIte]
  · intro s (hs : s < cs.length)
    show CanonicalRuns (c31Runs cs rowIn s)
    simp only [c31Runs, hs, ↓reduceDIte]
    exact canon _ (List.getElem_mem hs)
  · intro s (hs : s < cs.length)
    show runSet (c31Runs cs rowIn s) = ↑(exactPos (c31Pos so G) G.card (c31F bitRow cs s))
    simp only [c31Runs, hs, ↓reduceDIte]
    rw [c31F_eq _ _ hs, c31_exactPos]
    have mem := List.getElem_mem hs
    exact runSet_eq_listPos_restrictOrder _ (c31_hp (hX _)) (loc _ mem) (stop _ mem)
  · show G.card ≤ n
    simpa using card_le_univ G

public theorem c31_out {so ta : Fin n ≃ Fin n} {G : Finset (Fin n)} {rid : Fin n → ℕ}
    {reps : List (Fin n)} {q : ℕ} (hq : reps.length = q) {bitRow : Fin n → Fin n → Bool}
    {cs : List (Fin n)} {rowIn : Fin n → List (ℕ × ℕ)} {ptr : ℕ → ℕ} {X : Fin n → Set (Fin n)}
    (hX : ∀ v, X v = {x | bitRow v x = true} ∩ ↑G) {t : ℕ} (ht : t < cs.length)
    {row : List (ℕ × ℕ)} (hc : CanonicalRuns row)
    (hr : runSet row = ↑(exactPos (c31Data so ta G rid reps hq bitRow cs rowIn ptr).mu G.card
      ((c31Data so ta G rid reps hq bitRow cs rowIn ptr).F t))) :
    RunsOk31 ta G (X cs[t]) row := by
  change runSet row = ↑(exactPos (c31Pos ta G) G.card (c31F bitRow cs t)) at hr
  rw [c31F_eq _ _ ht, c31_exactPos] at hr
  refine ⟨hc, c31_stop_le _ hc.1 hr, c31_localRuns_of_runSet _ (c31_hp (hX _)) ?_ hr⟩
  rw [hX]
  exact Set.inter_subset_right

end Data

section Call

variable {n : ℕ}

@[expose] public noncomputable def c31Bits (ctx : Section74Context n) (j : ℕ)
    (f : RoundRowFamily) : Fin n → Fin n → Bool :=
  fun v x ↦ roundBallBit ctx.graph ctx.kind (ctx.radius j) f v x

@[expose] public noncomputable def c31So (ctx : Section74Context n)
    (raw : Fin (ctx.rounds * ((2 * ctx.σ + 1) * n)) → Bool) (u : Draws31 ctx)
    (j : Fin ctx.rounds) (s : RoundOrder ctx.σ) : Fin n ≃ Fin n :=
  gordOrder31 ctx raw u (roundSlot31 ctx j s)

@[expose] public noncomputable def c31CallData (ctx : Section74Context n) (L : StaticData74 n)
    (raw : Fin (ctx.rounds * ((2 * ctx.σ + 1) * n)) → Bool) (u : Draws31 ctx)
    (j : Fin ctx.rounds) (leg : RoundLeg ctx.σ) (s : RoundOrder ctx.σ) (p : Fin L.count)
    (cs : List (Fin n)) (rowIn : Fin n → List (ℕ × ℕ)) (ptr : ℕ → ℕ) : CvData :=
  c31Data (c31So ctx raw u j s) (c31So ctx raw u j (leg.target ctx)) (pieceGround74 ctx L p)
    (repId31 ctx raw j leg.family) (repList31 ctx raw j leg.family)
    (repList31_length ctx raw j leg.family) (c31Bits ctx j leg.family) cs rowIn ptr

public theorem c31_hX (ctx : Section74Context n) (L : StaticData74 n) (j : ℕ) (p : Fin L.count)
    (f : RoundRowFamily) (v : Fin n) :
    clipRow74 ctx L j p f v = {x | c31Bits ctx j f v x = true} ∩ ↑(pieceGround74 ctx L p) := by
  ext x
  simp [clipRow74, c31Bits, roundBallBit]

public theorem c31_unitRow (ctx : Section74Context n) (j : ℕ) {sl : Fin (2 * ctx.σ + 1)}
    {f : RoundRowFamily} (hs : slotFamily ctx.σ sl = f) (v x : Fin n) :
    unitRow ctx.point ctx.kind (ctx.radius j) ctx.σ (finProdFinEquiv (sl, v)) x =
      c31Bits ctx j f v x := by
  simp [unitRow, hs, Section74Context.graph, c31Bits]

public theorem c31_slot (ctx : Section74Context n) (L : StaticData74 n) (leg : RoundLeg ctx.σ)
    {s : RoundOrder ctx.σ} (hsrc : leg.source ctx = some s) (p : Fin L.count) :
    ∃ sl : Fin (2 * ctx.σ + 1), slotFamily ctx.σ sl = leg.family ∧
      ∀ v ∈ legCenters31 L leg p, finProdFinEquiv (sl, v) ∈ leg.rows ctx L p := by
  cases leg with
  | step3 t => exact ⟨_, ch31_slot0 _, fun v hv ↦ ch31_mem_rows_step3 ctx L t p hv⟩
  | step9 t =>
    have h0 : 0 < t.val := by
      by_contra h
      simp [RoundLeg.source, show t.val = 0 by omega] at hsrc
    exact ⟨_, ch31_slotCum h0 t.isLt, fun v hv ↦ ch31_mem_rows_step9 ctx L t h0 p hv⟩
  | step10 t => exact ⟨_, ch31_slotTyped t, fun v hv ↦ ch31_mem_rows_step10 ctx L t p hv⟩
  | step13 => exact ⟨_, ch31_slot0 _, fun v hv ↦ ch31_mem_rows_step13 ctx L p hv⟩

public theorem c31_sum_range {α : Type*} [DecidableEq α] (g : α → ℕ) :
    ∀ (cs : List α) (h : ℕ → ℕ), cs.Nodup → (∀ t (ht : t < cs.length), h t = g cs[t]) →
      ∑ t ∈ range cs.length, h t = ∑ v ∈ cs.toFinset, g v
  | [], _, _, _ => by simp
  | a :: l, h, nd, hh => by
    rw [List.length_cons, sum_range_succ', List.toFinset_cons,
      sum_insert (fun hm ↦ (List.nodup_cons.mp nd).1 (List.mem_toFinset.mp hm)),
      c31_sum_range g l (fun t ↦ h (t + 1)) (List.nodup_cons.mp nd).2
        (fun t ht ↦ hh (t + 1) (by simp; omega)), hh 0 (by simp)]
    simp only [List.getElem_cons_zero]
    omega

public theorem c31_sum_inj_le (ctx : Section74Context n) (sl : Fin (2 * ctx.σ + 1))
    (g : Fin ((2 * ctx.σ + 1) * n) → ℕ) (C : Finset (Fin n))
    (rows : Finset (Fin ((2 * ctx.σ + 1) * n))) (hC : ∀ v ∈ C, finProdFinEquiv (sl, v) ∈ rows) :
    ∑ v ∈ C, g (finProdFinEquiv (sl, v)) ≤ ∑ i ∈ rows, g i := by
  have hinj : Set.InjOn (fun v : Fin n ↦ finProdFinEquiv (sl, v)) C := by
    intro a _ b _ h
    exact congrArg Prod.snd (finProdFinEquiv.injective h)
  calc ∑ v ∈ C, g (finProdFinEquiv (sl, v))
      = ∑ i ∈ C.image (fun v : Fin n ↦ finProdFinEquiv (sl, v)), g i := (sum_image hinj).symm
    _ ≤ ∑ i ∈ rows, g i := sum_le_sum_of_subset fun i hi ↦ by
        obtain ⟨v, hv, rfl⟩ := mem_image.mp hi
        exact hC v hv

public theorem c31_card_pos (l : List (Fin n)) (nd : l.Nodup) (P : Fin n → Prop)
    [DecidablePred P] (Q : ℕ → Prop) [DecidablePred Q]
    (hQ : ∀ i (h : i < l.length), Q i ↔ P l[i]) :
    ((range l.length).filter Q).card = (l.toFinset.filter P).card := by
  refine card_bij (fun i hi ↦ l[i]'(mem_range.mp (mem_filter.mp hi).1)) ?_ ?_ ?_
  · intro i hi
    obtain ⟨h1, h2⟩ := mem_filter.mp hi
    exact mem_filter.mpr ⟨List.mem_toFinset.mpr (List.getElem_mem _),
      (hQ i (mem_range.mp h1)).mp h2⟩
  · intro i hi i' hi' e
    exact nd.getElem_inj_iff.mp e
  · intro x hx
    obtain ⟨xl, xP⟩ := mem_filter.mp hx
    obtain ⟨i, hi, e⟩ := List.mem_iff_getElem.mp (List.mem_toFinset.mp xl)
    refine ⟨i, mem_filter.mpr ⟨mem_range.mpr hi, (hQ i hi).mpr (e ▸ xP)⟩, e⟩

public theorem c31_rv_rid (ctx : Section74Context n)
    (raw : Fin (ctx.rounds * ((2 * ctx.σ + 1) * n)) → Bool) (j : Fin ctx.rounds)
    (f : RoundRowFamily) (x : Fin n) :
    c31Rv (repList31 ctx raw j f) (c31Rid (repId31 ctx raw j f) x) = (rep31 ctx raw j f x : ℕ) := by
  have mem : rep31 ctx raw j f x ∈ repList31 ctx raw j f := by
    rw [repList31, Finset.mem_sort]
    exact mem_image_of_mem _ (mem_univ x)
  have hlt := List.idxOf_lt_length_of_mem mem
  simp only [c31Rid, x.isLt, ↓reduceDIte, Fin.eta, c31Rv, repId31, List.getD_eq_getElem?_getD,
    List.getElem?_map, List.getElem?_eq_getElem hlt, Option.map_some, Option.getD_some]
  rw [List.getElem_idxOf hlt]

public theorem c31_exc_card (ctx : Section74Context n) (L : StaticData74 n)
    (raw : Fin (ctx.rounds * ((2 * ctx.σ + 1) * n)) → Bool) (u : Draws31 ctx)
    (j : Fin ctx.rounds) (s : RoundOrder ctx.σ) (p : Fin L.count) (f : RoundRowFamily)
    {sl : Fin (2 * ctx.σ + 1)} (hsl : slotFamily ctx.σ sl = f) (v : Fin n) :
    (excPos (c31Pos (c31So ctx raw u j s) (pieceGround74 ctx L p)) (pieceGround74 ctx L p).card
        (fun x ↦ c31Rv (repList31 ctx raw j f) (c31Rid (repId31 ctx raw j f) x))
        (c31Row (c31Bits ctx j f) v)).card =
      ((pieceGround74 ctx L p).filter fun x ↦
        unitRow ctx.point ctx.kind (ctx.radius j) ctx.σ (finProdFinEquiv (sl, v)) x ≠
          unitRow ctx.point ctx.kind (ctx.radius j) ctx.σ (finProdFinEquiv (sl, v))
            (rep31 ctx raw j f x)).card := by
  set G := pieceGround74 ctx L p
  set so := c31So ctx raw u j s
  have hG : (restrictOrder so G).toFinset = G := by
    ext x
    simp [mem_restrictOrder]
  unfold excPos posSet
  rw [← restrictOrder_length so G]
  conv_rhs => rw [← hG]
  refine c31_card_pos _ (cg_restrictOrder_nodup so G) _ _ fun i h ↦ ?_
  rw [c31Pos_eq so G h, c31_unitRow ctx j hsl, c31_unitRow ctx j hsl]
  unfold IsExc
  beta_reduce
  simp only [c31_rv_rid, c31_mem_row]
  generalize c31Bits ctx j f v (restrictOrder so G)[i] = a
  generalize c31Bits ctx j f v (rep31 ctx raw j f (restrictOrder so G)[i]) = b
  cases a <;> cases b <;> simp

public theorem c31_size_le (ctx : Section74Context n) (L : StaticData74 n)
    (raw : Fin (ctx.rounds * ((2 * ctx.σ + 1) * n)) → Bool) (u : Draws31 ctx)
    (j : Fin ctx.rounds) (leg : RoundLeg ctx.σ) {s : RoundOrder ctx.σ}
    (hsrc : leg.source ctx = some s) (p : Fin L.count) {cs : List (Fin n)} (nd : cs.Nodup)
    (hcs : ∀ v, v ∈ cs ↔ v ∈ legCenters31 L leg p) {rowIn : Fin n → List (ℕ × ℕ)}
    {ptr : ℕ → ℕ} (f LA MA : ℕ)
    (hin : ∀ v ∈ cs, RunsOk31 (c31So ctx raw u j s) (pieceGround74 ctx L p)
      (clipRow74 ctx L j p leg.family v) (rowIn v))
    (hout : ∀ t (ht : t < cs.length), RunsOk31 (c31So ctx raw u j (leg.target ctx))
      (pieceGround74 ctx L p) (clipRow74 ctx L j p leg.family cs[t])
      (cwRow (c31CallData ctx L raw u j leg s p cs rowIn ptr) (pieceGround74 ctx L p).card t)) :
    cvSize (cwLay n (seg n) (lg31 n) f (pieceGround74 ctx L p).card (pieceGround74 ctx L p).card
        cs.length (repQ31 ctx raw j leg.family) LA MA)
      (c31CallData ctx L raw u j leg s p cs rowIn ptr) ≤
      legPieceCost31 ctx L raw u j leg p + n + 1 := by
  obtain ⟨sl, hsl, hrows⟩ := c31_slot ctx L leg hsrc p
  set C := legCenters31 L leg p
  set D := c31CallData ctx L raw u j leg s p cs rowIn ptr
  have hfin : cs.toFinset = C := by
    ext v; rw [List.mem_toFinset, hcs]
  have hM : cs.length = C.card := by rw [← hfin, List.toFinset_card_of_nodup nd]
  have hMr : C.card ≤ (leg.rows ctx L p).card := by
    refine card_le_card_of_injOn (fun v ↦ finProdFinEquiv (sl, v)) (fun v hv ↦ hrows v hv) ?_
    intro a _ b _ h
    exact congrArg Prod.snd (finProdFinEquiv.injective h)
  have hMn : C.card ≤ n := by simpa using card_le_univ C
  have hMq : cs.length * repQ31 ctx raw j leg.family ≤ (leg.rows ctx L p).card * repQ31 ctx raw j leg.family := Nat.mul_le_mul_right _ (by omega)

  have hS : ∑ t ∈ range cs.length, (c31Runs cs rowIn t).length =
      ∑ v ∈ C, ch31Runs ctx L j p leg.family (c31So ctx raw u j s) v := by
    rw [← hfin]
    refine c31_sum_range _ cs _ nd fun t ht ↦ ?_
    simp only [c31Runs, ht, ↓reduceDIte]
    exact ch31_length_eq ctx L j p leg.family _ _ (hin _ (List.getElem_mem ht))
  have hS' := ch31_sum_le_rows ctx L j p leg.family sl hsl (c31So ctx raw u j s) C (leg.rows ctx L p) hrows

  have hT : ∑ t ∈ range cs.length,
      (starts (exactPos (c31Pos (c31So ctx raw u j (leg.target ctx)) (pieceGround74 ctx L p)) (pieceGround74 ctx L p).card
        (c31F (c31Bits ctx j leg.family) cs t))).card =
      ∑ v ∈ C, ch31Runs ctx L j p leg.family (c31So ctx raw u j (leg.target ctx)) v := by
    rw [← hfin]
    refine c31_sum_range _ cs _ nd fun t ht ↦ ?_
    have := cwRow_length D (pieceGround74 ctx L p).card t
    exact this.symm.trans (ch31_length_eq ctx L j p leg.family _ _ (hout t ht))
  have hT' := ch31_sum_le_rows ctx L j p leg.family sl hsl (c31So ctx raw u j (leg.target ctx))
    C (leg.rows ctx L p) hrows

  have hE : ∑ t ∈ range cs.length,
      (excPos (c31Pos (c31So ctx raw u j s) (pieceGround74 ctx L p)) (pieceGround74 ctx L p).card
        (fun x ↦ c31Rv (repList31 ctx raw j leg.family) (c31Rid (repId31 ctx raw j leg.family) x))
        (c31F (c31Bits ctx j leg.family) cs t)).card =
      ∑ v ∈ C, ((pieceGround74 ctx L p).filter fun x ↦
        unitRow ctx.point ctx.kind (ctx.radius j) ctx.σ (finProdFinEquiv (sl, v)) x ≠
          unitRow ctx.point ctx.kind (ctx.radius j) ctx.σ (finProdFinEquiv (sl, v))
            (rep31 ctx raw j leg.family x)).card := by
    rw [← hfin]
    refine c31_sum_range _ cs _ nd fun t ht ↦ ?_
    rw [c31F_eq _ _ ht]
    exact c31_exc_card ctx L raw u j s p leg.family hsl _
  have hE' := c31_sum_inj_le ctx sl (fun i ↦ ((pieceGround74 ctx L p).filter fun x ↦
      unitRow ctx.point ctx.kind (ctx.radius j) ctx.σ i x ≠
        unitRow ctx.point ctx.kind (ctx.radius j) ctx.σ i (rep31 ctx raw j leg.family x)).card)
    C (leg.rows ctx L p) hrows
  have eSrc : legSrc31 ctx raw u j leg =
      (List.finRange n).map (c31So ctx raw u j s).symm := by
    unfold legSrc31 c31So
    rw [hsrc, map_gordOrder31]
  have eTgt : legTgt31 ctx raw u j leg =
      (List.finRange n).map (c31So ctx raw u j (leg.target ctx)).symm := by
    unfold legTgt31 c31So
    rw [map_gordOrder31]
  have eCost := legPieceCost31_eq ctx L raw u j leg p
  rw [eSrc, eTgt] at eCost
  unfold pieceExc at eCost
  change 1 + (pieceGround74 ctx L p).card + cs.length + cs.length * repQ31 ctx raw j leg.family +
      ∑ t ∈ range cs.length, (c31Runs cs rowIn t).length +
      ∑ t ∈ range cs.length,
        (starts (exactPos (c31Pos (c31So ctx raw u j (leg.target ctx)) (pieceGround74 ctx L p)) (pieceGround74 ctx L p).card
          (c31F (c31Bits ctx j leg.family) cs t))).card +
      ∑ t ∈ range cs.length,
        (excPos (c31Pos (c31So ctx raw u j s) (pieceGround74 ctx L p)) (pieceGround74 ctx L p).card
          (fun x ↦ c31Rv (repList31 ctx raw j leg.family)
            (c31Rid (repId31 ctx raw j leg.family) x))
          (c31F (c31Bits ctx j leg.family) cs t)).card ≤ _
  rw [hS, hT, hE, eCost]
  omega

end Call

section Prep

variable {n : ℕ}

private theorem c31_eval_add {w a b : ℕ} :
    evalWordBinary .add (.word (BitVec.ofNat w a)) (.word (BitVec.ofNat w b)) =
      some (.word (BitVec.ofNat w (a + b))) := by
  simp [evalWordBinary, BitVec.ofNat_add_ofNat]

public theorem c31_piece_facts (n : ℕ) :
    256 + 12 * n + 4 ≤ regionBase n .piece ∧
    regionBase n .piece + 12 * n + 4 < 2 ^ wordWidth 96 n ∧
    regionBase n .piece + seg n ≤ lay31Ord n ∧
    regionBase n .piece + seg n ≤ regionBase n .leg := by
  have q := quadratic_le_seg n
  have e : regionBase n .piece = 11 * seg n := by simp [regionBase, segBase, Region74.index]
  have e2 : regionBase n .leg = 12 * seg n := by simp [regionBase, segBase, Region74.index]
  have e3 : lay31Ord n = 29 * seg n := rfl
  have lt := regionBase_add_lt (n := n) (a := 12 * n + 4) .piece (by nlinarith)
  refine ⟨by rw [e]; nlinarith, lt, by omega, by omega⟩

@[expose] public def c31CopyOrd (sel : ℕ) : Stmt :=
  .seq (copyWordCell 193 140) (.seq (mulCells 150 sel 193) (.seq (wordOpCells .add 150 150 150)
  (.seq (wordOpCells .add 141 215 150) (.seq (wordOpCells .add 142 235 193) (moveWordsDown 140)))))

public theorem c31CopyOrd_spec {sel k : ℕ} {ord : Fin n ≃ Fin n} {m : Mem (wordWidth 96 n)}
    (hsel : 176 ≤ sel ∧ sel < 256) (hk : k ≤ 72)
    (cn : Holds m 193 n) (cP : Holds m 235 (regionBase n .piece)) (cO : Holds m 215 (lay31Ord n))
    (cs : Holds m sel k)
    (words : ∀ r : Fin n, Holds m (lay31OrdSlot n k + r) (ord.symm r)) :
    MemSpec (c31CopyOrd sel) m fun c m' ↦
      (∀ r : Fin n, Holds m' (regionBase n .piece + n + r) (ord.symm r)) ∧
      FrameOn (fun a ↦ (140 ≤ a ∧ a < 151) ∨
        (regionBase n .piece + n ≤ a ∧ a < regionBase n .piece + n + n)) m m' ∧
      c ≤ 36 * n + 40 := by
  obtain ⟨f1, f2, f3, -⟩ := c31_piece_facts n
  have q := quadratic_le_seg n
  have e3 : lay31Ord n = 29 * seg n := rfl
  have slotLt : lay31OrdSlot n k + n < 2 ^ wordWidth 96 n := by
    unfold lay31OrdSlot
    rw [e3]
    have : k * (2 * n) + n ≤ 145 * n := by nlinarith
    have := segBase_lt (n := n) (r := 29) (a := k * (2 * n) + n) (by norm_num) (by nlinarith)
    unfold segBase at this
    omega
  have eS : lay31OrdSlot n k = lay31Ord n + (k * n + k * n) := by unfold lay31OrdSlot; ring
  have lowS : regionBase n .piece + seg n ≤ lay31OrdSlot n k := by unfold lay31OrdSlot; omega
  have nS : n ≤ seg n := by nlinarith
  simp only [Holds] at cn cP cO cs words
  unfold c31CopyOrd
  mstep copyWordCell_spec (dst := 140) cn
  mstep mulCells_spec (dst := 150) (by cell_read) (by cell_read)
  mstep wordOpCells_spec (dst := 150) (by cell_read) (by cell_read) c31_eval_add
  mstep wordOpCells_spec (dst := 141) (by cell_read) (by cell_read) c31_eval_add
  mstep wordOpCells_spec (dst := 142) (by cell_read) (by cell_read) c31_eval_add
  refine MemSpec.mono (moveWordsDown_spec (C := 140) (src := lay31OrdSlot n k)
    (dst := regionBase n .piece + n) (len := n)
    (v := fun j ↦ BitVec.ofNat _ (if h : j < n then (ord.symm ⟨j, h⟩ : ℕ) else 0))
    (by omega) (by omega) slotLt (by cell_read) (by rw [eS]; cell_read) (by cell_read) ?_) ?_
  · intro j hj
    have := words ⟨j, hj⟩
    simp only [hj, ↓reduceDIte]
    cell_read
  · rintro c m' ⟨out, keeps, same, hc⟩
    refine ⟨fun r ↦ ?_, ?_, by omega⟩
    · have := out r r.isLt
      simpa using this
    · intro i hi hW
      have hi' : i < 140 ∨ (151 ≤ i ∧ (i < regionBase n .piece + n ∨
          regionBase n .piece + n + n ≤ i)) := by omega
      rcases hi' with h | ⟨h1, h2⟩
      · rw [same i hi (Nat.zero_le _) h]
        simp (disch := omega) only [cellUpdate_other]
      · rw [keeps i hi (by omega) h2]
        simp (disch := omega) only [cellUpdate_other]

@[expose] public def c31Ground : Stmt :=
  .seq (copyWordCell 178 160) (.seq (copyWordCell 235 161) piece74RestrictGround)

public theorem c31Ground_spec {ctx : Section74Context n} {L : StaticData74 n} {p : Fin L.count}
    {m : Mem (wordWidth 96 n)} (st : Static74 m ctx L) (hp : p ∈ largePieces74 ctx L)
    (cp : Holds m 178 p) (cP : Holds m 235 (regionBase n .piece)) :
    MemSpec c31Ground m fun c m' ↦
      (∀ t : Fin n, Holds m' (regionBase n .piece + t)
        (if t ∈ pieceGround74 ctx L p then 1 else 0)) ∧
      Holds m' 161 (regionBase n .piece) ∧
      Holds m' 172 (pieceGround74 ctx L p).card ∧ Static74 m' ctx L ∧
      FrameOn (fun a ↦ a < 176 ∨ (regionBase n .piece ≤ a ∧ a < regionBase n .piece + n)) m m' ∧
      c ≤ 57 * n + 185 := by
  obtain ⟨f1, f2, -, -⟩ := c31_piece_facts n
  have hΔ := delta_le_of_large ctx L hp
  have bfs : regionBase n .bfsWork ≤ regionBase n .piece :=
    le_trans (Nat.le_add_right _ _) (regionBase_le (by decide))
  have vb : regionBase n .views ≤ regionBase n .piece :=
    le_trans (Nat.le_add_right _ _) (regionBase_le (by decide))
  simp only [Holds] at cp cP
  unfold c31Ground
  mstep copyWordCell_spec (dst := 160) cp
  mstep copyWordCell_spec (dst := 161) (by cell_read)
  have f₀ : FrameOn (fun a ↦ a < 176) m (cellUpdate (cellUpdate m 160
      (.word (BitVec.ofNat _ p))) 161 (.word (BitVec.ofNat _ (regionBase n .piece)))) := by
    vr_frame
  have st₀ := static_of_frame st f₀ fun i h ↦ Or.inl h
  refine MemSpec.mono (piece74RestrictGround_spec st₀ p (by omega) bfs (by omega) (by omega)
    (by unfold Holds; cell_read) (by unfold Holds; cell_read)) ?_
  rintro c m' ⟨outs, cnt, same, keeps, st', hc⟩
  refine ⟨outs, ?_, cnt, st', ?_, by omega⟩
  · unfold Holds
    rw [same 161 (by omega) (by omega) (by omega)]
    cell_read
  · intro i hi hW
    rw [keeps i hi (by omega) (by omega)]
    exact f₀ i hi (by omega)

@[expose] public def c31SetSrc : Stmt :=
  .seq (wordOpCells .add 162 235 193) (.seq (bumpCell 164 235 193 2)
    (.seq (bumpCell 165 235 193 10) (addConstCell 165 165 2)))

public theorem c31SetSrc_spec {m : Mem (wordWidth 96 n)} (cn : Holds m 193 n)
    (cP : Holds m 235 (regionBase n .piece)) :
    MemSpec c31SetSrc m fun c m' ↦
      Holds m' 162 (regionBase n .piece + n) ∧ Holds m' 164 (regionBase n .piece + 2 * n) ∧
      Holds m' 165 (regionBase n .piece + 10 * n + 2) ∧
      FrameOn (fun a ↦ a = 162 ∨ a = 164 ∨ a = 165) m m' ∧ c ≤ 50 := by
  have hb := word_big n
  simp only [Holds] at cn cP
  unfold c31SetSrc
  mstep wordOpCells_spec (dst := 162) cP cn c31_eval_add
  mstep bumpCell_spec (mult := 2) (dst := 164) (by cell_read) (by cell_read)
  mstep bumpCell_spec (mult := 10) (dst := 165) (by cell_read) (by cell_read)
  mlast addConstCell_spec (dst := 165) (k := 2) (by cell_read)
  refine ⟨by cell_read [Holds], by cell_read [Holds], by cell_read [Holds], by vr_frame, by omega⟩

@[expose] public def c31SetTgt : Stmt :=
  .seq (wordOpCells .add 163 235 193) (.seq (bumpCell 166 235 193 3)
    (.seq (addConstCell 166 166 1) (.seq (bumpCell 167 235 193 4) (addConstCell 167 167 2))))

public theorem c31SetTgt_spec {m : Mem (wordWidth 96 n)} (cn : Holds m 193 n)
    (cP : Holds m 235 (regionBase n .piece)) :
    MemSpec c31SetTgt m fun c m' ↦
      Holds m' 163 (regionBase n .piece + n) ∧ Holds m' 166 (regionBase n .piece + 3 * n + 1) ∧
      Holds m' 167 (regionBase n .piece + 4 * n + 2) ∧
      FrameOn (fun a ↦ a = 163 ∨ a = 166 ∨ a = 167) m m' ∧ c ≤ 50 := by
  have hb := word_big n
  simp only [Holds] at cn cP
  unfold c31SetTgt
  mstep wordOpCells_spec (dst := 163) cP cn c31_eval_add
  mstep bumpCell_spec (mult := 3) (dst := 166) (by cell_read) (by cell_read)
  mstep addConstCell_spec (dst := 166) (k := 1) (by cell_read)
  mstep bumpCell_spec (mult := 4) (dst := 167) (by cell_read) (by cell_read)
  mlast addConstCell_spec (dst := 167) (k := 2) (by cell_read)
  refine ⟨by cell_read [Holds], by cell_read [Holds], by cell_read [Holds], by vr_frame, by omega⟩

public theorem c31_ordSlot_facts {k : ℕ} (hk : k ≤ 72) :
    regionBase n .piece + seg n ≤ lay31OrdSlot n k ∧
      lay31OrdSlot n k + n < 2 ^ wordWidth 96 n := by
  have q := quadratic_le_seg n
  have e : regionBase n .piece = 11 * seg n := by simp [regionBase, segBase, Region74.index]
  have e3 : lay31Ord n = 29 * seg n := rfl
  unfold lay31OrdSlot
  rw [e3, e]
  refine ⟨by nlinarith, ?_⟩
  have : k * (2 * n) + n ≤ 145 * n := by nlinarith
  have := segBase_lt (n := n) (r := 29) (a := k * (2 * n) + n) (by norm_num) (by nlinarith)
  unfold segBase at this
  omega

@[expose] public def c31Prep : Stmt :=
  .seq c31Ground (.seq (c31CopyOrd 185) (.seq c31SetSrc (.seq (piece74RestrictRanks 162 164 165)
    (.seq (c31CopyOrd 186) (.seq c31SetTgt (.seq (piece74RestrictRanks 163 166 167)
    (copyWordCell 172 175)))))))

@[expose] public def c31PrepW (n a : ℕ) : Prop :=
  a < 176 ∨ (regionBase n .piece ≤ a ∧ a < regionBase n .piece + 11 * n + 2)

public theorem c31Prep_spec {ctx : Section74Context n} {L : StaticData74 n} {p : Fin L.count}
    {m : Mem (wordWidth 96 n)} {k₁ k₂ : ℕ} {so ta : Fin n ≃ Fin n}
    (st : Static74 m ctx L) (hp : p ∈ largePieces74 ctx L) (cp : Holds m 178 p)
    (dir : Dir31Extra m n) (hk₁ : k₁ ≤ 72) (hk₂ : k₂ ≤ 72) (c185 : Holds m 185 k₁)
    (c186 : Holds m 186 k₂) (w₁ : ∀ r : Fin n, Holds m (lay31OrdSlot n k₁ + r) (so.symm r))
    (w₂ : ∀ r : Fin n, Holds m (lay31OrdSlot n k₂ + r) (ta.symm r)) :
    MemSpec c31Prep m fun c m' ↦
      PieceScratch74 ctx L p ta m' ∧
      PositionWords (regionBase n .piece + 2 * n)
        ((restrictOrder so (pieceGround74 ctx L p)).map Fin.val) m' ∧
      PositionWords (regionBase n .piece + 3 * n + 1)
        ((restrictOrder ta (pieceGround74 ctx L p)).map Fin.val) m' ∧
      Holds m' 175 (pieceGround74 ctx L p).card ∧ Static74 m' ctx L ∧
      FrameOn (c31PrepW n) m m' ∧ c ≤ 300 * n + 450 := by
  obtain ⟨f1, f2, f3, f4⟩ := c31_piece_facts n
  obtain ⟨s1a, s1b⟩ := c31_ordSlot_facts (n := n) hk₁
  obtain ⟨s2a, s2b⟩ := c31_ordSlot_facts (n := n) hk₂
  have q := quadratic_le_seg n
  have nS : 12 * n + 4 ≤ seg n := by nlinarith
  have cardG : (pieceGround74 ctx L p).card ≤ n := by
    simpa using Finset.card_le_univ (pieceGround74 ctx L p)
  have lenS : ((restrictOrder so (pieceGround74 ctx L p)).map Fin.val).length ≤ n := by
    simp [restrictOrder_length, cardG]
  have lenT : ((restrictOrder ta (pieceGround74 ctx L p)).map Fin.val).length ≤ n := by
    simp [restrictOrder_length, cardG]
  obtain ⟨dN0, -, -, -, dB⟩ := st.dirs.dir
  have dN : Holds m 193 n := dN0
  have cP : Holds m 235 (regionBase n .piece) := dB .piece
  have cO : Holds m 215 (lay31Ord n) := dir.2.2.2.2.1
  have vb : regionBase n .views ≤ regionBase n .piece :=
    le_trans (Nat.le_add_right _ _) (regionBase_le (by decide))
  have wfit : ∀ r : Fin n, lay31OrdSlot n k₁ + (r : ℕ) < 2 ^ wordWidth 96 n ∧
      lay31OrdSlot n k₂ + (r : ℕ) < 2 ^ wordWidth 96 n := fun r ↦ by
    have := r.isLt; omega
  unfold c31Prep

  refine MemSpec.bind (c31Ground_spec st hp cp cP) ?_
  rintro c₁ m₁ ⟨mem₁, c161, c172, st₁, F₁, hc₁⟩
  have t1 : ∀ {a v : ℕ}, Holds m a v → 176 ≤ a → (a < regionBase n .piece ∨ regionBase n .piece + n ≤ a) →
      a < 2 ^ wordWidth 96 n → Holds m₁ a v := fun h a1 a2 fa ↦
    holds_frame F₁ h fa (by omega)

  refine MemSpec.bind (c31CopyOrd_spec (sel := 185) (k := k₁) (ord := so) ⟨by norm_num, by norm_num⟩
    hk₁ (t1 dN (by norm_num) (by omega) (by omega)) (t1 cP (by norm_num) (by omega) (by omega))
    (t1 cO (by norm_num) (by omega) (by omega)) (t1 c185 (by norm_num) (by omega) (by omega))
    (fun r ↦ t1 (w₁ r) (by omega) (by omega) (wfit r).1)) ?_
  rintro c₂ m₂ ⟨ord₂, F₂, hc₂⟩
  have t2 : ∀ {a v : ℕ}, Holds m₁ a v → (a < 140 ∨ 151 ≤ a) → (a < regionBase n .piece + n ∨ regionBase n .piece + n + n ≤ a) →
      a < 2 ^ wordWidth 96 n → Holds m₂ a v := fun h a1 a2 fa ↦
    holds_frame F₂ h fa (by omega)

  refine MemSpec.bind (c31SetSrc_spec (t2 (t1 dN (by norm_num) (by omega) (by omega))
    (by norm_num) (by omega) (by omega))
    (t2 (t1 cP (by norm_num) (by omega) (by omega)) (by norm_num) (by omega) (by omega))) ?_
  rintro c₃ m₃ ⟨c162, c164, c165, F₃, hc₃⟩
  have t3 : ∀ {a v : ℕ}, Holds m₂ a v → a ≠ 162 → a ≠ 164 → a ≠ 165 →
      a < 2 ^ wordWidth 96 n → Holds m₃ a v := fun h a1 a2 a3 fa ↦
    holds_frame F₃ h fa (by omega)
  have mem₃ : ∀ t : Fin n, Holds m₃ (regionBase n .piece + t) (if t ∈ pieceGround74 ctx L p then 1 else 0) :=
    fun t ↦ by
      have := t.isLt
      exact t3 (t2 (mem₁ t) (by omega) (by omega) (by omega)) (by omega) (by omega) (by omega)
        (by omega)

  refine MemSpec.bind (piece74RestrictRanks_spec (ordSlot := 162) (outSlot := 164) (rankSlot := 165)
    so (pieceGround74 ctx L p) (by norm_num) (by norm_num) (by norm_num) (by omega) (by omega)
    (by omega) (by omega) (by omega) (by omega)
    (t3 (t2 (t1 dN (by norm_num) (by omega) (by omega)) (by norm_num) (by omega) (by omega))
      (by decide) (by decide) (by decide) (by omega) : Holds m₃ 193 n)
    c162 c164 (t3 (t2 c161 (by norm_num) (by omega) (by omega)) (by omega) (by omega) (by omega)
      (by omega)) c165
    (posWords_orderWords fun r ↦ t3 (ord₂ r) (by omega) (by omega) (by omega)
      (by have := r.isLt; omega)) mem₃) ?_
  rintro c₄ m₄ ⟨lam₄, -, same₄, keeps₄, hc₄⟩
  have F₄ : FrameOn (fun a ↦ a < 160 ∨ (regionBase n .piece + 2 * n ≤ a ∧ a < regionBase n .piece + 11 * n + 2)) m₃ m₄ := by
    intro i hi hW
    by_cases h : i < 176
    · exact same₄ i hi (by omega) h
    · exact keeps₄ i hi (by omega) (by omega)
  have t4 : ∀ {a v : ℕ}, Holds m₃ a v → 160 ≤ a → (a < regionBase n .piece + 2 * n ∨ regionBase n .piece + 11 * n + 2 ≤ a) →
      a < 2 ^ wordWidth 96 n → Holds m₄ a v := fun h a1 a2 fa ↦
    holds_frame F₄ h fa (by omega)
  have t123 : ∀ {a v : ℕ}, Holds m a v → 176 ≤ a → a ≠ 185 → (a < regionBase n .piece ∨ regionBase n .piece + 11 * n + 2 ≤ a) →
      a < 2 ^ wordWidth 96 n → Holds m₄ a v := fun h a1 a2 a3 fa ↦
    t4 (t3 (t2 (t1 h a1 (by omega) fa) (by omega) (by omega) fa) (by omega) (by omega) (by omega)
      fa) (by omega) (by omega) fa

  refine MemSpec.bind (c31CopyOrd_spec (sel := 186) (k := k₂) (ord := ta) ⟨by norm_num, by norm_num⟩
    hk₂ (t123 dN (by norm_num) (by norm_num) (by omega) (by omega))
    (t123 cP (by norm_num) (by norm_num) (by omega) (by omega))
    (t123 cO (by norm_num) (by norm_num) (by omega) (by omega))
    (t123 c186 (by norm_num) (by norm_num) (by omega) (by omega))
    (fun r ↦ t123 (w₂ r) (by omega) (by omega) (by omega) (wfit r).2)) ?_
  rintro c₅ m₅ ⟨ord₅, F₅, hc₅⟩
  have t5 : ∀ {a v : ℕ}, Holds m₄ a v → (a < 140 ∨ 151 ≤ a) → (a < regionBase n .piece + n ∨ regionBase n .piece + n + n ≤ a) →
      a < 2 ^ wordWidth 96 n → Holds m₅ a v := fun h a1 a2 fa ↦
    holds_frame F₅ h fa (by omega)

  refine MemSpec.bind (c31SetTgt_spec (t5 (t123 dN (by norm_num) (by norm_num) (by omega)
    (by omega)) (by norm_num) (by omega) (by omega))
    (t5 (t123 cP (by norm_num) (by norm_num) (by omega) (by omega)) (by norm_num) (by omega)
      (by omega))) ?_
  rintro c₆ m₆ ⟨c163, c166, c167, F₆, hc₆⟩
  have t6 : ∀ {a v : ℕ}, Holds m₅ a v → a ≠ 163 → a ≠ 166 → a ≠ 167 →
      a < 2 ^ wordWidth 96 n → Holds m₆ a v := fun h a1 a2 a3 fa ↦
    holds_frame F₆ h fa (by omega)
  have t456 : ∀ {a v : ℕ}, Holds m₃ a v → 160 ≤ a → a ≠ 163 → a ≠ 166 → a ≠ 167 →
      (a < regionBase n .piece + n ∨ regionBase n .piece + 11 * n + 2 ≤ a) → a < 2 ^ wordWidth 96 n → Holds m₆ a v :=
    fun h a1 a2 a3 a4 a5 fa ↦
      t6 (t5 (t4 h a1 (by omega) fa) (by omega) (by omega) fa) a2 a3 a4 fa
  have mem₆ : ∀ t : Fin n, Holds m₆ (regionBase n .piece + t) (if t ∈ pieceGround74 ctx L p then 1 else 0) :=
    fun t ↦ by
      have := t.isLt
      exact t6 (t5 (holds_frame F₄ (mem₃ t) (by omega) (by omega)) (by omega) (by omega)
        (by omega)) (by omega) (by omega) (by omega) (by omega)

  refine MemSpec.bind (piece74RestrictRanks_spec (ordSlot := 163) (outSlot := 166) (rankSlot := 167)
    ta (pieceGround74 ctx L p) (by norm_num) (by norm_num) (by norm_num) (by omega) (by omega)
    (by omega) (by omega) (by omega) (by omega)
    (t456 (t3 (t2 (t1 dN (by norm_num) (by omega) (by omega)) (by norm_num) (by omega) (by omega))
      (by decide) (by decide) (by decide) (by omega) : Holds m₃ 193 n) (by norm_num) (by decide)
      (by decide) (by decide) (by omega) (by omega) : Holds m₆ 193 n)
    c163 c166 (t456 (t3 (t2 c161 (by norm_num) (by omega) (by omega)) (by omega) (by omega)
      (by omega) (by omega)) (by omega) (by omega) (by omega) (by omega) (by omega) (by omega))
    c167 (posWords_orderWords fun r ↦ t6 (ord₅ r) (by omega) (by omega) (by omega)
      (by have := r.isLt; omega)) mem₆) ?_
  rintro c₇ m₇ ⟨mu₇, rk₇, same₇, keeps₇, hc₇⟩
  have F₇ : FrameOn (fun a ↦ a < 160 ∨ (regionBase n .piece + 3 * n + 1 ≤ a ∧ a < regionBase n .piece + 5 * n + 2)) m₆ m₇ := by
    intro i hi hW
    by_cases h : i < 176
    · exact same₇ i hi (by omega) h
    · exact keeps₇ i hi (by omega) (by omega)
  have c172₇ : Holds m₇ 172 (pieceGround74 ctx L p).card :=
    holds_frame F₇ (t456 (t3 (t2 c172 (by norm_num) (by omega) (by omega)) (by decide) (by decide)
      (by decide) (by omega)) (by norm_num) (by decide) (by decide) (by decide) (by omega)
      (by omega)) (by omega) (by omega)

  refine MemSpec.mono (copyWordCell_spec (dst := 175) c172₇) ?_
  rintro c m₈ ⟨hc₈, rfl⟩
  have F₈ : FrameOn (fun a ↦ a = 175) m₇ (cellUpdate m₇ 175
      (.word (BitVec.ofNat _ (pieceGround74 ctx L p).card))) := by vr_frame

  have F : FrameOn (c31PrepW n) m (cellUpdate m₇ 175
      (.word (BitVec.ofNat _ (pieceGround74 ctx L p).card))) := by
    unfold c31PrepW
    refine ((((((((F₁.mono ?_).trans (F₂.mono ?_)).trans (F₃.mono ?_)).trans (F₄.mono ?_)).trans
      (F₅.mono ?_)).trans (F₆.mono ?_)).trans (F₇.mono ?_)).trans (F₈.mono ?_)) <;>
      intro i hi <;> omega
  have G48 : FrameOn (fun a ↦ a < 176 ∨ (regionBase n .piece + n ≤ a ∧ a < regionBase n .piece + 2 * n) ∨
      (regionBase n .piece + 3 * n + 1 ≤ a ∧ a < regionBase n .piece + 5 * n + 2)) m₄
      (cellUpdate m₇ 175 (.word (BitVec.ofNat _ (pieceGround74 ctx L p).card))) := by
    refine (((F₅.mono ?_).trans (F₆.mono ?_)).trans (F₇.mono ?_)).trans (F₈.mono ?_) <;>
      intro i hi <;> omega
  have fx : ∀ x : Fin n, regionBase n .piece + 5 * n + 2 + (x : ℕ) < 2 ^ wordWidth 96 n :=
    fun x ↦ by have := x.isLt; omega
  refine ⟨⟨fun t ↦ ?_, fun x ↦ ?_⟩, posWords_frame G48 lam₄ (by simp only [List.length_map, restrictOrder_length]; omega)
    (fun i h1 h2 ↦ by simp only [List.length_map, restrictOrder_length] at h2; omega),
    posWords_frame F₈ mu₇ (by simp only [List.length_map, restrictOrder_length]; omega)
    (fun i h1 h2 ↦ by simp only [List.length_map, restrictOrder_length] at h2; omega), by cell_read [Holds],
    static_of_frame st F (fun i h ↦ by unfold c31PrepW at h; omega), F, by omega⟩
  · have := t.isLt
    show Holds _ (regionBase n .piece + (t : ℕ)) _
    exact holds_frame F₈ (holds_frame F₇ (mem₆ t) (by omega) (by omega)) (by omega) (by omega)
  · have := x.isLt
    show Holds _ (regionBase n .piece + 4 * n + 2 + (x : ℕ)) _
    exact holds_frame F₈ (rk₇ x) (by omega) (by omega)

end Prep

section Compose

variable {n : ℕ}

@[expose] public def c31Cs (L : StaticData74 n) {σ : ℕ} (leg : RoundLeg σ) (p : Fin L.count) :
    List (Fin n) :=
  (List.ofFn fun i : Fin n ↦ L.member i).filter fun v ↦ decide (v ∈ legCenters31 L leg p)

public theorem c31Cs_nodup (L : StaticData74 n) {σ : ℕ} (leg : RoundLeg σ) (p : Fin L.count) :
    (c31Cs L leg p).Nodup :=
  (List.nodup_ofFn.mpr L.member.injective).filter _

public theorem mem_c31Cs (L : StaticData74 n) {σ : ℕ} (leg : RoundLeg σ) (p : Fin L.count)
    (v : Fin n) : v ∈ c31Cs L leg p ↔ v ∈ legCenters31 L leg p := by
  unfold c31Cs
  rw [List.mem_filter, List.mem_ofFn]
  simp only [decide_eq_true_eq, and_iff_right_iff_imp]
  intro _
  exact ⟨L.member.symm v, by simp⟩

@[expose] public def c31Out (cs : List (Fin n)) (row : ℕ → List (ℕ × ℕ)) (v : Fin n) :
    List (ℕ × ℕ) :=
  if v ∈ cs then row (cs.idxOf v) else []

@[expose] public def c31SelW (n a : ℕ) : Prop :=
  a < 128 ∨ (cstackBase ≤ a ∧ a < cstackBase + 213) ∨
    (regionBase n .leg ≤ a ∧ a < regionBase n .leg + n) ∨
    (repIdBase31 n 73 ≤ a ∧ a < segBase n 32)

public theorem c31_src_leg (n j : ℕ) {src : Region74} {dst : Fin 10} (h : ConvSource74 j src dst) :
    regionBase n src + seg n ≤ regionBase n .leg ∨ regionBase n .leg + seg n ≤ regionBase n src := by
  obtain ⟨-, -, hplace⟩ := convSource_place n j h
  have pl : regionBase n .piece + seg n ≤ regionBase n .leg := regionBase_le (by decide)
  have s0 : regionBase n .leg + seg n ≤ slotBase74 n 0 := regionBase_le (by decide)
  rcases hplace with h1 | ⟨h1, -⟩
  · left; omega
  · right; omega

@[expose] public def C31SelSpec (sel : Stmt) (cS : ℕ) : Prop :=
  ∀ {n : ℕ} (ctx : Section74Context n) (L : StaticData74 n)
    (raw : Fin (ctx.rounds * ((2 * ctx.σ + 1) * n)) → Bool) (j : Fin ctx.rounds)
    (leg : RoundLeg ctx.σ) (p : Fin L.count) (src : Region74) (Ssrc : ℕ)
    (rowIn : Fin n → List (ℕ × ℕ)) (m : Mem (wordWidth 96 n)),
    0 < n → leg.source ctx ≠ none → p ∈ largePieces74 ctx L → Static74 m ctx L → Dir31Extra m n →
    RepReady31 ctx raw j m → regionBase n .views + seg n ≤ regionBase n src →
    regionBase n src + seg n ≤ segBase n 27 →
    (regionBase n src + seg n ≤ regionBase n .leg ∨ regionBase n .leg + seg n ≤ regionBase n src) →
    regionBase n src ≤ Ssrc →
    Ssrc + rowListCells (L.pieceRows74 p rowIn) ≤ regionBase n src + seg n →
    RowList74 m Ssrc (L.pieceRows74 p rowIn) →
    Holds m ctl74Piece p → Holds m ctl31ConvSrcRow Ssrc →
    Holds m ctl31ConvFamily (famIdx31 ctx.σ leg.family) →
    Holds m ctl31ConvCenter (classCode74 (legClass31 leg)) →
    Holds m convRCell74 (pieceGround74 ctx L p).card →
    MemSpec sel m fun k m' ↦ ∃ ptr : ℕ → ℕ,
      Holds m' 31 (regionBase n .leg) ∧
      (∀ t (ht : t < (c31Cs L leg p).length),
        Holds m' (regionBase n .leg + t) ((c31Cs L leg p)[t] : ℕ)) ∧
      (∀ t (ht : t < (c31Cs L leg p).length),
        Holds m' (cwSD n (repQ31 ctx raw j leg.family) (c31Cs L leg p).length + 2 * t) (ptr t) ∧
        Holds m' (cwSD n (repQ31 ctx raw j leg.family) (c31Cs L leg p).length + 2 * t + 1)
          (rowIn (c31Cs L leg p)[t]).length ∧
        RunPairWords m' (ptr t) (rowIn (c31Cs L leg p)[t]) ∧ 256 + 213 ≤ ptr t ∧
        ptr t + 3 * (rowIn (c31Cs L leg p)[t]).length ≤ cwTb n) ∧
      Holds m' 256 (c31Cs L leg p).length ∧
      Holds m' (256 + 8) (pieceGround74 ctx L p).card ∧
      Holds m' (256 + 9) (regionBase n .piece + 3 * n + 1) ∧
      Holds m' (256 + 14) (pieceGround74 ctx L p).card ∧
      Holds m' (256 + 15) (regionBase n .piece + 2 * n) ∧
      Holds m' (256 + 20) (repQ31 ctx raw j leg.family) ∧
      FrameOn (c31SelW n) m m' ∧ k ≤ cS * (n + 1)

@[expose] public def c31ScW (n : ℕ) (dst : Fin 10) (a : ℕ) : Prop :=
  a < 128 ∨ (slotBase74 n dst ≤ a ∧ a < slotBase74 n dst + seg n)

@[expose] public def C31ScatterSpec (sc : Stmt) (cC : ℕ) : Prop :=
  ∀ {n : ℕ} (ctx : Section74Context n) (L : StaticData74 n) (leg : RoundLeg ctx.σ)
    (p : Fin L.count) (dst : Fin 10) (row : ℕ → List (ℕ × ℕ)) (m : Mem (wordWidth 96 n)),
    0 < n → p ∈ largePieces74 ctx L → Static74 m ctx L → 0 < dst.val →
    Holds m ctl74Piece p → Holds m ctl31ConvDstSlot (slotBase74 n dst) →
    Holds m ctl31ConvCenter (classCode74 (legClass31 leg)) →
    RowList74 m (slotBase74 n dst) (glRows row (c31Cs L leg p).length) →
    rowListCells (glRows row (c31Cs L leg p).length) + n + 1 ≤ seg n →
    MemSpec sc m fun k m' ↦
      RowList74 m' (slotBase74 n dst) (L.pieceRows74 p (c31Out (c31Cs L leg p) row)) ∧
      FrameOn (c31ScW n dst) m m' ∧
      k ≤ cC * (n + 1 + glTot row (c31Cs L leg p).length)

@[expose] public def conv31Full (sel sc : Stmt) : Stmt :=
  .seq c31Prep (.seq sel (.seq conv31Program sc))

public theorem c31_static_frame {ctx : Section74Context n} {L : StaticData74 n}
    {m m' : Mem (wordWidth 96 n)} {W : ℕ → Prop} (st : Static74 m ctx L) (f : FrameOn W m m')
    (hW : ∀ i, W i → i < 176 ∨ (256 ≤ i ∧ i < regionBase n .input) ∨
      regionBase n .bfsWork ≤ i) : Static74 m' ctx L := by
  have hI : regionBase n .input + seg n ≤ regionBase n .table := regionBase_le (by decide)
  have hT : regionBase n .table + seg n ≤ regionBase n .staticData := regionBase_le (by decide)
  have hS : regionBase n .staticData + seg n ≤ regionBase n .bfsWork := regionBase_le (by decide)
  have hIn : 256 ≤ regionBase n .input := by
    have := low_le_seg n
    have e : regionBase n .input = 1 * seg n := by simp [regionBase, segBase, Region74.index]
    omega
  refine st.of_frameOn (regionBase_lt n _).le f (fun i h1 h2 _ hw ↦ ?_) (fun i h1 h2 hw ↦ ?_)
    (fun i h1 h2 hw ↦ ?_)
  · unfold low74Dir at h1; unfold cstackBase at h2
    rcases hW i hw with h | h | h <;> omega
  · rcases hW i hw with h | h | h <;> omega
  · rcases hW i hw with h | h | h <;> omega

public theorem c31_ltgt_le (L : CvLay) (D : CvData) (hN : L.N' ≤ n) :
    cvLtgt L D ≤ L.M * n := by
  unfold cvLtgt
  calc ∑ s ∈ range L.M, (starts (exactPos D.mu L.N' (D.F s))).card
      ≤ ∑ s ∈ range L.M, n := sum_le_sum fun s _ ↦ by
        have h1 : (starts (exactPos D.mu L.N' (D.F s))).card ≤ (exactPos D.mu L.N' (D.F s)).card :=
          card_le_card fun x hx ↦ (mem_starts.mp hx).1
        have h2 : (exactPos D.mu L.N' (D.F s)).card ≤ L.N' := by
          have := card_le_card (posSet_subset D.mu L.N' (· ∈ D.F s))
          simpa [exactPos] using this
        omega
    _ = L.M * n := by simp

public theorem c31_lay (n : ℕ) (dst : Fin 10) :
    regionBase n .piece = 11 * seg n ∧ regionBase n .leg = 12 * seg n ∧
    13 * seg n ≤ slotBase74 n dst ∧ slotBase74 n dst + seg n ≤ 23 * seg n ∧
    legEnd74 n = 12 * seg n + 31 * n + 29 ∧ repIdBase31 n 73 = 31 * seg n + 73 * (2 * n + 1) ∧
    cwTb n = 31 * seg n + 73 * (2 * n + 1) ∧ lay31Pos n = 32 * seg n ∧
    segBase n 32 = 32 * seg n ∧ segBase n 37 = 37 * seg n ∧ segBase n 27 = 27 * seg n ∧
    regionBase n .views = 8 * seg n ∧ regionBase n .bfsWork = 4 * seg n ∧
    regionBase n .input = 1 * seg n ∧ 37 * seg n < 2 ^ wordWidth 96 n ∧
    n * n + 9 * (n * (n + 2)) + 300 * n + 1000 ≤ seg n := by
  have q := quadratic_le_seg n
  have hd := dst.isLt
  have e : slotBase74 n dst = (13 + dst.val) * seg n := by
    simp [slotBase74, regionBase, segBase, Region74.index]
  have sp : 0 < seg n := by unfold seg; positivity
  have h37 := segBase_lt (n := n) (r := 37) (a := 0) (by norm_num) sp
  refine ⟨by simp [regionBase, segBase, Region74.index], by simp [regionBase, segBase,
    Region74.index], by rw [e]; nlinarith, by rw [e]; nlinarith, ?_, ?_, ?_, rfl, rfl, rfl, rfl,
    by simp [regionBase, segBase, Region74.index], by simp [regionBase, segBase, Region74.index],
    by simp [regionBase, segBase, Region74.index], ?_, by nlinarith⟩
  · simp [legEnd74, legDesc74, regionBase, segBase, Region74.index]; ring
  · simp [repIdBase31, lay31RepIdArr, lay31RepId, segBase]
  · simp [cwTb, segBase]
  · unfold segBase at h37
    omega

public theorem c31_cw31W_sub {f N M q LA MA : ℕ} {dst : Fin 10} {rows : List (List (ℕ × ℕ))}
    (hN : N ≤ n) (hM : M ≤ n) (hq : q ≤ n) (hrows : rowListCells rows ≤ seg n) (i : ℕ)
    (h : cw31W (cwLay n (seg n) (lg31 n) f N N M q LA MA) (slotBase74 n dst) rows i) :
    conv31Writes n dst i := by
  obtain ⟨-, -, s1, s2, -, r1, -, -, -, -, -, -, -, -, -, big⟩ := c31_lay n dst
  have h1 : q * M ≤ n * n := Nat.mul_le_mul hq hM
  have h2 : M * (N + 2) ≤ n * (n + 2) := Nat.mul_le_mul hM (by omega)
  unfold cw31W at h
  dsimp only [cwLay] at h
  unfold conv31Writes
  rw [r1]
  unfold segBase cstackBase
  omega

@[expose] public def c31Const (cS cC : ℕ) : ℕ := 91450 + cS + 2 * cC

set_option maxHeartbeats 1600000 in

public theorem conv31_spec_of {sel sc : Stmt} {cS cC : ℕ} (hsel : C31SelSpec sel cS)
    (hsc : C31ScatterSpec sc cC) : Conv31Spec (conv31Full sel sc) (c31Const cS cC) := by
  intro n ctx L raw u j leg s p src dst Ssrc rowIn m hsrc hp st dir ord rep clean hcs srcLo
    srcHi list canon lr c178 c185 c186 c187 c188 c189 c190 c191
  rcases Nat.eq_zero_or_pos n with hn0 | hn
  · subst hn0; exact (L.rep p).elim0
  have σ36 := st.sigma_eq
  obtain ⟨lP, lL, sl1, sl2, lE, lR, lTb, lPos, l32, l37, l27, lV, lB, lI, big, room⟩ :=
    c31_lay n dst
  have q512 := quadratic_le_seg n
  have cardG : (pieceGround74 ctx L p).card ≤ n := by
    simpa using Finset.card_le_univ (pieceGround74 ctx L p)
  have hM : (c31Cs L leg p).length ≤ n := by
    simpa using (c31Cs_nodup L leg p).length_le_card
  have hq : repQ31 ctx raw j leg.family ≤ n := by
    unfold repQ31; simpa using Finset.card_le_univ (univ.image (rep31 ctx raw j leg.family))
  have hf : famIdx31 ctx.σ leg.family < 73 := by have := famIdx31_lt leg; omega
  obtain ⟨hd0, hsv, hplace⟩ := convSource_place n j hcs
  have s0 : slotBase74 n 0 = 13 * seg n := by simp [slotBase74, regionBase, segBase, Region74.index]
  have srcTop : regionBase n src + seg n ≤ segBase n 27 := by
    have := src.index_lt
    unfold region74Count at this
    simp only [regionBase, segBase]
    nlinarith
  have bw : regionBase n .bfsWork ≤ regionBase n .piece := by omega
  have convW : ∀ i, conv31Writes n dst i → i < 176 ∨ (256 ≤ i ∧ i < regionBase n .input) ∨
      regionBase n .bfsWork ≤ i := by
    intro i h
    unfold conv31Writes at h
    rw [lR] at h
    unfold cstackBase segBase at h
    omega
  have selSub : ∀ i, c31SelW n i → conv31Writes n dst i := by
    intro i h
    unfold c31SelW at h
    unfold conv31Writes
    omega
  have prepSub : ∀ i, c31PrepW n i → conv31Writes n dst i := by
    intro i h
    unfold c31PrepW at h
    unfold conv31Writes
    omega
  have scSub : ∀ i, c31ScW n dst i → conv31Writes n dst i := by
    intro i h
    unfold c31ScW at h
    unfold conv31Writes
    omega
  obtain ⟨dN0, dC0, dS0, -, -⟩ := st.dirs.dir
  have dN : Holds m 193 n := dN0
  have dC : Holds m 194 (lg31 n) := dC0
  have dS : Holds m 195 (seg n) := dS0
  have hsrcSome : leg.source ctx ≠ none := by rw [hsrc]; simp
  have fit : ∀ a, a < 256 → a < 2 ^ wordWidth 96 n := fun a h ↦ by omega

  unfold conv31Full
  refine MemSpec.bind (c31Prep_spec (k₁ := ordSlot31 ctx.σ s) (k₂ := ordSlot31 ctx.σ (leg.target ctx))
    (so := c31So ctx raw u j s) (ta := c31So ctx raw u j (leg.target ctx)) st hp c178 dir
    (ordSlot31_le (by omega) s) (ordSlot31_le (by omega) _) c185 c186 (ord s).1 (ord _).1) ?_
  rintro k₁ m₁ ⟨ps₁, lam₁, mu₁, c175₁, st₁, F₁, hk₁⟩
  have t1 : ∀ {a v : ℕ}, Holds m a v → 176 ≤ a → a < 256 → Holds m₁ a v := fun h a1 a2 ↦
    holds_frame F₁ h (fit _ a2) (by unfold c31PrepW; omega)
  have dir₁ : Dir31Extra m₁ n :=
    dir.of_same (F₁.same fun i h1 h2 ↦ by unfold c31PrepW; omega) le_rfl le_rfl (by omega)
  have rep₁ : RepReady31 ctx raw j m₁ :=
    RepReady31.of_frame (by omega) rep F₁ fun a h1 h2 ↦ by unfold c31PrepW segBase at *; omega
  have list₁ : RowList74 m₁ Ssrc (L.pieceRows74 p rowIn) :=
    rowList_frame F₁ list fun i h1 h2 ↦ by
      unfold c31PrepW
      rcases hplace with h | ⟨h, -⟩ <;> omega

  refine MemSpec.bind (hsel ctx L raw j leg p src Ssrc rowIn m₁ hn hsrcSome hp st₁ dir₁ rep₁ hsv srcTop
    (c31_src_leg n j hcs)
    srcLo srcHi list₁ (t1 c178 (by decide) (by decide)) (t1 c187 (by decide) (by decide))
    (t1 c189 (by decide) (by decide)) (t1 c190 (by decide) (by decide)) c175₁) ?_
  rintro k₂ m₂ ⟨ptr, c31₂, cen₂, dirs₂, p256, p264, p265, p270, p271, p276, F₂, hk₂⟩
  have t2 : ∀ {a v : ℕ}, Holds m₁ a v → 128 ≤ a → a < 256 → Holds m₂ a v := fun h a1 a2 ↦
    holds_frame F₂ h (fit _ a2) (by unfold c31SelW cstackBase; omega)
  have dir₂ : Dir31Extra m₂ n :=
    dir₁.of_same (F₂.same fun i h1 h2 ↦ by unfold c31SelW cstackBase; omega) le_rfl le_rfl
      (by omega)
  have rep₂ : RepReady31 ctx raw j m₂ :=
    RepReady31.of_frame (by omega) rep₁ F₂ fun a h1 h2 ↦ by unfold c31SelW segBase cstackBase at *; omega
  have rw₂ := rep₂ leg hsrcSome
  have st₂ : Static74 m₂ ctx L := c31_static_frame st₁ F₂ fun i h ↦ convW i (selSub i h)
  have clean₂ : CleanWords (lay31Pos n) n n m₂ :=
    cw_clean_frame (cw_clean_frame clean F₁ (fun i h1 h2 ↦ by unfold c31PrepW; omega)
      (by omega)) F₂ (fun i h1 h2 ↦ by unfold c31SelW cstackBase; omega) (by omega)
  have csub : ∀ v ∈ c31Cs L leg p, v ∈ L.piece p := fun v hv ↦ by
    have hv' := (mem_c31Cs L leg p v).mp hv
    unfold legCenters31 at hv'
    cases h : legClass31 leg <;> rw [h] at hv' <;>
      simp only [CenterClass.select, Finset.mem_sdiff, Finset.mem_inter] at hv' <;>
      first | exact hv' | exact hv'.1
  have S := c31_sem (so := c31So ctx raw u j s) (ta := c31So ctx raw u j (leg.target ctx))
    (G := pieceGround74 ctx L p) (rid := repId31 ctx raw j leg.family)
    (repList31_length ctx raw j leg.family) (bitRow := c31Bits ctx j leg.family)
    (cs := c31Cs L leg p) (rowIn := rowIn) (ptr := ptr)
    (X := fun v ↦ clipRow74 ctx L j p leg.family v) (famIdx31 ctx.σ leg.family)
    (regionBase n .piece + 2 * n) (regionBase n .piece + 3 * n + 1)
    (fun x ↦ repId31_lt ctx raw j leg.family x) (fun v ↦ c31_hX ctx L j p leg.family v)
    (fun v hv ↦ (canon v (csub v hv)).1) (fun v hv ↦ (canon v (csub v hv)).2)
    (fun v hv ↦ lr v ((mem_c31Cs L leg p v).mp hv))
  have bitE : ∀ b : Bool, b.toNat = if b then 1 else 0 := by intro b; cases b <;> rfl
  have ltgt : cvLtgt (cwLay n (seg n) (lg31 n) (famIdx31 ctx.σ leg.family)
      (pieceGround74 ctx L p).card (pieceGround74 ctx L p).card (c31Cs L leg p).length
      (repQ31 ctx raw j leg.family) (regionBase n .piece + 2 * n) (regionBase n .piece + 3 * n + 1))
      (c31CallData ctx L raw u j leg s p (c31Cs L leg p) rowIn ptr) ≤
      (c31Cs L leg p).length * n := c31_ltgt_le _ _ cardG
  have Mn : (c31Cs L leg p).length * n ≤ n * n := Nat.mul_le_mul_right _ hM
  have nn : n * n ≤ n * (n + 2) := Nat.mul_le_mul_left _ (by omega)
  have lamW : ∀ {B : ℕ} {o : Fin n ≃ Fin n},
      PositionWords B ((restrictOrder o (pieceGround74 ctx L p)).map Fin.val) m₁ →
      regionBase n .piece ≤ B → B + n ≤ regionBase n .piece + seg n →
      ∀ i, i < (pieceGround74 ctx L p).card →
        Holds m₂ (B + i) (c31Pos o (pieceGround74 ctx L p) i) := by
    intro B o h hB1 hB2 i hi
    have hi' : i < (restrictOrder o (pieceGround74 ctx L p)).length := by
      rw [restrictOrder_length]; exact hi
    rw [c31Pos_eq o _ hi']
    have := h i (by simpa using hi')
    simp only [List.getElem_map] at this
    exact holds_frame F₂ this (by omega) (by unfold c31SelW cstackBase segBase repIdBase31 lay31RepIdArr lay31RepId at *; omega)

  refine MemSpec.bind (conv31Program_lay31_spec (n := n) (f := famIdx31 ctx.σ leg.family)
    (N := (pieceGround74 ctx L p).card) (N' := (pieceGround74 ctx L p).card)
    (M := (c31Cs L leg p).length) (q := repQ31 ctx raw j leg.family)
    (LA := regionBase n .piece + 2 * n) (MA := regionBase n .piece + 3 * n + 1)
    (CA := regionBase n .leg) (Dst := slotBase74 n dst)
    (D := c31CallData ctx L raw u j leg s p (c31Cs L leg p) rowIn ptr)
    (bit := c31Bit (repList31 ctx raw j leg.family) (repList31_length ctx raw j leg.family)
      (c31Bits ctx j leg.family)) (cen := c31Cen (c31Cs L leg p))
    hn cardG le_rfl hM hq hf (by omega) (by omega) (by unfold segBase; omega) S rfl dir₂
    p256 p264 p265 p270 p271 p276 c31₂ (t2 (t1 c188 (by decide) (by decide)) (by decide) (by decide))
    (t2 (t1 c189 (by decide) (by decide)) (by decide) (by decide))
    (t2 (t1 dN (by decide) (by decide)) (by decide) (by decide))
    (t2 (t1 dC (by decide) (by decide)) (by decide) (by decide))
    (t2 (t1 dS (by decide) (by decide)) (by decide) (by decide))
    (lamW lam₁ (by omega) (by omega)) (lamW mu₁ (by omega) (by omega))
    (fun v hv ↦ by
      show Holds m₂ _ (c31Rid (repId31 ctx raw j leg.family) v)
      simp only [c31Rid, hv, ↓reduceDIte]
      exact rw₂.1 ⟨v, hv⟩)
    (fun t ht ↦ by
      obtain ⟨h1, h2, -⟩ := dirs₂ t ht
      refine ⟨h1, ?_⟩
      show Holds m₂ _ (c31Runs (c31Cs L leg p) rowIn t).length
      simp only [c31Runs, ht, ↓reduceDIte]
      exact h2)
    (fun t ht ↦ by
      obtain ⟨-, -, h3, -⟩ := dirs₂ t ht
      show RunPairWords m₂ (ptr t) (c31Runs (c31Cs L leg p) rowIn t)
      simp only [c31Runs, ht, ↓reduceDIte]
      exact h3)
    (fun t ht ↦ by
      obtain ⟨-, -, -, h4, h5⟩ := dirs₂ t ht
      show 256 + 213 ≤ ptr t ∧ ptr t + 3 * (c31Runs (c31Cs L leg p) rowIn t).length ≤ cwTb n
      simp only [c31Runs, ht, ↓reduceDIte]
      exact ⟨h4, h5⟩)
    clean₂
    (fun a c ↦ by
      have := rw₂.2.2.2 a c
      rw [← bitE] at this
      exact this)
    (fun t ht ↦ by rw [c31Cen_eq _ ht]; exact cen₂ t ht)
    (fun t ht ↦ by rw [c31Cen_eq _ ht]; exact Fin.isLt _)
    ⟨by omega, by omega⟩ ⟨by omega, by omega⟩) ?_
  rintro k₃ m₃ ⟨rl₃, rows₃, clean₃, F₃, hk₃⟩
  have hgl : glTot (cwRow (c31CallData ctx L raw u j leg s p (c31Cs L leg p) rowIn ptr)
      (pieceGround74 ctx L p).card) (c31Cs L leg p).length =
      cvLtgt (cwLay n (seg n) (lg31 n) (famIdx31 ctx.σ leg.family)
        (pieceGround74 ctx L p).card (pieceGround74 ctx L p).card (c31Cs L leg p).length
        (repQ31 ctx raw j leg.family) (regionBase n .piece + 2 * n)
        (regionBase n .piece + 3 * n + 1))
        (c31CallData ctx L raw u j leg s p (c31Cs L leg p) rowIn ptr) :=
    cw_glTot_eq (cwLay n (seg n) (lg31 n) (famIdx31 ctx.σ leg.family)
      (pieceGround74 ctx L p).card (pieceGround74 ctx L p).card (c31Cs L leg p).length
      (repQ31 ctx raw j leg.family) (regionBase n .piece + 2 * n)
      (regionBase n .piece + 3 * n + 1)) _
  have cellsD : rowListCells (glRows (cwRow (c31CallData ctx L raw u j leg s p (c31Cs L leg p)
      rowIn ptr) (pieceGround74 ctx L p).card) (c31Cs L leg p).length) + n + 1 ≤ seg n := by
    rw [glRows_cells, hgl]
    omega
  have cwSub := c31_cw31W_sub (dst := dst) (f := famIdx31 ctx.σ leg.family)
    (LA := regionBase n .piece + 2 * n) (MA := regionBase n .piece + 3 * n + 1)
    (rows := glRows (cwRow (c31CallData ctx L raw u j leg s p (c31Cs L leg p) rowIn ptr)
      (pieceGround74 ctx L p).card) (c31Cs L leg p).length) cardG hM hq (by omega)
  have st₃ : Static74 m₃ ctx L := c31_static_frame st₂ F₃ fun i h ↦ convW i (cwSub i h)
  have t3 : ∀ {a v : ℕ}, Holds m₂ a v → 30 ≤ a → a < 256 → Holds m₃ a v := fun h a1 a2 ↦
    holds_frame F₃ h (fit _ a2) (fun hw ↦ by
      unfold cw31W at hw
      dsimp only [cwLay] at hw
      omega)
  have tr : ∀ {a v : ℕ}, Holds m a v → 176 ≤ a → a < 256 → Holds m₃ a v := fun h a1 a2 ↦
    t3 (t2 (t1 h a1 a2) (by omega) a2) (by omega) a2

  refine MemSpec.mono (hsc ctx L leg p dst (cwRow (c31CallData ctx L raw u j leg s p
    (c31Cs L leg p) rowIn ptr) (pieceGround74 ctx L p).card) m₃ hn hp st₃ hd0
    (tr c178 (by decide) (by decide)) (tr c188 (by decide) (by decide))
    (tr c190 (by decide) (by decide)) rl₃ cellsD) ?_
  rintro k₄ m₄ ⟨rl₄, F₄, hk₄⟩
  have outOk : ∀ t (ht : t < (c31Cs L leg p).length),
      RunsOk31 (c31So ctx raw u j (leg.target ctx)) (pieceGround74 ctx L p)
        (clipRow74 ctx L j p leg.family (c31Cs L leg p)[t])
        (cwRow (c31CallData ctx L raw u j leg s p (c31Cs L leg p) rowIn ptr)
          (pieceGround74 ctx L p).card t) := fun t ht ↦
    c31_out (so := c31So ctx raw u j s) (ta := c31So ctx raw u j (leg.target ctx))
      (G := pieceGround74 ctx L p) (rid := repId31 ctx raw j leg.family)
      (repList31_length ctx raw j leg.family) (bitRow := c31Bits ctx j leg.family)
      (cs := c31Cs L leg p) (rowIn := rowIn) (ptr := ptr)
      (X := fun v ↦ clipRow74 ctx L j p leg.family v) (fun v ↦ c31_hX ctx L j p leg.family v) ht
      (rows₃ t ht).1 (rows₃ t ht).2
  have size := c31_size_le ctx L raw u j leg hsrc p (c31Cs_nodup L leg p) (mem_c31Cs L leg p)
    (rowIn := rowIn) (ptr := ptr) (famIdx31 ctx.σ leg.family) (regionBase n .piece + 2 * n)
    (regionBase n .piece + 3 * n + 1)
    (fun v hv ↦ ⟨(canon v (csub v hv)).1, (canon v (csub v hv)).2,
      lr v ((mem_c31Cs L leg p v).mp hv)⟩) outOk
  have Fall : FrameOn (conv31Writes n dst) m m₄ :=
    (((F₁.mono prepSub).trans (F₂.mono selSub)).trans (F₃.mono cwSub)).trans (F₄.mono scSub)
  have offPS : ∀ i, regionBase n .piece ≤ i → i < regionBase n .piece + 5 * n + 2 →
      ¬ c31SelW n i ∧ ¬ c31ScW n dst i := fun i h1 h2 ↦ by
    refine ⟨fun h ↦ ?_, fun h ↦ ?_⟩
    · unfold c31SelW cstackBase at h
      rw [lR] at h
      unfold segBase at h
      omega
    · unfold c31ScW at h
      omega
  have offCw : ∀ i, regionBase n .piece ≤ i → i < regionBase n .piece + 5 * n + 2 →
      ¬ cw31W (cwLay n (seg n) (lg31 n) (famIdx31 ctx.σ leg.family) (pieceGround74 ctx L p).card
        (pieceGround74 ctx L p).card (c31Cs L leg p).length (repQ31 ctx raw j leg.family)
        (regionBase n .piece + 2 * n) (regionBase n .piece + 3 * n + 1)) (slotBase74 n dst)
        (glRows (cwRow (c31CallData ctx L raw u j leg s p (c31Cs L leg p) rowIn ptr)
          (pieceGround74 ctx L p).card) (c31Cs L leg p).length) i := fun i h1 h2 hw ↦ by
    unfold cw31W at hw
    dsimp only [cwLay] at hw
    omega
  refine ⟨c31Out (c31Cs L leg p) (cwRow (c31CallData ctx L raw u j leg s p (c31Cs L leg p)
    rowIn ptr) (pieceGround74 ctx L p).card), rl₄, ?_, ?_, ?_, ?_, ?_,
    c31_static_frame st₃ F₄ fun i h ↦ convW i (scSub i h),
    cw_clean_frame clean₃ F₄ (fun i h1 h2 ↦ by unfold c31ScW; omega) (by omega), Fall, ?_⟩
  · intro v hv
    unfold c31Out
    split_ifs with hc
    · have ok := outOk _ (List.idxOf_lt_length_of_mem hc)
      exact ⟨ok.1, ok.2.1⟩
    · simp [CanonicalRuns]
  · intro v hv
    have hc : v ∈ c31Cs L leg p := (mem_c31Cs L leg p v).mpr hv
    have ok := outOk _ (List.idxOf_lt_length_of_mem hc)
    rw [List.getElem_idxOf] at ok
    unfold c31Out
    simp only [hc, ↓reduceIte]
    exact ok.2.2
  · intro v hv hn'
    have hc : v ∉ c31Cs L leg p := fun hc ↦ hn' ((mem_c31Cs L leg p v).mp hc)
    unfold c31Out
    simp only [hc, ↓reduceIte]
  · obtain ⟨ps1, ps2⟩ := ps₁
    have pf : pieceMem74 n = regionBase n .piece := rfl
    have pr : pieceRankB74 n = regionBase n .piece + 4 * n + 2 := rfl
    refine ⟨holdsFin_frame F₄ (holdsFin_frame F₃ (holdsFin_frame F₂ ps1 (by omega)
      fun i h1 h2 ↦ (offPS i (by omega) (by omega)).1) (by omega)
      fun i h1 h2 ↦ offCw i (by omega) (by omega)) (by omega)
      fun i h1 h2 ↦ (offPS i (by omega) (by omega)).2,
      holdsFin_frame F₄ (holdsFin_frame F₃ (holdsFin_frame F₂ ps2 (by omega)
      fun i h1 h2 ↦ (offPS i (by omega) (by omega)).1) (by omega)
      fun i h1 h2 ↦ offCw i (by omega) (by omega)) (by omega)
      fun i h1 h2 ↦ (offPS i (by omega) (by omega)).2⟩
  · have h175 : Holds m₃ 175 (pieceGround74 ctx L p).card :=
      t3 (holds_frame F₂ c175₁ (by omega) (by unfold c31SelW cstackBase; omega)) (by omega)
        (by omega)
    exact (holds_frame F₄ h175 (by omega) (by unfold c31ScW; omega) : Holds m₄ 175 _)
  ·
    have hglle : glTot (cwRow (c31CallData ctx L raw u j leg s p (c31Cs L leg p) rowIn ptr)
        (pieceGround74 ctx L p).card) (c31Cs L leg p).length ≤
        cvSize (cwLay n (seg n) (lg31 n) (famIdx31 ctx.σ leg.family)
          (pieceGround74 ctx L p).card (pieceGround74 ctx L p).card (c31Cs L leg p).length
          (repQ31 ctx raw j leg.family) (regionBase n .piece + 2 * n)
          (regionBase n .piece + 3 * n + 1))
          (c31CallData ctx L raw u j leg s p (c31Cs L leg p) rowIn ptr) := by
      rw [hgl]; unfold cvSize; omega
    unfold conv31Charge c31Const
    generalize cvSize (cwLay n (seg n) (lg31 n) (famIdx31 ctx.σ leg.family)
          (pieceGround74 ctx L p).card (pieceGround74 ctx L p).card (c31Cs L leg p).length
          (repQ31 ctx raw j leg.family) (regionBase n .piece + 2 * n)
          (regionBase n .piece + 3 * n + 1))
          (c31CallData ctx L raw u j leg s p (c31Cs L leg p) rowIn ptr) = S0 at size hk₃ hglle
    generalize glTot (cwRow (c31CallData ctx L raw u j leg s p (c31Cs L leg p) rowIn ptr)
        (pieceGround74 ctx L p).card) (c31Cs L leg p).length = Lt at hk₄ hglle
    have hP0 : n + 1 ≤ legPieceCost31 ctx L raw u j leg p + n + 1 := by omega
    generalize legPieceCost31 ctx L raw u j leg p + n + 1 = P0 at size hP0 ⊢
    have hX : 1 ≤ lg31 n + 1 := by omega
    generalize lg31 n + 1 = X at hk₃ hX ⊢
    have e1 : 91000 * X * S0 ≤ 91000 * X * P0 := Nat.mul_le_mul_left _ size
    have e2 : P0 ≤ X * P0 := Nat.le_mul_of_pos_left _ hX
    have a2 : cS * (n + 1) ≤ cS * (X * P0) := Nat.mul_le_mul_left _ (by omega)
    have a3 : cC * (n + 1 + Lt) ≤ cC * (2 * (X * P0)) := Nat.mul_le_mul_left _ (by omega)
    have eq : (91450 + cS + 2 * cC) * X * P0 =
        91000 * X * P0 + 450 * (X * P0) + cS * (X * P0) + cC * (2 * (X * P0)) := by ring
    rw [eq]
    omega

end Compose

#print axioms c31Pos_eq
#print axioms c31Cen_eq
#print axioms c31_mem_row
#print axioms c31F_eq
#print axioms c31_listPos_map
#print axioms c31_exactPos
#print axioms c31_localRuns_of_runSet
#print axioms c31_stop_le
#print axioms c31_hp
#print axioms c31_sem
#print axioms c31_out
#print axioms c31_hX
#print axioms c31_unitRow
#print axioms c31_slot
#print axioms c31_sum_range
#print axioms c31_sum_inj_le
#print axioms c31_card_pos
#print axioms c31_rv_rid
#print axioms c31_exc_card
#print axioms c31_size_le
#print axioms c31_piece_facts
#print axioms c31CopyOrd_spec
#print axioms c31Ground_spec
#print axioms c31SetSrc_spec
#print axioms c31SetTgt_spec
#print axioms c31_ordSlot_facts
#print axioms c31Prep_spec
#print axioms c31Cs_nodup
#print axioms mem_c31Cs
#print axioms c31_static_frame
#print axioms c31_ltgt_le
#print axioms c31_lay
#print axioms c31_cw31W_sub
#print axioms c31_src_leg
#print axioms conv31_spec_of

end ImproveAudit
