module

public import Ldd74TablesAudit

namespace BaselineAudit
open UDG.Ram
open Finset

section GnMath

variable {n : ℕ}

@[expose] public def gnMem (L : StaticData74 n) : ℕ → ℕ := finExt fun i : Fin n ↦ (L.member i : ℕ)

@[expose] public def gnGs (L : StaticData74 n) : ℕ → ℕ :=
  finExt fun g : Fin L.G ↦ L.groupStart g

@[expose] public def gnDg (L : StaticData74 n) : ℕ → ℕ :=
  finExt fun i : Fin n ↦ (L.grpOf (L.member i) : ℕ)

@[expose] public def gnPos (L : StaticData74 n) : ℕ → ℕ :=
  finExt fun i : Fin n ↦ (L.pieceOf (L.member i) : ℕ)

@[expose] public def gnPg (L : StaticData74 n) (g : ℕ) : ℕ := gnPos L (gnGs L g)

@[expose] public def gnCv (D : CellDict74 n) : ℕ → ℕ := finExt fun v : Fin n ↦ (D.cellOf v : ℕ)

@[expose] public def gnCg (L : StaticData74 n) (D : CellDict74 n) (g : ℕ) : ℕ :=
  gnCv D (gnMem L (gnGs L g))

@[expose] public noncomputable def gnNv (D : CellDict74 n) (c o : ℕ) : ℕ :=
  if h : c < D.C then D.nbr ⟨c, h⟩ o else 0

@[expose] public def gnS (L : StaticData74 n) (p : ℕ) : ℕ := tbLt (gnPg L) L.G p

@[expose] public def gnK (L : StaticData74 n) (p : ℕ) : ℕ := tbEq (gnPg L) L.G p

@[expose] public noncomputable def gnTv (cg : ℕ → ℕ) (s k x : ℕ) : ℕ :=
  open Classical in
  if h : ∃ g, s ≤ g ∧ g < s + k ∧ x = cg g + 1 then Nat.find h + 1 else 0

@[expose] public noncomputable def gnAns (L : StaticData74 n) (point : Fin n → ℝ × ℝ)
    (g o : ℕ) : ℕ :=
  if h : g < L.G then L.groupNeighbour point ⟨g, h⟩ o else 0

public theorem gn_finExt {N : ℕ} (f : Fin N → ℕ) (i : Fin N) : finExt f i = f i := by
  simp [finExt, i.isLt]

public theorem tbLt_succ_d {D : ℕ → ℕ} (t d : ℕ) : tbLt D t (d + 1) = tbLt D t d + tbEq D t d := by
  induction t with
  | zero => simp [tbLt, tbEq]
  | succ t ih =>
    rw [tbLt_succ, tbLt_succ, tbEq_succ, ih]
    by_cases h1 : D t < d
    · rw [ite_eq_left (by omega), ite_eq_left h1, ite_eq_right (by omega)]
      omega
    · by_cases h2 : D t = d
      · rw [ite_eq_left (by omega), ite_eq_right h1, ite_eq_left h2]
        omega
      · rw [ite_eq_right (by omega), ite_eq_right h1, ite_eq_right h2]
        omega

variable {point : Fin n → ℝ × ℝ} {Δ : ℕ} {L : StaticData74 n}

public theorem gn_rep (hv : L.Valid point Δ) (g : Fin L.G) :
    ∃ u : Fin n, L.grpOf u = g ∧ gnGs L g < n ∧ gnMem L (gnGs L g) = u ∧
      gnPg L g = L.pieceOf u ∧ ∀ D : CellDict74 n, gnCg L D g = D.cellOf u := by
  have mono : TbMono (gnDg L) n := by
    intro r r' hr hr'
    have h1 : r < n := by omega
    have e1 : gnDg L r = (L.grpOf (L.member ⟨r, h1⟩) : ℕ) := gn_finExt _ ⟨r, h1⟩
    have e2 : gnDg L r' = (L.grpOf (L.member ⟨r', hr'⟩) : ℕ) := gn_finExt _ ⟨r', hr'⟩
    rw [e1, e2]
    exact Fin.le_def.mp (hv.grp_sorted (show (⟨r, h1⟩ : Fin n) ≤ ⟨r', hr'⟩ from hr))
  have cnt : L.groupStart g = tbLt (gnDg L) n g := by
    unfold StaticData74.groupStart
    have e : (univ.filter fun v ↦ L.grpOf v < g) =
        (univ.filter fun i ↦ L.grpOf (L.member i) < g).map L.member.toEmbedding := by
      ext v
      simp only [mem_filter, mem_univ, true_and, mem_map, Equiv.toEmbedding_apply]
      constructor
      · intro h
        exact ⟨L.member.symm v, by simpa using h, by simp⟩
      · rintro ⟨i, hi, rfl⟩
        exact hi
    rw [e, card_map, card_filter_fin_lt (fun i ↦ L.grpOf (L.member i)) g]
    rfl
  obtain ⟨v, hv'⟩ := hv.grp_surj g
  have hj : gnDg L (L.member.symm v) = g := by
    rw [gnDg, gn_finExt]
    simp [hv']
  have tle : tbLt (gnDg L) n g ≤ L.member.symm v := by
    by_contra lt
    have := (tbLt_iff (d := (g : ℕ)) mono (L.member.symm v).isLt).mp (by omega)
    omega
  have tn : tbLt (gnDg L) n g < n := lt_of_le_of_lt tle (L.member.symm v).isLt
  have ge : (g : ℕ) ≤ gnDg L (tbLt (gnDg L) n g) := by
    by_contra lt
    have := (tbLt_iff (d := (g : ℕ)) mono tn).mpr (by omega)
    omega
  have le : gnDg L (tbLt (gnDg L) n g) ≤ gnDg L (L.member.symm v) :=
    mono _ _ tle (L.member.symm v).isLt
  have gs : gnGs L g = L.groupStart g := gn_finExt _ g
  have gsn : L.groupStart g < n := by rw [cnt]; exact tn
  refine ⟨L.member ⟨L.groupStart g, gsn⟩, Fin.ext ?_, by rw [gs]; exact gsn, ?_, ?_, ?_⟩
  · have e : gnDg L (L.groupStart g) = (L.grpOf (L.member ⟨L.groupStart g, gsn⟩) : ℕ) :=
      gn_finExt _ ⟨L.groupStart g, gsn⟩
    rw [← e, cnt]
    omega
  · rw [gs, gnMem, gn_finExt _ ⟨L.groupStart g, gsn⟩]
  · rw [gnPg, gs, gnPos, gn_finExt _ ⟨L.groupStart g, gsn⟩]
  · intro D
    rw [gnCg, gs, gnMem, gn_finExt _ ⟨L.groupStart g, gsn⟩, gnCv, gn_finExt]

public theorem gnPg_mono (hv : L.Valid point Δ) : TbMono (gnPg L) L.G := by
  intro r r' hr hr'
  obtain ⟨u, hu, -, -, pu, -⟩ := gn_rep hv ⟨r, by omega⟩
  obtain ⟨u', hu', -, -, pu', -⟩ := gn_rep hv ⟨r', hr'⟩
  rw [pu, pu']
  exact Fin.le_def.mp (hv.grp_piece u u' (by rw [hu, hu']; exact Fin.le_def.mpr hr))

public theorem gnPg_of (hv : L.Valid point Δ) (g : Fin L.G) {v : Fin n} (hv' : L.grpOf v = g) :
    gnPg L g = L.pieceOf v := by
  obtain ⟨u, hu, -, -, pu, -⟩ := gn_rep hv g
  rw [pu, ((hv.grp_spec u v).mp (hu.trans hv'.symm)).1]

public theorem gnPg_lt (hv : L.Valid point Δ) (g : Fin L.G) : gnPg L g < L.count := by
  obtain ⟨u, -, -, -, pu, -⟩ := gn_rep hv g
  rw [pu]
  exact (L.pieceOf u).isLt

public theorem gn_pieceGrpStart (hv : L.Valid point Δ) (p : Fin L.count) :
    L.pieceGrpStart p = gnS L p := by
  unfold StaticData74.pieceGrpStart
  have e : (univ.filter fun g : Fin L.G ↦ ∃ v, L.grpOf v = g ∧ L.pieceOf v < p) =
      (univ.filter fun g : Fin L.G ↦ gnPg L g < p) := by
    ext g
    simp only [mem_filter, mem_univ, true_and]
    constructor
    · rintro ⟨v, hv', lt⟩
      rw [gnPg_of hv g hv']
      exact Fin.lt_def.mp lt
    · intro lt
      obtain ⟨u, hu, -, -, pu, -⟩ := gn_rep hv g
      exact ⟨u, hu, Fin.lt_def.mpr (by rw [← pu]; exact lt)⟩
  rw [e, card_filter_fin (fun g : Fin L.G ↦ gnPg L g) (· < (p : ℕ))]
  unfold gnS tbLt
  refine sum_congr rfl fun r hr ↦ ?_
  simp only [finExt, mem_range.mp hr, ↓reduceDIte]

public theorem gn_pieceGrpCount (hv : L.Valid point Δ) (p : Fin L.count) :
    L.pieceGrpCount p = gnK L p := by
  unfold StaticData74.pieceGrpCount
  have e : (univ.filter fun g : Fin L.G ↦ ∃ v, L.grpOf v = g ∧ L.pieceOf v = p) =
      (univ.filter fun g : Fin L.G ↦ gnPg L g = p) := by
    ext g
    simp only [mem_filter, mem_univ, true_and]
    constructor
    · rintro ⟨v, hv', e⟩
      rw [gnPg_of hv g hv', e]
    · intro e
      obtain ⟨u, hu, -, -, pu, -⟩ := gn_rep hv g
      exact ⟨u, hu, Fin.ext (by rw [← pu]; exact e)⟩
  rw [e, card_filter_fin (fun g : Fin L.G ↦ gnPg L g) (· = (p : ℕ))]
  unfold gnK tbEq
  refine sum_congr rfl fun r hr ↦ ?_
  simp only [finExt, mem_range.mp hr, ↓reduceDIte]

public theorem gnS_succ (p : ℕ) : gnS L (p + 1) = gnS L p + gnK L p := tbLt_succ_d _ _

public theorem gnS_le (p : ℕ) : gnS L p ≤ L.G := tbLt_le _ _

public theorem gnS_zero : gnS L 0 = 0 := by
  unfold gnS tbLt
  simp

public theorem gn_range (hv : L.Valid point Δ) {p g : ℕ} (hg : g < L.G) :
    (gnS L p ≤ g ∧ g < gnS L p + gnK L p) ↔ gnPg L g = p := by
  have a := tbLt_iff (d := p) (gnPg_mono hv) hg
  have b := tbLt_iff (d := p + 1) (gnPg_mono hv) hg
  rw [tbLt_succ_d] at b
  unfold gnS gnK
  constructor
  · rintro ⟨h1, h2⟩
    have := b.mp h2
    have : ¬ gnPg L g < p := fun h ↦ by have := a.mpr h; omega
    omega
  · intro e
    exact ⟨by by_contra h; have := a.mp (by omega); omega, b.mpr (by omega)⟩

public theorem gn_cinj (hv : L.Valid point Δ) {D : CellDict74 n} (hD : D.Valid point) {g g' : ℕ}
    (hg : g < L.G) (hg' : g' < L.G) (hp : gnPg L g = gnPg L g')
    (hc : gnCg L D g = gnCg L D g') : g = g' := by
  obtain ⟨u, hu, -, -, pu, cu⟩ := gn_rep hv ⟨g, hg⟩
  obtain ⟨u', hu', -, -, pu', cu'⟩ := gn_rep hv ⟨g', hg'⟩
  rw [cu, cu'] at hc
  rw [pu, pu'] at hp
  have e := (hv.grp_spec u u').mpr ⟨Fin.ext hp, (hD.cellOf_eq_iff u u').mp (Fin.ext hc)⟩
  rw [hu, hu'] at e
  exact congrArg Fin.val e

public theorem gnTv_eq {cg : ℕ → ℕ} {s k g : ℕ}
    (inj : ∀ a b, s ≤ a → a < s + k → s ≤ b → b < s + k → cg a = cg b → a = b)
    (h1 : s ≤ g) (h2 : g < s + k) : gnTv cg s k (cg g + 1) = g + 1 := by
  unfold gnTv
  have ex : ∃ g', s ≤ g' ∧ g' < s + k ∧ cg g + 1 = cg g' + 1 := ⟨g, h1, h2, rfl⟩
  rw [dite_eq_left ex]
  obtain ⟨a1, a2, a3⟩ := Nat.find_spec ex
  rw [inj _ _ a1 a2 h1 h2 (by omega)]

public theorem gnTv_none {cg : ℕ → ℕ} {s k x : ℕ}
    (h : ∀ g, s ≤ g → g < s + k → x ≠ cg g + 1) : gnTv cg s k x = 0 := by
  unfold gnTv
  rw [dite_eq_right]
  rintro ⟨g, a, b, c⟩
  exact h g a b c

public theorem gn_nbr_succ {D : CellDict74 n} {c : Fin D.C} {o t : ℕ} (h : D.nbr c o = t + 1) :
    ∃ c' : Fin D.C, (c' : ℕ) = t ∧ D.cellAt c' = gridOffsetCell (D.cellAt c) o := by
  unfold CellDict74.nbr at h
  split at h
  next hh => exact ⟨_, by omega, Classical.choose_spec hh⟩
  next => omega

public theorem gn_value (hv : L.Valid point Δ) {D : CellDict74 n} (hD : D.Valid point)
    (g : Fin L.G) (o : ℕ) :
    gnTv (gnCg L D) (gnS L (gnPg L g)) (gnK L (gnPg L g)) (gnNv D (gnCg L D g) o) =
      L.groupNeighbour point g o := by
  obtain ⟨u, hu, -, -, pu, cu⟩ := gn_rep hv g
  have hcu : gnCg L D g = D.cellOf u := cu D
  have hn : gnNv D (gnCg L D g) o = D.nbr (D.cellOf u) o := by
    rw [hcu, gnNv, dite_eq_left (D.cellOf u).isLt]
  rw [hn]
  have cellU : D.cellAt (D.cellOf u) = halfUnitCell (point u) := hD.cellAt_cellOf u
  have sk := gnS_succ (L := L) (gnPg L g)
  have skG := gnS_le (L := L) (gnPg L g + 1)
  rcases h : D.nbr (D.cellOf u) o with _ | t
  · rw [gnTv_none (fun _ _ _ e ↦ by omega)]
    refine (StaticData74.groupNeighbour_eq_zero ?_).symm
    rintro ⟨v, u', hu', hp, hc⟩
    apply (hD.nbr_eq_zero_iff (D.cellOf u) o).mp h v
    rw [hc, cellU, ((hv.grp_spec u' u).mp (hu'.trans hu.symm)).2]
  · obtain ⟨c', hc't, hcell⟩ := gn_nbr_succ h
    by_cases ex : ∃ g', gnS L (gnPg L g) ≤ g' ∧ g' < gnS L (gnPg L g) + gnK L (gnPg L g) ∧
        t + 1 = gnCg L D g' + 1
    · obtain ⟨g', a1, a2, a3⟩ := ex
      have g'G : g' < L.G := by omega
      have pg' : gnPg L g' = gnPg L g := (gn_range hv g'G).mp ⟨a1, a2⟩
      have inj : ∀ a b, gnS L (gnPg L g) ≤ a → a < gnS L (gnPg L g) + gnK L (gnPg L g) →
          gnS L (gnPg L g) ≤ b → b < gnS L (gnPg L g) + gnK L (gnPg L g) →
          gnCg L D a = gnCg L D b → a = b := fun a b b1 b2 b3 b4 e ↦
        gn_cinj hv hD (by omega) (by omega)
          (((gn_range hv (by omega)).mp ⟨b1, b2⟩).trans ((gn_range hv (by omega)).mp ⟨b3, b4⟩).symm) e
      rw [a3, gnTv_eq inj a1 a2]
      obtain ⟨w', hw', -, -, pw', cw'⟩ := gn_rep hv ⟨g', g'G⟩
      have e1 : (D.cellOf w' : ℕ) = gnCg L D g' := (cw' D).symm
      have hcw : D.cellOf w' = c' := Fin.ext (by omega)
      rw [hv.groupNeighbour_eq hu (v := w') (Fin.ext (by rw [← pw', ← pu]; exact pg'))
        (by rw [← hD.cellAt_cellOf w', hcw, hcell, cellU]), hw']
    · rw [gnTv_none (fun g' a1 a2 e ↦ ex ⟨g', a1, a2, e⟩)]
      refine (StaticData74.groupNeighbour_eq_zero ?_).symm
      rintro ⟨v, u', hu', hp, hc⟩
      obtain ⟨w', hw', -, -, pw', cw'⟩ := gn_rep hv (L.grpOf v)
      have sameW := (hv.grp_spec w' v).mp hw'
      have sameU := (hv.grp_spec u' u).mp (hu'.trans hu.symm)
      have hpg : gnPg L (L.grpOf v) = gnPg L g := by
        rw [pw', pu, sameW.1, hp, sameU.1]
      obtain ⟨r1, r2⟩ := (gn_range hv (L.grpOf v).isLt).mpr hpg
      have cv : D.cellOf v = c' := hD.cellAt_inj (by
        rw [hD.cellAt_cellOf v, hc, hcell, cellU, sameU.2])
      apply ex
      refine ⟨L.grpOf v, r1, r2, ?_⟩
      rw [cw' D, (hD.cellOf_eq_iff w' v).mpr sameW.2, cv, hc't]

end GnMath

public theorem gn_off_lt {n o g : ℕ} (ho : o < 25) (hg : g ≤ n) : o * (n + 1) + g < 25 * (n + 1) := by
  have h1 : (o + 1) * (n + 1) ≤ 25 * (n + 1) := Nat.mul_le_mul_right _ (by omega)
  have e : (o + 1) * (n + 1) = o * (n + 1) + (n + 1) := by ring
  omega

public theorem gn_addr_eq {n o o' g g' : ℕ} (hg : g ≤ n) (hg' : g' ≤ n)
    (e : o * (n + 1) + g = o' * (n + 1) + g') : o = o' ∧ g = g' := by
  have d : ∀ a b, b ≤ n → (a * (n + 1) + b) / (n + 1) = a := fun a b hb ↦ by
    rw [Nat.add_comm, Nat.add_mul_div_right _ _ (Nat.succ_pos n), Nat.div_eq_of_lt (by omega),
      Nat.zero_add]
  have h1 := d o g hg
  rw [e, d o' g' hg'] at h1
  subst h1
  omega

public structure GnEnv where
  n : ℕ
  G : ℕ
  K : ℕ
  Cc : ℕ
  Tb : ℕ
  cB : ℕ
  nB : ℕ
  mB : ℕ
  gsB : ℕ
  psB : ℕ
  pcB : ℕ
  oB : ℕ
  ga : ℕ → ℕ
  mv : ℕ → ℕ
  cv : ℕ → ℕ
  ps : ℕ → ℕ
  pc : ℕ → ℕ
  nv : ℕ → ℕ → ℕ

@[expose] public def GnEnv.cg (E : GnEnv) (g : ℕ) : ℕ := E.cv (E.mv (E.ga g))

public structure GnEnv.Ok (E : GnEnv) (w : ℕ) : Prop where
  wbig : 256 ≤ 2 ^ w
  G_le : E.G ≤ E.n
  Cc_le : E.Cc ≤ E.n
  K_le : E.K ≤ E.n
  mB_lo : 192 ≤ E.mB
  gsB_lo : 192 ≤ E.gsB
  psB_lo : 192 ≤ E.psB
  pcB_lo : 192 ≤ E.pcB
  mB_hi : E.mB + E.n ≤ E.oB
  gsB_hi : E.gsB + E.n ≤ E.oB
  psB_hi : E.psB + E.n ≤ E.oB
  pcB_hi : E.pcB + E.n ≤ E.oB
  oB_hi : E.oB + 25 * (E.n + 1) ≤ E.cB
  cB_hi : E.cB + E.n ≤ E.nB
  nB_hi : E.nB + 25 * E.n ≤ E.Tb
  fits : E.Tb + E.n + 1 < 2 ^ w
  ga_lt : ∀ g < E.G, E.ga g < E.n
  mv_lt : ∀ i < E.n, E.mv i < E.n
  cv_lt : ∀ v < E.n, E.cv v < E.Cc
  nv_le : ∀ c < E.Cc, ∀ o < 25, E.nv c o ≤ E.n

public theorem GnEnv.Ok.cg_lt {w : ℕ} {E : GnEnv} (ok : E.Ok w) {g : ℕ} (hg : g < E.G) :
    E.cg g < E.Cc :=
  ok.cv_lt _ (ok.mv_lt _ (ok.ga_lt g hg))

public structure GnData {w : ℕ} (E : GnEnv) (m : Mem w) : Prop where
  n1 : Holds m 129 (E.n + 1)
  tb : Holds m 130 E.Tb
  cb : Holds m 131 E.cB
  nb : Holds m 132 E.nB
  mb : Holds m 133 E.mB
  gsb : Holds m 134 E.gsB
  psb : Holds m 135 E.psB
  pcb : Holds m 136 E.pcB
  ob : Holds m 137 E.oB
  zero : Holds m 138 0
  gs : ∀ g < E.G, Holds m (E.gsB + g) (E.ga g)
  mem : ∀ i < E.n, Holds m (E.mB + i) (E.mv i)
  cell : ∀ v < E.n, Holds m (E.cB + v) (E.cv v)
  nbr : ∀ c < E.Cc, ∀ o < 25, Holds m (E.nB + 25 * c + o) (E.nv c o)
  ps : ∀ p < E.K, Holds m (E.psB + p) (E.ps p)
  pc : ∀ p < E.K, Holds m (E.pcB + p) (E.pc p)

@[expose] public def GnW (E : GnEnv) (y : ℕ) : Prop :=
  (139 ≤ y ∧ y < 192) ∨ (E.oB ≤ y ∧ y < E.oB + 25 * (E.n + 1)) ∨ (E.Tb ≤ y ∧ y ≤ E.Tb + E.n)

public theorem GnData.of_frame {w : ℕ} {E : GnEnv} (ok : E.Ok w) {W : ℕ → Prop} {m m' : Mem w}
    (d : GnData E m) (fr : FrameOn W m m') (sub : ∀ y, W y → GnW E y) : GnData E m' := by
  obtain ⟨wbig, hG, hC, hK, l1, l2, l3, l4, h1, h2, h3, h4, h5, h6, h7, fits, -, -, -, -⟩ := ok
  have rd : ∀ a v, a < 139 ∨ (192 ≤ a ∧ a < E.oB) ∨ (E.oB + 25 * (E.n + 1) ≤ a ∧ a < E.Tb) →
      Holds m a v → Holds m' a v := by
    intro a v ha h
    refine ldHolds_of_frame fr h (by omega) fun hw ↦ ?_
    have := sub a hw
    unfold GnW at this
    omega
  exact ⟨rd _ _ (by omega) d.n1, rd _ _ (by omega) d.tb, rd _ _ (by omega) d.cb,
    rd _ _ (by omega) d.nb, rd _ _ (by omega) d.mb, rd _ _ (by omega) d.gsb,
    rd _ _ (by omega) d.psb, rd _ _ (by omega) d.pcb, rd _ _ (by omega) d.ob,
    rd _ _ (by omega) d.zero, fun g hg ↦ rd _ _ (by omega) (d.gs g hg),
    fun i hi ↦ rd _ _ (by omega) (d.mem i hi), fun v hv ↦ rd _ _ (by omega) (d.cell v hv),
    fun c hc o ho ↦ rd _ _ (by omega) (d.nbr c hc o ho), fun p hp ↦ rd _ _ (by omega) (d.ps p hp),
    fun p hp ↦ rd _ _ (by omega) (d.pc p hp)⟩

section Clear

@[expose] public def gnClrBody : Stmt :=
  .seq (storeWordDeref 138 141 0) (.seq (addConstCell 141 141 1) (subConstCell 140 140 1))

@[expose] public def GnClrInv {w : ℕ} (Tb N : ℕ) (m0 : Mem w) (j : ℕ) (m : Mem w) : Prop :=
  j ≤ N ∧ Holds m 140 j ∧ Holds m 141 (Tb + (N - j)) ∧ (∀ x < N - j, Holds m (Tb + x) 0) ∧
  FrameOn (fun y ↦ y = 140 ∨ y = 141 ∨ (Tb ≤ y ∧ y < Tb + N)) m0 m

public theorem gnClrStep {w Tb N : ℕ} {m0 : Mem w} (wbig : 256 ≤ 2 ^ w) (lay : 192 ≤ Tb)
    (fits : Tb + N < 2 ^ w) (c138 : Holds m0 138 0) (j : ℕ) (m : Mem w)
    (inv : GnClrInv Tb N m0 (j + 1) m) :
    MemSpec gnClrBody m fun k m' ↦ GnClrInv Tb N m0 j m' ∧ k ≤ 20 := by
  obtain ⟨hj, c140, c141, done, frame⟩ := inv
  have r138 : Holds m 138 0 := ldHolds_of_frame frame c138 (by omega) (by omega)
  generalize hx : N - (j + 1) = x at c141 done
  have nj : N - j = x + 1 := by omega
  unfold gnClrBody
  mstep storeWordDeref_spec (off := 0) (p := Tb + x) r138 c141
  mstep addConstCell_spec (a := Tb + x) (by vr_read c141)
  mlast subConstCell_spec (a := j + 1) (by vr_read c140)
  refine ⟨⟨by omega, by vr_val, by rw [nj]; vr_val, fun y hy ↦ ?_, ?_⟩, by omega⟩
  · rw [nj] at hy
    by_cases e : y = x
    · subst e
      vr_val
    · have := done y (by omega)
      vr_read this
  · refine FrameOn.trans frame ?_
    vr_frame

public theorem gnClrLoop_spec {w Tb N : ℕ} {m : Mem w} (wbig : 256 ≤ 2 ^ w) (lay : 192 ≤ Tb)
    (fits : Tb + N < 2 ^ w) (c138 : Holds m 138 0) (c140 : Holds m 140 N)
    (c141 : Holds m 141 Tb) :
    MemSpec (whileCell 140 gnClrBody) m fun k m' ↦
      (∀ x < N, Holds m' (Tb + x) 0) ∧
      FrameOn (fun y ↦ y = 140 ∨ y = 141 ∨ (Tb ≤ y ∧ y < Tb + N)) m m' ∧ k ≤ 24 * N + 3 := by
  refine MemSpec.mono (MemSpec.countdown_const (c := 20) (GnClrInv Tb N m) (by omega)
    (fun i m' h ↦ ⟨by have := h.1; omega, h.2.1⟩)
    (fun j m' h ↦ gnClrStep wbig lay fits c138 j m' h) (N := N)
    ⟨le_rfl, c140, by rw [Nat.sub_self, Nat.add_zero]; exact c141, fun x hx ↦ by omega,
      FrameOn.refl _ _⟩) ?_
  rintro k m' ⟨⟨-, -, -, done, fr⟩, hk⟩
  exact ⟨fun x hx ↦ done x (by omega), fr, by omega⟩

@[expose] public def gnClear : Stmt :=
  .seq (copyWordCell 129 140) (.seq (copyWordCell 130 141) (whileCell 140 gnClrBody))

public theorem gnClear_spec {w : ℕ} {E : GnEnv} (ok : E.Ok w) {m : Mem w} (dat : GnData E m) :
    MemSpec gnClear m fun k m' ↦
      (∀ x ≤ E.n, Holds m' (E.Tb + x) 0) ∧
      FrameOn (fun y ↦ y = 140 ∨ y = 141 ∨ (E.Tb ≤ y ∧ y < E.Tb + (E.n + 1))) m m' ∧
      k ≤ 24 * (E.n + 1) + 11 := by
  obtain ⟨wbig, hG, hC, hK, l1, l2, l3, l4, h1, h2, h3, h4, h5, h6, h7, fits, -, -, -, -⟩ := ok
  unfold gnClear
  mstep copyWordCell_spec dat.n1
  mstep copyWordCell_spec (by vr_read dat.tb)
  refine MemSpec.mono (gnClrLoop_spec (Tb := E.Tb) (N := E.n + 1) wbig (by omega) (by omega)
    (by vr_read dat.zero) (by vr_val) (by vr_val)) ?_
  rintro k m' ⟨z, fr, hk⟩
  refine ⟨fun x hx ↦ z x (by omega), ?_, by omega⟩
  exact FrameOn.trans (FrameOn.update (FrameOn.update (FrameOn.refl _ _) (by omega)
    (Or.inl rfl)) (by omega) (Or.inr (Or.inl rfl))) fr

end Clear

section Fill

@[expose] public def gnFillBody : Stmt :=
  .seq (order74OpCells .add 152 134 151)
  (.seq (derefWordCell 152 0 153)
  (.seq (order74OpCells .add 152 133 153)
  (.seq (derefWordCell 152 0 153)
  (.seq (order74OpCells .add 152 131 153)
  (.seq (derefWordCell 152 0 153)
  (.seq (order74OpCells .add 152 130 153)
  (.seq (addConstCell 154 151 1)
  (.seq (order74OpCells .mul 154 154 139)
  (.seq (storeWordDeref 154 152 1)
  (.seq (addConstCell 151 151 1) (subConstCell 150 150 1)))))))))))

public theorem gnFillBody_spec {w j g gsB mB cB Tb f a u c : ℕ} {m : Mem w}
    (wbig : 256 ≤ 2 ^ w) (l1 : 192 ≤ gsB) (l2 : 192 ≤ mB) (l3 : 192 ≤ cB) (l4 : 192 ≤ Tb)
    (fa : gsB + g < 2 ^ w) (fb : mB + a < 2 ^ w) (fc : cB + u < 2 ^ w)
    (fd : Tb + c + 1 < 2 ^ w)
    (c150 : Holds m 150 (j + 1)) (c151 : Holds m 151 g) (c134 : Holds m 134 gsB)
    (c133 : Holds m 133 mB) (c131 : Holds m 131 cB) (c130 : Holds m 130 Tb)
    (c139 : Holds m 139 f)
    (da : Holds m (gsB + g) a) (du : Holds m (mB + a) u) (dc : Holds m (cB + u) c) :
    MemSpec gnFillBody m fun k m' ↦
      Holds m' 150 j ∧ Holds m' 151 (g + 1) ∧ Holds m' (Tb + c + 1) ((g + 1) * f) ∧
      FrameOn (fun y ↦ (150 ≤ y ∧ y < 155) ∨ y = Tb + c + 1) m m' ∧ k ≤ 90 := by
  unfold gnFillBody
  mstep order74AddCells_spec (a := gsB) (b := g) (by vr_read c134) (by vr_read c151)
  mstep derefWordCell_spec (off := 0) (p := gsB + g) (by cell_read) (by vr_read da)
  mstep order74AddCells_spec (a := mB) (b := a) (by vr_read c133) (by cell_read)
  mstep derefWordCell_spec (off := 0) (p := mB + a) (by cell_read) (by vr_read du)
  mstep order74AddCells_spec (a := cB) (b := u) (by vr_read c131) (by cell_read)
  mstep derefWordCell_spec (off := 0) (p := cB + u) (by cell_read) (by vr_read dc)
  mstep order74AddCells_spec (a := Tb) (b := c) (by vr_read c130) (by cell_read)
  mstep addConstCell_spec (a := g) (by vr_read c151)
  mstep order74MulCells_spec (a := g + 1) (b := f) (by cell_read) (by vr_read c139)
  mstep storeWordDeref_spec (off := 1) (p := Tb + c) (by cell_read) (by cell_read)
  mstep addConstCell_spec (a := g) (by vr_read c151)
  mlast subConstCell_spec (a := j + 1) (by vr_read c150)
  exact ⟨by vr_val, by vr_val, by vr_val, by vr_frame, by omega⟩

@[expose] public def GnFillInv {w : ℕ} (E : GnEnv) (s k f : ℕ) (m0 : Mem w) (j : ℕ)
    (m : Mem w) : Prop :=
  j ≤ k ∧ Holds m 150 j ∧ Holds m 151 (s + (k - j)) ∧
  (∀ g, s ≤ g → g < s + (k - j) → Holds m (E.Tb + E.cg g + 1) ((g + 1) * f)) ∧
  FrameOn (fun y ↦ (150 ≤ y ∧ y < 155) ∨ ∃ g, s ≤ g ∧ g < s + k ∧ y = E.Tb + E.cg g + 1) m0 m

public theorem gnFillStep {w : ℕ} {E : GnEnv} (ok : E.Ok w) {s k f : ℕ} {m0 : Mem w}
    (dat : GnData E m0) (c139 : Holds m0 139 f) (hsk : s + k ≤ E.G)
    (cinj : ∀ a b, s ≤ a → a < s + k → s ≤ b → b < s + k → E.cg a = E.cg b → a = b)
    (j : ℕ) (m : Mem w) (inv : GnFillInv E s k f m0 (j + 1) m) :
    MemSpec gnFillBody m fun k' m' ↦ GnFillInv E s k f m0 j m' ∧ k' ≤ 90 := by
  obtain ⟨hj, c150, c151, done, frame⟩ := inv
  generalize hg : s + (k - (j + 1)) = g at c151 done
  have hgk : g < s + k := by omega
  have gG : g < E.G := by omega
  have nj : s + (k - j) = g + 1 := by omega
  have cgl : ∀ g', g' < E.G → E.cg g' < E.n := fun g' h ↦ lt_of_lt_of_le (ok.cg_lt h) ok.Cc_le
  obtain ⟨wbig, hG, hC, hK, l1, l2, l3, l4, h1, h2, h3, h4, h5, h6, h7, fits, ga, mv, cv, -⟩ := ok
  have aN := ga g gG
  have uN := mv _ aN
  have cN := cgl g gG
  have rd : ∀ a v, a < 150 ∨ (155 ≤ a ∧ a ≤ E.Tb) → Holds m0 a v → Holds m a v := by
    intro a v ha h
    refine ldHolds_of_frame frame h (by omega) fun hw ↦ ?_
    rcases hw with hw | ⟨g', a1, a2, e⟩
    · omega
    · omega
  refine MemSpec.mono (gnFillBody_spec (j := j) (g := g) (a := E.ga g) (u := E.mv (E.ga g))
    (c := E.cg g) wbig (by omega) (by omega) (by omega) (by omega) (by omega) (by omega)
    (by omega) (by omega)
    c150 c151 (rd _ _ (by omega) dat.gsb) (rd _ _ (by omega) dat.mb) (rd _ _ (by omega) dat.cb)
    (rd _ _ (by omega) dat.tb) (rd _ _ (by omega) c139) (rd _ _ (by omega) (dat.gs g gG))
    (rd _ _ (by omega) (dat.mem _ aN)) (rd _ _ (by omega) (dat.cell _ uN))) ?_
  rintro k' m' ⟨d150, d151, dT, fr, cost⟩
  refine ⟨⟨by omega, d150, by rw [nj]; exact d151, fun g' a1 a2 ↦ ?_, ?_⟩, cost⟩
  · rw [nj] at a2
    by_cases e : g' = g
    · subst e
      exact dT
    · have old := done g' a1 (by omega)
      have cN' := cgl g' (by omega)
      refine ldHolds_of_frame fr old (by omega) fun hw ↦ ?_
      rcases hw with hw | hw
      · omega
      · exact e (cinj g' g a1 (by omega) (by omega) hgk (by omega))
  · exact frame.trans (fr.mono fun y hy ↦ hy.elim Or.inl fun e ↦ Or.inr ⟨g, by omega, hgk, e⟩)

@[expose] public def gnFillPhase : Stmt :=
  .seq (copyWordCell 145 150) (.seq (copyWordCell 144 151) (whileCell 150 gnFillBody))

public theorem gnFillPhase_spec {w : ℕ} {E : GnEnv} (ok : E.Ok w) {s k f : ℕ} {m : Mem w}
    (dat : GnData E m) (c139 : Holds m 139 f) (c144 : Holds m 144 s) (c145 : Holds m 145 k)
    (hsk : s + k ≤ E.G)
    (cinj : ∀ a b, s ≤ a → a < s + k → s ≤ b → b < s + k → E.cg a = E.cg b → a = b) :
    MemSpec gnFillPhase m fun k' m' ↦
      (∀ g, s ≤ g → g < s + k → Holds m' (E.Tb + E.cg g + 1) ((g + 1) * f)) ∧
      FrameOn (fun y ↦ (150 ≤ y ∧ y < 155) ∨ ∃ g, s ≤ g ∧ g < s + k ∧ y = E.Tb + E.cg g + 1)
        m m' ∧
      k' ≤ 94 * k + 11 := by
  have wbig := ok.wbig
  have hG := ok.G_le
  have fits := ok.fits
  unfold gnFillPhase
  mstep copyWordCell_spec c145
  mstep copyWordCell_spec (by vr_read c144)
  refine MemSpec.mono (MemSpec.countdown_const (c := 90) (GnFillInv E s k f m) (by omega)
    (fun i m' h ↦ ⟨by have := h.1; omega, h.2.1⟩)
    (fun j m' h ↦ gnFillStep ok dat c139 hsk cinj j m' h) (N := k)
    ⟨le_rfl, by vr_val, by rw [Nat.sub_self, Nat.add_zero]; vr_val, fun g a1 a2 ↦ by omega,
      FrameOn.update (FrameOn.update (FrameOn.refl _ _) (by omega) (Or.inl (by omega)))
        (by omega) (Or.inl (by omega))⟩) ?_
  rintro k' m' ⟨⟨-, -, -, done, fr⟩, hk⟩
  exact ⟨fun g a1 a2 ↦ done g a1 (by omega), fr, by omega⟩

end Fill

section Look

@[expose] public def gnOffBody : Stmt :=
  .seq (derefWordCell 163 0 166)
  (.seq (order74OpCells .add 167 130 166)
  (.seq (derefWordCell 167 0 166)
  (.seq (storeWordDeref 166 164 0)
  (.seq (addConstCell 163 163 1)
  (.seq (order74OpCells .add 164 164 129) (subConstCell 165 165 1))))))

public theorem gnOffBody_spec {w j a b Tb n1 t x : ℕ} {m : Mem w}
    (wbig : 256 ≤ 2 ^ w) (_la : 168 ≤ a) (lb : 168 ≤ b) (lt : 168 ≤ Tb)
    (_fa : a < 2 ^ w) (fb : b < 2 ^ w) (ft : Tb + t < 2 ^ w)
    (c165 : Holds m 165 (j + 1)) (c163 : Holds m 163 a) (c164 : Holds m 164 b)
    (c130 : Holds m 130 Tb) (c129 : Holds m 129 n1)
    (ca : Holds m a t) (ct : Holds m (Tb + t) x) :
    MemSpec gnOffBody m fun k m' ↦
      Holds m' 165 j ∧ Holds m' 163 (a + 1) ∧ Holds m' 164 (b + n1) ∧ Holds m' b x ∧
      FrameOn (fun y ↦ (163 ≤ y ∧ y < 168) ∨ y = b) m m' ∧ k ≤ 50 := by
  unfold gnOffBody
  mstep derefWordCell_spec (off := 0) (p := a) c163 (by vr_read ca)
  mstep order74AddCells_spec (a := Tb) (b := t) (by vr_read c130) (by cell_read)
  mstep derefWordCell_spec (off := 0) (p := Tb + t) (by cell_read) (by vr_read ct)
  mstep storeWordDeref_spec (off := 0) (p := b) (by cell_read) (by vr_read c164)
  mstep addConstCell_spec (a := a) (by vr_read c163)
  mstep order74AddCells_spec (a := b) (b := n1) (by vr_read c164) (by vr_read c129)
  mlast subConstCell_spec (a := j + 1) (by vr_read c165)
  exact ⟨by vr_val, by vr_val, by vr_val, by vr_val, by vr_frame, by omega⟩

@[expose] public def GnOffInv {w : ℕ} (n nB c oB g : ℕ) (nv1 tv : ℕ → ℕ) (m0 : Mem w) (j : ℕ)
    (m : Mem w) : Prop :=
  j ≤ 25 ∧ Holds m 165 j ∧ Holds m 163 (nB + 25 * c + (25 - j)) ∧
  Holds m 164 (oB + (25 - j) * (n + 1) + g) ∧
  (∀ o < 25 - j, Holds m (oB + o * (n + 1) + g) (tv (nv1 o))) ∧
  FrameOn (fun y ↦ (163 ≤ y ∧ y < 168) ∨ ∃ o < 25, y = oB + o * (n + 1) + g) m0 m

public theorem gnOffStep {w n nB c oB g Tb : ℕ} {nv1 tv : ℕ → ℕ} {m0 : Mem w}
    (wbig : 256 ≤ 2 ^ w) (l1 : 168 ≤ oB) (l2 : oB + 25 * (n + 1) ≤ nB)
    (l3 : nB + 25 * c + 25 ≤ Tb) (fits : Tb + n < 2 ^ w) (hg : g ≤ n)
    (c129 : Holds m0 129 (n + 1)) (c130 : Holds m0 130 Tb)
    (nbrD : ∀ o < 25, Holds m0 (nB + 25 * c + o) (nv1 o) ∧ nv1 o ≤ n)
    (tD : ∀ x ≤ n, Holds m0 (Tb + x) (tv x))
    (j : ℕ) (m : Mem w) (inv : GnOffInv n nB c oB g nv1 tv m0 (j + 1) m) :
    MemSpec gnOffBody m fun k m' ↦ GnOffInv n nB c oB g nv1 tv m0 j m' ∧ k ≤ 50 := by
  obtain ⟨hj, c165, c163, c164, done, frame⟩ := inv
  generalize ho : 25 - (j + 1) = o at c163 c164 done
  have ho25 : o < 25 := by omega
  have nj : 25 - j = o + 1 := by omega
  have off := gn_off_lt ho25 hg
  have rd : ∀ a v, a < 2 ^ w → (a < 163 ∨ (168 ≤ a ∧ a < oB) ∨ oB + 25 * (n + 1) ≤ a) →
      Holds m0 a v → Holds m a v := by
    intro a v fa ha h
    refine ldHolds_of_frame frame h fa fun hw ↦ ?_
    rcases hw with hw | ⟨o', ho', e⟩
    · omega
    · have := gn_off_lt ho' hg
      omega
  obtain ⟨nh, nle⟩ := nbrD o ho25
  refine MemSpec.mono (gnOffBody_spec (j := j) (a := nB + 25 * c + o)
    (b := oB + o * (n + 1) + g) (Tb := Tb) (n1 := n + 1) (t := nv1 o) (x := tv (nv1 o)) wbig
    (by omega) (by omega) (by omega) (by omega) (by omega) (by omega) c165 c163 c164
    (rd _ _ (by omega) (by omega) c130) (rd _ _ (by omega) (by omega) c129)
    (rd _ _ (by omega) (by omega) nh) (rd _ _ (by omega) (by omega) (tD _ nle))) ?_
  rintro k m' ⟨d165, d163, d164, dout, fr, cost⟩
  refine ⟨⟨by omega, d165, ?_, ?_, ?_, ?_⟩, cost⟩
  · rw [nj, show nB + 25 * c + (o + 1) = nB + 25 * c + o + 1 by omega]
    exact d163
  · rw [nj, show oB + (o + 1) * (n + 1) + g = oB + o * (n + 1) + g + (n + 1) by ring]
    exact d164
  · intro o' ho'
    rw [nj] at ho'
    by_cases e : o' = o
    · subst e
      exact dout
    · have old := done o' (by omega)
      have := gn_off_lt (show o' < 25 by omega) hg
      refine ldHolds_of_frame fr old (by omega) fun hw ↦ ?_
      rcases hw with hw | hw
      · omega
      · exact e (gn_addr_eq hg hg (by omega)).1
  · exact frame.trans (fr.mono fun y hy ↦ hy.elim Or.inl fun e ↦ Or.inr ⟨o, ho25, e⟩)

public theorem gnOffLoop_spec {w n nB c oB g Tb : ℕ} {nv1 tv : ℕ → ℕ} {m : Mem w}
    (wbig : 256 ≤ 2 ^ w) (l1 : 168 ≤ oB) (l2 : oB + 25 * (n + 1) ≤ nB)
    (l3 : nB + 25 * c + 25 ≤ Tb) (fits : Tb + n < 2 ^ w) (hg : g ≤ n)
    (c165 : Holds m 165 25) (c163 : Holds m 163 (nB + 25 * c)) (c164 : Holds m 164 (oB + g))
    (c129 : Holds m 129 (n + 1)) (c130 : Holds m 130 Tb)
    (nbrD : ∀ o < 25, Holds m (nB + 25 * c + o) (nv1 o) ∧ nv1 o ≤ n)
    (tD : ∀ x ≤ n, Holds m (Tb + x) (tv x)) :
    MemSpec (whileCell 165 gnOffBody) m fun k m' ↦
      (∀ o < 25, Holds m' (oB + o * (n + 1) + g) (tv (nv1 o))) ∧
      FrameOn (fun y ↦ (163 ≤ y ∧ y < 168) ∨ ∃ o < 25, y = oB + o * (n + 1) + g) m m' ∧
      k ≤ 1353 := by
  refine MemSpec.mono (MemSpec.countdown_const (c := 50) (GnOffInv n nB c oB g nv1 tv m)
    (by omega) (fun i m' h ↦ ⟨by have := h.1; omega, h.2.1⟩)
    (fun j m' h ↦ gnOffStep wbig l1 l2 l3 fits hg c129 c130 nbrD tD j m' h) (N := 25)
    ⟨le_rfl, c165, by rw [Nat.sub_self, Nat.add_zero]; exact c163,
      by rw [Nat.sub_self, Nat.zero_mul, Nat.add_zero]; exact c164, fun o ho ↦ by omega,
      FrameOn.refl _ _⟩) ?_
  rintro k m' ⟨⟨-, -, -, -, done, fr⟩, hk⟩
  exact ⟨fun o ho ↦ done o (by omega), fr, by omega⟩

@[expose] public def gnLookHead : Stmt :=
  .seq (order74OpCells .add 162 134 161)
  (.seq (derefWordCell 162 0 163)
  (.seq (order74OpCells .add 162 133 163)
  (.seq (derefWordCell 162 0 163)
  (.seq (order74OpCells .add 162 131 163)
  (.seq (derefWordCell 162 0 163)
  (.seq (bumpCell 163 132 163 25)
  (.seq (order74OpCells .add 164 137 161) (storeConstCell 25 165))))))))

public theorem gnLookHead_spec {w g gsB mB cB nB oB a u c : ℕ} {m : Mem w}
    (wbig : 256 ≤ 2 ^ w) (l1 : 192 ≤ gsB) (l2 : 192 ≤ mB) (l3 : 192 ≤ cB)
    (fa : gsB + g < 2 ^ w) (fb : mB + a < 2 ^ w) (fc : cB + u < 2 ^ w)
    (c161 : Holds m 161 g) (c134 : Holds m 134 gsB) (c133 : Holds m 133 mB)
    (c131 : Holds m 131 cB) (c132 : Holds m 132 nB) (c137 : Holds m 137 oB)
    (da : Holds m (gsB + g) a) (du : Holds m (mB + a) u) (dc : Holds m (cB + u) c) :
    MemSpec gnLookHead m fun k m' ↦
      Holds m' 163 (nB + 25 * c) ∧ Holds m' 164 (oB + g) ∧ Holds m' 165 25 ∧
      FrameOn (fun y ↦ 162 ≤ y ∧ y < 166) m m' ∧ k ≤ 90 := by
  unfold gnLookHead
  mstep order74AddCells_spec (a := gsB) (b := g) (by vr_read c134) (by vr_read c161)
  mstep derefWordCell_spec (off := 0) (p := gsB + g) (by cell_read) (by vr_read da)
  mstep order74AddCells_spec (a := mB) (b := a) (by vr_read c133) (by cell_read)
  mstep derefWordCell_spec (off := 0) (p := mB + a) (by cell_read) (by vr_read du)
  mstep order74AddCells_spec (a := cB) (b := u) (by vr_read c131) (by cell_read)
  mstep derefWordCell_spec (off := 0) (p := cB + u) (by cell_read) (by vr_read dc)
  mstep bumpCell_spec (a := nB) (b := c) (by vr_read c132) (by cell_read)
  mstep order74AddCells_spec (a := oB) (b := g) (by vr_read c137) (by vr_read c161)
  mlast storeConstCell_spec
  exact ⟨by vr_val, by vr_val, by vr_val, by vr_frame, by omega⟩

@[expose] public def gnLookTail : Stmt := .seq (addConstCell 161 161 1) (subConstCell 160 160 1)

@[expose] public def gnLookBody : Stmt :=
  .seq gnLookHead (.seq (whileCell 165 gnOffBody) gnLookTail)

@[expose] public def GnLookInv {w : ℕ} (E : GnEnv) (tv : ℕ → ℕ) (s k : ℕ) (m0 : Mem w) (j : ℕ)
    (m : Mem w) : Prop :=
  j ≤ k ∧ Holds m 160 j ∧ Holds m 161 (s + (k - j)) ∧
  (∀ g, s ≤ g → g < s + (k - j) → ∀ o < 25,
    Holds m (E.oB + o * (E.n + 1) + g) (tv (E.nv (E.cg g) o))) ∧
  FrameOn (fun y ↦ (160 ≤ y ∧ y < 168) ∨
    ∃ o < 25, ∃ g, s ≤ g ∧ g < s + k ∧ y = E.oB + o * (E.n + 1) + g) m0 m

public theorem gnLookStep {w : ℕ} {E : GnEnv} (ok : E.Ok w) {tv : ℕ → ℕ} {s k : ℕ}
    {m0 : Mem w} (dat : GnData E m0) (tD : ∀ x ≤ E.n, Holds m0 (E.Tb + x) (tv x))
    (hsk : s + k ≤ E.G) (j : ℕ) (m : Mem w) (inv : GnLookInv E tv s k m0 (j + 1) m) :
    MemSpec gnLookBody m fun k' m' ↦ GnLookInv E tv s k m0 j m' ∧ k' ≤ 1500 := by
  obtain ⟨hj, c160, c161, done, frame⟩ := inv
  generalize hg : s + (k - (j + 1)) = g at c161 done
  have hgk : g < s + k := by omega
  have gG : g < E.G := by omega
  have nj : s + (k - j) = g + 1 := by omega
  have cC := ok.cg_lt gG
  obtain ⟨wbig, hG, hC, hK, l1, l2, l3, l4, h1, h2, h3, h4, h5, h6, h7, fits, ga, mv, cv, nvle⟩ := ok
  have aN := ga g gG
  have uN := mv _ aN
  have rd : ∀ a v, (a < 160 ∨ (168 ≤ a ∧ a < E.oB) ∨
      (E.oB + 25 * (E.n + 1) ≤ a ∧ a ≤ E.Tb + E.n)) → Holds m0 a v → Holds m a v := by
    intro a v ha h
    refine ldHolds_of_frame frame h (by omega) fun hw ↦ ?_
    rcases hw with hw | ⟨o, ho, g', a1, a2, e⟩
    · omega
    · have := gn_off_lt ho (show g' ≤ E.n by omega)
      omega
  unfold gnLookBody
  refine MemSpec.bind (gnLookHead_spec (g := g) (a := E.ga g) (u := E.mv (E.ga g)) (c := E.cg g)
    (nB := E.nB) (oB := E.oB) wbig (by omega) (by omega) (by omega) (by omega) (by omega)
    (by omega) c161 (rd _ _ (by omega) dat.gsb) (rd _ _ (by omega) dat.mb)
    (rd _ _ (by omega) dat.cb) (rd _ _ (by omega) dat.nb) (rd _ _ (by omega) dat.ob)
    (rd _ _ (by omega) (dat.gs g gG)) (rd _ _ (by omega) (dat.mem _ aN))
    (rd _ _ (by omega) (dat.cell _ uN))) ?_
  rintro k1 m1 ⟨e163, e164, e165, fr1, cost1⟩
  have rd1 : ∀ a v, (a < 160 ∨ (168 ≤ a ∧ a < E.oB) ∨
      (E.oB + 25 * (E.n + 1) ≤ a ∧ a ≤ E.Tb + E.n)) → Holds m0 a v → Holds m1 a v :=
    fun a v ha h ↦ ldHolds_of_frame fr1 (rd a v ha h) (by omega) (by omega)
  refine MemSpec.bind (gnOffLoop_spec (n := E.n) (nB := E.nB) (c := E.cg g) (oB := E.oB) (g := g)
    (Tb := E.Tb) (nv1 := E.nv (E.cg g)) (tv := tv) wbig (by omega) (by omega) (by omega)
    (by omega) (by omega) e165 e163 e164 (rd1 _ _ (by omega) dat.n1) (rd1 _ _ (by omega) dat.tb)
    (fun o ho ↦ ⟨rd1 _ _ (by omega) (dat.nbr _ cC o ho), nvle _ cC o ho⟩)
    (fun x hx ↦ rd1 _ _ (by omega) (tD x hx))) ?_
  rintro k2 m2 ⟨outs, fr2, cost2⟩
  have r161 : Holds m2 161 g := ldHolds_of_frame fr2
    (ldHolds_of_frame fr1 c161 (by omega) (by omega)) (by omega) fun hw ↦ by
      rcases hw with hw | ⟨o, ho, e⟩
      · omega
      · omega
  have r160 : Holds m2 160 (j + 1) := ldHolds_of_frame fr2
    (ldHolds_of_frame fr1 c160 (by omega) (by omega)) (by omega) fun hw ↦ by
      rcases hw with hw | ⟨o, ho, e⟩
      · omega
      · omega
  unfold gnLookTail
  mstep addConstCell_spec (a := g) r161
  mlast subConstCell_spec (a := j + 1) (by vr_read r160)
  refine ⟨⟨by omega, by vr_val, by rw [nj]; vr_val, fun g' a1 a2 o ho ↦ ?_, ?_⟩, by omega⟩
  · rw [nj] at a2
    have off := gn_off_lt ho (show g' ≤ E.n by omega)
    by_cases e : g' = g
    · subst e
      have := outs o ho
      vr_read this
    · have old := done g' a1 (by omega) o ho
      have o1 := ldHolds_of_frame fr1 old (by omega) (by omega)
      have o2 : Holds m2 (E.oB + o * (E.n + 1) + g') (tv (E.nv (E.cg g') o)) :=
        ldHolds_of_frame fr2 o1 (by omega) fun hw ↦ by
          rcases hw with hw | ⟨o', ho', e'⟩
          · omega
          · exact e (gn_addr_eq (o := o) (o' := o') (show g' ≤ E.n by omega)
              (show g ≤ E.n by omega) (by omega)).2
      vr_read o2
  · refine FrameOn.trans frame (FrameOn.trans (fr1.mono fun y hy ↦ Or.inl (by omega))
      (FrameOn.trans (fr2.mono fun y hy ↦ ?_) ?_))
    · rcases hy with hy | ⟨o, ho, e⟩
      · exact Or.inl (by omega)
      · exact Or.inr ⟨o, ho, g, by omega, hgk, e⟩
    · exact FrameOn.update (FrameOn.update (FrameOn.refl _ _) (by omega) (Or.inl (by omega)))
        (by omega) (Or.inl (by omega))

@[expose] public def gnLookPhase : Stmt :=
  .seq (copyWordCell 145 160) (.seq (copyWordCell 144 161) (whileCell 160 gnLookBody))

public theorem gnLookPhase_spec {w : ℕ} {E : GnEnv} (ok : E.Ok w) {tv : ℕ → ℕ} {s k : ℕ}
    {m : Mem w} (dat : GnData E m) (tD : ∀ x ≤ E.n, Holds m (E.Tb + x) (tv x))
    (hsk : s + k ≤ E.G) (c144 : Holds m 144 s) (c145 : Holds m 145 k) :
    MemSpec gnLookPhase m fun k' m' ↦
      (∀ g, s ≤ g → g < s + k → ∀ o < 25,
        Holds m' (E.oB + o * (E.n + 1) + g) (tv (E.nv (E.cg g) o))) ∧
      FrameOn (fun y ↦ (160 ≤ y ∧ y < 168) ∨
        ∃ o < 25, ∃ g, s ≤ g ∧ g < s + k ∧ y = E.oB + o * (E.n + 1) + g) m m' ∧
      k' ≤ 1504 * k + 11 := by
  have wbig := ok.wbig
  have hG := ok.G_le
  have fits := ok.fits
  unfold gnLookPhase
  mstep copyWordCell_spec c145
  mstep copyWordCell_spec (by vr_read c144)
  refine MemSpec.mono (MemSpec.countdown_const (c := 1500) (GnLookInv E tv s k m) (by omega)
    (fun i m' h ↦ ⟨by have := h.1; omega, h.2.1⟩)
    (fun j m' h ↦ gnLookStep ok dat tD hsk j m' h) (N := k)
    ⟨le_rfl, by vr_val, by rw [Nat.sub_self, Nat.add_zero]; vr_val, fun g a1 a2 ↦ by omega,
      FrameOn.update (FrameOn.update (FrameOn.refl _ _) (by omega) (Or.inl (by omega)))
        (by omega) (Or.inl (by omega))⟩) ?_
  rintro k' m' ⟨⟨-, -, -, done, fr⟩, hk⟩
  exact ⟨fun g a1 a2 ↦ done g a1 (by omega), fr, by omega⟩

end Look

section Piece

@[expose] public def gnPieceHead : Stmt :=
  .seq (order74OpCells .add 146 135 143)
  (.seq (derefWordCell 146 0 144)
  (.seq (order74OpCells .add 146 136 143)
  (.seq (derefWordCell 146 0 145) (storeConstCell 1 139))))

public theorem gnPieceHead_spec {w p psB pcB s k : ℕ} {m : Mem w} (wbig : 256 ≤ 2 ^ w)
    (l1 : 192 ≤ psB) (l2 : 192 ≤ pcB) (f1 : psB + p < 2 ^ w) (f2 : pcB + p < 2 ^ w)
    (c143 : Holds m 143 p) (c135 : Holds m 135 psB) (c136 : Holds m 136 pcB)
    (ds : Holds m (psB + p) s) (dk : Holds m (pcB + p) k) :
    MemSpec gnPieceHead m fun k' m' ↦
      Holds m' 144 s ∧ Holds m' 145 k ∧ Holds m' 139 1 ∧
      FrameOn (fun y ↦ y = 139 ∨ (144 ≤ y ∧ y < 147)) m m' ∧ k' ≤ 31 := by
  unfold gnPieceHead
  mstep order74AddCells_spec (a := psB) (b := p) (by vr_read c135) (by vr_read c143)
  mstep derefWordCell_spec (off := 0) (p := psB + p) (by cell_read) (by vr_read ds)
  mstep order74AddCells_spec (a := pcB) (b := p) (by vr_read c136) (by vr_read c143)
  mstep derefWordCell_spec (off := 0) (p := pcB + p) (by cell_read) (by vr_read dk)
  mlast storeConstCell_spec
  exact ⟨by vr_val, by vr_val, by vr_val, by vr_frame, by omega⟩

@[expose] public def gnPieceTail : Stmt := .seq (addConstCell 143 143 1) (subConstCell 142 142 1)

@[expose] public def gnPieceBody : Stmt :=
  .seq gnPieceHead (.seq gnFillPhase (.seq gnLookPhase (.seq (storeConstCell 0 139)
    (.seq gnFillPhase gnPieceTail))))

public structure GnMath (E : GnEnv) (pg : ℕ → ℕ) (ans : ℕ → ℕ → ℕ) : Prop where
  range : ∀ p < E.K, ∀ g < E.G, (E.ps p ≤ g ∧ g < E.ps p + E.pc p ↔ pg g = p)
  succ : ∀ p < E.K, E.ps (p + 1) = E.ps p + E.pc p
  ps_le : ∀ p ≤ E.K, E.ps p ≤ E.G
  ps_zero : E.ps 0 = 0
  pg_lt : ∀ g < E.G, pg g < E.K
  cinj : ∀ g g', g < E.G → g' < E.G → pg g = pg g' → E.cg g = E.cg g' → g = g'
  value : ∀ g < E.G, ∀ o < 25,
    gnTv E.cg (E.ps (pg g)) (E.pc (pg g)) (E.nv (E.cg g) o) = ans g o

public theorem gnFillW_sub {w : ℕ} {E : GnEnv} (ok : E.Ok w) {s k : ℕ} (hsk : s + k ≤ E.G)
    {y : ℕ} (h : (150 ≤ y ∧ y < 155) ∨ ∃ g, s ≤ g ∧ g < s + k ∧ y = E.Tb + E.cg g + 1) :
    (150 ≤ y ∧ y < 155) ∨ (E.Tb < y ∧ y ≤ E.Tb + E.n) := by
  rcases h with h | ⟨g, a1, a2, rfl⟩
  · exact Or.inl h
  · have := ok.cg_lt (show g < E.G by omega)
    have := ok.Cc_le
    right
    omega

public theorem gnLookW_sub {E : GnEnv} {s k : ℕ} (hsk : s + k ≤ E.G) (hG : E.G ≤ E.n) {y : ℕ}
    (h : (160 ≤ y ∧ y < 168) ∨
      ∃ o < 25, ∃ g, s ≤ g ∧ g < s + k ∧ y = E.oB + o * (E.n + 1) + g) :
    (160 ≤ y ∧ y < 168) ∨ (E.oB ≤ y ∧ y < E.oB + 25 * (E.n + 1)) := by
  rcases h with h | ⟨o, ho, g, a1, a2, rfl⟩
  · exact Or.inl h
  · have := gn_off_lt ho (show g ≤ E.n by omega)
    right
    omega

@[expose] public def GnPieceInv {w : ℕ} (E : GnEnv) (pg : ℕ → ℕ) (ans : ℕ → ℕ → ℕ)
    (m0 : Mem w) (j : ℕ) (m : Mem w) : Prop :=
  j ≤ E.K ∧ Holds m 142 j ∧ Holds m 143 (E.K - j) ∧ (∀ x ≤ E.n, Holds m (E.Tb + x) 0) ∧
  (∀ g < E.G, pg g < E.K - j → ∀ o < 25, Holds m (E.oB + o * (E.n + 1) + g) (ans g o)) ∧
  FrameOn (GnW E) m0 m

public theorem gnPieceStep {w : ℕ} {E : GnEnv} (ok : E.Ok w) {pg : ℕ → ℕ} {ans : ℕ → ℕ → ℕ}
    (M : GnMath E pg ans) {m0 : Mem w} (dat : GnData E m0) (j : ℕ) (m : Mem w)
    (inv : GnPieceInv E pg ans m0 (j + 1) m) :
    MemSpec gnPieceBody m fun k m' ↦ GnPieceInv E pg ans m0 j m' ∧
      k + 4 + (100 * j + 1700 * (E.G - E.ps (E.K - j))) ≤
        100 * (j + 1) + 1700 * (E.G - E.ps (E.K - (j + 1))) := by
  obtain ⟨hj, c142, c143, tz, done, frame⟩ := inv
  generalize hp : E.K - (j + 1) = p at c143 done ⊢
  have pK : p < E.K := by omega
  have np : E.K - j = p + 1 := by omega
  rw [np]
  have d0 : GnData E m := dat.of_frame ok frame fun y h ↦ h
  have ps1 := M.succ p pK
  have sk : E.ps p + E.pc p ≤ E.G := by rw [← ps1]; exact M.ps_le _ (by omega)
  have cinj : ∀ a b, E.ps p ≤ a → a < E.ps p + E.pc p → E.ps p ≤ b → b < E.ps p + E.pc p →
      E.cg a = E.cg b → a = b := fun a b a1 a2 b1 b2 e ↦
    M.cinj a b (by omega) (by omega)
      (((M.range p pK a (by omega)).mp ⟨a1, a2⟩).trans
        ((M.range p pK b (by omega)).mp ⟨b1, b2⟩).symm) e
  obtain ⟨wbig, hG, hC, hK, l1, l2, l3, l4, h1, h2, h3, h4, h5, h6, h7, fits, -, -, -, -⟩ := id ok
  unfold gnPieceBody

  refine MemSpec.bind (gnPieceHead_spec (p := p) wbig l3 l4 (by omega) (by omega) c143 d0.psb
    d0.pcb (d0.ps p pK) (d0.pc p pK)) ?_
  rintro k1 m1 ⟨e144, e145, e139, fr1, cost1⟩
  have d1 : GnData E m1 := d0.of_frame ok fr1 fun y h ↦ by unfold GnW; omega

  refine MemSpec.bind (gnFillPhase_spec ok d1 e139 e144 e145 sk cinj) ?_
  rintro k2 m2 ⟨filled, fr2, cost2⟩
  have fr2' := fr2.mono fun y h ↦ gnFillW_sub ok sk h
  have d2 : GnData E m2 := d1.of_frame ok fr2' fun y h ↦ by unfold GnW; omega
  have tv2 : ∀ x ≤ E.n, Holds m2 (E.Tb + x) (gnTv E.cg (E.ps p) (E.pc p) x) := by
    intro x hx
    by_cases ex : ∃ g, E.ps p ≤ g ∧ g < E.ps p + E.pc p ∧ x = E.cg g + 1
    · obtain ⟨g, a1, a2, rfl⟩ := ex
      rw [gnTv_eq cinj a1 a2, ← Nat.add_assoc]
      have := filled g a1 a2
      rwa [Nat.mul_one] at this
    · rw [gnTv_none fun g a1 a2 e ↦ ex ⟨g, a1, a2, e⟩]
      have t1 : Holds m1 (E.Tb + x) 0 := ldHolds_of_frame fr1 (tz x hx) (by omega) (by omega)
      refine ldHolds_of_frame fr2 t1 (by omega) fun hw ↦ ?_
      rcases hw with hw | ⟨g, a1, a2, e⟩
      · omega
      · exact ex ⟨g, a1, a2, by omega⟩
  have r144 : Holds m2 144 (E.ps p) := ldHolds_of_frame fr2' e144 (by omega) (by omega)
  have r145 : Holds m2 145 (E.pc p) := ldHolds_of_frame fr2' e145 (by omega) (by omega)

  refine MemSpec.bind (gnLookPhase_spec ok d2 tv2 sk r144 r145) ?_
  rintro k3 m3 ⟨looked, fr3, cost3⟩
  have fr3' := fr3.mono fun y h ↦ gnLookW_sub sk hG h
  have d3 : GnData E m3 := d2.of_frame ok fr3' fun y h ↦ by unfold GnW; omega

  refine MemSpec.bind (storeConstCell_spec (k := 0) (dst := 139) (by omega) (by omega)) ?_
  rintro k4 m4 ⟨rfl, rfl⟩
  have fr4 : FrameOn (fun y ↦ y = 139) m3 (cellUpdate m3 139 (.word (BitVec.ofNat w 0))) :=
    (FrameOn.refl _ _).update (by omega) rfl
  have d4 := d3.of_frame ok fr4 fun y h ↦ by unfold GnW; omega
  have s144 := ldHolds_of_frame fr4 (ldHolds_of_frame fr3' r144 (by omega) (by omega))
    (by omega) (by omega)
  have s145 := ldHolds_of_frame fr4 (ldHolds_of_frame fr3' r145 (by omega) (by omega))
    (by omega) (by omega)
  refine MemSpec.bind (gnFillPhase_spec (f := 0) ok d4 (by vr_val) s144 s145 sk cinj) ?_
  rintro k5 m5 ⟨cleared, fr5, cost5⟩
  have fr5' := fr5.mono fun y h ↦ gnFillW_sub ok sk h
  have carry : ∀ a v, a < 139 ∨ (139 < a ∧ a < 144) ∨ (147 ≤ a ∧ a < 150) ∨
      (155 ≤ a ∧ a < 160) →
      Holds m a v → Holds m5 a v := fun a v ha h ↦
    ldHolds_of_frame fr5' (ldHolds_of_frame fr4 (ldHolds_of_frame fr3'
      (ldHolds_of_frame fr2' (ldHolds_of_frame fr1 h (by omega) (by omega)) (by omega)
        (by omega)) (by omega) (by omega)) (by omega) (by omega)) (by omega) (by omega)
  have r142 : Holds m5 142 (j + 1) := carry _ _ (by omega) c142
  have r143 : Holds m5 143 p := carry _ _ (by omega) c143

  unfold gnPieceTail
  mstep addConstCell_spec (a := p) r143
  mlast subConstCell_spec (a := j + 1) (by vr_read r142)
  refine ⟨⟨by omega, by vr_val, by vr_val, fun x hx ↦ ?_, fun g hg hpg o ho ↦ ?_, ?_⟩, by omega⟩
  ·
    have t5 : Holds m5 (E.Tb + x) 0 := by
      by_cases ex : ∃ g, E.ps p ≤ g ∧ g < E.ps p + E.pc p ∧ x = E.cg g + 1
      · obtain ⟨g, a1, a2, rfl⟩ := ex
        rw [← Nat.add_assoc]
        have := cleared g a1 a2
        rwa [Nat.mul_zero] at this
      · have t2 := tv2 x hx
        rw [gnTv_none fun g a1 a2 e ↦ ex ⟨g, a1, a2, e⟩] at t2
        have t4 := ldHolds_of_frame fr4 (ldHolds_of_frame fr3' t2 (by omega) (by omega))
          (by omega) (by omega)
        refine ldHolds_of_frame fr5 t4 (by omega) fun hw ↦ ?_
        rcases hw with hw | ⟨g, a1, a2, e⟩
        · omega
        · exact ex ⟨g, a1, a2, by omega⟩
    vr_read t5
  ·
    have off := gn_off_lt ho (show g ≤ E.n by omega)
    have h3' : Holds m3 (E.oB + o * (E.n + 1) + g) (ans g o) := by
      by_cases e : pg g = p
      · obtain ⟨a1, a2⟩ := (M.range p pK g hg).mpr e
        have v := M.value g hg o ho
        rw [e] at v
        rw [← v]
        exact looked g a1 a2 o ho
      · have h0 := done g hg (by omega) o ho
        have h2' := ldHolds_of_frame fr2' (ldHolds_of_frame fr1 h0 (by omega) (by omega))
          (by omega) (by omega)
        refine ldHolds_of_frame fr3 h2' (by omega) fun hw ↦ ?_
        rcases hw with hw | ⟨o', ho', g', a1, a2, e'⟩
        · omega
        · have := gn_off_lt ho' (show g' ≤ E.n by omega)
          have eq := (gn_addr_eq (o := o) (o' := o') (show g ≤ E.n by omega)
            (show g' ≤ E.n by omega) (by omega)).2
          subst eq
          exact e ((M.range p pK g hg).mp ⟨a1, a2⟩)
    have h5 := ldHolds_of_frame fr5' (ldHolds_of_frame fr4 h3' (by omega) (by omega))
      (by omega) (by omega)
    vr_read h5
  · refine frame.trans (FrameOn.trans (fr1.mono fun y h ↦ by unfold GnW; omega)
      (FrameOn.trans (fr2'.mono fun y h ↦ by unfold GnW; omega)
      (FrameOn.trans (fr3'.mono fun y h ↦ by unfold GnW; omega)
      (FrameOn.trans (fr4.mono fun y h ↦ by unfold GnW; omega)
      (FrameOn.trans (fr5'.mono fun y h ↦ by unfold GnW; omega) ?_)))))
    exact FrameOn.update (FrameOn.update (FrameOn.refl _ _) (by omega) (by unfold GnW; omega))
      (by omega) (by unfold GnW; omega)

public theorem gnPieceLoop_spec {w : ℕ} {E : GnEnv} (ok : E.Ok w) {pg : ℕ → ℕ}
    {ans : ℕ → ℕ → ℕ} (M : GnMath E pg ans) {m : Mem w} (dat : GnData E m)
    (tz : ∀ x ≤ E.n, Holds m (E.Tb + x) 0) (c142 : Holds m 142 E.K) (c143 : Holds m 143 0) :
    MemSpec (whileCell 142 gnPieceBody) m fun k m' ↦
      (∀ g < E.G, ∀ o < 25, Holds m' (E.oB + o * (E.n + 1) + g) (ans g o)) ∧
      FrameOn (GnW E) m m' ∧ k ≤ 100 * E.K + 1700 * E.G + 3 := by
  have wbig := ok.wbig
  have hK := ok.K_le
  have fits := ok.fits
  refine MemSpec.mono (MemSpec.whileCell (G := ℕ) (GnPieceInv E pg ans m) id
    (fun j ↦ 100 * j + 1700 * (E.G - E.ps (E.K - j))) (by omega)
    (fun j m' h ↦ ⟨_, h.2.1⟩) ?_ (g := E.K)
    ⟨le_rfl, c142, by rw [Nat.sub_self]; exact c143, tz, fun g hg h ↦ by omega,
      FrameOn.refl _ _⟩) ?_
  · intro j m' v hI hv hz
    cases j with
    | zero =>
      exfalso
      apply hz
      have e := Value.word.inj (Option.some.inj (hv.symm.trans hI.2.1))
      rw [e]
      rfl
    | succ j =>
      exact MemSpec.mono (gnPieceStep ok M dat j m' hI) fun k m'' h ↦
        ⟨j, h.1, Nat.lt_succ_self j, h.2⟩
  · rintro k m' ⟨j, ⟨hj, c, -, -, done, fr⟩, hzero, hk⟩
    have j0 : j = 0 := by
      by_contra pos
      have e := Value.word.inj (Option.some.inj (c.symm.trans hzero))
      exact ofNat_word_ne_zero (Nat.pos_of_ne_zero pos) (by omega) e
    subst j0
    refine ⟨fun g hg o ho ↦ done g hg (by rw [Nat.sub_zero]; exact M.pg_lt g hg) o ho, fr, ?_⟩
    have := M.ps_zero
    simp only [Nat.sub_self] at hk
    rw [this] at hk
    omega

@[expose] public def gnPieces : Stmt :=
  .seq (copyWordCell dir74Pieces 142) (.seq (storeConstCell 0 143) (whileCell 142 gnPieceBody))

public theorem gnPieces_spec {w : ℕ} {E : GnEnv} (ok : E.Ok w) {pg : ℕ → ℕ}
    {ans : ℕ → ℕ → ℕ} (M : GnMath E pg ans) {m : Mem w} (dat : GnData E m)
    (tz : ∀ x ≤ E.n, Holds m (E.Tb + x) 0) (c204 : Holds m dir74Pieces E.K) :
    MemSpec gnPieces m fun k m' ↦
      (∀ g < E.G, ∀ o < 25, Holds m' (E.oB + o * (E.n + 1) + g) (ans g o)) ∧
      FrameOn (GnW E) m m' ∧ k ≤ 100 * E.K + 1700 * E.G + 10 := by
  have wbig := ok.wbig
  have fits := ok.fits
  have h7 := ok.nB_hi
  have h6 := ok.cB_hi
  have h5 := ok.oB_hi
  have h1 := ok.mB_hi
  have l1 := ok.mB_lo
  have hP : dir74Pieces = 204 := rfl
  unfold gnPieces
  mstep copyWordCell_spec c204
  mstep storeConstCell_spec
  have fr0 : FrameOn (GnW E) m (cellUpdate (cellUpdate m 142 (.word (BitVec.ofNat w E.K))) 143
      (.word (BitVec.ofNat w 0))) :=
    FrameOn.update (FrameOn.update (FrameOn.refl _ _) (by omega) (by unfold GnW; omega))
      (by omega) (by unfold GnW; omega)
  refine MemSpec.mono (gnPieceLoop_spec ok M (dat.of_frame ok fr0 fun y h ↦ h)
    (fun x hx ↦ by have := tz x hx; vr_read this) (by vr_val) (by vr_val)) ?_
  rintro k m' ⟨res, fr, hk⟩
  exact ⟨res, fr0.trans fr, by omega⟩

end Piece

section Main

@[expose] public noncomputable def gnEnv74 {n : ℕ} (L : StaticData74 n) (D : CellDict74 n) :
    GnEnv where
  n := n
  G := L.G
  K := L.count
  Cc := D.C
  Tb := segBase n 27 + 13 * (n + 1)
  cB := bfsPrivate74 n + bp74CellOf n
  nB := bfsPrivate74 n + bp74Nbr n
  mB := regionBase n .staticData + stVec n 3
  gsB := regionBase n .staticData + stVec n 17
  psB := regionBase n .staticData + stVec n 15
  pcB := regionBase n .staticData + stVec n 16
  oB := regionBase n .staticData + stVec n 19
  ga := gnGs L
  mv := gnMem L
  cv := gnCv D
  ps := gnS L
  pc := gnK L
  nv := gnNv D

public theorem gn_layout (n : ℕ) :
    segBase n 27 = 27 * seg n ∧ 28 * seg n ≤ 2 ^ wordWidth 96 n ∧
      regionBase n .staticData = 3 * seg n ∧ regionBase n .bfsWork = 4 * seg n ∧
      100 * (n + 1) + 1000 ≤ seg n ∧ 256 ≤ 2 ^ wordWidth 96 n ∧
      bfsPrivate74 n = regionBase n .bfsWork + 16 + 2 * (n + 1) ∧
      bp74Nbr n = 32 + 4 * (n + 1) ∧ bp74CellOf n = 32 := by
  obtain ⟨hR, h28, bB, -, -⟩ := ld_layout n
  obtain ⟨-, -, bS, -, -⟩ := static74_bases n
  have q := quadratic_le_seg n
  have sq : 100 * (n + 1) + 1000 ≤ seg n := by nlinarith
  refine ⟨hR, h28, bS, bB, sq, by omega, rfl, ?_, rfl⟩
  unfold bp74Nbr bp74Vert bp74Size bp74Start bp74CellOf
  ring

public theorem gnEnv74_ok {n Δ : ℕ} {point : Fin n → ℝ × ℝ} {L : StaticData74 n}
    {D : CellDict74 n} (hv : L.Valid point Δ) (hD : D.Valid point) :
    (gnEnv74 L D).Ok (wordWidth 96 n) := by
  obtain ⟨hR, h28, bS, bB, sq, wb, hP, hNb, hCo⟩ := gn_layout n
  have eT : (gnEnv74 L D).Tb = segBase n 27 + 13 * (n + 1) := rfl
  have eC : (gnEnv74 L D).cB = bfsPrivate74 n + bp74CellOf n := rfl
  have eN : (gnEnv74 L D).nB = bfsPrivate74 n + bp74Nbr n := rfl
  have eM : (gnEnv74 L D).mB = regionBase n .staticData + (16 + 3 * (n + 1)) := rfl
  have eG : (gnEnv74 L D).gsB = regionBase n .staticData + (16 + 17 * (n + 1)) := rfl
  have eP : (gnEnv74 L D).psB = regionBase n .staticData + (16 + 15 * (n + 1)) := rfl
  have eQ : (gnEnv74 L D).pcB = regionBase n .staticData + (16 + 16 * (n + 1)) := rfl
  have eO : (gnEnv74 L D).oB = regionBase n .staticData + (16 + 19 * (n + 1)) := rfl
  have en : (gnEnv74 L D).n = n := rfl
  refine ⟨wb, hv.G_le, hD.C_le, hv.count_le, by omega, by omega, by omega, by omega, by omega,
    by omega, by omega, by omega, by omega, by omega, by omega, by omega, ?_, ?_, ?_, ?_⟩
  · intro g hg
    obtain ⟨u, -, h, -⟩ := gn_rep hv ⟨g, hg⟩
    exact h
  · intro i hi
    show gnMem L i < n
    rw [show i = ((⟨i, hi⟩ : Fin n) : ℕ) from rfl, gnMem, gn_finExt]
    exact Fin.isLt _
  · intro v hv'
    show gnCv D v < D.C
    rw [show v = ((⟨v, hv'⟩ : Fin n) : ℕ) from rfl, gnCv, gn_finExt]
    exact Fin.isLt _
  · intro c hc o ho
    show gnNv D c o ≤ n
    have hc : c < D.C := hc
    rw [gnNv, dite_eq_left hc]
    exact (D.nbr_le _ _).trans hD.C_le

public theorem gnEnv74_math {n Δ : ℕ} {point : Fin n → ℝ × ℝ} {L : StaticData74 n}
    {D : CellDict74 n} (hv : L.Valid point Δ) (hD : D.Valid point) :
    GnMath (gnEnv74 L D) (gnPg L) (gnAns L point) where
  range _ _ _ hg := gn_range hv hg
  succ p _ := gnS_succ p
  ps_le p _ := gnS_le p
  ps_zero := gnS_zero
  pg_lt g hg := gnPg_lt hv ⟨g, hg⟩
  cinj _ _ hg hg' hp hc := gn_cinj hv hD hg hg' hp hc
  value g hg o _ := by
    have := gn_value hv hD ⟨g, hg⟩ o
    show gnTv (gnCg L D) (gnS L (gnPg L g)) (gnK L (gnPg L g)) (gnNv D (gnCg L D g) o) =
      gnAns L point g o
    rw [gnAns, dite_eq_left (show g < L.G from hg)]
    exact this

@[expose] public def gnSetup : Stmt :=
  .seq (addConstCell 128 (dir74Base .staticData) 16)
  (.seq (addConstCell 129 dir74N 1)
  (.seq (storeConstCell 0 130)
  (.seq (bumpCell 130 130 dir74Seg 27)
  (.seq (bumpCell 130 130 129 13)
  (.seq (addConstCell 131 (dir74Base .bfsWork) 48)
  (.seq (bumpCell 131 131 129 2)
  (.seq (bumpCell 132 131 129 4)
  (.seq (bumpCell 133 128 129 3)
  (.seq (bumpCell 134 128 129 17)
  (.seq (bumpCell 135 128 129 15)
  (.seq (bumpCell 136 128 129 16)
  (.seq (bumpCell 137 128 129 19) (storeConstCell 0 138)))))))))))))

public theorem gnSetup_spec {n Δ : ℕ} {m : Mem (wordWidth 96 n)} (dir : Dir74 m n Δ) :
    MemSpec gnSetup m fun k m' ↦
      Holds m' 129 (n + 1) ∧ Holds m' 130 (segBase n 27 + 13 * (n + 1)) ∧
      Holds m' 131 (bfsPrivate74 n + bp74CellOf n) ∧ Holds m' 132 (bfsPrivate74 n + bp74Nbr n) ∧
      Holds m' 133 (regionBase n .staticData + stVec n 3) ∧
      Holds m' 134 (regionBase n .staticData + stVec n 17) ∧
      Holds m' 135 (regionBase n .staticData + stVec n 15) ∧
      Holds m' 136 (regionBase n .staticData + stVec n 16) ∧
      Holds m' 137 (regionBase n .staticData + stVec n 19) ∧ Holds m' 138 0 ∧
      FrameOn (fun y ↦ 128 ≤ y ∧ y < 139) m m' ∧ k ≤ 210 := by
  obtain ⟨hR, h28, bS, bB, sq, wb, hP, hNb, hCo⟩ := gn_layout n
  have hN : dir74N = 193 := rfl
  have hSg : dir74Seg = 195 := rfl
  have hS : dir74Base .staticData = 227 := rfl
  have hB : dir74Base .bfsWork = 228 := rfl
  obtain ⟨dN, -, dSg, -, dB⟩ := id dir
  have dSt := dB .staticData
  have dBf := dB .bfsWork
  unfold gnSetup
  mstep addConstCell_spec (a := regionBase n .staticData) (by vr_read dSt)
  mstep addConstCell_spec (a := n) (by vr_read dN)
  mstep storeConstCell_spec
  mstep bumpCell_spec (a := 0) (b := seg n) (by cell_read) (by vr_read dSg)
  mstep bumpCell_spec (a := 0 + 27 * seg n) (b := n + 1) (by cell_read) (by cell_read)
  mstep addConstCell_spec (a := regionBase n .bfsWork) (by vr_read dBf)
  mstep bumpCell_spec (a := regionBase n .bfsWork + 48) (b := n + 1) (by cell_read)
    (by cell_read)
  mstep bumpCell_spec (a := regionBase n .bfsWork + 48 + 2 * (n + 1)) (b := n + 1)
    (by cell_read) (by cell_read)
  mstep bumpCell_spec (a := regionBase n .staticData + 16) (b := n + 1) (by cell_read)
    (by cell_read)
  mstep bumpCell_spec (a := regionBase n .staticData + 16) (b := n + 1) (by cell_read)
    (by cell_read)
  mstep bumpCell_spec (a := regionBase n .staticData + 16) (b := n + 1) (by cell_read)
    (by cell_read)
  mstep bumpCell_spec (a := regionBase n .staticData + 16) (b := n + 1) (by cell_read)
    (by cell_read)
  mstep bumpCell_spec (a := regionBase n .staticData + 16) (b := n + 1) (by cell_read)
    (by cell_read)
  mlast storeConstCell_spec
  unfold stVec
  exact ⟨by vr_val, by vr_val, by vr_val, by vr_val, by vr_val, by vr_val, by vr_val, by vr_val,
    by vr_val, by vr_val, by vr_frame, by omega⟩

public theorem gnData74 {n Δ : ℕ} {point : Fin n → ℝ × ℝ} {L : StaticData74 n}
    {D : CellDict74 n} {m m' : Mem (wordWidth 96 n)} (hv : L.Valid point Δ)
    (hD : D.Valid point) (st : Ldd74StaticAt m L) (dict : BfsDictAt m D)
    (fr : FrameOn (fun y ↦ 128 ≤ y ∧ y < 139) m m')
    (c129 : Holds m' 129 (n + 1)) (c130 : Holds m' 130 (segBase n 27 + 13 * (n + 1)))
    (c131 : Holds m' 131 (bfsPrivate74 n + bp74CellOf n))
    (c132 : Holds m' 132 (bfsPrivate74 n + bp74Nbr n))
    (c133 : Holds m' 133 (regionBase n .staticData + stVec n 3))
    (c134 : Holds m' 134 (regionBase n .staticData + stVec n 17))
    (c135 : Holds m' 135 (regionBase n .staticData + stVec n 15))
    (c136 : Holds m' 136 (regionBase n .staticData + stVec n 16))
    (c137 : Holds m' 137 (regionBase n .staticData + stVec n 19)) (c138 : Holds m' 138 0) :
    GnData (gnEnv74 L D) m' := by
  obtain ⟨hR, h28, bS, bB, sq, wb, hP, hNb, hCo⟩ := gn_layout n
  have cK := hv.count_le
  have cG := hv.G_le
  have cC := hD.C_le
  have rd : ∀ a v, 256 ≤ a → a < 2 ^ wordWidth 96 n → Holds m a v → Holds m' a v :=
    fun a v h1 h2 h ↦ ldHolds_of_frame fr h h2 (by omega)
  refine ⟨c129, c130, c131, c132, c133, c134, c135, c136, c137, c138, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · intro g hg
    show Holds m' (regionBase n .staticData + stVec n 17 + g) (gnGs L g)
    rw [show gnGs L g = L.groupStart ⟨g, hg⟩ from gn_finExt _ ⟨g, hg⟩]
    have : g < n := lt_of_lt_of_le hg cG
    exact rd (regionBase n .staticData + stVec n 17 + g) _ (by unfold stVec; omega)
      (by unfold stVec; omega) (st.grpStart ⟨g, hg⟩)
  · intro i hi
    show Holds m' (regionBase n .staticData + stVec n 3 + i) (gnMem L i)
    rw [show gnMem L i = L.member ⟨i, hi⟩ from gn_finExt _ ⟨i, hi⟩]
    have : i < n := hi
    exact rd (regionBase n .staticData + stVec n 3 + i) _ (by unfold stVec; omega)
      (by unfold stVec; omega) (st.member ⟨i, hi⟩)
  · intro v hv'
    show Holds m' (bfsPrivate74 n + bp74CellOf n + v) (gnCv D v)
    rw [show gnCv D v = D.cellOf ⟨v, hv'⟩ from gn_finExt _ ⟨v, hv'⟩]
    have : v < n := hv'
    exact rd (bfsPrivate74 n + bp74CellOf n + v) _ (by omega) (by omega) (dict.cellOf ⟨v, hv'⟩)
  · intro c hc o ho
    show Holds m' (bfsPrivate74 n + bp74Nbr n + 25 * c + o) (gnNv D c o)
    have hc : c < D.C := hc
    rw [gnNv, dite_eq_left hc]
    exact rd (bfsPrivate74 n + bp74Nbr n + 25 * c + o) _ (by omega) (by omega)
      (dict.nbr ⟨c, hc⟩ ⟨o, ho⟩)
  · intro p hp
    show Holds m' (regionBase n .staticData + stVec n 15 + p) (gnS L p)
    rw [← gn_pieceGrpStart hv ⟨p, hp⟩]
    have : p < n := lt_of_lt_of_le hp cK
    exact rd (regionBase n .staticData + stVec n 15 + p) _ (by unfold stVec; omega)
      (by unfold stVec; omega) (st.pGrpStart ⟨p, hp⟩)
  · intro p hp
    show Holds m' (regionBase n .staticData + stVec n 16 + p) (gnK L p)
    rw [← gn_pieceGrpCount hv ⟨p, hp⟩]
    have : p < n := lt_of_lt_of_le hp cK
    exact rd (regionBase n .staticData + stVec n 16 + p) _ (by unfold stVec; omega)
      (by unfold stVec; omega) (st.pGrpCount ⟨p, hp⟩)

@[expose] public def Ldd74GrpNbrFrame (n : ℕ) (x : ℕ) : Prop :=
  (128 ≤ x ∧ x < 192) ∨
    (regionBase n .staticData + stVec n 19 ≤ x ∧ x < regionBase n .staticData + stVec n 44) ∨
    (segBase n 27 + 13 * (n + 1) ≤ x ∧ x < segBase n 27 + 14 * (n + 1))

public theorem Ldd74StaticAt.of_grpNbrFrame {n Δ : ℕ} {point : Fin n → ℝ × ℝ}
    {L : StaticData74 n} {m m' : Mem (wordWidth 96 n)} (hv : L.Valid point Δ)
    (h : Ldd74StaticAt m L) (fr : FrameOn (Ldd74GrpNbrFrame n) m m') : Ldd74StaticAt m' L := by
  obtain ⟨hR, h28, bS, bB, sq, wb, hP, hNb, hCo⟩ := gn_layout n
  have cK := hv.count_le
  have cB := hv.B_le
  have cG := hv.G_le
  have rd : ∀ k i v, k < 19 → i ≤ n →
      Holds m (regionBase n .staticData + stVec n k + i) v →
      Holds m' (regionBase n .staticData + stVec n k + i) v := by
    intro k i v hk hi hh
    have : k * (n + 1) ≤ 18 * (n + 1) := Nat.mul_le_mul_right _ (by omega)
    refine ldHolds_of_frame fr hh (by unfold stVec; omega) ?_
    unfold Ldd74GrpNbrFrame stVec
    omega
  have rdD : ∀ a v, 204 ≤ a → a < 207 → Holds m a v → Holds m' a v := fun a v h1 h2 hh ↦
    ldHolds_of_frame fr hh (by omega) (by unfold Ldd74GrpNbrFrame; omega)
  have e1 : dir74Pieces = 204 := rfl
  have e2 : dir74Bd = 205 := rfl
  have e3 : dir74Groups = 206 := rfl
  exact ⟨fun v ↦ rd 1 v _ (by omega) v.isLt.le (h.pieceOf v),
    fun v ↦ rd 2 v _ (by omega) v.isLt.le (h.bdIdx v),
    fun i ↦ rd 3 i _ (by omega) i.isLt.le (h.member i),
    fun v ↦ rd 4 v _ (by omega) v.isLt.le (h.memberPos v),
    fun v ↦ rd 5 v _ (by omega) v.isLt.le (h.grpOf v),
    fun i ↦ rd 6 i _ (by omega) (by have := i.isLt; omega) (h.bdList i),
    fun p ↦ rd 7 p _ (by omega) (by have := p.isLt; omega) (h.pStart p),
    fun p ↦ rd 8 p _ (by omega) (by have := p.isLt; omega) (h.pSize p),
    fun p ↦ rd 9 p _ (by omega) (by have := p.isLt; omega) (h.pRep p),
    fun p ↦ rd 10 p _ (by omega) (by have := p.isLt; omega) (h.pRepIdx p),
    fun p ↦ rd 13 p _ (by omega) (by have := p.isLt; omega) (h.pBdStart p),
    fun p ↦ rd 14 p _ (by omega) (by have := p.isLt; omega) (h.pBdCount p),
    fun p ↦ rd 15 p _ (by omega) (by have := p.isLt; omega) (h.pGrpStart p),
    fun p ↦ rd 16 p _ (by omega) (by have := p.isLt; omega) (h.pGrpCount p),
    fun g ↦ rd 17 g _ (by omega) (by have := g.isLt; omega) (h.grpStart g),
    fun g ↦ rd 18 g _ (by omega) (by have := g.isLt; omega) (h.grpSize g),
    rdD _ _ (by omega) (by omega) h.pieces, rdD _ _ (by omega) (by omega) h.bdCount,
    rdD _ _ (by omega) (by omega) h.groups⟩

@[expose] public def ldd74GrpNbr : Stmt := .seq gnSetup (.seq gnClear gnPieces)

public theorem ldd74GrpNbr_spec {n : ℕ} {ctx : Section74Context n} {m : Mem (wordWidth 96 n)}
    {L : StaticData74 n} (dir : Dir74 m n ctx.Δ) (hv : L.Valid ctx.point ctx.Δ)
    (st : Ldd74StaticAt m L) (ready : BfsReady74 ctx.point m) :
    MemSpec ldd74GrpNbr m fun k m' ↦
      (∀ (g : Fin L.G) (o : Fin 25), Holds m' (regionBase n .staticData + stVec n (19 + o) + g)
        (L.groupNeighbour ctx.point g o)) ∧
      Ldd74StaticAt m' L ∧ BfsReady74 ctx.point m' ∧ Dir74 m' n ctx.Δ ∧
      FrameOn (Ldd74GrpNbrFrame n) m m' ∧ k ≤ 1900 * (n + 1) + 300 := by
  obtain ⟨D, hD, dict⟩ := id ready
  have ok := gnEnv74_ok hv hD
  have M := gnEnv74_math hv hD
  obtain ⟨hR, h28, bS, bB, sq, wb, hP, hNb, hCo⟩ := gn_layout n
  have eT : (gnEnv74 L D).Tb = segBase n 27 + 13 * (n + 1) := rfl
  have eO : (gnEnv74 L D).oB = regionBase n .staticData + (16 + 19 * (n + 1)) := rfl
  have en : (gnEnv74 L D).n = n := rfl
  have eK : (gnEnv74 L D).K = L.count := rfl
  have eG : (gnEnv74 L D).G = L.G := rfl
  have cK := hv.count_le
  have cG := hv.G_le
  have st74 := static74Cells_eq n
  have bst := bp74Static_eq n
  unfold ldd74GrpNbr
  refine MemSpec.bind (gnSetup_spec dir) ?_
  rintro k1 m1 ⟨s129, s130, s131, s132, s133, s134, s135, s136, s137, s138, fr1, cost1⟩
  have d1 := gnData74 hv hD st dict fr1 s129 s130 s131 s132 s133 s134 s135 s136 s137 s138
  refine MemSpec.bind (gnClear_spec ok d1) ?_
  rintro k2 m2 ⟨tz, fr2, cost2⟩
  have d2 := d1.of_frame ok fr2 fun y h ↦ by unfold GnW; omega
  have hPc : dir74Pieces = 204 := rfl
  have c204 : Holds m2 dir74Pieces (gnEnv74 L D).K :=
    ldHolds_of_frame fr2 (ldHolds_of_frame fr1 st.pieces (by omega) (by omega)) (by omega)
      (by omega)
  refine MemSpec.mono (gnPieces_spec ok M d2 tz c204) ?_
  rintro k3 m3 ⟨res, fr3, cost3⟩
  have frAll : FrameOn (Ldd74GrpNbrFrame n) m m3 :=
    (fr1.mono fun y h ↦ by unfold Ldd74GrpNbrFrame; omega).trans
      ((fr2.mono fun y h ↦ by unfold Ldd74GrpNbrFrame stVec; omega).trans
        (fr3.mono fun y h ↦ by unfold GnW at h; unfold Ldd74GrpNbrFrame stVec; omega))
  refine ⟨fun g o ↦ ?_, Ldd74StaticAt.of_grpNbrFrame hv st frAll,
    BfsReady74.of_same ⟨D, hD, dict⟩ (frAll.same fun x h1 h2 ↦ by
      unfold Ldd74GrpNbrFrame stVec; omega),
    tbDir74_of_frame dir frAll (by omega) (fun i hi ↦ by unfold Ldd74GrpNbrFrame stVec; omega),
    frAll, by omega⟩
  have r := res g g.isLt o o.isLt
  have e1 : regionBase n .staticData + stVec n (19 + (o : ℕ)) + (g : ℕ) =
      (gnEnv74 L D).oB + (o : ℕ) * ((gnEnv74 L D).n + 1) + g := by
    rw [eO, en]
    unfold stVec
    ring
  have e2 : gnAns L ctx.point g o = L.groupNeighbour ctx.point g o := by
    rw [gnAns, dite_eq_left g.isLt]
  rw [e1, ← e2]
  exact r

end Main

end BaselineAudit
#print axioms BaselineAudit.gn_finExt
#print axioms BaselineAudit.tbLt_succ_d
#print axioms BaselineAudit.gn_rep
#print axioms BaselineAudit.gnPg_mono
#print axioms BaselineAudit.gnPg_of
#print axioms BaselineAudit.gnPg_lt
#print axioms BaselineAudit.gn_pieceGrpStart
#print axioms BaselineAudit.gn_pieceGrpCount
#print axioms BaselineAudit.gnS_succ
#print axioms BaselineAudit.gnS_le
#print axioms BaselineAudit.gnS_zero
#print axioms BaselineAudit.gn_range
#print axioms BaselineAudit.gn_cinj
#print axioms BaselineAudit.gnTv_eq
#print axioms BaselineAudit.gnTv_none
#print axioms BaselineAudit.gn_nbr_succ
#print axioms BaselineAudit.gn_value
#print axioms BaselineAudit.gn_off_lt
#print axioms BaselineAudit.gn_addr_eq
#print axioms BaselineAudit.GnEnv.Ok.cg_lt
#print axioms BaselineAudit.GnData.of_frame
#print axioms BaselineAudit.gnClrStep
#print axioms BaselineAudit.gnClrLoop_spec
#print axioms BaselineAudit.gnClear_spec
#print axioms BaselineAudit.gnFillBody_spec
#print axioms BaselineAudit.gnFillStep
#print axioms BaselineAudit.gnFillPhase_spec
#print axioms BaselineAudit.gnOffBody_spec
#print axioms BaselineAudit.gnOffStep
#print axioms BaselineAudit.gnOffLoop_spec
#print axioms BaselineAudit.gnLookHead_spec
#print axioms BaselineAudit.gnLookStep
#print axioms BaselineAudit.gnLookPhase_spec
#print axioms BaselineAudit.gnPieceHead_spec
#print axioms BaselineAudit.gnFillW_sub
#print axioms BaselineAudit.gnLookW_sub
#print axioms BaselineAudit.gnPieceStep
#print axioms BaselineAudit.gnPieceLoop_spec
#print axioms BaselineAudit.gnPieces_spec
#print axioms BaselineAudit.gn_layout
#print axioms BaselineAudit.gnEnv74_ok
#print axioms BaselineAudit.gnEnv74_math
#print axioms BaselineAudit.gnSetup_spec
#print axioms BaselineAudit.gnData74
#print axioms BaselineAudit.Ldd74StaticAt.of_grpNbrFrame
#print axioms BaselineAudit.ldd74GrpNbr_spec
