module

public import BaselineSpec
public import Layout74Audit
public import Section74PaperContextAudit
public import Section74CentersAudit
public import Section74ReportingAudit
public import GridTypedQueryRoutingAudit
public import Order74SortAudit
public import InputRelocateRamAudit
import all GeometryAudit

namespace BaselineAudit
open UDG.Ram

public abbrev Holds {w : ℕ} (m : Mem w) (a v : ℕ) : Prop :=
  m (BitVec.ofNat w a) = some (.word (BitVec.ofNat w v))

public theorem Holds.of_same {w lo hi a v : ℕ} {m m' : Mem w} (h : Holds m a v)
    (s : Same lo hi m m') (fa : a < 2 ^ w) (la : lo ≤ a) (ua : a < hi) : Holds m' a v :=
  (s.read fa la ua).trans h

namespace Section74Context

variable {n : ℕ}

@[expose] public noncomputable def ofInput (point : UDG.Spec.Input n) (E Δ : ℕ) :
    Section74Context n :=
  ofPoints (fun v ↦ halfCoordinates (point v)) E Δ

public theorem ofInput_graph (point : UDG.Spec.Input n) (E Δ : ℕ) :
    (ofInput point E Δ).graph = UDG.Spec.unitDiskGraph point := by
  change thresholdGraph (fun v ↦ halfCoordinates (point v)) 1 = _
  rw [thresholdGraph_half]
  ext u v
  exact Iff.rfl

public theorem ofInput_paper (point : UDG.Spec.Input n) (E Δ : ℕ) :
    ofInput point E Δ =
      ofPoints (ofInput point E Δ).point (ofInput point E Δ).E (ofInput point E Δ).Δ :=
  rfl

end Section74Context

public structure StaticData74 (n : ℕ) where
  count : ℕ
  pieceOf : Fin n → Fin count
  rep : Fin count → Fin n
  B : ℕ
  bdAt : Fin B → Fin n

  member : Fin n ≃ Fin n
  G : ℕ
  grpOf : Fin n → Fin G

namespace StaticData74

variable {n : ℕ} (L : StaticData74 n)

@[expose] public def bd : Finset (Fin n) := Finset.univ.image L.bdAt

@[expose] public def piece (p : Fin L.count) : Finset (Fin n) :=
  Finset.univ.filter (L.pieceOf · = p)

@[expose] public noncomputable def ecc (G : SimpleGraph (Fin n)) (v : Fin n) : ℕ :=
  Finset.univ.sup (G.dist v)

@[expose] public noncomputable def eP (G : SimpleGraph (Fin n)) (p : Fin L.count) : ℕ :=
  ecc G (L.rep p)

@[expose] public noncomputable def E (G : SimpleGraph (Fin n)) : ℕ := L.bd.sup (ecc G)

@[expose] public def Large (A : ℕ) (p : Fin L.count) : Prop := A ≤ (L.piece p).card

@[expose] public def Retained (G : SimpleGraph (Fin n)) (Δ : ℕ) (p : Fin L.count) : Prop :=
  L.E G < L.eP G p + Δ

public structure Valid (point : Fin n → ℝ × ℝ) (Δ : ℕ) : Prop where

  connected : (thresholdGraph point 1).Connected
  bd_inj : Function.Injective L.bdAt

  bd_sorted : Monotone (L.pieceOf ∘ L.bdAt)
  rep_mem : ∀ p, L.pieceOf (L.rep p) = p
  rep_bd : ∀ p, L.rep p ∈ L.bd

  closed : ∀ s, s ∉ L.bd → ∀ w, (thresholdGraph point 1).Adj s w → L.pieceOf w = L.pieceOf s

  close : ∀ s, (thresholdGraph point 1).dist (L.rep (L.pieceOf s)) s ≤ Δ
  grp_spec : ∀ u v, L.grpOf u = L.grpOf v ↔
    L.pieceOf u = L.pieceOf v ∧ halfUnitCell (point u) = halfUnitCell (point v)

  grp_surj : Function.Surjective L.grpOf
  grp_sorted : Monotone (L.grpOf ∘ L.member)
  grp_piece : ∀ u v, L.grpOf u ≤ L.grpOf v → L.pieceOf u ≤ L.pieceOf v
  member_sorted : ∀ i j, i < j → L.grpOf (L.member i) = L.grpOf (L.member j) →
    L.member i < L.member j

@[expose] public noncomputable def bdIndexSucc (v : Fin n) : ℕ :=
  open Classical in
  if h : ∃ i : Fin L.B, L.bdAt i = v then (Classical.choose h).val + 1 else 0

@[expose] public def pieceStart (p : Fin L.count) : ℕ :=
  (Finset.univ.filter fun v ↦ L.pieceOf v < p).card

@[expose] public def pieceBdStart (p : Fin L.count) : ℕ :=
  (Finset.univ.filter fun i : Fin L.B ↦ L.pieceOf (L.bdAt i) < p).card

@[expose] public def pieceBdCount (p : Fin L.count) : ℕ :=
  (Finset.univ.filter fun i : Fin L.B ↦ L.pieceOf (L.bdAt i) = p).card

@[expose] public def pieceGrpStart (p : Fin L.count) : ℕ :=
  (Finset.univ.filter fun g : Fin L.G ↦ ∃ v, L.grpOf v = g ∧ L.pieceOf v < p).card

@[expose] public def pieceGrpCount (p : Fin L.count) : ℕ :=
  (Finset.univ.filter fun g : Fin L.G ↦ ∃ v, L.grpOf v = g ∧ L.pieceOf v = p).card

@[expose] public def groupStart (g : Fin L.G) : ℕ :=
  (Finset.univ.filter fun v ↦ L.grpOf v < g).card

@[expose] public def groupSize (g : Fin L.G) : ℕ :=
  (Finset.univ.filter fun v ↦ L.grpOf v = g).card

@[expose] public noncomputable def largeCount (G : SimpleGraph (Fin n)) (Δ : ℕ) : ℕ :=
  (Finset.univ.filter fun p : Fin L.count ↦
    Δ ^ 2 ≤ (L.piece p).card ∧ L.E G < L.eP G p + Δ).card

end StaticData74

@[expose] public def gridOffsetCell (cell : ℤ × ℤ) (o : ℕ) : ℤ × ℤ :=
  (cell.1 + ((o / 5 : ℕ) : ℤ) - 2, cell.2 + ((o % 5 : ℕ) : ℤ) - 2)

namespace StaticData74

variable {n : ℕ} (L : StaticData74 n)

@[expose] public noncomputable def groupNeighbour (point : Fin n → ℝ × ℝ) (g : Fin L.G)
    (o : ℕ) : ℕ :=
  open Classical in
  if h : ∃ v : Fin n, ∃ u : Fin n, L.grpOf u = g ∧ L.pieceOf v = L.pieceOf u ∧
      halfUnitCell (point v) = gridOffsetCell (halfUnitCell (point u)) o
  then (L.grpOf (Classical.choose h) : ℕ) + 1 else 0

@[expose] public noncomputable def pieceFlags (ctx : Section74Context n) (p : Fin L.count) : ℕ :=
  (if ctx.Δ ^ 2 ≤ (L.piece p).card then 1 else 0) +
    2 * (if L.E ctx.graph < L.eP ctx.graph p + ctx.Δ then 1 else 0)

end StaticData74

namespace StaticData74

variable {n : ℕ} (L : StaticData74 n)

public theorem mem_bd {v : Fin n} : v ∈ L.bd ↔ ∃ i, L.bdAt i = v := by
  simp [bd]

public theorem mem_piece {v : Fin n} {p : Fin L.count} : v ∈ L.piece p ↔ L.pieceOf v = p := by
  simp [piece]

public theorem bdIndexSucc_bdAt (inj : Function.Injective L.bdAt) (i : Fin L.B) :
    L.bdIndexSucc (L.bdAt i) = (i : ℕ) + 1 := by
  unfold bdIndexSucc
  split_ifs with h
  · rw [inj (Classical.choose_spec h)]
  · exact absurd ⟨i, rfl⟩ h

public theorem bdIndexSucc_of_not_mem {v : Fin n} (hv : v ∉ L.bd) : L.bdIndexSucc v = 0 := by
  unfold bdIndexSucc
  split_ifs with h
  · exact absurd ((L.mem_bd).mpr h) hv
  · rfl

public theorem bdIndexSucc_pos_iff {v : Fin n} : 0 < L.bdIndexSucc v ↔ v ∈ L.bd := by
  constructor
  · intro pos
    by_contra hv
    rw [L.bdIndexSucc_of_not_mem hv] at pos
    exact lt_irrefl 0 pos
  · intro hv
    unfold bdIndexSucc
    split_ifs with h
    · omega
    · exact absurd ((L.mem_bd).mp hv) h

public theorem mem_select_boundary (P : Finset (Fin n)) {v : Fin n} :
    v ∈ CenterClass.select P L.bd .boundary ↔ v ∈ P ∧ 0 < L.bdIndexSucc v := by
  simp only [CenterClass.select, Finset.mem_inter, L.bdIndexSucc_pos_iff]

public theorem mem_select_interior (P : Finset (Fin n)) {v : Fin n} :
    v ∈ CenterClass.select P L.bd .interior ↔ v ∈ P ∧ L.bdIndexSucc v = 0 := by
  simp only [CenterClass.select, Finset.mem_sdiff, ← L.bdIndexSucc_pos_iff]
  constructor <;> rintro ⟨a, b⟩ <;> exact ⟨a, by omega⟩

public theorem dist_le_ecc (G : SimpleGraph (Fin n)) (v t : Fin n) : G.dist v t ≤ ecc G v :=
  Finset.le_sup (f := G.dist v) (Finset.mem_univ t)

public theorem eP_le_E (G : SimpleGraph (Fin n)) (rep_bd : ∀ p, L.rep p ∈ L.bd)
    (p : Fin L.count) : L.eP G p ≤ L.E G :=
  Finset.le_sup (f := ecc G) (rep_bd p)

public theorem pieceFlags_large (ctx : Section74Context n) (p : Fin L.count) :
    L.pieceFlags ctx p % 2 = 1 ↔ L.Large (ctx.Δ ^ 2) p := by
  unfold pieceFlags Large
  by_cases a : ctx.Δ ^ 2 ≤ (L.piece p).card <;>
    by_cases b : L.E ctx.graph < L.eP ctx.graph p + ctx.Δ <;> simp [a, b]

public theorem pieceFlags_retained (ctx : Section74Context n) (p : Fin L.count) :
    L.pieceFlags ctx p / 2 = 1 ↔ L.Retained ctx.graph ctx.Δ p := by
  unfold pieceFlags Retained
  by_cases a : ctx.Δ ^ 2 ≤ (L.piece p).card <;>
    by_cases b : L.E ctx.graph < L.eP ctx.graph p + ctx.Δ <;> simp [a, b]

variable {L}

public theorem Valid.count_le {point : Fin n → ℝ × ℝ} {Δ : ℕ} (h : L.Valid point Δ) :
    L.count ≤ n := by
  simpa using Fintype.card_le_of_surjective L.pieceOf (fun p ↦ ⟨L.rep p, h.rep_mem p⟩)

public theorem Valid.B_le {point : Fin n → ℝ × ℝ} {Δ : ℕ} (h : L.Valid point Δ) : L.B ≤ n := by
  simpa using Fintype.card_le_of_injective L.bdAt h.bd_inj

public theorem Valid.G_le {point : Fin n → ℝ × ℝ} {Δ : ℕ} (h : L.Valid point Δ) : L.G ≤ n := by
  simpa using Fintype.card_le_of_surjective L.grpOf h.grp_surj

public theorem Valid.rep_index {point : Fin n → ℝ × ℝ} {Δ : ℕ} (h : L.Valid point Δ)
    (p : Fin L.count) :
    ∃ i : Fin L.B, L.bdIndexSucc (L.rep p) = (i : ℕ) + 1 ∧ L.bdAt i = L.rep p := by
  obtain ⟨i, hi⟩ := (L.mem_bd).mp (h.rep_bd p)
  exact ⟨i, by rw [← hi, L.bdIndexSucc_bdAt h.bd_inj], hi⟩

public theorem Valid.groupNeighbour_eq {point : Fin n → ℝ × ℝ} {Δ : ℕ} (h : L.Valid point Δ)
    {g : Fin L.G} {o : ℕ} {u v : Fin n} (hu : L.grpOf u = g) (hp : L.pieceOf v = L.pieceOf u)
    (hc : halfUnitCell (point v) = gridOffsetCell (halfUnitCell (point u)) o) :
    L.groupNeighbour point g o = (L.grpOf v : ℕ) + 1 := by
  have ex : ∃ v : Fin n, ∃ u : Fin n, L.grpOf u = g ∧ L.pieceOf v = L.pieceOf u ∧
      halfUnitCell (point v) = gridOffsetCell (halfUnitCell (point u)) o := ⟨v, u, hu, hp, hc⟩
  unfold groupNeighbour
  split
  next hh =>
    obtain ⟨u', hu', hp', hc'⟩ := Classical.choose_spec hh
    obtain ⟨pu, cu⟩ := (h.grp_spec u' u).mp (hu'.trans hu.symm)
    have same : L.grpOf (Classical.choose hh) = L.grpOf v :=
      (h.grp_spec _ v).mpr ⟨by rw [hp', hp, pu], by rw [hc', hc, cu]⟩
    rw [same]
  next hh => exact absurd ex hh

public theorem groupNeighbour_eq_zero {point : Fin n → ℝ × ℝ} {g : Fin L.G} {o : ℕ}
    (none : ¬ ∃ v : Fin n, ∃ u : Fin n, L.grpOf u = g ∧ L.pieceOf v = L.pieceOf u ∧
      halfUnitCell (point v) = gridOffsetCell (halfUnitCell (point u)) o) :
    L.groupNeighbour point g o = 0 := by
  unfold groupNeighbour
  split
  next hh => exact absurd hh none
  next => rfl

end StaticData74

public theorem gridOffsetCell_mem (cell : ℤ × ℤ) {o : ℕ} (ho : o < 25) :
    gridOffsetCell cell o ∈ gridCandidateTargetCells cell := by
  unfold gridCandidateTargetCells gridOffsetCell
  refine Finset.mem_image.mpr ⟨(o / 5, o % 5), ?_, rfl⟩
  exact Finset.mem_product.mpr ⟨Finset.mem_range.mpr (by omega), Finset.mem_range.mpr (by omega)⟩

public theorem exists_gridOffsetCell {cell c : ℤ × ℤ} (mem : c ∈ gridCandidateTargetCells cell) :
    ∃ o < 25, gridOffsetCell cell o = c := by
  unfold gridCandidateTargetCells at mem
  obtain ⟨⟨a, b⟩, hab, rfl⟩ := Finset.mem_image.mp mem
  obtain ⟨ha, hb⟩ := Finset.mem_product.mp hab
  have ha' : a < 5 := Finset.mem_range.mp ha
  have hb' : b < 5 := Finset.mem_range.mp hb
  refine ⟨5 * a + b, by omega, ?_⟩
  unfold gridOffsetCell
  rw [show (5 * a + b) / 5 = a by omega, show (5 * a + b) % 5 = b by omega]

public theorem mem_relevantFinset_nat {V : Type*} [Fintype V] (d : V → ℕ) (eP Δ : ℕ) (x : V) :
    x ∈ relevantFinset d eP Δ ↔ eP ≤ d x + 2 * Δ := by
  simp only [relevantFinset, Finset.mem_filter, Finset.mem_univ, true_and]
  omega

@[expose] public def stVec (n k : ℕ) : ℕ := 16 + k * (n + 1)

@[expose] public def stD (n : ℕ) : ℕ := 16 + 44 * (n + 1)

@[expose] public def stL (n : ℕ) : ℕ := stD n + n * n

@[expose] public def stO (n : ℕ) : ℕ := stL n + n * n

@[expose] public def static74Cells (n : ℕ) : ℕ := stO n + n * (n + 1)

public theorem static74_layout (n : ℕ) :
    16 ≤ stVec n 0 ∧ (∀ k, stVec n k + (n + 1) = stVec n (k + 1)) ∧ stVec n 44 = stD n ∧
      stD n + n * n = stL n ∧ stL n + n * n = stO n ∧ stO n + n * (n + 1) = static74Cells n := by
  refine ⟨by unfold stVec; omega, fun k ↦ ?_, by unfold stVec stD; rfl, rfl, rfl, rfl⟩
  unfold stVec
  ring

public theorem static74Cells_eq (n : ℕ) : static74Cells n = 3 * n ^ 2 + 45 * n + 60 := by
  unfold static74Cells stO stL stD
  ring

public theorem static74Cells_le (n : ℕ) : static74Cells n ≤ 15 * (n + 2) ^ 2 := by
  rw [static74Cells_eq]
  nlinarith

public theorem static74Cells_le_seg (n : ℕ) : static74Cells n ≤ seg n :=
  (static74Cells_le n).trans
    ((Nat.mul_le_mul_right _ (by norm_num : 15 ≤ 512)).trans (quadratic_le_seg n))

public theorem stVec_lt {n k i : ℕ} (hk : k < 44) (hi : i ≤ n) :
    stVec n k + i < static74Cells n := by
  have : k * (n + 1) ≤ 43 * (n + 1) := Nat.mul_le_mul_right _ (by omega)
  unfold stVec static74Cells stO stL stD
  omega

public theorem stD_cell_lt {n i t : ℕ} (hi : i < n) (ht : t < n) :
    stD n + i * n + t < static74Cells n := by
  have h1 : (i + 1) * n ≤ n * n := Nat.mul_le_mul_right _ hi
  have h2 : (i + 1) * n = i * n + n := by ring
  unfold static74Cells stO stL
  omega

public theorem stL_cell_lt {n i q : ℕ} (hi : i < n) (hq : q < n) :
    stL n + i * n + q < static74Cells n := by
  have h1 : (i + 1) * n ≤ n * n := Nat.mul_le_mul_right _ hi
  have h2 : (i + 1) * n = i * n + n := by ring
  unfold static74Cells stO
  omega

public theorem stO_cell_lt {n i r : ℕ} (hi : i < n) (hr : r ≤ n) :
    stO n + i * (n + 1) + r < static74Cells n := by
  have h1 : (i + 1) * (n + 1) ≤ n * (n + 1) := Nat.mul_le_mul_right _ hi
  have h2 : (i + 1) * (n + 1) = i * (n + 1) + (n + 1) := by ring
  unfold static74Cells
  omega

public theorem static74_bases (n : ℕ) :
    regionBase n .input = seg n ∧ regionBase n .table = 2 * seg n ∧
      regionBase n .staticData = 3 * seg n ∧ regionBase n .bfsWork = 4 * seg n ∧
      regionBase n .labels = 5 * seg n := by
  simp [regionBase, segBase, Region74.index]

public theorem static74_fits (n : ℕ) : regionBase n .bfsWork + seg n ≤ 2 ^ wordWidth 96 n := by
  have fit := segments_fit n
  obtain ⟨-, -, -, b, -⟩ := static74_bases n
  omega

public theorem static74_cell_lt {n off : ℕ} (h : off < static74Cells n) :
    regionBase n .staticData + off < regionBase n .bfsWork := by
  have cap := static74Cells_le_seg n
  obtain ⟨-, -, s, b, -⟩ := static74_bases n
  omega

@[expose] public def dir74Width : ℕ := 197

@[expose] public def dir74Rho : ℕ := 198

@[expose] public def dir74A : ℕ := 199

@[expose] public def dir74Bits : ℕ := 200

@[expose] public def dir74E : ℕ := 201

@[expose] public def dir74R0 : ℕ := 202

@[expose] public def dir74Rounds : ℕ := 203

@[expose] public def dir74Pieces : ℕ := 204

@[expose] public def dir74Bd : ℕ := 205

@[expose] public def dir74Groups : ℕ := 206

@[expose] public def dir74Large : ℕ := 207

@[expose] public def dir74Ans : ℕ := 208

@[expose] public def dir74Small : ℕ := 209

@[expose] public def smallFlag74 (n Δ : ℕ) : ℕ := if 24 * Nat.clog 2 (n + 2) < Δ then 0 else 1

public theorem dir74Static_cells :
    low74Dir < dir74Width ∧ dir74Delta < dir74Width ∧ dir74Width < dir74Rho ∧
      dir74Rho < dir74A ∧ dir74A < dir74Bits ∧ dir74Bits < dir74E ∧ dir74E < dir74R0 ∧
      dir74R0 < dir74Rounds ∧ dir74Rounds < dir74Pieces ∧ dir74Pieces < dir74Bd ∧
      dir74Bd < dir74Groups ∧ dir74Groups < dir74Large ∧ dir74Large < dir74Ans ∧
      dir74Ans < dir74Small ∧ dir74Small < 224 := by
  decide

public structure Dir74Static {w : ℕ} (m : Mem w) {n : ℕ} (ctx : Section74Context n)
    (L : StaticData74 n) : Prop where
  dir : Dir74 m n ctx.Δ
  width : Holds m dir74Width (wordWidth 96 n)
  rho : Holds m dir74Rho (ctx.Δ ^ 2)
  A : Holds m dir74A (ctx.Δ ^ 2)
  bits : Holds m dir74Bits ((5 * ctx.Δ + 1) * (73 * n))
  E : Holds m dir74E ctx.E
  r0 : Holds m dir74R0 (ctx.E - 4 * ctx.Δ)
  rounds : Holds m dir74Rounds ctx.activeRounds
  pieces : Holds m dir74Pieces L.count
  bdCount : Holds m dir74Bd L.B
  groups : Holds m dir74Groups L.G
  large : Holds m dir74Large (L.largeCount ctx.graph ctx.Δ)
  small : Holds m dir74Small (smallFlag74 n ctx.Δ)

public structure Static74 {w : ℕ} (m : Mem w) {n : ℕ} (ctx : Section74Context n)
    (L : StaticData74 n) : Prop where

  paper : ctx = Section74Context.ofPoints ctx.point ctx.E ctx.Δ
  dirs : Dir74Static m ctx L
  valid : L.Valid ctx.point ctx.Δ

  E_eq : ctx.E = L.E ctx.graph

  input : InputAt m (regionBase n .input) ctx.point
  kind : ∀ v : Fin n, Holds m (regionBase n .staticData + stVec n 0 + v) (ctx.kind v)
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
  pEcc : ∀ p : Fin L.count,
    Holds m (regionBase n .staticData + stVec n 11 + p) (L.eP ctx.graph p)
  pFlags : ∀ p : Fin L.count,
    Holds m (regionBase n .staticData + stVec n 12 + p) (L.pieceFlags ctx p)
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
  grpNbr : ∀ (g : Fin L.G) (o : Fin 25),
    Holds m (regionBase n .staticData + stVec n (19 + o) + g) (L.groupNeighbour ctx.point g o)

  dist : ∀ (i : Fin L.B) (t : Fin n),
    Holds m (regionBase n .staticData + stD n + (i : ℕ) * n + t) (ctx.graph.dist (L.bdAt i) t)

  byDist : ∀ i : Fin L.B, ∃ ord : List ℕ,
    IsStableOrder (fun t ↦ if h : t < n then ctx.graph.dist (L.bdAt i) ⟨t, h⟩ else 0) n ord ∧
    ∀ q (h : q < ord.length), Holds m (regionBase n .staticData + stL n + (i : ℕ) * n + q) ord[q]

  layer : ∀ (i : Fin L.B) (r : ℕ), r ≤ n →
    Holds m (regionBase n .staticData + stO n + (i : ℕ) * (n + 1) + r)
      (Finset.univ.filter fun t ↦ ctx.graph.dist (L.bdAt i) t < r).card

namespace Static74

variable {w : ℕ} {m : Mem w} {n : ℕ} {ctx : Section74Context n} {L : StaticData74 n}

public theorem kind_eq (h : Static74 m ctx L) : ctx.kind = pointKind ctx.point :=
  congrArg Section74Context.kind h.paper

public theorem sigma_eq (h : Static74 m ctx L) : ctx.σ = 36 :=
  congrArg Section74Context.σ h.paper

public theorem sizes (h : Static74 m ctx L) : L.count ≤ n ∧ L.B ≤ n ∧ L.G ≤ n :=
  ⟨h.valid.count_le, h.valid.B_le, h.valid.G_le⟩

public theorem read_kind (h : Static74 m ctx L) (v : Fin n) :
    Holds m (regionBase n .staticData + stVec n 0 + v) (pointKind ctx.point v) ∧
      pointKind ctx.point v < 36 := by
  refine ⟨?_, pointKind_lt _ v⟩
  have := h.kind v
  rwa [h.kind_eq] at this

public theorem read_bdIdx (h : Static74 m ctx L) (v : Fin n) :
    Holds m (regionBase n .staticData + stVec n 2 + v) (L.bdIndexSucc v) ∧
      (v ∈ L.bd ↔ 0 < L.bdIndexSucc v) :=
  ⟨h.bdIdx v, L.bdIndexSucc_pos_iff.symm⟩

public theorem read_repRow (h : Static74 m ctx L) (p : Fin L.count) :
    ∃ i : Fin L.B, Holds m (regionBase n .staticData + stVec n 10 + p) i ∧
      L.bdAt i = L.rep p ∧
      ∀ t : Fin n, Holds m (regionBase n .staticData + stD n + (i : ℕ) * n + t)
        (ctx.graph.dist (L.rep p) t) := by
  obtain ⟨i, hi, at_i⟩ := h.valid.rep_index p
  refine ⟨i, ?_, at_i, fun t ↦ ?_⟩
  · have := h.pRepIdx p
    rwa [hi, Nat.add_sub_cancel] at this
  · have := h.dist i t
    rwa [at_i] at this

public theorem read_relevant (h : Static74 m ctx L) (p : Fin L.count) :
    ∃ i : Fin L.B, Holds m (regionBase n .staticData + stVec n 10 + p) i ∧
      Holds m (regionBase n .staticData + stVec n 11 + p) (L.eP ctx.graph p) ∧
      ∀ x : Fin n, Holds m (regionBase n .staticData + stD n + (i : ℕ) * n + x)
          (ctx.graph.dist (L.rep p) x) ∧
        (x ∈ relevantFinset (ctx.graph.dist (L.rep p)) (L.eP ctx.graph p) ctx.Δ ↔
          L.eP ctx.graph p ≤ ctx.graph.dist (L.rep p) x + 2 * ctx.Δ) := by
  obtain ⟨i, idx, -, row⟩ := h.read_repRow p
  exact ⟨i, idx, h.pEcc p, fun x ↦ ⟨row x, mem_relevantFinset_nat _ _ _ x⟩⟩

public theorem read_pFlags (h : Static74 m ctx L) (p : Fin L.count) :
    Holds m (regionBase n .staticData + stVec n 12 + p) (L.pieceFlags ctx p) ∧
      (L.pieceFlags ctx p % 2 = 1 ↔ L.Large (ctx.Δ ^ 2) p) ∧
      (L.pieceFlags ctx p / 2 = 1 ↔ L.Retained ctx.graph ctx.Δ p) :=
  ⟨h.pFlags p, L.pieceFlags_large ctx p, L.pieceFlags_retained ctx p⟩

public theorem E_spec (h : Static74 m ctx L) :
    ctx.E = L.E ctx.graph ∧ (∀ p, L.eP ctx.graph p ≤ ctx.E) ∧
      ∀ p t, ctx.graph.dist (L.rep p) t ≤ L.eP ctx.graph p :=
  ⟨h.E_eq, fun p ↦ h.E_eq ▸ L.eP_le_E ctx.graph h.valid.rep_bd p,
    fun p t ↦ StaticData74.dist_le_ecc ctx.graph (L.rep p) t⟩

public theorem bits_eq (h : Static74 m ctx L) :
    (5 * ctx.Δ + 1) * (73 * n) = ctx.rounds * ((2 * ctx.σ + 1) * n) := by
  rw [h.sigma_eq]
  rfl

public theorem of_same {m' : Mem w} (h : Static74 m ctx L) (fits : regionBase n .bfsWork ≤ 2 ^ w)
    (dir : Same low74Dir cstackBase m m')
    (inp : Same (regionBase n .input) (regionBase n .table) m m')
    (st : Same (regionBase n .staticData) (regionBase n .bfsWork) m m') : Static74 m' ctx L := by
  obtain ⟨bI, bT, bS, bB, -⟩ := static74_bases n
  have low := low_le_seg n
  have two : 2 * n + 2 ≤ seg n := by
    have q := quadratic_le_seg n
    nlinarith
  obtain ⟨cN, bN, gN⟩ := h.sizes
  have cs : cstackBase ≤ 2 ^ w := by unfold cstackBase; omega
  have sr : ∀ a v, regionBase n .staticData ≤ a → a < regionBase n .bfsWork →
      Holds m a v → Holds m' a v :=
    fun a v la ua hv ↦ hv.of_same st (by omega) la ua
  have dr : ∀ a v, low74Dir ≤ a → a < cstackBase → Holds m a v → Holds m' a v :=
    fun a v la ua hv ↦ hv.of_same dir (by omega) la ua
  have vec : ∀ k i v, k < 44 → i ≤ n →
      Holds m (regionBase n .staticData + stVec n k + i) v →
      Holds m' (regionBase n .staticData + stVec n k + i) v := fun k i v hk hi hv ↦
    sr _ _ (by omega) (by have := static74_cell_lt (stVec_lt (n := n) hk hi); omega) hv
  have dirs := h.dirs
  refine ⟨h.paper, ⟨dirs.dir.of_same dir cs, dr _ _ (by decide) (by decide) dirs.width,
      dr _ _ (by decide) (by decide) dirs.rho, dr _ _ (by decide) (by decide) dirs.A,
      dr _ _ (by decide) (by decide) dirs.bits, dr _ _ (by decide) (by decide) dirs.E,
      dr _ _ (by decide) (by decide) dirs.r0, dr _ _ (by decide) (by decide) dirs.rounds,
      dr _ _ (by decide) (by decide) dirs.pieces, dr _ _ (by decide) (by decide) dirs.bdCount,
      dr _ _ (by decide) (by decide) dirs.groups, dr _ _ (by decide) (by decide) dirs.large,
      dr _ _ (by decide) (by decide) dirs.small⟩, h.valid, h.E_eq, ⟨?_, fun j hj ↦ ?_⟩,
    fun v ↦ vec 0 v _ (by norm_num) v.isLt.le (h.kind v),
    fun v ↦ vec 1 v _ (by norm_num) v.isLt.le (h.pieceOf v),
    fun v ↦ vec 2 v _ (by norm_num) v.isLt.le (h.bdIdx v),
    fun v ↦ vec 3 v _ (by norm_num) v.isLt.le (h.member v),
    fun v ↦ vec 4 v _ (by norm_num) v.isLt.le (h.memberPos v),
    fun v ↦ vec 5 v _ (by norm_num) v.isLt.le (h.grpOf v),
    fun i ↦ vec 6 i _ (by norm_num) (i.isLt.trans_le bN).le (h.bdList i),
    fun p ↦ vec 7 p _ (by norm_num) (p.isLt.trans_le cN).le (h.pStart p),
    fun p ↦ vec 8 p _ (by norm_num) (p.isLt.trans_le cN).le (h.pSize p),
    fun p ↦ vec 9 p _ (by norm_num) (p.isLt.trans_le cN).le (h.pRep p),
    fun p ↦ vec 10 p _ (by norm_num) (p.isLt.trans_le cN).le (h.pRepIdx p),
    fun p ↦ vec 11 p _ (by norm_num) (p.isLt.trans_le cN).le (h.pEcc p),
    fun p ↦ vec 12 p _ (by norm_num) (p.isLt.trans_le cN).le (h.pFlags p),
    fun p ↦ vec 13 p _ (by norm_num) (p.isLt.trans_le cN).le (h.pBdStart p),
    fun p ↦ vec 14 p _ (by norm_num) (p.isLt.trans_le cN).le (h.pBdCount p),
    fun p ↦ vec 15 p _ (by norm_num) (p.isLt.trans_le cN).le (h.pGrpStart p),
    fun p ↦ vec 16 p _ (by norm_num) (p.isLt.trans_le cN).le (h.pGrpCount p),
    fun g ↦ vec 17 g _ (by norm_num) (g.isLt.trans_le gN).le (h.grpStart g),
    fun g ↦ vec 18 g _ (by norm_num) (g.isLt.trans_le gN).le (h.grpSize g),
    fun g o ↦ vec (19 + o) g _ (by have := o.isLt; omega) (g.isLt.trans_le gN).le (h.grpNbr g o),
    fun i t ↦ sr _ _ (by omega)
      (by have := static74_cell_lt (stD_cell_lt (i.isLt.trans_le bN) t.isLt); omega) (h.dist i t),
    fun i ↦ ?_,
    fun i r hr ↦ sr _ _ (by omega)
      (by have := static74_cell_lt (stO_cell_lt (i.isLt.trans_le bN) hr); omega) (h.layer i r hr)⟩
  · exact (inp.read (by omega) le_rfl (by omega)).trans h.input.size
  · exact (inp.read (by omega) (by omega) (by omega)).trans (h.input.coords j hj)
  · obtain ⟨ord, so, cells⟩ := h.byDist i
    refine ⟨ord, so, fun q hq ↦ sr _ _ (by omega) ?_ (cells q hq)⟩
    have hq' : q < n := so.length ▸ hq
    have := static74_cell_lt (stL_cell_lt (i.isLt.trans_le bN) hq')
    omega

public theorem of_keeps_above {m' : Mem w} {c lo hi : ℕ} (h : Static74 m ctx L)
    (fits : regionBase n .bfsWork ≤ 2 ^ w) (k : Keeps c lo hi m m') (hc : c ≤ low74Dir)
    (hlo : regionBase n .bfsWork ≤ lo) : Static74 m' ctx L := by
  obtain ⟨bI, bT, bS, bB, -⟩ := static74_bases n
  have low := low_le_seg n
  unfold low74Dir at hc
  refine h.of_same fits (k.same (by unfold low74Dir; omega) (Or.inl (by unfold cstackBase; omega)))
    (k.same (by omega) (Or.inl (by omega))) (k.same (by omega) (Or.inl hlo))

public theorem of_keeps_cstack {m' : Mem w} {c lo hi : ℕ} (h : Static74 m ctx L)
    (fits : regionBase n .bfsWork ≤ 2 ^ w) (k : Keeps c lo hi m m') (hc : c ≤ low74Dir)
    (hlo : cstackBase ≤ lo) (hhi : hi ≤ regionBase n .input) : Static74 m' ctx L := by
  obtain ⟨bI, bT, bS, bB, -⟩ := static74_bases n
  have low := low_le_seg n
  unfold low74Dir at hc
  refine h.of_same fits (k.same (by unfold low74Dir; omega) (Or.inl hlo))
    (k.same (by omega) (Or.inr hhi)) (k.same (by omega) (Or.inr (by omega)))

public theorem piece_hyps (h : Static74 m ctx L) (p : Fin L.count)
    (ret : L.Retained ctx.graph ctx.Δ p) :
    ctx.graph.Connected ∧
      (∀ s ∈ (L.piece p : Set (Fin n)), s ∉ (L.bd : Set (Fin n)) →
        ∀ x, ctx.graph.Adj s x → x ∈ (L.piece p : Set (Fin n))) ∧
      (∀ s ∈ (L.piece p : Set (Fin n)), ctx.graph.dist (L.rep p) s ≤ ctx.Δ) ∧
      ctx.E < L.eP ctx.graph p + ctx.Δ ∧
      (∀ t, ctx.graph.dist (L.rep p) t ≤ L.eP ctx.graph p) ∧
      L.eP ctx.graph p ≤ ctx.E ∧ L.rep p ∈ L.piece p ∧ L.rep p ∈ L.bd := by
  have v := h.valid
  obtain ⟨-, le_E, le_eP⟩ := h.E_spec
  refine ⟨v.connected, ?_, ?_, ?_, le_eP p, le_E p, (L.mem_piece).mpr (v.rep_mem p), v.rep_bd p⟩
  · intro s hs nb x adj
    have hs' : L.pieceOf s = p := (L.mem_piece).mp (Finset.mem_coe.mp hs)
    have hx : L.pieceOf x = L.pieceOf s := v.closed s (fun hb ↦ nb (Finset.mem_coe.mpr hb)) x adj
    exact Finset.mem_coe.mpr ((L.mem_piece).mpr (hx.trans hs'))
  · intro s hs
    have hs' : L.pieceOf s = p := (L.mem_piece).mp (Finset.mem_coe.mp hs)
    have := v.close s
    rw [hs'] at this
    exact this
  · rw [h.E_eq]
    exact ret

public theorem piece_rows (h : Static74 m ctx L) (p : Fin L.count)
    (ret : L.Retained ctx.graph ctx.Δ p) (j : ℕ) :
    ∀ s ∈ (L.piece p : Set (Fin n)),
      pieceRows ctx.graph ctx.kind ctx.σ
          (relevantRegion ctx.graph (L.rep p) (L.eP ctx.graph p) ctx.Δ) (L.bd : Set (Fin n))
          ctx.r0 (fun s ↦ (startTable (ctx.graph.dist (L.rep p)) (L.eP ctx.graph p) ctx.E ctx.Δ s :
            Set (Fin n))) j s =
          roundBallRow ctx.graph ctx.kind (ctx.radius j) .previousFull s ∩
            relevantRegion ctx.graph (L.rep p) (L.eP ctx.graph p) ctx.Δ ∧
        pieceRows ctx.graph ctx.kind ctx.σ
            (relevantRegion ctx.graph (L.rep p) (L.eP ctx.graph p) ctx.Δ) (L.bd : Set (Fin n))
            ctx.r0 (fun s ↦ (startTable (ctx.graph.dist (L.rep p)) (L.eP ctx.graph p) ctx.E ctx.Δ s :
              Set (Fin n))) (j + 1) s =
          roundBallRow ctx.graph ctx.kind (ctx.radius j) (.cumulative ctx.last) s ∩
            relevantRegion ctx.graph (L.rep p) (L.eP ctx.graph p) ctx.Δ := by
  obtain ⟨conn, closed, close, retained, -⟩ := h.piece_hyps p ret
  exact ctx.pieceRows_roundRows conn _ _ closed close retained j

end Static74

@[expose] public noncomputable def seedDist {n : ℕ} (G : SimpleGraph (Fin n)) (seeds : Set (Fin n))
    (k : ℕ) (v : Fin n) : ℕ :=
  open Classical in
  if h : ∃ i, i ≤ k ∧ seedLayer G seeds i v then @Nat.find _ (Classical.decPred _) h else n

public theorem seedLayer_lt {n : ℕ} {G : SimpleGraph (Fin n)} {seeds : Set (Fin n)} {i : ℕ}
    {v : Fin n} (h : seedLayer G seeds i v) : i < n := by
  obtain ⟨⟨s, hs, reach⟩, minimal⟩ := h
  have ne : G.edist s v ≠ ⊤ := ne_top_of_le_ne_top (ENat.natCast_ne_top i) reach
  obtain ⟨p, path, -⟩ := (SimpleGraph.edist_ne_top_iff_reachable.mp ne).exists_path_of_dist
  have short : p.length < n := by simpa using path.length_lt
  by_contra! big
  exact minimal p.length (by omega) ⟨s, hs, SimpleGraph.edist_le p⟩

public theorem seedDist_lt_iff {n : ℕ} {G : SimpleGraph (Fin n)} {seeds : Set (Fin n)} {k : ℕ}
    {v : Fin n} : seedDist G seeds k v < n ↔ ∃ i ≤ k, seedLayer G seeds i v := by
  unfold seedDist
  split_ifs with h
  · exact ⟨fun _ ↦ h, fun _ ↦ seedLayer_lt (@Nat.find_spec _ (Classical.decPred _) h).2⟩
  · exact ⟨fun lt ↦ absurd lt (lt_irrefl n), fun e ↦ absurd e h⟩

public theorem roundBallRow_mem_iff_seedDist {n : ℕ} (G : SimpleGraph (Fin n)) (kind : Fin n → ℕ)
    (r : ℤ) (tag : RoundRowFamily) (center v : Fin n) :
    v ∈ roundBallRow G kind r tag center ↔
      0 < r ∧ seedDist G (roundReportSeeds G kind tag center) (r - 1).toNat v < n := by
  rw [roundBallRow_mem_iff_seedLayer, seedDist_lt_iff]

@[expose] public def bfsDepth74 (n : ℕ) : ℕ := regionBase n .bfsWork

@[expose] public def bfsSeed74 (n : ℕ) : ℕ := regionBase n .bfsWork + 16

@[expose] public def bfsDist74 (n : ℕ) : ℕ := regionBase n .bfsWork + 16 + (n + 1)

@[expose] public def bfsPrivate74 (n : ℕ) : ℕ := regionBase n .bfsWork + 16 + 2 * (n + 1)

public theorem bfs74_mailbox (n : ℕ) :
    regionBase n .staticData + seg n = bfsDepth74 n ∧ bfsDepth74 n + 16 = bfsSeed74 n ∧
      bfsSeed74 n + (n + 1) = bfsDist74 n ∧ bfsDist74 n + (n + 1) = bfsPrivate74 n ∧
      bfsPrivate74 n < regionBase n .bfsWork + seg n := by
  obtain ⟨-, -, s, b, -⟩ := static74_bases n
  have q := quadratic_le_seg n
  have : 2 * n + 20 ≤ seg n := by nlinarith
  unfold bfsDepth74 bfsSeed74 bfsDist74 bfsPrivate74
  omega

public structure BfsSeeds74 (Ready : ∀ n : ℕ, Section74Context n → Mem (wordWidth 96 n) → Prop)
    (bfs : Stmt) (T : ℕ → ℕ) : Prop where
  ready_frame : ∀ {n : ℕ} (ctx : Section74Context n) (m m' : Mem (wordWidth 96 n)),
    Ready n ctx m → Same low74Dir cstackBase m m' →
    Same (regionBase n .input) (regionBase n .table) m m' →
    Same (regionBase n .staticData) (regionBase n .bfsWork) m m' →
    Same (bfsPrivate74 n) (regionBase n .bfsWork + seg n) m m' → Ready n ctx m'
  spec : ∀ {n : ℕ} (ctx : Section74Context n) (m : Mem (wordWidth 96 n))
      (seeds : Finset (Fin n)) (k : ℕ), k < 2 ^ wordWidth 96 n →
    Dir74 m n ctx.Δ → InputAt m (regionBase n .input) ctx.point → Ready n ctx m →
    Holds m (bfsDepth74 n) k →
    (∀ v : Fin n, Holds m (bfsSeed74 n + v) (if v ∈ seeds then 1 else 0)) →
    MemSpec bfs m fun c m' ↦
      (∀ v : Fin n, Holds m' (bfsDist74 n + v) (seedDist ctx.graph (seeds : Set (Fin n)) k v)) ∧
      Ready n ctx m' ∧
      Same low74Query cstackBase m m' ∧
      Same (seg n) (bfsDist74 n) m m' ∧
      Same (regionBase n .bfsWork + seg n) (2 ^ wordWidth 96 n) m m' ∧
      c ≤ T n

public theorem Static74.of_bfs_frame {n : ℕ} {ctx : Section74Context n} {L : StaticData74 n}
    {m m' : Mem (wordWidth 96 n)} (h : Static74 m ctx L)
    (low : Same low74Query cstackBase m m') (mid : Same (seg n) (bfsDist74 n) m m') :
    Static74 m' ctx L := by
  obtain ⟨bI, bT, bS, bB, -⟩ := static74_bases n
  have mb := bfs74_mailbox n
  have fit := static74_fits n
  refine h.of_same (by omega) (low.mono (by unfold low74Query low74Dir; omega) le_rfl)
    (mid.mono (by omega) (by omega)) (mid.mono (by omega) (by omega))

@[expose] public def rowSteps (T : ℕ → ℕ) (cRow n : ℕ) : ℕ := T n + cRow * (n + 1)

#print axioms Holds.of_same
#print axioms Section74Context.ofInput_graph
#print axioms Section74Context.ofInput_paper
#print axioms StaticData74.mem_bd
#print axioms StaticData74.mem_piece
#print axioms StaticData74.bdIndexSucc_bdAt
#print axioms StaticData74.bdIndexSucc_of_not_mem
#print axioms StaticData74.bdIndexSucc_pos_iff
#print axioms StaticData74.mem_select_boundary
#print axioms StaticData74.mem_select_interior
#print axioms StaticData74.dist_le_ecc
#print axioms StaticData74.eP_le_E
#print axioms StaticData74.pieceFlags_large
#print axioms StaticData74.pieceFlags_retained
#print axioms StaticData74.Valid.count_le
#print axioms StaticData74.Valid.B_le
#print axioms StaticData74.Valid.G_le
#print axioms StaticData74.Valid.rep_index
#print axioms StaticData74.Valid.groupNeighbour_eq
#print axioms StaticData74.groupNeighbour_eq_zero
#print axioms gridOffsetCell_mem
#print axioms exists_gridOffsetCell
#print axioms mem_relevantFinset_nat
#print axioms static74_layout
#print axioms static74Cells_eq
#print axioms static74Cells_le
#print axioms static74Cells_le_seg
#print axioms stVec_lt
#print axioms stD_cell_lt
#print axioms stL_cell_lt
#print axioms stO_cell_lt
#print axioms static74_bases
#print axioms static74_fits
#print axioms static74_cell_lt
#print axioms dir74Static_cells
#print axioms Static74.kind_eq
#print axioms Static74.sigma_eq
#print axioms Static74.sizes
#print axioms Static74.read_kind
#print axioms Static74.read_bdIdx
#print axioms Static74.read_repRow
#print axioms Static74.read_relevant
#print axioms Static74.read_pFlags
#print axioms Static74.E_spec
#print axioms Static74.bits_eq
#print axioms Static74.of_same
#print axioms Static74.of_keeps_above
#print axioms Static74.of_keeps_cstack
#print axioms Static74.piece_hyps
#print axioms Static74.piece_rows
#print axioms seedLayer_lt
#print axioms seedDist_lt_iff
#print axioms roundBallRow_mem_iff_seedDist
#print axioms bfs74_mailbox
#print axioms Static74.of_bfs_frame

end BaselineAudit
