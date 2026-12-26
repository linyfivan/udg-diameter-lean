module

public import MemSpecLayoutAudit
public import RankArcCacheCapExplicitAudit
import all RealRam

namespace BaselineAudit
open UDG.Ram

@[expose] public def seg (n : ℕ) : ℕ := 2 ^ wordWidth 88 n

@[expose] public def segBase (n r : ℕ) : ℕ := r * seg n

public theorem seg_eq (n : ℕ) : seg n = (2 ^ Nat.clog 2 (n + 2)) ^ 88 := by
  unfold seg wordWidth
  rw [← pow_mul, mul_comm]

public theorem segments_fit (n : ℕ) : 256 * seg n ≤ 2 ^ wordWidth 96 n := by
  have pos : 0 < Nat.clog 2 (n + 2) := Nat.clog_pos (by norm_num) (by omega)
  unfold seg wordWidth
  calc 256 * 2 ^ (88 * Nat.clog 2 (n + 2)) = 2 ^ (8 + 88 * Nat.clog 2 (n + 2)) := by
        rw [pow_add]; norm_num
    _ ≤ 2 ^ (96 * Nat.clog 2 (n + 2)) := Nat.pow_le_pow_right (by norm_num) (by omega)

public theorem segBase_lt {n r a : ℕ} (hr : r < 256) (ha : a < seg n) :
    segBase n r + a < 2 ^ wordWidth 96 n := by
  have fit := segments_fit n
  have step : (r + 1) * seg n ≤ 256 * seg n := Nat.mul_le_mul_right _ (by omega)
  have expand : (r + 1) * seg n = r * seg n + seg n := by ring
  unfold segBase
  omega

public theorem segBase_le {n r s : ℕ} (h : r < s) : segBase n r + seg n ≤ segBase n s := by
  have step : (r + 1) * seg n ≤ s * seg n := Nat.mul_le_mul_right _ (by omega)
  have expand : (r + 1) * seg n = r * seg n + seg n := by ring
  unfold segBase
  omega

public theorem quadratic_le_seg (n : ℕ) : 512 * (n + 2) ^ 2 ≤ seg n := by
  have nP : n + 2 ≤ 2 ^ Nat.clog 2 (n + 2) := Nat.le_pow_clog (by norm_num) _
  rw [seg_eq]
  set P := 2 ^ Nat.clog 2 (n + 2)
  have P2 : 2 ≤ P := by omega
  calc 512 * (n + 2) ^ 2 ≤ 2 ^ 9 * P ^ 2 := by
        have := Nat.pow_le_pow_left nP 2
        omega
    _ ≤ P ^ 9 * P ^ 2 := Nat.mul_le_mul_right _ (Nat.pow_le_pow_left P2 9)
    _ = P ^ 11 := by rw [← pow_add]
    _ ≤ P ^ 88 := Nat.pow_le_pow_right (by omega) (by norm_num)

public theorem low_le_seg (n : ℕ) : 256 + n ≤ seg n := by
  have q := quadratic_le_seg n
  nlinarith [q]

public theorem seg_lt (n : ℕ) : seg n < 2 ^ wordWidth 96 n := by
  have fit := segments_fit n
  have pos : 0 < seg n := by unfold seg; positivity
  omega

@[expose] public def cacheCells (n : ℕ) : ℕ := 2 ^ (16 * Nat.clog 2 (n ^ 2 + 3 * n + 3) + 52)

public theorem cacheCells_le_seg (n : ℕ) : cacheCells n ≤ seg n := by
  have nP : n + 2 ≤ 2 ^ Nat.clog 2 (n + 2) := Nat.le_pow_clog (by norm_num) _
  have pos : 0 < Nat.clog 2 (n + 2) := Nat.clog_pos (by norm_num) (by omega)
  have lam : Nat.clog 2 (n ^ 2 + 3 * n + 3) ≤ 2 * Nat.clog 2 (n + 2) := by
    apply (Nat.clog_le_iff_le_pow (by decide)).mpr
    rw [pow_mul']
    nlinarith [Nat.pow_le_pow_left nP 2]
  unfold cacheCells seg wordWidth
  exact Nat.pow_le_pow_right (by norm_num) (by omega)

public theorem canonicalRankArcCache_cells_le_cacheCells {A : Type*} (records : Finset A)
    (start stop : A → ℕ) (center : A → ℝ × ℝ) (R lo hi : ℝ) (positive : lo < hi)
    (sourcePositive : ∀ r ∈ records, start r < stop r)
    (full : ∀ r ∈ records, ∀ x ∈ Set.Icc lo hi, 0 ≤ R - (x - (center r).1)^2)
    {len n : ℕ} (nonempty : 0 < len) (fits : len ≤ 2 * records.card + 1)
    (count : 2 * records.card ≤ n ^ 2 + 3 * n) :
    16 * rankArcCacheTotalPieces (buildRankArcCache start stop center R lo hi
      (canonicalRankLayout (rankArcFanout len) (rankArcDepth len) 0 len) records) ≤
      cacheCells n := by
  unfold cacheCells
  exact canonicalRankArcCache_cells_le records start stop center R lo hi positive
    sourcePositive full nonempty fits count

public theorem records_count_of_le {N n : ℕ} (h : N ≤ n * (n + 1) / 2 + n) :
    2 * N ≤ n ^ 2 + 3 * n := by
  have half : 2 * (n * (n + 1) / 2) ≤ n * (n + 1) := Nat.mul_div_le _ _
  have sq : n * (n + 1) = n ^ 2 + n := by ring
  omega

public inductive Region74 where
  | lowStack | input | table | staticData | bfsWork | labels | rows | sort | views
  | persist | next | piece | leg | slot (k : Fin 10) | query | build | cache

@[expose] public def Region74.index : Region74 → ℕ
  | .lowStack => 0
  | .input => 1
  | .table => 2
  | .staticData => 3
  | .bfsWork => 4
  | .labels => 5
  | .rows => 6
  | .sort => 7
  | .views => 8
  | .persist => 9
  | .next => 10
  | .piece => 11
  | .leg => 12
  | .slot k => 13 + k.val
  | .query => 23
  | .build => 24
  | .cache => 25

@[expose] public def region74Count : ℕ := 26

public theorem Region74.index_lt (r : Region74) : r.index < region74Count := by
  cases r with
  | slot k => have := k.isLt; simp only [Region74.index, region74Count]; omega
  | _ => simp [Region74.index, region74Count]

public theorem Region74.index_injective : Function.Injective Region74.index := by
  intro a b h
  cases a <;> cases b <;> simp only [Region74.index, Region74.slot.injEq] at h ⊢ <;> omega

@[expose] public def regionBase (n : ℕ) (r : Region74) : ℕ := segBase n r.index

public theorem regionBase_add_lt {n a : ℕ} (r : Region74) (ha : a < seg n) :
    regionBase n r + a < 2 ^ wordWidth 96 n :=
  segBase_lt (by have := r.index_lt; unfold region74Count at this; omega) ha

public theorem regionBase_lt (n : ℕ) (r : Region74) : regionBase n r < 2 ^ wordWidth 96 n := by
  have pos : 0 < seg n := by unfold seg; positivity
  simpa using regionBase_add_lt (n := n) (a := 0) r pos

public theorem regionBase_le {n : ℕ} {r s : Region74} (h : r.index < s.index) :
    regionBase n r + seg n ≤ regionBase n s :=
  segBase_le h

public theorem regionBase_quadratic_lt {n a need : ℕ} (r : Region74)
    (hneed : need ≤ 512 * (n + 2) ^ 2) (ha : a < need) :
    regionBase n r + a < 2 ^ wordWidth 96 n :=
  regionBase_add_lt r (by have := quadratic_le_seg n; omega)

public theorem cacheBase_lt {n a : ℕ} (ha : a < cacheCells n) :
    regionBase n .cache + a < 2 ^ wordWidth 96 n :=
  regionBase_add_lt .cache (by have := cacheCells_le_seg n; omega)

@[expose] public def low74RowConv : ℕ := 0

@[expose] public def low74Descriptor : ℕ := 8

@[expose] public def low74Refine : ℕ := 16

@[expose] public def low74Member : ℕ := 24

@[expose] public def low74Sampler : ℕ := 32

@[expose] public def low74W : ℕ := 40

@[expose] public def low74T : ℕ := 60

@[expose] public def low74Q : ℕ := 72

@[expose] public def low74M : ℕ := 96

@[expose] public def low74S : ℕ := 112

@[expose] public def low74F : ℕ := 120

@[expose] public def low74Query : ℕ := 128

@[expose] public def low74Report : ℕ := 144

@[expose] public def low74Control : ℕ := 152

@[expose] public def low74Dir : ℕ := 192

@[expose] public def cstackBase : ℕ := 256

public theorem low74_ordered (n : ℕ) :
    low74RowConv + 10 ≤ low74Descriptor + 2 ∧ low74Descriptor + 8 ≤ low74Refine ∧
    low74Refine + 8 ≤ low74Member ∧ low74Member + 5 ≤ low74Sampler ∧
    low74Sampler + 2 ≤ low74W ∧ low74W + 17 ≤ low74T ∧ low74T + 9 ≤ low74Q ∧
    low74Q + 19 ≤ low74M ∧ low74M + 14 ≤ low74S ∧ low74S + 7 ≤ low74F ∧
    low74F + 4 ≤ low74Query ∧ low74Query + 9 ≤ low74Report ∧
    low74Report + 7 ≤ low74Control ∧ low74Control + 40 ≤ low74Dir ∧
    low74Dir + 64 = cstackBase ∧ cstackBase ≤ seg n := by
  refine ⟨by decide, by decide, by decide, by decide, by decide, by decide, by decide, by decide,
    by decide, by decide, by decide, by decide, by decide, by decide, by decide, ?_⟩
  have := low_le_seg n
  unfold cstackBase
  omega

@[expose] public def dir74Relocated : ℕ := 192

@[expose] public def dir74N : ℕ := 193

@[expose] public def dir74Clog : ℕ := 194

@[expose] public def dir74Seg : ℕ := 195

@[expose] public def dir74Delta : ℕ := 196

@[expose] public def dir74Base (r : Region74) : ℕ := 224 + r.index

public theorem dir74_cells (r : Region74) :
    low74Dir = dir74Relocated ∧ dir74Relocated < dir74N ∧ dir74N < dir74Clog ∧
    dir74Clog < dir74Seg ∧ dir74Seg < dir74Delta ∧ dir74Delta < 224 ∧
    224 ≤ dir74Base r ∧ dir74Base r < cstackBase := by
  have := r.index_lt
  unfold region74Count at this
  unfold low74Dir dir74Relocated dir74N dir74Clog dir74Seg dir74Delta dir74Base cstackBase
  omega

@[expose] public def Dir74 {w : ℕ} (m : Mem w) (n Δ : ℕ) : Prop :=
  m (BitVec.ofNat w dir74N) = some (.word (BitVec.ofNat w n)) ∧
  m (BitVec.ofNat w dir74Clog) = some (.word (BitVec.ofNat w (Nat.clog 2 (n + 2)))) ∧
  m (BitVec.ofNat w dir74Seg) = some (.word (BitVec.ofNat w (seg n))) ∧
  m (BitVec.ofNat w dir74Delta) = some (.word (BitVec.ofNat w Δ)) ∧
  ∀ r : Region74, m (BitVec.ofNat w (dir74Base r)) =
    some (.word (BitVec.ofNat w (regionBase n r)))

public theorem Dir74.of_same {w n Δ : ℕ} {m m' : Mem w} (d : Dir74 m n Δ)
    (s : Same low74Dir cstackBase m m') (fits : cstackBase ≤ 2 ^ w) : Dir74 m' n Δ := by
  obtain ⟨dn, dc, ds, dd, db⟩ := d
  unfold low74Dir cstackBase at s
  unfold cstackBase at fits
  have rd : ∀ i, 192 ≤ i → i < 256 → m' (BitVec.ofNat w i) = m (BitVec.ofNat w i) :=
    fun i li ui ↦ s.read (by omega) li ui
  refine ⟨?_, ?_, ?_, ?_, fun r ↦ ?_⟩
  · rw [rd _ (by decide) (by decide)]; exact dn
  · rw [rd _ (by decide) (by decide)]; exact dc
  · rw [rd _ (by decide) (by decide)]; exact ds
  · rw [rd _ (by decide) (by decide)]; exact dd
  · have := r.index_lt
    unfold region74Count at this
    rw [rd _ (by unfold dir74Base; omega) (by unfold dir74Base; omega)]
    exact db r

public theorem dir74_values_fit {n Δ : ℕ} (hΔ : Δ ≤ n) :
    n < 2 ^ wordWidth 96 n ∧ Nat.clog 2 (n + 2) < 2 ^ wordWidth 96 n ∧
    seg n < 2 ^ wordWidth 96 n ∧ Δ < 2 ^ wordWidth 96 n ∧
    ∀ r : Region74, regionBase n r < 2 ^ wordWidth 96 n := by
  have low := low_le_seg n
  have sl := seg_lt n
  have cl : Nat.clog 2 (n + 2) < n + 2 := by
    have := Nat.lt_two_pow_self (n := Nat.clog 2 (n + 2))
    have small : Nat.clog 2 (n + 2) ≤ n + 1 := by
      apply (Nat.clog_le_iff_le_pow (by decide)).mpr
      have := Nat.lt_two_pow_self (n := n + 1)
      omega
    omega
  exact ⟨by omega, by omega, sl, by omega, regionBase_lt n⟩

public theorem initialState_cell_zero {n w : ℕ} {point : UDG.Spec.Input n}
    {s : MachineState w} (h : initialState w point = some s) :
    s.memory (BitVec.ofNat w 0) = some (.word (BitVec.ofNat w n)) := by
  unfold initialState at h
  split_ifs at h with fits
  cases h
  simp

#print axioms seg_eq
#print axioms segments_fit
#print axioms segBase_lt
#print axioms segBase_le
#print axioms quadratic_le_seg
#print axioms low_le_seg
#print axioms seg_lt
#print axioms cacheCells_le_seg
#print axioms canonicalRankArcCache_cells_le_cacheCells
#print axioms records_count_of_le
#print axioms Region74.index_lt
#print axioms Region74.index_injective
#print axioms regionBase_add_lt
#print axioms regionBase_lt
#print axioms regionBase_le
#print axioms regionBase_quadratic_lt
#print axioms cacheBase_lt
#print axioms low74_ordered
#print axioms dir74_cells
#print axioms Dir74.of_same
#print axioms dir74_values_fit
#print axioms initialState_cell_zero

end BaselineAudit
