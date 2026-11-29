import Mathlib.Data.Finset.Card
import Mathlib.Tactic.FinCases
import PEqualNP.Defs

namespace PEqualNP.Outside.L_meta_54212_aux


namespace Bound54212Live

variable {α : Type} [DecidableEq α]

-- The ordinary circuit may consult any earlier result.
def build (ops : α → α → Finset α) (goal : α) : ℕ → Finset α → Prop
  | 0, available => goal ∈ available
  | k+1, available => build ops goal k available ∨
    ∃ a ∈ available, ∃ b ∈ available, a ≠ b ∧
      ∃ z ∈ ops a b, build ops goal k (insert z available)

-- A live set contains just the wires actually read by the remaining computation.
def live (ops : α → α → Finset α) (goal : α) : ℕ → Finset α → Prop
  | 0, s => s = {goal}
  | k+1, s => live ops goal k s ∨
    ∃ a ∈ s, ∃ b ∈ s, a ≠ b ∧ ∃ z ∈ ops a b, z ∉ s ∧
      ∃ rest : Finset α, s = insert a (insert b rest) ∧ live ops goal k (insert z rest)

lemma compress {ops : α → α → Finset α} {goal : α} {k : ℕ} {available : Finset α}
    (h : build ops goal k available) : ∃ s ⊆ available, live ops goal k s := by
  induction k generalizing available with
  | zero =>
    exact ⟨{goal}, Finset.singleton_subset_iff.mpr h, rfl⟩
  | succ k ih =>
    rcases h with skip | ⟨a, ha, b, hb, hab, z, hz, tail⟩
    · obtain ⟨s, hs, hrun⟩ := ih skip
      exact ⟨s, hs, Or.inl hrun⟩
    · obtain ⟨t, ht, hrun⟩ := ih tail
      by_cases sub : t ⊆ available
      · exact ⟨t, sub, Or.inl hrun⟩
      · have hzmem : z ∈ t := by
          by_contra hn
          apply sub
          intro u hu
          rcases Finset.mem_insert.mp (ht hu) with rfl | ok
          · exact False.elim (hn hu)
          · exact ok
        have hzout : z ∉ available := by
          intro hh
          exact sub ((Finset.insert_eq_of_mem hh) ▸ ht)
        let rest := t.erase z
        have hrest : rest ⊆ available := by
          intro u hu
          have hu' := Finset.mem_erase.mp hu
          exact (Finset.mem_insert.mp (ht hu'.2)).resolve_left hu'.1
        let s := insert a (insert b rest)
        have hs : s ⊆ available := Finset.insert_subset ha (Finset.insert_subset hb hrest)
        refine ⟨s, hs, Or.inr ⟨a, by simp [s], b, by simp [s], hab, z, hz,
          fun h => hzout (hs h), rest, rfl, ?_⟩⟩
        simpa [rest, Finset.insert_erase hzmem] using hrun

lemma live_card {ops : α → α → Finset α} {goal : α} {k : ℕ} {s : Finset α}
    (h : live ops goal k s) : s.card ≤ k+1 := by
  induction k generalizing s with
  | zero => change s = {goal} at h; simp [h]
  | succ k ih =>
    rcases h with skip | ⟨a, ha, b, hb, hab, z, hz, hout, rest, rfl, tail⟩
    · exact (ih skip).trans (by omega)
    · have hzrest : z ∉ rest := fun hm => hout (by simp [hm])
      have htail := ih tail
      rw [Finset.card_insert_of_notMem hzrest] at htail
      have h₁ := Finset.card_insert_le a (insert b rest)
      have h₂ := Finset.card_insert_le b rest
      omega

-- Any pair of rows which the output separates must stay separated at each cut.
lemma live_separates {ops : α → α → Finset α} {goal : α} (D : α → Prop)
    (hd : D goal) (hops : ∀ a b, ∀ z ∈ ops a b, D z → D a ∨ D b)
    {k : ℕ} {s : Finset α} (h : live ops goal k s) : ∃ w ∈ s, D w := by
  induction k generalizing s with
  | zero => change s = {goal} at h; exact ⟨goal, by simp [h], hd⟩
  | succ k ih =>
    rcases h with skip | ⟨a, ha, b, hb, hab, z, hz, hout, rest, rfl, tail⟩
    · exact ih skip
    · obtain ⟨w, hw, hD⟩ := ih tail
      rcases Finset.mem_insert.mp hw with rfl | hw
      · rcases hops a b w hz hD with h | h
        · exact ⟨a, ha, h⟩
        · exact ⟨b, hb, h⟩
      · exact ⟨w, by simp [hw], hD⟩

end Bound54212Live

namespace Bound54212Live
variable {α : Type} [DecidableEq α] {ops : α → α → Finset α} {goal : α}

lemma first_live {k : ℕ} {s : Finset α} (h : live ops goal (k+1) s) :
    s = {goal} ∨
    ∃ a ∈ s, ∃ b ∈ s, a ≠ b ∧ ∃ z ∈ ops a b, z ∉ s ∧
      ∃ rest : Finset α, s = insert a (insert b rest) ∧ live ops goal k (insert z rest) := by
  induction k with
  | zero => exact h
  | succ k ih =>
    rcases h with skip | step
    · rcases ih skip with done | ⟨a,ha,b,hb,hab,z,hz,hn,r,hs,tail⟩
      · exact .inl done
      · exact .inr ⟨a,ha,b,hb,hab,z,hz,hn,r,hs,Or.inl tail⟩
    · exact .inr step

end Bound54212Live
namespace Bound54212Check

abbrev W := BitVec 270

def goal : W := (0 : BitVec 135) ++ (-1 : BitVec 135)

def ops (a b : W) : List W := [a &&& b, a ||| b]

abbrev basicOps (a b : W) := (ops a b).toFinset

def pack (a b c d e : BitVec 64) : W :=
  (e ++ d ++ c ++ b ++ a).setWidth 270

def inputs : List W := [pack 35184372088831 0 31526159493628800 9225342421823127608 3,
  pack 18446708889337462784 67108863 252209275949030400 15763079746814400 28,
  pack 0 72057593970819072 4323587587697664000 270224224231104000 480,
  pack 0 18374686479671623680 13839421050569228415 8935414347908505607 15872,
  pack 1152886320234790911 18374686479671623680 288239172513177727 18014948282073600 32,
  pack 0 2198956146688 4652360393845507200 9514144561470120008 516,
  pack 0 72055395014672384 9304720787691014400 581545049230688400 1033,
  pack 17293822570176413696 2047 577041312160169984 1188986586616857601 2112,
  pack 0 67106816 1172097572602413568 2379099107501344802 4226,
  pack 35183298347008 0 2452284834897268736 4764953820608467204 8464]

def separates (p q : Fin 270) (w : W) : Bool := w[p.val] && !w[q.val]

def sep (w : W) : BitVec 135 := (w &&& ~~~(w >>> 135)).setWidth 135

def cuts (ws : List W) : BitVec 135 := ws.foldr (fun w v => sep w ||| v) 0

def valid (ws : List W) : Bool := cuts ws == -1

def singles {α : Type} : List α → List (α × List α)
  | [] => []
  | a :: rest => (a,rest) :: (singles rest).map (fun (b,bs) => (b,a :: bs))

def pairs {α : Type} : List α → List (α × α × List α)
  | [] => []
  | a :: rest => (singles rest).map (fun (b,bs) => (a,b,bs)) ++
      (pairs rest).map (fun (b,c,bs) => (b,c,a :: bs))

def advance (k : ℕ) (next : List W → Bool) (a b : W) (rest : List W) : Bool :=
  let attempt := fun (kept : List W) =>
    if kept.length + 1 ≤ k+1 then
      (ops a b).any (fun z => (!(a :: b :: rest).contains z) && valid (z :: kept) && next (z :: kept))
    else false
  attempt rest || attempt (a :: rest) || attempt (b :: rest) || attempt (a :: b :: rest)

def search : ℕ → List W → Bool
  | 0, ws => ws == [goal]
  | k+1, ws => ws == [goal] || (pairs ws).any (fun (a,b,rest) => advance k (search k) a b rest)

variable {α : Type}

lemma pick_one {a : α} {ws : List α} (h : a ∈ ws) :
    ∃ rest, (a,rest) ∈ singles ws ∧ ws.Perm (a :: rest) := by
  induction ws with
  | nil => simp at h
  | cons x xs ih =>
    rcases List.mem_cons.mp h with e | h
    · subst x; exact ⟨xs, by simp [singles], .refl _⟩
    · obtain ⟨rest, hm, hp⟩ := ih h
      refine ⟨x :: rest, List.mem_cons_of_mem _ (List.mem_map.mpr ⟨(a,rest),hm,rfl⟩), ?_⟩
      exact (hp.cons x).trans (.swap _ _ _)

lemma pick_two {a b : α} {ws : List α} (ha : a ∈ ws) (hb : b ∈ ws) (hne : a ≠ b) :
    ∃ rest, ((a,b,rest) ∈ pairs ws ∨ (b,a,rest) ∈ pairs ws) ∧
      ws.Perm (a :: b :: rest) := by
  induction ws with
  | nil => simp at ha
  | cons x xs ih =>
    rcases List.mem_cons.mp ha with h | ha
    · subst x
      obtain ⟨r, hm, hp⟩ := pick_one ((List.mem_cons.mp hb).resolve_left (Ne.symm hne))
      exact ⟨r, .inl (List.mem_append_left _ (List.mem_map.mpr ⟨(b,r),hm,rfl⟩)), hp.cons a⟩
    · rcases List.mem_cons.mp hb with h | hb
      · subst x
        obtain ⟨r, hm, hp⟩ := pick_one (ws := xs) (a := a) (by assumption)
        exact ⟨r,.inr (List.mem_append_left _ (List.mem_map.mpr ⟨(a,r),hm,rfl⟩)),
          (hp.cons b).trans (.swap _ _ _)⟩
      · obtain ⟨r, hm, hp⟩ := ih ha hb
        refine ⟨x :: r, ?_, (hp.cons x).trans ((List.Perm.swap _ _ _).trans ((List.Perm.swap _ _ _).cons a))⟩
        rcases hm with hm | hm
        · exact .inl (List.mem_append_right _ (List.mem_map.mpr ⟨(a,b,r),hm,rfl⟩))
        · exact .inr (List.mem_append_right _ (List.mem_map.mpr ⟨(b,a,r),hm,rfl⟩))
end Bound54212Check
namespace Bound54212Check

lemma ops_separates (p q : Fin 270) (a b z : W) (hz : z ∈ basicOps a b)
    (hd : separates p q z = true) : separates p q a = true ∨ separates p q b = true := by
  simp [basicOps, ops] at hz
  rcases hz with rfl | rfl <;>
    simp only [separates, BitVec.getElem_and, BitVec.getElem_or] at * <;>
    cases ha : a[p.val] <;> cases hq : a[q.val] <;> cases hb : b[p.val] <;> cases hr : b[q.val] <;> simp_all

lemma goal_separates (i : Fin 135) :
    separates ⟨i.val,by omega⟩ ⟨135+i.val,by omega⟩ goal = true := by
  revert i
  decide

lemma sep_spec (w : W) (i : Fin 135) :
    (sep w).getLsbD i.val = separates ⟨i.val,by omega⟩ ⟨135+i.val,by omega⟩ w := by
  simp [sep,separates,i.isLt,BitVec.getLsbD_eq_getElem,show i.val < 270 by omega,
    show 135+i.val < 270 by omega,show i.val+135 < 270 by omega,Nat.add_comm]

lemma cuts_spec (ws : List W) (i : Fin 135) :
    (cuts ws).getLsbD i.val = true ↔
      ∃ w ∈ ws, separates ⟨i.val,by omega⟩ ⟨135+i.val,by omega⟩ w = true := by
  induction ws with
  | nil => simp [cuts]
  | cons w ws ih =>
    change (sep w ||| cuts ws).getLsbD i.val = true ↔ _
    rw [BitVec.getLsbD_or, Bool.or_eq_true, ih, sep_spec]
    simp

lemma valid_live {k : ℕ} {ws : List W}
    (h : Bound54212Live.live basicOps goal k ws.toFinset) : valid ws = true := by
  apply beq_iff_eq.mpr
  apply BitVec.eq_of_getElem_eq
  intro j hj
  have hs := Bound54212Live.live_separates
    (fun w => separates ⟨j,by omega⟩ ⟨135+j,by omega⟩ w = true)
    (goal_separates ⟨j,hj⟩) (ops_separates ⟨j,by omega⟩ ⟨135+j,by omega⟩) h
  have hbit := (cuts_spec ws ⟨j,hj⟩).mpr (by simpa using hs)
  change (cuts ws)[j] = (BitVec.allOnes 135)[j]
  rw [BitVec.getElem_allOnes]
  simpa only [BitVec.getLsbD_eq_getElem hj] using hbit

lemma ops_swap (a b : W) : basicOps a b = basicOps b a := by
  simp only [basicOps, ops, BitVec.and_comm a b, BitVec.or_comm a b]

def keepChoices (a b : W) (r : List W) := [r, a::r, b::r, a::b::r]

lemma advance_has {k : ℕ} {next : List W → Bool} {a b z : W} {r kept : List W}
    (hz : z ∈ basicOps a b) (hk : kept ∈ keepChoices a b r)
    (hn : kept.length+1 ≤ k+1) (hc : valid (z::kept) = true) (ht : next (z::kept) = true)
    (hout : z ∉ a :: b :: r) : advance k next a b r = true := by
  have hh : (ops a b).any (fun w => (!(a :: b :: r).contains w) && valid (w::kept) && next (w::kept)) = true := by
    apply List.any_eq_true.mpr
    refine ⟨z, by simpa [basicOps] using hz, ?_⟩
    simp [hout,hc,ht]
  simp [keepChoices] at hk
  rcases hk with rfl|rfl|rfl|rfl <;>
    simp only [advance, hn, ite_true] at * <;> simp_all

lemma recover_kept {ws r : List W} {a b : W} {needed : Finset W}
    (hp : ws.Perm (a :: b :: r)) (hn : ws.Nodup)
    (hs : ws.toFinset = insert a (insert b needed)) :
    ∃ kept ∈ keepChoices a b r, kept.Nodup ∧ kept.toFinset = needed := by
  have habr := hp.nodup_iff.mp hn
  have hbase : ws.toFinset = insert a (insert b r.toFinset) := by
    ext v
    simpa [hp.mem_iff] using (hp.mem_iff (a := v))
  have henne : ∀ v, v ∈ r ↔ v ∈ needed ∧ v ≠ a ∧ v ≠ b := by
    intro v
    have he : (v ∈ insert a (insert b r.toFinset)) ↔ v ∈ insert a (insert b needed) := by rw [← hbase, ← hs]
    simp only [Finset.mem_insert, List.mem_toFinset] at he
    simp only [List.nodup_cons, List.mem_cons, not_or] at habr
    grind
  by_cases ha : a ∈ needed <;> by_cases hb : b ∈ needed
  · refine ⟨a::b::r, by simp [keepChoices], habr, ?_⟩
    ext v; simp [henne]; grind
  · refine ⟨a::r, by simp [keepChoices], ?_, ?_⟩
    · simp_all [List.nodup_cons]
    · ext v; simp [henne]; grind
  · refine ⟨b::r, by simp [keepChoices], (List.nodup_cons.mp habr).2, ?_⟩
    ext v; simp [henne]; grind
  · refine ⟨r, by simp [keepChoices], (List.nodup_cons.mp (List.nodup_cons.mp habr).2).2, ?_⟩
    ext v; simp [henne]; grind

lemma singleton_list {ws : List W} (hn : ws.Nodup) (hs : ws.toFinset = {goal}) : ws = [goal] := by
  have hc := List.toFinset_card_of_nodup hn
  rw [hs] at hc
  cases ws with
  | nil => simp at hc
  | cons w ws =>
    cases ws with
    | nil => simpa using hs
    | cons => simp at hc

lemma search_complete (n : ℕ) (ws : List W) (hn : ws.Nodup)
    (h : Bound54212Live.live basicOps goal n ws.toFinset) : search n ws = true := by
  induction n generalizing ws with
  | zero => simp [search, singleton_list hn h]
  | succ k ih =>
    rcases Bound54212Live.first_live h with done | ⟨a,ha,b,hb,hab,z,hz,hout,needed,hs,tail⟩
    · simp [search, singleton_list hn done]
    · obtain ⟨r, hm, hp⟩ := pick_two (List.mem_toFinset.mp ha) (List.mem_toFinset.mp hb) hab
      have go {a b : W} (perm : ws.Perm (a::b::r))
          (hset : ws.toFinset = insert a (insert b needed)) (hop : z ∈ basicOps a b) :
          advance k (search k) a b r = true := by
        obtain ⟨kept,hk,hnk,hfin⟩ := recover_kept perm hn hset
        have hznew : z ∉ kept := by
          intro hu
          apply hout
          rw [hset]
          exact Finset.mem_insert_of_mem (Finset.mem_insert_of_mem (hfin ▸ (List.mem_toFinset.mpr hu)))
        have hnd : (z::kept).Nodup := List.nodup_cons.mpr ⟨hznew,hnk⟩
        have hl : Bound54212Live.live basicOps goal k (z::kept).toFinset := by
          simpa [hfin] using tail
        refine advance_has hop hk ?_ (valid_live hl) (ih _ hnd hl) ?_
        · have hc := Bound54212Live.live_card hl
          rw [List.toFinset_card_of_nodup hnd] at hc
          exact hc
        · intro hz
          exact hout (List.mem_toFinset.mpr (perm.mem_iff.mpr hz))
      simp only [search, Bool.or_eq_true, List.any_eq_true]
      right
      rcases hm with direct | swap
      · exact ⟨(a,b,r), direct, go hp hs hz⟩
      · exact ⟨(b,a,r), swap, go (hp.trans (.swap _ _ _)) (by rw [hs, Finset.insert_comm]) (ops_swap a b ▸ hz)⟩

end Bound54212Check

namespace Bound54212Check

open PEqualNP.CircuitLowerBounds PEqualNP.MetaComplexity

private def possible (w : List W) (z : W) : Bool :=
  z == 0 || z == (-1) || w.any (fun u => z == u ||
    w.any (fun v => z == (u &&& v) || z == (u ||| v)))

def bit (k : Fin 270) (z : W) := z[k.val]

private lemma read_bit (w : List W) (i : ℕ) (k : Fin 270) :
    (w.map (bit k)).getD i false = bit k (w.getD i 0) := by
  by_cases h : i < w.length
  · simp [List.getD_eq_getElem?_getD, List.getElem?_map, List.getElem?_eq_getElem h]
  · simp [List.getD_eq_getElem?_getD, List.getElem?_map,
      List.getElem?_eq_none (Nat.le_of_not_gt h), bit]

private lemma read_wire (w : List W) (i : ℕ) : w.getD i 0 = 0 ∨ w.getD i 0 ∈ w := by
  by_cases h : i < w.length
  · exact Or.inr (by simp [List.getD_eq_getElem?_getD, List.getElem?_eq_getElem h])
  · simp [List.getD_eq_getElem?_getD, List.getElem?_eq_none (Nat.le_of_not_gt h)]

private lemma atom {ws : List W} {x : W} (hx : x = 0 ∨ x ∈ ws) : possible ws x := by
  rcases hx with rfl | hx
  · simp [possible]
  · simp only [possible, Bool.or_eq_true, beq_iff_eq, List.any_eq_true]
    exact .inr ⟨x,hx,.inl rfl⟩

private lemma pair {ws : List W} {x y : W} (hx : x = 0 ∨ x ∈ ws) (hy : y = 0 ∨ y ∈ ws) :
    possible ws (x &&& y) ∧ possible ws (x ||| y) := by
  rcases hx with rfl | hx
  · simpa [possible] using (show possible ws 0 ∧ possible ws y from ⟨by simp [possible], atom hy⟩)
  rcases hy with rfl | hy
  · simpa [possible] using (show possible ws 0 ∧ possible ws x from ⟨by simp [possible], atom (.inr hx)⟩)
  · simp only [possible, Bool.or_eq_true, beq_iff_eq, List.any_eq_true]
    constructor
    · exact .inr ⟨x,hx,.inr ⟨y,hy,.inl rfl⟩⟩
    · exact .inr ⟨x,hx,.inr ⟨y,hy,.inr rfl⟩⟩

private def step (w : List Bool) (g : Gate) :=
  w ++ [g.op.eval (g.inputs.map fun i => w.getD i false)]

private def legal (g : Gate) : Prop :=
  g.op ∈ ({GateOp.and, GateOp.or} : Set GateOp) ∧ g.inputs.length ≤ 2

set_option maxRecDepth 2000 in
private lemma gate_table (w ws : List W) (hw : w ⊆ ws) (g : Gate) (hg : legal g) :
    ∃ z, possible ws z ∧ ∀ k, step (w.map (bit k)) g = (w ++ [z]).map (bit k) := by
  have mem (i : ℕ) : w.getD i 0 = 0 ∨ w.getD i 0 ∈ ws := (read_wire w i).imp_right (fun h => hw h)
  obtain ⟨op, args⟩ := g
  obtain ⟨hop, hlen⟩ := hg
  change op = .and ∨ op = .or at hop
  change args.length ≤ 2 at hlen
  cases args with
  | nil =>
    rcases hop with rfl | rfl
    · exact ⟨-1, by simp [possible], by simp [step, GateOp.eval, bit]; decide⟩
    · exact ⟨0, by simp [possible], by simp [step, GateOp.eval, bit]⟩
  | cons i tail =>
    cases tail with
    | nil =>
      rcases hop with rfl | rfl
      · exact ⟨_, atom (mem i), by simp only [step, List.map_cons, List.map_nil, read_bit]; simp [GateOp.eval]⟩
      · exact ⟨_, atom (mem i), by simp only [step, List.map_cons, List.map_nil, read_bit]; simp [GateOp.eval]⟩
    | cons j tail =>
      cases tail with
      | cons => simp at hlen
      | nil =>
        rcases hop with rfl | rfl
        · exact ⟨_, (pair (mem i) (mem j)).1, by simp only [step, List.map_cons, List.map_nil, read_bit]; simp [GateOp.eval, bit]⟩
        · exact ⟨_, (pair (mem i) (mem j)).2, by simp only [step, List.map_cons, List.map_nil, read_bit]; simp [GateOp.eval, bit]⟩

def represents (available : Finset W) (w : List W) :=
  ∀ u ∈ w, u = 0 ∨ u = -1 ∨ u ∈ available

private lemma classify {available : Finset W} {ws : List W} (hw : represents available ws)
    {z : W} (hz : possible ws z) :
    z = 0 ∨ z = -1 ∨ z ∈ available ∨
      ∃ a ∈ available, ∃ b ∈ available, a ≠ b ∧ z ∈ basicOps a b := by
  have lift {x : W} (h : x = 0 ∨ x = -1 ∨ x ∈ available) :
      x = 0 ∨ x = -1 ∨ x ∈ available ∨
        ∃ a ∈ available, ∃ b ∈ available, a ≠ b ∧ x ∈ basicOps a b := by
    rcases h with h | h | h
    · exact .inl h
    · exact .inr (.inl h)
    · exact .inr (.inr (.inl h))
  simp only [possible, Bool.or_eq_true, beq_iff_eq, List.any_eq_true] at hz
  rcases hz with ((h | h) | ⟨x,hx,h | ⟨y,hy,hh⟩⟩)
  · exact .inl h
  · exact .inr (.inl h)
  · subst z; exact lift (hw _ hx)
  · have hu := hw _ hx
    have hv := hw _ hy
    rcases hh with rfl | rfl
    · rcases hu with rfl | rfl | hu
      · exact .inl (by simp)
      · simpa only [show (-1 : W) = BitVec.allOnes 270 from rfl, BitVec.allOnes_and] using lift hv
      · rcases hv with rfl | rfl | hv
        · exact .inl (by simp)
        · simpa only [show (-1 : W) = BitVec.allOnes 270 from rfl, BitVec.and_allOnes] using lift (.inr (.inr hu))
        · by_cases he : x = y
          · subst y; simpa using lift (.inr (.inr hu))
          · exact .inr (.inr (.inr ⟨x,hu,y,hv,he,by simp [basicOps,ops]⟩))
    · rcases hu with rfl | rfl | hu
      · simpa using lift hv
      · exact .inr (.inl (by change BitVec.allOnes 270 ||| y = BitVec.allOnes 270; rw [BitVec.allOnes_or]))
      · rcases hv with rfl | rfl | hv
        · simpa using lift (.inr (.inr hu))
        · exact .inr (.inl (by change x ||| BitVec.allOnes 270 = BitVec.allOnes 270; rw [BitVec.or_allOnes]))
        · by_cases he : x = y
          · subst y; simpa using lift (.inr (.inr hu))
          · exact .inr (.inr (.inr ⟨x,hu,y,hv,he,by simp [basicOps,ops]⟩))

private lemma compile (gs : List Gate) (out : ℕ) (hg : ∀ g ∈ gs, legal g)
    (w : List W) (av : Finset W) (hw : represents av w)
    (he : ∀ k, (gs.foldl step (w.map (bit k))).getD out false = bit k goal) :
    Bound54212Live.build basicOps goal gs.length av := by
  induction gs generalizing w av with
  | nil =>
    have hval : w.getD out 0 = goal := by
      apply BitVec.eq_of_getElem_eq
      intro i hi
      simpa only [List.foldl_nil, read_bit, bit] using he ⟨i,hi⟩
    have hr := read_wire w out
    rw [hval] at hr
    rcases hr with hz | hm
    · exact False.elim ((by decide : goal ≠ (0 : W)) hz)
    · rcases hw _ hm with hz | hz | hm
      · exact False.elim ((by decide : goal ≠ (0 : W)) hz)
      · exact False.elim ((by decide : goal ≠ (-1 : W)) hz)
      · exact hm
  | cons g gs ih =>
    obtain ⟨z,hz,hstep⟩ := gate_table w w (fun _ h => h) g (hg g (by simp))
    have fn := ih (fun g' h => hg g' (by simp [h])) (w ++ [z])
    have he' : ∀ k, (gs.foldl step ((w ++ [z]).map (bit k))).getD out false = bit k goal := by
      intro k; simpa only [List.foldl_cons,hstep] using he k
    have appendOK (h : z = 0 ∨ z = -1 ∨ z ∈ av) : represents av (w ++ [z]) := by
      intro u hu
      rcases List.mem_append.mp hu with old | fresh
      · exact hw _ old
      · have eq : u = z := List.mem_singleton.mp fresh
        simpa [eq] using h
    rcases classify hw hz with h | h | h | ⟨a,ha,b,hb,hab,hop⟩
    · exact Or.inl (fn av (appendOK (.inl h)) he')
    · exact Or.inl (fn av (appendOK (.inr (.inl h))) he')
    · exact Or.inl (fn av (appendOK (.inr (.inr h))) he')
    · refine Or.inr ⟨a,ha,b,hb,hab,z,hop,fn (insert z av) ?_ he'⟩
      intro u hu
      rcases List.mem_append.mp hu with hu | hu
      · rcases hw _ hu with h | h | h
        · exact .inl h
        · exact .inr (.inl h)
        · exact .inr (.inr (Finset.mem_insert_of_mem h))
      · simp_all

lemma initial_rep : represents inputs.toFinset inputs := by
  intro u hu
  exact .inr (.inr (List.mem_toFinset.mpr hu))

lemma get_build (C : Circuit) (hg : Monotone2 C)
    (he : ∀ k : Fin 270, C.eval (inputs.map (bit k)) = bit k goal) :
    Bound54212Live.build basicOps goal C.gates.length inputs.toFinset :=
  compile C.gates C.output hg inputs inputs.toFinset initial_rep he

end Bound54212Check

namespace Bound54212Check

lemma any_flatCollect {α β : Type} (xs : List α) (f : α → List β) (p : β → Bool) :
    (xs.flatMap f).any p = xs.any (fun x => (f x).any p) := by
  induction xs with
  | nil => rfl
  | cons a as ih => simp only [List.flatMap_cons, List.any_append, List.any_cons, ih]

lemma any_filterMapped {α β : Type} (xs : List α) (q : α → Bool) (f : α → β) (p : β → Bool) :
    ((xs.filter q).map f).any p = xs.any (fun x => q x && p (f x)) := by
  induction xs with
  | nil => rfl
  | cons a as ih => cases h : q a <;> simp [h, ih]

def successorAttempt (k : ℕ) (ws : List W) (a b : W) (kept : List W) : List (List W) :=
  if kept.length + 1 ≤ k+1 then
    ((ops a b).filter (fun z => (!ws.contains z) && valid (z :: kept))).map (fun z => z :: kept)
  else []

def successorPair (k : ℕ) (a b : W) (rest : List W) : List (List W) :=
  successorAttempt k (a :: b :: rest) a b rest ++
  successorAttempt k (a :: b :: rest) a b (a :: rest) ++
  successorAttempt k (a :: b :: rest) a b (b :: rest) ++
  successorAttempt k (a :: b :: rest) a b (a :: b :: rest)

def successors (k : ℕ) (ws : List W) : List (List W) :=
  (pairs ws).flatMap (fun (a,b,rest) => successorPair k a b rest)

lemma successorAttempt_any (k : ℕ) (ws : List W) (a b : W) (kept : List W)
    (next : List W → Bool) :
    (successorAttempt k ws a b kept).any next =
      (if kept.length + 1 ≤ k+1 then
        (ops a b).any (fun z => (!ws.contains z) && valid (z :: kept) && next (z :: kept))
       else false) := by
  unfold successorAttempt
  split
  · exact any_filterMapped _ _ _ _
  · rfl

lemma successorPair_any (k : ℕ) (a b : W) (rest : List W) (next : List W → Bool) :
    (successorPair k a b rest).any next = advance k next a b rest := by
  simp only [successorPair, List.any_append, successorAttempt_any, advance]

lemma search_eq_successors (k : ℕ) (ws : List W) :
    search (k+1) ws = (ws == [goal] || (successors k ws).any (search k)) := by
  rw [search]
  simp only [successors, any_flatCollect, successorPair_any]

end Bound54212Check

namespace Bound54212Check

lemma live_next {k : ℕ} {ws : List W} (hn : ws.Nodup)
    (hl : Bound54212Live.live basicOps goal (k+1) ws.toFinset) :
    ws = [goal] ∨ ∃ ys ∈ successors k ws, Bound54212Live.live basicOps goal k ys.toFinset := by
  rcases Bound54212Live.first_live hl with done | ⟨a,ha,b,hb,hab,z,hz,hout,needed,hs,tail⟩
  · exact .inl (singleton_list hn done)
  · obtain ⟨r, hm, hp⟩ := pick_two (List.mem_toFinset.mp ha) (List.mem_toFinset.mp hb) hab
    let next : List W → Bool := fun ys => decide (ys.toFinset = insert z needed)
    have go {a b : W} (perm : ws.Perm (a::b::r))
        (hset : ws.toFinset = insert a (insert b needed)) (hop : z ∈ basicOps a b) :
        advance k next a b r = true := by
      obtain ⟨kept,hk,hnk,hfin⟩ := recover_kept perm hn hset
      have hznew : z ∉ kept := by
        intro hu
        apply hout
        rw [hset]
        exact Finset.mem_insert_of_mem (Finset.mem_insert_of_mem (hfin ▸ List.mem_toFinset.mpr hu))
      have hnd : (z::kept).Nodup := List.nodup_cons.mpr ⟨hznew,hnk⟩
      have hl' : Bound54212Live.live basicOps goal k (z::kept).toFinset := by
        simpa [hfin] using tail
      refine advance_has hop hk ?_ (valid_live hl') ?_ ?_
      · have hc := Bound54212Live.live_card hl'
        rw [List.toFinset_card_of_nodup hnd] at hc
        exact hc
      · simp [next,hfin]
      · intro hzm
        exact hout (List.mem_toFinset.mpr (perm.mem_iff.mpr hzm))
    have hany : (successors k ws).any next = true := by
      simp only [successors,any_flatCollect,successorPair_any,List.any_eq_true]
      rcases hm with direct | swap
      · exact ⟨(a,b,r),direct,go hp hs hz⟩
      · exact ⟨(b,a,r),swap,go (hp.trans (.swap _ _ _))
          (by rw [hs,Finset.insert_comm]) (ops_swap a b ▸ hz)⟩
    obtain ⟨ys,hys,hnext⟩ := List.any_eq_true.mp hany
    have heq : ys.toFinset = insert z needed := of_decide_eq_true hnext
    exact .inr ⟨ys,hys,heq.symm ▸ tail⟩

lemma not_live_of_successors (k : ℕ) (ws : List W) (cache : List (List W))
    (hn : ws.Nodup) (hg : ws.toFinset ≠ {goal})
    (hc : (successors k ws).all
      (fun t => cache.any (fun u => decide (t.toFinset = u.toFinset))) = true)
    (hb : ∀ t ∈ cache, ¬ Bound54212Live.live basicOps goal k t.toFinset) :
    ¬ Bound54212Live.live basicOps goal (k+1) ws.toFinset := by
  intro hl
  rcases live_next hn hl with done | ⟨ys,hys,hLive⟩
  · exact hg (by simp [done])
  · obtain ⟨t,ht,heq⟩ := List.any_eq_true.mp (List.all_eq_true.mp hc ys hys)
    have eq : ys.toFinset = t.toFinset := of_decide_eq_true heq
    exact hb t ht (eq ▸ hLive)

lemma not_live_of_search (k : ℕ) (ws : List W) (hn : ws.Nodup)
    (hc : search k ws = false) : ¬ Bound54212Live.live basicOps goal k ws.toFinset := by
  intro hl
  have ht := search_complete k ws hn hl
  exact Bool.noConfusion (hc.symm.trans ht)

end Bound54212Check

namespace Bound54212Check

abbrev bad (k : ℕ) (ws : List W) : Prop :=
  ¬ Bound54212Live.live basicOps goal k ws.toFinset
abbrev ns := not_live_of_search
abbrev np := not_live_of_successors

def w0 : W := pack 35183298347008 0 0 0 0
def w1 : W := pack 35184372088831 0 31526159493628800 9225342421823127608 3
def w2 : W := pack 0 67106816 0 0 0
def w3 : W := pack 35184372088831 67106816 31526159493628800 9225342421823127608 3
def w4 : W := pack 18446708889337462784 67108863 252209275949030400 15763079746814400 28
def w5 : W := pack 18446744072635809792 67108863 252209275949030400 15763079746814400 28
def w6 : W := pack 0 2198956146688 0 0 0
def w7 : W := pack 35184372088831 2198956146688 31526159493628800 9225342421823127608 3
def w8 : W := pack 18446708889337462784 2199023255551 252209275949030400 15763079746814400 28
def w9 : W := pack 0 72055395014672384 0 0 0
def w10 : W := pack 35184372088831 72055395014672384 31526159493628800 9225342421823127608 3
def w11 : W := pack 18446708889337462784 72055395081781247 252209275949030400 15763079746814400 28
def w12 : W := pack 0 72057593970819072 0 0 0
def w13 : W := pack 35184372088831 72057593970819072 31526159493628800 9225342421823127608 3
def w14 : W := pack 18446708889337462784 72057594037927935 252209275949030400 15763079746814400 28
def w15 : W := pack 0 72057593970819072 4323587587697664000 270224224231104000 480
def w16 : W := pack 35183298347008 72057593970819072 4323587587697664000 270224224231104000 480
def w17 : W := pack 0 72057594037925888 4323587587697664000 270224224231104000 480
def w18 : W := pack 0 18374686479671623680 127 0 0
def w19 : W := pack 35184372088831 18374686479671623680 31526159493628927 9225342421823127608 3
def w20 : W := pack 18446708889337462784 18374686479738732543 252209275949030527 15763079746814400 28
def w21 : W := pack 1152886320234790911 18374686479671623680 288239172513177727 18014948282073600 32
def w22 : W := pack 1152921503533137919 18374686479671623680 288239172513177727 18014948282073600 32
def w23 : W := pack 1152886320234790911 18374686479738730496 288239172513177727 18014948282073600 32
def w24 : W := pack 0 18374688678627770368 127 0 0
def w25 : W := pack 0 18446741874686296064 127 0 0
def w26 : W := pack 0 18446744073642442752 127 0 0
def w27 : W := pack 1152886320234790911 18446744073642442752 288239172513177727 18014948282073600 32
def w28 : W := pack 1152886320234790911 18446744073642442752 4323587587697664127 270224224231104000 480
def w29 : W := pack 1152921503533137919 18446744073642442752 4323587587697664127 270224224231104000 480
def w30 : W := pack 1152886320234790911 18446744073709549568 4323587587697664127 270224224231104000 480
def w31 : W := pack 0 2198956146688 4652360393845507200 9514144561470120008 516
def w32 : W := pack 35184372088831 2198956146688 4679382816268617600 9515833462871564408 519
def w33 : W := pack 18446708889337462784 2199023255551 4868539773230390400 9527655772681675208 540
def w34 : W := pack 0 72057593970819072 4652360393845507200 9514144561470120008 516
def w35 : W := pack 0 18374688678627770368 4652360393845507327 9514144561470120008 516
def w36 : W := pack 35184372088831 18374688678627770368 4679382816268617727 9515833462871564408 519
def w37 : W := pack 18446708889337462784 18374688678694879231 4868539773230390527 9527655772681675208 540
def w38 : W := pack 0 72055395014672384 9304720787691014400 581545049230688400 1033
def w39 : W := pack 35184372088831 72055395014672384 9327239473043606400 9806324503920001208 1035
def w40 : W := pack 18446708889337462784 72055395081781247 9484870270511750400 592804391906984400 1053
def w41 : W := pack 0 72057593970819072 9304720787691014400 581545049230688400 1033
def w42 : W := pack 0 18446741874686296064 9304720787691014527 581545049230688400 1033
def w43 : W := pack 35184372088831 18446741874686296064 9327239473043606527 9806324503920001208 1035
def w44 : W := pack 18446708889337462784 18446741874753404927 9484870270511750527 592804391906984400 1053
def w45 : W := pack 0 72057593970819072 13957081181536521600 10095689610700808408 1549
def w46 : W := pack 35184372088831 72057593970819072 13975096129818595200 10096815544968438008 1551
def w47 : W := pack 18446708889337462784 72057594037927935 14101200767793110400 10104697084841845208 1565
def w48 : W := pack 0 18446744073642442752 13957081181536521727 10095689610700808408 1549
def w49 : W := pack 17293822570176413696 2047 577041312160169984 1188986586616857601 2112
def w50 : W := pack 17293857753474760704 2047 577041312160169984 1188986586616857601 2112
def w51 : W := pack 17293822570176413696 67108863 577041312160169984 1188986586616857601 2112
def w52 : W := pack 17293822570176413696 72057593970821119 577041312160169984 1188986586616857601 2112
def w53 : W := pack 17293822570176413696 72057593970821119 4324150554831478784 1423180914283814401 2528
def w54 : W := pack 17293857753474760704 72057593970821119 4324150554831478784 1423180914283814401 2528
def w55 : W := pack 17293822570176413696 72057594037927935 4324150554831478784 1423180914283814401 2528
def w56 : W := pack 17293822570176413696 18374686479671625727 577041312160170111 1188986586616857601 2112
def w57 : W := pack 18446708890411204607 18374686479671625727 865280484673347711 1207001534898931201 2144
def w58 : W := pack 18446708890411204607 18446744073642444799 4324150554831478911 1423180914283814401 2528
def w59 : W := pack 0 67106816 1172097572602413568 2379099107501344802 4226
def w60 : W := pack 35184372088831 67106816 1185608783813968768 11603315595056842810 4227
def w61 : W := pack 0 72057594037925888 1172097572602413568 2379099107501344802 4226
def w62 : W := pack 35184372088831 72057594037925888 1185608783813968768 11603315595056842810 4227
def w63 : W := pack 0 72057594037925888 4342728470247367168 2577263538604154402 4578
def w64 : W := pack 0 18374686479738730496 1172097572602413695 2379099107501344802 4226
def w65 : W := pack 35184372088831 18374686479738730496 1185608783813968895 11603315595056842810 4227
def w66 : W := pack 1152886320234790911 18374686479738730496 1460336745115591295 2397114055783418402 4258
def w67 : W := pack 1152886320234790911 18446744073709549568 4342728470247367295 2577263538604154402 4578
def w68 : W := pack 17293822570176413696 67108863 1749138884762583552 3568085694118202403 6338
def w69 : W := pack 17293822570176413696 72057594037927935 4343291437381181952 3730220228656864803 6626
def w70 : W := pack 35183298347008 0 2452284834897268736 4764953820608467204 8464
def w71 : W := pack 18446744072635809792 67108863 2560374524589710336 4771709426214244804 8476
def w72 : W := pack 35183298347008 72057593970819072 2452284834897268736 4764953820608467204 8464
def w73 : W := pack 18446744072635809792 72057594037927935 2560374524589710336 4771709426214244804 8476
def w74 : W := pack 35183298347008 72057593970819072 4469959042489511936 4891058458582982404 8688
def w75 : W := pack 35183298347008 18374686479671623680 2452284834897268863 4764953820608467204 8464
def w76 : W := pack 18446744072635809792 18374686479738732543 2560374524589710463 4771709426214244804 8476
def w77 : W := pack 1152921503533137919 18374686479671623680 2740524007410446463 4782968768890540804 8496
def w78 : W := pack 1152921503533137919 18446744073642442752 4469959042489512063 4891058458582982404 8688
def w79 : W := pack 17293857753474760704 2047 3029326147057438720 5953940407225324805 10576
def w80 : W := pack 17293857753474760704 72057593970821119 4470522009623326720 6044015148635692805 10736
def w81 : W := pack 0 18374686479671623680 13839421050569228415 8935414347908505607 15872
def w82 : W := pack 35183298347008 18374686479671623680 13839421050569228415 8935414347908505607 15872
def w83 : W := pack 35184372088831 18374686479671623680 13870947210062857215 18160756769731633215 15875
def w84 : W := pack 0 18374686479738730496 13839421050569228415 8935414347908505607 15872
def w85 : W := pack 18446708889337462784 18374686479738732543 14091630326518258815 8951177427655320007 15900
def w86 : W := pack 0 18374688678627770368 13839421050569228415 8935414347908505607 15872
def w87 : W := pack 0 18374688678627770368 13879954684203894015 18161319736865448015 15876
def w88 : W := pack 35184372088831 18374688678627770368 13906977106627004415 18163008638266892415 15879
def w89 : W := pack 18446708889337462784 18374688678694879231 14096134063588777215 18174830948077003215 15900
def w90 : W := pack 0 18446741874686296064 13839421050569228415 8935414347908505607 15872
def w91 : W := pack 0 18446741874686296064 13920488317838559615 8940481052112838807 15881
def w92 : W := pack 35184372088831 18446741874686296064 13943007003191151615 18165260506802151615 15883
def w93 : W := pack 18446708889337462784 18446741874753404927 14100637800659295615 8951740394789134807 15901
def w94 : W := pack 0 18446744073642442752 13839421050569228415 8935414347908505607 15872
def w95 : W := pack 0 18446744073642442752 13961021951473225215 18166386441069781215 15885
def w96 : W := pack 35184372088831 18446744073642442752 13979036899755298815 18167512375337410815 15887
def w97 : W := pack 18446708889337462784 18446744073709551615 14105141537729814015 18175393915210818015 15901
def w98 : W := pack 17293822570176413696 18374686479671625727 14415899395595583615 8971444244472652807 15936
def w99 : W := pack 17293857753474760704 18374686479671625727 14415899395595583615 8971444244472652807 15936
def w100 : W := pack 17293822570176413696 18374686479738732543 14415899395595583615 8971444244472652807 15936
def w101 : W := pack 0 18374686479738730496 15010392688904012415 9008600075304429607 16002
def w102 : W := pack 35184372088831 18374686479738730496 15023903900115567615 18232816562859927615 16003
def w103 : W := pack 17293822570176413696 18374686479738732543 15586871033930367615 9044629971868576807 16066
def w104 : W := pack 35183298347008 18374686479671623680 16289454016931238015 9088541408306131207 16144
def w105 : W := pack 18446744072635809792 18374686479738732543 16397543706623679615 9095297013911908807 16156
def w106 : W := pack 17293857753474760704 18374686479671625727 16865932361957593215 9124571304870278407 16208

def s0 : List W := [w4,w15,w21,w32,w38,w49,w59,w70,w83]

set_option maxRecDepth 16000 in
set_option maxHeartbeats 8000000 in
lemma s0_bad : bad 8 s0 := by
  exact ns 8 s0 (by decide) (by decide +kernel)

def s1 : List W := [w4,w15,w21,w31,w39,w49,w59,w70,w83]

set_option maxRecDepth 16000 in
set_option maxHeartbeats 8000000 in
lemma s1_bad : bad 8 s1 := by
  exact ns 8 s1 (by decide) (by decide +kernel)

def s2 : List W := [w4,w15,w21,w31,w38,w49,w60,w70,w83]

set_option maxRecDepth 16000 in
set_option maxHeartbeats 8000000 in
lemma s2_bad : bad 8 s2 := by
  exact ns 8 s2 (by decide) (by decide +kernel)

def s3 : List W := [w1,w15,w21,w33,w38,w49,w59,w70,w83]

set_option maxRecDepth 16000 in
set_option maxHeartbeats 8000000 in
lemma s3_bad : bad 8 s3 := by
  exact ns 8 s3 (by decide) (by decide +kernel)

def s4 : List W := [w1,w15,w21,w31,w40,w49,w59,w70,w83]

set_option maxRecDepth 16000 in
set_option maxHeartbeats 8000000 in
lemma s4_bad : bad 8 s4 := by
  exact ns 8 s4 (by decide) (by decide +kernel)

def s5 : List W := [w1,w15,w21,w31,w38,w49,w59,w71,w83]

set_option maxRecDepth 16000 in
set_option maxHeartbeats 8000000 in
lemma s5_bad : bad 8 s5 := by
  exact ns 8 s5 (by decide) (by decide +kernel)

def s6 : List W := [w1,w4,w28,w31,w38,w49,w59,w70,w83]

set_option maxRecDepth 16000 in
set_option maxHeartbeats 8000000 in
lemma s6_bad : bad 8 s6 := by
  exact ns 8 s6 (by decide) (by decide +kernel)

def s7 : List W := [w1,w4,w21,w31,w38,w53,w59,w70,w83]

set_option maxRecDepth 16000 in
set_option maxHeartbeats 8000000 in
lemma s7_bad : bad 8 s7 := by
  exact ns 8 s7 (by decide) (by decide +kernel)

def s8 : List W := [w1,w4,w21,w31,w38,w49,w63,w70,w83]

set_option maxRecDepth 16000 in
set_option maxHeartbeats 8000000 in
lemma s8_bad : bad 8 s8 := by
  exact ns 8 s8 (by decide) (by decide +kernel)

def s9 : List W := [w1,w4,w21,w31,w38,w49,w59,w74,w83]

set_option maxRecDepth 16000 in
set_option maxHeartbeats 8000000 in
lemma s9_bad : bad 8 s9 := by
  exact ns 8 s9 (by decide) (by decide +kernel)

def s10 : List W := [w1,w4,w15,w21,w45,w49,w59,w70,w83]

set_option maxRecDepth 16000 in
set_option maxHeartbeats 8000000 in
lemma s10_bad : bad 8 s10 := by
  exact ns 8 s10 (by decide) (by decide +kernel)

def s11 : List W := [w1,w4,w15,w21,w38,w49,w59,w70,w88]

set_option maxRecDepth 16000 in
set_option maxHeartbeats 8000000 in
lemma s11_bad : bad 8 s11 := by
  exact ns 8 s11 (by decide) (by decide +kernel)

def s12 : List W := [w1,w4,w15,w21,w31,w49,w59,w70,w92]

set_option maxRecDepth 16000 in
set_option maxHeartbeats 8000000 in
lemma s12_bad : bad 8 s12 := by
  exact ns 8 s12 (by decide) (by decide +kernel)

def s13 : List W := [w1,w4,w15,w21,w31,w38,w49,w70,w102]

set_option maxRecDepth 16000 in
set_option maxHeartbeats 8000000 in
lemma s13_bad : bad 8 s13 := by
  exact ns 8 s13 (by decide) (by decide +kernel)

def s14 : List W := [w1,w4,w15,w21,w31,w38,w49,w59,w70,w83]

set_option maxRecDepth 16000 in
set_option maxHeartbeats 8000000 in
lemma s14_bad : bad 9 s14 := by
  apply np 8 s14 [s0,s1,s2,s3,s4,s5,s6,s7,s8,s9,s10,s11,s12,s13] (by decide) (by decide)
  · decide +kernel
  · simp only [List.forall_mem_cons]
    exact ⟨s0_bad,s1_bad,s2_bad,s3_bad,s4_bad,s5_bad,s6_bad,s7_bad,s8_bad,s9_bad,s10_bad,s11_bad,s12_bad,s13_bad,by simp⟩

def s15 : List W := [w28,w32,w40,w49,w59,w70,w81]

set_option maxRecDepth 16000 in
set_option maxHeartbeats 8000000 in
lemma s15_bad : bad 7 s15 := by
  exact ns 7 s15 (by decide) (by decide +kernel)

def s16 : List W := [w15,w28,w32,w40,w49,w59,w70,w81]

set_option maxRecDepth 16000 in
set_option maxHeartbeats 8000000 in
lemma s16_bad : bad 7 s16 := by
  exact ns 7 s16 (by decide) (by decide +kernel)

def s17 : List W := [w21,w28,w32,w40,w49,w59,w70,w81]

set_option maxRecDepth 16000 in
set_option maxHeartbeats 8000000 in
lemma s17_bad : bad 7 s17 := by
  exact ns 7 s17 (by decide) (by decide +kernel)

def s18 : List W := [w21,w32,w40,w53,w59,w70,w81]

set_option maxRecDepth 16000 in
set_option maxHeartbeats 8000000 in
lemma s18_bad : bad 7 s18 := by
  exact ns 7 s18 (by decide) (by decide +kernel)

def s19 : List W := [w15,w21,w32,w40,w53,w59,w70,w81]

set_option maxRecDepth 16000 in
set_option maxHeartbeats 8000000 in
lemma s19_bad : bad 7 s19 := by
  exact ns 7 s19 (by decide) (by decide +kernel)

def s20 : List W := [w21,w32,w40,w49,w53,w59,w70,w81]

set_option maxRecDepth 16000 in
set_option maxHeartbeats 8000000 in
lemma s20_bad : bad 7 s20 := by
  exact ns 7 s20 (by decide) (by decide +kernel)

def s21 : List W := [w15,w21,w32,w40,w49,w63,w70,w81]

set_option maxRecDepth 16000 in
set_option maxHeartbeats 8000000 in
lemma s21_bad : bad 7 s21 := by
  exact ns 7 s21 (by decide) (by decide +kernel)

def s22 : List W := [w15,w21,w32,w40,w49,w59,w74,w81]

set_option maxRecDepth 16000 in
set_option maxHeartbeats 8000000 in
lemma s22_bad : bad 7 s22 := by
  exact ns 7 s22 (by decide) (by decide +kernel)

def s23 : List W := [w15,w21,w32,w40,w57,w59,w70,w81]

set_option maxRecDepth 16000 in
set_option maxHeartbeats 8000000 in
lemma s23_bad : bad 7 s23 := by
  exact ns 7 s23 (by decide) (by decide +kernel)

def s24 : List W := [w15,w21,w32,w40,w49,w66,w70,w81]

set_option maxRecDepth 16000 in
set_option maxHeartbeats 8000000 in
lemma s24_bad : bad 7 s24 := by
  exact ns 7 s24 (by decide) (by decide +kernel)

def s25 : List W := [w15,w21,w32,w40,w49,w59,w77,w81]

set_option maxRecDepth 16000 in
set_option maxHeartbeats 8000000 in
lemma s25_bad : bad 7 s25 := by
  exact ns 7 s25 (by decide) (by decide +kernel)

def s26 : List W := [w15,w18,w21,w32,w40,w49,w59,w70]

set_option maxRecDepth 16000 in
set_option maxHeartbeats 8000000 in
lemma s26_bad : bad 7 s26 := by
  exact ns 7 s26 (by decide) (by decide +kernel)

def s27 : List W := [w0,w15,w21,w32,w40,w49,w59,w81]

set_option maxRecDepth 16000 in
set_option maxHeartbeats 8000000 in
lemma s27_bad : bad 7 s27 := by
  exact ns 7 s27 (by decide) (by decide +kernel)

def s28 : List W := [w15,w21,w32,w40,w49,w59,w70,w88]

set_option maxRecDepth 16000 in
set_option maxHeartbeats 8000000 in
lemma s28_bad : bad 7 s28 := by
  exact ns 7 s28 (by decide) (by decide +kernel)

def s29 : List W := [w2,w15,w21,w32,w40,w49,w70,w81]

set_option maxRecDepth 16000 in
set_option maxHeartbeats 8000000 in
lemma s29_bad : bad 7 s29 := by
  exact ns 7 s29 (by decide) (by decide +kernel)

def s30 : List W := [w15,w21,w32,w40,w49,w59,w70,w93]

set_option maxRecDepth 16000 in
set_option maxHeartbeats 8000000 in
lemma s30_bad : bad 7 s30 := by
  exact ns 7 s30 (by decide) (by decide +kernel)

def s31 : List W := [w15,w21,w32,w40,w49,w68,w70,w81]

set_option maxRecDepth 16000 in
set_option maxHeartbeats 8000000 in
lemma s31_bad : bad 7 s31 := by
  exact ns 7 s31 (by decide) (by decide +kernel)

def s32 : List W := [w15,w21,w32,w40,w49,w59,w79,w81]

set_option maxRecDepth 16000 in
set_option maxHeartbeats 8000000 in
lemma s32_bad : bad 7 s32 := by
  exact ns 7 s32 (by decide) (by decide +kernel)

def s33 : List W := [w15,w21,w32,w40,w49,w59,w70,w98]

set_option maxRecDepth 16000 in
set_option maxHeartbeats 8000000 in
lemma s33_bad : bad 7 s33 := by
  exact ns 7 s33 (by decide) (by decide +kernel)

def s34 : List W := [w15,w21,w32,w40,w49,w59,w70,w101]

set_option maxRecDepth 16000 in
set_option maxHeartbeats 8000000 in
lemma s34_bad : bad 7 s34 := by
  exact ns 7 s34 (by decide) (by decide +kernel)

def s35 : List W := [w15,w21,w32,w40,w49,w59,w70,w104]

set_option maxRecDepth 16000 in
set_option maxHeartbeats 8000000 in
lemma s35_bad : bad 7 s35 := by
  exact ns 7 s35 (by decide) (by decide +kernel)

def s36 : List W := [w15,w21,w32,w40,w49,w59,w70,w81]

set_option maxRecDepth 16000 in
set_option maxHeartbeats 8000000 in
lemma s36_bad : bad 8 s36 := by
  apply np 7 s36 [s15,s16,s17,s18,s19,s20,s21,s22,s23,s24,s25,s26,s27,s28,s29,s30,s31,s32,s33,s34,s35] (by decide) (by decide)
  · decide +kernel
  · simp only [List.forall_mem_cons]
    exact ⟨s15_bad,s16_bad,s17_bad,s18_bad,s19_bad,s20_bad,s21_bad,s22_bad,s23_bad,s24_bad,s25_bad,s26_bad,s27_bad,s28_bad,s29_bad,s30_bad,s31_bad,s32_bad,s33_bad,s34_bad,s35_bad,by simp⟩

def s37 : List W := [w4,w15,w21,w32,w40,w49,w59,w70,w81]

set_option maxRecDepth 16000 in
set_option maxHeartbeats 8000000 in
lemma s37_bad : bad 8 s37 := by
  exact ns 8 s37 (by decide) (by decide +kernel)

def s38 : List W := [w15,w21,w32,w38,w40,w49,w59,w70,w81]

set_option maxRecDepth 16000 in
set_option maxHeartbeats 8000000 in
lemma s38_bad : bad 8 s38 := by
  exact ns 8 s38 (by decide) (by decide +kernel)

def s39 : List W := [w4,w17,w21,w32,w38,w49,w70,w81]

set_option maxRecDepth 16000 in
set_option maxHeartbeats 8000000 in
lemma s39_bad : bad 7 s39 := by
  exact ns 7 s39 (by decide) (by decide +kernel)

def s40 : List W := [w4,w15,w23,w32,w38,w49,w70,w81]

set_option maxRecDepth 16000 in
set_option maxHeartbeats 8000000 in
lemma s40_bad : bad 7 s40 := by
  exact ns 7 s40 (by decide) (by decide +kernel)

def s41 : List W := [w4,w15,w21,w32,w38,w51,w70,w81]

set_option maxRecDepth 16000 in
set_option maxHeartbeats 8000000 in
lemma s41_bad : bad 7 s41 := by
  exact ns 7 s41 (by decide) (by decide +kernel)

def s42 : List W := [w4,w15,w21,w32,w38,w49,w70,w84]

set_option maxRecDepth 16000 in
set_option maxHeartbeats 8000000 in
lemma s42_bad : bad 7 s42 := by
  exact ns 7 s42 (by decide) (by decide +kernel)

def s43 : List W := [w2,w4,w28,w32,w38,w49,w70,w81]

set_option maxRecDepth 16000 in
set_option maxHeartbeats 8000000 in
lemma s43_bad : bad 7 s43 := by
  exact ns 7 s43 (by decide) (by decide +kernel)

def s44 : List W := [w2,w4,w21,w32,w38,w53,w70,w81]

set_option maxRecDepth 16000 in
set_option maxHeartbeats 8000000 in
lemma s44_bad : bad 7 s44 := by
  exact ns 7 s44 (by decide) (by decide +kernel)

def s45 : List W := [w2,w4,w21,w32,w38,w49,w74,w81]

set_option maxRecDepth 16000 in
set_option maxHeartbeats 8000000 in
lemma s45_bad : bad 7 s45 := by
  exact ns 7 s45 (by decide) (by decide +kernel)

def s46 : List W := [w2,w4,w15,w21,w46,w49,w70,w81]

set_option maxRecDepth 16000 in
set_option maxHeartbeats 8000000 in
lemma s46_bad : bad 7 s46 := by
  exact ns 7 s46 (by decide) (by decide +kernel)

def s47 : List W := [w2,w4,w15,w21,w32,w49,w70,w91]

set_option maxRecDepth 16000 in
set_option maxHeartbeats 8000000 in
lemma s47_bad : bad 7 s47 := by
  exact ns 7 s47 (by decide) (by decide +kernel)

def s48 : List W := [w2,w4,w15,w21,w32,w38,w49,w70,w81]

set_option maxRecDepth 16000 in
set_option maxHeartbeats 8000000 in
lemma s48_bad : bad 8 s48 := by
  apply np 7 s48 [s39,s40,s41,s42,s29,s43,s44,s45,s46,s47] (by decide) (by decide)
  · decide +kernel
  · simp only [List.forall_mem_cons]
    exact ⟨s39_bad,s40_bad,s41_bad,s42_bad,s29_bad,s43_bad,s44_bad,s45_bad,s46_bad,s47_bad,by simp⟩

def s49 : List W := [w15,w21,w32,w38,w49,w59,w70,w71,w81]

set_option maxRecDepth 16000 in
set_option maxHeartbeats 8000000 in
lemma s49_bad : bad 8 s49 := by
  exact ns 8 s49 (by decide) (by decide +kernel)

def s50 : List W := [w4,w15,w21,w32,w38,w49,w59,w70,w85]

set_option maxRecDepth 16000 in
set_option maxHeartbeats 8000000 in
lemma s50_bad : bad 8 s50 := by
  exact ns 8 s50 (by decide) (by decide +kernel)

def s51 : List W := [w4,w28,w32,w40,w49,w59,w70,w81]

set_option maxRecDepth 16000 in
set_option maxHeartbeats 8000000 in
lemma s51_bad : bad 7 s51 := by
  exact ns 7 s51 (by decide) (by decide +kernel)

def s52 : List W := [w28,w32,w38,w40,w49,w59,w70,w81]

set_option maxRecDepth 16000 in
set_option maxHeartbeats 8000000 in
lemma s52_bad : bad 7 s52 := by
  exact ns 7 s52 (by decide) (by decide +kernel)

def s53 : List W := [w4,w28,w32,w38,w49,w59,w70,w85]

set_option maxRecDepth 16000 in
set_option maxHeartbeats 8000000 in
lemma s53_bad : bad 7 s53 := by
  exact ns 7 s53 (by decide) (by decide +kernel)

def s54 : List W := [w4,w9,w28,w32,w49,w59,w70,w81]

set_option maxRecDepth 16000 in
set_option maxHeartbeats 8000000 in
lemma s54_bad : bad 7 s54 := by
  exact ns 7 s54 (by decide) (by decide +kernel)

def s55 : List W := [w4,w28,w32,w38,w58,w59,w70,w81]

set_option maxRecDepth 16000 in
set_option maxHeartbeats 8000000 in
lemma s55_bad : bad 7 s55 := by
  exact ns 7 s55 (by decide) (by decide +kernel)

def s56 : List W := [w4,w28,w32,w38,w49,w67,w70,w81]

set_option maxRecDepth 16000 in
set_option maxHeartbeats 8000000 in
lemma s56_bad : bad 7 s56 := by
  exact ns 7 s56 (by decide) (by decide +kernel)

def s57 : List W := [w4,w28,w32,w38,w49,w59,w78,w81]

set_option maxRecDepth 16000 in
set_option maxHeartbeats 8000000 in
lemma s57_bad : bad 7 s57 := by
  exact ns 7 s57 (by decide) (by decide +kernel)

def s58 : List W := [w4,w18,w28,w32,w38,w49,w59,w70]

set_option maxRecDepth 16000 in
set_option maxHeartbeats 8000000 in
lemma s58_bad : bad 7 s58 := by
  exact ns 7 s58 (by decide) (by decide +kernel)

def s59 : List W := [w4,w28,w46,w49,w59,w70,w81]

set_option maxRecDepth 16000 in
set_option maxHeartbeats 8000000 in
lemma s59_bad : bad 7 s59 := by
  exact ns 7 s59 (by decide) (by decide +kernel)

def s60 : List W := [w4,w28,w32,w46,w49,w59,w70,w81]

set_option maxRecDepth 16000 in
set_option maxHeartbeats 8000000 in
lemma s60_bad : bad 7 s60 := by
  exact ns 7 s60 (by decide) (by decide +kernel)

def s61 : List W := [w4,w28,w38,w46,w49,w59,w70,w81]

set_option maxRecDepth 16000 in
set_option maxHeartbeats 8000000 in
lemma s61_bad : bad 7 s61 := by
  exact ns 7 s61 (by decide) (by decide +kernel)

def s62 : List W := [w0,w4,w28,w32,w38,w49,w59,w81]

set_option maxRecDepth 16000 in
set_option maxHeartbeats 8000000 in
lemma s62_bad : bad 7 s62 := by
  exact ns 7 s62 (by decide) (by decide +kernel)

def s63 : List W := [w4,w28,w32,w38,w49,w59,w70,w88]

set_option maxRecDepth 16000 in
set_option maxHeartbeats 8000000 in
lemma s63_bad : bad 7 s63 := by
  exact ns 7 s63 (by decide) (by decide +kernel)

def s64 : List W := [w4,w28,w32,w49,w59,w70,w91]

set_option maxRecDepth 16000 in
set_option maxHeartbeats 8000000 in
lemma s64_bad : bad 7 s64 := by
  exact ns 7 s64 (by decide) (by decide +kernel)

def s65 : List W := [w4,w28,w32,w38,w49,w59,w70,w91]

set_option maxRecDepth 16000 in
set_option maxHeartbeats 8000000 in
lemma s65_bad : bad 7 s65 := by
  exact ns 7 s65 (by decide) (by decide +kernel)

def s66 : List W := [w4,w28,w32,w49,w59,w70,w81,w91]

set_option maxRecDepth 16000 in
set_option maxHeartbeats 8000000 in
lemma s66_bad : bad 7 s66 := by
  exact ns 7 s66 (by decide) (by decide +kernel)

def s67 : List W := [w4,w28,w32,w38,w49,w68,w70,w81]

set_option maxRecDepth 16000 in
set_option maxHeartbeats 8000000 in
lemma s67_bad : bad 7 s67 := by
  exact ns 7 s67 (by decide) (by decide +kernel)

def s68 : List W := [w4,w28,w32,w38,w49,w59,w79,w81]

set_option maxRecDepth 16000 in
set_option maxHeartbeats 8000000 in
lemma s68_bad : bad 7 s68 := by
  exact ns 7 s68 (by decide) (by decide +kernel)

def s69 : List W := [w4,w28,w32,w38,w49,w70,w81,w101]

set_option maxRecDepth 16000 in
set_option maxHeartbeats 8000000 in
lemma s69_bad : bad 7 s69 := by
  exact ns 7 s69 (by decide) (by decide +kernel)

def s70 : List W := [w4,w28,w32,w38,w49,w59,w70,w81]

set_option maxRecDepth 16000 in
set_option maxHeartbeats 8000000 in
lemma s70_bad : bad 8 s70 := by
  apply np 7 s70 [s15,s51,s52,s43,s53,s54,s55,s56,s57,s58,s59,s60,s61,s62,s63,s64,s65,s66,s67,s68,s69] (by decide) (by decide)
  · decide +kernel
  · simp only [List.forall_mem_cons]
    exact ⟨s15_bad,s51_bad,s52_bad,s43_bad,s53_bad,s54_bad,s55_bad,s56_bad,s57_bad,s58_bad,s59_bad,s60_bad,s61_bad,s62_bad,s63_bad,s64_bad,s65_bad,s66_bad,s67_bad,s68_bad,s69_bad,by simp⟩

def s71 : List W := [w4,w15,w28,w32,w38,w49,w59,w70,w81]

set_option maxRecDepth 16000 in
set_option maxHeartbeats 8000000 in
lemma s71_bad : bad 8 s71 := by
  exact ns 8 s71 (by decide) (by decide +kernel)

def s72 : List W := [w4,w28,w32,w38,w57,w59,w70,w81]

set_option maxRecDepth 16000 in
set_option maxHeartbeats 8000000 in
lemma s72_bad : bad 7 s72 := by
  exact ns 7 s72 (by decide) (by decide +kernel)

def s73 : List W := [w4,w28,w32,w38,w49,w66,w70,w81]

set_option maxRecDepth 16000 in
set_option maxHeartbeats 8000000 in
lemma s73_bad : bad 7 s73 := by
  exact ns 7 s73 (by decide) (by decide +kernel)

def s74 : List W := [w4,w28,w32,w38,w49,w59,w77,w81]

set_option maxRecDepth 16000 in
set_option maxHeartbeats 8000000 in
lemma s74_bad : bad 7 s74 := by
  exact ns 7 s74 (by decide) (by decide +kernel)

def s75 : List W := [w4,w21,w32,w38,w58,w59,w70,w81]

set_option maxRecDepth 16000 in
set_option maxHeartbeats 8000000 in
lemma s75_bad : bad 7 s75 := by
  exact ns 7 s75 (by decide) (by decide +kernel)

def s76 : List W := [w4,w21,w32,w38,w49,w59,w78,w81]

set_option maxRecDepth 16000 in
set_option maxHeartbeats 8000000 in
lemma s76_bad : bad 7 s76 := by
  exact ns 7 s76 (by decide) (by decide +kernel)

def s77 : List W := [w4,w21,w28,w46,w49,w59,w70,w81]

set_option maxRecDepth 16000 in
set_option maxHeartbeats 8000000 in
lemma s77_bad : bad 7 s77 := by
  exact ns 7 s77 (by decide) (by decide +kernel)

def s78 : List W := [w4,w21,w28,w32,w49,w59,w70,w91]

set_option maxRecDepth 16000 in
set_option maxHeartbeats 8000000 in
lemma s78_bad : bad 7 s78 := by
  exact ns 7 s78 (by decide) (by decide +kernel)

def s79 : List W := [w4,w21,w28,w32,w38,w49,w70,w101]

set_option maxRecDepth 16000 in
set_option maxHeartbeats 8000000 in
lemma s79_bad : bad 7 s79 := by
  exact ns 7 s79 (by decide) (by decide +kernel)

def s80 : List W := [w4,w21,w28,w32,w38,w49,w59,w70,w81]

set_option maxRecDepth 16000 in
set_option maxHeartbeats 8000000 in
lemma s80_bad : bad 8 s80 := by
  apply np 7 s80 [s17,s72,s73,s74,s58,s75,s76,s77,s78,s79] (by decide) (by decide)
  · decide +kernel
  · simp only [List.forall_mem_cons]
    exact ⟨s17_bad,s72_bad,s73_bad,s74_bad,s58_bad,s75_bad,s76_bad,s77_bad,s78_bad,s79_bad,by simp⟩

def s81 : List W := [w4,w9,w15,w21,w32,w49,w59,w70,w81]

set_option maxRecDepth 16000 in
set_option maxHeartbeats 8000000 in
lemma s81_bad : bad 8 s81 := by
  exact ns 8 s81 (by decide) (by decide +kernel)

def s82 : List W := [w4,w21,w32,w40,w53,w59,w70,w81]

set_option maxRecDepth 16000 in
set_option maxHeartbeats 8000000 in
lemma s82_bad : bad 7 s82 := by
  exact ns 7 s82 (by decide) (by decide +kernel)

def s83 : List W := [w21,w32,w38,w40,w53,w59,w70,w81]

set_option maxRecDepth 16000 in
set_option maxHeartbeats 8000000 in
lemma s83_bad : bad 7 s83 := by
  exact ns 7 s83 (by decide) (by decide +kernel)

def s84 : List W := [w4,w21,w32,w38,w53,w59,w70,w85]

set_option maxRecDepth 16000 in
set_option maxHeartbeats 8000000 in
lemma s84_bad : bad 7 s84 := by
  exact ns 7 s84 (by decide) (by decide +kernel)

def s85 : List W := [w4,w21,w32,w38,w53,w66,w70,w81]

set_option maxRecDepth 16000 in
set_option maxHeartbeats 8000000 in
lemma s85_bad : bad 7 s85 := by
  exact ns 7 s85 (by decide) (by decide +kernel)

def s86 : List W := [w4,w21,w32,w38,w53,w59,w77,w81]

set_option maxRecDepth 16000 in
set_option maxHeartbeats 8000000 in
lemma s86_bad : bad 7 s86 := by
  exact ns 7 s86 (by decide) (by decide +kernel)

def s87 : List W := [w4,w18,w21,w32,w38,w53,w59,w70]

set_option maxRecDepth 16000 in
set_option maxHeartbeats 8000000 in
lemma s87_bad : bad 7 s87 := by
  exact ns 7 s87 (by decide) (by decide +kernel)

def s88 : List W := [w4,w21,w46,w53,w59,w70,w81]

set_option maxRecDepth 16000 in
set_option maxHeartbeats 8000000 in
lemma s88_bad : bad 7 s88 := by
  exact ns 7 s88 (by decide) (by decide +kernel)

def s89 : List W := [w4,w21,w32,w46,w53,w59,w70,w81]

set_option maxRecDepth 16000 in
set_option maxHeartbeats 8000000 in
lemma s89_bad : bad 7 s89 := by
  exact ns 7 s89 (by decide) (by decide +kernel)

def s90 : List W := [w4,w21,w38,w46,w53,w59,w70,w81]

set_option maxRecDepth 16000 in
set_option maxHeartbeats 8000000 in
lemma s90_bad : bad 7 s90 := by
  exact ns 7 s90 (by decide) (by decide +kernel)

def s91 : List W := [w0,w4,w21,w32,w38,w53,w59,w81]

set_option maxRecDepth 16000 in
set_option maxHeartbeats 8000000 in
lemma s91_bad : bad 7 s91 := by
  exact ns 7 s91 (by decide) (by decide +kernel)

def s92 : List W := [w4,w21,w32,w38,w53,w59,w70,w88]

set_option maxRecDepth 16000 in
set_option maxHeartbeats 8000000 in
lemma s92_bad : bad 7 s92 := by
  exact ns 7 s92 (by decide) (by decide +kernel)

def s93 : List W := [w4,w9,w21,w32,w53,w59,w70,w81]

set_option maxRecDepth 16000 in
set_option maxHeartbeats 8000000 in
lemma s93_bad : bad 7 s93 := by
  exact ns 7 s93 (by decide) (by decide +kernel)

def s94 : List W := [w4,w21,w32,w38,w53,w59,w70,w91]

set_option maxRecDepth 16000 in
set_option maxHeartbeats 8000000 in
lemma s94_bad : bad 7 s94 := by
  exact ns 7 s94 (by decide) (by decide +kernel)

def s95 : List W := [w4,w21,w32,w38,w53,w69,w70,w81]

set_option maxRecDepth 16000 in
set_option maxHeartbeats 8000000 in
lemma s95_bad : bad 7 s95 := by
  exact ns 7 s95 (by decide) (by decide +kernel)

def s96 : List W := [w4,w21,w32,w38,w53,w59,w80,w81]

set_option maxRecDepth 16000 in
set_option maxHeartbeats 8000000 in
lemma s96_bad : bad 7 s96 := by
  exact ns 7 s96 (by decide) (by decide +kernel)

def s97 : List W := [w4,w21,w32,w38,w53,w70,w101]

set_option maxRecDepth 16000 in
set_option maxHeartbeats 8000000 in
lemma s97_bad : bad 7 s97 := by
  exact ns 7 s97 (by decide) (by decide +kernel)

def s98 : List W := [w4,w21,w32,w38,w53,w59,w70,w101]

set_option maxRecDepth 16000 in
set_option maxHeartbeats 8000000 in
lemma s98_bad : bad 7 s98 := by
  exact ns 7 s98 (by decide) (by decide +kernel)

def s99 : List W := [w4,w21,w32,w38,w53,w70,w81,w101]

set_option maxRecDepth 16000 in
set_option maxHeartbeats 8000000 in
lemma s99_bad : bad 7 s99 := by
  exact ns 7 s99 (by decide) (by decide +kernel)

def s100 : List W := [w4,w21,w32,w38,w53,w59,w70,w104]

set_option maxRecDepth 16000 in
set_option maxHeartbeats 8000000 in
lemma s100_bad : bad 7 s100 := by
  exact ns 7 s100 (by decide) (by decide +kernel)

def s101 : List W := [w4,w21,w32,w38,w53,w59,w70,w81]

set_option maxRecDepth 16000 in
set_option maxHeartbeats 8000000 in
lemma s101_bad : bad 8 s101 := by
  apply np 7 s101 [s18,s82,s83,s44,s84,s75,s85,s86,s87,s88,s89,s90,s91,s92,s93,s94,s95,s96,s97,s98,s99,s100] (by decide) (by decide)
  · decide +kernel
  · simp only [List.forall_mem_cons]
    exact ⟨s18_bad,s82_bad,s83_bad,s44_bad,s84_bad,s75_bad,s85_bad,s86_bad,s87_bad,s88_bad,s89_bad,s90_bad,s91_bad,s92_bad,s93_bad,s94_bad,s95_bad,s96_bad,s97_bad,s98_bad,s99_bad,s100_bad,by simp⟩

def s102 : List W := [w4,w15,w21,w32,w38,w53,w59,w70,w81]

set_option maxRecDepth 16000 in
set_option maxHeartbeats 8000000 in
lemma s102_bad : bad 8 s102 := by
  exact ns 8 s102 (by decide) (by decide +kernel)

def s103 : List W := [w4,w21,w32,w38,w49,w53,w59,w70,w81]

set_option maxRecDepth 16000 in
set_option maxHeartbeats 8000000 in
lemma s103_bad : bad 8 s103 := by
  exact ns 8 s103 (by decide) (by decide +kernel)

def s104 : List W := [w4,w15,w21,w32,w38,w49,w63,w70,w81]

set_option maxRecDepth 16000 in
set_option maxHeartbeats 8000000 in
lemma s104_bad : bad 8 s104 := by
  exact ns 8 s104 (by decide) (by decide +kernel)

def s105 : List W := [w21,w32,w38,w40,w49,w59,w74,w81]

set_option maxRecDepth 16000 in
set_option maxHeartbeats 8000000 in
lemma s105_bad : bad 7 s105 := by
  exact ns 7 s105 (by decide) (by decide +kernel)

def s106 : List W := [w4,w21,w32,w38,w49,w59,w74,w85]

set_option maxRecDepth 16000 in
set_option maxHeartbeats 8000000 in
lemma s106_bad : bad 7 s106 := by
  exact ns 7 s106 (by decide) (by decide +kernel)

def s107 : List W := [w4,w21,w32,w38,w57,w59,w74,w81]

set_option maxRecDepth 16000 in
set_option maxHeartbeats 8000000 in
lemma s107_bad : bad 7 s107 := by
  exact ns 7 s107 (by decide) (by decide +kernel)

def s108 : List W := [w4,w21,w32,w38,w49,w66,w74,w81]

set_option maxRecDepth 16000 in
set_option maxHeartbeats 8000000 in
lemma s108_bad : bad 7 s108 := by
  exact ns 7 s108 (by decide) (by decide +kernel)

def s109 : List W := [w4,w18,w21,w32,w38,w49,w59,w74]

set_option maxRecDepth 16000 in
set_option maxHeartbeats 8000000 in
lemma s109_bad : bad 7 s109 := by
  exact ns 7 s109 (by decide) (by decide +kernel)

def s110 : List W := [w4,w21,w46,w49,w59,w74,w81]

set_option maxRecDepth 16000 in
set_option maxHeartbeats 8000000 in
lemma s110_bad : bad 7 s110 := by
  exact ns 7 s110 (by decide) (by decide +kernel)

def s111 : List W := [w4,w21,w32,w46,w49,w59,w74,w81]

set_option maxRecDepth 16000 in
set_option maxHeartbeats 8000000 in
lemma s111_bad : bad 7 s111 := by
  exact ns 7 s111 (by decide) (by decide +kernel)

def s112 : List W := [w4,w21,w38,w46,w49,w59,w74,w81]

set_option maxRecDepth 16000 in
set_option maxHeartbeats 8000000 in
lemma s112_bad : bad 7 s112 := by
  exact ns 7 s112 (by decide) (by decide +kernel)

def s113 : List W := [w4,w21,w32,w38,w49,w59,w74,w88]

set_option maxRecDepth 16000 in
set_option maxHeartbeats 8000000 in
lemma s113_bad : bad 7 s113 := by
  exact ns 7 s113 (by decide) (by decide +kernel)

def s114 : List W := [w4,w9,w21,w32,w49,w59,w74,w81]

set_option maxRecDepth 16000 in
set_option maxHeartbeats 8000000 in
lemma s114_bad : bad 7 s114 := by
  exact ns 7 s114 (by decide) (by decide +kernel)

def s115 : List W := [w4,w21,w32,w38,w49,w59,w74,w91]

set_option maxRecDepth 16000 in
set_option maxHeartbeats 8000000 in
lemma s115_bad : bad 7 s115 := by
  exact ns 7 s115 (by decide) (by decide +kernel)

def s116 : List W := [w4,w21,w32,w38,w49,w68,w74,w81]

set_option maxRecDepth 16000 in
set_option maxHeartbeats 8000000 in
lemma s116_bad : bad 7 s116 := by
  exact ns 7 s116 (by decide) (by decide +kernel)

def s117 : List W := [w4,w21,w32,w38,w49,w59,w80,w81]

set_option maxRecDepth 16000 in
set_option maxHeartbeats 8000000 in
lemma s117_bad : bad 7 s117 := by
  exact ns 7 s117 (by decide) (by decide +kernel)

def s118 : List W := [w4,w21,w32,w38,w49,w59,w74,w98]

set_option maxRecDepth 16000 in
set_option maxHeartbeats 8000000 in
lemma s118_bad : bad 7 s118 := by
  exact ns 7 s118 (by decide) (by decide +kernel)

def s119 : List W := [w4,w21,w32,w38,w49,w74,w101]

set_option maxRecDepth 16000 in
set_option maxHeartbeats 8000000 in
lemma s119_bad : bad 7 s119 := by
  exact ns 7 s119 (by decide) (by decide +kernel)

def s120 : List W := [w4,w21,w32,w38,w49,w59,w74,w101]

set_option maxRecDepth 16000 in
set_option maxHeartbeats 8000000 in
lemma s120_bad : bad 7 s120 := by
  exact ns 7 s120 (by decide) (by decide +kernel)

def s121 : List W := [w4,w21,w32,w38,w49,w74,w81,w101]

set_option maxRecDepth 16000 in
set_option maxHeartbeats 8000000 in
lemma s121_bad : bad 7 s121 := by
  exact ns 7 s121 (by decide) (by decide +kernel)

def s122 : List W := [w4,w21,w32,w38,w49,w59,w74,w81]

set_option maxRecDepth 16000 in
set_option maxHeartbeats 8000000 in
lemma s122_bad : bad 8 s122 := by
  apply np 7 s122 [s105,s45,s106,s107,s108,s76,s109,s110,s111,s112,s113,s114,s115,s116,s117,s118,s119,s120,s121] (by decide) (by decide)
  · decide +kernel
  · simp only [List.forall_mem_cons]
    exact ⟨s105_bad,s45_bad,s106_bad,s107_bad,s108_bad,s76_bad,s109_bad,s110_bad,s111_bad,s112_bad,s113_bad,s114_bad,s115_bad,s116_bad,s117_bad,s118_bad,s119_bad,s120_bad,s121_bad,by simp⟩

def s123 : List W := [w4,w15,w21,w32,w38,w49,w59,w74,w81]

set_option maxRecDepth 16000 in
set_option maxHeartbeats 8000000 in
lemma s123_bad : bad 8 s123 := by
  exact ns 8 s123 (by decide) (by decide +kernel)

def s124 : List W := [w4,w21,w32,w38,w49,w59,w70,w74,w81]

set_option maxRecDepth 16000 in
set_option maxHeartbeats 8000000 in
lemma s124_bad : bad 8 s124 := by
  exact ns 8 s124 (by decide) (by decide +kernel)

def s125 : List W := [w4,w15,w32,w38,w57,w66,w70,w81]

set_option maxRecDepth 16000 in
set_option maxHeartbeats 8000000 in
lemma s125_bad : bad 7 s125 := by
  exact ns 7 s125 (by decide) (by decide +kernel)

def s126 : List W := [w4,w15,w32,w38,w57,w59,w77,w81]

set_option maxRecDepth 16000 in
set_option maxHeartbeats 8000000 in
lemma s126_bad : bad 7 s126 := by
  exact ns 7 s126 (by decide) (by decide +kernel)

def s127 : List W := [w4,w15,w18,w32,w38,w57,w59,w70]

set_option maxRecDepth 16000 in
set_option maxHeartbeats 8000000 in
lemma s127_bad : bad 7 s127 := by
  exact ns 7 s127 (by decide) (by decide +kernel)

def s128 : List W := [w4,w15,w21,w46,w57,w59,w70,w81]

set_option maxRecDepth 16000 in
set_option maxHeartbeats 8000000 in
lemma s128_bad : bad 7 s128 := by
  exact ns 7 s128 (by decide) (by decide +kernel)

def s129 : List W := [w4,w15,w21,w32,w57,w59,w70,w91]

set_option maxRecDepth 16000 in
set_option maxHeartbeats 8000000 in
lemma s129_bad : bad 7 s129 := by
  exact ns 7 s129 (by decide) (by decide +kernel)

def s130 : List W := [w4,w15,w21,w32,w38,w57,w70,w101]

set_option maxRecDepth 16000 in
set_option maxHeartbeats 8000000 in
lemma s130_bad : bad 7 s130 := by
  exact ns 7 s130 (by decide) (by decide +kernel)

def s131 : List W := [w4,w15,w21,w32,w38,w57,w59,w70,w81]

set_option maxRecDepth 16000 in
set_option maxHeartbeats 8000000 in
lemma s131_bad : bad 8 s131 := by
  apply np 7 s131 [s23,s72,s75,s107,s125,s126,s127,s128,s129,s130] (by decide) (by decide)
  · decide +kernel
  · simp only [List.forall_mem_cons]
    exact ⟨s23_bad,s72_bad,s75_bad,s107_bad,s125_bad,s126_bad,s127_bad,s128_bad,s129_bad,s130_bad,by simp⟩

def s132 : List W := [w4,w15,w21,w32,w38,w49,w66,w70,w81]

set_option maxRecDepth 16000 in
set_option maxHeartbeats 8000000 in
lemma s132_bad : bad 8 s132 := by
  exact ns 8 s132 (by decide) (by decide +kernel)

def s133 : List W := [w4,w15,w32,w38,w49,w66,w77,w81]

set_option maxRecDepth 16000 in
set_option maxHeartbeats 8000000 in
lemma s133_bad : bad 7 s133 := by
  exact ns 7 s133 (by decide) (by decide +kernel)

def s134 : List W := [w4,w15,w21,w46,w49,w59,w77,w81]

set_option maxRecDepth 16000 in
set_option maxHeartbeats 8000000 in
lemma s134_bad : bad 7 s134 := by
  exact ns 7 s134 (by decide) (by decide +kernel)

def s135 : List W := [w4,w15,w21,w32,w49,w59,w77,w91]

set_option maxRecDepth 16000 in
set_option maxHeartbeats 8000000 in
lemma s135_bad : bad 7 s135 := by
  exact ns 7 s135 (by decide) (by decide +kernel)

def s136 : List W := [w4,w15,w21,w32,w38,w49,w77,w101]

set_option maxRecDepth 16000 in
set_option maxHeartbeats 8000000 in
lemma s136_bad : bad 7 s136 := by
  exact ns 7 s136 (by decide) (by decide +kernel)

def s137 : List W := [w4,w15,w21,w32,w38,w49,w59,w77,w81]

set_option maxRecDepth 16000 in
set_option maxHeartbeats 8000000 in
lemma s137_bad : bad 8 s137 := by
  apply np 7 s137 [s25,s74,s86,s76,s126,s133,s134,s135,s136] (by decide) (by decide)
  · decide +kernel
  · simp only [List.forall_mem_cons]
    exact ⟨s25_bad,s74_bad,s86_bad,s76_bad,s126_bad,s133_bad,s134_bad,s135_bad,s136_bad,by simp⟩

def s138 : List W := [w15,w20,w21,w32,w38,w49,w59,w70]

set_option maxRecDepth 16000 in
set_option maxHeartbeats 8000000 in
lemma s138_bad : bad 7 s138 := by
  exact ns 7 s138 (by decide) (by decide +kernel)

def s139 : List W := [w4,w15,w21,w36,w38,w49,w59,w70]

set_option maxRecDepth 16000 in
set_option maxHeartbeats 8000000 in
lemma s139_bad : bad 7 s139 := by
  exact ns 7 s139 (by decide) (by decide +kernel)

def s140 : List W := [w4,w15,w21,w32,w42,w49,w59,w70]

set_option maxRecDepth 16000 in
set_option maxHeartbeats 8000000 in
lemma s140_bad : bad 7 s140 := by
  exact ns 7 s140 (by decide) (by decide +kernel)

def s141 : List W := [w4,w15,w21,w32,w38,w56,w59,w70]

set_option maxRecDepth 16000 in
set_option maxHeartbeats 8000000 in
lemma s141_bad : bad 7 s141 := by
  exact ns 7 s141 (by decide) (by decide +kernel)

def s142 : List W := [w4,w15,w21,w32,w38,w49,w64,w70]

set_option maxRecDepth 16000 in
set_option maxHeartbeats 8000000 in
lemma s142_bad : bad 7 s142 := by
  exact ns 7 s142 (by decide) (by decide +kernel)

def s143 : List W := [w4,w15,w21,w32,w38,w49,w59,w75]

set_option maxRecDepth 16000 in
set_option maxHeartbeats 8000000 in
lemma s143_bad : bad 7 s143 := by
  exact ns 7 s143 (by decide) (by decide +kernel)

def s144 : List W := [w4,w15,w18,w21,w46,w49,w59,w70]

set_option maxRecDepth 16000 in
set_option maxHeartbeats 8000000 in
lemma s144_bad : bad 7 s144 := by
  exact ns 7 s144 (by decide) (by decide +kernel)

def s145 : List W := [w4,w15,w18,w21,w32,w38,w49,w59,w70]

set_option maxRecDepth 16000 in
set_option maxHeartbeats 8000000 in
lemma s145_bad : bad 8 s145 := by
  apply np 7 s145 [s138,s26,s58,s87,s109,s139,s140,s141,s142,s143,s127,s144] (by decide) (by decide)
  · decide +kernel
  · simp only [List.forall_mem_cons]
    exact ⟨s138_bad,s26_bad,s58_bad,s87_bad,s109_bad,s139_bad,s140_bad,s141_bad,s142_bad,s143_bad,s127_bad,s144_bad,by simp⟩

def s146 : List W := [w15,w21,w46,w49,w59,w70,w71,w81]

set_option maxRecDepth 16000 in
set_option maxHeartbeats 8000000 in
lemma s146_bad : bad 7 s146 := by
  exact ns 7 s146 (by decide) (by decide +kernel)

def s147 : List W := [w4,w15,w21,w46,w49,w59,w70,w85]

set_option maxRecDepth 16000 in
set_option maxHeartbeats 8000000 in
lemma s147_bad : bad 7 s147 := by
  exact ns 7 s147 (by decide) (by decide +kernel)

def s148 : List W := [w4,w15,w28,w46,w49,w59,w70,w81]

set_option maxRecDepth 16000 in
set_option maxHeartbeats 8000000 in
lemma s148_bad : bad 7 s148 := by
  exact ns 7 s148 (by decide) (by decide +kernel)

def s149 : List W := [w4,w12,w21,w46,w49,w59,w70,w81]

set_option maxRecDepth 16000 in
set_option maxHeartbeats 8000000 in
lemma s149_bad : bad 7 s149 := by
  exact ns 7 s149 (by decide) (by decide +kernel)

def s150 : List W := [w4,w15,w21,w46,w53,w59,w70,w81]

set_option maxRecDepth 16000 in
set_option maxHeartbeats 8000000 in
lemma s150_bad : bad 7 s150 := by
  exact ns 7 s150 (by decide) (by decide +kernel)

def s151 : List W := [w4,w21,w46,w49,w53,w59,w70,w81]

set_option maxRecDepth 16000 in
set_option maxHeartbeats 8000000 in
lemma s151_bad : bad 7 s151 := by
  exact ns 7 s151 (by decide) (by decide +kernel)

def s152 : List W := [w4,w15,w21,w46,w49,w63,w70,w81]

set_option maxRecDepth 16000 in
set_option maxHeartbeats 8000000 in
lemma s152_bad : bad 7 s152 := by
  exact ns 7 s152 (by decide) (by decide +kernel)

def s153 : List W := [w4,w15,w21,w46,w49,w59,w74,w81]

set_option maxRecDepth 16000 in
set_option maxHeartbeats 8000000 in
lemma s153_bad : bad 7 s153 := by
  exact ns 7 s153 (by decide) (by decide +kernel)

def s154 : List W := [w4,w21,w46,w49,w59,w70,w74,w81]

set_option maxRecDepth 16000 in
set_option maxHeartbeats 8000000 in
lemma s154_bad : bad 7 s154 := by
  exact ns 7 s154 (by decide) (by decide +kernel)

def s155 : List W := [w4,w15,w21,w46,w49,w66,w70,w81]

set_option maxRecDepth 16000 in
set_option maxHeartbeats 8000000 in
lemma s155_bad : bad 7 s155 := by
  exact ns 7 s155 (by decide) (by decide +kernel)

def s156 : List W := [w0,w4,w15,w21,w46,w49,w59,w81]

set_option maxRecDepth 16000 in
set_option maxHeartbeats 8000000 in
lemma s156_bad : bad 7 s156 := by
  exact ns 7 s156 (by decide) (by decide +kernel)

def s157 : List W := [w4,w15,w21,w46,w49,w59,w70,w96]

set_option maxRecDepth 16000 in
set_option maxHeartbeats 8000000 in
lemma s157_bad : bad 7 s157 := by
  exact ns 7 s157 (by decide) (by decide +kernel)

def s158 : List W := [w4,w15,w21,w46,w49,w68,w70,w81]

set_option maxRecDepth 16000 in
set_option maxHeartbeats 8000000 in
lemma s158_bad : bad 7 s158 := by
  exact ns 7 s158 (by decide) (by decide +kernel)

def s159 : List W := [w4,w15,w21,w46,w49,w59,w79,w81]

set_option maxRecDepth 16000 in
set_option maxHeartbeats 8000000 in
lemma s159_bad : bad 7 s159 := by
  exact ns 7 s159 (by decide) (by decide +kernel)

def s160 : List W := [w4,w15,w21,w46,w49,w59,w70,w98]

set_option maxRecDepth 16000 in
set_option maxHeartbeats 8000000 in
lemma s160_bad : bad 7 s160 := by
  exact ns 7 s160 (by decide) (by decide +kernel)

def s161 : List W := [w4,w15,w21,w46,w49,w70,w101]

set_option maxRecDepth 16000 in
set_option maxHeartbeats 8000000 in
lemma s161_bad : bad 7 s161 := by
  exact ns 7 s161 (by decide) (by decide +kernel)

def s162 : List W := [w4,w15,w21,w46,w49,w59,w70,w101]

set_option maxRecDepth 16000 in
set_option maxHeartbeats 8000000 in
lemma s162_bad : bad 7 s162 := by
  exact ns 7 s162 (by decide) (by decide +kernel)

def s163 : List W := [w4,w15,w21,w46,w49,w70,w81,w101]

set_option maxRecDepth 16000 in
set_option maxHeartbeats 8000000 in
lemma s163_bad : bad 7 s163 := by
  exact ns 7 s163 (by decide) (by decide +kernel)

def s164 : List W := [w4,w15,w21,w46,w49,w59,w70,w104]

set_option maxRecDepth 16000 in
set_option maxHeartbeats 8000000 in
lemma s164_bad : bad 7 s164 := by
  exact ns 7 s164 (by decide) (by decide +kernel)

def s165 : List W := [w4,w15,w21,w46,w49,w59,w70,w81]

set_option maxRecDepth 16000 in
set_option maxHeartbeats 8000000 in
lemma s165_bad : bad 8 s165 := by
  apply np 7 s165 [s46,s146,s147,s59,s148,s77,s149,s88,s150,s151,s152,s110,s153,s154,s128,s155,s134,s144,s156,s157,s158,s159,s160,s161,s162,s163,s164] (by decide) (by decide)
  · decide +kernel
  · simp only [List.forall_mem_cons]
    exact ⟨s46_bad,s146_bad,s147_bad,s59_bad,s148_bad,s77_bad,s149_bad,s88_bad,s150_bad,s151_bad,s152_bad,s110_bad,s153_bad,s154_bad,s128_bad,s155_bad,s134_bad,s144_bad,s156_bad,s157_bad,s158_bad,s159_bad,s160_bad,s161_bad,s162_bad,s163_bad,s164_bad,by simp⟩

def s166 : List W := [w4,w15,w21,w32,w46,w49,w59,w70,w81]

set_option maxRecDepth 16000 in
set_option maxHeartbeats 8000000 in
lemma s166_bad : bad 8 s166 := by
  exact ns 8 s166 (by decide) (by decide +kernel)

def s167 : List W := [w4,w15,w21,w38,w46,w49,w59,w70,w81]

set_option maxRecDepth 16000 in
set_option maxHeartbeats 8000000 in
lemma s167_bad : bad 8 s167 := by
  exact ns 8 s167 (by decide) (by decide +kernel)

def s168 : List W := [w4,w16,w21,w32,w38,w49,w59,w81]

set_option maxRecDepth 16000 in
set_option maxHeartbeats 8000000 in
lemma s168_bad : bad 7 s168 := by
  exact ns 7 s168 (by decide) (by decide +kernel)

def s169 : List W := [w4,w15,w22,w32,w38,w49,w59,w81]

set_option maxRecDepth 16000 in
set_option maxHeartbeats 8000000 in
lemma s169_bad : bad 7 s169 := by
  exact ns 7 s169 (by decide) (by decide +kernel)

def s170 : List W := [w4,w15,w21,w32,w38,w50,w59,w81]

set_option maxRecDepth 16000 in
set_option maxHeartbeats 8000000 in
lemma s170_bad : bad 7 s170 := by
  exact ns 7 s170 (by decide) (by decide +kernel)

def s171 : List W := [w0,w4,w15,w21,w32,w49,w59,w91]

set_option maxRecDepth 16000 in
set_option maxHeartbeats 8000000 in
lemma s171_bad : bad 7 s171 := by
  exact ns 7 s171 (by decide) (by decide +kernel)

def s172 : List W := [w0,w4,w15,w21,w32,w38,w49,w101]

set_option maxRecDepth 16000 in
set_option maxHeartbeats 8000000 in
lemma s172_bad : bad 7 s172 := by
  exact ns 7 s172 (by decide) (by decide +kernel)

def s173 : List W := [w0,w4,w15,w21,w32,w38,w49,w59,w81]

set_option maxRecDepth 16000 in
set_option maxHeartbeats 8000000 in
lemma s173_bad : bad 8 s173 := by
  apply np 7 s173 [s168,s169,s170,s27,s62,s91,s156,s171,s172] (by decide) (by decide)
  · decide +kernel
  · simp only [List.forall_mem_cons]
    exact ⟨s168_bad,s169_bad,s170_bad,s27_bad,s62_bad,s91_bad,s156_bad,s171_bad,s172_bad,by simp⟩

def s174 : List W := [w4,w15,w21,w32,w38,w49,w59,w70,w88]

set_option maxRecDepth 16000 in
set_option maxHeartbeats 8000000 in
lemma s174_bad : bad 8 s174 := by
  exact ns 8 s174 (by decide) (by decide +kernel)

def s175 : List W := [w15,w21,w32,w49,w59,w70,w71,w91]

set_option maxRecDepth 16000 in
set_option maxHeartbeats 8000000 in
lemma s175_bad : bad 7 s175 := by
  exact ns 7 s175 (by decide) (by decide +kernel)

def s176 : List W := [w4,w15,w21,w32,w49,w59,w70,w93]

set_option maxRecDepth 16000 in
set_option maxHeartbeats 8000000 in
lemma s176_bad : bad 7 s176 := by
  exact ns 7 s176 (by decide) (by decide +kernel)

def s177 : List W := [w4,w15,w28,w32,w49,w59,w70,w91]

set_option maxRecDepth 16000 in
set_option maxHeartbeats 8000000 in
lemma s177_bad : bad 7 s177 := by
  exact ns 7 s177 (by decide) (by decide +kernel)

def s178 : List W := [w4,w15,w21,w32,w53,w59,w70,w91]

set_option maxRecDepth 16000 in
set_option maxHeartbeats 8000000 in
lemma s178_bad : bad 7 s178 := by
  exact ns 7 s178 (by decide) (by decide +kernel)

def s179 : List W := [w4,w15,w21,w32,w49,w63,w70,w91]

set_option maxRecDepth 16000 in
set_option maxHeartbeats 8000000 in
lemma s179_bad : bad 7 s179 := by
  exact ns 7 s179 (by decide) (by decide +kernel)

def s180 : List W := [w4,w15,w21,w32,w49,w59,w74,w91]

set_option maxRecDepth 16000 in
set_option maxHeartbeats 8000000 in
lemma s180_bad : bad 7 s180 := by
  exact ns 7 s180 (by decide) (by decide +kernel)

def s181 : List W := [w4,w15,w21,w32,w49,w66,w70,w91]

set_option maxRecDepth 16000 in
set_option maxHeartbeats 8000000 in
lemma s181_bad : bad 7 s181 := by
  exact ns 7 s181 (by decide) (by decide +kernel)

def s182 : List W := [w4,w15,w21,w32,w49,w59,w70,w96]

set_option maxRecDepth 16000 in
set_option maxHeartbeats 8000000 in
lemma s182_bad : bad 7 s182 := by
  exact ns 7 s182 (by decide) (by decide +kernel)

def s183 : List W := [w4,w15,w21,w32,w49,w68,w70,w91]

set_option maxRecDepth 16000 in
set_option maxHeartbeats 8000000 in
lemma s183_bad : bad 7 s183 := by
  exact ns 7 s183 (by decide) (by decide +kernel)

def s184 : List W := [w4,w15,w21,w32,w49,w59,w79,w91]

set_option maxRecDepth 16000 in
set_option maxHeartbeats 8000000 in
lemma s184_bad : bad 7 s184 := by
  exact ns 7 s184 (by decide) (by decide +kernel)

def s185 : List W := [w4,w15,w21,w32,w49,w59,w70,w91]

set_option maxRecDepth 16000 in
set_option maxHeartbeats 8000000 in
lemma s185_bad : bad 8 s185 := by
  apply np 7 s185 [s47,s175,s176,s64,s177,s78,s178,s179,s180,s129,s181,s135,s171,s182,s183,s184] (by decide) (by decide)
  · decide +kernel
  · simp only [List.forall_mem_cons]
    exact ⟨s47_bad,s175_bad,s176_bad,s64_bad,s177_bad,s78_bad,s178_bad,s179_bad,s180_bad,s129_bad,s181_bad,s135_bad,s171_bad,s182_bad,s183_bad,s184_bad,by simp⟩

def s186 : List W := [w4,w15,w21,w32,w38,w49,w59,w70,w91]

set_option maxRecDepth 16000 in
set_option maxHeartbeats 8000000 in
lemma s186_bad : bad 8 s186 := by
  exact ns 8 s186 (by decide) (by decide +kernel)

def s187 : List W := [w4,w15,w21,w32,w49,w59,w70,w81,w91]

set_option maxRecDepth 16000 in
set_option maxHeartbeats 8000000 in
lemma s187_bad : bad 8 s187 := by
  exact ns 8 s187 (by decide) (by decide +kernel)

def s188 : List W := [w4,w21,w32,w38,w53,w68,w70,w81]

set_option maxRecDepth 16000 in
set_option maxHeartbeats 8000000 in
lemma s188_bad : bad 7 s188 := by
  exact ns 7 s188 (by decide) (by decide +kernel)

def s189 : List W := [w4,w15,w21,w32,w38,w68,w79,w81]

set_option maxRecDepth 16000 in
set_option maxHeartbeats 8000000 in
lemma s189_bad : bad 7 s189 := by
  exact ns 7 s189 (by decide) (by decide +kernel)

def s190 : List W := [w4,w15,w21,w32,w38,w68,w70,w98]

set_option maxRecDepth 16000 in
set_option maxHeartbeats 8000000 in
lemma s190_bad : bad 7 s190 := by
  exact ns 7 s190 (by decide) (by decide +kernel)

def s191 : List W := [w4,w15,w21,w32,w38,w49,w70,w103]

set_option maxRecDepth 16000 in
set_option maxHeartbeats 8000000 in
lemma s191_bad : bad 7 s191 := by
  exact ns 7 s191 (by decide) (by decide +kernel)

def s192 : List W := [w4,w15,w21,w32,w38,w49,w68,w70,w81]

set_option maxRecDepth 16000 in
set_option maxHeartbeats 8000000 in
lemma s192_bad : bad 8 s192 := by
  apply np 7 s192 [s31,s67,s188,s116,s158,s183,s189,s190,s191] (by decide) (by decide)
  · decide +kernel
  · simp only [List.forall_mem_cons]
    exact ⟨s31_bad,s67_bad,s188_bad,s116_bad,s158_bad,s183_bad,s189_bad,s190_bad,s191_bad,by simp⟩

def s193 : List W := [w4,w21,w32,w38,w53,w59,w79,w81]

set_option maxRecDepth 16000 in
set_option maxHeartbeats 8000000 in
lemma s193_bad : bad 7 s193 := by
  exact ns 7 s193 (by decide) (by decide +kernel)

def s194 : List W := [w4,w15,w21,w32,w38,w59,w79,w98]

set_option maxRecDepth 16000 in
set_option maxHeartbeats 8000000 in
lemma s194_bad : bad 7 s194 := by
  exact ns 7 s194 (by decide) (by decide +kernel)

def s195 : List W := [w4,w15,w21,w32,w38,w49,w79,w101]

set_option maxRecDepth 16000 in
set_option maxHeartbeats 8000000 in
lemma s195_bad : bad 7 s195 := by
  exact ns 7 s195 (by decide) (by decide +kernel)

def s196 : List W := [w4,w15,w21,w32,w38,w49,w59,w79,w81]

set_option maxRecDepth 16000 in
set_option maxHeartbeats 8000000 in
lemma s196_bad : bad 8 s196 := by
  apply np 7 s196 [s32,s68,s193,s117,s159,s184,s189,s194,s195] (by decide) (by decide)
  · decide +kernel
  · simp only [List.forall_mem_cons]
    exact ⟨s32_bad,s68_bad,s193_bad,s117_bad,s159_bad,s184_bad,s189_bad,s194_bad,s195_bad,by simp⟩

def s197 : List W := [w4,w15,w21,w32,w38,w49,w59,w70,w98]

set_option maxRecDepth 16000 in
set_option maxHeartbeats 8000000 in
lemma s197_bad : bad 8 s197 := by
  exact ns 8 s197 (by decide) (by decide +kernel)

def s198 : List W := [w4,w15,w21,w32,w40,w49,w70,w101]

set_option maxRecDepth 16000 in
set_option maxHeartbeats 8000000 in
lemma s198_bad : bad 7 s198 := by
  exact ns 7 s198 (by decide) (by decide +kernel)

def s199 : List W := [w4,w9,w15,w21,w32,w49,w70,w101]

set_option maxRecDepth 16000 in
set_option maxHeartbeats 8000000 in
lemma s199_bad : bad 7 s199 := by
  exact ns 7 s199 (by decide) (by decide +kernel)

def s200 : List W := [w4,w15,w21,w32,w38,w53,w70,w101]

set_option maxRecDepth 16000 in
set_option maxHeartbeats 8000000 in
lemma s200_bad : bad 7 s200 := by
  exact ns 7 s200 (by decide) (by decide +kernel)

def s201 : List W := [w4,w21,w32,w38,w49,w53,w70,w101]

set_option maxRecDepth 16000 in
set_option maxHeartbeats 8000000 in
lemma s201_bad : bad 7 s201 := by
  exact ns 7 s201 (by decide) (by decide +kernel)

def s202 : List W := [w4,w15,w21,w32,w38,w49,w74,w101]

set_option maxRecDepth 16000 in
set_option maxHeartbeats 8000000 in
lemma s202_bad : bad 7 s202 := by
  exact ns 7 s202 (by decide) (by decide +kernel)

def s203 : List W := [w4,w21,w32,w38,w49,w70,w74,w101]

set_option maxRecDepth 16000 in
set_option maxHeartbeats 8000000 in
lemma s203_bad : bad 7 s203 := by
  exact ns 7 s203 (by decide) (by decide +kernel)

def s204 : List W := [w4,w15,w21,w32,w46,w49,w70,w101]

set_option maxRecDepth 16000 in
set_option maxHeartbeats 8000000 in
lemma s204_bad : bad 7 s204 := by
  exact ns 7 s204 (by decide) (by decide +kernel)

def s205 : List W := [w4,w15,w21,w38,w46,w49,w70,w101]

set_option maxRecDepth 16000 in
set_option maxHeartbeats 8000000 in
lemma s205_bad : bad 7 s205 := by
  exact ns 7 s205 (by decide) (by decide +kernel)

def s206 : List W := [w4,w15,w21,w32,w38,w49,w70,w101]

set_option maxRecDepth 16000 in
set_option maxHeartbeats 8000000 in
lemma s206_bad : bad 8 s206 := by
  apply np 7 s206 [s198,s79,s199,s97,s200,s201,s119,s202,s203,s130,s136,s161,s204,s205,s172,s195,s191] (by decide) (by decide)
  · decide +kernel
  · simp only [List.forall_mem_cons]
    exact ⟨s198_bad,s79_bad,s199_bad,s97_bad,s200_bad,s201_bad,s119_bad,s202_bad,s203_bad,s130_bad,s136_bad,s161_bad,s204_bad,s205_bad,s172_bad,s195_bad,s191_bad,by simp⟩

def s207 : List W := [w4,w15,w21,w32,w38,w49,w59,w70,w101]

set_option maxRecDepth 16000 in
set_option maxHeartbeats 8000000 in
lemma s207_bad : bad 8 s207 := by
  exact ns 8 s207 (by decide) (by decide +kernel)

def s208 : List W := [w4,w15,w21,w32,w38,w49,w70,w81,w101]

set_option maxRecDepth 16000 in
set_option maxHeartbeats 8000000 in
lemma s208_bad : bad 8 s208 := by
  exact ns 8 s208 (by decide) (by decide +kernel)

def s209 : List W := [w4,w15,w21,w32,w38,w49,w59,w70,w104]

set_option maxRecDepth 16000 in
set_option maxHeartbeats 8000000 in
lemma s209_bad : bad 8 s209 := by
  exact ns 8 s209 (by decide) (by decide +kernel)

def s210 : List W := [w4,w15,w21,w32,w38,w49,w59,w70,w81]

set_option maxRecDepth 16000 in
set_option maxHeartbeats 8000000 in
lemma s210_bad : bad 9 s210 := by
  apply np 8 s210 [s36,s37,s38,s48,s49,s50,s70,s71,s80,s81,s101,s102,s103,s104,s122,s123,s124,s131,s132,s137,s145,s165,s166,s167,s173,s174,s185,s186,s187,s192,s196,s197,s206,s207,s208,s209] (by decide) (by decide)
  · decide +kernel
  · simp only [List.forall_mem_cons]
    exact ⟨s36_bad,s37_bad,s38_bad,s48_bad,s49_bad,s50_bad,s70_bad,s71_bad,s80_bad,s81_bad,s101_bad,s102_bad,s103_bad,s104_bad,s122_bad,s123_bad,s124_bad,s131_bad,s132_bad,s137_bad,s145_bad,s165_bad,s166_bad,s167_bad,s173_bad,s174_bad,s185_bad,s186_bad,s187_bad,s192_bad,s196_bad,s197_bad,s206_bad,s207_bad,s208_bad,s209_bad,by simp⟩

def s211 : List W := [w4,w15,w21,w32,w39,w49,w59,w70,w81]

set_option maxRecDepth 16000 in
set_option maxHeartbeats 8000000 in
lemma s211_bad : bad 8 s211 := by
  exact ns 8 s211 (by decide) (by decide +kernel)

def s212 : List W := [w4,w15,w21,w32,w38,w49,w60,w70,w81]

set_option maxRecDepth 16000 in
set_option maxHeartbeats 8000000 in
lemma s212_bad : bad 8 s212 := by
  exact ns 8 s212 (by decide) (by decide +kernel)

def s213 : List W := [w1,w15,w21,w32,w40,w49,w59,w70,w81]

set_option maxRecDepth 16000 in
set_option maxHeartbeats 8000000 in
lemma s213_bad : bad 8 s213 := by
  exact ns 8 s213 (by decide) (by decide +kernel)

def s214 : List W := [w1,w15,w21,w32,w38,w49,w59,w71,w81]

set_option maxRecDepth 16000 in
set_option maxHeartbeats 8000000 in
lemma s214_bad : bad 8 s214 := by
  exact ns 8 s214 (by decide) (by decide +kernel)

def s215 : List W := [w1,w4,w28,w32,w38,w49,w59,w70,w81]

set_option maxRecDepth 16000 in
set_option maxHeartbeats 8000000 in
lemma s215_bad : bad 8 s215 := by
  exact ns 8 s215 (by decide) (by decide +kernel)

def s216 : List W := [w1,w4,w21,w32,w38,w53,w59,w70,w81]

set_option maxRecDepth 16000 in
set_option maxHeartbeats 8000000 in
lemma s216_bad : bad 8 s216 := by
  exact ns 8 s216 (by decide) (by decide +kernel)

def s217 : List W := [w1,w4,w21,w32,w38,w49,w59,w74,w81]

set_option maxRecDepth 16000 in
set_option maxHeartbeats 8000000 in
lemma s217_bad : bad 8 s217 := by
  exact ns 8 s217 (by decide) (by decide +kernel)

def s218 : List W := [w4,w15,w21,w46,w49,w60,w70,w81]

set_option maxRecDepth 16000 in
set_option maxHeartbeats 8000000 in
lemma s218_bad : bad 7 s218 := by
  exact ns 7 s218 (by decide) (by decide +kernel)

def s219 : List W := [w4,w15,w21,w46,w49,w59,w70,w83]

set_option maxRecDepth 16000 in
set_option maxHeartbeats 8000000 in
lemma s219_bad : bad 7 s219 := by
  exact ns 7 s219 (by decide) (by decide +kernel)

def s220 : List W := [w1,w15,w21,w46,w49,w59,w71,w81]

set_option maxRecDepth 16000 in
set_option maxHeartbeats 8000000 in
lemma s220_bad : bad 7 s220 := by
  exact ns 7 s220 (by decide) (by decide +kernel)

def s221 : List W := [w1,w4,w28,w46,w49,w59,w70,w81]

set_option maxRecDepth 16000 in
set_option maxHeartbeats 8000000 in
lemma s221_bad : bad 7 s221 := by
  exact ns 7 s221 (by decide) (by decide +kernel)

def s222 : List W := [w1,w4,w12,w21,w49,w59,w70,w81]

set_option maxRecDepth 16000 in
set_option maxHeartbeats 8000000 in
lemma s222_bad : bad 7 s222 := by
  exact ns 7 s222 (by decide) (by decide +kernel)

def s223 : List W := [w1,w4,w21,w46,w53,w59,w70,w81]

set_option maxRecDepth 16000 in
set_option maxHeartbeats 8000000 in
lemma s223_bad : bad 7 s223 := by
  exact ns 7 s223 (by decide) (by decide +kernel)

def s224 : List W := [w1,w4,w21,w46,w49,w59,w74,w81]

set_option maxRecDepth 16000 in
set_option maxHeartbeats 8000000 in
lemma s224_bad : bad 7 s224 := by
  exact ns 7 s224 (by decide) (by decide +kernel)

def s225 : List W := [w1,w4,w15,w21,w49,w59,w70,w96]

set_option maxRecDepth 16000 in
set_option maxHeartbeats 8000000 in
lemma s225_bad : bad 7 s225 := by
  exact ns 7 s225 (by decide) (by decide +kernel)

def s226 : List W := [w1,w4,w15,w21,w46,w59,w70,w98]

set_option maxRecDepth 16000 in
set_option maxHeartbeats 8000000 in
lemma s226_bad : bad 7 s226 := by
  exact ns 7 s226 (by decide) (by decide +kernel)

def s227 : List W := [w1,w4,w15,w21,w46,w49,w70,w101]

set_option maxRecDepth 16000 in
set_option maxHeartbeats 8000000 in
lemma s227_bad : bad 7 s227 := by
  exact ns 7 s227 (by decide) (by decide +kernel)

def s228 : List W := [w1,w4,w15,w21,w46,w49,w59,w104]

set_option maxRecDepth 16000 in
set_option maxHeartbeats 8000000 in
lemma s228_bad : bad 7 s228 := by
  exact ns 7 s228 (by decide) (by decide +kernel)

def s229 : List W := [w1,w4,w15,w21,w46,w49,w59,w70,w81]

set_option maxRecDepth 16000 in
set_option maxHeartbeats 8000000 in
lemma s229_bad : bad 8 s229 := by
  apply np 7 s229 [s218,s156,s219,s220,s221,s222,s223,s224,s225,s226,s227,s228] (by decide) (by decide)
  · decide +kernel
  · simp only [List.forall_mem_cons]
    exact ⟨s218_bad,s156_bad,s219_bad,s220_bad,s221_bad,s222_bad,s223_bad,s224_bad,s225_bad,s226_bad,s227_bad,s228_bad,by simp⟩

def s230 : List W := [w1,w4,w15,w21,w32,w49,w59,w70,w91]

set_option maxRecDepth 16000 in
set_option maxHeartbeats 8000000 in
lemma s230_bad : bad 8 s230 := by
  exact ns 8 s230 (by decide) (by decide +kernel)

def s231 : List W := [w1,w4,w15,w21,w32,w38,w59,w70,w98]

set_option maxRecDepth 16000 in
set_option maxHeartbeats 8000000 in
lemma s231_bad : bad 8 s231 := by
  exact ns 8 s231 (by decide) (by decide +kernel)

def s232 : List W := [w1,w4,w15,w21,w32,w38,w49,w70,w101]

set_option maxRecDepth 16000 in
set_option maxHeartbeats 8000000 in
lemma s232_bad : bad 8 s232 := by
  exact ns 8 s232 (by decide) (by decide +kernel)

def s233 : List W := [w1,w4,w15,w21,w32,w38,w49,w59,w104]

set_option maxRecDepth 16000 in
set_option maxHeartbeats 8000000 in
lemma s233_bad : bad 8 s233 := by
  exact ns 8 s233 (by decide) (by decide +kernel)

def s234 : List W := [w1,w4,w15,w21,w32,w38,w49,w59,w70,w81]

set_option maxRecDepth 16000 in
set_option maxHeartbeats 8000000 in
lemma s234_bad : bad 9 s234 := by
  apply np 8 s234 [s211,s212,s173,s0,s213,s214,s215,s216,s217,s229,s11,s230,s231,s232,s233] (by decide) (by decide)
  · decide +kernel
  · simp only [List.forall_mem_cons]
    exact ⟨s211_bad,s212_bad,s173_bad,s0_bad,s213_bad,s214_bad,s215_bad,s216_bad,s217_bad,s229_bad,s11_bad,s230_bad,s231_bad,s232_bad,s233_bad,by simp⟩

def s235 : List W := [w15,w21,w32,w33,w38,w49,w59,w70,w81]

set_option maxRecDepth 16000 in
set_option maxHeartbeats 8000000 in
lemma s235_bad : bad 8 s235 := by
  exact ns 8 s235 (by decide) (by decide +kernel)

def s236 : List W := [w15,w21,w31,w32,w40,w49,w59,w70,w81]

set_option maxRecDepth 16000 in
set_option maxHeartbeats 8000000 in
lemma s236_bad : bad 8 s236 := by
  exact ns 8 s236 (by decide) (by decide +kernel)

def s237 : List W := [w4,w28,w31,w32,w38,w49,w59,w70,w81]

set_option maxRecDepth 16000 in
set_option maxHeartbeats 8000000 in
lemma s237_bad : bad 8 s237 := by
  exact ns 8 s237 (by decide) (by decide +kernel)

def s238 : List W := [w4,w21,w31,w32,w38,w53,w59,w70,w81]

set_option maxRecDepth 16000 in
set_option maxHeartbeats 8000000 in
lemma s238_bad : bad 8 s238 := by
  exact ns 8 s238 (by decide) (by decide +kernel)

def s239 : List W := [w4,w21,w31,w32,w38,w49,w63,w70,w81]

set_option maxRecDepth 16000 in
set_option maxHeartbeats 8000000 in
lemma s239_bad : bad 8 s239 := by
  exact ns 8 s239 (by decide) (by decide +kernel)

def s240 : List W := [w4,w21,w31,w32,w38,w49,w59,w74,w81]

set_option maxRecDepth 16000 in
set_option maxHeartbeats 8000000 in
lemma s240_bad : bad 8 s240 := by
  exact ns 8 s240 (by decide) (by decide +kernel)

def s241 : List W := [w4,w15,w21,w32,w45,w49,w59,w70,w81]

set_option maxRecDepth 16000 in
set_option maxHeartbeats 8000000 in
lemma s241_bad : bad 8 s241 := by
  exact ns 8 s241 (by decide) (by decide +kernel)

def s242 : List W := [w4,w15,w21,w32,w38,w49,w59,w70,w87]

set_option maxRecDepth 16000 in
set_option maxHeartbeats 8000000 in
lemma s242_bad : bad 8 s242 := by
  exact ns 8 s242 (by decide) (by decide +kernel)

def s243 : List W := [w4,w15,w21,w31,w46,w49,w59,w70,w81]

set_option maxRecDepth 16000 in
set_option maxHeartbeats 8000000 in
lemma s243_bad : bad 8 s243 := by
  exact ns 8 s243 (by decide) (by decide +kernel)

def s244 : List W := [w4,w15,w21,w31,w32,w49,w59,w70,w91]

set_option maxRecDepth 16000 in
set_option maxHeartbeats 8000000 in
lemma s244_bad : bad 8 s244 := by
  exact ns 8 s244 (by decide) (by decide +kernel)

def s245 : List W := [w4,w15,w21,w31,w32,w38,w49,w70,w101]

set_option maxRecDepth 16000 in
set_option maxHeartbeats 8000000 in
lemma s245_bad : bad 8 s245 := by
  exact ns 8 s245 (by decide) (by decide +kernel)

def s246 : List W := [w4,w15,w21,w31,w32,w38,w49,w59,w70,w81]

set_option maxRecDepth 16000 in
set_option maxHeartbeats 8000000 in
lemma s246_bad : bad 9 s246 := by
  apply np 8 s246 [s235,s236,s237,s238,s239,s240,s241,s242,s243,s244,s245] (by decide) (by decide)
  · decide +kernel
  · simp only [List.forall_mem_cons]
    exact ⟨s235_bad,s236_bad,s237_bad,s238_bad,s239_bad,s240_bad,s241_bad,s242_bad,s243_bad,s244_bad,s245_bad,by simp⟩

def s247 : List W := [w28,w33,w39,w49,w59,w70,w81]

set_option maxRecDepth 16000 in
set_option maxHeartbeats 8000000 in
lemma s247_bad : bad 7 s247 := by
  exact ns 7 s247 (by decide) (by decide +kernel)

def s248 : List W := [w15,w28,w33,w39,w49,w59,w70,w81]

set_option maxRecDepth 16000 in
set_option maxHeartbeats 8000000 in
lemma s248_bad : bad 7 s248 := by
  exact ns 7 s248 (by decide) (by decide +kernel)

def s249 : List W := [w21,w28,w33,w39,w49,w59,w70,w81]

set_option maxRecDepth 16000 in
set_option maxHeartbeats 8000000 in
lemma s249_bad : bad 7 s249 := by
  exact ns 7 s249 (by decide) (by decide +kernel)

def s250 : List W := [w21,w33,w39,w53,w59,w70,w81]

set_option maxRecDepth 16000 in
set_option maxHeartbeats 8000000 in
lemma s250_bad : bad 7 s250 := by
  exact ns 7 s250 (by decide) (by decide +kernel)

def s251 : List W := [w15,w21,w33,w39,w53,w59,w70,w81]

set_option maxRecDepth 16000 in
set_option maxHeartbeats 8000000 in
lemma s251_bad : bad 7 s251 := by
  exact ns 7 s251 (by decide) (by decide +kernel)

def s252 : List W := [w21,w33,w39,w49,w53,w59,w70,w81]

set_option maxRecDepth 16000 in
set_option maxHeartbeats 8000000 in
lemma s252_bad : bad 7 s252 := by
  exact ns 7 s252 (by decide) (by decide +kernel)

def s253 : List W := [w15,w21,w33,w39,w49,w63,w70,w81]

set_option maxRecDepth 16000 in
set_option maxHeartbeats 8000000 in
lemma s253_bad : bad 7 s253 := by
  exact ns 7 s253 (by decide) (by decide +kernel)

def s254 : List W := [w15,w21,w33,w39,w49,w59,w74,w81]

set_option maxRecDepth 16000 in
set_option maxHeartbeats 8000000 in
lemma s254_bad : bad 7 s254 := by
  exact ns 7 s254 (by decide) (by decide +kernel)

def s255 : List W := [w15,w21,w33,w39,w57,w59,w70,w81]

set_option maxRecDepth 16000 in
set_option maxHeartbeats 8000000 in
lemma s255_bad : bad 7 s255 := by
  exact ns 7 s255 (by decide) (by decide +kernel)

def s256 : List W := [w15,w21,w33,w39,w49,w66,w70,w81]

set_option maxRecDepth 16000 in
set_option maxHeartbeats 8000000 in
lemma s256_bad : bad 7 s256 := by
  exact ns 7 s256 (by decide) (by decide +kernel)

def s257 : List W := [w15,w21,w33,w39,w49,w59,w77,w81]

set_option maxRecDepth 16000 in
set_option maxHeartbeats 8000000 in
lemma s257_bad : bad 7 s257 := by
  exact ns 7 s257 (by decide) (by decide +kernel)

def s258 : List W := [w15,w18,w21,w33,w39,w49,w59,w70]

set_option maxRecDepth 16000 in
set_option maxHeartbeats 8000000 in
lemma s258_bad : bad 7 s258 := by
  exact ns 7 s258 (by decide) (by decide +kernel)

def s259 : List W := [w2,w15,w21,w33,w39,w49,w70,w81]

set_option maxRecDepth 16000 in
set_option maxHeartbeats 8000000 in
lemma s259_bad : bad 7 s259 := by
  exact ns 7 s259 (by decide) (by decide +kernel)

def s260 : List W := [w15,w21,w33,w39,w49,w59,w70,w89]

set_option maxRecDepth 16000 in
set_option maxHeartbeats 8000000 in
lemma s260_bad : bad 7 s260 := by
  exact ns 7 s260 (by decide) (by decide +kernel)

def s261 : List W := [w0,w15,w21,w33,w39,w49,w59,w81]

set_option maxRecDepth 16000 in
set_option maxHeartbeats 8000000 in
lemma s261_bad : bad 7 s261 := by
  exact ns 7 s261 (by decide) (by decide +kernel)

def s262 : List W := [w15,w21,w33,w39,w49,w59,w70,w92]

set_option maxRecDepth 16000 in
set_option maxHeartbeats 8000000 in
lemma s262_bad : bad 7 s262 := by
  exact ns 7 s262 (by decide) (by decide +kernel)

def s263 : List W := [w15,w21,w33,w39,w49,w68,w70,w81]

set_option maxRecDepth 16000 in
set_option maxHeartbeats 8000000 in
lemma s263_bad : bad 7 s263 := by
  exact ns 7 s263 (by decide) (by decide +kernel)

def s264 : List W := [w15,w21,w33,w39,w49,w59,w79,w81]

set_option maxRecDepth 16000 in
set_option maxHeartbeats 8000000 in
lemma s264_bad : bad 7 s264 := by
  exact ns 7 s264 (by decide) (by decide +kernel)

def s265 : List W := [w15,w21,w33,w39,w49,w59,w70,w98]

set_option maxRecDepth 16000 in
set_option maxHeartbeats 8000000 in
lemma s265_bad : bad 7 s265 := by
  exact ns 7 s265 (by decide) (by decide +kernel)

def s266 : List W := [w15,w21,w33,w39,w49,w59,w70,w101]

set_option maxRecDepth 16000 in
set_option maxHeartbeats 8000000 in
lemma s266_bad : bad 7 s266 := by
  exact ns 7 s266 (by decide) (by decide +kernel)

def s267 : List W := [w15,w21,w33,w39,w49,w59,w70,w104]

set_option maxRecDepth 16000 in
set_option maxHeartbeats 8000000 in
lemma s267_bad : bad 7 s267 := by
  exact ns 7 s267 (by decide) (by decide +kernel)

def s268 : List W := [w15,w21,w33,w39,w49,w59,w70,w81]

set_option maxRecDepth 16000 in
set_option maxHeartbeats 8000000 in
lemma s268_bad : bad 8 s268 := by
  apply np 7 s268 [s247,s248,s249,s250,s251,s252,s253,s254,s255,s256,s257,s258,s259,s260,s261,s262,s263,s264,s265,s266,s267] (by decide) (by decide)
  · decide +kernel
  · simp only [List.forall_mem_cons]
    exact ⟨s247_bad,s248_bad,s249_bad,s250_bad,s251_bad,s252_bad,s253_bad,s254_bad,s255_bad,s256_bad,s257_bad,s258_bad,s259_bad,s260_bad,s261_bad,s262_bad,s263_bad,s264_bad,s265_bad,s266_bad,s267_bad,by simp⟩

def s269 : List W := [w4,w15,w21,w33,w39,w49,w59,w70,w81]

set_option maxRecDepth 16000 in
set_option maxHeartbeats 8000000 in
lemma s269_bad : bad 8 s269 := by
  exact ns 8 s269 (by decide) (by decide +kernel)

def s270 : List W := [w15,w21,w31,w33,w39,w49,w59,w70,w81]

set_option maxRecDepth 16000 in
set_option maxHeartbeats 8000000 in
lemma s270_bad : bad 8 s270 := by
  exact ns 8 s270 (by decide) (by decide +kernel)

def s271 : List W := [w4,w17,w21,w31,w39,w49,w70,w81]

set_option maxRecDepth 16000 in
set_option maxHeartbeats 8000000 in
lemma s271_bad : bad 7 s271 := by
  exact ns 7 s271 (by decide) (by decide +kernel)

def s272 : List W := [w4,w15,w23,w31,w39,w49,w70,w81]

set_option maxRecDepth 16000 in
set_option maxHeartbeats 8000000 in
lemma s272_bad : bad 7 s272 := by
  exact ns 7 s272 (by decide) (by decide +kernel)

def s273 : List W := [w4,w15,w21,w31,w39,w51,w70,w81]

set_option maxRecDepth 16000 in
set_option maxHeartbeats 8000000 in
lemma s273_bad : bad 7 s273 := by
  exact ns 7 s273 (by decide) (by decide +kernel)

def s274 : List W := [w4,w15,w21,w31,w39,w49,w70,w84]

set_option maxRecDepth 16000 in
set_option maxHeartbeats 8000000 in
lemma s274_bad : bad 7 s274 := by
  exact ns 7 s274 (by decide) (by decide +kernel)

def s275 : List W := [w2,w4,w28,w31,w39,w49,w70,w81]

set_option maxRecDepth 16000 in
set_option maxHeartbeats 8000000 in
lemma s275_bad : bad 7 s275 := by
  exact ns 7 s275 (by decide) (by decide +kernel)

def s276 : List W := [w2,w4,w21,w31,w39,w53,w70,w81]

set_option maxRecDepth 16000 in
set_option maxHeartbeats 8000000 in
lemma s276_bad : bad 7 s276 := by
  exact ns 7 s276 (by decide) (by decide +kernel)

def s277 : List W := [w2,w4,w21,w31,w39,w49,w74,w81]

set_option maxRecDepth 16000 in
set_option maxHeartbeats 8000000 in
lemma s277_bad : bad 7 s277 := by
  exact ns 7 s277 (by decide) (by decide +kernel)

def s278 : List W := [w2,w4,w15,w21,w39,w49,w70,w87]

set_option maxRecDepth 16000 in
set_option maxHeartbeats 8000000 in
lemma s278_bad : bad 7 s278 := by
  exact ns 7 s278 (by decide) (by decide +kernel)

def s279 : List W := [w2,w4,w15,w21,w31,w39,w49,w70,w81]

set_option maxRecDepth 16000 in
set_option maxHeartbeats 8000000 in
lemma s279_bad : bad 8 s279 := by
  apply np 7 s279 [s271,s272,s273,s274,s259,s275,s276,s277,s46,s278] (by decide) (by decide)
  · decide +kernel
  · simp only [List.forall_mem_cons]
    exact ⟨s271_bad,s272_bad,s273_bad,s274_bad,s259_bad,s275_bad,s276_bad,s277_bad,s46_bad,s278_bad,by simp⟩

def s280 : List W := [w15,w21,w31,w39,w49,w59,w70,w71,w81]

set_option maxRecDepth 16000 in
set_option maxHeartbeats 8000000 in
lemma s280_bad : bad 8 s280 := by
  exact ns 8 s280 (by decide) (by decide +kernel)

def s281 : List W := [w4,w15,w21,w31,w39,w49,w59,w70,w85]

set_option maxRecDepth 16000 in
set_option maxHeartbeats 8000000 in
lemma s281_bad : bad 8 s281 := by
  exact ns 8 s281 (by decide) (by decide +kernel)

def s282 : List W := [w4,w28,w33,w39,w49,w59,w70,w81]

set_option maxRecDepth 16000 in
set_option maxHeartbeats 8000000 in
lemma s282_bad : bad 7 s282 := by
  exact ns 7 s282 (by decide) (by decide +kernel)

def s283 : List W := [w28,w31,w33,w39,w49,w59,w70,w81]

set_option maxRecDepth 16000 in
set_option maxHeartbeats 8000000 in
lemma s283_bad : bad 7 s283 := by
  exact ns 7 s283 (by decide) (by decide +kernel)

def s284 : List W := [w4,w28,w31,w39,w49,w59,w70,w85]

set_option maxRecDepth 16000 in
set_option maxHeartbeats 8000000 in
lemma s284_bad : bad 7 s284 := by
  exact ns 7 s284 (by decide) (by decide +kernel)

def s285 : List W := [w4,w6,w28,w39,w49,w59,w70,w81]

set_option maxRecDepth 16000 in
set_option maxHeartbeats 8000000 in
lemma s285_bad : bad 7 s285 := by
  exact ns 7 s285 (by decide) (by decide +kernel)

def s286 : List W := [w4,w28,w31,w39,w58,w59,w70,w81]

set_option maxRecDepth 16000 in
set_option maxHeartbeats 8000000 in
lemma s286_bad : bad 7 s286 := by
  exact ns 7 s286 (by decide) (by decide +kernel)

def s287 : List W := [w4,w28,w31,w39,w49,w67,w70,w81]

set_option maxRecDepth 16000 in
set_option maxHeartbeats 8000000 in
lemma s287_bad : bad 7 s287 := by
  exact ns 7 s287 (by decide) (by decide +kernel)

def s288 : List W := [w4,w28,w31,w39,w49,w59,w78,w81]

set_option maxRecDepth 16000 in
set_option maxHeartbeats 8000000 in
lemma s288_bad : bad 7 s288 := by
  exact ns 7 s288 (by decide) (by decide +kernel)

def s289 : List W := [w4,w18,w28,w31,w39,w49,w59,w70]

set_option maxRecDepth 16000 in
set_option maxHeartbeats 8000000 in
lemma s289_bad : bad 7 s289 := by
  exact ns 7 s289 (by decide) (by decide +kernel)

def s290 : List W := [w4,w28,w31,w46,w49,w59,w70,w81]

set_option maxRecDepth 16000 in
set_option maxHeartbeats 8000000 in
lemma s290_bad : bad 7 s290 := by
  exact ns 7 s290 (by decide) (by decide +kernel)

def s291 : List W := [w4,w28,w39,w46,w49,w59,w70,w81]

set_option maxRecDepth 16000 in
set_option maxHeartbeats 8000000 in
lemma s291_bad : bad 7 s291 := by
  exact ns 7 s291 (by decide) (by decide +kernel)

def s292 : List W := [w4,w28,w39,w49,w59,w70,w87]

set_option maxRecDepth 16000 in
set_option maxHeartbeats 8000000 in
lemma s292_bad : bad 7 s292 := by
  exact ns 7 s292 (by decide) (by decide +kernel)

def s293 : List W := [w4,w28,w31,w39,w49,w59,w70,w87]

set_option maxRecDepth 16000 in
set_option maxHeartbeats 8000000 in
lemma s293_bad : bad 7 s293 := by
  exact ns 7 s293 (by decide) (by decide +kernel)

def s294 : List W := [w4,w28,w39,w49,w59,w70,w81,w87]

set_option maxRecDepth 16000 in
set_option maxHeartbeats 8000000 in
lemma s294_bad : bad 7 s294 := by
  exact ns 7 s294 (by decide) (by decide +kernel)

def s295 : List W := [w0,w4,w28,w31,w39,w49,w59,w81]

set_option maxRecDepth 16000 in
set_option maxHeartbeats 8000000 in
lemma s295_bad : bad 7 s295 := by
  exact ns 7 s295 (by decide) (by decide +kernel)

def s296 : List W := [w4,w28,w31,w39,w49,w59,w70,w92]

set_option maxRecDepth 16000 in
set_option maxHeartbeats 8000000 in
lemma s296_bad : bad 7 s296 := by
  exact ns 7 s296 (by decide) (by decide +kernel)

def s297 : List W := [w4,w28,w31,w39,w49,w68,w70,w81]

set_option maxRecDepth 16000 in
set_option maxHeartbeats 8000000 in
lemma s297_bad : bad 7 s297 := by
  exact ns 7 s297 (by decide) (by decide +kernel)

def s298 : List W := [w4,w28,w31,w39,w49,w59,w79,w81]

set_option maxRecDepth 16000 in
set_option maxHeartbeats 8000000 in
lemma s298_bad : bad 7 s298 := by
  exact ns 7 s298 (by decide) (by decide +kernel)

def s299 : List W := [w4,w28,w31,w39,w49,w70,w81,w101]

set_option maxRecDepth 16000 in
set_option maxHeartbeats 8000000 in
lemma s299_bad : bad 7 s299 := by
  exact ns 7 s299 (by decide) (by decide +kernel)

def s300 : List W := [w4,w28,w31,w39,w49,w59,w70,w81]

set_option maxRecDepth 16000 in
set_option maxHeartbeats 8000000 in
lemma s300_bad : bad 8 s300 := by
  apply np 7 s300 [s247,s282,s283,s275,s284,s285,s286,s287,s288,s289,s59,s290,s291,s292,s293,s294,s295,s296,s297,s298,s299] (by decide) (by decide)
  · decide +kernel
  · simp only [List.forall_mem_cons]
    exact ⟨s247_bad,s282_bad,s283_bad,s275_bad,s284_bad,s285_bad,s286_bad,s287_bad,s288_bad,s289_bad,s59_bad,s290_bad,s291_bad,s292_bad,s293_bad,s294_bad,s295_bad,s296_bad,s297_bad,s298_bad,s299_bad,by simp⟩

def s301 : List W := [w4,w15,w28,w31,w39,w49,w59,w70,w81]

set_option maxRecDepth 16000 in
set_option maxHeartbeats 8000000 in
lemma s301_bad : bad 8 s301 := by
  exact ns 8 s301 (by decide) (by decide +kernel)

def s302 : List W := [w4,w28,w31,w39,w57,w59,w70,w81]

set_option maxRecDepth 16000 in
set_option maxHeartbeats 8000000 in
lemma s302_bad : bad 7 s302 := by
  exact ns 7 s302 (by decide) (by decide +kernel)

def s303 : List W := [w4,w28,w31,w39,w49,w66,w70,w81]

set_option maxRecDepth 16000 in
set_option maxHeartbeats 8000000 in
lemma s303_bad : bad 7 s303 := by
  exact ns 7 s303 (by decide) (by decide +kernel)

def s304 : List W := [w4,w28,w31,w39,w49,w59,w77,w81]

set_option maxRecDepth 16000 in
set_option maxHeartbeats 8000000 in
lemma s304_bad : bad 7 s304 := by
  exact ns 7 s304 (by decide) (by decide +kernel)

def s305 : List W := [w4,w21,w31,w39,w58,w59,w70,w81]

set_option maxRecDepth 16000 in
set_option maxHeartbeats 8000000 in
lemma s305_bad : bad 7 s305 := by
  exact ns 7 s305 (by decide) (by decide +kernel)

def s306 : List W := [w4,w21,w31,w39,w49,w59,w78,w81]

set_option maxRecDepth 16000 in
set_option maxHeartbeats 8000000 in
lemma s306_bad : bad 7 s306 := by
  exact ns 7 s306 (by decide) (by decide +kernel)

def s307 : List W := [w4,w21,w28,w39,w49,w59,w70,w87]

set_option maxRecDepth 16000 in
set_option maxHeartbeats 8000000 in
lemma s307_bad : bad 7 s307 := by
  exact ns 7 s307 (by decide) (by decide +kernel)

def s308 : List W := [w4,w21,w28,w31,w39,w49,w70,w101]

set_option maxRecDepth 16000 in
set_option maxHeartbeats 8000000 in
lemma s308_bad : bad 7 s308 := by
  exact ns 7 s308 (by decide) (by decide +kernel)

def s309 : List W := [w4,w21,w28,w31,w39,w49,w59,w70,w81]

set_option maxRecDepth 16000 in
set_option maxHeartbeats 8000000 in
lemma s309_bad : bad 8 s309 := by
  apply np 7 s309 [s249,s302,s303,s304,s289,s305,s306,s77,s307,s308] (by decide) (by decide)
  · decide +kernel
  · simp only [List.forall_mem_cons]
    exact ⟨s249_bad,s302_bad,s303_bad,s304_bad,s289_bad,s305_bad,s306_bad,s77_bad,s307_bad,s308_bad,by simp⟩

def s310 : List W := [w4,w6,w15,w21,w39,w49,w59,w70,w81]

set_option maxRecDepth 16000 in
set_option maxHeartbeats 8000000 in
lemma s310_bad : bad 8 s310 := by
  exact ns 8 s310 (by decide) (by decide +kernel)

def s311 : List W := [w4,w21,w33,w39,w53,w59,w70,w81]

set_option maxRecDepth 16000 in
set_option maxHeartbeats 8000000 in
lemma s311_bad : bad 7 s311 := by
  exact ns 7 s311 (by decide) (by decide +kernel)

def s312 : List W := [w21,w31,w33,w39,w53,w59,w70,w81]

set_option maxRecDepth 16000 in
set_option maxHeartbeats 8000000 in
lemma s312_bad : bad 7 s312 := by
  exact ns 7 s312 (by decide) (by decide +kernel)

def s313 : List W := [w4,w21,w31,w39,w53,w59,w70,w85]

set_option maxRecDepth 16000 in
set_option maxHeartbeats 8000000 in
lemma s313_bad : bad 7 s313 := by
  exact ns 7 s313 (by decide) (by decide +kernel)

def s314 : List W := [w4,w21,w31,w39,w53,w66,w70,w81]

set_option maxRecDepth 16000 in
set_option maxHeartbeats 8000000 in
lemma s314_bad : bad 7 s314 := by
  exact ns 7 s314 (by decide) (by decide +kernel)

def s315 : List W := [w4,w21,w31,w39,w53,w59,w77,w81]

set_option maxRecDepth 16000 in
set_option maxHeartbeats 8000000 in
lemma s315_bad : bad 7 s315 := by
  exact ns 7 s315 (by decide) (by decide +kernel)

def s316 : List W := [w4,w18,w21,w31,w39,w53,w59,w70]

set_option maxRecDepth 16000 in
set_option maxHeartbeats 8000000 in
lemma s316_bad : bad 7 s316 := by
  exact ns 7 s316 (by decide) (by decide +kernel)

def s317 : List W := [w4,w21,w31,w46,w53,w59,w70,w81]

set_option maxRecDepth 16000 in
set_option maxHeartbeats 8000000 in
lemma s317_bad : bad 7 s317 := by
  exact ns 7 s317 (by decide) (by decide +kernel)

def s318 : List W := [w4,w21,w39,w46,w53,w59,w70,w81]

set_option maxRecDepth 16000 in
set_option maxHeartbeats 8000000 in
lemma s318_bad : bad 7 s318 := by
  exact ns 7 s318 (by decide) (by decide +kernel)

def s319 : List W := [w4,w6,w21,w39,w53,w59,w70,w81]

set_option maxRecDepth 16000 in
set_option maxHeartbeats 8000000 in
lemma s319_bad : bad 7 s319 := by
  exact ns 7 s319 (by decide) (by decide +kernel)

def s320 : List W := [w4,w21,w31,w39,w53,w59,w70,w87]

set_option maxRecDepth 16000 in
set_option maxHeartbeats 8000000 in
lemma s320_bad : bad 7 s320 := by
  exact ns 7 s320 (by decide) (by decide +kernel)

def s321 : List W := [w0,w4,w21,w31,w39,w53,w59,w81]

set_option maxRecDepth 16000 in
set_option maxHeartbeats 8000000 in
lemma s321_bad : bad 7 s321 := by
  exact ns 7 s321 (by decide) (by decide +kernel)

def s322 : List W := [w4,w21,w31,w39,w53,w59,w70,w92]

set_option maxRecDepth 16000 in
set_option maxHeartbeats 8000000 in
lemma s322_bad : bad 7 s322 := by
  exact ns 7 s322 (by decide) (by decide +kernel)

def s323 : List W := [w4,w21,w31,w39,w53,w69,w70,w81]

set_option maxRecDepth 16000 in
set_option maxHeartbeats 8000000 in
lemma s323_bad : bad 7 s323 := by
  exact ns 7 s323 (by decide) (by decide +kernel)

def s324 : List W := [w4,w21,w31,w39,w53,w59,w80,w81]

set_option maxRecDepth 16000 in
set_option maxHeartbeats 8000000 in
lemma s324_bad : bad 7 s324 := by
  exact ns 7 s324 (by decide) (by decide +kernel)

def s325 : List W := [w4,w21,w31,w39,w53,w70,w101]

set_option maxRecDepth 16000 in
set_option maxHeartbeats 8000000 in
lemma s325_bad : bad 7 s325 := by
  exact ns 7 s325 (by decide) (by decide +kernel)

def s326 : List W := [w4,w21,w31,w39,w53,w59,w70,w101]

set_option maxRecDepth 16000 in
set_option maxHeartbeats 8000000 in
lemma s326_bad : bad 7 s326 := by
  exact ns 7 s326 (by decide) (by decide +kernel)

def s327 : List W := [w4,w21,w31,w39,w53,w70,w81,w101]

set_option maxRecDepth 16000 in
set_option maxHeartbeats 8000000 in
lemma s327_bad : bad 7 s327 := by
  exact ns 7 s327 (by decide) (by decide +kernel)

def s328 : List W := [w4,w21,w31,w39,w53,w59,w70,w104]

set_option maxRecDepth 16000 in
set_option maxHeartbeats 8000000 in
lemma s328_bad : bad 7 s328 := by
  exact ns 7 s328 (by decide) (by decide +kernel)

def s329 : List W := [w4,w21,w31,w39,w53,w59,w70,w81]

set_option maxRecDepth 16000 in
set_option maxHeartbeats 8000000 in
lemma s329_bad : bad 8 s329 := by
  apply np 7 s329 [s250,s311,s312,s276,s313,s305,s314,s315,s316,s88,s317,s318,s319,s320,s321,s322,s323,s324,s325,s326,s327,s328] (by decide) (by decide)
  · decide +kernel
  · simp only [List.forall_mem_cons]
    exact ⟨s250_bad,s311_bad,s312_bad,s276_bad,s313_bad,s305_bad,s314_bad,s315_bad,s316_bad,s88_bad,s317_bad,s318_bad,s319_bad,s320_bad,s321_bad,s322_bad,s323_bad,s324_bad,s325_bad,s326_bad,s327_bad,s328_bad,by simp⟩

def s330 : List W := [w4,w15,w21,w31,w39,w53,w59,w70,w81]

set_option maxRecDepth 16000 in
set_option maxHeartbeats 8000000 in
lemma s330_bad : bad 8 s330 := by
  exact ns 8 s330 (by decide) (by decide +kernel)

def s331 : List W := [w4,w21,w31,w39,w49,w53,w59,w70,w81]

set_option maxRecDepth 16000 in
set_option maxHeartbeats 8000000 in
lemma s331_bad : bad 8 s331 := by
  exact ns 8 s331 (by decide) (by decide +kernel)

def s332 : List W := [w4,w15,w21,w31,w39,w49,w63,w70,w81]

set_option maxRecDepth 16000 in
set_option maxHeartbeats 8000000 in
lemma s332_bad : bad 8 s332 := by
  exact ns 8 s332 (by decide) (by decide +kernel)

def s333 : List W := [w21,w31,w33,w39,w49,w59,w74,w81]

set_option maxRecDepth 16000 in
set_option maxHeartbeats 8000000 in
lemma s333_bad : bad 7 s333 := by
  exact ns 7 s333 (by decide) (by decide +kernel)

def s334 : List W := [w4,w21,w31,w39,w49,w59,w74,w85]

set_option maxRecDepth 16000 in
set_option maxHeartbeats 8000000 in
lemma s334_bad : bad 7 s334 := by
  exact ns 7 s334 (by decide) (by decide +kernel)

def s335 : List W := [w4,w21,w31,w39,w57,w59,w74,w81]

set_option maxRecDepth 16000 in
set_option maxHeartbeats 8000000 in
lemma s335_bad : bad 7 s335 := by
  exact ns 7 s335 (by decide) (by decide +kernel)

def s336 : List W := [w4,w21,w31,w39,w49,w66,w74,w81]

set_option maxRecDepth 16000 in
set_option maxHeartbeats 8000000 in
lemma s336_bad : bad 7 s336 := by
  exact ns 7 s336 (by decide) (by decide +kernel)

def s337 : List W := [w4,w18,w21,w31,w39,w49,w59,w74]

set_option maxRecDepth 16000 in
set_option maxHeartbeats 8000000 in
lemma s337_bad : bad 7 s337 := by
  exact ns 7 s337 (by decide) (by decide +kernel)

def s338 : List W := [w4,w21,w31,w46,w49,w59,w74,w81]

set_option maxRecDepth 16000 in
set_option maxHeartbeats 8000000 in
lemma s338_bad : bad 7 s338 := by
  exact ns 7 s338 (by decide) (by decide +kernel)

def s339 : List W := [w4,w21,w39,w46,w49,w59,w74,w81]

set_option maxRecDepth 16000 in
set_option maxHeartbeats 8000000 in
lemma s339_bad : bad 7 s339 := by
  exact ns 7 s339 (by decide) (by decide +kernel)

def s340 : List W := [w4,w6,w21,w39,w49,w59,w74,w81]

set_option maxRecDepth 16000 in
set_option maxHeartbeats 8000000 in
lemma s340_bad : bad 7 s340 := by
  exact ns 7 s340 (by decide) (by decide +kernel)

def s341 : List W := [w4,w21,w31,w39,w49,w59,w74,w87]

set_option maxRecDepth 16000 in
set_option maxHeartbeats 8000000 in
lemma s341_bad : bad 7 s341 := by
  exact ns 7 s341 (by decide) (by decide +kernel)

def s342 : List W := [w4,w21,w31,w39,w49,w59,w74,w92]

set_option maxRecDepth 16000 in
set_option maxHeartbeats 8000000 in
lemma s342_bad : bad 7 s342 := by
  exact ns 7 s342 (by decide) (by decide +kernel)

def s343 : List W := [w4,w21,w31,w39,w49,w68,w74,w81]

set_option maxRecDepth 16000 in
set_option maxHeartbeats 8000000 in
lemma s343_bad : bad 7 s343 := by
  exact ns 7 s343 (by decide) (by decide +kernel)

def s344 : List W := [w4,w21,w31,w39,w49,w59,w80,w81]

set_option maxRecDepth 16000 in
set_option maxHeartbeats 8000000 in
lemma s344_bad : bad 7 s344 := by
  exact ns 7 s344 (by decide) (by decide +kernel)

def s345 : List W := [w4,w21,w31,w39,w49,w59,w74,w98]

set_option maxRecDepth 16000 in
set_option maxHeartbeats 8000000 in
lemma s345_bad : bad 7 s345 := by
  exact ns 7 s345 (by decide) (by decide +kernel)

def s346 : List W := [w4,w21,w31,w39,w49,w74,w101]

set_option maxRecDepth 16000 in
set_option maxHeartbeats 8000000 in
lemma s346_bad : bad 7 s346 := by
  exact ns 7 s346 (by decide) (by decide +kernel)

def s347 : List W := [w4,w21,w31,w39,w49,w59,w74,w101]

set_option maxRecDepth 16000 in
set_option maxHeartbeats 8000000 in
lemma s347_bad : bad 7 s347 := by
  exact ns 7 s347 (by decide) (by decide +kernel)

def s348 : List W := [w4,w21,w31,w39,w49,w74,w81,w101]

set_option maxRecDepth 16000 in
set_option maxHeartbeats 8000000 in
lemma s348_bad : bad 7 s348 := by
  exact ns 7 s348 (by decide) (by decide +kernel)

def s349 : List W := [w4,w21,w31,w39,w49,w59,w74,w81]

set_option maxRecDepth 16000 in
set_option maxHeartbeats 8000000 in
lemma s349_bad : bad 8 s349 := by
  apply np 7 s349 [s333,s277,s334,s335,s336,s306,s337,s110,s338,s339,s340,s341,s342,s343,s344,s345,s346,s347,s348] (by decide) (by decide)
  · decide +kernel
  · simp only [List.forall_mem_cons]
    exact ⟨s333_bad,s277_bad,s334_bad,s335_bad,s336_bad,s306_bad,s337_bad,s110_bad,s338_bad,s339_bad,s340_bad,s341_bad,s342_bad,s343_bad,s344_bad,s345_bad,s346_bad,s347_bad,s348_bad,by simp⟩

def s350 : List W := [w4,w15,w21,w31,w39,w49,w59,w74,w81]

set_option maxRecDepth 16000 in
set_option maxHeartbeats 8000000 in
lemma s350_bad : bad 8 s350 := by
  exact ns 8 s350 (by decide) (by decide +kernel)

def s351 : List W := [w4,w21,w31,w39,w49,w59,w70,w74,w81]

set_option maxRecDepth 16000 in
set_option maxHeartbeats 8000000 in
lemma s351_bad : bad 8 s351 := by
  exact ns 8 s351 (by decide) (by decide +kernel)

def s352 : List W := [w4,w15,w31,w39,w57,w66,w70,w81]

set_option maxRecDepth 16000 in
set_option maxHeartbeats 8000000 in
lemma s352_bad : bad 7 s352 := by
  exact ns 7 s352 (by decide) (by decide +kernel)

def s353 : List W := [w4,w15,w31,w39,w57,w59,w77,w81]

set_option maxRecDepth 16000 in
set_option maxHeartbeats 8000000 in
lemma s353_bad : bad 7 s353 := by
  exact ns 7 s353 (by decide) (by decide +kernel)

def s354 : List W := [w4,w15,w18,w31,w39,w57,w59,w70]

set_option maxRecDepth 16000 in
set_option maxHeartbeats 8000000 in
lemma s354_bad : bad 7 s354 := by
  exact ns 7 s354 (by decide) (by decide +kernel)

def s355 : List W := [w4,w15,w21,w39,w57,w59,w70,w87]

set_option maxRecDepth 16000 in
set_option maxHeartbeats 8000000 in
lemma s355_bad : bad 7 s355 := by
  exact ns 7 s355 (by decide) (by decide +kernel)

def s356 : List W := [w4,w15,w21,w31,w39,w57,w70,w101]

set_option maxRecDepth 16000 in
set_option maxHeartbeats 8000000 in
lemma s356_bad : bad 7 s356 := by
  exact ns 7 s356 (by decide) (by decide +kernel)

def s357 : List W := [w4,w15,w21,w31,w39,w57,w59,w70,w81]

set_option maxRecDepth 16000 in
set_option maxHeartbeats 8000000 in
lemma s357_bad : bad 8 s357 := by
  apply np 7 s357 [s255,s302,s305,s335,s352,s353,s354,s128,s355,s356] (by decide) (by decide)
  · decide +kernel
  · simp only [List.forall_mem_cons]
    exact ⟨s255_bad,s302_bad,s305_bad,s335_bad,s352_bad,s353_bad,s354_bad,s128_bad,s355_bad,s356_bad,by simp⟩

def s358 : List W := [w4,w15,w21,w31,w39,w49,w66,w70,w81]

set_option maxRecDepth 16000 in
set_option maxHeartbeats 8000000 in
lemma s358_bad : bad 8 s358 := by
  exact ns 8 s358 (by decide) (by decide +kernel)

def s359 : List W := [w4,w15,w31,w39,w49,w66,w77,w81]

set_option maxRecDepth 16000 in
set_option maxHeartbeats 8000000 in
lemma s359_bad : bad 7 s359 := by
  exact ns 7 s359 (by decide) (by decide +kernel)

def s360 : List W := [w4,w15,w21,w39,w49,w59,w77,w87]

set_option maxRecDepth 16000 in
set_option maxHeartbeats 8000000 in
lemma s360_bad : bad 7 s360 := by
  exact ns 7 s360 (by decide) (by decide +kernel)

def s361 : List W := [w4,w15,w21,w31,w39,w49,w77,w101]

set_option maxRecDepth 16000 in
set_option maxHeartbeats 8000000 in
lemma s361_bad : bad 7 s361 := by
  exact ns 7 s361 (by decide) (by decide +kernel)

def s362 : List W := [w4,w15,w21,w31,w39,w49,w59,w77,w81]

set_option maxRecDepth 16000 in
set_option maxHeartbeats 8000000 in
lemma s362_bad : bad 8 s362 := by
  apply np 7 s362 [s257,s304,s315,s306,s353,s359,s134,s360,s361] (by decide) (by decide)
  · decide +kernel
  · simp only [List.forall_mem_cons]
    exact ⟨s257_bad,s304_bad,s315_bad,s306_bad,s353_bad,s359_bad,s134_bad,s360_bad,s361_bad,by simp⟩

def s363 : List W := [w15,w20,w21,w31,w39,w49,w59,w70]

set_option maxRecDepth 16000 in
set_option maxHeartbeats 8000000 in
lemma s363_bad : bad 7 s363 := by
  exact ns 7 s363 (by decide) (by decide +kernel)

def s364 : List W := [w4,w15,w21,w35,w39,w49,w59,w70]

set_option maxRecDepth 16000 in
set_option maxHeartbeats 8000000 in
lemma s364_bad : bad 7 s364 := by
  exact ns 7 s364 (by decide) (by decide +kernel)

def s365 : List W := [w4,w15,w21,w31,w43,w49,w59,w70]

set_option maxRecDepth 16000 in
set_option maxHeartbeats 8000000 in
lemma s365_bad : bad 7 s365 := by
  exact ns 7 s365 (by decide) (by decide +kernel)

def s366 : List W := [w4,w15,w21,w31,w39,w56,w59,w70]

set_option maxRecDepth 16000 in
set_option maxHeartbeats 8000000 in
lemma s366_bad : bad 7 s366 := by
  exact ns 7 s366 (by decide) (by decide +kernel)

def s367 : List W := [w4,w15,w21,w31,w39,w49,w64,w70]

set_option maxRecDepth 16000 in
set_option maxHeartbeats 8000000 in
lemma s367_bad : bad 7 s367 := by
  exact ns 7 s367 (by decide) (by decide +kernel)

def s368 : List W := [w4,w15,w21,w31,w39,w49,w59,w75]

set_option maxRecDepth 16000 in
set_option maxHeartbeats 8000000 in
lemma s368_bad : bad 7 s368 := by
  exact ns 7 s368 (by decide) (by decide +kernel)

def s369 : List W := [w4,w15,w18,w21,w31,w39,w49,w59,w70]

set_option maxRecDepth 16000 in
set_option maxHeartbeats 8000000 in
lemma s369_bad : bad 8 s369 := by
  apply np 7 s369 [s363,s258,s289,s316,s337,s364,s365,s366,s367,s368,s354,s144] (by decide) (by decide)
  · decide +kernel
  · simp only [List.forall_mem_cons]
    exact ⟨s363_bad,s258_bad,s289_bad,s316_bad,s337_bad,s364_bad,s365_bad,s366_bad,s367_bad,s368_bad,s354_bad,s144_bad,by simp⟩

def s370 : List W := [w4,w15,w21,w39,w46,w49,w59,w70,w81]

set_option maxRecDepth 16000 in
set_option maxHeartbeats 8000000 in
lemma s370_bad : bad 8 s370 := by
  exact ns 8 s370 (by decide) (by decide +kernel)

def s371 : List W := [w15,w21,w39,w49,w59,w70,w71,w87]

set_option maxRecDepth 16000 in
set_option maxHeartbeats 8000000 in
lemma s371_bad : bad 7 s371 := by
  exact ns 7 s371 (by decide) (by decide +kernel)

def s372 : List W := [w4,w15,w21,w39,w49,w59,w70,w89]

set_option maxRecDepth 16000 in
set_option maxHeartbeats 8000000 in
lemma s372_bad : bad 7 s372 := by
  exact ns 7 s372 (by decide) (by decide +kernel)

def s373 : List W := [w4,w15,w28,w39,w49,w59,w70,w87]

set_option maxRecDepth 16000 in
set_option maxHeartbeats 8000000 in
lemma s373_bad : bad 7 s373 := by
  exact ns 7 s373 (by decide) (by decide +kernel)

def s374 : List W := [w4,w15,w21,w39,w53,w59,w70,w87]

set_option maxRecDepth 16000 in
set_option maxHeartbeats 8000000 in
lemma s374_bad : bad 7 s374 := by
  exact ns 7 s374 (by decide) (by decide +kernel)

def s375 : List W := [w4,w15,w21,w39,w49,w63,w70,w87]

set_option maxRecDepth 16000 in
set_option maxHeartbeats 8000000 in
lemma s375_bad : bad 7 s375 := by
  exact ns 7 s375 (by decide) (by decide +kernel)

def s376 : List W := [w4,w15,w21,w39,w49,w59,w74,w87]

set_option maxRecDepth 16000 in
set_option maxHeartbeats 8000000 in
lemma s376_bad : bad 7 s376 := by
  exact ns 7 s376 (by decide) (by decide +kernel)

def s377 : List W := [w4,w15,w21,w39,w49,w66,w70,w87]

set_option maxRecDepth 16000 in
set_option maxHeartbeats 8000000 in
lemma s377_bad : bad 7 s377 := by
  exact ns 7 s377 (by decide) (by decide +kernel)

def s378 : List W := [w0,w4,w15,w21,w39,w49,w59,w87]

set_option maxRecDepth 16000 in
set_option maxHeartbeats 8000000 in
lemma s378_bad : bad 7 s378 := by
  exact ns 7 s378 (by decide) (by decide +kernel)

def s379 : List W := [w4,w15,w21,w39,w49,w59,w70,w96]

set_option maxRecDepth 16000 in
set_option maxHeartbeats 8000000 in
lemma s379_bad : bad 7 s379 := by
  exact ns 7 s379 (by decide) (by decide +kernel)

def s380 : List W := [w4,w15,w21,w39,w49,w68,w70,w87]

set_option maxRecDepth 16000 in
set_option maxHeartbeats 8000000 in
lemma s380_bad : bad 7 s380 := by
  exact ns 7 s380 (by decide) (by decide +kernel)

def s381 : List W := [w4,w15,w21,w39,w49,w59,w79,w87]

set_option maxRecDepth 16000 in
set_option maxHeartbeats 8000000 in
lemma s381_bad : bad 7 s381 := by
  exact ns 7 s381 (by decide) (by decide +kernel)

def s382 : List W := [w4,w15,w21,w39,w49,w59,w70,w87]

set_option maxRecDepth 16000 in
set_option maxHeartbeats 8000000 in
lemma s382_bad : bad 8 s382 := by
  apply np 7 s382 [s278,s371,s372,s292,s373,s307,s374,s375,s376,s355,s377,s360,s378,s379,s380,s381] (by decide) (by decide)
  · decide +kernel
  · simp only [List.forall_mem_cons]
    exact ⟨s278_bad,s371_bad,s372_bad,s292_bad,s373_bad,s307_bad,s374_bad,s375_bad,s376_bad,s355_bad,s377_bad,s360_bad,s378_bad,s379_bad,s380_bad,s381_bad,by simp⟩

def s383 : List W := [w4,w15,w21,w31,w39,w49,w59,w70,w87]

set_option maxRecDepth 16000 in
set_option maxHeartbeats 8000000 in
lemma s383_bad : bad 8 s383 := by
  exact ns 8 s383 (by decide) (by decide +kernel)

def s384 : List W := [w4,w15,w21,w39,w49,w59,w70,w81,w87]

set_option maxRecDepth 16000 in
set_option maxHeartbeats 8000000 in
lemma s384_bad : bad 8 s384 := by
  exact ns 8 s384 (by decide) (by decide +kernel)

def s385 : List W := [w4,w16,w21,w31,w39,w49,w59,w81]

set_option maxRecDepth 16000 in
set_option maxHeartbeats 8000000 in
lemma s385_bad : bad 7 s385 := by
  exact ns 7 s385 (by decide) (by decide +kernel)

def s386 : List W := [w4,w15,w22,w31,w39,w49,w59,w81]

set_option maxRecDepth 16000 in
set_option maxHeartbeats 8000000 in
lemma s386_bad : bad 7 s386 := by
  exact ns 7 s386 (by decide) (by decide +kernel)

def s387 : List W := [w4,w15,w21,w31,w39,w50,w59,w81]

set_option maxRecDepth 16000 in
set_option maxHeartbeats 8000000 in
lemma s387_bad : bad 7 s387 := by
  exact ns 7 s387 (by decide) (by decide +kernel)

def s388 : List W := [w0,w4,w15,w21,w31,w39,w49,w101]

set_option maxRecDepth 16000 in
set_option maxHeartbeats 8000000 in
lemma s388_bad : bad 7 s388 := by
  exact ns 7 s388 (by decide) (by decide +kernel)

def s389 : List W := [w0,w4,w15,w21,w31,w39,w49,w59,w81]

set_option maxRecDepth 16000 in
set_option maxHeartbeats 8000000 in
lemma s389_bad : bad 8 s389 := by
  apply np 7 s389 [s385,s386,s387,s261,s295,s321,s156,s378,s388] (by decide) (by decide)
  · decide +kernel
  · simp only [List.forall_mem_cons]
    exact ⟨s385_bad,s386_bad,s387_bad,s261_bad,s295_bad,s321_bad,s156_bad,s378_bad,s388_bad,by simp⟩

def s390 : List W := [w4,w15,w21,w31,w39,w49,w59,w70,w92]

set_option maxRecDepth 16000 in
set_option maxHeartbeats 8000000 in
lemma s390_bad : bad 8 s390 := by
  exact ns 8 s390 (by decide) (by decide +kernel)

def s391 : List W := [w4,w21,w31,w39,w53,w68,w70,w81]

set_option maxRecDepth 16000 in
set_option maxHeartbeats 8000000 in
lemma s391_bad : bad 7 s391 := by
  exact ns 7 s391 (by decide) (by decide +kernel)

def s392 : List W := [w4,w15,w21,w31,w39,w68,w79,w81]

set_option maxRecDepth 16000 in
set_option maxHeartbeats 8000000 in
lemma s392_bad : bad 7 s392 := by
  exact ns 7 s392 (by decide) (by decide +kernel)

def s393 : List W := [w4,w15,w21,w31,w39,w68,w70,w98]

set_option maxRecDepth 16000 in
set_option maxHeartbeats 8000000 in
lemma s393_bad : bad 7 s393 := by
  exact ns 7 s393 (by decide) (by decide +kernel)

def s394 : List W := [w4,w15,w21,w31,w39,w49,w70,w103]

set_option maxRecDepth 16000 in
set_option maxHeartbeats 8000000 in
lemma s394_bad : bad 7 s394 := by
  exact ns 7 s394 (by decide) (by decide +kernel)

def s395 : List W := [w4,w15,w21,w31,w39,w49,w68,w70,w81]

set_option maxRecDepth 16000 in
set_option maxHeartbeats 8000000 in
lemma s395_bad : bad 8 s395 := by
  apply np 7 s395 [s263,s297,s391,s343,s158,s380,s392,s393,s394] (by decide) (by decide)
  · decide +kernel
  · simp only [List.forall_mem_cons]
    exact ⟨s263_bad,s297_bad,s391_bad,s343_bad,s158_bad,s380_bad,s392_bad,s393_bad,s394_bad,by simp⟩

def s396 : List W := [w4,w21,w31,w39,w53,w59,w79,w81]

set_option maxRecDepth 16000 in
set_option maxHeartbeats 8000000 in
lemma s396_bad : bad 7 s396 := by
  exact ns 7 s396 (by decide) (by decide +kernel)

def s397 : List W := [w4,w15,w21,w31,w39,w59,w79,w98]

set_option maxRecDepth 16000 in
set_option maxHeartbeats 8000000 in
lemma s397_bad : bad 7 s397 := by
  exact ns 7 s397 (by decide) (by decide +kernel)

def s398 : List W := [w4,w15,w21,w31,w39,w49,w79,w101]

set_option maxRecDepth 16000 in
set_option maxHeartbeats 8000000 in
lemma s398_bad : bad 7 s398 := by
  exact ns 7 s398 (by decide) (by decide +kernel)

def s399 : List W := [w4,w15,w21,w31,w39,w49,w59,w79,w81]

set_option maxRecDepth 16000 in
set_option maxHeartbeats 8000000 in
lemma s399_bad : bad 8 s399 := by
  apply np 7 s399 [s264,s298,s396,s344,s159,s381,s392,s397,s398] (by decide) (by decide)
  · decide +kernel
  · simp only [List.forall_mem_cons]
    exact ⟨s264_bad,s298_bad,s396_bad,s344_bad,s159_bad,s381_bad,s392_bad,s397_bad,s398_bad,by simp⟩

def s400 : List W := [w4,w15,w21,w31,w39,w49,w59,w70,w98]

set_option maxRecDepth 16000 in
set_option maxHeartbeats 8000000 in
lemma s400_bad : bad 8 s400 := by
  exact ns 8 s400 (by decide) (by decide +kernel)

def s401 : List W := [w4,w15,w21,w33,w39,w49,w70,w101]

set_option maxRecDepth 16000 in
set_option maxHeartbeats 8000000 in
lemma s401_bad : bad 7 s401 := by
  exact ns 7 s401 (by decide) (by decide +kernel)

def s402 : List W := [w4,w6,w15,w21,w39,w49,w70,w101]

set_option maxRecDepth 16000 in
set_option maxHeartbeats 8000000 in
lemma s402_bad : bad 7 s402 := by
  exact ns 7 s402 (by decide) (by decide +kernel)

def s403 : List W := [w4,w15,w21,w31,w39,w53,w70,w101]

set_option maxRecDepth 16000 in
set_option maxHeartbeats 8000000 in
lemma s403_bad : bad 7 s403 := by
  exact ns 7 s403 (by decide) (by decide +kernel)

def s404 : List W := [w4,w21,w31,w39,w49,w53,w70,w101]

set_option maxRecDepth 16000 in
set_option maxHeartbeats 8000000 in
lemma s404_bad : bad 7 s404 := by
  exact ns 7 s404 (by decide) (by decide +kernel)

def s405 : List W := [w4,w15,w21,w31,w39,w49,w74,w101]

set_option maxRecDepth 16000 in
set_option maxHeartbeats 8000000 in
lemma s405_bad : bad 7 s405 := by
  exact ns 7 s405 (by decide) (by decide +kernel)

def s406 : List W := [w4,w21,w31,w39,w49,w70,w74,w101]

set_option maxRecDepth 16000 in
set_option maxHeartbeats 8000000 in
lemma s406_bad : bad 7 s406 := by
  exact ns 7 s406 (by decide) (by decide +kernel)

def s407 : List W := [w4,w15,w21,w31,w46,w49,w70,w101]

set_option maxRecDepth 16000 in
set_option maxHeartbeats 8000000 in
lemma s407_bad : bad 7 s407 := by
  exact ns 7 s407 (by decide) (by decide +kernel)

def s408 : List W := [w4,w15,w21,w39,w46,w49,w70,w101]

set_option maxRecDepth 16000 in
set_option maxHeartbeats 8000000 in
lemma s408_bad : bad 7 s408 := by
  exact ns 7 s408 (by decide) (by decide +kernel)

def s409 : List W := [w4,w15,w21,w31,w39,w49,w70,w101]

set_option maxRecDepth 16000 in
set_option maxHeartbeats 8000000 in
lemma s409_bad : bad 8 s409 := by
  apply np 7 s409 [s401,s308,s402,s325,s403,s404,s346,s405,s406,s356,s361,s161,s407,s408,s388,s398,s394] (by decide) (by decide)
  · decide +kernel
  · simp only [List.forall_mem_cons]
    exact ⟨s401_bad,s308_bad,s402_bad,s325_bad,s403_bad,s404_bad,s346_bad,s405_bad,s406_bad,s356_bad,s361_bad,s161_bad,s407_bad,s408_bad,s388_bad,s398_bad,s394_bad,by simp⟩

def s410 : List W := [w4,w15,w21,w31,w39,w49,w59,w70,w101]

set_option maxRecDepth 16000 in
set_option maxHeartbeats 8000000 in
lemma s410_bad : bad 8 s410 := by
  exact ns 8 s410 (by decide) (by decide +kernel)

def s411 : List W := [w4,w15,w21,w31,w39,w49,w70,w81,w101]

set_option maxRecDepth 16000 in
set_option maxHeartbeats 8000000 in
lemma s411_bad : bad 8 s411 := by
  exact ns 8 s411 (by decide) (by decide +kernel)

def s412 : List W := [w4,w15,w21,w31,w39,w49,w59,w70,w104]

set_option maxRecDepth 16000 in
set_option maxHeartbeats 8000000 in
lemma s412_bad : bad 8 s412 := by
  exact ns 8 s412 (by decide) (by decide +kernel)

def s413 : List W := [w4,w15,w21,w31,w39,w49,w59,w70,w81]

set_option maxRecDepth 16000 in
set_option maxHeartbeats 8000000 in
lemma s413_bad : bad 9 s413 := by
  apply np 8 s413 [s268,s269,s270,s279,s280,s281,s300,s301,s309,s310,s329,s330,s331,s332,s349,s350,s351,s357,s358,s362,s369,s165,s243,s370,s382,s383,s384,s389,s390,s395,s399,s400,s409,s410,s411,s412] (by decide) (by decide)
  · decide +kernel
  · simp only [List.forall_mem_cons]
    exact ⟨s268_bad,s269_bad,s270_bad,s279_bad,s280_bad,s281_bad,s300_bad,s301_bad,s309_bad,s310_bad,s329_bad,s330_bad,s331_bad,s332_bad,s349_bad,s350_bad,s351_bad,s357_bad,s358_bad,s362_bad,s369_bad,s165_bad,s243_bad,s370_bad,s382_bad,s383_bad,s384_bad,s389_bad,s390_bad,s395_bad,s399_bad,s400_bad,s409_bad,s410_bad,s411_bad,s412_bad,by simp⟩

def s414 : List W := [w4,w15,w21,w31,w39,w49,w60,w70,w81]

set_option maxRecDepth 16000 in
set_option maxHeartbeats 8000000 in
lemma s414_bad : bad 8 s414 := by
  exact ns 8 s414 (by decide) (by decide +kernel)

def s415 : List W := [w1,w15,w21,w33,w39,w49,w59,w70,w81]

set_option maxRecDepth 16000 in
set_option maxHeartbeats 8000000 in
lemma s415_bad : bad 8 s415 := by
  exact ns 8 s415 (by decide) (by decide +kernel)

def s416 : List W := [w1,w15,w21,w31,w39,w49,w59,w71,w81]

set_option maxRecDepth 16000 in
set_option maxHeartbeats 8000000 in
lemma s416_bad : bad 8 s416 := by
  exact ns 8 s416 (by decide) (by decide +kernel)

def s417 : List W := [w1,w4,w28,w31,w39,w49,w59,w70,w81]

set_option maxRecDepth 16000 in
set_option maxHeartbeats 8000000 in
lemma s417_bad : bad 8 s417 := by
  exact ns 8 s417 (by decide) (by decide +kernel)

def s418 : List W := [w1,w4,w21,w31,w39,w53,w59,w70,w81]

set_option maxRecDepth 16000 in
set_option maxHeartbeats 8000000 in
lemma s418_bad : bad 8 s418 := by
  exact ns 8 s418 (by decide) (by decide +kernel)

def s419 : List W := [w1,w4,w21,w31,w39,w49,w59,w74,w81]

set_option maxRecDepth 16000 in
set_option maxHeartbeats 8000000 in
lemma s419_bad : bad 8 s419 := by
  exact ns 8 s419 (by decide) (by decide +kernel)

def s420 : List W := [w1,w4,w15,w21,w39,w49,w59,w70,w87]

set_option maxRecDepth 16000 in
set_option maxHeartbeats 8000000 in
lemma s420_bad : bad 8 s420 := by
  exact ns 8 s420 (by decide) (by decide +kernel)

def s421 : List W := [w1,w4,w15,w21,w31,w39,w59,w70,w98]

set_option maxRecDepth 16000 in
set_option maxHeartbeats 8000000 in
lemma s421_bad : bad 8 s421 := by
  exact ns 8 s421 (by decide) (by decide +kernel)

def s422 : List W := [w1,w4,w15,w21,w31,w39,w49,w70,w101]

set_option maxRecDepth 16000 in
set_option maxHeartbeats 8000000 in
lemma s422_bad : bad 8 s422 := by
  exact ns 8 s422 (by decide) (by decide +kernel)

def s423 : List W := [w1,w4,w15,w21,w31,w39,w49,w59,w104]

set_option maxRecDepth 16000 in
set_option maxHeartbeats 8000000 in
lemma s423_bad : bad 8 s423 := by
  exact ns 8 s423 (by decide) (by decide +kernel)

def s424 : List W := [w1,w4,w15,w21,w31,w39,w49,w59,w70,w81]

set_option maxRecDepth 16000 in
set_option maxHeartbeats 8000000 in
lemma s424_bad : bad 9 s424 := by
  apply np 8 s424 [s211,s414,s389,s1,s415,s416,s417,s418,s419,s229,s420,s12,s421,s422,s423] (by decide) (by decide)
  · decide +kernel
  · simp only [List.forall_mem_cons]
    exact ⟨s211_bad,s414_bad,s389_bad,s1_bad,s415_bad,s416_bad,s417_bad,s418_bad,s419_bad,s229_bad,s420_bad,s12_bad,s421_bad,s422_bad,s423_bad,by simp⟩

def s425 : List W := [w15,w21,w33,w38,w39,w49,w59,w70,w81]

set_option maxRecDepth 16000 in
set_option maxHeartbeats 8000000 in
lemma s425_bad : bad 8 s425 := by
  exact ns 8 s425 (by decide) (by decide +kernel)

def s426 : List W := [w15,w21,w31,w39,w40,w49,w59,w70,w81]

set_option maxRecDepth 16000 in
set_option maxHeartbeats 8000000 in
lemma s426_bad : bad 8 s426 := by
  exact ns 8 s426 (by decide) (by decide +kernel)

def s427 : List W := [w4,w28,w31,w38,w39,w49,w59,w70,w81]

set_option maxRecDepth 16000 in
set_option maxHeartbeats 8000000 in
lemma s427_bad : bad 8 s427 := by
  exact ns 8 s427 (by decide) (by decide +kernel)

def s428 : List W := [w4,w21,w31,w38,w39,w53,w59,w70,w81]

set_option maxRecDepth 16000 in
set_option maxHeartbeats 8000000 in
lemma s428_bad : bad 8 s428 := by
  exact ns 8 s428 (by decide) (by decide +kernel)

def s429 : List W := [w4,w21,w31,w38,w39,w49,w63,w70,w81]

set_option maxRecDepth 16000 in
set_option maxHeartbeats 8000000 in
lemma s429_bad : bad 8 s429 := by
  exact ns 8 s429 (by decide) (by decide +kernel)

def s430 : List W := [w4,w21,w31,w38,w39,w49,w59,w74,w81]

set_option maxRecDepth 16000 in
set_option maxHeartbeats 8000000 in
lemma s430_bad : bad 8 s430 := by
  exact ns 8 s430 (by decide) (by decide +kernel)

def s431 : List W := [w4,w15,w21,w39,w45,w49,w59,w70,w81]

set_option maxRecDepth 16000 in
set_option maxHeartbeats 8000000 in
lemma s431_bad : bad 8 s431 := by
  exact ns 8 s431 (by decide) (by decide +kernel)

def s432 : List W := [w4,w15,w21,w38,w39,w49,w59,w70,w87]

set_option maxRecDepth 16000 in
set_option maxHeartbeats 8000000 in
lemma s432_bad : bad 8 s432 := by
  exact ns 8 s432 (by decide) (by decide +kernel)

def s433 : List W := [w4,w15,w21,w31,w39,w49,w59,w70,w91]

set_option maxRecDepth 16000 in
set_option maxHeartbeats 8000000 in
lemma s433_bad : bad 8 s433 := by
  exact ns 8 s433 (by decide) (by decide +kernel)

def s434 : List W := [w4,w15,w21,w31,w38,w39,w49,w70,w101]

set_option maxRecDepth 16000 in
set_option maxHeartbeats 8000000 in
lemma s434_bad : bad 8 s434 := by
  exact ns 8 s434 (by decide) (by decide +kernel)

def s435 : List W := [w4,w15,w21,w31,w38,w39,w49,w59,w70,w81]

set_option maxRecDepth 16000 in
set_option maxHeartbeats 8000000 in
lemma s435_bad : bad 9 s435 := by
  apply np 8 s435 [s425,s426,s427,s428,s429,s430,s431,s167,s432,s433,s434] (by decide) (by decide)
  · decide +kernel
  · simp only [List.forall_mem_cons]
    exact ⟨s425_bad,s426_bad,s427_bad,s428_bad,s429_bad,s430_bad,s431_bad,s167_bad,s432_bad,s433_bad,s434_bad,by simp⟩

def s436 : List W := [w4,w15,w21,w33,w38,w49,w60,w70,w81]

set_option maxRecDepth 16000 in
set_option maxHeartbeats 8000000 in
lemma s436_bad : bad 8 s436 := by
  exact ns 8 s436 (by decide) (by decide +kernel)

def s437 : List W := [w4,w15,w21,w31,w40,w49,w60,w70,w81]

set_option maxRecDepth 16000 in
set_option maxHeartbeats 8000000 in
lemma s437_bad : bad 8 s437 := by
  exact ns 8 s437 (by decide) (by decide +kernel)

def s438 : List W := [w21,w28,w31,w38,w49,w60,w71,w81]

set_option maxRecDepth 16000 in
set_option maxHeartbeats 8000000 in
lemma s438_bad : bad 7 s438 := by
  exact ns 7 s438 (by decide) (by decide +kernel)

def s439 : List W := [w6,w15,w21,w38,w49,w60,w71,w81]

set_option maxRecDepth 16000 in
set_option maxHeartbeats 8000000 in
lemma s439_bad : bad 7 s439 := by
  exact ns 7 s439 (by decide) (by decide +kernel)

def s440 : List W := [w9,w15,w21,w31,w49,w60,w71,w81]

set_option maxRecDepth 16000 in
set_option maxHeartbeats 8000000 in
lemma s440_bad : bad 7 s440 := by
  exact ns 7 s440 (by decide) (by decide +kernel)

def s441 : List W := [w21,w31,w38,w49,w53,w60,w71,w81]

set_option maxRecDepth 16000 in
set_option maxHeartbeats 8000000 in
lemma s441_bad : bad 7 s441 := by
  exact ns 7 s441 (by decide) (by decide +kernel)

def s442 : List W := [w15,w21,w31,w38,w57,w60,w71,w81]

set_option maxRecDepth 16000 in
set_option maxHeartbeats 8000000 in
lemma s442_bad : bad 7 s442 := by
  exact ns 7 s442 (by decide) (by decide +kernel)

def s443 : List W := [w15,w18,w21,w31,w38,w49,w60,w71]

set_option maxRecDepth 16000 in
set_option maxHeartbeats 8000000 in
lemma s443_bad : bad 7 s443 := by
  exact ns 7 s443 (by decide) (by decide +kernel)

def s444 : List W := [w15,w21,w45,w49,w60,w71,w81]

set_option maxRecDepth 16000 in
set_option maxHeartbeats 8000000 in
lemma s444_bad : bad 7 s444 := by
  exact ns 7 s444 (by decide) (by decide +kernel)

def s445 : List W := [w15,w21,w31,w45,w49,w60,w71,w81]

set_option maxRecDepth 16000 in
set_option maxHeartbeats 8000000 in
lemma s445_bad : bad 7 s445 := by
  exact ns 7 s445 (by decide) (by decide +kernel)

def s446 : List W := [w15,w21,w38,w45,w49,w60,w71,w81]

set_option maxRecDepth 16000 in
set_option maxHeartbeats 8000000 in
lemma s446_bad : bad 7 s446 := by
  exact ns 7 s446 (by decide) (by decide +kernel)

def s447 : List W := [w15,w21,w38,w49,w60,w71,w87]

set_option maxRecDepth 16000 in
set_option maxHeartbeats 8000000 in
lemma s447_bad : bad 7 s447 := by
  exact ns 7 s447 (by decide) (by decide +kernel)

def s448 : List W := [w15,w21,w31,w38,w49,w60,w71,w87]

set_option maxRecDepth 16000 in
set_option maxHeartbeats 8000000 in
lemma s448_bad : bad 7 s448 := by
  exact ns 7 s448 (by decide) (by decide +kernel)

def s449 : List W := [w15,w21,w38,w49,w60,w71,w81,w87]

set_option maxRecDepth 16000 in
set_option maxHeartbeats 8000000 in
lemma s449_bad : bad 7 s449 := by
  exact ns 7 s449 (by decide) (by decide +kernel)

def s450 : List W := [w15,w21,w31,w49,w60,w71,w91]

set_option maxRecDepth 16000 in
set_option maxHeartbeats 8000000 in
lemma s450_bad : bad 7 s450 := by
  exact ns 7 s450 (by decide) (by decide +kernel)

def s451 : List W := [w15,w21,w31,w38,w49,w60,w71,w91]

set_option maxRecDepth 16000 in
set_option maxHeartbeats 8000000 in
lemma s451_bad : bad 7 s451 := by
  exact ns 7 s451 (by decide) (by decide +kernel)

def s452 : List W := [w15,w21,w31,w49,w60,w71,w81,w91]

set_option maxRecDepth 16000 in
set_option maxHeartbeats 8000000 in
lemma s452_bad : bad 7 s452 := by
  exact ns 7 s452 (by decide) (by decide +kernel)

def s453 : List W := [w15,w21,w31,w38,w49,w60,w71,w98]

set_option maxRecDepth 16000 in
set_option maxHeartbeats 8000000 in
lemma s453_bad : bad 7 s453 := by
  exact ns 7 s453 (by decide) (by decide +kernel)

def s454 : List W := [w15,w21,w31,w38,w49,w60,w71,w102]

set_option maxRecDepth 16000 in
set_option maxHeartbeats 8000000 in
lemma s454_bad : bad 7 s454 := by
  exact ns 7 s454 (by decide) (by decide +kernel)

def s455 : List W := [w15,w21,w31,w38,w49,w60,w71,w105]

set_option maxRecDepth 16000 in
set_option maxHeartbeats 8000000 in
lemma s455_bad : bad 7 s455 := by
  exact ns 7 s455 (by decide) (by decide +kernel)

def s456 : List W := [w15,w21,w31,w38,w49,w60,w71,w81]

set_option maxRecDepth 16000 in
set_option maxHeartbeats 8000000 in
lemma s456_bad : bad 8 s456 := by
  apply np 7 s456 [s438,s439,s440,s441,s442,s443,s444,s445,s446,s447,s448,s449,s450,s451,s452,s453,s454,s455] (by decide) (by decide)
  · decide +kernel
  · simp only [List.forall_mem_cons]
    exact ⟨s438_bad,s439_bad,s440_bad,s441_bad,s442_bad,s443_bad,s444_bad,s445_bad,s446_bad,s447_bad,s448_bad,s449_bad,s450_bad,s451_bad,s452_bad,s453_bad,s454_bad,s455_bad,by simp⟩

def s457 : List W := [w4,w15,w21,w31,w38,w49,w60,w71,w81]

set_option maxRecDepth 16000 in
set_option maxHeartbeats 8000000 in
lemma s457_bad : bad 8 s457 := by
  exact ns 8 s457 (by decide) (by decide +kernel)

def s458 : List W := [w15,w21,w31,w38,w49,w60,w70,w71,w81]

set_option maxRecDepth 16000 in
set_option maxHeartbeats 8000000 in
lemma s458_bad : bad 8 s458 := by
  exact ns 8 s458 (by decide) (by decide +kernel)

def s459 : List W := [w4,w15,w21,w31,w38,w49,w60,w70,w85]

set_option maxRecDepth 16000 in
set_option maxHeartbeats 8000000 in
lemma s459_bad : bad 8 s459 := by
  exact ns 8 s459 (by decide) (by decide +kernel)

def s460 : List W := [w4,w28,w31,w38,w57,w60,w70,w81]

set_option maxRecDepth 16000 in
set_option maxHeartbeats 8000000 in
lemma s460_bad : bad 7 s460 := by
  exact ns 7 s460 (by decide) (by decide +kernel)

def s461 : List W := [w4,w28,w31,w38,w49,w60,w77,w81]

set_option maxRecDepth 16000 in
set_option maxHeartbeats 8000000 in
lemma s461_bad : bad 7 s461 := by
  exact ns 7 s461 (by decide) (by decide +kernel)

def s462 : List W := [w4,w21,w28,w45,w49,w60,w70,w81]

set_option maxRecDepth 16000 in
set_option maxHeartbeats 8000000 in
lemma s462_bad : bad 7 s462 := by
  exact ns 7 s462 (by decide) (by decide +kernel)

def s463 : List W := [w4,w21,w28,w38,w49,w60,w70,w87]

set_option maxRecDepth 16000 in
set_option maxHeartbeats 8000000 in
lemma s463_bad : bad 7 s463 := by
  exact ns 7 s463 (by decide) (by decide +kernel)

def s464 : List W := [w4,w21,w28,w31,w49,w60,w70,w91]

set_option maxRecDepth 16000 in
set_option maxHeartbeats 8000000 in
lemma s464_bad : bad 7 s464 := by
  exact ns 7 s464 (by decide) (by decide +kernel)

def s465 : List W := [w4,w21,w28,w31,w38,w49,w60,w70,w81]

set_option maxRecDepth 16000 in
set_option maxHeartbeats 8000000 in
lemma s465_bad : bad 8 s465 := by
  apply np 7 s465 [s438,s460,s461,s462,s463,s464] (by decide) (by decide)
  · decide +kernel
  · simp only [List.forall_mem_cons]
    exact ⟨s438_bad,s460_bad,s461_bad,s462_bad,s463_bad,s464_bad,by simp⟩

def s466 : List W := [w4,w6,w15,w21,w38,w49,w60,w70,w81]

set_option maxRecDepth 16000 in
set_option maxHeartbeats 8000000 in
lemma s466_bad : bad 8 s466 := by
  exact ns 8 s466 (by decide) (by decide +kernel)

def s467 : List W := [w4,w9,w15,w21,w31,w49,w60,w70,w81]

set_option maxRecDepth 16000 in
set_option maxHeartbeats 8000000 in
lemma s467_bad : bad 8 s467 := by
  exact ns 8 s467 (by decide) (by decide +kernel)

def s468 : List W := [w4,w21,w31,w38,w49,w53,w60,w70,w81]

set_option maxRecDepth 16000 in
set_option maxHeartbeats 8000000 in
lemma s468_bad : bad 8 s468 := by
  exact ns 8 s468 (by decide) (by decide +kernel)

def s469 : List W := [w4,w21,w31,w38,w49,w60,w70,w74,w81]

set_option maxRecDepth 16000 in
set_option maxHeartbeats 8000000 in
lemma s469_bad : bad 8 s469 := by
  exact ns 8 s469 (by decide) (by decide +kernel)

def s470 : List W := [w4,w15,w31,w38,w57,w60,w77,w81]

set_option maxRecDepth 16000 in
set_option maxHeartbeats 8000000 in
lemma s470_bad : bad 7 s470 := by
  exact ns 7 s470 (by decide) (by decide +kernel)

def s471 : List W := [w4,w15,w18,w31,w38,w57,w60,w70]

set_option maxRecDepth 16000 in
set_option maxHeartbeats 8000000 in
lemma s471_bad : bad 7 s471 := by
  exact ns 7 s471 (by decide) (by decide +kernel)

def s472 : List W := [w4,w15,w21,w45,w57,w60,w70,w81]

set_option maxRecDepth 16000 in
set_option maxHeartbeats 8000000 in
lemma s472_bad : bad 7 s472 := by
  exact ns 7 s472 (by decide) (by decide +kernel)

def s473 : List W := [w4,w15,w21,w38,w57,w60,w70,w87]

set_option maxRecDepth 16000 in
set_option maxHeartbeats 8000000 in
lemma s473_bad : bad 7 s473 := by
  exact ns 7 s473 (by decide) (by decide +kernel)

def s474 : List W := [w4,w15,w21,w31,w57,w60,w70,w91]

set_option maxRecDepth 16000 in
set_option maxHeartbeats 8000000 in
lemma s474_bad : bad 7 s474 := by
  exact ns 7 s474 (by decide) (by decide +kernel)

def s475 : List W := [w4,w15,w21,w31,w38,w57,w60,w70,w81]

set_option maxRecDepth 16000 in
set_option maxHeartbeats 8000000 in
lemma s475_bad : bad 8 s475 := by
  apply np 7 s475 [s442,s460,s470,s471,s472,s473,s474] (by decide) (by decide)
  · decide +kernel
  · simp only [List.forall_mem_cons]
    exact ⟨s442_bad,s460_bad,s470_bad,s471_bad,s472_bad,s473_bad,s474_bad,by simp⟩

def s476 : List W := [w4,w15,w21,w31,w38,w49,w60,w77,w81]

set_option maxRecDepth 16000 in
set_option maxHeartbeats 8000000 in
lemma s476_bad : bad 8 s476 := by
  exact ns 8 s476 (by decide) (by decide +kernel)

def s477 : List W := [w15,w20,w21,w31,w38,w49,w60,w70]

set_option maxRecDepth 16000 in
set_option maxHeartbeats 8000000 in
lemma s477_bad : bad 7 s477 := by
  exact ns 7 s477 (by decide) (by decide +kernel)

def s478 : List W := [w4,w15,w21,w35,w38,w49,w60,w70]

set_option maxRecDepth 16000 in
set_option maxHeartbeats 8000000 in
lemma s478_bad : bad 7 s478 := by
  exact ns 7 s478 (by decide) (by decide +kernel)

def s479 : List W := [w4,w15,w21,w31,w42,w49,w60,w70]

set_option maxRecDepth 16000 in
set_option maxHeartbeats 8000000 in
lemma s479_bad : bad 7 s479 := by
  exact ns 7 s479 (by decide) (by decide +kernel)

def s480 : List W := [w4,w15,w21,w31,w38,w56,w60,w70]

set_option maxRecDepth 16000 in
set_option maxHeartbeats 8000000 in
lemma s480_bad : bad 7 s480 := by
  exact ns 7 s480 (by decide) (by decide +kernel)

def s481 : List W := [w4,w15,w21,w31,w38,w49,w65,w70]

set_option maxRecDepth 16000 in
set_option maxHeartbeats 8000000 in
lemma s481_bad : bad 7 s481 := by
  exact ns 7 s481 (by decide) (by decide +kernel)

def s482 : List W := [w4,w15,w21,w31,w38,w49,w60,w75]

set_option maxRecDepth 16000 in
set_option maxHeartbeats 8000000 in
lemma s482_bad : bad 7 s482 := by
  exact ns 7 s482 (by decide) (by decide +kernel)

def s483 : List W := [w4,w15,w18,w21,w45,w49,w60,w70]

set_option maxRecDepth 16000 in
set_option maxHeartbeats 8000000 in
lemma s483_bad : bad 7 s483 := by
  exact ns 7 s483 (by decide) (by decide +kernel)

def s484 : List W := [w4,w15,w18,w21,w31,w38,w49,w60,w70]

set_option maxRecDepth 16000 in
set_option maxHeartbeats 8000000 in
lemma s484_bad : bad 8 s484 := by
  apply np 7 s484 [s477,s443,s478,s479,s480,s481,s482,s471,s483] (by decide) (by decide)
  · decide +kernel
  · simp only [List.forall_mem_cons]
    exact ⟨s477_bad,s443_bad,s478_bad,s479_bad,s480_bad,s481_bad,s482_bad,s471_bad,s483_bad,by simp⟩

def s485 : List W := [w4,w15,w21,w47,w49,w60,w70,w81]

set_option maxRecDepth 16000 in
set_option maxHeartbeats 8000000 in
lemma s485_bad : bad 7 s485 := by
  exact ns 7 s485 (by decide) (by decide +kernel)

def s486 : List W := [w4,w15,w21,w45,w49,w60,w71,w81]

set_option maxRecDepth 16000 in
set_option maxHeartbeats 8000000 in
lemma s486_bad : bad 7 s486 := by
  exact ns 7 s486 (by decide) (by decide +kernel)

def s487 : List W := [w15,w21,w45,w49,w60,w70,w71,w81]

set_option maxRecDepth 16000 in
set_option maxHeartbeats 8000000 in
lemma s487_bad : bad 7 s487 := by
  exact ns 7 s487 (by decide) (by decide +kernel)

def s488 : List W := [w4,w15,w21,w45,w49,w60,w70,w85]

set_option maxRecDepth 16000 in
set_option maxHeartbeats 8000000 in
lemma s488_bad : bad 7 s488 := by
  exact ns 7 s488 (by decide) (by decide +kernel)

def s489 : List W := [w12,w14,w21,w49,w60,w70,w81]

set_option maxRecDepth 16000 in
set_option maxHeartbeats 8000000 in
lemma s489_bad : bad 6 s489 := by
  exact ns 6 s489 (by decide) (by decide +kernel)

def s490 : List W := [w12,w21,w49,w60,w71,w81]

set_option maxRecDepth 16000 in
set_option maxHeartbeats 8000000 in
lemma s490_bad : bad 6 s490 := by
  exact ns 6 s490 (by decide) (by decide +kernel)

def s491 : List W := [w4,w12,w21,w49,w60,w71,w81]

set_option maxRecDepth 16000 in
set_option maxHeartbeats 8000000 in
lemma s491_bad : bad 6 s491 := by
  exact ns 6 s491 (by decide) (by decide +kernel)

def s492 : List W := [w12,w21,w49,w60,w70,w71,w81]

set_option maxRecDepth 16000 in
set_option maxHeartbeats 8000000 in
lemma s492_bad : bad 6 s492 := by
  exact ns 6 s492 (by decide) (by decide +kernel)

def s493 : List W := [w4,w12,w21,w49,w60,w70,w85]

set_option maxRecDepth 16000 in
set_option maxHeartbeats 8000000 in
lemma s493_bad : bad 6 s493 := by
  exact ns 6 s493 (by decide) (by decide +kernel)

def s494 : List W := [w4,w12,w27,w49,w60,w70,w81]

set_option maxRecDepth 16000 in
set_option maxHeartbeats 8000000 in
lemma s494_bad : bad 6 s494 := by
  exact ns 6 s494 (by decide) (by decide +kernel)

def s495 : List W := [w4,w12,w21,w52,w60,w70,w81]

set_option maxRecDepth 16000 in
set_option maxHeartbeats 8000000 in
lemma s495_bad : bad 6 s495 := by
  exact ns 6 s495 (by decide) (by decide +kernel)

def s496 : List W := [w4,w12,w21,w49,w62,w70,w81]

set_option maxRecDepth 16000 in
set_option maxHeartbeats 8000000 in
lemma s496_bad : bad 6 s496 := by
  exact ns 6 s496 (by decide) (by decide +kernel)

def s497 : List W := [w4,w12,w21,w49,w60,w72,w81]

set_option maxRecDepth 16000 in
set_option maxHeartbeats 8000000 in
lemma s497_bad : bad 6 s497 := by
  exact ns 6 s497 (by decide) (by decide +kernel)

def s498 : List W := [w4,w12,w21,w49,w60,w70,w94]

set_option maxRecDepth 16000 in
set_option maxHeartbeats 8000000 in
lemma s498_bad : bad 6 s498 := by
  exact ns 6 s498 (by decide) (by decide +kernel)

def s499 : List W := [w4,w12,w21,w57,w60,w70,w81]

set_option maxRecDepth 16000 in
set_option maxHeartbeats 8000000 in
lemma s499_bad : bad 6 s499 := by
  exact ns 6 s499 (by decide) (by decide +kernel)

def s500 : List W := [w4,w12,w21,w49,w60,w77,w81]

set_option maxRecDepth 16000 in
set_option maxHeartbeats 8000000 in
lemma s500_bad : bad 6 s500 := by
  exact ns 6 s500 (by decide) (by decide +kernel)

def s501 : List W := [w4,w12,w18,w21,w49,w60,w70]

set_option maxRecDepth 16000 in
set_option maxHeartbeats 8000000 in
lemma s501_bad : bad 6 s501 := by
  exact ns 6 s501 (by decide) (by decide +kernel)

def s502 : List W := [w4,w12,w21,w49,w60,w79,w81]

set_option maxRecDepth 16000 in
set_option maxHeartbeats 8000000 in
lemma s502_bad : bad 6 s502 := by
  exact ns 6 s502 (by decide) (by decide +kernel)

def s503 : List W := [w4,w12,w21,w49,w60,w70,w98]

set_option maxRecDepth 16000 in
set_option maxHeartbeats 8000000 in
lemma s503_bad : bad 6 s503 := by
  exact ns 6 s503 (by decide) (by decide +kernel)

def s504 : List W := [w0,w4,w12,w21,w49,w60,w81]

set_option maxRecDepth 16000 in
set_option maxHeartbeats 8000000 in
lemma s504_bad : bad 6 s504 := by
  exact ns 6 s504 (by decide) (by decide +kernel)

def s505 : List W := [w4,w12,w21,w49,w60,w70,w102]

set_option maxRecDepth 16000 in
set_option maxHeartbeats 8000000 in
lemma s505_bad : bad 6 s505 := by
  exact ns 6 s505 (by decide) (by decide +kernel)

def s506 : List W := [w4,w12,w21,w49,w60,w70,w104]

set_option maxRecDepth 16000 in
set_option maxHeartbeats 8000000 in
lemma s506_bad : bad 6 s506 := by
  exact ns 6 s506 (by decide) (by decide +kernel)

def s507 : List W := [w4,w12,w21,w49,w60,w70,w81]

set_option maxRecDepth 16000 in
set_option maxHeartbeats 8000000 in
lemma s507_bad : bad 7 s507 := by
  apply np 6 s507 [s489,s490,s491,s492,s493,s494,s495,s496,s497,s498,s499,s500,s501,s502,s503,s504,s505,s506] (by decide) (by decide)
  · decide +kernel
  · simp only [List.forall_mem_cons]
    exact ⟨s489_bad,s490_bad,s491_bad,s492_bad,s493_bad,s494_bad,s495_bad,s496_bad,s497_bad,s498_bad,s499_bad,s500_bad,s501_bad,s502_bad,s503_bad,s504_bad,s505_bad,s506_bad,by simp⟩

def s508 : List W := [w4,w12,w15,w21,w49,w60,w70,w81]

set_option maxRecDepth 16000 in
set_option maxHeartbeats 8000000 in
lemma s508_bad : bad 7 s508 := by
  exact ns 7 s508 (by decide) (by decide +kernel)

def s509 : List W := [w4,w12,w21,w45,w49,w60,w70,w81]

set_option maxRecDepth 16000 in
set_option maxHeartbeats 8000000 in
lemma s509_bad : bad 7 s509 := by
  exact ns 7 s509 (by decide) (by decide +kernel)

def s510 : List W := [w4,w21,w45,w49,w53,w60,w70,w81]

set_option maxRecDepth 16000 in
set_option maxHeartbeats 8000000 in
lemma s510_bad : bad 7 s510 := by
  exact ns 7 s510 (by decide) (by decide +kernel)

def s511 : List W := [w4,w21,w45,w49,w60,w70,w74,w81]

set_option maxRecDepth 16000 in
set_option maxHeartbeats 8000000 in
lemma s511_bad : bad 7 s511 := by
  exact ns 7 s511 (by decide) (by decide +kernel)

def s512 : List W := [w4,w15,w21,w45,w49,w60,w77,w81]

set_option maxRecDepth 16000 in
set_option maxHeartbeats 8000000 in
lemma s512_bad : bad 7 s512 := by
  exact ns 7 s512 (by decide) (by decide +kernel)

def s513 : List W := [w4,w15,w21,w49,w60,w70,w95]

set_option maxRecDepth 16000 in
set_option maxHeartbeats 8000000 in
lemma s513_bad : bad 7 s513 := by
  exact ns 7 s513 (by decide) (by decide +kernel)

def s514 : List W := [w4,w15,w21,w45,w49,w60,w70,w95]

set_option maxRecDepth 16000 in
set_option maxHeartbeats 8000000 in
lemma s514_bad : bad 7 s514 := by
  exact ns 7 s514 (by decide) (by decide +kernel)

def s515 : List W := [w4,w15,w21,w49,w60,w70,w81,w95]

set_option maxRecDepth 16000 in
set_option maxHeartbeats 8000000 in
lemma s515_bad : bad 7 s515 := by
  exact ns 7 s515 (by decide) (by decide +kernel)

def s516 : List W := [w4,w15,w21,w45,w49,w60,w79,w81]

set_option maxRecDepth 16000 in
set_option maxHeartbeats 8000000 in
lemma s516_bad : bad 7 s516 := by
  exact ns 7 s516 (by decide) (by decide +kernel)

def s517 : List W := [w4,w15,w21,w45,w49,w60,w70,w98]

set_option maxRecDepth 16000 in
set_option maxHeartbeats 8000000 in
lemma s517_bad : bad 7 s517 := by
  exact ns 7 s517 (by decide) (by decide +kernel)

def s518 : List W := [w0,w4,w15,w21,w45,w49,w60,w81]

set_option maxRecDepth 16000 in
set_option maxHeartbeats 8000000 in
lemma s518_bad : bad 7 s518 := by
  exact ns 7 s518 (by decide) (by decide +kernel)

def s519 : List W := [w4,w15,w21,w45,w49,w60,w70,w102]

set_option maxRecDepth 16000 in
set_option maxHeartbeats 8000000 in
lemma s519_bad : bad 7 s519 := by
  exact ns 7 s519 (by decide) (by decide +kernel)

def s520 : List W := [w4,w15,w21,w45,w49,w60,w70,w104]

set_option maxRecDepth 16000 in
set_option maxHeartbeats 8000000 in
lemma s520_bad : bad 7 s520 := by
  exact ns 7 s520 (by decide) (by decide +kernel)

def s521 : List W := [w4,w15,w21,w45,w49,w60,w70,w81]

set_option maxRecDepth 16000 in
set_option maxHeartbeats 8000000 in
lemma s521_bad : bad 8 s521 := by
  apply np 7 s521 [s485,s444,s486,s487,s488,s462,s507,s508,s509,s510,s511,s472,s512,s483,s513,s514,s515,s516,s517,s518,s519,s520] (by decide) (by decide)
  · decide +kernel
  · simp only [List.forall_mem_cons]
    exact ⟨s485_bad,s444_bad,s486_bad,s487_bad,s488_bad,s462_bad,s507_bad,s508_bad,s509_bad,s510_bad,s511_bad,s472_bad,s512_bad,s483_bad,s513_bad,s514_bad,s515_bad,s516_bad,s517_bad,s518_bad,s519_bad,s520_bad,by simp⟩

def s522 : List W := [w4,w15,w21,w31,w45,w49,w60,w70,w81]

set_option maxRecDepth 16000 in
set_option maxHeartbeats 8000000 in
lemma s522_bad : bad 8 s522 := by
  exact ns 8 s522 (by decide) (by decide +kernel)

def s523 : List W := [w4,w15,w21,w38,w45,w49,w60,w70,w81]

set_option maxRecDepth 16000 in
set_option maxHeartbeats 8000000 in
lemma s523_bad : bad 8 s523 := by
  exact ns 8 s523 (by decide) (by decide +kernel)

def s524 : List W := [w4,w15,w21,w40,w49,w60,w70,w87]

set_option maxRecDepth 16000 in
set_option maxHeartbeats 8000000 in
lemma s524_bad : bad 7 s524 := by
  exact ns 7 s524 (by decide) (by decide +kernel)

def s525 : List W := [w4,w15,w21,w38,w49,w60,w71,w87]

set_option maxRecDepth 16000 in
set_option maxHeartbeats 8000000 in
lemma s525_bad : bad 7 s525 := by
  exact ns 7 s525 (by decide) (by decide +kernel)

def s526 : List W := [w15,w21,w38,w49,w60,w70,w71,w87]

set_option maxRecDepth 16000 in
set_option maxHeartbeats 8000000 in
lemma s526_bad : bad 7 s526 := by
  exact ns 7 s526 (by decide) (by decide +kernel)

def s527 : List W := [w4,w15,w21,w38,w49,w60,w70,w89]

set_option maxRecDepth 16000 in
set_option maxHeartbeats 8000000 in
lemma s527_bad : bad 7 s527 := by
  exact ns 7 s527 (by decide) (by decide +kernel)

def s528 : List W := [w4,w9,w15,w21,w49,w60,w70,w87]

set_option maxRecDepth 16000 in
set_option maxHeartbeats 8000000 in
lemma s528_bad : bad 7 s528 := by
  exact ns 7 s528 (by decide) (by decide +kernel)

def s529 : List W := [w4,w15,w21,w38,w49,w60,w77,w87]

set_option maxRecDepth 16000 in
set_option maxHeartbeats 8000000 in
lemma s529_bad : bad 7 s529 := by
  exact ns 7 s529 (by decide) (by decide +kernel)

def s530 : List W := [w4,w15,w21,w38,w49,w60,w70,w95]

set_option maxRecDepth 16000 in
set_option maxHeartbeats 8000000 in
lemma s530_bad : bad 7 s530 := by
  exact ns 7 s530 (by decide) (by decide +kernel)

def s531 : List W := [w4,w15,w21,w49,w60,w70,w87,w95]

set_option maxRecDepth 16000 in
set_option maxHeartbeats 8000000 in
lemma s531_bad : bad 7 s531 := by
  exact ns 7 s531 (by decide) (by decide +kernel)

def s532 : List W := [w4,w15,w21,w38,w49,w60,w79,w87]

set_option maxRecDepth 16000 in
set_option maxHeartbeats 8000000 in
lemma s532_bad : bad 7 s532 := by
  exact ns 7 s532 (by decide) (by decide +kernel)

def s533 : List W := [w0,w4,w15,w21,w38,w49,w60,w87]

set_option maxRecDepth 16000 in
set_option maxHeartbeats 8000000 in
lemma s533_bad : bad 7 s533 := by
  exact ns 7 s533 (by decide) (by decide +kernel)

def s534 : List W := [w4,w15,w21,w38,w49,w60,w70,w87]

set_option maxRecDepth 16000 in
set_option maxHeartbeats 8000000 in
lemma s534_bad : bad 8 s534 := by
  apply np 7 s534 [s524,s447,s525,s526,s527,s463,s528,s473,s529,s513,s530,s531,s532,s533] (by decide) (by decide)
  · decide +kernel
  · simp only [List.forall_mem_cons]
    exact ⟨s524_bad,s447_bad,s525_bad,s526_bad,s527_bad,s463_bad,s528_bad,s473_bad,s529_bad,s513_bad,s530_bad,s531_bad,s532_bad,s533_bad,by simp⟩

def s535 : List W := [w4,w15,w21,w31,w38,w49,w60,w70,w87]

set_option maxRecDepth 16000 in
set_option maxHeartbeats 8000000 in
lemma s535_bad : bad 8 s535 := by
  exact ns 8 s535 (by decide) (by decide +kernel)

def s536 : List W := [w4,w15,w21,w38,w49,w60,w70,w81,w87]

set_option maxRecDepth 16000 in
set_option maxHeartbeats 8000000 in
lemma s536_bad : bad 8 s536 := by
  exact ns 8 s536 (by decide) (by decide +kernel)

def s537 : List W := [w4,w15,w21,w33,w49,w60,w70,w91]

set_option maxRecDepth 16000 in
set_option maxHeartbeats 8000000 in
lemma s537_bad : bad 7 s537 := by
  exact ns 7 s537 (by decide) (by decide +kernel)

def s538 : List W := [w4,w15,w21,w31,w49,w60,w71,w91]

set_option maxRecDepth 16000 in
set_option maxHeartbeats 8000000 in
lemma s538_bad : bad 7 s538 := by
  exact ns 7 s538 (by decide) (by decide +kernel)

def s539 : List W := [w15,w21,w31,w49,w60,w70,w71,w91]

set_option maxRecDepth 16000 in
set_option maxHeartbeats 8000000 in
lemma s539_bad : bad 7 s539 := by
  exact ns 7 s539 (by decide) (by decide +kernel)

def s540 : List W := [w4,w15,w21,w31,w49,w60,w70,w93]

set_option maxRecDepth 16000 in
set_option maxHeartbeats 8000000 in
lemma s540_bad : bad 7 s540 := by
  exact ns 7 s540 (by decide) (by decide +kernel)

def s541 : List W := [w4,w6,w15,w21,w49,w60,w70,w91]

set_option maxRecDepth 16000 in
set_option maxHeartbeats 8000000 in
lemma s541_bad : bad 7 s541 := by
  exact ns 7 s541 (by decide) (by decide +kernel)

def s542 : List W := [w4,w15,w21,w31,w49,w60,w77,w91]

set_option maxRecDepth 16000 in
set_option maxHeartbeats 8000000 in
lemma s542_bad : bad 7 s542 := by
  exact ns 7 s542 (by decide) (by decide +kernel)

def s543 : List W := [w4,w15,w21,w31,w49,w60,w70,w95]

set_option maxRecDepth 16000 in
set_option maxHeartbeats 8000000 in
lemma s543_bad : bad 7 s543 := by
  exact ns 7 s543 (by decide) (by decide +kernel)

def s544 : List W := [w4,w15,w21,w49,w60,w70,w91,w95]

set_option maxRecDepth 16000 in
set_option maxHeartbeats 8000000 in
lemma s544_bad : bad 7 s544 := by
  exact ns 7 s544 (by decide) (by decide +kernel)

def s545 : List W := [w4,w15,w21,w31,w49,w60,w79,w91]

set_option maxRecDepth 16000 in
set_option maxHeartbeats 8000000 in
lemma s545_bad : bad 7 s545 := by
  exact ns 7 s545 (by decide) (by decide +kernel)

def s546 : List W := [w0,w4,w15,w21,w31,w49,w60,w91]

set_option maxRecDepth 16000 in
set_option maxHeartbeats 8000000 in
lemma s546_bad : bad 7 s546 := by
  exact ns 7 s546 (by decide) (by decide +kernel)

def s547 : List W := [w4,w15,w21,w31,w49,w60,w70,w91]

set_option maxRecDepth 16000 in
set_option maxHeartbeats 8000000 in
lemma s547_bad : bad 8 s547 := by
  apply np 7 s547 [s537,s450,s538,s539,s540,s464,s541,s474,s542,s513,s543,s544,s545,s546] (by decide) (by decide)
  · decide +kernel
  · simp only [List.forall_mem_cons]
    exact ⟨s537_bad,s450_bad,s538_bad,s539_bad,s540_bad,s464_bad,s541_bad,s474_bad,s542_bad,s513_bad,s543_bad,s544_bad,s545_bad,s546_bad,by simp⟩

def s548 : List W := [w4,w15,w21,w31,w38,w49,w60,w70,w91]

set_option maxRecDepth 16000 in
set_option maxHeartbeats 8000000 in
lemma s548_bad : bad 8 s548 := by
  exact ns 8 s548 (by decide) (by decide +kernel)

def s549 : List W := [w4,w15,w21,w31,w49,w60,w70,w81,w91]

set_option maxRecDepth 16000 in
set_option maxHeartbeats 8000000 in
lemma s549_bad : bad 8 s549 := by
  exact ns 8 s549 (by decide) (by decide +kernel)

def s550 : List W := [w4,w15,w21,w31,w38,w49,w60,w79,w81]

set_option maxRecDepth 16000 in
set_option maxHeartbeats 8000000 in
lemma s550_bad : bad 8 s550 := by
  exact ns 8 s550 (by decide) (by decide +kernel)

def s551 : List W := [w4,w15,w21,w31,w38,w49,w60,w70,w98]

set_option maxRecDepth 16000 in
set_option maxHeartbeats 8000000 in
lemma s551_bad : bad 8 s551 := by
  exact ns 8 s551 (by decide) (by decide +kernel)

def s552 : List W := [w0,w4,w15,w21,w31,w38,w49,w60,w81]

set_option maxRecDepth 16000 in
set_option maxHeartbeats 8000000 in
lemma s552_bad : bad 8 s552 := by
  exact ns 8 s552 (by decide) (by decide +kernel)

def s553 : List W := [w4,w15,w21,w31,w38,w49,w60,w70,w102]

set_option maxRecDepth 16000 in
set_option maxHeartbeats 8000000 in
lemma s553_bad : bad 8 s553 := by
  exact ns 8 s553 (by decide) (by decide +kernel)

def s554 : List W := [w4,w15,w21,w31,w38,w49,w60,w70,w104]

set_option maxRecDepth 16000 in
set_option maxHeartbeats 8000000 in
lemma s554_bad : bad 8 s554 := by
  exact ns 8 s554 (by decide) (by decide +kernel)

def s555 : List W := [w4,w15,w21,w31,w38,w49,w60,w70,w81]

set_option maxRecDepth 16000 in
set_option maxHeartbeats 8000000 in
lemma s555_bad : bad 9 s555 := by
  apply np 8 s555 [s436,s437,s456,s457,s458,s459,s465,s466,s467,s468,s469,s475,s476,s484,s521,s522,s523,s534,s535,s536,s547,s548,s549,s550,s551,s552,s553,s554] (by decide) (by decide)
  · decide +kernel
  · simp only [List.forall_mem_cons]
    exact ⟨s436_bad,s437_bad,s456_bad,s457_bad,s458_bad,s459_bad,s465_bad,s466_bad,s467_bad,s468_bad,s469_bad,s475_bad,s476_bad,s484_bad,s521_bad,s522_bad,s523_bad,s534_bad,s535_bad,s536_bad,s547_bad,s548_bad,s549_bad,s550_bad,s551_bad,s552_bad,s553_bad,s554_bad,by simp⟩

def s556 : List W := [w1,w15,w21,w31,w38,w49,w60,w71,w81]

set_option maxRecDepth 16000 in
set_option maxHeartbeats 8000000 in
lemma s556_bad : bad 8 s556 := by
  exact ns 8 s556 (by decide) (by decide +kernel)

def s557 : List W := [w1,w4,w28,w31,w38,w49,w60,w70,w81]

set_option maxRecDepth 16000 in
set_option maxHeartbeats 8000000 in
lemma s557_bad : bad 8 s557 := by
  exact ns 8 s557 (by decide) (by decide +kernel)

def s558 : List W := [w1,w4,w21,w31,w38,w53,w60,w70,w81]

set_option maxRecDepth 16000 in
set_option maxHeartbeats 8000000 in
lemma s558_bad : bad 8 s558 := by
  exact ns 8 s558 (by decide) (by decide +kernel)

def s559 : List W := [w1,w4,w21,w31,w38,w49,w60,w74,w81]

set_option maxRecDepth 16000 in
set_option maxHeartbeats 8000000 in
lemma s559_bad : bad 8 s559 := by
  exact ns 8 s559 (by decide) (by decide +kernel)

def s560 : List W := [w4,w15,w21,w45,w49,w60,w70,w83]

set_option maxRecDepth 16000 in
set_option maxHeartbeats 8000000 in
lemma s560_bad : bad 7 s560 := by
  exact ns 7 s560 (by decide) (by decide +kernel)

def s561 : List W := [w1,w15,w21,w45,w49,w60,w71,w81]

set_option maxRecDepth 16000 in
set_option maxHeartbeats 8000000 in
lemma s561_bad : bad 7 s561 := by
  exact ns 7 s561 (by decide) (by decide +kernel)

def s562 : List W := [w1,w4,w28,w45,w49,w60,w70,w81]

set_option maxRecDepth 16000 in
set_option maxHeartbeats 8000000 in
lemma s562_bad : bad 7 s562 := by
  exact ns 7 s562 (by decide) (by decide +kernel)

def s563 : List W := [w1,w4,w12,w21,w49,w60,w70,w81]

set_option maxRecDepth 16000 in
set_option maxHeartbeats 8000000 in
lemma s563_bad : bad 7 s563 := by
  exact ns 7 s563 (by decide) (by decide +kernel)

def s564 : List W := [w1,w4,w21,w45,w53,w60,w70,w81]

set_option maxRecDepth 16000 in
set_option maxHeartbeats 8000000 in
lemma s564_bad : bad 7 s564 := by
  exact ns 7 s564 (by decide) (by decide +kernel)

def s565 : List W := [w1,w4,w21,w45,w49,w60,w74,w81]

set_option maxRecDepth 16000 in
set_option maxHeartbeats 8000000 in
lemma s565_bad : bad 7 s565 := by
  exact ns 7 s565 (by decide) (by decide +kernel)

def s566 : List W := [w1,w4,w15,w21,w49,w60,w70,w95]

set_option maxRecDepth 16000 in
set_option maxHeartbeats 8000000 in
lemma s566_bad : bad 7 s566 := by
  exact ns 7 s566 (by decide) (by decide +kernel)

def s567 : List W := [w1,w4,w15,w21,w45,w60,w70,w98]

set_option maxRecDepth 16000 in
set_option maxHeartbeats 8000000 in
lemma s567_bad : bad 7 s567 := by
  exact ns 7 s567 (by decide) (by decide +kernel)

def s568 : List W := [w1,w4,w15,w21,w45,w49,w70,w102]

set_option maxRecDepth 16000 in
set_option maxHeartbeats 8000000 in
lemma s568_bad : bad 7 s568 := by
  exact ns 7 s568 (by decide) (by decide +kernel)

def s569 : List W := [w1,w4,w15,w21,w45,w49,w60,w104]

set_option maxRecDepth 16000 in
set_option maxHeartbeats 8000000 in
lemma s569_bad : bad 7 s569 := by
  exact ns 7 s569 (by decide) (by decide +kernel)

def s570 : List W := [w1,w4,w15,w21,w45,w49,w60,w70,w81]

set_option maxRecDepth 16000 in
set_option maxHeartbeats 8000000 in
lemma s570_bad : bad 8 s570 := by
  apply np 7 s570 [s218,s518,s560,s561,s562,s563,s564,s565,s566,s567,s568,s569] (by decide) (by decide)
  · decide +kernel
  · simp only [List.forall_mem_cons]
    exact ⟨s218_bad,s518_bad,s560_bad,s561_bad,s562_bad,s563_bad,s564_bad,s565_bad,s566_bad,s567_bad,s568_bad,s569_bad,by simp⟩

def s571 : List W := [w1,w4,w15,w21,w38,w49,w60,w70,w87]

set_option maxRecDepth 16000 in
set_option maxHeartbeats 8000000 in
lemma s571_bad : bad 8 s571 := by
  exact ns 8 s571 (by decide) (by decide +kernel)

def s572 : List W := [w1,w4,w15,w21,w31,w49,w60,w70,w91]

set_option maxRecDepth 16000 in
set_option maxHeartbeats 8000000 in
lemma s572_bad : bad 8 s572 := by
  exact ns 8 s572 (by decide) (by decide +kernel)

def s573 : List W := [w1,w4,w15,w21,w31,w38,w60,w70,w98]

set_option maxRecDepth 16000 in
set_option maxHeartbeats 8000000 in
lemma s573_bad : bad 8 s573 := by
  exact ns 8 s573 (by decide) (by decide +kernel)

def s574 : List W := [w1,w4,w15,w21,w31,w38,w49,w60,w104]

set_option maxRecDepth 16000 in
set_option maxHeartbeats 8000000 in
lemma s574_bad : bad 8 s574 := by
  exact ns 8 s574 (by decide) (by decide +kernel)

def s575 : List W := [w1,w4,w15,w21,w31,w38,w49,w60,w70,w81]

set_option maxRecDepth 16000 in
set_option maxHeartbeats 8000000 in
lemma s575_bad : bad 9 s575 := by
  apply np 8 s575 [s212,s414,s552,s2,s556,s557,s558,s559,s570,s571,s572,s573,s13,s574] (by decide) (by decide)
  · decide +kernel
  · simp only [List.forall_mem_cons]
    exact ⟨s212_bad,s414_bad,s552_bad,s2_bad,s556_bad,s557_bad,s558_bad,s559_bad,s570_bad,s571_bad,s572_bad,s573_bad,s13_bad,s574_bad,by simp⟩

def s576 : List W := [w15,w21,w33,w38,w49,w59,w60,w70,w81]

set_option maxRecDepth 16000 in
set_option maxHeartbeats 8000000 in
lemma s576_bad : bad 8 s576 := by
  exact ns 8 s576 (by decide) (by decide +kernel)

def s577 : List W := [w15,w21,w31,w40,w49,w59,w60,w70,w81]

set_option maxRecDepth 16000 in
set_option maxHeartbeats 8000000 in
lemma s577_bad : bad 8 s577 := by
  exact ns 8 s577 (by decide) (by decide +kernel)

def s578 : List W := [w15,w21,w31,w38,w49,w59,w60,w71,w81]

set_option maxRecDepth 16000 in
set_option maxHeartbeats 8000000 in
lemma s578_bad : bad 8 s578 := by
  exact ns 8 s578 (by decide) (by decide +kernel)

def s579 : List W := [w4,w21,w31,w38,w49,w60,w63,w70,w81]

set_option maxRecDepth 16000 in
set_option maxHeartbeats 8000000 in
lemma s579_bad : bad 8 s579 := by
  exact ns 8 s579 (by decide) (by decide +kernel)

def s580 : List W := [w4,w15,w21,w45,w49,w59,w60,w70,w81]

set_option maxRecDepth 16000 in
set_option maxHeartbeats 8000000 in
lemma s580_bad : bad 8 s580 := by
  exact ns 8 s580 (by decide) (by decide +kernel)

def s581 : List W := [w4,w15,w21,w38,w49,w59,w60,w70,w87]

set_option maxRecDepth 16000 in
set_option maxHeartbeats 8000000 in
lemma s581_bad : bad 8 s581 := by
  exact ns 8 s581 (by decide) (by decide +kernel)

def s582 : List W := [w4,w15,w21,w31,w49,w59,w60,w70,w91]

set_option maxRecDepth 16000 in
set_option maxHeartbeats 8000000 in
lemma s582_bad : bad 8 s582 := by
  exact ns 8 s582 (by decide) (by decide +kernel)

def s583 : List W := [w4,w15,w21,w31,w38,w49,w60,w70,w101]

set_option maxRecDepth 16000 in
set_option maxHeartbeats 8000000 in
lemma s583_bad : bad 8 s583 := by
  exact ns 8 s583 (by decide) (by decide +kernel)

def s584 : List W := [w4,w15,w21,w31,w38,w49,w59,w60,w70,w81]

set_option maxRecDepth 16000 in
set_option maxHeartbeats 8000000 in
lemma s584_bad : bad 9 s584 := by
  apply np 8 s584 [s576,s577,s578,s579,s580,s581,s582,s583] (by decide) (by decide)
  · decide +kernel
  · simp only [List.forall_mem_cons]
    exact ⟨s576_bad,s577_bad,s578_bad,s579_bad,s580_bad,s581_bad,s582_bad,s583_bad,by simp⟩

def s585 : List W := [w1,w5,w15,w21,w31,w38,w49,w59,w81]

set_option maxRecDepth 16000 in
set_option maxHeartbeats 8000000 in
lemma s585_bad : bad 8 s585 := by
  exact ns 8 s585 (by decide) (by decide +kernel)

def s586 : List W := [w1,w16,w21,w33,w38,w49,w59,w81]

set_option maxRecDepth 16000 in
set_option maxHeartbeats 8000000 in
lemma s586_bad : bad 7 s586 := by
  exact ns 7 s586 (by decide) (by decide +kernel)

def s587 : List W := [w1,w16,w21,w31,w40,w49,w59,w81]

set_option maxRecDepth 16000 in
set_option maxHeartbeats 8000000 in
lemma s587_bad : bad 7 s587 := by
  exact ns 7 s587 (by decide) (by decide +kernel)

def s588 : List W := [w1,w4,w29,w31,w38,w49,w59,w81]

set_option maxRecDepth 16000 in
set_option maxHeartbeats 8000000 in
lemma s588_bad : bad 7 s588 := by
  exact ns 7 s588 (by decide) (by decide +kernel)

def s589 : List W := [w1,w4,w21,w31,w38,w54,w59,w81]

set_option maxRecDepth 16000 in
set_option maxHeartbeats 8000000 in
lemma s589_bad : bad 7 s589 := by
  exact ns 7 s589 (by decide) (by decide +kernel)

def s590 : List W := [w1,w4,w16,w21,w45,w49,w59,w81]

set_option maxRecDepth 16000 in
set_option maxHeartbeats 8000000 in
lemma s590_bad : bad 7 s590 := by
  exact ns 7 s590 (by decide) (by decide +kernel)

def s591 : List W := [w1,w4,w16,w21,w38,w49,w59,w87]

set_option maxRecDepth 16000 in
set_option maxHeartbeats 8000000 in
lemma s591_bad : bad 7 s591 := by
  exact ns 7 s591 (by decide) (by decide +kernel)

def s592 : List W := [w1,w4,w16,w21,w31,w49,w59,w91]

set_option maxRecDepth 16000 in
set_option maxHeartbeats 8000000 in
lemma s592_bad : bad 7 s592 := by
  exact ns 7 s592 (by decide) (by decide +kernel)

def s593 : List W := [w1,w4,w16,w21,w31,w38,w59,w98]

set_option maxRecDepth 16000 in
set_option maxHeartbeats 8000000 in
lemma s593_bad : bad 7 s593 := by
  exact ns 7 s593 (by decide) (by decide +kernel)

def s594 : List W := [w1,w4,w16,w21,w31,w38,w49,w101]

set_option maxRecDepth 16000 in
set_option maxHeartbeats 8000000 in
lemma s594_bad : bad 7 s594 := by
  exact ns 7 s594 (by decide) (by decide +kernel)

def s595 : List W := [w1,w4,w16,w21,w31,w38,w49,w59,w81]

set_option maxRecDepth 16000 in
set_option maxHeartbeats 8000000 in
lemma s595_bad : bad 8 s595 := by
  apply np 7 s595 [s168,s385,s586,s587,s588,s589,s590,s591,s592,s593,s594] (by decide) (by decide)
  · decide +kernel
  · simp only [List.forall_mem_cons]
    exact ⟨s168_bad,s385_bad,s586_bad,s587_bad,s588_bad,s589_bad,s590_bad,s591_bad,s592_bad,s593_bad,s594_bad,by simp⟩

def s596 : List W := [w4,w15,w22,w31,w38,w49,w60,w81]

set_option maxRecDepth 16000 in
set_option maxHeartbeats 8000000 in
lemma s596_bad : bad 7 s596 := by
  exact ns 7 s596 (by decide) (by decide +kernel)

def s597 : List W := [w1,w15,w22,w33,w38,w49,w59,w81]

set_option maxRecDepth 16000 in
set_option maxHeartbeats 8000000 in
lemma s597_bad : bad 7 s597 := by
  exact ns 7 s597 (by decide) (by decide +kernel)

def s598 : List W := [w1,w15,w22,w31,w40,w49,w59,w81]

set_option maxRecDepth 16000 in
set_option maxHeartbeats 8000000 in
lemma s598_bad : bad 7 s598 := by
  exact ns 7 s598 (by decide) (by decide +kernel)

def s599 : List W := [w1,w4,w22,w31,w38,w53,w59,w81]

set_option maxRecDepth 16000 in
set_option maxHeartbeats 8000000 in
lemma s599_bad : bad 7 s599 := by
  exact ns 7 s599 (by decide) (by decide +kernel)

def s600 : List W := [w1,w4,w22,w31,w38,w49,w63,w81]

set_option maxRecDepth 16000 in
set_option maxHeartbeats 8000000 in
lemma s600_bad : bad 7 s600 := by
  exact ns 7 s600 (by decide) (by decide +kernel)

def s601 : List W := [w1,w4,w15,w22,w45,w49,w59,w81]

set_option maxRecDepth 16000 in
set_option maxHeartbeats 8000000 in
lemma s601_bad : bad 7 s601 := by
  exact ns 7 s601 (by decide) (by decide +kernel)

def s602 : List W := [w1,w4,w15,w22,w38,w49,w59,w87]

set_option maxRecDepth 16000 in
set_option maxHeartbeats 8000000 in
lemma s602_bad : bad 7 s602 := by
  exact ns 7 s602 (by decide) (by decide +kernel)

def s603 : List W := [w1,w4,w15,w22,w31,w49,w59,w91]

set_option maxRecDepth 16000 in
set_option maxHeartbeats 8000000 in
lemma s603_bad : bad 7 s603 := by
  exact ns 7 s603 (by decide) (by decide +kernel)

def s604 : List W := [w1,w4,w15,w22,w31,w38,w59,w98]

set_option maxRecDepth 16000 in
set_option maxHeartbeats 8000000 in
lemma s604_bad : bad 7 s604 := by
  exact ns 7 s604 (by decide) (by decide +kernel)

def s605 : List W := [w1,w4,w15,w22,w31,w38,w49,w101]

set_option maxRecDepth 16000 in
set_option maxHeartbeats 8000000 in
lemma s605_bad : bad 7 s605 := by
  exact ns 7 s605 (by decide) (by decide +kernel)

def s606 : List W := [w1,w4,w15,w22,w31,w38,w49,w59,w81]

set_option maxRecDepth 16000 in
set_option maxHeartbeats 8000000 in
lemma s606_bad : bad 8 s606 := by
  apply np 7 s606 [s169,s386,s596,s597,s598,s588,s599,s600,s601,s602,s603,s604,s605] (by decide) (by decide)
  · decide +kernel
  · simp only [List.forall_mem_cons]
    exact ⟨s169_bad,s386_bad,s596_bad,s597_bad,s598_bad,s588_bad,s599_bad,s600_bad,s601_bad,s602_bad,s603_bad,s604_bad,s605_bad,by simp⟩

def s607 : List W := [w4,w15,w21,w31,w38,w50,w60,w81]

set_option maxRecDepth 16000 in
set_option maxHeartbeats 8000000 in
lemma s607_bad : bad 7 s607 := by
  exact ns 7 s607 (by decide) (by decide +kernel)

def s608 : List W := [w1,w15,w21,w33,w38,w50,w59,w81]

set_option maxRecDepth 16000 in
set_option maxHeartbeats 8000000 in
lemma s608_bad : bad 7 s608 := by
  exact ns 7 s608 (by decide) (by decide +kernel)

def s609 : List W := [w1,w15,w21,w31,w40,w50,w59,w81]

set_option maxRecDepth 16000 in
set_option maxHeartbeats 8000000 in
lemma s609_bad : bad 7 s609 := by
  exact ns 7 s609 (by decide) (by decide +kernel)

def s610 : List W := [w1,w4,w28,w31,w38,w50,w59,w81]

set_option maxRecDepth 16000 in
set_option maxHeartbeats 8000000 in
lemma s610_bad : bad 7 s610 := by
  exact ns 7 s610 (by decide) (by decide +kernel)

def s611 : List W := [w1,w4,w21,w31,w38,w50,w63,w81]

set_option maxRecDepth 16000 in
set_option maxHeartbeats 8000000 in
lemma s611_bad : bad 7 s611 := by
  exact ns 7 s611 (by decide) (by decide +kernel)

def s612 : List W := [w1,w4,w15,w21,w45,w50,w59,w81]

set_option maxRecDepth 16000 in
set_option maxHeartbeats 8000000 in
lemma s612_bad : bad 7 s612 := by
  exact ns 7 s612 (by decide) (by decide +kernel)

def s613 : List W := [w1,w4,w15,w21,w38,w50,w59,w87]

set_option maxRecDepth 16000 in
set_option maxHeartbeats 8000000 in
lemma s613_bad : bad 7 s613 := by
  exact ns 7 s613 (by decide) (by decide +kernel)

def s614 : List W := [w1,w4,w15,w21,w31,w50,w59,w91]

set_option maxRecDepth 16000 in
set_option maxHeartbeats 8000000 in
lemma s614_bad : bad 7 s614 := by
  exact ns 7 s614 (by decide) (by decide +kernel)

def s615 : List W := [w1,w4,w15,w21,w31,w38,w59,w99]

set_option maxRecDepth 16000 in
set_option maxHeartbeats 8000000 in
lemma s615_bad : bad 7 s615 := by
  exact ns 7 s615 (by decide) (by decide +kernel)

def s616 : List W := [w1,w4,w15,w21,w31,w38,w50,w101]

set_option maxRecDepth 16000 in
set_option maxHeartbeats 8000000 in
lemma s616_bad : bad 7 s616 := by
  exact ns 7 s616 (by decide) (by decide +kernel)

def s617 : List W := [w1,w4,w15,w21,w31,w38,w50,w59,w81]

set_option maxRecDepth 16000 in
set_option maxHeartbeats 8000000 in
lemma s617_bad : bad 8 s617 := by
  apply np 7 s617 [s170,s387,s607,s608,s609,s610,s589,s611,s612,s613,s614,s615,s616] (by decide) (by decide)
  · decide +kernel
  · simp only [List.forall_mem_cons]
    exact ⟨s170_bad,s387_bad,s607_bad,s608_bad,s609_bad,s610_bad,s589_bad,s611_bad,s612_bad,s613_bad,s614_bad,s615_bad,s616_bad,by simp⟩

def s618 : List W := [w1,w4,w15,w21,w31,w38,w49,w59,w82]

set_option maxRecDepth 16000 in
set_option maxHeartbeats 8000000 in
lemma s618_bad : bad 8 s618 := by
  exact ns 8 s618 (by decide) (by decide +kernel)

def s619 : List W := [w1,w15,w21,w33,w38,w49,w59,w82]

set_option maxRecDepth 16000 in
set_option maxHeartbeats 8000000 in
lemma s619_bad : bad 7 s619 := by
  exact ns 7 s619 (by decide) (by decide +kernel)

def s620 : List W := [w0,w1,w28,w33,w38,w49,w59,w81]

set_option maxRecDepth 16000 in
set_option maxHeartbeats 8000000 in
lemma s620_bad : bad 7 s620 := by
  exact ns 7 s620 (by decide) (by decide +kernel)

def s621 : List W := [w0,w1,w21,w33,w38,w53,w59,w81]

set_option maxRecDepth 16000 in
set_option maxHeartbeats 8000000 in
lemma s621_bad : bad 7 s621 := by
  exact ns 7 s621 (by decide) (by decide +kernel)

def s622 : List W := [w0,w1,w21,w33,w38,w49,w63,w81]

set_option maxRecDepth 16000 in
set_option maxHeartbeats 8000000 in
lemma s622_bad : bad 7 s622 := by
  exact ns 7 s622 (by decide) (by decide +kernel)

def s623 : List W := [w0,w1,w15,w21,w47,w49,w59,w81]

set_option maxRecDepth 16000 in
set_option maxHeartbeats 8000000 in
lemma s623_bad : bad 7 s623 := by
  exact ns 7 s623 (by decide) (by decide +kernel)

def s624 : List W := [w0,w1,w15,w21,w33,w49,w59,w91]

set_option maxRecDepth 16000 in
set_option maxHeartbeats 8000000 in
lemma s624_bad : bad 7 s624 := by
  exact ns 7 s624 (by decide) (by decide +kernel)

def s625 : List W := [w0,w1,w15,w21,w33,w38,w49,w59,w81]

set_option maxRecDepth 16000 in
set_option maxHeartbeats 8000000 in
lemma s625_bad : bad 8 s625 := by
  apply np 7 s625 [s586,s597,s608,s619,s261,s620,s621,s622,s623,s624] (by decide) (by decide)
  · decide +kernel
  · simp only [List.forall_mem_cons]
    exact ⟨s586_bad,s597_bad,s608_bad,s619_bad,s261_bad,s620_bad,s621_bad,s622_bad,s623_bad,s624_bad,by simp⟩

def s626 : List W := [w1,w15,w21,w31,w40,w49,w59,w82]

set_option maxRecDepth 16000 in
set_option maxHeartbeats 8000000 in
lemma s626_bad : bad 7 s626 := by
  exact ns 7 s626 (by decide) (by decide +kernel)

def s627 : List W := [w0,w1,w28,w31,w40,w49,w59,w81]

set_option maxRecDepth 16000 in
set_option maxHeartbeats 8000000 in
lemma s627_bad : bad 7 s627 := by
  exact ns 7 s627 (by decide) (by decide +kernel)

def s628 : List W := [w0,w1,w21,w31,w40,w53,w59,w81]

set_option maxRecDepth 16000 in
set_option maxHeartbeats 8000000 in
lemma s628_bad : bad 7 s628 := by
  exact ns 7 s628 (by decide) (by decide +kernel)

def s629 : List W := [w0,w1,w21,w31,w40,w49,w63,w81]

set_option maxRecDepth 16000 in
set_option maxHeartbeats 8000000 in
lemma s629_bad : bad 7 s629 := by
  exact ns 7 s629 (by decide) (by decide +kernel)

def s630 : List W := [w0,w1,w15,w21,w40,w49,w59,w87]

set_option maxRecDepth 16000 in
set_option maxHeartbeats 8000000 in
lemma s630_bad : bad 7 s630 := by
  exact ns 7 s630 (by decide) (by decide +kernel)

def s631 : List W := [w0,w1,w15,w21,w31,w40,w49,w59,w81]

set_option maxRecDepth 16000 in
set_option maxHeartbeats 8000000 in
lemma s631_bad : bad 8 s631 := by
  apply np 7 s631 [s587,s598,s609,s626,s27,s627,s628,s629,s623,s630] (by decide) (by decide)
  · decide +kernel
  · simp only [List.forall_mem_cons]
    exact ⟨s587_bad,s598_bad,s609_bad,s626_bad,s27_bad,s627_bad,s628_bad,s629_bad,s623_bad,s630_bad,by simp⟩

def s632 : List W := [w1,w5,w28,w31,w38,w49,w59,w81]

set_option maxRecDepth 16000 in
set_option maxHeartbeats 8000000 in
lemma s632_bad : bad 7 s632 := by
  exact ns 7 s632 (by decide) (by decide +kernel)

def s633 : List W := [w1,w4,w28,w31,w38,w49,w59,w82]

set_option maxRecDepth 16000 in
set_option maxHeartbeats 8000000 in
lemma s633_bad : bad 7 s633 := by
  exact ns 7 s633 (by decide) (by decide +kernel)

def s634 : List W := [w0,w1,w4,w28,w45,w49,w59,w81]

set_option maxRecDepth 16000 in
set_option maxHeartbeats 8000000 in
lemma s634_bad : bad 7 s634 := by
  exact ns 7 s634 (by decide) (by decide +kernel)

def s635 : List W := [w0,w1,w4,w28,w38,w49,w59,w87]

set_option maxRecDepth 16000 in
set_option maxHeartbeats 8000000 in
lemma s635_bad : bad 7 s635 := by
  exact ns 7 s635 (by decide) (by decide +kernel)

def s636 : List W := [w0,w1,w4,w28,w31,w49,w59,w91]

set_option maxRecDepth 16000 in
set_option maxHeartbeats 8000000 in
lemma s636_bad : bad 7 s636 := by
  exact ns 7 s636 (by decide) (by decide +kernel)

def s637 : List W := [w0,w1,w4,w28,w31,w38,w49,w59,w81]

set_option maxRecDepth 16000 in
set_option maxHeartbeats 8000000 in
lemma s637_bad : bad 8 s637 := by
  apply np 7 s637 [s632,s588,s610,s633,s62,s295,s620,s627,s634,s635,s636] (by decide) (by decide)
  · decide +kernel
  · simp only [List.forall_mem_cons]
    exact ⟨s632_bad,s588_bad,s610_bad,s633_bad,s62_bad,s295_bad,s620_bad,s627_bad,s634_bad,s635_bad,s636_bad,by simp⟩

def s638 : List W := [w1,w5,w21,w31,w38,w53,w59,w81]

set_option maxRecDepth 16000 in
set_option maxHeartbeats 8000000 in
lemma s638_bad : bad 7 s638 := by
  exact ns 7 s638 (by decide) (by decide +kernel)

def s639 : List W := [w1,w4,w21,w31,w38,w53,w59,w82]

set_option maxRecDepth 16000 in
set_option maxHeartbeats 8000000 in
lemma s639_bad : bad 7 s639 := by
  exact ns 7 s639 (by decide) (by decide +kernel)

def s640 : List W := [w0,w1,w4,w21,w45,w53,w59,w81]

set_option maxRecDepth 16000 in
set_option maxHeartbeats 8000000 in
lemma s640_bad : bad 7 s640 := by
  exact ns 7 s640 (by decide) (by decide +kernel)

def s641 : List W := [w0,w1,w4,w21,w31,w38,w53,w101]

set_option maxRecDepth 16000 in
set_option maxHeartbeats 8000000 in
lemma s641_bad : bad 7 s641 := by
  exact ns 7 s641 (by decide) (by decide +kernel)

def s642 : List W := [w0,w1,w4,w21,w31,w38,w53,w59,w81]

set_option maxRecDepth 16000 in
set_option maxHeartbeats 8000000 in
lemma s642_bad : bad 8 s642 := by
  apply np 7 s642 [s638,s599,s589,s639,s91,s321,s621,s628,s640,s641] (by decide) (by decide)
  · decide +kernel
  · simp only [List.forall_mem_cons]
    exact ⟨s638_bad,s599_bad,s589_bad,s639_bad,s91_bad,s321_bad,s621_bad,s628_bad,s640_bad,s641_bad,by simp⟩

def s643 : List W := [w0,w1,w4,w21,w31,w38,w49,w63,w81]

set_option maxRecDepth 16000 in
set_option maxHeartbeats 8000000 in
lemma s643_bad : bad 8 s643 := by
  exact ns 8 s643 (by decide) (by decide +kernel)

def s644 : List W := [w1,w5,w15,w21,w45,w49,w59,w81]

set_option maxRecDepth 16000 in
set_option maxHeartbeats 8000000 in
lemma s644_bad : bad 7 s644 := by
  exact ns 7 s644 (by decide) (by decide +kernel)

def s645 : List W := [w1,w4,w15,w21,w45,w49,w59,w82]

set_option maxRecDepth 16000 in
set_option maxHeartbeats 8000000 in
lemma s645_bad : bad 7 s645 := by
  exact ns 7 s645 (by decide) (by decide +kernel)

def s646 : List W := [w0,w1,w4,w12,w21,w49,w59,w81]

set_option maxRecDepth 16000 in
set_option maxHeartbeats 8000000 in
lemma s646_bad : bad 7 s646 := by
  exact ns 7 s646 (by decide) (by decide +kernel)

def s647 : List W := [w0,w1,w4,w21,w45,w49,w63,w81]

set_option maxRecDepth 16000 in
set_option maxHeartbeats 8000000 in
lemma s647_bad : bad 7 s647 := by
  exact ns 7 s647 (by decide) (by decide +kernel)

def s648 : List W := [w0,w1,w4,w15,w21,w49,w59,w95]

set_option maxRecDepth 16000 in
set_option maxHeartbeats 8000000 in
lemma s648_bad : bad 7 s648 := by
  exact ns 7 s648 (by decide) (by decide +kernel)

def s649 : List W := [w0,w1,w4,w15,w21,w45,w59,w98]

set_option maxRecDepth 16000 in
set_option maxHeartbeats 8000000 in
lemma s649_bad : bad 7 s649 := by
  exact ns 7 s649 (by decide) (by decide +kernel)

def s650 : List W := [w0,w1,w4,w15,w21,w45,w49,w101]

set_option maxRecDepth 16000 in
set_option maxHeartbeats 8000000 in
lemma s650_bad : bad 7 s650 := by
  exact ns 7 s650 (by decide) (by decide +kernel)

def s651 : List W := [w0,w1,w4,w15,w21,w45,w49,w59,w81]

set_option maxRecDepth 16000 in
set_option maxHeartbeats 8000000 in
lemma s651_bad : bad 8 s651 := by
  apply np 7 s651 [s644,s590,s601,s612,s645,s156,s518,s623,s634,s646,s640,s647,s648,s649,s650] (by decide) (by decide)
  · decide +kernel
  · simp only [List.forall_mem_cons]
    exact ⟨s644_bad,s590_bad,s601_bad,s612_bad,s645_bad,s156_bad,s518_bad,s623_bad,s634_bad,s646_bad,s640_bad,s647_bad,s648_bad,s649_bad,s650_bad,by simp⟩

def s652 : List W := [w1,w5,w15,w21,w38,w49,w59,w87]

set_option maxRecDepth 16000 in
set_option maxHeartbeats 8000000 in
lemma s652_bad : bad 7 s652 := by
  exact ns 7 s652 (by decide) (by decide +kernel)

def s653 : List W := [w0,w1,w4,w15,w21,w38,w49,w59,w87]

set_option maxRecDepth 16000 in
set_option maxHeartbeats 8000000 in
lemma s653_bad : bad 8 s653 := by
  apply np 7 s653 [s652,s591,s602,s613,s378,s533,s630,s635,s648] (by decide) (by decide)
  · decide +kernel
  · simp only [List.forall_mem_cons]
    exact ⟨s652_bad,s591_bad,s602_bad,s613_bad,s378_bad,s533_bad,s630_bad,s635_bad,s648_bad,by simp⟩

def s654 : List W := [w1,w5,w15,w21,w31,w49,w59,w91]

set_option maxRecDepth 16000 in
set_option maxHeartbeats 8000000 in
lemma s654_bad : bad 7 s654 := by
  exact ns 7 s654 (by decide) (by decide +kernel)

def s655 : List W := [w0,w1,w4,w15,w21,w31,w49,w59,w91]

set_option maxRecDepth 16000 in
set_option maxHeartbeats 8000000 in
lemma s655_bad : bad 8 s655 := by
  apply np 7 s655 [s654,s592,s603,s614,s171,s546,s624,s636,s648] (by decide) (by decide)
  · decide +kernel
  · simp only [List.forall_mem_cons]
    exact ⟨s654_bad,s592_bad,s603_bad,s614_bad,s171_bad,s546_bad,s624_bad,s636_bad,s648_bad,by simp⟩

def s656 : List W := [w0,w1,w4,w15,w21,w31,w38,w59,w98]

set_option maxRecDepth 16000 in
set_option maxHeartbeats 8000000 in
lemma s656_bad : bad 8 s656 := by
  exact ns 8 s656 (by decide) (by decide +kernel)

def s657 : List W := [w1,w5,w15,w21,w31,w38,w49,w101]

set_option maxRecDepth 16000 in
set_option maxHeartbeats 8000000 in
lemma s657_bad : bad 7 s657 := by
  exact ns 7 s657 (by decide) (by decide +kernel)

def s658 : List W := [w0,w1,w4,w15,w21,w31,w38,w49,w101]

set_option maxRecDepth 16000 in
set_option maxHeartbeats 8000000 in
lemma s658_bad : bad 8 s658 := by
  apply np 7 s658 [s657,s594,s605,s616,s172,s388,s641,s650] (by decide) (by decide)
  · decide +kernel
  · simp only [List.forall_mem_cons]
    exact ⟨s657_bad,s594_bad,s605_bad,s616_bad,s172_bad,s388_bad,s641_bad,s650_bad,by simp⟩

def s659 : List W := [w0,w1,w4,w15,w21,w31,w38,w49,w59,w81]

set_option maxRecDepth 16000 in
set_option maxHeartbeats 8000000 in
lemma s659_bad : bad 9 s659 := by
  apply np 8 s659 [s585,s595,s606,s617,s618,s173,s389,s552,s625,s631,s637,s642,s643,s651,s653,s655,s656,s658] (by decide) (by decide)
  · decide +kernel
  · simp only [List.forall_mem_cons]
    exact ⟨s585_bad,s595_bad,s606_bad,s617_bad,s618_bad,s173_bad,s389_bad,s552_bad,s625_bad,s631_bad,s637_bad,s642_bad,s643_bad,s651_bad,s653_bad,s655_bad,s656_bad,s658_bad,by simp⟩

def s660 : List W := [w1,w15,w21,w33,w38,w49,w59,w70,w85]

set_option maxRecDepth 16000 in
set_option maxHeartbeats 8000000 in
lemma s660_bad : bad 8 s660 := by
  exact ns 8 s660 (by decide) (by decide +kernel)

def s661 : List W := [w1,w15,w21,w31,w40,w49,w59,w70,w85]

set_option maxRecDepth 16000 in
set_option maxHeartbeats 8000000 in
lemma s661_bad : bad 8 s661 := by
  exact ns 8 s661 (by decide) (by decide +kernel)

def s662 : List W := [w1,w15,w21,w31,w38,w49,w59,w71,w85]

set_option maxRecDepth 16000 in
set_option maxHeartbeats 8000000 in
lemma s662_bad : bad 8 s662 := by
  exact ns 8 s662 (by decide) (by decide +kernel)

def s663 : List W := [w1,w4,w28,w31,w38,w49,w59,w70,w85]

set_option maxRecDepth 16000 in
set_option maxHeartbeats 8000000 in
lemma s663_bad : bad 8 s663 := by
  exact ns 8 s663 (by decide) (by decide +kernel)

def s664 : List W := [w1,w4,w21,w31,w38,w53,w59,w70,w85]

set_option maxRecDepth 16000 in
set_option maxHeartbeats 8000000 in
lemma s664_bad : bad 8 s664 := by
  exact ns 8 s664 (by decide) (by decide +kernel)

def s665 : List W := [w1,w4,w21,w31,w38,w49,w63,w70,w85]

set_option maxRecDepth 16000 in
set_option maxHeartbeats 8000000 in
lemma s665_bad : bad 8 s665 := by
  exact ns 8 s665 (by decide) (by decide +kernel)

def s666 : List W := [w1,w4,w21,w31,w38,w49,w59,w74,w85]

set_option maxRecDepth 16000 in
set_option maxHeartbeats 8000000 in
lemma s666_bad : bad 8 s666 := by
  exact ns 8 s666 (by decide) (by decide +kernel)

def s667 : List W := [w1,w4,w15,w21,w45,w49,w59,w70,w85]

set_option maxRecDepth 16000 in
set_option maxHeartbeats 8000000 in
lemma s667_bad : bad 8 s667 := by
  exact ns 8 s667 (by decide) (by decide +kernel)

def s668 : List W := [w1,w4,w15,w21,w38,w49,w59,w70,w89]

set_option maxRecDepth 16000 in
set_option maxHeartbeats 8000000 in
lemma s668_bad : bad 8 s668 := by
  exact ns 8 s668 (by decide) (by decide +kernel)

def s669 : List W := [w1,w4,w15,w21,w31,w49,w59,w70,w93]

set_option maxRecDepth 16000 in
set_option maxHeartbeats 8000000 in
lemma s669_bad : bad 8 s669 := by
  exact ns 8 s669 (by decide) (by decide +kernel)

def s670 : List W := [w1,w4,w15,w21,w31,w38,w49,w59,w105]

set_option maxRecDepth 16000 in
set_option maxHeartbeats 8000000 in
lemma s670_bad : bad 8 s670 := by
  exact ns 8 s670 (by decide) (by decide +kernel)

def s671 : List W := [w1,w4,w15,w21,w31,w38,w49,w59,w70,w85]

set_option maxRecDepth 16000 in
set_option maxHeartbeats 8000000 in
lemma s671_bad : bad 9 s671 := by
  apply np 8 s671 [s50,s281,s459,s660,s661,s662,s663,s664,s665,s666,s667,s668,s669,s670] (by decide) (by decide)
  · decide +kernel
  · simp only [List.forall_mem_cons]
    exact ⟨s50_bad,s281_bad,s459_bad,s660_bad,s661_bad,s662_bad,s663_bad,s664_bad,s665_bad,s666_bad,s667_bad,s668_bad,s669_bad,s670_bad,by simp⟩

def s672 : List W := [w1,w28,w33,w39,w49,w59,w70,w81]

set_option maxRecDepth 16000 in
set_option maxHeartbeats 8000000 in
lemma s672_bad : bad 7 s672 := by
  exact ns 7 s672 (by decide) (by decide +kernel)

def s673 : List W := [w28,w33,w38,w39,w49,w59,w70,w81]

set_option maxRecDepth 16000 in
set_option maxHeartbeats 8000000 in
lemma s673_bad : bad 7 s673 := by
  exact ns 7 s673 (by decide) (by decide +kernel)

def s674 : List W := [w1,w28,w33,w38,w49,w59,w70,w83]

set_option maxRecDepth 16000 in
set_option maxHeartbeats 8000000 in
lemma s674_bad : bad 7 s674 := by
  exact ns 7 s674 (by decide) (by decide +kernel)

def s675 : List W := [w1,w9,w28,w33,w49,w59,w70,w81]

set_option maxRecDepth 16000 in
set_option maxHeartbeats 8000000 in
lemma s675_bad : bad 7 s675 := by
  exact ns 7 s675 (by decide) (by decide +kernel)

def s676 : List W := [w1,w28,w33,w38,w58,w59,w70,w81]

set_option maxRecDepth 16000 in
set_option maxHeartbeats 8000000 in
lemma s676_bad : bad 7 s676 := by
  exact ns 7 s676 (by decide) (by decide +kernel)

def s677 : List W := [w1,w28,w33,w38,w49,w67,w70,w81]

set_option maxRecDepth 16000 in
set_option maxHeartbeats 8000000 in
lemma s677_bad : bad 7 s677 := by
  exact ns 7 s677 (by decide) (by decide +kernel)

def s678 : List W := [w1,w28,w33,w38,w49,w59,w78,w81]

set_option maxRecDepth 16000 in
set_option maxHeartbeats 8000000 in
lemma s678_bad : bad 7 s678 := by
  exact ns 7 s678 (by decide) (by decide +kernel)

def s679 : List W := [w1,w18,w28,w33,w38,w49,w59,w70]

set_option maxRecDepth 16000 in
set_option maxHeartbeats 8000000 in
lemma s679_bad : bad 7 s679 := by
  exact ns 7 s679 (by decide) (by decide +kernel)

def s680 : List W := [w1,w28,w47,w49,w59,w70,w81]

set_option maxRecDepth 16000 in
set_option maxHeartbeats 8000000 in
lemma s680_bad : bad 7 s680 := by
  exact ns 7 s680 (by decide) (by decide +kernel)

def s681 : List W := [w1,w28,w33,w47,w49,w59,w70,w81]

set_option maxRecDepth 16000 in
set_option maxHeartbeats 8000000 in
lemma s681_bad : bad 7 s681 := by
  exact ns 7 s681 (by decide) (by decide +kernel)

def s682 : List W := [w1,w28,w38,w47,w49,w59,w70,w81]

set_option maxRecDepth 16000 in
set_option maxHeartbeats 8000000 in
lemma s682_bad : bad 7 s682 := by
  exact ns 7 s682 (by decide) (by decide +kernel)

def s683 : List W := [w1,w2,w28,w33,w38,w49,w70,w81]

set_option maxRecDepth 16000 in
set_option maxHeartbeats 8000000 in
lemma s683_bad : bad 7 s683 := by
  exact ns 7 s683 (by decide) (by decide +kernel)

def s684 : List W := [w1,w28,w33,w38,w49,w59,w70,w89]

set_option maxRecDepth 16000 in
set_option maxHeartbeats 8000000 in
lemma s684_bad : bad 7 s684 := by
  exact ns 7 s684 (by decide) (by decide +kernel)

def s685 : List W := [w1,w28,w33,w49,w59,w70,w91]

set_option maxRecDepth 16000 in
set_option maxHeartbeats 8000000 in
lemma s685_bad : bad 7 s685 := by
  exact ns 7 s685 (by decide) (by decide +kernel)

def s686 : List W := [w1,w28,w33,w38,w49,w59,w70,w91]

set_option maxRecDepth 16000 in
set_option maxHeartbeats 8000000 in
lemma s686_bad : bad 7 s686 := by
  exact ns 7 s686 (by decide) (by decide +kernel)

def s687 : List W := [w1,w28,w33,w49,w59,w70,w81,w91]

set_option maxRecDepth 16000 in
set_option maxHeartbeats 8000000 in
lemma s687_bad : bad 7 s687 := by
  exact ns 7 s687 (by decide) (by decide +kernel)

def s688 : List W := [w1,w28,w33,w38,w49,w68,w70,w81]

set_option maxRecDepth 16000 in
set_option maxHeartbeats 8000000 in
lemma s688_bad : bad 7 s688 := by
  exact ns 7 s688 (by decide) (by decide +kernel)

def s689 : List W := [w1,w28,w33,w38,w49,w59,w79,w81]

set_option maxRecDepth 16000 in
set_option maxHeartbeats 8000000 in
lemma s689_bad : bad 7 s689 := by
  exact ns 7 s689 (by decide) (by decide +kernel)

def s690 : List W := [w1,w28,w33,w38,w49,w59,w81,w104]

set_option maxRecDepth 16000 in
set_option maxHeartbeats 8000000 in
lemma s690_bad : bad 7 s690 := by
  exact ns 7 s690 (by decide) (by decide +kernel)

def s691 : List W := [w1,w28,w33,w38,w49,w59,w70,w81]

set_option maxRecDepth 16000 in
set_option maxHeartbeats 8000000 in
lemma s691_bad : bad 8 s691 := by
  apply np 7 s691 [s247,s672,s673,s620,s674,s675,s676,s677,s678,s679,s680,s681,s682,s683,s684,s685,s686,s687,s688,s689,s690] (by decide) (by decide)
  · decide +kernel
  · simp only [List.forall_mem_cons]
    exact ⟨s247_bad,s672_bad,s673_bad,s620_bad,s674_bad,s675_bad,s676_bad,s677_bad,s678_bad,s679_bad,s680_bad,s681_bad,s682_bad,s683_bad,s684_bad,s685_bad,s686_bad,s687_bad,s688_bad,s689_bad,s690_bad,by simp⟩

def s692 : List W := [w1,w15,w28,w33,w38,w49,w59,w70,w81]

set_option maxRecDepth 16000 in
set_option maxHeartbeats 8000000 in
lemma s692_bad : bad 8 s692 := by
  exact ns 8 s692 (by decide) (by decide +kernel)

def s693 : List W := [w1,w28,w33,w38,w57,w59,w70,w81]

set_option maxRecDepth 16000 in
set_option maxHeartbeats 8000000 in
lemma s693_bad : bad 7 s693 := by
  exact ns 7 s693 (by decide) (by decide +kernel)

def s694 : List W := [w1,w28,w33,w38,w49,w66,w70,w81]

set_option maxRecDepth 16000 in
set_option maxHeartbeats 8000000 in
lemma s694_bad : bad 7 s694 := by
  exact ns 7 s694 (by decide) (by decide +kernel)

def s695 : List W := [w1,w28,w33,w38,w49,w59,w77,w81]

set_option maxRecDepth 16000 in
set_option maxHeartbeats 8000000 in
lemma s695_bad : bad 7 s695 := by
  exact ns 7 s695 (by decide) (by decide +kernel)

def s696 : List W := [w1,w21,w33,w38,w58,w59,w70,w81]

set_option maxRecDepth 16000 in
set_option maxHeartbeats 8000000 in
lemma s696_bad : bad 7 s696 := by
  exact ns 7 s696 (by decide) (by decide +kernel)

def s697 : List W := [w1,w21,w33,w38,w49,w67,w70,w81]

set_option maxRecDepth 16000 in
set_option maxHeartbeats 8000000 in
lemma s697_bad : bad 7 s697 := by
  exact ns 7 s697 (by decide) (by decide +kernel)

def s698 : List W := [w1,w21,w28,w47,w49,w59,w70,w81]

set_option maxRecDepth 16000 in
set_option maxHeartbeats 8000000 in
lemma s698_bad : bad 7 s698 := by
  exact ns 7 s698 (by decide) (by decide +kernel)

def s699 : List W := [w1,w21,w28,w33,w49,w59,w70,w91]

set_option maxRecDepth 16000 in
set_option maxHeartbeats 8000000 in
lemma s699_bad : bad 7 s699 := by
  exact ns 7 s699 (by decide) (by decide +kernel)

def s700 : List W := [w1,w21,w28,w33,w38,w49,w59,w104]

set_option maxRecDepth 16000 in
set_option maxHeartbeats 8000000 in
lemma s700_bad : bad 7 s700 := by
  exact ns 7 s700 (by decide) (by decide +kernel)

def s701 : List W := [w1,w21,w28,w33,w38,w49,w59,w70,w81]

set_option maxRecDepth 16000 in
set_option maxHeartbeats 8000000 in
lemma s701_bad : bad 8 s701 := by
  apply np 7 s701 [s249,s693,s694,s695,s679,s696,s697,s698,s699,s700] (by decide) (by decide)
  · decide +kernel
  · simp only [List.forall_mem_cons]
    exact ⟨s249_bad,s693_bad,s694_bad,s695_bad,s679_bad,s696_bad,s697_bad,s698_bad,s699_bad,s700_bad,by simp⟩

def s702 : List W := [w1,w9,w15,w21,w33,w49,w59,w70,w81]

set_option maxRecDepth 16000 in
set_option maxHeartbeats 8000000 in
lemma s702_bad : bad 8 s702 := by
  exact ns 8 s702 (by decide) (by decide +kernel)

def s703 : List W := [w1,w21,w33,w39,w53,w59,w70,w81]

set_option maxRecDepth 16000 in
set_option maxHeartbeats 8000000 in
lemma s703_bad : bad 7 s703 := by
  exact ns 7 s703 (by decide) (by decide +kernel)

def s704 : List W := [w21,w33,w38,w39,w53,w59,w70,w81]

set_option maxRecDepth 16000 in
set_option maxHeartbeats 8000000 in
lemma s704_bad : bad 7 s704 := by
  exact ns 7 s704 (by decide) (by decide +kernel)

def s705 : List W := [w1,w21,w33,w38,w53,w59,w70,w83]

set_option maxRecDepth 16000 in
set_option maxHeartbeats 8000000 in
lemma s705_bad : bad 7 s705 := by
  exact ns 7 s705 (by decide) (by decide +kernel)

def s706 : List W := [w1,w21,w33,w38,w53,w66,w70,w81]

set_option maxRecDepth 16000 in
set_option maxHeartbeats 8000000 in
lemma s706_bad : bad 7 s706 := by
  exact ns 7 s706 (by decide) (by decide +kernel)

def s707 : List W := [w1,w21,w33,w38,w53,w59,w77,w81]

set_option maxRecDepth 16000 in
set_option maxHeartbeats 8000000 in
lemma s707_bad : bad 7 s707 := by
  exact ns 7 s707 (by decide) (by decide +kernel)

def s708 : List W := [w1,w18,w21,w33,w38,w53,w59,w70]

set_option maxRecDepth 16000 in
set_option maxHeartbeats 8000000 in
lemma s708_bad : bad 7 s708 := by
  exact ns 7 s708 (by decide) (by decide +kernel)

def s709 : List W := [w1,w21,w47,w53,w59,w70,w81]

set_option maxRecDepth 16000 in
set_option maxHeartbeats 8000000 in
lemma s709_bad : bad 7 s709 := by
  exact ns 7 s709 (by decide) (by decide +kernel)

def s710 : List W := [w1,w21,w33,w47,w53,w59,w70,w81]

set_option maxRecDepth 16000 in
set_option maxHeartbeats 8000000 in
lemma s710_bad : bad 7 s710 := by
  exact ns 7 s710 (by decide) (by decide +kernel)

def s711 : List W := [w1,w21,w38,w47,w53,w59,w70,w81]

set_option maxRecDepth 16000 in
set_option maxHeartbeats 8000000 in
lemma s711_bad : bad 7 s711 := by
  exact ns 7 s711 (by decide) (by decide +kernel)

def s712 : List W := [w1,w2,w21,w33,w38,w53,w70,w81]

set_option maxRecDepth 16000 in
set_option maxHeartbeats 8000000 in
lemma s712_bad : bad 7 s712 := by
  exact ns 7 s712 (by decide) (by decide +kernel)

def s713 : List W := [w1,w21,w33,w38,w53,w59,w70,w89]

set_option maxRecDepth 16000 in
set_option maxHeartbeats 8000000 in
lemma s713_bad : bad 7 s713 := by
  exact ns 7 s713 (by decide) (by decide +kernel)

def s714 : List W := [w1,w9,w21,w33,w53,w59,w70,w81]

set_option maxRecDepth 16000 in
set_option maxHeartbeats 8000000 in
lemma s714_bad : bad 7 s714 := by
  exact ns 7 s714 (by decide) (by decide +kernel)

def s715 : List W := [w1,w21,w33,w38,w53,w59,w70,w91]

set_option maxRecDepth 16000 in
set_option maxHeartbeats 8000000 in
lemma s715_bad : bad 7 s715 := by
  exact ns 7 s715 (by decide) (by decide +kernel)

def s716 : List W := [w1,w21,w33,w38,w53,w69,w70,w81]

set_option maxRecDepth 16000 in
set_option maxHeartbeats 8000000 in
lemma s716_bad : bad 7 s716 := by
  exact ns 7 s716 (by decide) (by decide +kernel)

def s717 : List W := [w1,w21,w33,w38,w53,w59,w80,w81]

set_option maxRecDepth 16000 in
set_option maxHeartbeats 8000000 in
lemma s717_bad : bad 7 s717 := by
  exact ns 7 s717 (by decide) (by decide +kernel)

def s718 : List W := [w1,w21,w33,w38,w53,w59,w70,w101]

set_option maxRecDepth 16000 in
set_option maxHeartbeats 8000000 in
lemma s718_bad : bad 7 s718 := by
  exact ns 7 s718 (by decide) (by decide +kernel)

def s719 : List W := [w1,w21,w33,w38,w53,w59,w104]

set_option maxRecDepth 16000 in
set_option maxHeartbeats 8000000 in
lemma s719_bad : bad 7 s719 := by
  exact ns 7 s719 (by decide) (by decide +kernel)

def s720 : List W := [w1,w21,w33,w38,w53,w59,w70,w104]

set_option maxRecDepth 16000 in
set_option maxHeartbeats 8000000 in
lemma s720_bad : bad 7 s720 := by
  exact ns 7 s720 (by decide) (by decide +kernel)

def s721 : List W := [w1,w21,w33,w38,w53,w59,w81,w104]

set_option maxRecDepth 16000 in
set_option maxHeartbeats 8000000 in
lemma s721_bad : bad 7 s721 := by
  exact ns 7 s721 (by decide) (by decide +kernel)

def s722 : List W := [w1,w21,w33,w38,w53,w59,w70,w81]

set_option maxRecDepth 16000 in
set_option maxHeartbeats 8000000 in
lemma s722_bad : bad 8 s722 := by
  apply np 7 s722 [s250,s703,s704,s621,s705,s696,s706,s707,s708,s709,s710,s711,s712,s713,s714,s715,s716,s717,s718,s719,s720,s721] (by decide) (by decide)
  · decide +kernel
  · simp only [List.forall_mem_cons]
    exact ⟨s250_bad,s703_bad,s704_bad,s621_bad,s705_bad,s696_bad,s706_bad,s707_bad,s708_bad,s709_bad,s710_bad,s711_bad,s712_bad,s713_bad,s714_bad,s715_bad,s716_bad,s717_bad,s718_bad,s719_bad,s720_bad,s721_bad,by simp⟩

def s723 : List W := [w1,w15,w21,w33,w38,w53,w59,w70,w81]

set_option maxRecDepth 16000 in
set_option maxHeartbeats 8000000 in
lemma s723_bad : bad 8 s723 := by
  exact ns 8 s723 (by decide) (by decide +kernel)

def s724 : List W := [w1,w21,w33,w38,w49,w53,w59,w70,w81]

set_option maxRecDepth 16000 in
set_option maxHeartbeats 8000000 in
lemma s724_bad : bad 8 s724 := by
  exact ns 8 s724 (by decide) (by decide +kernel)

def s725 : List W := [w21,w33,w38,w39,w49,w63,w70,w81]

set_option maxRecDepth 16000 in
set_option maxHeartbeats 8000000 in
lemma s725_bad : bad 7 s725 := by
  exact ns 7 s725 (by decide) (by decide +kernel)

def s726 : List W := [w1,w21,w33,w38,w49,w63,w70,w83]

set_option maxRecDepth 16000 in
set_option maxHeartbeats 8000000 in
lemma s726_bad : bad 7 s726 := by
  exact ns 7 s726 (by decide) (by decide +kernel)

def s727 : List W := [w1,w21,w33,w38,w57,w63,w70,w81]

set_option maxRecDepth 16000 in
set_option maxHeartbeats 8000000 in
lemma s727_bad : bad 7 s727 := by
  exact ns 7 s727 (by decide) (by decide +kernel)

def s728 : List W := [w1,w21,w33,w38,w49,w63,w77,w81]

set_option maxRecDepth 16000 in
set_option maxHeartbeats 8000000 in
lemma s728_bad : bad 7 s728 := by
  exact ns 7 s728 (by decide) (by decide +kernel)

def s729 : List W := [w1,w18,w21,w33,w38,w49,w63,w70]

set_option maxRecDepth 16000 in
set_option maxHeartbeats 8000000 in
lemma s729_bad : bad 7 s729 := by
  exact ns 7 s729 (by decide) (by decide +kernel)

def s730 : List W := [w1,w21,w47,w49,w63,w70,w81]

set_option maxRecDepth 16000 in
set_option maxHeartbeats 8000000 in
lemma s730_bad : bad 7 s730 := by
  exact ns 7 s730 (by decide) (by decide +kernel)

def s731 : List W := [w1,w21,w33,w47,w49,w63,w70,w81]

set_option maxRecDepth 16000 in
set_option maxHeartbeats 8000000 in
lemma s731_bad : bad 7 s731 := by
  exact ns 7 s731 (by decide) (by decide +kernel)

def s732 : List W := [w1,w21,w38,w47,w49,w63,w70,w81]

set_option maxRecDepth 16000 in
set_option maxHeartbeats 8000000 in
lemma s732_bad : bad 7 s732 := by
  exact ns 7 s732 (by decide) (by decide +kernel)

def s733 : List W := [w1,w21,w33,w38,w49,w63,w70,w89]

set_option maxRecDepth 16000 in
set_option maxHeartbeats 8000000 in
lemma s733_bad : bad 7 s733 := by
  exact ns 7 s733 (by decide) (by decide +kernel)

def s734 : List W := [w1,w9,w21,w33,w49,w63,w70,w81]

set_option maxRecDepth 16000 in
set_option maxHeartbeats 8000000 in
lemma s734_bad : bad 7 s734 := by
  exact ns 7 s734 (by decide) (by decide +kernel)

def s735 : List W := [w1,w21,w33,w38,w49,w63,w70,w91]

set_option maxRecDepth 16000 in
set_option maxHeartbeats 8000000 in
lemma s735_bad : bad 7 s735 := by
  exact ns 7 s735 (by decide) (by decide +kernel)

def s736 : List W := [w1,w21,w33,w38,w49,w69,w70,w81]

set_option maxRecDepth 16000 in
set_option maxHeartbeats 8000000 in
lemma s736_bad : bad 7 s736 := by
  exact ns 7 s736 (by decide) (by decide +kernel)

def s737 : List W := [w1,w21,w33,w38,w49,w63,w79,w81]

set_option maxRecDepth 16000 in
set_option maxHeartbeats 8000000 in
lemma s737_bad : bad 7 s737 := by
  exact ns 7 s737 (by decide) (by decide +kernel)

def s738 : List W := [w1,w21,w33,w38,w49,w63,w70,w98]

set_option maxRecDepth 16000 in
set_option maxHeartbeats 8000000 in
lemma s738_bad : bad 7 s738 := by
  exact ns 7 s738 (by decide) (by decide +kernel)

def s739 : List W := [w1,w21,w33,w38,w49,w63,w104]

set_option maxRecDepth 16000 in
set_option maxHeartbeats 8000000 in
lemma s739_bad : bad 7 s739 := by
  exact ns 7 s739 (by decide) (by decide +kernel)

def s740 : List W := [w1,w21,w33,w38,w49,w63,w70,w104]

set_option maxRecDepth 16000 in
set_option maxHeartbeats 8000000 in
lemma s740_bad : bad 7 s740 := by
  exact ns 7 s740 (by decide) (by decide +kernel)

def s741 : List W := [w1,w21,w33,w38,w49,w63,w81,w104]

set_option maxRecDepth 16000 in
set_option maxHeartbeats 8000000 in
lemma s741_bad : bad 7 s741 := by
  exact ns 7 s741 (by decide) (by decide +kernel)

def s742 : List W := [w1,w21,w33,w38,w49,w63,w70,w81]

set_option maxRecDepth 16000 in
set_option maxHeartbeats 8000000 in
lemma s742_bad : bad 8 s742 := by
  apply np 7 s742 [s725,s622,s726,s727,s697,s728,s729,s730,s731,s732,s733,s734,s735,s736,s737,s738,s739,s740,s741] (by decide) (by decide)
  · decide +kernel
  · simp only [List.forall_mem_cons]
    exact ⟨s725_bad,s622_bad,s726_bad,s727_bad,s697_bad,s728_bad,s729_bad,s730_bad,s731_bad,s732_bad,s733_bad,s734_bad,s735_bad,s736_bad,s737_bad,s738_bad,s739_bad,s740_bad,s741_bad,by simp⟩

def s743 : List W := [w1,w15,w21,w33,w38,w49,w63,w70,w81]

set_option maxRecDepth 16000 in
set_option maxHeartbeats 8000000 in
lemma s743_bad : bad 8 s743 := by
  exact ns 8 s743 (by decide) (by decide +kernel)

def s744 : List W := [w1,w21,w33,w38,w49,w59,w63,w70,w81]

set_option maxRecDepth 16000 in
set_option maxHeartbeats 8000000 in
lemma s744_bad : bad 8 s744 := by
  exact ns 8 s744 (by decide) (by decide +kernel)

def s745 : List W := [w1,w15,w21,w33,w38,w49,w59,w74,w81]

set_option maxRecDepth 16000 in
set_option maxHeartbeats 8000000 in
lemma s745_bad : bad 8 s745 := by
  exact ns 8 s745 (by decide) (by decide +kernel)

def s746 : List W := [w1,w15,w33,w38,w57,w66,w70,w81]

set_option maxRecDepth 16000 in
set_option maxHeartbeats 8000000 in
lemma s746_bad : bad 7 s746 := by
  exact ns 7 s746 (by decide) (by decide +kernel)

def s747 : List W := [w1,w15,w33,w38,w57,w59,w77,w81]

set_option maxRecDepth 16000 in
set_option maxHeartbeats 8000000 in
lemma s747_bad : bad 7 s747 := by
  exact ns 7 s747 (by decide) (by decide +kernel)

def s748 : List W := [w1,w15,w18,w33,w38,w57,w59,w70]

set_option maxRecDepth 16000 in
set_option maxHeartbeats 8000000 in
lemma s748_bad : bad 7 s748 := by
  exact ns 7 s748 (by decide) (by decide +kernel)

def s749 : List W := [w1,w15,w21,w47,w57,w59,w70,w81]

set_option maxRecDepth 16000 in
set_option maxHeartbeats 8000000 in
lemma s749_bad : bad 7 s749 := by
  exact ns 7 s749 (by decide) (by decide +kernel)

def s750 : List W := [w1,w15,w21,w33,w57,w59,w70,w91]

set_option maxRecDepth 16000 in
set_option maxHeartbeats 8000000 in
lemma s750_bad : bad 7 s750 := by
  exact ns 7 s750 (by decide) (by decide +kernel)

def s751 : List W := [w1,w15,w21,w33,w38,w57,w59,w104]

set_option maxRecDepth 16000 in
set_option maxHeartbeats 8000000 in
lemma s751_bad : bad 7 s751 := by
  exact ns 7 s751 (by decide) (by decide +kernel)

def s752 : List W := [w1,w15,w21,w33,w38,w57,w59,w70,w81]

set_option maxRecDepth 16000 in
set_option maxHeartbeats 8000000 in
lemma s752_bad : bad 8 s752 := by
  apply np 7 s752 [s255,s693,s696,s727,s746,s747,s748,s749,s750,s751] (by decide) (by decide)
  · decide +kernel
  · simp only [List.forall_mem_cons]
    exact ⟨s255_bad,s693_bad,s696_bad,s727_bad,s746_bad,s747_bad,s748_bad,s749_bad,s750_bad,s751_bad,by simp⟩

def s753 : List W := [w1,w15,w33,w38,w49,w66,w77,w81]

set_option maxRecDepth 16000 in
set_option maxHeartbeats 8000000 in
lemma s753_bad : bad 7 s753 := by
  exact ns 7 s753 (by decide) (by decide +kernel)

def s754 : List W := [w1,w15,w21,w47,w49,w66,w70,w81]

set_option maxRecDepth 16000 in
set_option maxHeartbeats 8000000 in
lemma s754_bad : bad 7 s754 := by
  exact ns 7 s754 (by decide) (by decide +kernel)

def s755 : List W := [w1,w15,w21,w33,w49,w66,w70,w91]

set_option maxRecDepth 16000 in
set_option maxHeartbeats 8000000 in
lemma s755_bad : bad 7 s755 := by
  exact ns 7 s755 (by decide) (by decide +kernel)

def s756 : List W := [w1,w15,w21,w33,w38,w49,w66,w104]

set_option maxRecDepth 16000 in
set_option maxHeartbeats 8000000 in
lemma s756_bad : bad 7 s756 := by
  exact ns 7 s756 (by decide) (by decide +kernel)

def s757 : List W := [w1,w15,w21,w33,w38,w49,w66,w70,w81]

set_option maxRecDepth 16000 in
set_option maxHeartbeats 8000000 in
lemma s757_bad : bad 8 s757 := by
  apply np 7 s757 [s256,s694,s706,s697,s746,s753,s754,s755,s756] (by decide) (by decide)
  · decide +kernel
  · simp only [List.forall_mem_cons]
    exact ⟨s256_bad,s694_bad,s706_bad,s697_bad,s746_bad,s753_bad,s754_bad,s755_bad,s756_bad,by simp⟩

def s758 : List W := [w1,w15,w21,w33,w38,w49,w59,w77,w81]

set_option maxRecDepth 16000 in
set_option maxHeartbeats 8000000 in
lemma s758_bad : bad 8 s758 := by
  exact ns 8 s758 (by decide) (by decide +kernel)

def s759 : List W := [w15,w19,w21,w33,w38,w49,w59,w70]

set_option maxRecDepth 16000 in
set_option maxHeartbeats 8000000 in
lemma s759_bad : bad 7 s759 := by
  exact ns 7 s759 (by decide) (by decide +kernel)

def s760 : List W := [w1,w15,w21,w37,w38,w49,w59,w70]

set_option maxRecDepth 16000 in
set_option maxHeartbeats 8000000 in
lemma s760_bad : bad 7 s760 := by
  exact ns 7 s760 (by decide) (by decide +kernel)

def s761 : List W := [w1,w15,w21,w33,w42,w49,w59,w70]

set_option maxRecDepth 16000 in
set_option maxHeartbeats 8000000 in
lemma s761_bad : bad 7 s761 := by
  exact ns 7 s761 (by decide) (by decide +kernel)

def s762 : List W := [w1,w15,w21,w33,w38,w56,w59,w70]

set_option maxRecDepth 16000 in
set_option maxHeartbeats 8000000 in
lemma s762_bad : bad 7 s762 := by
  exact ns 7 s762 (by decide) (by decide +kernel)

def s763 : List W := [w1,w15,w21,w33,w38,w49,w64,w70]

set_option maxRecDepth 16000 in
set_option maxHeartbeats 8000000 in
lemma s763_bad : bad 7 s763 := by
  exact ns 7 s763 (by decide) (by decide +kernel)

def s764 : List W := [w1,w15,w21,w33,w38,w49,w59,w75]

set_option maxRecDepth 16000 in
set_option maxHeartbeats 8000000 in
lemma s764_bad : bad 7 s764 := by
  exact ns 7 s764 (by decide) (by decide +kernel)

def s765 : List W := [w1,w15,w18,w21,w47,w49,w59,w70]

set_option maxRecDepth 16000 in
set_option maxHeartbeats 8000000 in
lemma s765_bad : bad 7 s765 := by
  exact ns 7 s765 (by decide) (by decide +kernel)

def s766 : List W := [w1,w15,w18,w21,w33,w38,w49,w59,w70]

set_option maxRecDepth 16000 in
set_option maxHeartbeats 8000000 in
lemma s766_bad : bad 8 s766 := by
  apply np 7 s766 [s759,s258,s679,s708,s729,s760,s761,s762,s763,s764,s748,s765] (by decide) (by decide)
  · decide +kernel
  · simp only [List.forall_mem_cons]
    exact ⟨s759_bad,s258_bad,s679_bad,s708_bad,s729_bad,s760_bad,s761_bad,s762_bad,s763_bad,s764_bad,s748_bad,s765_bad,by simp⟩

def s767 : List W := [w15,w21,w47,w49,w59,w60,w70,w81]

set_option maxRecDepth 16000 in
set_option maxHeartbeats 8000000 in
lemma s767_bad : bad 7 s767 := by
  exact ns 7 s767 (by decide) (by decide +kernel)

def s768 : List W := [w1,w15,w21,w47,w49,w59,w70,w83]

set_option maxRecDepth 16000 in
set_option maxHeartbeats 8000000 in
lemma s768_bad : bad 7 s768 := by
  exact ns 7 s768 (by decide) (by decide +kernel)

def s769 : List W := [w1,w15,w28,w47,w49,w59,w70,w81]

set_option maxRecDepth 16000 in
set_option maxHeartbeats 8000000 in
lemma s769_bad : bad 7 s769 := by
  exact ns 7 s769 (by decide) (by decide +kernel)

def s770 : List W := [w1,w12,w21,w47,w49,w59,w70,w81]

set_option maxRecDepth 16000 in
set_option maxHeartbeats 8000000 in
lemma s770_bad : bad 7 s770 := by
  exact ns 7 s770 (by decide) (by decide +kernel)

def s771 : List W := [w1,w15,w21,w47,w53,w59,w70,w81]

set_option maxRecDepth 16000 in
set_option maxHeartbeats 8000000 in
lemma s771_bad : bad 7 s771 := by
  exact ns 7 s771 (by decide) (by decide +kernel)

def s772 : List W := [w1,w21,w47,w49,w53,w59,w70,w81]

set_option maxRecDepth 16000 in
set_option maxHeartbeats 8000000 in
lemma s772_bad : bad 7 s772 := by
  exact ns 7 s772 (by decide) (by decide +kernel)

def s773 : List W := [w1,w15,w21,w47,w49,w63,w70,w81]

set_option maxRecDepth 16000 in
set_option maxHeartbeats 8000000 in
lemma s773_bad : bad 7 s773 := by
  exact ns 7 s773 (by decide) (by decide +kernel)

def s774 : List W := [w1,w21,w47,w49,w59,w63,w70,w81]

set_option maxRecDepth 16000 in
set_option maxHeartbeats 8000000 in
lemma s774_bad : bad 7 s774 := by
  exact ns 7 s774 (by decide) (by decide +kernel)

def s775 : List W := [w1,w15,w21,w47,w49,w59,w74,w81]

set_option maxRecDepth 16000 in
set_option maxHeartbeats 8000000 in
lemma s775_bad : bad 7 s775 := by
  exact ns 7 s775 (by decide) (by decide +kernel)

def s776 : List W := [w1,w15,w21,w47,w49,w59,w77,w81]

set_option maxRecDepth 16000 in
set_option maxHeartbeats 8000000 in
lemma s776_bad : bad 7 s776 := by
  exact ns 7 s776 (by decide) (by decide +kernel)

def s777 : List W := [w1,w2,w15,w21,w47,w49,w70,w81]

set_option maxRecDepth 16000 in
set_option maxHeartbeats 8000000 in
lemma s777_bad : bad 7 s777 := by
  exact ns 7 s777 (by decide) (by decide +kernel)

def s778 : List W := [w1,w15,w21,w47,w49,w59,w70,w97]

set_option maxRecDepth 16000 in
set_option maxHeartbeats 8000000 in
lemma s778_bad : bad 7 s778 := by
  exact ns 7 s778 (by decide) (by decide +kernel)

def s779 : List W := [w1,w15,w21,w47,w49,w68,w70,w81]

set_option maxRecDepth 16000 in
set_option maxHeartbeats 8000000 in
lemma s779_bad : bad 7 s779 := by
  exact ns 7 s779 (by decide) (by decide +kernel)

def s780 : List W := [w1,w15,w21,w47,w49,w59,w79,w81]

set_option maxRecDepth 16000 in
set_option maxHeartbeats 8000000 in
lemma s780_bad : bad 7 s780 := by
  exact ns 7 s780 (by decide) (by decide +kernel)

def s781 : List W := [w1,w15,w21,w47,w49,w59,w70,w98]

set_option maxRecDepth 16000 in
set_option maxHeartbeats 8000000 in
lemma s781_bad : bad 7 s781 := by
  exact ns 7 s781 (by decide) (by decide +kernel)

def s782 : List W := [w1,w15,w21,w47,w49,w59,w70,w101]

set_option maxRecDepth 16000 in
set_option maxHeartbeats 8000000 in
lemma s782_bad : bad 7 s782 := by
  exact ns 7 s782 (by decide) (by decide +kernel)

def s783 : List W := [w1,w15,w21,w47,w49,w59,w104]

set_option maxRecDepth 16000 in
set_option maxHeartbeats 8000000 in
lemma s783_bad : bad 7 s783 := by
  exact ns 7 s783 (by decide) (by decide +kernel)

def s784 : List W := [w1,w15,w21,w47,w49,w59,w70,w104]

set_option maxRecDepth 16000 in
set_option maxHeartbeats 8000000 in
lemma s784_bad : bad 7 s784 := by
  exact ns 7 s784 (by decide) (by decide +kernel)

def s785 : List W := [w1,w15,w21,w47,w49,w59,w81,w104]

set_option maxRecDepth 16000 in
set_option maxHeartbeats 8000000 in
lemma s785_bad : bad 7 s785 := by
  exact ns 7 s785 (by decide) (by decide +kernel)

def s786 : List W := [w1,w15,w21,w47,w49,w59,w70,w81]

set_option maxRecDepth 16000 in
set_option maxHeartbeats 8000000 in
lemma s786_bad : bad 8 s786 := by
  apply np 7 s786 [s767,s623,s768,s680,s769,s698,s770,s709,s771,s772,s730,s773,s774,s775,s749,s754,s776,s765,s777,s778,s779,s780,s781,s782,s783,s784,s785] (by decide) (by decide)
  · decide +kernel
  · simp only [List.forall_mem_cons]
    exact ⟨s767_bad,s623_bad,s768_bad,s680_bad,s769_bad,s698_bad,s770_bad,s709_bad,s771_bad,s772_bad,s730_bad,s773_bad,s774_bad,s775_bad,s749_bad,s754_bad,s776_bad,s765_bad,s777_bad,s778_bad,s779_bad,s780_bad,s781_bad,s782_bad,s783_bad,s784_bad,s785_bad,by simp⟩

def s787 : List W := [w1,w15,w21,w33,w47,w49,w59,w70,w81]

set_option maxRecDepth 16000 in
set_option maxHeartbeats 8000000 in
lemma s787_bad : bad 8 s787 := by
  exact ns 8 s787 (by decide) (by decide +kernel)

def s788 : List W := [w1,w15,w21,w38,w47,w49,w59,w70,w81]

set_option maxRecDepth 16000 in
set_option maxHeartbeats 8000000 in
lemma s788_bad : bad 8 s788 := by
  exact ns 8 s788 (by decide) (by decide +kernel)

def s789 : List W := [w1,w17,w21,w33,w38,w49,w70,w81]

set_option maxRecDepth 16000 in
set_option maxHeartbeats 8000000 in
lemma s789_bad : bad 7 s789 := by
  exact ns 7 s789 (by decide) (by decide +kernel)

def s790 : List W := [w1,w15,w23,w33,w38,w49,w70,w81]

set_option maxRecDepth 16000 in
set_option maxHeartbeats 8000000 in
lemma s790_bad : bad 7 s790 := by
  exact ns 7 s790 (by decide) (by decide +kernel)

def s791 : List W := [w1,w15,w21,w33,w38,w51,w70,w81]

set_option maxRecDepth 16000 in
set_option maxHeartbeats 8000000 in
lemma s791_bad : bad 7 s791 := by
  exact ns 7 s791 (by decide) (by decide +kernel)

def s792 : List W := [w1,w2,w15,w21,w33,w49,w70,w91]

set_option maxRecDepth 16000 in
set_option maxHeartbeats 8000000 in
lemma s792_bad : bad 7 s792 := by
  exact ns 7 s792 (by decide) (by decide +kernel)

def s793 : List W := [w1,w2,w15,w21,w33,w38,w49,w104]

set_option maxRecDepth 16000 in
set_option maxHeartbeats 8000000 in
lemma s793_bad : bad 7 s793 := by
  exact ns 7 s793 (by decide) (by decide +kernel)

def s794 : List W := [w1,w2,w15,w21,w33,w38,w49,w70,w81]

set_option maxRecDepth 16000 in
set_option maxHeartbeats 8000000 in
lemma s794_bad : bad 8 s794 := by
  apply np 7 s794 [s259,s789,s790,s791,s683,s712,s777,s792,s793] (by decide) (by decide)
  · decide +kernel
  · simp only [List.forall_mem_cons]
    exact ⟨s259_bad,s789_bad,s790_bad,s791_bad,s683_bad,s712_bad,s777_bad,s792_bad,s793_bad,by simp⟩

def s795 : List W := [w1,w15,w21,w33,w38,w49,w59,w70,w89]

set_option maxRecDepth 16000 in
set_option maxHeartbeats 8000000 in
lemma s795_bad : bad 8 s795 := by
  exact ns 8 s795 (by decide) (by decide +kernel)

def s796 : List W := [w15,w21,w33,w49,w59,w60,w70,w91]

set_option maxRecDepth 16000 in
set_option maxHeartbeats 8000000 in
lemma s796_bad : bad 7 s796 := by
  exact ns 7 s796 (by decide) (by decide +kernel)

def s797 : List W := [w1,w15,w21,w33,w49,w59,w70,w92]

set_option maxRecDepth 16000 in
set_option maxHeartbeats 8000000 in
lemma s797_bad : bad 7 s797 := by
  exact ns 7 s797 (by decide) (by decide +kernel)

def s798 : List W := [w1,w15,w28,w33,w49,w59,w70,w91]

set_option maxRecDepth 16000 in
set_option maxHeartbeats 8000000 in
lemma s798_bad : bad 7 s798 := by
  exact ns 7 s798 (by decide) (by decide +kernel)

def s799 : List W := [w1,w15,w21,w33,w53,w59,w70,w91]

set_option maxRecDepth 16000 in
set_option maxHeartbeats 8000000 in
lemma s799_bad : bad 7 s799 := by
  exact ns 7 s799 (by decide) (by decide +kernel)

def s800 : List W := [w1,w15,w21,w33,w49,w63,w70,w91]

set_option maxRecDepth 16000 in
set_option maxHeartbeats 8000000 in
lemma s800_bad : bad 7 s800 := by
  exact ns 7 s800 (by decide) (by decide +kernel)

def s801 : List W := [w1,w15,w21,w33,w49,w59,w74,w91]

set_option maxRecDepth 16000 in
set_option maxHeartbeats 8000000 in
lemma s801_bad : bad 7 s801 := by
  exact ns 7 s801 (by decide) (by decide +kernel)

def s802 : List W := [w1,w15,w21,w33,w49,w59,w77,w91]

set_option maxRecDepth 16000 in
set_option maxHeartbeats 8000000 in
lemma s802_bad : bad 7 s802 := by
  exact ns 7 s802 (by decide) (by decide +kernel)

def s803 : List W := [w1,w15,w21,w33,w49,w59,w70,w97]

set_option maxRecDepth 16000 in
set_option maxHeartbeats 8000000 in
lemma s803_bad : bad 7 s803 := by
  exact ns 7 s803 (by decide) (by decide +kernel)

def s804 : List W := [w1,w15,w21,w33,w49,w68,w70,w91]

set_option maxRecDepth 16000 in
set_option maxHeartbeats 8000000 in
lemma s804_bad : bad 7 s804 := by
  exact ns 7 s804 (by decide) (by decide +kernel)

def s805 : List W := [w1,w15,w21,w33,w49,w59,w79,w91]

set_option maxRecDepth 16000 in
set_option maxHeartbeats 8000000 in
lemma s805_bad : bad 7 s805 := by
  exact ns 7 s805 (by decide) (by decide +kernel)

def s806 : List W := [w1,w15,w21,w33,w49,w59,w70,w91]

set_option maxRecDepth 16000 in
set_option maxHeartbeats 8000000 in
lemma s806_bad : bad 8 s806 := by
  apply np 7 s806 [s796,s624,s797,s685,s798,s699,s799,s800,s801,s750,s755,s802,s792,s803,s804,s805] (by decide) (by decide)
  · decide +kernel
  · simp only [List.forall_mem_cons]
    exact ⟨s796_bad,s624_bad,s797_bad,s685_bad,s798_bad,s699_bad,s799_bad,s800_bad,s801_bad,s750_bad,s755_bad,s802_bad,s792_bad,s803_bad,s804_bad,s805_bad,by simp⟩

def s807 : List W := [w1,w15,w21,w33,w38,w49,w59,w70,w91]

set_option maxRecDepth 16000 in
set_option maxHeartbeats 8000000 in
lemma s807_bad : bad 8 s807 := by
  exact ns 8 s807 (by decide) (by decide +kernel)

def s808 : List W := [w1,w15,w21,w33,w49,w59,w70,w81,w91]

set_option maxRecDepth 16000 in
set_option maxHeartbeats 8000000 in
lemma s808_bad : bad 8 s808 := by
  exact ns 8 s808 (by decide) (by decide +kernel)

def s809 : List W := [w1,w21,w33,w38,w53,w68,w70,w81]

set_option maxRecDepth 16000 in
set_option maxHeartbeats 8000000 in
lemma s809_bad : bad 7 s809 := by
  exact ns 7 s809 (by decide) (by decide +kernel)

def s810 : List W := [w1,w15,w21,w33,w38,w68,w79,w81]

set_option maxRecDepth 16000 in
set_option maxHeartbeats 8000000 in
lemma s810_bad : bad 7 s810 := by
  exact ns 7 s810 (by decide) (by decide +kernel)

def s811 : List W := [w1,w15,w21,w33,w38,w68,w70,w98]

set_option maxRecDepth 16000 in
set_option maxHeartbeats 8000000 in
lemma s811_bad : bad 7 s811 := by
  exact ns 7 s811 (by decide) (by decide +kernel)

def s812 : List W := [w1,w15,w21,w33,w38,w49,w68,w104]

set_option maxRecDepth 16000 in
set_option maxHeartbeats 8000000 in
lemma s812_bad : bad 7 s812 := by
  exact ns 7 s812 (by decide) (by decide +kernel)

def s813 : List W := [w1,w15,w21,w33,w38,w49,w68,w70,w81]

set_option maxRecDepth 16000 in
set_option maxHeartbeats 8000000 in
lemma s813_bad : bad 8 s813 := by
  apply np 7 s813 [s263,s688,s809,s736,s779,s804,s810,s811,s812] (by decide) (by decide)
  · decide +kernel
  · simp only [List.forall_mem_cons]
    exact ⟨s263_bad,s688_bad,s809_bad,s736_bad,s779_bad,s804_bad,s810_bad,s811_bad,s812_bad,by simp⟩

def s814 : List W := [w1,w21,w33,w38,w53,w59,w79,w81]

set_option maxRecDepth 16000 in
set_option maxHeartbeats 8000000 in
lemma s814_bad : bad 7 s814 := by
  exact ns 7 s814 (by decide) (by decide +kernel)

def s815 : List W := [w1,w15,w21,w33,w38,w59,w79,w98]

set_option maxRecDepth 16000 in
set_option maxHeartbeats 8000000 in
lemma s815_bad : bad 7 s815 := by
  exact ns 7 s815 (by decide) (by decide +kernel)

def s816 : List W := [w1,w15,w21,w33,w38,w49,w59,w106]

set_option maxRecDepth 16000 in
set_option maxHeartbeats 8000000 in
lemma s816_bad : bad 7 s816 := by
  exact ns 7 s816 (by decide) (by decide +kernel)

def s817 : List W := [w1,w15,w21,w33,w38,w49,w59,w79,w81]

set_option maxRecDepth 16000 in
set_option maxHeartbeats 8000000 in
lemma s817_bad : bad 8 s817 := by
  apply np 7 s817 [s264,s689,s814,s737,s780,s805,s810,s815,s816] (by decide) (by decide)
  · decide +kernel
  · simp only [List.forall_mem_cons]
    exact ⟨s264_bad,s689_bad,s814_bad,s737_bad,s780_bad,s805_bad,s810_bad,s815_bad,s816_bad,by simp⟩

def s818 : List W := [w1,w15,w21,w33,w38,w49,w59,w70,w98]

set_option maxRecDepth 16000 in
set_option maxHeartbeats 8000000 in
lemma s818_bad : bad 8 s818 := by
  exact ns 8 s818 (by decide) (by decide +kernel)

def s819 : List W := [w1,w15,w21,w33,w38,w49,w59,w70,w101]

set_option maxRecDepth 16000 in
set_option maxHeartbeats 8000000 in
lemma s819_bad : bad 8 s819 := by
  exact ns 8 s819 (by decide) (by decide +kernel)

def s820 : List W := [w1,w15,w21,w33,w39,w49,w59,w104]

set_option maxRecDepth 16000 in
set_option maxHeartbeats 8000000 in
lemma s820_bad : bad 7 s820 := by
  exact ns 7 s820 (by decide) (by decide +kernel)

def s821 : List W := [w1,w9,w15,w21,w33,w49,w59,w104]

set_option maxRecDepth 16000 in
set_option maxHeartbeats 8000000 in
lemma s821_bad : bad 7 s821 := by
  exact ns 7 s821 (by decide) (by decide +kernel)

def s822 : List W := [w1,w15,w21,w33,w38,w53,w59,w104]

set_option maxRecDepth 16000 in
set_option maxHeartbeats 8000000 in
lemma s822_bad : bad 7 s822 := by
  exact ns 7 s822 (by decide) (by decide +kernel)

def s823 : List W := [w1,w21,w33,w38,w49,w53,w59,w104]

set_option maxRecDepth 16000 in
set_option maxHeartbeats 8000000 in
lemma s823_bad : bad 7 s823 := by
  exact ns 7 s823 (by decide) (by decide +kernel)

def s824 : List W := [w1,w15,w21,w33,w38,w49,w63,w104]

set_option maxRecDepth 16000 in
set_option maxHeartbeats 8000000 in
lemma s824_bad : bad 7 s824 := by
  exact ns 7 s824 (by decide) (by decide +kernel)

def s825 : List W := [w1,w21,w33,w38,w49,w59,w63,w104]

set_option maxRecDepth 16000 in
set_option maxHeartbeats 8000000 in
lemma s825_bad : bad 7 s825 := by
  exact ns 7 s825 (by decide) (by decide +kernel)

def s826 : List W := [w1,w15,w21,w33,w47,w49,w59,w104]

set_option maxRecDepth 16000 in
set_option maxHeartbeats 8000000 in
lemma s826_bad : bad 7 s826 := by
  exact ns 7 s826 (by decide) (by decide +kernel)

def s827 : List W := [w1,w15,w21,w38,w47,w49,w59,w104]

set_option maxRecDepth 16000 in
set_option maxHeartbeats 8000000 in
lemma s827_bad : bad 7 s827 := by
  exact ns 7 s827 (by decide) (by decide +kernel)

def s828 : List W := [w1,w15,w21,w33,w38,w49,w59,w104]

set_option maxRecDepth 16000 in
set_option maxHeartbeats 8000000 in
lemma s828_bad : bad 8 s828 := by
  apply np 7 s828 [s820,s700,s821,s719,s822,s823,s739,s824,s825,s751,s756,s783,s826,s827,s793,s812,s816] (by decide) (by decide)
  · decide +kernel
  · simp only [List.forall_mem_cons]
    exact ⟨s820_bad,s700_bad,s821_bad,s719_bad,s822_bad,s823_bad,s739_bad,s824_bad,s825_bad,s751_bad,s756_bad,s783_bad,s826_bad,s827_bad,s793_bad,s812_bad,s816_bad,by simp⟩

def s829 : List W := [w1,w15,w21,w33,w38,w49,w59,w70,w104]

set_option maxRecDepth 16000 in
set_option maxHeartbeats 8000000 in
lemma s829_bad : bad 8 s829 := by
  exact ns 8 s829 (by decide) (by decide +kernel)

def s830 : List W := [w1,w15,w21,w33,w38,w49,w59,w81,w104]

set_option maxRecDepth 16000 in
set_option maxHeartbeats 8000000 in
lemma s830_bad : bad 8 s830 := by
  exact ns 8 s830 (by decide) (by decide +kernel)

def s831 : List W := [w1,w15,w21,w33,w38,w49,w59,w70,w81]

set_option maxRecDepth 16000 in
set_option maxHeartbeats 8000000 in
lemma s831_bad : bad 9 s831 := by
  apply np 8 s831 [s268,s415,s425,s576,s625,s3,s691,s692,s701,s702,s722,s723,s724,s742,s743,s744,s745,s752,s757,s758,s766,s786,s787,s788,s794,s795,s806,s807,s808,s813,s817,s818,s819,s828,s829,s830] (by decide) (by decide)
  · decide +kernel
  · simp only [List.forall_mem_cons]
    exact ⟨s268_bad,s415_bad,s425_bad,s576_bad,s625_bad,s3_bad,s691_bad,s692_bad,s701_bad,s702_bad,s722_bad,s723_bad,s724_bad,s742_bad,s743_bad,s744_bad,s745_bad,s752_bad,s757_bad,s758_bad,s766_bad,s786_bad,s787_bad,s788_bad,s794_bad,s795_bad,s806_bad,s807_bad,s808_bad,s813_bad,s817_bad,s818_bad,s819_bad,s828_bad,s829_bad,s830_bad,by simp⟩

def s832 : List W := [w1,w15,w21,w33,w40,w49,w59,w70,w81]

set_option maxRecDepth 16000 in
set_option maxHeartbeats 8000000 in
lemma s832_bad : bad 8 s832 := by
  exact ns 8 s832 (by decide) (by decide +kernel)

def s833 : List W := [w1,w15,w21,w33,w38,w49,w59,w71,w81]

set_option maxRecDepth 16000 in
set_option maxHeartbeats 8000000 in
lemma s833_bad : bad 8 s833 := by
  exact ns 8 s833 (by decide) (by decide +kernel)

def s834 : List W := [w1,w4,w28,w33,w38,w49,w59,w70,w81]

set_option maxRecDepth 16000 in
set_option maxHeartbeats 8000000 in
lemma s834_bad : bad 8 s834 := by
  exact ns 8 s834 (by decide) (by decide +kernel)

def s835 : List W := [w1,w4,w21,w33,w38,w53,w59,w70,w81]

set_option maxRecDepth 16000 in
set_option maxHeartbeats 8000000 in
lemma s835_bad : bad 8 s835 := by
  exact ns 8 s835 (by decide) (by decide +kernel)

def s836 : List W := [w1,w4,w21,w33,w38,w49,w63,w70,w81]

set_option maxRecDepth 16000 in
set_option maxHeartbeats 8000000 in
lemma s836_bad : bad 8 s836 := by
  exact ns 8 s836 (by decide) (by decide +kernel)

def s837 : List W := [w1,w15,w21,w47,w49,w59,w71,w81]

set_option maxRecDepth 16000 in
set_option maxHeartbeats 8000000 in
lemma s837_bad : bad 7 s837 := by
  exact ns 7 s837 (by decide) (by decide +kernel)

def s838 : List W := [w1,w15,w21,w47,w49,w59,w70,w85]

set_option maxRecDepth 16000 in
set_option maxHeartbeats 8000000 in
lemma s838_bad : bad 7 s838 := by
  exact ns 7 s838 (by decide) (by decide +kernel)

def s839 : List W := [w1,w4,w28,w47,w49,w59,w70,w81]

set_option maxRecDepth 16000 in
set_option maxHeartbeats 8000000 in
lemma s839_bad : bad 7 s839 := by
  exact ns 7 s839 (by decide) (by decide +kernel)

def s840 : List W := [w1,w4,w21,w47,w53,w59,w70,w81]

set_option maxRecDepth 16000 in
set_option maxHeartbeats 8000000 in
lemma s840_bad : bad 7 s840 := by
  exact ns 7 s840 (by decide) (by decide +kernel)

def s841 : List W := [w1,w4,w21,w47,w49,w63,w70,w81]

set_option maxRecDepth 16000 in
set_option maxHeartbeats 8000000 in
lemma s841_bad : bad 7 s841 := by
  exact ns 7 s841 (by decide) (by decide +kernel)

def s842 : List W := [w1,w4,w15,w21,w49,w59,w70,w97]

set_option maxRecDepth 16000 in
set_option maxHeartbeats 8000000 in
lemma s842_bad : bad 7 s842 := by
  exact ns 7 s842 (by decide) (by decide +kernel)

def s843 : List W := [w1,w4,w15,w21,w47,w59,w70,w98]

set_option maxRecDepth 16000 in
set_option maxHeartbeats 8000000 in
lemma s843_bad : bad 7 s843 := by
  exact ns 7 s843 (by decide) (by decide +kernel)

def s844 : List W := [w1,w4,w15,w21,w47,w49,w70,w101]

set_option maxRecDepth 16000 in
set_option maxHeartbeats 8000000 in
lemma s844_bad : bad 7 s844 := by
  exact ns 7 s844 (by decide) (by decide +kernel)

def s845 : List W := [w1,w4,w15,w21,w47,w49,w59,w104]

set_option maxRecDepth 16000 in
set_option maxHeartbeats 8000000 in
lemma s845_bad : bad 7 s845 := by
  exact ns 7 s845 (by decide) (by decide +kernel)

def s846 : List W := [w1,w4,w15,w21,w47,w49,w59,w70,w81]

set_option maxRecDepth 16000 in
set_option maxHeartbeats 8000000 in
lemma s846_bad : bad 8 s846 := by
  apply np 7 s846 [s485,s777,s837,s838,s839,s222,s840,s841,s842,s843,s844,s845] (by decide) (by decide)
  · decide +kernel
  · simp only [List.forall_mem_cons]
    exact ⟨s485_bad,s777_bad,s837_bad,s838_bad,s839_bad,s222_bad,s840_bad,s841_bad,s842_bad,s843_bad,s844_bad,s845_bad,by simp⟩

def s847 : List W := [w1,w4,w15,w21,w33,w49,w59,w70,w91]

set_option maxRecDepth 16000 in
set_option maxHeartbeats 8000000 in
lemma s847_bad : bad 8 s847 := by
  exact ns 8 s847 (by decide) (by decide +kernel)

def s848 : List W := [w1,w4,w15,w21,w33,w38,w59,w70,w98]

set_option maxRecDepth 16000 in
set_option maxHeartbeats 8000000 in
lemma s848_bad : bad 8 s848 := by
  exact ns 8 s848 (by decide) (by decide +kernel)

def s849 : List W := [w1,w4,w15,w21,w33,w38,w49,w70,w101]

set_option maxRecDepth 16000 in
set_option maxHeartbeats 8000000 in
lemma s849_bad : bad 8 s849 := by
  exact ns 8 s849 (by decide) (by decide +kernel)

def s850 : List W := [w1,w4,w15,w21,w33,w38,w49,w59,w104]

set_option maxRecDepth 16000 in
set_option maxHeartbeats 8000000 in
lemma s850_bad : bad 8 s850 := by
  exact ns 8 s850 (by decide) (by decide +kernel)

def s851 : List W := [w1,w4,w15,w21,w33,w38,w49,w59,w70,w81]

set_option maxRecDepth 16000 in
set_option maxHeartbeats 8000000 in
lemma s851_bad : bad 9 s851 := by
  apply np 8 s851 [s269,s436,s832,s794,s833,s660,s834,s835,s836,s846,s668,s847,s848,s849,s850] (by decide) (by decide)
  · decide +kernel
  · simp only [List.forall_mem_cons]
    exact ⟨s269_bad,s436_bad,s832_bad,s794_bad,s833_bad,s660_bad,s834_bad,s835_bad,s836_bad,s846_bad,s668_bad,s847_bad,s848_bad,s849_bad,s850_bad,by simp⟩

def s852 : List W := [w1,w28,w31,w33,w38,w49,w59,w70,w81]

set_option maxRecDepth 16000 in
set_option maxHeartbeats 8000000 in
lemma s852_bad : bad 8 s852 := by
  exact ns 8 s852 (by decide) (by decide +kernel)

def s853 : List W := [w1,w21,w31,w33,w38,w53,w59,w70,w81]

set_option maxRecDepth 16000 in
set_option maxHeartbeats 8000000 in
lemma s853_bad : bad 8 s853 := by
  exact ns 8 s853 (by decide) (by decide +kernel)

def s854 : List W := [w1,w21,w31,w33,w38,w49,w63,w70,w81]

set_option maxRecDepth 16000 in
set_option maxHeartbeats 8000000 in
lemma s854_bad : bad 8 s854 := by
  exact ns 8 s854 (by decide) (by decide +kernel)

def s855 : List W := [w1,w21,w31,w33,w38,w49,w59,w74,w81]

set_option maxRecDepth 16000 in
set_option maxHeartbeats 8000000 in
lemma s855_bad : bad 8 s855 := by
  exact ns 8 s855 (by decide) (by decide +kernel)

def s856 : List W := [w1,w15,w21,w33,w45,w49,w59,w70,w81]

set_option maxRecDepth 16000 in
set_option maxHeartbeats 8000000 in
lemma s856_bad : bad 8 s856 := by
  exact ns 8 s856 (by decide) (by decide +kernel)

def s857 : List W := [w1,w15,w21,w33,w38,w49,w59,w70,w87]

set_option maxRecDepth 16000 in
set_option maxHeartbeats 8000000 in
lemma s857_bad : bad 8 s857 := by
  exact ns 8 s857 (by decide) (by decide +kernel)

def s858 : List W := [w1,w15,w21,w31,w47,w49,w59,w70,w81]

set_option maxRecDepth 16000 in
set_option maxHeartbeats 8000000 in
lemma s858_bad : bad 8 s858 := by
  exact ns 8 s858 (by decide) (by decide +kernel)

def s859 : List W := [w1,w15,w21,w31,w33,w49,w59,w70,w91]

set_option maxRecDepth 16000 in
set_option maxHeartbeats 8000000 in
lemma s859_bad : bad 8 s859 := by
  exact ns 8 s859 (by decide) (by decide +kernel)

def s860 : List W := [w1,w15,w21,w31,w33,w38,w49,w59,w104]

set_option maxRecDepth 16000 in
set_option maxHeartbeats 8000000 in
lemma s860_bad : bad 8 s860 := by
  exact ns 8 s860 (by decide) (by decide +kernel)

def s861 : List W := [w1,w15,w21,w31,w33,w38,w49,w59,w70,w81]

set_option maxRecDepth 16000 in
set_option maxHeartbeats 8000000 in
lemma s861_bad : bad 9 s861 := by
  apply np 8 s861 [s235,s270,s852,s853,s854,s855,s856,s857,s858,s859,s860] (by decide) (by decide)
  · decide +kernel
  · simp only [List.forall_mem_cons]
    exact ⟨s235_bad,s270_bad,s852_bad,s853_bad,s854_bad,s855_bad,s856_bad,s857_bad,s858_bad,s859_bad,s860_bad,by simp⟩

def s862 : List W := [w1,w28,w32,w40,w49,w59,w70,w81]

set_option maxRecDepth 16000 in
set_option maxHeartbeats 8000000 in
lemma s862_bad : bad 7 s862 := by
  exact ns 7 s862 (by decide) (by decide +kernel)

def s863 : List W := [w28,w31,w32,w40,w49,w59,w70,w81]

set_option maxRecDepth 16000 in
set_option maxHeartbeats 8000000 in
lemma s863_bad : bad 7 s863 := by
  exact ns 7 s863 (by decide) (by decide +kernel)

def s864 : List W := [w1,w28,w31,w40,w49,w59,w70,w83]

set_option maxRecDepth 16000 in
set_option maxHeartbeats 8000000 in
lemma s864_bad : bad 7 s864 := by
  exact ns 7 s864 (by decide) (by decide +kernel)

def s865 : List W := [w1,w6,w28,w40,w49,w59,w70,w81]

set_option maxRecDepth 16000 in
set_option maxHeartbeats 8000000 in
lemma s865_bad : bad 7 s865 := by
  exact ns 7 s865 (by decide) (by decide +kernel)

def s866 : List W := [w1,w28,w31,w40,w58,w59,w70,w81]

set_option maxRecDepth 16000 in
set_option maxHeartbeats 8000000 in
lemma s866_bad : bad 7 s866 := by
  exact ns 7 s866 (by decide) (by decide +kernel)

def s867 : List W := [w1,w28,w31,w40,w49,w67,w70,w81]

set_option maxRecDepth 16000 in
set_option maxHeartbeats 8000000 in
lemma s867_bad : bad 7 s867 := by
  exact ns 7 s867 (by decide) (by decide +kernel)

def s868 : List W := [w1,w28,w31,w40,w49,w59,w78,w81]

set_option maxRecDepth 16000 in
set_option maxHeartbeats 8000000 in
lemma s868_bad : bad 7 s868 := by
  exact ns 7 s868 (by decide) (by decide +kernel)

def s869 : List W := [w1,w18,w28,w31,w40,w49,w59,w70]

set_option maxRecDepth 16000 in
set_option maxHeartbeats 8000000 in
lemma s869_bad : bad 7 s869 := by
  exact ns 7 s869 (by decide) (by decide +kernel)

def s870 : List W := [w1,w28,w31,w47,w49,w59,w70,w81]

set_option maxRecDepth 16000 in
set_option maxHeartbeats 8000000 in
lemma s870_bad : bad 7 s870 := by
  exact ns 7 s870 (by decide) (by decide +kernel)

def s871 : List W := [w1,w28,w40,w47,w49,w59,w70,w81]

set_option maxRecDepth 16000 in
set_option maxHeartbeats 8000000 in
lemma s871_bad : bad 7 s871 := by
  exact ns 7 s871 (by decide) (by decide +kernel)

def s872 : List W := [w1,w28,w40,w49,w59,w70,w87]

set_option maxRecDepth 16000 in
set_option maxHeartbeats 8000000 in
lemma s872_bad : bad 7 s872 := by
  exact ns 7 s872 (by decide) (by decide +kernel)

def s873 : List W := [w1,w28,w31,w40,w49,w59,w70,w87]

set_option maxRecDepth 16000 in
set_option maxHeartbeats 8000000 in
lemma s873_bad : bad 7 s873 := by
  exact ns 7 s873 (by decide) (by decide +kernel)

def s874 : List W := [w1,w28,w40,w49,w59,w70,w81,w87]

set_option maxRecDepth 16000 in
set_option maxHeartbeats 8000000 in
lemma s874_bad : bad 7 s874 := by
  exact ns 7 s874 (by decide) (by decide +kernel)

def s875 : List W := [w1,w2,w28,w31,w40,w49,w70,w81]

set_option maxRecDepth 16000 in
set_option maxHeartbeats 8000000 in
lemma s875_bad : bad 7 s875 := by
  exact ns 7 s875 (by decide) (by decide +kernel)

def s876 : List W := [w1,w28,w31,w40,w49,w59,w70,w93]

set_option maxRecDepth 16000 in
set_option maxHeartbeats 8000000 in
lemma s876_bad : bad 7 s876 := by
  exact ns 7 s876 (by decide) (by decide +kernel)

def s877 : List W := [w1,w28,w31,w40,w49,w68,w70,w81]

set_option maxRecDepth 16000 in
set_option maxHeartbeats 8000000 in
lemma s877_bad : bad 7 s877 := by
  exact ns 7 s877 (by decide) (by decide +kernel)

def s878 : List W := [w1,w28,w31,w40,w49,w59,w79,w81]

set_option maxRecDepth 16000 in
set_option maxHeartbeats 8000000 in
lemma s878_bad : bad 7 s878 := by
  exact ns 7 s878 (by decide) (by decide +kernel)

def s879 : List W := [w1,w28,w31,w40,w49,w59,w81,w104]

set_option maxRecDepth 16000 in
set_option maxHeartbeats 8000000 in
lemma s879_bad : bad 7 s879 := by
  exact ns 7 s879 (by decide) (by decide +kernel)

def s880 : List W := [w1,w28,w31,w40,w49,w59,w70,w81]

set_option maxRecDepth 16000 in
set_option maxHeartbeats 8000000 in
lemma s880_bad : bad 8 s880 := by
  apply np 7 s880 [s15,s862,s863,s627,s864,s865,s866,s867,s868,s869,s680,s870,s871,s872,s873,s874,s875,s876,s877,s878,s879] (by decide) (by decide)
  · decide +kernel
  · simp only [List.forall_mem_cons]
    exact ⟨s15_bad,s862_bad,s863_bad,s627_bad,s864_bad,s865_bad,s866_bad,s867_bad,s868_bad,s869_bad,s680_bad,s870_bad,s871_bad,s872_bad,s873_bad,s874_bad,s875_bad,s876_bad,s877_bad,s878_bad,s879_bad,by simp⟩

def s881 : List W := [w1,w15,w28,w31,w40,w49,w59,w70,w81]

set_option maxRecDepth 16000 in
set_option maxHeartbeats 8000000 in
lemma s881_bad : bad 8 s881 := by
  exact ns 8 s881 (by decide) (by decide +kernel)

def s882 : List W := [w1,w28,w31,w40,w57,w59,w70,w81]

set_option maxRecDepth 16000 in
set_option maxHeartbeats 8000000 in
lemma s882_bad : bad 7 s882 := by
  exact ns 7 s882 (by decide) (by decide +kernel)

def s883 : List W := [w1,w28,w31,w40,w49,w66,w70,w81]

set_option maxRecDepth 16000 in
set_option maxHeartbeats 8000000 in
lemma s883_bad : bad 7 s883 := by
  exact ns 7 s883 (by decide) (by decide +kernel)

def s884 : List W := [w1,w28,w31,w40,w49,w59,w77,w81]

set_option maxRecDepth 16000 in
set_option maxHeartbeats 8000000 in
lemma s884_bad : bad 7 s884 := by
  exact ns 7 s884 (by decide) (by decide +kernel)

def s885 : List W := [w1,w21,w31,w40,w58,w59,w70,w81]

set_option maxRecDepth 16000 in
set_option maxHeartbeats 8000000 in
lemma s885_bad : bad 7 s885 := by
  exact ns 7 s885 (by decide) (by decide +kernel)

def s886 : List W := [w1,w21,w31,w40,w49,w67,w70,w81]

set_option maxRecDepth 16000 in
set_option maxHeartbeats 8000000 in
lemma s886_bad : bad 7 s886 := by
  exact ns 7 s886 (by decide) (by decide +kernel)

def s887 : List W := [w1,w21,w28,w40,w49,w59,w70,w87]

set_option maxRecDepth 16000 in
set_option maxHeartbeats 8000000 in
lemma s887_bad : bad 7 s887 := by
  exact ns 7 s887 (by decide) (by decide +kernel)

def s888 : List W := [w1,w21,w28,w31,w40,w49,w59,w104]

set_option maxRecDepth 16000 in
set_option maxHeartbeats 8000000 in
lemma s888_bad : bad 7 s888 := by
  exact ns 7 s888 (by decide) (by decide +kernel)

def s889 : List W := [w1,w21,w28,w31,w40,w49,w59,w70,w81]

set_option maxRecDepth 16000 in
set_option maxHeartbeats 8000000 in
lemma s889_bad : bad 8 s889 := by
  apply np 7 s889 [s17,s882,s883,s884,s869,s885,s886,s698,s887,s888] (by decide) (by decide)
  · decide +kernel
  · simp only [List.forall_mem_cons]
    exact ⟨s17_bad,s882_bad,s883_bad,s884_bad,s869_bad,s885_bad,s886_bad,s698_bad,s887_bad,s888_bad,by simp⟩

def s890 : List W := [w1,w6,w15,w21,w40,w49,w59,w70,w81]

set_option maxRecDepth 16000 in
set_option maxHeartbeats 8000000 in
lemma s890_bad : bad 8 s890 := by
  exact ns 8 s890 (by decide) (by decide +kernel)

def s891 : List W := [w1,w21,w32,w40,w53,w59,w70,w81]

set_option maxRecDepth 16000 in
set_option maxHeartbeats 8000000 in
lemma s891_bad : bad 7 s891 := by
  exact ns 7 s891 (by decide) (by decide +kernel)

def s892 : List W := [w21,w31,w32,w40,w53,w59,w70,w81]

set_option maxRecDepth 16000 in
set_option maxHeartbeats 8000000 in
lemma s892_bad : bad 7 s892 := by
  exact ns 7 s892 (by decide) (by decide +kernel)

def s893 : List W := [w1,w21,w31,w40,w53,w59,w70,w83]

set_option maxRecDepth 16000 in
set_option maxHeartbeats 8000000 in
lemma s893_bad : bad 7 s893 := by
  exact ns 7 s893 (by decide) (by decide +kernel)

def s894 : List W := [w1,w21,w31,w40,w53,w66,w70,w81]

set_option maxRecDepth 16000 in
set_option maxHeartbeats 8000000 in
lemma s894_bad : bad 7 s894 := by
  exact ns 7 s894 (by decide) (by decide +kernel)

def s895 : List W := [w1,w21,w31,w40,w53,w59,w77,w81]

set_option maxRecDepth 16000 in
set_option maxHeartbeats 8000000 in
lemma s895_bad : bad 7 s895 := by
  exact ns 7 s895 (by decide) (by decide +kernel)

def s896 : List W := [w1,w18,w21,w31,w40,w53,w59,w70]

set_option maxRecDepth 16000 in
set_option maxHeartbeats 8000000 in
lemma s896_bad : bad 7 s896 := by
  exact ns 7 s896 (by decide) (by decide +kernel)

def s897 : List W := [w1,w21,w31,w47,w53,w59,w70,w81]

set_option maxRecDepth 16000 in
set_option maxHeartbeats 8000000 in
lemma s897_bad : bad 7 s897 := by
  exact ns 7 s897 (by decide) (by decide +kernel)

def s898 : List W := [w1,w21,w40,w47,w53,w59,w70,w81]

set_option maxRecDepth 16000 in
set_option maxHeartbeats 8000000 in
lemma s898_bad : bad 7 s898 := by
  exact ns 7 s898 (by decide) (by decide +kernel)

def s899 : List W := [w1,w6,w21,w40,w53,w59,w70,w81]

set_option maxRecDepth 16000 in
set_option maxHeartbeats 8000000 in
lemma s899_bad : bad 7 s899 := by
  exact ns 7 s899 (by decide) (by decide +kernel)

def s900 : List W := [w1,w21,w31,w40,w53,w59,w70,w87]

set_option maxRecDepth 16000 in
set_option maxHeartbeats 8000000 in
lemma s900_bad : bad 7 s900 := by
  exact ns 7 s900 (by decide) (by decide +kernel)

def s901 : List W := [w1,w2,w21,w31,w40,w53,w70,w81]

set_option maxRecDepth 16000 in
set_option maxHeartbeats 8000000 in
lemma s901_bad : bad 7 s901 := by
  exact ns 7 s901 (by decide) (by decide +kernel)

def s902 : List W := [w1,w21,w31,w40,w53,w59,w70,w93]

set_option maxRecDepth 16000 in
set_option maxHeartbeats 8000000 in
lemma s902_bad : bad 7 s902 := by
  exact ns 7 s902 (by decide) (by decide +kernel)

def s903 : List W := [w1,w21,w31,w40,w53,w69,w70,w81]

set_option maxRecDepth 16000 in
set_option maxHeartbeats 8000000 in
lemma s903_bad : bad 7 s903 := by
  exact ns 7 s903 (by decide) (by decide +kernel)

def s904 : List W := [w1,w21,w31,w40,w53,w59,w80,w81]

set_option maxRecDepth 16000 in
set_option maxHeartbeats 8000000 in
lemma s904_bad : bad 7 s904 := by
  exact ns 7 s904 (by decide) (by decide +kernel)

def s905 : List W := [w1,w21,w31,w40,w53,w59,w70,w101]

set_option maxRecDepth 16000 in
set_option maxHeartbeats 8000000 in
lemma s905_bad : bad 7 s905 := by
  exact ns 7 s905 (by decide) (by decide +kernel)

def s906 : List W := [w1,w21,w31,w40,w53,w59,w104]

set_option maxRecDepth 16000 in
set_option maxHeartbeats 8000000 in
lemma s906_bad : bad 7 s906 := by
  exact ns 7 s906 (by decide) (by decide +kernel)

def s907 : List W := [w1,w21,w31,w40,w53,w59,w70,w104]

set_option maxRecDepth 16000 in
set_option maxHeartbeats 8000000 in
lemma s907_bad : bad 7 s907 := by
  exact ns 7 s907 (by decide) (by decide +kernel)

def s908 : List W := [w1,w21,w31,w40,w53,w59,w81,w104]

set_option maxRecDepth 16000 in
set_option maxHeartbeats 8000000 in
lemma s908_bad : bad 7 s908 := by
  exact ns 7 s908 (by decide) (by decide +kernel)

def s909 : List W := [w1,w21,w31,w40,w53,w59,w70,w81]

set_option maxRecDepth 16000 in
set_option maxHeartbeats 8000000 in
lemma s909_bad : bad 8 s909 := by
  apply np 7 s909 [s18,s891,s892,s628,s893,s885,s894,s895,s896,s709,s897,s898,s899,s900,s901,s902,s903,s904,s905,s906,s907,s908] (by decide) (by decide)
  · decide +kernel
  · simp only [List.forall_mem_cons]
    exact ⟨s18_bad,s891_bad,s892_bad,s628_bad,s893_bad,s885_bad,s894_bad,s895_bad,s896_bad,s709_bad,s897_bad,s898_bad,s899_bad,s900_bad,s901_bad,s902_bad,s903_bad,s904_bad,s905_bad,s906_bad,s907_bad,s908_bad,by simp⟩

def s910 : List W := [w1,w15,w21,w31,w40,w53,w59,w70,w81]

set_option maxRecDepth 16000 in
set_option maxHeartbeats 8000000 in
lemma s910_bad : bad 8 s910 := by
  exact ns 8 s910 (by decide) (by decide +kernel)

def s911 : List W := [w1,w21,w31,w40,w49,w53,w59,w70,w81]

set_option maxRecDepth 16000 in
set_option maxHeartbeats 8000000 in
lemma s911_bad : bad 8 s911 := by
  exact ns 8 s911 (by decide) (by decide +kernel)

def s912 : List W := [w21,w31,w32,w40,w49,w63,w70,w81]

set_option maxRecDepth 16000 in
set_option maxHeartbeats 8000000 in
lemma s912_bad : bad 7 s912 := by
  exact ns 7 s912 (by decide) (by decide +kernel)

def s913 : List W := [w1,w21,w31,w40,w49,w63,w70,w83]

set_option maxRecDepth 16000 in
set_option maxHeartbeats 8000000 in
lemma s913_bad : bad 7 s913 := by
  exact ns 7 s913 (by decide) (by decide +kernel)

def s914 : List W := [w1,w21,w31,w40,w57,w63,w70,w81]

set_option maxRecDepth 16000 in
set_option maxHeartbeats 8000000 in
lemma s914_bad : bad 7 s914 := by
  exact ns 7 s914 (by decide) (by decide +kernel)

def s915 : List W := [w1,w21,w31,w40,w49,w63,w77,w81]

set_option maxRecDepth 16000 in
set_option maxHeartbeats 8000000 in
lemma s915_bad : bad 7 s915 := by
  exact ns 7 s915 (by decide) (by decide +kernel)

def s916 : List W := [w1,w18,w21,w31,w40,w49,w63,w70]

set_option maxRecDepth 16000 in
set_option maxHeartbeats 8000000 in
lemma s916_bad : bad 7 s916 := by
  exact ns 7 s916 (by decide) (by decide +kernel)

def s917 : List W := [w1,w21,w31,w47,w49,w63,w70,w81]

set_option maxRecDepth 16000 in
set_option maxHeartbeats 8000000 in
lemma s917_bad : bad 7 s917 := by
  exact ns 7 s917 (by decide) (by decide +kernel)

def s918 : List W := [w1,w21,w40,w47,w49,w63,w70,w81]

set_option maxRecDepth 16000 in
set_option maxHeartbeats 8000000 in
lemma s918_bad : bad 7 s918 := by
  exact ns 7 s918 (by decide) (by decide +kernel)

def s919 : List W := [w1,w6,w21,w40,w49,w63,w70,w81]

set_option maxRecDepth 16000 in
set_option maxHeartbeats 8000000 in
lemma s919_bad : bad 7 s919 := by
  exact ns 7 s919 (by decide) (by decide +kernel)

def s920 : List W := [w1,w21,w31,w40,w49,w63,w70,w87]

set_option maxRecDepth 16000 in
set_option maxHeartbeats 8000000 in
lemma s920_bad : bad 7 s920 := by
  exact ns 7 s920 (by decide) (by decide +kernel)

def s921 : List W := [w1,w21,w31,w40,w49,w63,w70,w93]

set_option maxRecDepth 16000 in
set_option maxHeartbeats 8000000 in
lemma s921_bad : bad 7 s921 := by
  exact ns 7 s921 (by decide) (by decide +kernel)

def s922 : List W := [w1,w21,w31,w40,w49,w69,w70,w81]

set_option maxRecDepth 16000 in
set_option maxHeartbeats 8000000 in
lemma s922_bad : bad 7 s922 := by
  exact ns 7 s922 (by decide) (by decide +kernel)

def s923 : List W := [w1,w21,w31,w40,w49,w63,w79,w81]

set_option maxRecDepth 16000 in
set_option maxHeartbeats 8000000 in
lemma s923_bad : bad 7 s923 := by
  exact ns 7 s923 (by decide) (by decide +kernel)

def s924 : List W := [w1,w21,w31,w40,w49,w63,w70,w98]

set_option maxRecDepth 16000 in
set_option maxHeartbeats 8000000 in
lemma s924_bad : bad 7 s924 := by
  exact ns 7 s924 (by decide) (by decide +kernel)

def s925 : List W := [w1,w21,w31,w40,w49,w63,w104]

set_option maxRecDepth 16000 in
set_option maxHeartbeats 8000000 in
lemma s925_bad : bad 7 s925 := by
  exact ns 7 s925 (by decide) (by decide +kernel)

def s926 : List W := [w1,w21,w31,w40,w49,w63,w70,w104]

set_option maxRecDepth 16000 in
set_option maxHeartbeats 8000000 in
lemma s926_bad : bad 7 s926 := by
  exact ns 7 s926 (by decide) (by decide +kernel)

def s927 : List W := [w1,w21,w31,w40,w49,w63,w81,w104]

set_option maxRecDepth 16000 in
set_option maxHeartbeats 8000000 in
lemma s927_bad : bad 7 s927 := by
  exact ns 7 s927 (by decide) (by decide +kernel)

def s928 : List W := [w1,w21,w31,w40,w49,w63,w70,w81]

set_option maxRecDepth 16000 in
set_option maxHeartbeats 8000000 in
lemma s928_bad : bad 8 s928 := by
  apply np 7 s928 [s912,s629,s913,s914,s886,s915,s916,s730,s917,s918,s919,s920,s921,s922,s923,s924,s925,s926,s927] (by decide) (by decide)
  · decide +kernel
  · simp only [List.forall_mem_cons]
    exact ⟨s912_bad,s629_bad,s913_bad,s914_bad,s886_bad,s915_bad,s916_bad,s730_bad,s917_bad,s918_bad,s919_bad,s920_bad,s921_bad,s922_bad,s923_bad,s924_bad,s925_bad,s926_bad,s927_bad,by simp⟩

def s929 : List W := [w1,w15,w21,w31,w40,w49,w63,w70,w81]

set_option maxRecDepth 16000 in
set_option maxHeartbeats 8000000 in
lemma s929_bad : bad 8 s929 := by
  exact ns 8 s929 (by decide) (by decide +kernel)

def s930 : List W := [w1,w21,w31,w40,w49,w59,w63,w70,w81]

set_option maxRecDepth 16000 in
set_option maxHeartbeats 8000000 in
lemma s930_bad : bad 8 s930 := by
  exact ns 8 s930 (by decide) (by decide +kernel)

def s931 : List W := [w1,w15,w21,w31,w40,w49,w59,w74,w81]

set_option maxRecDepth 16000 in
set_option maxHeartbeats 8000000 in
lemma s931_bad : bad 8 s931 := by
  exact ns 8 s931 (by decide) (by decide +kernel)

def s932 : List W := [w1,w15,w31,w40,w57,w66,w70,w81]

set_option maxRecDepth 16000 in
set_option maxHeartbeats 8000000 in
lemma s932_bad : bad 7 s932 := by
  exact ns 7 s932 (by decide) (by decide +kernel)

def s933 : List W := [w1,w15,w31,w40,w57,w59,w77,w81]

set_option maxRecDepth 16000 in
set_option maxHeartbeats 8000000 in
lemma s933_bad : bad 7 s933 := by
  exact ns 7 s933 (by decide) (by decide +kernel)

def s934 : List W := [w1,w15,w18,w31,w40,w57,w59,w70]

set_option maxRecDepth 16000 in
set_option maxHeartbeats 8000000 in
lemma s934_bad : bad 7 s934 := by
  exact ns 7 s934 (by decide) (by decide +kernel)

def s935 : List W := [w1,w15,w21,w40,w57,w59,w70,w87]

set_option maxRecDepth 16000 in
set_option maxHeartbeats 8000000 in
lemma s935_bad : bad 7 s935 := by
  exact ns 7 s935 (by decide) (by decide +kernel)

def s936 : List W := [w1,w15,w21,w31,w40,w57,w59,w104]

set_option maxRecDepth 16000 in
set_option maxHeartbeats 8000000 in
lemma s936_bad : bad 7 s936 := by
  exact ns 7 s936 (by decide) (by decide +kernel)

def s937 : List W := [w1,w15,w21,w31,w40,w57,w59,w70,w81]

set_option maxRecDepth 16000 in
set_option maxHeartbeats 8000000 in
lemma s937_bad : bad 8 s937 := by
  apply np 7 s937 [s23,s882,s885,s914,s932,s933,s934,s749,s935,s936] (by decide) (by decide)
  · decide +kernel
  · simp only [List.forall_mem_cons]
    exact ⟨s23_bad,s882_bad,s885_bad,s914_bad,s932_bad,s933_bad,s934_bad,s749_bad,s935_bad,s936_bad,by simp⟩

def s938 : List W := [w1,w15,w31,w40,w49,w66,w77,w81]

set_option maxRecDepth 16000 in
set_option maxHeartbeats 8000000 in
lemma s938_bad : bad 7 s938 := by
  exact ns 7 s938 (by decide) (by decide +kernel)

def s939 : List W := [w1,w15,w21,w40,w49,w66,w70,w87]

set_option maxRecDepth 16000 in
set_option maxHeartbeats 8000000 in
lemma s939_bad : bad 7 s939 := by
  exact ns 7 s939 (by decide) (by decide +kernel)

def s940 : List W := [w1,w15,w21,w31,w40,w49,w66,w104]

set_option maxRecDepth 16000 in
set_option maxHeartbeats 8000000 in
lemma s940_bad : bad 7 s940 := by
  exact ns 7 s940 (by decide) (by decide +kernel)

def s941 : List W := [w1,w15,w21,w31,w40,w49,w66,w70,w81]

set_option maxRecDepth 16000 in
set_option maxHeartbeats 8000000 in
lemma s941_bad : bad 8 s941 := by
  apply np 7 s941 [s24,s883,s894,s886,s932,s938,s754,s939,s940] (by decide) (by decide)
  · decide +kernel
  · simp only [List.forall_mem_cons]
    exact ⟨s24_bad,s883_bad,s894_bad,s886_bad,s932_bad,s938_bad,s754_bad,s939_bad,s940_bad,by simp⟩

def s942 : List W := [w1,w15,w21,w31,w40,w49,w59,w77,w81]

set_option maxRecDepth 16000 in
set_option maxHeartbeats 8000000 in
lemma s942_bad : bad 8 s942 := by
  exact ns 8 s942 (by decide) (by decide +kernel)

def s943 : List W := [w15,w19,w21,w31,w40,w49,w59,w70]

set_option maxRecDepth 16000 in
set_option maxHeartbeats 8000000 in
lemma s943_bad : bad 7 s943 := by
  exact ns 7 s943 (by decide) (by decide +kernel)

def s944 : List W := [w1,w15,w21,w35,w40,w49,w59,w70]

set_option maxRecDepth 16000 in
set_option maxHeartbeats 8000000 in
lemma s944_bad : bad 7 s944 := by
  exact ns 7 s944 (by decide) (by decide +kernel)

def s945 : List W := [w1,w15,w21,w31,w44,w49,w59,w70]

set_option maxRecDepth 16000 in
set_option maxHeartbeats 8000000 in
lemma s945_bad : bad 7 s945 := by
  exact ns 7 s945 (by decide) (by decide +kernel)

def s946 : List W := [w1,w15,w21,w31,w40,w56,w59,w70]

set_option maxRecDepth 16000 in
set_option maxHeartbeats 8000000 in
lemma s946_bad : bad 7 s946 := by
  exact ns 7 s946 (by decide) (by decide +kernel)

def s947 : List W := [w1,w15,w21,w31,w40,w49,w64,w70]

set_option maxRecDepth 16000 in
set_option maxHeartbeats 8000000 in
lemma s947_bad : bad 7 s947 := by
  exact ns 7 s947 (by decide) (by decide +kernel)

def s948 : List W := [w1,w15,w21,w31,w40,w49,w59,w75]

set_option maxRecDepth 16000 in
set_option maxHeartbeats 8000000 in
lemma s948_bad : bad 7 s948 := by
  exact ns 7 s948 (by decide) (by decide +kernel)

def s949 : List W := [w1,w15,w18,w21,w31,w40,w49,w59,w70]

set_option maxRecDepth 16000 in
set_option maxHeartbeats 8000000 in
lemma s949_bad : bad 8 s949 := by
  apply np 7 s949 [s943,s26,s869,s896,s916,s944,s945,s946,s947,s948,s934,s765] (by decide) (by decide)
  · decide +kernel
  · simp only [List.forall_mem_cons]
    exact ⟨s943_bad,s26_bad,s869_bad,s896_bad,s916_bad,s944_bad,s945_bad,s946_bad,s947_bad,s948_bad,s934_bad,s765_bad,by simp⟩

def s950 : List W := [w1,w15,w21,w40,w47,w49,w59,w70,w81]

set_option maxRecDepth 16000 in
set_option maxHeartbeats 8000000 in
lemma s950_bad : bad 8 s950 := by
  exact ns 8 s950 (by decide) (by decide +kernel)

def s951 : List W := [w15,w21,w40,w49,w59,w60,w70,w87]

set_option maxRecDepth 16000 in
set_option maxHeartbeats 8000000 in
lemma s951_bad : bad 7 s951 := by
  exact ns 7 s951 (by decide) (by decide +kernel)

def s952 : List W := [w1,w15,w21,w40,w49,w59,w70,w88]

set_option maxRecDepth 16000 in
set_option maxHeartbeats 8000000 in
lemma s952_bad : bad 7 s952 := by
  exact ns 7 s952 (by decide) (by decide +kernel)

def s953 : List W := [w1,w15,w28,w40,w49,w59,w70,w87]

set_option maxRecDepth 16000 in
set_option maxHeartbeats 8000000 in
lemma s953_bad : bad 7 s953 := by
  exact ns 7 s953 (by decide) (by decide +kernel)

def s954 : List W := [w1,w15,w21,w40,w53,w59,w70,w87]

set_option maxRecDepth 16000 in
set_option maxHeartbeats 8000000 in
lemma s954_bad : bad 7 s954 := by
  exact ns 7 s954 (by decide) (by decide +kernel)

def s955 : List W := [w1,w15,w21,w40,w49,w63,w70,w87]

set_option maxRecDepth 16000 in
set_option maxHeartbeats 8000000 in
lemma s955_bad : bad 7 s955 := by
  exact ns 7 s955 (by decide) (by decide +kernel)

def s956 : List W := [w1,w15,w21,w40,w49,w59,w74,w87]

set_option maxRecDepth 16000 in
set_option maxHeartbeats 8000000 in
lemma s956_bad : bad 7 s956 := by
  exact ns 7 s956 (by decide) (by decide +kernel)

def s957 : List W := [w1,w15,w21,w40,w49,w59,w77,w87]

set_option maxRecDepth 16000 in
set_option maxHeartbeats 8000000 in
lemma s957_bad : bad 7 s957 := by
  exact ns 7 s957 (by decide) (by decide +kernel)

def s958 : List W := [w1,w2,w15,w21,w40,w49,w70,w87]

set_option maxRecDepth 16000 in
set_option maxHeartbeats 8000000 in
lemma s958_bad : bad 7 s958 := by
  exact ns 7 s958 (by decide) (by decide +kernel)

def s959 : List W := [w1,w15,w21,w40,w49,w59,w70,w97]

set_option maxRecDepth 16000 in
set_option maxHeartbeats 8000000 in
lemma s959_bad : bad 7 s959 := by
  exact ns 7 s959 (by decide) (by decide +kernel)

def s960 : List W := [w1,w15,w21,w40,w49,w68,w70,w87]

set_option maxRecDepth 16000 in
set_option maxHeartbeats 8000000 in
lemma s960_bad : bad 7 s960 := by
  exact ns 7 s960 (by decide) (by decide +kernel)

def s961 : List W := [w1,w15,w21,w40,w49,w59,w79,w87]

set_option maxRecDepth 16000 in
set_option maxHeartbeats 8000000 in
lemma s961_bad : bad 7 s961 := by
  exact ns 7 s961 (by decide) (by decide +kernel)

def s962 : List W := [w1,w15,w21,w40,w49,w59,w70,w87]

set_option maxRecDepth 16000 in
set_option maxHeartbeats 8000000 in
lemma s962_bad : bad 8 s962 := by
  apply np 7 s962 [s951,s630,s952,s872,s953,s887,s954,s955,s956,s935,s939,s957,s958,s959,s960,s961] (by decide) (by decide)
  · decide +kernel
  · simp only [List.forall_mem_cons]
    exact ⟨s951_bad,s630_bad,s952_bad,s872_bad,s953_bad,s887_bad,s954_bad,s955_bad,s956_bad,s935_bad,s939_bad,s957_bad,s958_bad,s959_bad,s960_bad,s961_bad,by simp⟩

def s963 : List W := [w1,w15,w21,w31,w40,w49,w59,w70,w87]

set_option maxRecDepth 16000 in
set_option maxHeartbeats 8000000 in
lemma s963_bad : bad 8 s963 := by
  exact ns 8 s963 (by decide) (by decide +kernel)

def s964 : List W := [w1,w15,w21,w40,w49,w59,w70,w81,w87]

set_option maxRecDepth 16000 in
set_option maxHeartbeats 8000000 in
lemma s964_bad : bad 8 s964 := by
  exact ns 8 s964 (by decide) (by decide +kernel)

def s965 : List W := [w1,w17,w21,w31,w40,w49,w70,w81]

set_option maxRecDepth 16000 in
set_option maxHeartbeats 8000000 in
lemma s965_bad : bad 7 s965 := by
  exact ns 7 s965 (by decide) (by decide +kernel)

def s966 : List W := [w1,w15,w23,w31,w40,w49,w70,w81]

set_option maxRecDepth 16000 in
set_option maxHeartbeats 8000000 in
lemma s966_bad : bad 7 s966 := by
  exact ns 7 s966 (by decide) (by decide +kernel)

def s967 : List W := [w1,w15,w21,w31,w40,w51,w70,w81]

set_option maxRecDepth 16000 in
set_option maxHeartbeats 8000000 in
lemma s967_bad : bad 7 s967 := by
  exact ns 7 s967 (by decide) (by decide +kernel)

def s968 : List W := [w1,w2,w15,w21,w31,w40,w49,w104]

set_option maxRecDepth 16000 in
set_option maxHeartbeats 8000000 in
lemma s968_bad : bad 7 s968 := by
  exact ns 7 s968 (by decide) (by decide +kernel)

def s969 : List W := [w1,w2,w15,w21,w31,w40,w49,w70,w81]

set_option maxRecDepth 16000 in
set_option maxHeartbeats 8000000 in
lemma s969_bad : bad 8 s969 := by
  apply np 7 s969 [s29,s965,s966,s967,s875,s901,s777,s958,s968] (by decide) (by decide)
  · decide +kernel
  · simp only [List.forall_mem_cons]
    exact ⟨s29_bad,s965_bad,s966_bad,s967_bad,s875_bad,s901_bad,s777_bad,s958_bad,s968_bad,by simp⟩

def s970 : List W := [w1,w15,w21,w31,w40,w49,w59,w70,w93]

set_option maxRecDepth 16000 in
set_option maxHeartbeats 8000000 in
lemma s970_bad : bad 8 s970 := by
  exact ns 8 s970 (by decide) (by decide +kernel)

def s971 : List W := [w1,w21,w31,w40,w53,w68,w70,w81]

set_option maxRecDepth 16000 in
set_option maxHeartbeats 8000000 in
lemma s971_bad : bad 7 s971 := by
  exact ns 7 s971 (by decide) (by decide +kernel)

def s972 : List W := [w1,w15,w21,w31,w40,w68,w79,w81]

set_option maxRecDepth 16000 in
set_option maxHeartbeats 8000000 in
lemma s972_bad : bad 7 s972 := by
  exact ns 7 s972 (by decide) (by decide +kernel)

def s973 : List W := [w1,w15,w21,w31,w40,w68,w70,w98]

set_option maxRecDepth 16000 in
set_option maxHeartbeats 8000000 in
lemma s973_bad : bad 7 s973 := by
  exact ns 7 s973 (by decide) (by decide +kernel)

def s974 : List W := [w1,w15,w21,w31,w40,w49,w68,w104]

set_option maxRecDepth 16000 in
set_option maxHeartbeats 8000000 in
lemma s974_bad : bad 7 s974 := by
  exact ns 7 s974 (by decide) (by decide +kernel)

def s975 : List W := [w1,w15,w21,w31,w40,w49,w68,w70,w81]

set_option maxRecDepth 16000 in
set_option maxHeartbeats 8000000 in
lemma s975_bad : bad 8 s975 := by
  apply np 7 s975 [s31,s877,s971,s922,s779,s960,s972,s973,s974] (by decide) (by decide)
  · decide +kernel
  · simp only [List.forall_mem_cons]
    exact ⟨s31_bad,s877_bad,s971_bad,s922_bad,s779_bad,s960_bad,s972_bad,s973_bad,s974_bad,by simp⟩

def s976 : List W := [w1,w21,w31,w40,w53,w59,w79,w81]

set_option maxRecDepth 16000 in
set_option maxHeartbeats 8000000 in
lemma s976_bad : bad 7 s976 := by
  exact ns 7 s976 (by decide) (by decide +kernel)

def s977 : List W := [w1,w15,w21,w31,w40,w59,w79,w98]

set_option maxRecDepth 16000 in
set_option maxHeartbeats 8000000 in
lemma s977_bad : bad 7 s977 := by
  exact ns 7 s977 (by decide) (by decide +kernel)

def s978 : List W := [w1,w15,w21,w31,w40,w49,w59,w106]

set_option maxRecDepth 16000 in
set_option maxHeartbeats 8000000 in
lemma s978_bad : bad 7 s978 := by
  exact ns 7 s978 (by decide) (by decide +kernel)

def s979 : List W := [w1,w15,w21,w31,w40,w49,w59,w79,w81]

set_option maxRecDepth 16000 in
set_option maxHeartbeats 8000000 in
lemma s979_bad : bad 8 s979 := by
  apply np 7 s979 [s32,s878,s976,s923,s780,s961,s972,s977,s978] (by decide) (by decide)
  · decide +kernel
  · simp only [List.forall_mem_cons]
    exact ⟨s32_bad,s878_bad,s976_bad,s923_bad,s780_bad,s961_bad,s972_bad,s977_bad,s978_bad,by simp⟩

def s980 : List W := [w1,w15,w21,w31,w40,w49,w59,w70,w98]

set_option maxRecDepth 16000 in
set_option maxHeartbeats 8000000 in
lemma s980_bad : bad 8 s980 := by
  exact ns 8 s980 (by decide) (by decide +kernel)

def s981 : List W := [w1,w15,w21,w31,w40,w49,w59,w70,w101]

set_option maxRecDepth 16000 in
set_option maxHeartbeats 8000000 in
lemma s981_bad : bad 8 s981 := by
  exact ns 8 s981 (by decide) (by decide +kernel)

def s982 : List W := [w1,w15,w21,w32,w40,w49,w59,w104]

set_option maxRecDepth 16000 in
set_option maxHeartbeats 8000000 in
lemma s982_bad : bad 7 s982 := by
  exact ns 7 s982 (by decide) (by decide +kernel)

def s983 : List W := [w1,w6,w15,w21,w40,w49,w59,w104]

set_option maxRecDepth 16000 in
set_option maxHeartbeats 8000000 in
lemma s983_bad : bad 7 s983 := by
  exact ns 7 s983 (by decide) (by decide +kernel)

def s984 : List W := [w1,w15,w21,w31,w40,w53,w59,w104]

set_option maxRecDepth 16000 in
set_option maxHeartbeats 8000000 in
lemma s984_bad : bad 7 s984 := by
  exact ns 7 s984 (by decide) (by decide +kernel)

def s985 : List W := [w1,w21,w31,w40,w49,w53,w59,w104]

set_option maxRecDepth 16000 in
set_option maxHeartbeats 8000000 in
lemma s985_bad : bad 7 s985 := by
  exact ns 7 s985 (by decide) (by decide +kernel)

def s986 : List W := [w1,w15,w21,w31,w40,w49,w63,w104]

set_option maxRecDepth 16000 in
set_option maxHeartbeats 8000000 in
lemma s986_bad : bad 7 s986 := by
  exact ns 7 s986 (by decide) (by decide +kernel)

def s987 : List W := [w1,w21,w31,w40,w49,w59,w63,w104]

set_option maxRecDepth 16000 in
set_option maxHeartbeats 8000000 in
lemma s987_bad : bad 7 s987 := by
  exact ns 7 s987 (by decide) (by decide +kernel)

def s988 : List W := [w1,w15,w21,w31,w47,w49,w59,w104]

set_option maxRecDepth 16000 in
set_option maxHeartbeats 8000000 in
lemma s988_bad : bad 7 s988 := by
  exact ns 7 s988 (by decide) (by decide +kernel)

def s989 : List W := [w1,w15,w21,w40,w47,w49,w59,w104]

set_option maxRecDepth 16000 in
set_option maxHeartbeats 8000000 in
lemma s989_bad : bad 7 s989 := by
  exact ns 7 s989 (by decide) (by decide +kernel)

def s990 : List W := [w1,w15,w21,w31,w40,w49,w59,w104]

set_option maxRecDepth 16000 in
set_option maxHeartbeats 8000000 in
lemma s990_bad : bad 8 s990 := by
  apply np 7 s990 [s982,s888,s983,s906,s984,s985,s925,s986,s987,s936,s940,s783,s988,s989,s968,s974,s978] (by decide) (by decide)
  · decide +kernel
  · simp only [List.forall_mem_cons]
    exact ⟨s982_bad,s888_bad,s983_bad,s906_bad,s984_bad,s985_bad,s925_bad,s986_bad,s987_bad,s936_bad,s940_bad,s783_bad,s988_bad,s989_bad,s968_bad,s974_bad,s978_bad,by simp⟩

def s991 : List W := [w1,w15,w21,w31,w40,w49,w59,w70,w104]

set_option maxRecDepth 16000 in
set_option maxHeartbeats 8000000 in
lemma s991_bad : bad 8 s991 := by
  exact ns 8 s991 (by decide) (by decide +kernel)

def s992 : List W := [w1,w15,w21,w31,w40,w49,w59,w81,w104]

set_option maxRecDepth 16000 in
set_option maxHeartbeats 8000000 in
lemma s992_bad : bad 8 s992 := by
  exact ns 8 s992 (by decide) (by decide +kernel)

def s993 : List W := [w1,w15,w21,w31,w40,w49,w59,w70,w81]

set_option maxRecDepth 16000 in
set_option maxHeartbeats 8000000 in
lemma s993_bad : bad 9 s993 := by
  apply np 8 s993 [s36,s213,s236,s577,s631,s4,s880,s881,s889,s890,s909,s910,s911,s928,s929,s930,s931,s937,s941,s942,s949,s786,s858,s950,s962,s963,s964,s969,s970,s975,s979,s980,s981,s990,s991,s992] (by decide) (by decide)
  · decide +kernel
  · simp only [List.forall_mem_cons]
    exact ⟨s36_bad,s213_bad,s236_bad,s577_bad,s631_bad,s4_bad,s880_bad,s881_bad,s889_bad,s890_bad,s909_bad,s910_bad,s911_bad,s928_bad,s929_bad,s930_bad,s931_bad,s937_bad,s941_bad,s942_bad,s949_bad,s786_bad,s858_bad,s950_bad,s962_bad,s963_bad,s964_bad,s969_bad,s970_bad,s975_bad,s979_bad,s980_bad,s981_bad,s990_bad,s991_bad,s992_bad,by simp⟩

def s994 : List W := [w1,w15,w21,w31,w40,w49,w59,w71,w81]

set_option maxRecDepth 16000 in
set_option maxHeartbeats 8000000 in
lemma s994_bad : bad 8 s994 := by
  exact ns 8 s994 (by decide) (by decide +kernel)

def s995 : List W := [w1,w4,w28,w31,w40,w49,w59,w70,w81]

set_option maxRecDepth 16000 in
set_option maxHeartbeats 8000000 in
lemma s995_bad : bad 8 s995 := by
  exact ns 8 s995 (by decide) (by decide +kernel)

def s996 : List W := [w1,w4,w21,w31,w40,w53,w59,w70,w81]

set_option maxRecDepth 16000 in
set_option maxHeartbeats 8000000 in
lemma s996_bad : bad 8 s996 := by
  exact ns 8 s996 (by decide) (by decide +kernel)

def s997 : List W := [w1,w4,w21,w31,w40,w49,w63,w70,w81]

set_option maxRecDepth 16000 in
set_option maxHeartbeats 8000000 in
lemma s997_bad : bad 8 s997 := by
  exact ns 8 s997 (by decide) (by decide +kernel)

def s998 : List W := [w1,w4,w15,w21,w40,w49,w59,w70,w87]

set_option maxRecDepth 16000 in
set_option maxHeartbeats 8000000 in
lemma s998_bad : bad 8 s998 := by
  exact ns 8 s998 (by decide) (by decide +kernel)

def s999 : List W := [w1,w4,w15,w21,w31,w40,w59,w70,w98]

set_option maxRecDepth 16000 in
set_option maxHeartbeats 8000000 in
lemma s999_bad : bad 8 s999 := by
  exact ns 8 s999 (by decide) (by decide +kernel)

def s1000 : List W := [w1,w4,w15,w21,w31,w40,w49,w70,w101]

set_option maxRecDepth 16000 in
set_option maxHeartbeats 8000000 in
lemma s1000_bad : bad 8 s1000 := by
  exact ns 8 s1000 (by decide) (by decide +kernel)

def s1001 : List W := [w1,w4,w15,w21,w31,w40,w49,w59,w104]

set_option maxRecDepth 16000 in
set_option maxHeartbeats 8000000 in
lemma s1001_bad : bad 8 s1001 := by
  exact ns 8 s1001 (by decide) (by decide +kernel)

def s1002 : List W := [w1,w4,w15,w21,w31,w40,w49,w59,w70,w81]

set_option maxRecDepth 16000 in
set_option maxHeartbeats 8000000 in
lemma s1002_bad : bad 9 s1002 := by
  apply np 8 s1002 [s37,s437,s832,s969,s994,s661,s995,s996,s997,s846,s998,s669,s999,s1000,s1001] (by decide) (by decide)
  · decide +kernel
  · simp only [List.forall_mem_cons]
    exact ⟨s37_bad,s437_bad,s832_bad,s969_bad,s994_bad,s661_bad,s995_bad,s996_bad,s997_bad,s846_bad,s998_bad,s669_bad,s999_bad,s1000_bad,s1001_bad,by simp⟩

def s1003 : List W := [w1,w28,w31,w38,w40,w49,w59,w70,w81]

set_option maxRecDepth 16000 in
set_option maxHeartbeats 8000000 in
lemma s1003_bad : bad 8 s1003 := by
  exact ns 8 s1003 (by decide) (by decide +kernel)

def s1004 : List W := [w1,w21,w31,w38,w40,w53,w59,w70,w81]

set_option maxRecDepth 16000 in
set_option maxHeartbeats 8000000 in
lemma s1004_bad : bad 8 s1004 := by
  exact ns 8 s1004 (by decide) (by decide +kernel)

def s1005 : List W := [w1,w21,w31,w38,w40,w49,w63,w70,w81]

set_option maxRecDepth 16000 in
set_option maxHeartbeats 8000000 in
lemma s1005_bad : bad 8 s1005 := by
  exact ns 8 s1005 (by decide) (by decide +kernel)

def s1006 : List W := [w1,w21,w31,w38,w40,w49,w59,w74,w81]

set_option maxRecDepth 16000 in
set_option maxHeartbeats 8000000 in
lemma s1006_bad : bad 8 s1006 := by
  exact ns 8 s1006 (by decide) (by decide +kernel)

def s1007 : List W := [w1,w15,w21,w40,w45,w49,w59,w70,w81]

set_option maxRecDepth 16000 in
set_option maxHeartbeats 8000000 in
lemma s1007_bad : bad 8 s1007 := by
  exact ns 8 s1007 (by decide) (by decide +kernel)

def s1008 : List W := [w1,w15,w21,w38,w40,w49,w59,w70,w87]

set_option maxRecDepth 16000 in
set_option maxHeartbeats 8000000 in
lemma s1008_bad : bad 8 s1008 := by
  exact ns 8 s1008 (by decide) (by decide +kernel)

def s1009 : List W := [w1,w15,w21,w31,w40,w49,w59,w70,w91]

set_option maxRecDepth 16000 in
set_option maxHeartbeats 8000000 in
lemma s1009_bad : bad 8 s1009 := by
  exact ns 8 s1009 (by decide) (by decide +kernel)

def s1010 : List W := [w1,w15,w21,w31,w38,w40,w49,w59,w104]

set_option maxRecDepth 16000 in
set_option maxHeartbeats 8000000 in
lemma s1010_bad : bad 8 s1010 := by
  exact ns 8 s1010 (by decide) (by decide +kernel)

def s1011 : List W := [w1,w15,w21,w31,w38,w40,w49,w59,w70,w81]

set_option maxRecDepth 16000 in
set_option maxHeartbeats 8000000 in
lemma s1011_bad : bad 9 s1011 := by
  apply np 8 s1011 [s38,s426,s1003,s1004,s1005,s1006,s1007,s788,s1008,s1009,s1010] (by decide) (by decide)
  · decide +kernel
  · simp only [List.forall_mem_cons]
    exact ⟨s38_bad,s426_bad,s1003_bad,s1004_bad,s1005_bad,s1006_bad,s1007_bad,s788_bad,s1008_bad,s1009_bad,s1010_bad,by simp⟩

def s1012 : List W := [w3,w4,w15,w21,w31,w38,w49,w70,w81]

set_option maxRecDepth 16000 in
set_option maxHeartbeats 8000000 in
lemma s1012_bad : bad 8 s1012 := by
  exact ns 8 s1012 (by decide) (by decide +kernel)

def s1013 : List W := [w1,w4,w30,w31,w38,w49,w70,w81]

set_option maxRecDepth 16000 in
set_option maxHeartbeats 8000000 in
lemma s1013_bad : bad 7 s1013 := by
  exact ns 7 s1013 (by decide) (by decide +kernel)

def s1014 : List W := [w1,w4,w21,w31,w38,w55,w70,w81]

set_option maxRecDepth 16000 in
set_option maxHeartbeats 8000000 in
lemma s1014_bad : bad 7 s1014 := by
  exact ns 7 s1014 (by decide) (by decide +kernel)

def s1015 : List W := [w1,w4,w17,w21,w45,w49,w70,w81]

set_option maxRecDepth 16000 in
set_option maxHeartbeats 8000000 in
lemma s1015_bad : bad 7 s1015 := by
  exact ns 7 s1015 (by decide) (by decide +kernel)

def s1016 : List W := [w1,w4,w17,w21,w38,w49,w70,w87]

set_option maxRecDepth 16000 in
set_option maxHeartbeats 8000000 in
lemma s1016_bad : bad 7 s1016 := by
  exact ns 7 s1016 (by decide) (by decide +kernel)

def s1017 : List W := [w1,w4,w17,w21,w31,w49,w70,w91]

set_option maxRecDepth 16000 in
set_option maxHeartbeats 8000000 in
lemma s1017_bad : bad 7 s1017 := by
  exact ns 7 s1017 (by decide) (by decide +kernel)

def s1018 : List W := [w1,w4,w17,w21,w31,w38,w70,w98]

set_option maxRecDepth 16000 in
set_option maxHeartbeats 8000000 in
lemma s1018_bad : bad 7 s1018 := by
  exact ns 7 s1018 (by decide) (by decide +kernel)

def s1019 : List W := [w1,w4,w17,w21,w31,w38,w49,w104]

set_option maxRecDepth 16000 in
set_option maxHeartbeats 8000000 in
lemma s1019_bad : bad 7 s1019 := by
  exact ns 7 s1019 (by decide) (by decide +kernel)

def s1020 : List W := [w1,w4,w17,w21,w31,w38,w49,w70,w81]

set_option maxRecDepth 16000 in
set_option maxHeartbeats 8000000 in
lemma s1020_bad : bad 8 s1020 := by
  apply np 7 s1020 [s39,s271,s789,s965,s1013,s1014,s1015,s1016,s1017,s1018,s1019] (by decide) (by decide)
  · decide +kernel
  · simp only [List.forall_mem_cons]
    exact ⟨s39_bad,s271_bad,s789_bad,s965_bad,s1013_bad,s1014_bad,s1015_bad,s1016_bad,s1017_bad,s1018_bad,s1019_bad,by simp⟩

def s1021 : List W := [w1,w15,w23,w31,w38,w49,w71,w81]

set_option maxRecDepth 16000 in
set_option maxHeartbeats 8000000 in
lemma s1021_bad : bad 7 s1021 := by
  exact ns 7 s1021 (by decide) (by decide +kernel)

def s1022 : List W := [w1,w4,w23,w31,w38,w53,w70,w81]

set_option maxRecDepth 16000 in
set_option maxHeartbeats 8000000 in
lemma s1022_bad : bad 7 s1022 := by
  exact ns 7 s1022 (by decide) (by decide +kernel)

def s1023 : List W := [w1,w4,w23,w31,w38,w49,w74,w81]

set_option maxRecDepth 16000 in
set_option maxHeartbeats 8000000 in
lemma s1023_bad : bad 7 s1023 := by
  exact ns 7 s1023 (by decide) (by decide +kernel)

def s1024 : List W := [w1,w4,w15,w23,w45,w49,w70,w81]

set_option maxRecDepth 16000 in
set_option maxHeartbeats 8000000 in
lemma s1024_bad : bad 7 s1024 := by
  exact ns 7 s1024 (by decide) (by decide +kernel)

def s1025 : List W := [w1,w4,w15,w23,w38,w49,w70,w87]

set_option maxRecDepth 16000 in
set_option maxHeartbeats 8000000 in
lemma s1025_bad : bad 7 s1025 := by
  exact ns 7 s1025 (by decide) (by decide +kernel)

def s1026 : List W := [w1,w4,w15,w23,w31,w49,w70,w91]

set_option maxRecDepth 16000 in
set_option maxHeartbeats 8000000 in
lemma s1026_bad : bad 7 s1026 := by
  exact ns 7 s1026 (by decide) (by decide +kernel)

def s1027 : List W := [w1,w4,w15,w23,w31,w38,w70,w98]

set_option maxRecDepth 16000 in
set_option maxHeartbeats 8000000 in
lemma s1027_bad : bad 7 s1027 := by
  exact ns 7 s1027 (by decide) (by decide +kernel)

def s1028 : List W := [w1,w4,w15,w23,w31,w38,w49,w104]

set_option maxRecDepth 16000 in
set_option maxHeartbeats 8000000 in
lemma s1028_bad : bad 7 s1028 := by
  exact ns 7 s1028 (by decide) (by decide +kernel)

def s1029 : List W := [w1,w4,w15,w23,w31,w38,w49,w70,w81]

set_option maxRecDepth 16000 in
set_option maxHeartbeats 8000000 in
lemma s1029_bad : bad 8 s1029 := by
  apply np 7 s1029 [s40,s272,s790,s966,s1021,s1013,s1022,s1023,s1024,s1025,s1026,s1027,s1028] (by decide) (by decide)
  · decide +kernel
  · simp only [List.forall_mem_cons]
    exact ⟨s40_bad,s272_bad,s790_bad,s966_bad,s1021_bad,s1013_bad,s1022_bad,s1023_bad,s1024_bad,s1025_bad,s1026_bad,s1027_bad,s1028_bad,by simp⟩

def s1030 : List W := [w1,w15,w21,w31,w38,w51,w71,w81]

set_option maxRecDepth 16000 in
set_option maxHeartbeats 8000000 in
lemma s1030_bad : bad 7 s1030 := by
  exact ns 7 s1030 (by decide) (by decide +kernel)

def s1031 : List W := [w1,w4,w28,w31,w38,w51,w70,w81]

set_option maxRecDepth 16000 in
set_option maxHeartbeats 8000000 in
lemma s1031_bad : bad 7 s1031 := by
  exact ns 7 s1031 (by decide) (by decide +kernel)

def s1032 : List W := [w1,w4,w21,w31,w38,w51,w74,w81]

set_option maxRecDepth 16000 in
set_option maxHeartbeats 8000000 in
lemma s1032_bad : bad 7 s1032 := by
  exact ns 7 s1032 (by decide) (by decide +kernel)

def s1033 : List W := [w1,w4,w15,w21,w45,w51,w70,w81]

set_option maxRecDepth 16000 in
set_option maxHeartbeats 8000000 in
lemma s1033_bad : bad 7 s1033 := by
  exact ns 7 s1033 (by decide) (by decide +kernel)

def s1034 : List W := [w1,w4,w15,w21,w38,w51,w70,w87]

set_option maxRecDepth 16000 in
set_option maxHeartbeats 8000000 in
lemma s1034_bad : bad 7 s1034 := by
  exact ns 7 s1034 (by decide) (by decide +kernel)

def s1035 : List W := [w1,w4,w15,w21,w31,w51,w70,w91]

set_option maxRecDepth 16000 in
set_option maxHeartbeats 8000000 in
lemma s1035_bad : bad 7 s1035 := by
  exact ns 7 s1035 (by decide) (by decide +kernel)

def s1036 : List W := [w1,w4,w15,w21,w31,w38,w70,w100]

set_option maxRecDepth 16000 in
set_option maxHeartbeats 8000000 in
lemma s1036_bad : bad 7 s1036 := by
  exact ns 7 s1036 (by decide) (by decide +kernel)

def s1037 : List W := [w1,w4,w15,w21,w31,w38,w51,w104]

set_option maxRecDepth 16000 in
set_option maxHeartbeats 8000000 in
lemma s1037_bad : bad 7 s1037 := by
  exact ns 7 s1037 (by decide) (by decide +kernel)

def s1038 : List W := [w1,w4,w15,w21,w31,w38,w51,w70,w81]

set_option maxRecDepth 16000 in
set_option maxHeartbeats 8000000 in
lemma s1038_bad : bad 8 s1038 := by
  apply np 7 s1038 [s41,s273,s791,s967,s1030,s1031,s1014,s1032,s1033,s1034,s1035,s1036,s1037] (by decide) (by decide)
  · decide +kernel
  · simp only [List.forall_mem_cons]
    exact ⟨s41_bad,s273_bad,s791_bad,s967_bad,s1030_bad,s1031_bad,s1014_bad,s1032_bad,s1033_bad,s1034_bad,s1035_bad,s1036_bad,s1037_bad,by simp⟩

def s1039 : List W := [w1,w4,w15,w21,w31,w38,w49,w70,w84]

set_option maxRecDepth 16000 in
set_option maxHeartbeats 8000000 in
lemma s1039_bad : bad 8 s1039 := by
  exact ns 8 s1039 (by decide) (by decide +kernel)

def s1040 : List W := [w1,w2,w15,w21,w31,w38,w49,w71,w81]

set_option maxRecDepth 16000 in
set_option maxHeartbeats 8000000 in
lemma s1040_bad : bad 8 s1040 := by
  exact ns 8 s1040 (by decide) (by decide +kernel)

def s1041 : List W := [w3,w4,w28,w31,w38,w49,w70,w81]

set_option maxRecDepth 16000 in
set_option maxHeartbeats 8000000 in
lemma s1041_bad : bad 7 s1041 := by
  exact ns 7 s1041 (by decide) (by decide +kernel)

def s1042 : List W := [w1,w4,w28,w31,w38,w49,w70,w84]

set_option maxRecDepth 16000 in
set_option maxHeartbeats 8000000 in
lemma s1042_bad : bad 7 s1042 := by
  exact ns 7 s1042 (by decide) (by decide +kernel)

def s1043 : List W := [w1,w2,w4,w28,w45,w49,w70,w81]

set_option maxRecDepth 16000 in
set_option maxHeartbeats 8000000 in
lemma s1043_bad : bad 7 s1043 := by
  exact ns 7 s1043 (by decide) (by decide +kernel)

def s1044 : List W := [w1,w2,w4,w28,w38,w49,w70,w87]

set_option maxRecDepth 16000 in
set_option maxHeartbeats 8000000 in
lemma s1044_bad : bad 7 s1044 := by
  exact ns 7 s1044 (by decide) (by decide +kernel)

def s1045 : List W := [w1,w2,w4,w28,w31,w49,w70,w91]

set_option maxRecDepth 16000 in
set_option maxHeartbeats 8000000 in
lemma s1045_bad : bad 7 s1045 := by
  exact ns 7 s1045 (by decide) (by decide +kernel)

def s1046 : List W := [w1,w2,w4,w28,w31,w38,w49,w70,w81]

set_option maxRecDepth 16000 in
set_option maxHeartbeats 8000000 in
lemma s1046_bad : bad 8 s1046 := by
  apply np 7 s1046 [s1041,s43,s275,s1013,s1031,s1042,s683,s875,s1043,s1044,s1045] (by decide) (by decide)
  · decide +kernel
  · simp only [List.forall_mem_cons]
    exact ⟨s1041_bad,s43_bad,s275_bad,s1013_bad,s1031_bad,s1042_bad,s683_bad,s875_bad,s1043_bad,s1044_bad,s1045_bad,by simp⟩

def s1047 : List W := [w3,w4,w21,w31,w38,w53,w70,w81]

set_option maxRecDepth 16000 in
set_option maxHeartbeats 8000000 in
lemma s1047_bad : bad 7 s1047 := by
  exact ns 7 s1047 (by decide) (by decide +kernel)

def s1048 : List W := [w1,w4,w21,w31,w38,w53,w70,w84]

set_option maxRecDepth 16000 in
set_option maxHeartbeats 8000000 in
lemma s1048_bad : bad 7 s1048 := by
  exact ns 7 s1048 (by decide) (by decide +kernel)

def s1049 : List W := [w1,w2,w4,w21,w45,w53,w70,w81]

set_option maxRecDepth 16000 in
set_option maxHeartbeats 8000000 in
lemma s1049_bad : bad 7 s1049 := by
  exact ns 7 s1049 (by decide) (by decide +kernel)

def s1050 : List W := [w1,w2,w4,w21,w31,w38,w53,w104]

set_option maxRecDepth 16000 in
set_option maxHeartbeats 8000000 in
lemma s1050_bad : bad 7 s1050 := by
  exact ns 7 s1050 (by decide) (by decide +kernel)

def s1051 : List W := [w1,w2,w4,w21,w31,w38,w53,w70,w81]

set_option maxRecDepth 16000 in
set_option maxHeartbeats 8000000 in
lemma s1051_bad : bad 8 s1051 := by
  apply np 7 s1051 [s1047,s44,s276,s1022,s1014,s1048,s712,s901,s1049,s1050] (by decide) (by decide)
  · decide +kernel
  · simp only [List.forall_mem_cons]
    exact ⟨s1047_bad,s44_bad,s276_bad,s1022_bad,s1014_bad,s1048_bad,s712_bad,s901_bad,s1049_bad,s1050_bad,by simp⟩

def s1052 : List W := [w1,w2,w4,w21,w31,w38,w49,w74,w81]

set_option maxRecDepth 16000 in
set_option maxHeartbeats 8000000 in
lemma s1052_bad : bad 8 s1052 := by
  exact ns 8 s1052 (by decide) (by decide +kernel)

def s1053 : List W := [w3,w4,w15,w21,w45,w49,w70,w81]

set_option maxRecDepth 16000 in
set_option maxHeartbeats 8000000 in
lemma s1053_bad : bad 7 s1053 := by
  exact ns 7 s1053 (by decide) (by decide +kernel)

def s1054 : List W := [w1,w4,w15,w21,w45,w49,w70,w84]

set_option maxRecDepth 16000 in
set_option maxHeartbeats 8000000 in
lemma s1054_bad : bad 7 s1054 := by
  exact ns 7 s1054 (by decide) (by decide +kernel)

def s1055 : List W := [w1,w2,w15,w21,w45,w49,w71,w81]

set_option maxRecDepth 16000 in
set_option maxHeartbeats 8000000 in
lemma s1055_bad : bad 7 s1055 := by
  exact ns 7 s1055 (by decide) (by decide +kernel)

def s1056 : List W := [w1,w2,w4,w12,w21,w49,w70,w81]

set_option maxRecDepth 16000 in
set_option maxHeartbeats 8000000 in
lemma s1056_bad : bad 7 s1056 := by
  exact ns 7 s1056 (by decide) (by decide +kernel)

def s1057 : List W := [w1,w2,w4,w21,w45,w49,w74,w81]

set_option maxRecDepth 16000 in
set_option maxHeartbeats 8000000 in
lemma s1057_bad : bad 7 s1057 := by
  exact ns 7 s1057 (by decide) (by decide +kernel)

def s1058 : List W := [w1,w2,w4,w15,w21,w49,w70,w95]

set_option maxRecDepth 16000 in
set_option maxHeartbeats 8000000 in
lemma s1058_bad : bad 7 s1058 := by
  exact ns 7 s1058 (by decide) (by decide +kernel)

def s1059 : List W := [w1,w2,w4,w15,w21,w45,w70,w98]

set_option maxRecDepth 16000 in
set_option maxHeartbeats 8000000 in
lemma s1059_bad : bad 7 s1059 := by
  exact ns 7 s1059 (by decide) (by decide +kernel)

def s1060 : List W := [w1,w2,w4,w15,w21,w45,w49,w104]

set_option maxRecDepth 16000 in
set_option maxHeartbeats 8000000 in
lemma s1060_bad : bad 7 s1060 := by
  exact ns 7 s1060 (by decide) (by decide +kernel)

def s1061 : List W := [w1,w2,w4,w15,w21,w45,w49,w70,w81]

set_option maxRecDepth 16000 in
set_option maxHeartbeats 8000000 in
lemma s1061_bad : bad 8 s1061 := by
  apply np 7 s1061 [s1053,s46,s1015,s1024,s1033,s1054,s777,s1055,s1043,s1056,s1049,s1057,s1058,s1059,s1060] (by decide) (by decide)
  · decide +kernel
  · simp only [List.forall_mem_cons]
    exact ⟨s1053_bad,s46_bad,s1015_bad,s1024_bad,s1033_bad,s1054_bad,s777_bad,s1055_bad,s1043_bad,s1056_bad,s1049_bad,s1057_bad,s1058_bad,s1059_bad,s1060_bad,by simp⟩

def s1062 : List W := [w3,w4,w15,w21,w38,w49,w70,w87]

set_option maxRecDepth 16000 in
set_option maxHeartbeats 8000000 in
lemma s1062_bad : bad 7 s1062 := by
  exact ns 7 s1062 (by decide) (by decide +kernel)

def s1063 : List W := [w1,w2,w15,w21,w38,w49,w71,w87]

set_option maxRecDepth 16000 in
set_option maxHeartbeats 8000000 in
lemma s1063_bad : bad 7 s1063 := by
  exact ns 7 s1063 (by decide) (by decide +kernel)

def s1064 : List W := [w1,w2,w4,w15,w21,w38,w49,w70,w87]

set_option maxRecDepth 16000 in
set_option maxHeartbeats 8000000 in
lemma s1064_bad : bad 8 s1064 := by
  apply np 7 s1064 [s1062,s278,s1016,s1025,s1034,s958,s1063,s1044,s1058] (by decide) (by decide)
  · decide +kernel
  · simp only [List.forall_mem_cons]
    exact ⟨s1062_bad,s278_bad,s1016_bad,s1025_bad,s1034_bad,s958_bad,s1063_bad,s1044_bad,s1058_bad,by simp⟩

def s1065 : List W := [w3,w4,w15,w21,w31,w49,w70,w91]

set_option maxRecDepth 16000 in
set_option maxHeartbeats 8000000 in
lemma s1065_bad : bad 7 s1065 := by
  exact ns 7 s1065 (by decide) (by decide +kernel)

def s1066 : List W := [w1,w2,w15,w21,w31,w49,w71,w91]

set_option maxRecDepth 16000 in
set_option maxHeartbeats 8000000 in
lemma s1066_bad : bad 7 s1066 := by
  exact ns 7 s1066 (by decide) (by decide +kernel)

def s1067 : List W := [w1,w2,w4,w15,w21,w31,w49,w70,w91]

set_option maxRecDepth 16000 in
set_option maxHeartbeats 8000000 in
lemma s1067_bad : bad 8 s1067 := by
  apply np 7 s1067 [s1065,s47,s1017,s1026,s1035,s792,s1066,s1045,s1058] (by decide) (by decide)
  · decide +kernel
  · simp only [List.forall_mem_cons]
    exact ⟨s1065_bad,s47_bad,s1017_bad,s1026_bad,s1035_bad,s792_bad,s1066_bad,s1045_bad,s1058_bad,by simp⟩

def s1068 : List W := [w1,w2,w4,w15,w21,w31,w38,w70,w98]

set_option maxRecDepth 16000 in
set_option maxHeartbeats 8000000 in
lemma s1068_bad : bad 8 s1068 := by
  exact ns 8 s1068 (by decide) (by decide +kernel)

def s1069 : List W := [w3,w4,w15,w21,w31,w38,w49,w104]

set_option maxRecDepth 16000 in
set_option maxHeartbeats 8000000 in
lemma s1069_bad : bad 7 s1069 := by
  exact ns 7 s1069 (by decide) (by decide +kernel)

def s1070 : List W := [w1,w2,w4,w15,w21,w31,w38,w49,w104]

set_option maxRecDepth 16000 in
set_option maxHeartbeats 8000000 in
lemma s1070_bad : bad 8 s1070 := by
  apply np 7 s1070 [s1069,s1019,s1028,s1037,s793,s968,s1050,s1060] (by decide) (by decide)
  · decide +kernel
  · simp only [List.forall_mem_cons]
    exact ⟨s1069_bad,s1019_bad,s1028_bad,s1037_bad,s793_bad,s968_bad,s1050_bad,s1060_bad,by simp⟩

def s1071 : List W := [w1,w2,w4,w15,w21,w31,w38,w49,w70,w81]

set_option maxRecDepth 16000 in
set_option maxHeartbeats 8000000 in
lemma s1071_bad : bad 9 s1071 := by
  apply np 8 s1071 [s1012,s48,s279,s1020,s1029,s1038,s1039,s794,s969,s1040,s1046,s1051,s1052,s1061,s1064,s1067,s1068,s1070] (by decide) (by decide)
  · decide +kernel
  · simp only [List.forall_mem_cons]
    exact ⟨s1012_bad,s48_bad,s279_bad,s1020_bad,s1029_bad,s1038_bad,s1039_bad,s794_bad,s969_bad,s1040_bad,s1046_bad,s1051_bad,s1052_bad,s1061_bad,s1064_bad,s1067_bad,s1068_bad,s1070_bad,by simp⟩

def s1072 : List W := [w1,w28,w31,w38,w57,w59,w71,w81]

set_option maxRecDepth 16000 in
set_option maxHeartbeats 8000000 in
lemma s1072_bad : bad 7 s1072 := by
  exact ns 7 s1072 (by decide) (by decide +kernel)

def s1073 : List W := [w1,w28,w31,w38,w49,w66,w71,w81]

set_option maxRecDepth 16000 in
set_option maxHeartbeats 8000000 in
lemma s1073_bad : bad 7 s1073 := by
  exact ns 7 s1073 (by decide) (by decide +kernel)

def s1074 : List W := [w1,w21,w28,w45,w49,w59,w71,w81]

set_option maxRecDepth 16000 in
set_option maxHeartbeats 8000000 in
lemma s1074_bad : bad 7 s1074 := by
  exact ns 7 s1074 (by decide) (by decide +kernel)

def s1075 : List W := [w1,w21,w28,w38,w49,w59,w71,w87]

set_option maxRecDepth 16000 in
set_option maxHeartbeats 8000000 in
lemma s1075_bad : bad 7 s1075 := by
  exact ns 7 s1075 (by decide) (by decide +kernel)

def s1076 : List W := [w1,w21,w28,w31,w49,w59,w71,w91]

set_option maxRecDepth 16000 in
set_option maxHeartbeats 8000000 in
lemma s1076_bad : bad 7 s1076 := by
  exact ns 7 s1076 (by decide) (by decide +kernel)

def s1077 : List W := [w1,w21,w28,w31,w38,w49,w59,w71,w81]

set_option maxRecDepth 16000 in
set_option maxHeartbeats 8000000 in
lemma s1077_bad : bad 8 s1077 := by
  apply np 7 s1077 [s438,s1072,s1073,s1074,s1075,s1076] (by decide) (by decide)
  · decide +kernel
  · simp only [List.forall_mem_cons]
    exact ⟨s438_bad,s1072_bad,s1073_bad,s1074_bad,s1075_bad,s1076_bad,by simp⟩

def s1078 : List W := [w1,w6,w15,w21,w38,w49,w59,w71,w81]

set_option maxRecDepth 16000 in
set_option maxHeartbeats 8000000 in
lemma s1078_bad : bad 8 s1078 := by
  exact ns 8 s1078 (by decide) (by decide +kernel)

def s1079 : List W := [w1,w9,w15,w21,w31,w49,w59,w71,w81]

set_option maxRecDepth 16000 in
set_option maxHeartbeats 8000000 in
lemma s1079_bad : bad 8 s1079 := by
  exact ns 8 s1079 (by decide) (by decide +kernel)

def s1080 : List W := [w1,w21,w31,w38,w49,w53,w59,w71,w81]

set_option maxRecDepth 16000 in
set_option maxHeartbeats 8000000 in
lemma s1080_bad : bad 8 s1080 := by
  exact ns 8 s1080 (by decide) (by decide +kernel)

def s1081 : List W := [w1,w21,w31,w38,w49,w59,w63,w71,w81]

set_option maxRecDepth 16000 in
set_option maxHeartbeats 8000000 in
lemma s1081_bad : bad 8 s1081 := by
  exact ns 8 s1081 (by decide) (by decide +kernel)

def s1082 : List W := [w1,w15,w31,w38,w57,w66,w71,w81]

set_option maxRecDepth 16000 in
set_option maxHeartbeats 8000000 in
lemma s1082_bad : bad 7 s1082 := by
  exact ns 7 s1082 (by decide) (by decide +kernel)

def s1083 : List W := [w1,w15,w18,w31,w38,w57,w59,w71]

set_option maxRecDepth 16000 in
set_option maxHeartbeats 8000000 in
lemma s1083_bad : bad 7 s1083 := by
  exact ns 7 s1083 (by decide) (by decide +kernel)

def s1084 : List W := [w1,w15,w21,w45,w57,w59,w71,w81]

set_option maxRecDepth 16000 in
set_option maxHeartbeats 8000000 in
lemma s1084_bad : bad 7 s1084 := by
  exact ns 7 s1084 (by decide) (by decide +kernel)

def s1085 : List W := [w1,w15,w21,w38,w57,w59,w71,w87]

set_option maxRecDepth 16000 in
set_option maxHeartbeats 8000000 in
lemma s1085_bad : bad 7 s1085 := by
  exact ns 7 s1085 (by decide) (by decide +kernel)

def s1086 : List W := [w1,w15,w21,w31,w57,w59,w71,w91]

set_option maxRecDepth 16000 in
set_option maxHeartbeats 8000000 in
lemma s1086_bad : bad 7 s1086 := by
  exact ns 7 s1086 (by decide) (by decide +kernel)

def s1087 : List W := [w1,w15,w21,w31,w38,w57,w59,w71,w81]

set_option maxRecDepth 16000 in
set_option maxHeartbeats 8000000 in
lemma s1087_bad : bad 8 s1087 := by
  apply np 7 s1087 [s442,s1072,s1082,s1083,s1084,s1085,s1086] (by decide) (by decide)
  · decide +kernel
  · simp only [List.forall_mem_cons]
    exact ⟨s442_bad,s1072_bad,s1082_bad,s1083_bad,s1084_bad,s1085_bad,s1086_bad,by simp⟩

def s1088 : List W := [w1,w15,w21,w31,w38,w49,w66,w71,w81]

set_option maxRecDepth 16000 in
set_option maxHeartbeats 8000000 in
lemma s1088_bad : bad 8 s1088 := by
  exact ns 8 s1088 (by decide) (by decide +kernel)

def s1089 : List W := [w15,w19,w21,w31,w38,w49,w59,w71]

set_option maxRecDepth 16000 in
set_option maxHeartbeats 8000000 in
lemma s1089_bad : bad 7 s1089 := by
  exact ns 7 s1089 (by decide) (by decide +kernel)

def s1090 : List W := [w1,w15,w21,w35,w38,w49,w59,w71]

set_option maxRecDepth 16000 in
set_option maxHeartbeats 8000000 in
lemma s1090_bad : bad 7 s1090 := by
  exact ns 7 s1090 (by decide) (by decide +kernel)

def s1091 : List W := [w1,w15,w21,w31,w42,w49,w59,w71]

set_option maxRecDepth 16000 in
set_option maxHeartbeats 8000000 in
lemma s1091_bad : bad 7 s1091 := by
  exact ns 7 s1091 (by decide) (by decide +kernel)

def s1092 : List W := [w1,w15,w21,w31,w38,w56,w59,w71]

set_option maxRecDepth 16000 in
set_option maxHeartbeats 8000000 in
lemma s1092_bad : bad 7 s1092 := by
  exact ns 7 s1092 (by decide) (by decide +kernel)

def s1093 : List W := [w1,w15,w21,w31,w38,w49,w64,w71]

set_option maxRecDepth 16000 in
set_option maxHeartbeats 8000000 in
lemma s1093_bad : bad 7 s1093 := by
  exact ns 7 s1093 (by decide) (by decide +kernel)

def s1094 : List W := [w1,w15,w21,w31,w38,w49,w59,w76]

set_option maxRecDepth 16000 in
set_option maxHeartbeats 8000000 in
lemma s1094_bad : bad 7 s1094 := by
  exact ns 7 s1094 (by decide) (by decide +kernel)

def s1095 : List W := [w1,w15,w18,w21,w45,w49,w59,w71]

set_option maxRecDepth 16000 in
set_option maxHeartbeats 8000000 in
lemma s1095_bad : bad 7 s1095 := by
  exact ns 7 s1095 (by decide) (by decide +kernel)

def s1096 : List W := [w1,w15,w18,w21,w31,w38,w49,w59,w71]

set_option maxRecDepth 16000 in
set_option maxHeartbeats 8000000 in
lemma s1096_bad : bad 8 s1096 := by
  apply np 7 s1096 [s1089,s443,s1090,s1091,s1092,s1093,s1094,s1083,s1095] (by decide) (by decide)
  · decide +kernel
  · simp only [List.forall_mem_cons]
    exact ⟨s1089_bad,s443_bad,s1090_bad,s1091_bad,s1092_bad,s1093_bad,s1094_bad,s1083_bad,s1095_bad,by simp⟩

def s1097 : List W := [w15,w21,w45,w49,w59,w60,w71,w81]

set_option maxRecDepth 16000 in
set_option maxHeartbeats 8000000 in
lemma s1097_bad : bad 7 s1097 := by
  exact ns 7 s1097 (by decide) (by decide +kernel)

def s1098 : List W := [w1,w15,w21,w45,w49,w59,w71,w83]

set_option maxRecDepth 16000 in
set_option maxHeartbeats 8000000 in
lemma s1098_bad : bad 7 s1098 := by
  exact ns 7 s1098 (by decide) (by decide +kernel)

def s1099 : List W := [w12,w13,w21,w49,w59,w71,w81]

set_option maxRecDepth 16000 in
set_option maxHeartbeats 8000000 in
lemma s1099_bad : bad 6 s1099 := by
  exact ns 6 s1099 (by decide) (by decide +kernel)

def s1100 : List W := [w1,w12,w21,w49,w60,w71,w81]

set_option maxRecDepth 16000 in
set_option maxHeartbeats 8000000 in
lemma s1100_bad : bad 6 s1100 := by
  exact ns 6 s1100 (by decide) (by decide +kernel)

def s1101 : List W := [w12,w21,w49,w59,w60,w71,w81]

set_option maxRecDepth 16000 in
set_option maxHeartbeats 8000000 in
lemma s1101_bad : bad 6 s1101 := by
  exact ns 6 s1101 (by decide) (by decide +kernel)

def s1102 : List W := [w1,w12,w21,w49,w59,w71,w83]

set_option maxRecDepth 16000 in
set_option maxHeartbeats 8000000 in
lemma s1102_bad : bad 6 s1102 := by
  exact ns 6 s1102 (by decide) (by decide +kernel)

def s1103 : List W := [w1,w12,w27,w49,w59,w71,w81]

set_option maxRecDepth 16000 in
set_option maxHeartbeats 8000000 in
lemma s1103_bad : bad 6 s1103 := by
  exact ns 6 s1103 (by decide) (by decide +kernel)

def s1104 : List W := [w1,w12,w21,w52,w59,w71,w81]

set_option maxRecDepth 16000 in
set_option maxHeartbeats 8000000 in
lemma s1104_bad : bad 6 s1104 := by
  exact ns 6 s1104 (by decide) (by decide +kernel)

def s1105 : List W := [w1,w12,w21,w49,w61,w71,w81]

set_option maxRecDepth 16000 in
set_option maxHeartbeats 8000000 in
lemma s1105_bad : bad 6 s1105 := by
  exact ns 6 s1105 (by decide) (by decide +kernel)

def s1106 : List W := [w1,w12,w21,w49,w59,w73,w81]

set_option maxRecDepth 16000 in
set_option maxHeartbeats 8000000 in
lemma s1106_bad : bad 6 s1106 := by
  exact ns 6 s1106 (by decide) (by decide +kernel)

def s1107 : List W := [w1,w12,w21,w49,w59,w71,w94]

set_option maxRecDepth 16000 in
set_option maxHeartbeats 8000000 in
lemma s1107_bad : bad 6 s1107 := by
  exact ns 6 s1107 (by decide) (by decide +kernel)

def s1108 : List W := [w1,w12,w21,w57,w59,w71,w81]

set_option maxRecDepth 16000 in
set_option maxHeartbeats 8000000 in
lemma s1108_bad : bad 6 s1108 := by
  exact ns 6 s1108 (by decide) (by decide +kernel)

def s1109 : List W := [w1,w12,w21,w49,w66,w71,w81]

set_option maxRecDepth 16000 in
set_option maxHeartbeats 8000000 in
lemma s1109_bad : bad 6 s1109 := by
  exact ns 6 s1109 (by decide) (by decide +kernel)

def s1110 : List W := [w1,w12,w18,w21,w49,w59,w71]

set_option maxRecDepth 16000 in
set_option maxHeartbeats 8000000 in
lemma s1110_bad : bad 6 s1110 := by
  exact ns 6 s1110 (by decide) (by decide +kernel)

def s1111 : List W := [w1,w12,w21,w49,w68,w71,w81]

set_option maxRecDepth 16000 in
set_option maxHeartbeats 8000000 in
lemma s1111_bad : bad 6 s1111 := by
  exact ns 6 s1111 (by decide) (by decide +kernel)

def s1112 : List W := [w1,w12,w21,w49,w59,w71,w98]

set_option maxRecDepth 16000 in
set_option maxHeartbeats 8000000 in
lemma s1112_bad : bad 6 s1112 := by
  exact ns 6 s1112 (by decide) (by decide +kernel)

def s1113 : List W := [w1,w2,w12,w21,w49,w71,w81]

set_option maxRecDepth 16000 in
set_option maxHeartbeats 8000000 in
lemma s1113_bad : bad 6 s1113 := by
  exact ns 6 s1113 (by decide) (by decide +kernel)

def s1114 : List W := [w1,w12,w21,w49,w59,w71,w101]

set_option maxRecDepth 16000 in
set_option maxHeartbeats 8000000 in
lemma s1114_bad : bad 6 s1114 := by
  exact ns 6 s1114 (by decide) (by decide +kernel)

def s1115 : List W := [w1,w12,w21,w49,w59,w71,w105]

set_option maxRecDepth 16000 in
set_option maxHeartbeats 8000000 in
lemma s1115_bad : bad 6 s1115 := by
  exact ns 6 s1115 (by decide) (by decide +kernel)

def s1116 : List W := [w1,w12,w21,w49,w59,w71,w81]

set_option maxRecDepth 16000 in
set_option maxHeartbeats 8000000 in
lemma s1116_bad : bad 7 s1116 := by
  apply np 6 s1116 [s1099,s490,s1100,s1101,s1102,s1103,s1104,s1105,s1106,s1107,s1108,s1109,s1110,s1111,s1112,s1113,s1114,s1115] (by decide) (by decide)
  · decide +kernel
  · simp only [List.forall_mem_cons]
    exact ⟨s1099_bad,s490_bad,s1100_bad,s1101_bad,s1102_bad,s1103_bad,s1104_bad,s1105_bad,s1106_bad,s1107_bad,s1108_bad,s1109_bad,s1110_bad,s1111_bad,s1112_bad,s1113_bad,s1114_bad,s1115_bad,by simp⟩

def s1117 : List W := [w1,w12,w15,w21,w49,w59,w71,w81]

set_option maxRecDepth 16000 in
set_option maxHeartbeats 8000000 in
lemma s1117_bad : bad 7 s1117 := by
  exact ns 7 s1117 (by decide) (by decide +kernel)

def s1118 : List W := [w1,w12,w21,w45,w49,w59,w71,w81]

set_option maxRecDepth 16000 in
set_option maxHeartbeats 8000000 in
lemma s1118_bad : bad 7 s1118 := by
  exact ns 7 s1118 (by decide) (by decide +kernel)

def s1119 : List W := [w1,w21,w45,w49,w53,w59,w71,w81]

set_option maxRecDepth 16000 in
set_option maxHeartbeats 8000000 in
lemma s1119_bad : bad 7 s1119 := by
  exact ns 7 s1119 (by decide) (by decide +kernel)

def s1120 : List W := [w1,w21,w45,w49,w59,w63,w71,w81]

set_option maxRecDepth 16000 in
set_option maxHeartbeats 8000000 in
lemma s1120_bad : bad 7 s1120 := by
  exact ns 7 s1120 (by decide) (by decide +kernel)

def s1121 : List W := [w1,w15,w21,w45,w49,w66,w71,w81]

set_option maxRecDepth 16000 in
set_option maxHeartbeats 8000000 in
lemma s1121_bad : bad 7 s1121 := by
  exact ns 7 s1121 (by decide) (by decide +kernel)

def s1122 : List W := [w1,w15,w21,w49,w59,w71,w95]

set_option maxRecDepth 16000 in
set_option maxHeartbeats 8000000 in
lemma s1122_bad : bad 7 s1122 := by
  exact ns 7 s1122 (by decide) (by decide +kernel)

def s1123 : List W := [w1,w15,w21,w45,w49,w59,w71,w95]

set_option maxRecDepth 16000 in
set_option maxHeartbeats 8000000 in
lemma s1123_bad : bad 7 s1123 := by
  exact ns 7 s1123 (by decide) (by decide +kernel)

def s1124 : List W := [w1,w15,w21,w49,w59,w71,w81,w95]

set_option maxRecDepth 16000 in
set_option maxHeartbeats 8000000 in
lemma s1124_bad : bad 7 s1124 := by
  exact ns 7 s1124 (by decide) (by decide +kernel)

def s1125 : List W := [w1,w15,w21,w45,w49,w68,w71,w81]

set_option maxRecDepth 16000 in
set_option maxHeartbeats 8000000 in
lemma s1125_bad : bad 7 s1125 := by
  exact ns 7 s1125 (by decide) (by decide +kernel)

def s1126 : List W := [w1,w15,w21,w45,w49,w59,w71,w98]

set_option maxRecDepth 16000 in
set_option maxHeartbeats 8000000 in
lemma s1126_bad : bad 7 s1126 := by
  exact ns 7 s1126 (by decide) (by decide +kernel)

def s1127 : List W := [w1,w15,w21,w45,w49,w59,w71,w101]

set_option maxRecDepth 16000 in
set_option maxHeartbeats 8000000 in
lemma s1127_bad : bad 7 s1127 := by
  exact ns 7 s1127 (by decide) (by decide +kernel)

def s1128 : List W := [w1,w15,w21,w45,w49,w59,w71,w105]

set_option maxRecDepth 16000 in
set_option maxHeartbeats 8000000 in
lemma s1128_bad : bad 7 s1128 := by
  exact ns 7 s1128 (by decide) (by decide +kernel)

def s1129 : List W := [w1,w15,w21,w45,w49,w59,w71,w81]

set_option maxRecDepth 16000 in
set_option maxHeartbeats 8000000 in
lemma s1129_bad : bad 8 s1129 := by
  apply np 7 s1129 [s220,s444,s561,s1097,s1098,s1074,s1116,s1117,s1118,s1119,s1120,s1084,s1121,s1095,s1122,s1123,s1124,s1125,s1126,s1055,s1127,s1128] (by decide) (by decide)
  · decide +kernel
  · simp only [List.forall_mem_cons]
    exact ⟨s220_bad,s444_bad,s561_bad,s1097_bad,s1098_bad,s1074_bad,s1116_bad,s1117_bad,s1118_bad,s1119_bad,s1120_bad,s1084_bad,s1121_bad,s1095_bad,s1122_bad,s1123_bad,s1124_bad,s1125_bad,s1126_bad,s1055_bad,s1127_bad,s1128_bad,by simp⟩

def s1130 : List W := [w1,w15,w21,w31,w45,w49,w59,w71,w81]

set_option maxRecDepth 16000 in
set_option maxHeartbeats 8000000 in
lemma s1130_bad : bad 8 s1130 := by
  exact ns 8 s1130 (by decide) (by decide +kernel)

def s1131 : List W := [w1,w15,w21,w38,w45,w49,w59,w71,w81]

set_option maxRecDepth 16000 in
set_option maxHeartbeats 8000000 in
lemma s1131_bad : bad 8 s1131 := by
  exact ns 8 s1131 (by decide) (by decide +kernel)

def s1132 : List W := [w1,w15,w21,w39,w49,w59,w71,w87]

set_option maxRecDepth 16000 in
set_option maxHeartbeats 8000000 in
lemma s1132_bad : bad 7 s1132 := by
  exact ns 7 s1132 (by decide) (by decide +kernel)

def s1133 : List W := [w1,w15,w21,w38,w49,w60,w71,w87]

set_option maxRecDepth 16000 in
set_option maxHeartbeats 8000000 in
lemma s1133_bad : bad 7 s1133 := by
  exact ns 7 s1133 (by decide) (by decide +kernel)

def s1134 : List W := [w15,w21,w38,w49,w59,w60,w71,w87]

set_option maxRecDepth 16000 in
set_option maxHeartbeats 8000000 in
lemma s1134_bad : bad 7 s1134 := by
  exact ns 7 s1134 (by decide) (by decide +kernel)

def s1135 : List W := [w1,w15,w21,w38,w49,w59,w71,w88]

set_option maxRecDepth 16000 in
set_option maxHeartbeats 8000000 in
lemma s1135_bad : bad 7 s1135 := by
  exact ns 7 s1135 (by decide) (by decide +kernel)

def s1136 : List W := [w1,w9,w15,w21,w49,w59,w71,w87]

set_option maxRecDepth 16000 in
set_option maxHeartbeats 8000000 in
lemma s1136_bad : bad 7 s1136 := by
  exact ns 7 s1136 (by decide) (by decide +kernel)

def s1137 : List W := [w1,w15,w21,w38,w49,w66,w71,w87]

set_option maxRecDepth 16000 in
set_option maxHeartbeats 8000000 in
lemma s1137_bad : bad 7 s1137 := by
  exact ns 7 s1137 (by decide) (by decide +kernel)

def s1138 : List W := [w1,w15,w21,w38,w49,w59,w71,w95]

set_option maxRecDepth 16000 in
set_option maxHeartbeats 8000000 in
lemma s1138_bad : bad 7 s1138 := by
  exact ns 7 s1138 (by decide) (by decide +kernel)

def s1139 : List W := [w1,w15,w21,w49,w59,w71,w87,w95]

set_option maxRecDepth 16000 in
set_option maxHeartbeats 8000000 in
lemma s1139_bad : bad 7 s1139 := by
  exact ns 7 s1139 (by decide) (by decide +kernel)

def s1140 : List W := [w1,w15,w21,w38,w49,w68,w71,w87]

set_option maxRecDepth 16000 in
set_option maxHeartbeats 8000000 in
lemma s1140_bad : bad 7 s1140 := by
  exact ns 7 s1140 (by decide) (by decide +kernel)

def s1141 : List W := [w1,w15,w21,w38,w49,w59,w71,w87]

set_option maxRecDepth 16000 in
set_option maxHeartbeats 8000000 in
lemma s1141_bad : bad 8 s1141 := by
  apply np 7 s1141 [s1132,s447,s1133,s1134,s1135,s1075,s1136,s1085,s1137,s1122,s1138,s1139,s1140,s1063] (by decide) (by decide)
  · decide +kernel
  · simp only [List.forall_mem_cons]
    exact ⟨s1132_bad,s447_bad,s1133_bad,s1134_bad,s1135_bad,s1075_bad,s1136_bad,s1085_bad,s1137_bad,s1122_bad,s1138_bad,s1139_bad,s1140_bad,s1063_bad,by simp⟩

def s1142 : List W := [w1,w15,w21,w31,w38,w49,w59,w71,w87]

set_option maxRecDepth 16000 in
set_option maxHeartbeats 8000000 in
lemma s1142_bad : bad 8 s1142 := by
  exact ns 8 s1142 (by decide) (by decide +kernel)

def s1143 : List W := [w1,w15,w21,w38,w49,w59,w71,w81,w87]

set_option maxRecDepth 16000 in
set_option maxHeartbeats 8000000 in
lemma s1143_bad : bad 8 s1143 := by
  exact ns 8 s1143 (by decide) (by decide +kernel)

def s1144 : List W := [w1,w15,w21,w32,w49,w59,w71,w91]

set_option maxRecDepth 16000 in
set_option maxHeartbeats 8000000 in
lemma s1144_bad : bad 7 s1144 := by
  exact ns 7 s1144 (by decide) (by decide +kernel)

def s1145 : List W := [w1,w15,w21,w31,w49,w60,w71,w91]

set_option maxRecDepth 16000 in
set_option maxHeartbeats 8000000 in
lemma s1145_bad : bad 7 s1145 := by
  exact ns 7 s1145 (by decide) (by decide +kernel)

def s1146 : List W := [w15,w21,w31,w49,w59,w60,w71,w91]

set_option maxRecDepth 16000 in
set_option maxHeartbeats 8000000 in
lemma s1146_bad : bad 7 s1146 := by
  exact ns 7 s1146 (by decide) (by decide +kernel)

def s1147 : List W := [w1,w15,w21,w31,w49,w59,w71,w92]

set_option maxRecDepth 16000 in
set_option maxHeartbeats 8000000 in
lemma s1147_bad : bad 7 s1147 := by
  exact ns 7 s1147 (by decide) (by decide +kernel)

def s1148 : List W := [w1,w6,w15,w21,w49,w59,w71,w91]

set_option maxRecDepth 16000 in
set_option maxHeartbeats 8000000 in
lemma s1148_bad : bad 7 s1148 := by
  exact ns 7 s1148 (by decide) (by decide +kernel)

def s1149 : List W := [w1,w15,w21,w31,w49,w66,w71,w91]

set_option maxRecDepth 16000 in
set_option maxHeartbeats 8000000 in
lemma s1149_bad : bad 7 s1149 := by
  exact ns 7 s1149 (by decide) (by decide +kernel)

def s1150 : List W := [w1,w15,w21,w31,w49,w59,w71,w95]

set_option maxRecDepth 16000 in
set_option maxHeartbeats 8000000 in
lemma s1150_bad : bad 7 s1150 := by
  exact ns 7 s1150 (by decide) (by decide +kernel)

def s1151 : List W := [w1,w15,w21,w49,w59,w71,w91,w95]

set_option maxRecDepth 16000 in
set_option maxHeartbeats 8000000 in
lemma s1151_bad : bad 7 s1151 := by
  exact ns 7 s1151 (by decide) (by decide +kernel)

def s1152 : List W := [w1,w15,w21,w31,w49,w68,w71,w91]

set_option maxRecDepth 16000 in
set_option maxHeartbeats 8000000 in
lemma s1152_bad : bad 7 s1152 := by
  exact ns 7 s1152 (by decide) (by decide +kernel)

def s1153 : List W := [w1,w15,w21,w31,w49,w59,w71,w91]

set_option maxRecDepth 16000 in
set_option maxHeartbeats 8000000 in
lemma s1153_bad : bad 8 s1153 := by
  apply np 7 s1153 [s1144,s450,s1145,s1146,s1147,s1076,s1148,s1086,s1149,s1122,s1150,s1151,s1152,s1066] (by decide) (by decide)
  · decide +kernel
  · simp only [List.forall_mem_cons]
    exact ⟨s1144_bad,s450_bad,s1145_bad,s1146_bad,s1147_bad,s1076_bad,s1148_bad,s1086_bad,s1149_bad,s1122_bad,s1150_bad,s1151_bad,s1152_bad,s1066_bad,by simp⟩

def s1154 : List W := [w1,w15,w21,w31,w38,w49,w59,w71,w91]

set_option maxRecDepth 16000 in
set_option maxHeartbeats 8000000 in
lemma s1154_bad : bad 8 s1154 := by
  exact ns 8 s1154 (by decide) (by decide +kernel)

def s1155 : List W := [w1,w15,w21,w31,w49,w59,w71,w81,w91]

set_option maxRecDepth 16000 in
set_option maxHeartbeats 8000000 in
lemma s1155_bad : bad 8 s1155 := by
  exact ns 8 s1155 (by decide) (by decide +kernel)

def s1156 : List W := [w1,w15,w21,w31,w38,w49,w68,w71,w81]

set_option maxRecDepth 16000 in
set_option maxHeartbeats 8000000 in
lemma s1156_bad : bad 8 s1156 := by
  exact ns 8 s1156 (by decide) (by decide +kernel)

def s1157 : List W := [w1,w15,w21,w31,w38,w49,w59,w71,w98]

set_option maxRecDepth 16000 in
set_option maxHeartbeats 8000000 in
lemma s1157_bad : bad 8 s1157 := by
  exact ns 8 s1157 (by decide) (by decide +kernel)

def s1158 : List W := [w1,w15,w21,w31,w38,w49,w59,w71,w101]

set_option maxRecDepth 16000 in
set_option maxHeartbeats 8000000 in
lemma s1158_bad : bad 8 s1158 := by
  exact ns 8 s1158 (by decide) (by decide +kernel)

def s1159 : List W := [w1,w15,w21,w31,w38,w49,w59,w71,w105]

set_option maxRecDepth 16000 in
set_option maxHeartbeats 8000000 in
lemma s1159_bad : bad 8 s1159 := by
  exact ns 8 s1159 (by decide) (by decide +kernel)

def s1160 : List W := [w1,w15,w21,w31,w38,w49,w59,w71,w81]

set_option maxRecDepth 16000 in
set_option maxHeartbeats 8000000 in
lemma s1160_bad : bad 9 s1160 := by
  apply np 8 s1160 [s214,s416,s456,s556,s578,s5,s1077,s1078,s1079,s1080,s1081,s1087,s1088,s1096,s1129,s1130,s1131,s1141,s1142,s1143,s1153,s1154,s1155,s1156,s1157,s1040,s1158,s1159] (by decide) (by decide)
  · decide +kernel
  · simp only [List.forall_mem_cons]
    exact ⟨s214_bad,s416_bad,s456_bad,s556_bad,s578_bad,s5_bad,s1077_bad,s1078_bad,s1079_bad,s1080_bad,s1081_bad,s1087_bad,s1088_bad,s1096_bad,s1129_bad,s1130_bad,s1131_bad,s1141_bad,s1142_bad,s1143_bad,s1153_bad,s1154_bad,s1155_bad,s1156_bad,s1157_bad,s1040_bad,s1158_bad,s1159_bad,by simp⟩

def s1161 : List W := [w1,w4,w28,w31,w38,w49,w59,w71,w81]

set_option maxRecDepth 16000 in
set_option maxHeartbeats 8000000 in
lemma s1161_bad : bad 8 s1161 := by
  exact ns 8 s1161 (by decide) (by decide +kernel)

def s1162 : List W := [w1,w4,w21,w31,w38,w53,w59,w71,w81]

set_option maxRecDepth 16000 in
set_option maxHeartbeats 8000000 in
lemma s1162_bad : bad 8 s1162 := by
  exact ns 8 s1162 (by decide) (by decide +kernel)

def s1163 : List W := [w1,w4,w21,w31,w38,w49,w63,w71,w81]

set_option maxRecDepth 16000 in
set_option maxHeartbeats 8000000 in
lemma s1163_bad : bad 8 s1163 := by
  exact ns 8 s1163 (by decide) (by decide +kernel)

def s1164 : List W := [w1,w15,w21,w45,w49,w59,w71,w85]

set_option maxRecDepth 16000 in
set_option maxHeartbeats 8000000 in
lemma s1164_bad : bad 7 s1164 := by
  exact ns 7 s1164 (by decide) (by decide +kernel)

def s1165 : List W := [w1,w4,w28,w45,w49,w59,w71,w81]

set_option maxRecDepth 16000 in
set_option maxHeartbeats 8000000 in
lemma s1165_bad : bad 7 s1165 := by
  exact ns 7 s1165 (by decide) (by decide +kernel)

def s1166 : List W := [w1,w4,w12,w21,w49,w59,w71,w81]

set_option maxRecDepth 16000 in
set_option maxHeartbeats 8000000 in
lemma s1166_bad : bad 7 s1166 := by
  exact ns 7 s1166 (by decide) (by decide +kernel)

def s1167 : List W := [w1,w4,w21,w45,w53,w59,w71,w81]

set_option maxRecDepth 16000 in
set_option maxHeartbeats 8000000 in
lemma s1167_bad : bad 7 s1167 := by
  exact ns 7 s1167 (by decide) (by decide +kernel)

def s1168 : List W := [w1,w4,w21,w45,w49,w63,w71,w81]

set_option maxRecDepth 16000 in
set_option maxHeartbeats 8000000 in
lemma s1168_bad : bad 7 s1168 := by
  exact ns 7 s1168 (by decide) (by decide +kernel)

def s1169 : List W := [w1,w4,w15,w21,w49,w59,w71,w95]

set_option maxRecDepth 16000 in
set_option maxHeartbeats 8000000 in
lemma s1169_bad : bad 7 s1169 := by
  exact ns 7 s1169 (by decide) (by decide +kernel)

def s1170 : List W := [w1,w4,w15,w21,w45,w59,w71,w98]

set_option maxRecDepth 16000 in
set_option maxHeartbeats 8000000 in
lemma s1170_bad : bad 7 s1170 := by
  exact ns 7 s1170 (by decide) (by decide +kernel)

def s1171 : List W := [w1,w4,w15,w21,w45,w49,w71,w101]

set_option maxRecDepth 16000 in
set_option maxHeartbeats 8000000 in
lemma s1171_bad : bad 7 s1171 := by
  exact ns 7 s1171 (by decide) (by decide +kernel)

def s1172 : List W := [w1,w4,w15,w21,w45,w49,w59,w105]

set_option maxRecDepth 16000 in
set_option maxHeartbeats 8000000 in
lemma s1172_bad : bad 7 s1172 := by
  exact ns 7 s1172 (by decide) (by decide +kernel)

def s1173 : List W := [w1,w4,w15,w21,w45,w49,w59,w71,w81]

set_option maxRecDepth 16000 in
set_option maxHeartbeats 8000000 in
lemma s1173_bad : bad 8 s1173 := by
  apply np 7 s1173 [s486,s837,s1055,s1164,s1165,s1166,s1167,s1168,s1169,s1170,s1171,s1172] (by decide) (by decide)
  · decide +kernel
  · simp only [List.forall_mem_cons]
    exact ⟨s486_bad,s837_bad,s1055_bad,s1164_bad,s1165_bad,s1166_bad,s1167_bad,s1168_bad,s1169_bad,s1170_bad,s1171_bad,s1172_bad,by simp⟩

def s1174 : List W := [w1,w4,w15,w21,w38,w49,w59,w71,w87]

set_option maxRecDepth 16000 in
set_option maxHeartbeats 8000000 in
lemma s1174_bad : bad 8 s1174 := by
  exact ns 8 s1174 (by decide) (by decide +kernel)

def s1175 : List W := [w1,w4,w15,w21,w31,w49,w59,w71,w91]

set_option maxRecDepth 16000 in
set_option maxHeartbeats 8000000 in
lemma s1175_bad : bad 8 s1175 := by
  exact ns 8 s1175 (by decide) (by decide +kernel)

def s1176 : List W := [w1,w4,w15,w21,w31,w38,w59,w71,w98]

set_option maxRecDepth 16000 in
set_option maxHeartbeats 8000000 in
lemma s1176_bad : bad 8 s1176 := by
  exact ns 8 s1176 (by decide) (by decide +kernel)

def s1177 : List W := [w1,w4,w15,w21,w31,w38,w49,w71,w101]

set_option maxRecDepth 16000 in
set_option maxHeartbeats 8000000 in
lemma s1177_bad : bad 8 s1177 := by
  exact ns 8 s1177 (by decide) (by decide +kernel)

def s1178 : List W := [w1,w4,w15,w21,w31,w38,w49,w59,w71,w81]

set_option maxRecDepth 16000 in
set_option maxHeartbeats 8000000 in
lemma s1178_bad : bad 9 s1178 := by
  apply np 8 s1178 [s457,s833,s994,s1040,s662,s1161,s1162,s1163,s1173,s1174,s1175,s1176,s1177,s670] (by decide) (by decide)
  · decide +kernel
  · simp only [List.forall_mem_cons]
    exact ⟨s457_bad,s833_bad,s994_bad,s1040_bad,s662_bad,s1161_bad,s1162_bad,s1163_bad,s1173_bad,s1174_bad,s1175_bad,s1176_bad,s1177_bad,s670_bad,by simp⟩

def s1179 : List W := [w1,w21,w31,w38,w49,w59,w71,w74,w81]

set_option maxRecDepth 16000 in
set_option maxHeartbeats 8000000 in
lemma s1179_bad : bad 8 s1179 := by
  exact ns 8 s1179 (by decide) (by decide +kernel)

def s1180 : List W := [w1,w15,w21,w45,w49,w59,w70,w71,w81]

set_option maxRecDepth 16000 in
set_option maxHeartbeats 8000000 in
lemma s1180_bad : bad 8 s1180 := by
  exact ns 8 s1180 (by decide) (by decide +kernel)

def s1181 : List W := [w1,w15,w21,w38,w49,w59,w70,w71,w87]

set_option maxRecDepth 16000 in
set_option maxHeartbeats 8000000 in
lemma s1181_bad : bad 8 s1181 := by
  exact ns 8 s1181 (by decide) (by decide +kernel)

def s1182 : List W := [w1,w15,w21,w31,w49,w59,w70,w71,w91]

set_option maxRecDepth 16000 in
set_option maxHeartbeats 8000000 in
lemma s1182_bad : bad 8 s1182 := by
  exact ns 8 s1182 (by decide) (by decide +kernel)

def s1183 : List W := [w1,w15,w21,w31,w38,w49,w59,w71,w104]

set_option maxRecDepth 16000 in
set_option maxHeartbeats 8000000 in
lemma s1183_bad : bad 8 s1183 := by
  exact ns 8 s1183 (by decide) (by decide +kernel)

def s1184 : List W := [w1,w15,w21,w31,w38,w49,w59,w70,w71,w81]

set_option maxRecDepth 16000 in
set_option maxHeartbeats 8000000 in
lemma s1184_bad : bad 9 s1184 := by
  apply np 8 s1184 [s49,s280,s458,s1179,s1180,s1181,s1182,s1183] (by decide) (by decide)
  · decide +kernel
  · simp only [List.forall_mem_cons]
    exact ⟨s49_bad,s280_bad,s458_bad,s1179_bad,s1180_bad,s1181_bad,s1182_bad,s1183_bad,by simp⟩

def s1185 : List W := [w1,w4,w6,w28,w38,w49,w59,w70,w81]

set_option maxRecDepth 16000 in
set_option maxHeartbeats 8000000 in
lemma s1185_bad : bad 8 s1185 := by
  exact ns 8 s1185 (by decide) (by decide +kernel)

def s1186 : List W := [w1,w4,w9,w28,w31,w49,w59,w70,w81]

set_option maxRecDepth 16000 in
set_option maxHeartbeats 8000000 in
lemma s1186_bad : bad 8 s1186 := by
  exact ns 8 s1186 (by decide) (by decide +kernel)

def s1187 : List W := [w1,w4,w31,w38,w58,w67,w70,w81]

set_option maxRecDepth 16000 in
set_option maxHeartbeats 8000000 in
lemma s1187_bad : bad 7 s1187 := by
  exact ns 7 s1187 (by decide) (by decide +kernel)

def s1188 : List W := [w1,w4,w31,w38,w58,w59,w78,w81]

set_option maxRecDepth 16000 in
set_option maxHeartbeats 8000000 in
lemma s1188_bad : bad 7 s1188 := by
  exact ns 7 s1188 (by decide) (by decide +kernel)

def s1189 : List W := [w1,w4,w18,w31,w38,w58,w59,w70]

set_option maxRecDepth 16000 in
set_option maxHeartbeats 8000000 in
lemma s1189_bad : bad 7 s1189 := by
  exact ns 7 s1189 (by decide) (by decide +kernel)

def s1190 : List W := [w1,w4,w28,w45,w58,w59,w70,w81]

set_option maxRecDepth 16000 in
set_option maxHeartbeats 8000000 in
lemma s1190_bad : bad 7 s1190 := by
  exact ns 7 s1190 (by decide) (by decide +kernel)

def s1191 : List W := [w1,w4,w28,w38,w58,w59,w70,w87]

set_option maxRecDepth 16000 in
set_option maxHeartbeats 8000000 in
lemma s1191_bad : bad 7 s1191 := by
  exact ns 7 s1191 (by decide) (by decide +kernel)

def s1192 : List W := [w1,w4,w28,w31,w58,w59,w70,w91]

set_option maxRecDepth 16000 in
set_option maxHeartbeats 8000000 in
lemma s1192_bad : bad 7 s1192 := by
  exact ns 7 s1192 (by decide) (by decide +kernel)

def s1193 : List W := [w1,w4,w28,w31,w38,w58,w59,w70,w81]

set_option maxRecDepth 16000 in
set_option maxHeartbeats 8000000 in
lemma s1193_bad : bad 8 s1193 := by
  apply np 7 s1193 [s55,s286,s676,s866,s1187,s1188,s1189,s1190,s1191,s1192] (by decide) (by decide)
  · decide +kernel
  · simp only [List.forall_mem_cons]
    exact ⟨s55_bad,s286_bad,s676_bad,s866_bad,s1187_bad,s1188_bad,s1189_bad,s1190_bad,s1191_bad,s1192_bad,by simp⟩

def s1194 : List W := [w1,w4,w31,w38,w49,w67,w78,w81]

set_option maxRecDepth 16000 in
set_option maxHeartbeats 8000000 in
lemma s1194_bad : bad 7 s1194 := by
  exact ns 7 s1194 (by decide) (by decide +kernel)

def s1195 : List W := [w1,w4,w28,w45,w49,w67,w70,w81]

set_option maxRecDepth 16000 in
set_option maxHeartbeats 8000000 in
lemma s1195_bad : bad 7 s1195 := by
  exact ns 7 s1195 (by decide) (by decide +kernel)

def s1196 : List W := [w1,w4,w28,w38,w49,w67,w70,w87]

set_option maxRecDepth 16000 in
set_option maxHeartbeats 8000000 in
lemma s1196_bad : bad 7 s1196 := by
  exact ns 7 s1196 (by decide) (by decide +kernel)

def s1197 : List W := [w1,w4,w28,w31,w49,w67,w70,w91]

set_option maxRecDepth 16000 in
set_option maxHeartbeats 8000000 in
lemma s1197_bad : bad 7 s1197 := by
  exact ns 7 s1197 (by decide) (by decide +kernel)

def s1198 : List W := [w1,w4,w28,w31,w38,w49,w67,w70,w81]

set_option maxRecDepth 16000 in
set_option maxHeartbeats 8000000 in
lemma s1198_bad : bad 8 s1198 := by
  apply np 7 s1198 [s56,s287,s677,s867,s1187,s1194,s1195,s1196,s1197] (by decide) (by decide)
  · decide +kernel
  · simp only [List.forall_mem_cons]
    exact ⟨s56_bad,s287_bad,s677_bad,s867_bad,s1187_bad,s1194_bad,s1195_bad,s1196_bad,s1197_bad,by simp⟩

def s1199 : List W := [w1,w4,w28,w45,w49,w59,w78,w81]

set_option maxRecDepth 16000 in
set_option maxHeartbeats 8000000 in
lemma s1199_bad : bad 7 s1199 := by
  exact ns 7 s1199 (by decide) (by decide +kernel)

def s1200 : List W := [w1,w4,w28,w38,w49,w59,w78,w87]

set_option maxRecDepth 16000 in
set_option maxHeartbeats 8000000 in
lemma s1200_bad : bad 7 s1200 := by
  exact ns 7 s1200 (by decide) (by decide +kernel)

def s1201 : List W := [w1,w4,w28,w31,w49,w59,w78,w91]

set_option maxRecDepth 16000 in
set_option maxHeartbeats 8000000 in
lemma s1201_bad : bad 7 s1201 := by
  exact ns 7 s1201 (by decide) (by decide +kernel)

def s1202 : List W := [w1,w4,w28,w31,w38,w49,w59,w78,w81]

set_option maxRecDepth 16000 in
set_option maxHeartbeats 8000000 in
lemma s1202_bad : bad 8 s1202 := by
  apply np 7 s1202 [s57,s288,s678,s868,s1188,s1194,s1199,s1200,s1201] (by decide) (by decide)
  · decide +kernel
  · simp only [List.forall_mem_cons]
    exact ⟨s57_bad,s288_bad,s678_bad,s868_bad,s1188_bad,s1194_bad,s1199_bad,s1200_bad,s1201_bad,by simp⟩

def s1203 : List W := [w4,w19,w28,w31,w38,w49,w59,w70]

set_option maxRecDepth 16000 in
set_option maxHeartbeats 8000000 in
lemma s1203_bad : bad 7 s1203 := by
  exact ns 7 s1203 (by decide) (by decide +kernel)

def s1204 : List W := [w1,w20,w28,w31,w38,w49,w59,w70]

set_option maxRecDepth 16000 in
set_option maxHeartbeats 8000000 in
lemma s1204_bad : bad 7 s1204 := by
  exact ns 7 s1204 (by decide) (by decide +kernel)

def s1205 : List W := [w1,w4,w28,w35,w38,w49,w59,w70]

set_option maxRecDepth 16000 in
set_option maxHeartbeats 8000000 in
lemma s1205_bad : bad 7 s1205 := by
  exact ns 7 s1205 (by decide) (by decide +kernel)

def s1206 : List W := [w1,w4,w28,w31,w42,w49,w59,w70]

set_option maxRecDepth 16000 in
set_option maxHeartbeats 8000000 in
lemma s1206_bad : bad 7 s1206 := by
  exact ns 7 s1206 (by decide) (by decide +kernel)

def s1207 : List W := [w1,w4,w18,w28,w45,w49,w59,w70]

set_option maxRecDepth 16000 in
set_option maxHeartbeats 8000000 in
lemma s1207_bad : bad 7 s1207 := by
  exact ns 7 s1207 (by decide) (by decide +kernel)

def s1208 : List W := [w1,w4,w18,w28,w31,w38,w49,w59,w70]

set_option maxRecDepth 16000 in
set_option maxHeartbeats 8000000 in
lemma s1208_bad : bad 8 s1208 := by
  apply np 7 s1208 [s1203,s58,s289,s1204,s679,s869,s1205,s1206,s1189,s1207] (by decide) (by decide)
  · decide +kernel
  · simp only [List.forall_mem_cons]
    exact ⟨s1203_bad,s58_bad,s289_bad,s1204_bad,s679_bad,s869_bad,s1205_bad,s1206_bad,s1189_bad,s1207_bad,by simp⟩

def s1209 : List W := [w4,w28,w45,w46,w49,w59,w70,w81]

set_option maxRecDepth 16000 in
set_option maxHeartbeats 8000000 in
lemma s1209_bad : bad 7 s1209 := by
  exact ns 7 s1209 (by decide) (by decide +kernel)

def s1210 : List W := [w1,w4,w28,w45,w49,w59,w70,w83]

set_option maxRecDepth 16000 in
set_option maxHeartbeats 8000000 in
lemma s1210_bad : bad 7 s1210 := by
  exact ns 7 s1210 (by decide) (by decide +kernel)

def s1211 : List W := [w1,w28,w45,w47,w49,w59,w70,w81]

set_option maxRecDepth 16000 in
set_option maxHeartbeats 8000000 in
lemma s1211_bad : bad 7 s1211 := by
  exact ns 7 s1211 (by decide) (by decide +kernel)

def s1212 : List W := [w1,w4,w28,w45,w49,w59,w70,w85]

set_option maxRecDepth 16000 in
set_option maxHeartbeats 8000000 in
lemma s1212_bad : bad 7 s1212 := by
  exact ns 7 s1212 (by decide) (by decide +kernel)

def s1213 : List W := [w1,w4,w12,w28,w49,w59,w70,w81]

set_option maxRecDepth 16000 in
set_option maxHeartbeats 8000000 in
lemma s1213_bad : bad 7 s1213 := by
  exact ns 7 s1213 (by decide) (by decide +kernel)

def s1214 : List W := [w1,w4,w28,w49,w59,w70,w95]

set_option maxRecDepth 16000 in
set_option maxHeartbeats 8000000 in
lemma s1214_bad : bad 7 s1214 := by
  exact ns 7 s1214 (by decide) (by decide +kernel)

def s1215 : List W := [w1,w4,w28,w45,w49,w59,w70,w95]

set_option maxRecDepth 16000 in
set_option maxHeartbeats 8000000 in
lemma s1215_bad : bad 7 s1215 := by
  exact ns 7 s1215 (by decide) (by decide +kernel)

def s1216 : List W := [w1,w4,w28,w49,w59,w70,w81,w95]

set_option maxRecDepth 16000 in
set_option maxHeartbeats 8000000 in
lemma s1216_bad : bad 7 s1216 := by
  exact ns 7 s1216 (by decide) (by decide +kernel)

def s1217 : List W := [w1,w4,w28,w45,w49,w68,w70,w81]

set_option maxRecDepth 16000 in
set_option maxHeartbeats 8000000 in
lemma s1217_bad : bad 7 s1217 := by
  exact ns 7 s1217 (by decide) (by decide +kernel)

def s1218 : List W := [w1,w4,w28,w45,w49,w59,w79,w81]

set_option maxRecDepth 16000 in
set_option maxHeartbeats 8000000 in
lemma s1218_bad : bad 7 s1218 := by
  exact ns 7 s1218 (by decide) (by decide +kernel)

def s1219 : List W := [w1,w4,w28,w45,w59,w70,w81,w98]

set_option maxRecDepth 16000 in
set_option maxHeartbeats 8000000 in
lemma s1219_bad : bad 7 s1219 := by
  exact ns 7 s1219 (by decide) (by decide +kernel)

def s1220 : List W := [w1,w4,w28,w45,w49,w70,w81,w101]

set_option maxRecDepth 16000 in
set_option maxHeartbeats 8000000 in
lemma s1220_bad : bad 7 s1220 := by
  exact ns 7 s1220 (by decide) (by decide +kernel)

def s1221 : List W := [w1,w4,w28,w45,w49,w59,w81,w104]

set_option maxRecDepth 16000 in
set_option maxHeartbeats 8000000 in
lemma s1221_bad : bad 7 s1221 := by
  exact ns 7 s1221 (by decide) (by decide +kernel)

def s1222 : List W := [w1,w4,w28,w45,w49,w59,w70,w81]

set_option maxRecDepth 16000 in
set_option maxHeartbeats 8000000 in
lemma s1222_bad : bad 8 s1222 := by
  apply np 7 s1222 [s59,s221,s1209,s562,s634,s1210,s680,s839,s1211,s1043,s1165,s1212,s1213,s1190,s1195,s1199,s1207,s1214,s1215,s1216,s1217,s1218,s1219,s1220,s1221] (by decide) (by decide)
  · decide +kernel
  · simp only [List.forall_mem_cons]
    exact ⟨s59_bad,s221_bad,s1209_bad,s562_bad,s634_bad,s1210_bad,s680_bad,s839_bad,s1211_bad,s1043_bad,s1165_bad,s1212_bad,s1213_bad,s1190_bad,s1195_bad,s1199_bad,s1207_bad,s1214_bad,s1215_bad,s1216_bad,s1217_bad,s1218_bad,s1219_bad,s1220_bad,s1221_bad,by simp⟩

def s1223 : List W := [w1,w4,w28,w31,w45,w49,w59,w70,w81]

set_option maxRecDepth 16000 in
set_option maxHeartbeats 8000000 in
lemma s1223_bad : bad 8 s1223 := by
  exact ns 8 s1223 (by decide) (by decide +kernel)

def s1224 : List W := [w1,w4,w28,w38,w45,w49,w59,w70,w81]

set_option maxRecDepth 16000 in
set_option maxHeartbeats 8000000 in
lemma s1224_bad : bad 8 s1224 := by
  exact ns 8 s1224 (by decide) (by decide +kernel)

def s1225 : List W := [w1,w4,w28,w39,w49,w59,w70,w87]

set_option maxRecDepth 16000 in
set_option maxHeartbeats 8000000 in
lemma s1225_bad : bad 7 s1225 := by
  exact ns 7 s1225 (by decide) (by decide +kernel)

def s1226 : List W := [w4,w28,w38,w39,w49,w59,w70,w87]

set_option maxRecDepth 16000 in
set_option maxHeartbeats 8000000 in
lemma s1226_bad : bad 7 s1226 := by
  exact ns 7 s1226 (by decide) (by decide +kernel)

def s1227 : List W := [w1,w4,w28,w38,w49,w60,w70,w87]

set_option maxRecDepth 16000 in
set_option maxHeartbeats 8000000 in
lemma s1227_bad : bad 7 s1227 := by
  exact ns 7 s1227 (by decide) (by decide +kernel)

def s1228 : List W := [w1,w4,w28,w38,w49,w59,w70,w88]

set_option maxRecDepth 16000 in
set_option maxHeartbeats 8000000 in
lemma s1228_bad : bad 7 s1228 := by
  exact ns 7 s1228 (by decide) (by decide +kernel)

def s1229 : List W := [w1,w4,w28,w40,w49,w59,w70,w87]

set_option maxRecDepth 16000 in
set_option maxHeartbeats 8000000 in
lemma s1229_bad : bad 7 s1229 := by
  exact ns 7 s1229 (by decide) (by decide +kernel)

def s1230 : List W := [w1,w28,w38,w40,w49,w59,w70,w87]

set_option maxRecDepth 16000 in
set_option maxHeartbeats 8000000 in
lemma s1230_bad : bad 7 s1230 := by
  exact ns 7 s1230 (by decide) (by decide +kernel)

def s1231 : List W := [w1,w4,w28,w38,w49,w59,w71,w87]

set_option maxRecDepth 16000 in
set_option maxHeartbeats 8000000 in
lemma s1231_bad : bad 7 s1231 := by
  exact ns 7 s1231 (by decide) (by decide +kernel)

def s1232 : List W := [w1,w4,w28,w38,w49,w59,w70,w89]

set_option maxRecDepth 16000 in
set_option maxHeartbeats 8000000 in
lemma s1232_bad : bad 7 s1232 := by
  exact ns 7 s1232 (by decide) (by decide +kernel)

def s1233 : List W := [w1,w4,w9,w28,w49,w59,w70,w87]

set_option maxRecDepth 16000 in
set_option maxHeartbeats 8000000 in
lemma s1233_bad : bad 7 s1233 := by
  exact ns 7 s1233 (by decide) (by decide +kernel)

def s1234 : List W := [w1,w4,w24,w28,w38,w49,w59,w70]

set_option maxRecDepth 16000 in
set_option maxHeartbeats 8000000 in
lemma s1234_bad : bad 7 s1234 := by
  exact ns 7 s1234 (by decide) (by decide +kernel)

def s1235 : List W := [w1,w4,w28,w38,w49,w59,w70,w95]

set_option maxRecDepth 16000 in
set_option maxHeartbeats 8000000 in
lemma s1235_bad : bad 7 s1235 := by
  exact ns 7 s1235 (by decide) (by decide +kernel)

def s1236 : List W := [w1,w4,w28,w49,w59,w70,w87,w95]

set_option maxRecDepth 16000 in
set_option maxHeartbeats 8000000 in
lemma s1236_bad : bad 7 s1236 := by
  exact ns 7 s1236 (by decide) (by decide +kernel)

def s1237 : List W := [w1,w4,w28,w38,w49,w68,w70,w87]

set_option maxRecDepth 16000 in
set_option maxHeartbeats 8000000 in
lemma s1237_bad : bad 7 s1237 := by
  exact ns 7 s1237 (by decide) (by decide +kernel)

def s1238 : List W := [w1,w4,w28,w38,w49,w59,w79,w87]

set_option maxRecDepth 16000 in
set_option maxHeartbeats 8000000 in
lemma s1238_bad : bad 7 s1238 := by
  exact ns 7 s1238 (by decide) (by decide +kernel)

def s1239 : List W := [w1,w4,w28,w38,w49,w59,w70,w87]

set_option maxRecDepth 16000 in
set_option maxHeartbeats 8000000 in
lemma s1239_bad : bad 8 s1239 := by
  apply np 7 s1239 [s292,s1225,s1226,s1227,s635,s1228,s872,s1229,s1230,s1044,s1231,s1232,s1233,s1191,s1196,s1200,s1234,s1214,s1235,s1236,s1237,s1238] (by decide) (by decide)
  · decide +kernel
  · simp only [List.forall_mem_cons]
    exact ⟨s292_bad,s1225_bad,s1226_bad,s1227_bad,s635_bad,s1228_bad,s872_bad,s1229_bad,s1230_bad,s1044_bad,s1231_bad,s1232_bad,s1233_bad,s1191_bad,s1196_bad,s1200_bad,s1234_bad,s1214_bad,s1235_bad,s1236_bad,s1237_bad,s1238_bad,by simp⟩

def s1240 : List W := [w1,w4,w28,w31,w38,w49,w59,w70,w87]

set_option maxRecDepth 16000 in
set_option maxHeartbeats 8000000 in
lemma s1240_bad : bad 8 s1240 := by
  exact ns 8 s1240 (by decide) (by decide +kernel)

def s1241 : List W := [w1,w4,w28,w38,w49,w59,w70,w81,w87]

set_option maxRecDepth 16000 in
set_option maxHeartbeats 8000000 in
lemma s1241_bad : bad 8 s1241 := by
  exact ns 8 s1241 (by decide) (by decide +kernel)

def s1242 : List W := [w1,w4,w28,w32,w49,w59,w70,w91]

set_option maxRecDepth 16000 in
set_option maxHeartbeats 8000000 in
lemma s1242_bad : bad 7 s1242 := by
  exact ns 7 s1242 (by decide) (by decide +kernel)

def s1243 : List W := [w4,w28,w31,w32,w49,w59,w70,w91]

set_option maxRecDepth 16000 in
set_option maxHeartbeats 8000000 in
lemma s1243_bad : bad 7 s1243 := by
  exact ns 7 s1243 (by decide) (by decide +kernel)

def s1244 : List W := [w1,w4,w28,w31,w49,w60,w70,w91]

set_option maxRecDepth 16000 in
set_option maxHeartbeats 8000000 in
lemma s1244_bad : bad 7 s1244 := by
  exact ns 7 s1244 (by decide) (by decide +kernel)

def s1245 : List W := [w1,w4,w28,w31,w49,w59,w70,w92]

set_option maxRecDepth 16000 in
set_option maxHeartbeats 8000000 in
lemma s1245_bad : bad 7 s1245 := by
  exact ns 7 s1245 (by decide) (by decide +kernel)

def s1246 : List W := [w1,w4,w28,w33,w49,w59,w70,w91]

set_option maxRecDepth 16000 in
set_option maxHeartbeats 8000000 in
lemma s1246_bad : bad 7 s1246 := by
  exact ns 7 s1246 (by decide) (by decide +kernel)

def s1247 : List W := [w1,w28,w31,w33,w49,w59,w70,w91]

set_option maxRecDepth 16000 in
set_option maxHeartbeats 8000000 in
lemma s1247_bad : bad 7 s1247 := by
  exact ns 7 s1247 (by decide) (by decide +kernel)

def s1248 : List W := [w1,w4,w28,w31,w49,w59,w71,w91]

set_option maxRecDepth 16000 in
set_option maxHeartbeats 8000000 in
lemma s1248_bad : bad 7 s1248 := by
  exact ns 7 s1248 (by decide) (by decide +kernel)

def s1249 : List W := [w1,w4,w28,w31,w49,w59,w70,w93]

set_option maxRecDepth 16000 in
set_option maxHeartbeats 8000000 in
lemma s1249_bad : bad 7 s1249 := by
  exact ns 7 s1249 (by decide) (by decide +kernel)

def s1250 : List W := [w1,w4,w6,w28,w49,w59,w70,w91]

set_option maxRecDepth 16000 in
set_option maxHeartbeats 8000000 in
lemma s1250_bad : bad 7 s1250 := by
  exact ns 7 s1250 (by decide) (by decide +kernel)

def s1251 : List W := [w1,w4,w25,w28,w31,w49,w59,w70]

set_option maxRecDepth 16000 in
set_option maxHeartbeats 8000000 in
lemma s1251_bad : bad 7 s1251 := by
  exact ns 7 s1251 (by decide) (by decide +kernel)

def s1252 : List W := [w1,w4,w28,w31,w49,w59,w70,w95]

set_option maxRecDepth 16000 in
set_option maxHeartbeats 8000000 in
lemma s1252_bad : bad 7 s1252 := by
  exact ns 7 s1252 (by decide) (by decide +kernel)

def s1253 : List W := [w1,w4,w28,w49,w59,w70,w91,w95]

set_option maxRecDepth 16000 in
set_option maxHeartbeats 8000000 in
lemma s1253_bad : bad 7 s1253 := by
  exact ns 7 s1253 (by decide) (by decide +kernel)

def s1254 : List W := [w1,w4,w28,w31,w49,w68,w70,w91]

set_option maxRecDepth 16000 in
set_option maxHeartbeats 8000000 in
lemma s1254_bad : bad 7 s1254 := by
  exact ns 7 s1254 (by decide) (by decide +kernel)

def s1255 : List W := [w1,w4,w28,w31,w49,w59,w79,w91]

set_option maxRecDepth 16000 in
set_option maxHeartbeats 8000000 in
lemma s1255_bad : bad 7 s1255 := by
  exact ns 7 s1255 (by decide) (by decide +kernel)

def s1256 : List W := [w1,w4,w28,w31,w49,w59,w70,w91]

set_option maxRecDepth 16000 in
set_option maxHeartbeats 8000000 in
lemma s1256_bad : bad 8 s1256 := by
  apply np 7 s1256 [s64,s1242,s1243,s1244,s636,s1245,s685,s1246,s1247,s1045,s1248,s1249,s1250,s1192,s1197,s1201,s1251,s1214,s1252,s1253,s1254,s1255] (by decide) (by decide)
  · decide +kernel
  · simp only [List.forall_mem_cons]
    exact ⟨s64_bad,s1242_bad,s1243_bad,s1244_bad,s636_bad,s1245_bad,s685_bad,s1246_bad,s1247_bad,s1045_bad,s1248_bad,s1249_bad,s1250_bad,s1192_bad,s1197_bad,s1201_bad,s1251_bad,s1214_bad,s1252_bad,s1253_bad,s1254_bad,s1255_bad,by simp⟩

def s1257 : List W := [w1,w4,w28,w31,w38,w49,w59,w70,w91]

set_option maxRecDepth 16000 in
set_option maxHeartbeats 8000000 in
lemma s1257_bad : bad 8 s1257 := by
  exact ns 8 s1257 (by decide) (by decide +kernel)

def s1258 : List W := [w1,w4,w28,w31,w49,w59,w70,w81,w91]

set_option maxRecDepth 16000 in
set_option maxHeartbeats 8000000 in
lemma s1258_bad : bad 8 s1258 := by
  exact ns 8 s1258 (by decide) (by decide +kernel)

def s1259 : List W := [w1,w4,w28,w31,w38,w49,w68,w70,w81]

set_option maxRecDepth 16000 in
set_option maxHeartbeats 8000000 in
lemma s1259_bad : bad 8 s1259 := by
  exact ns 8 s1259 (by decide) (by decide +kernel)

def s1260 : List W := [w1,w4,w28,w31,w38,w49,w59,w79,w81]

set_option maxRecDepth 16000 in
set_option maxHeartbeats 8000000 in
lemma s1260_bad : bad 8 s1260 := by
  exact ns 8 s1260 (by decide) (by decide +kernel)

def s1261 : List W := [w1,w4,w28,w31,w38,w59,w70,w81,w98]

set_option maxRecDepth 16000 in
set_option maxHeartbeats 8000000 in
lemma s1261_bad : bad 8 s1261 := by
  exact ns 8 s1261 (by decide) (by decide +kernel)

def s1262 : List W := [w1,w4,w28,w31,w38,w49,w70,w81,w101]

set_option maxRecDepth 16000 in
set_option maxHeartbeats 8000000 in
lemma s1262_bad : bad 8 s1262 := by
  exact ns 8 s1262 (by decide) (by decide +kernel)

def s1263 : List W := [w1,w4,w28,w31,w38,w49,w59,w81,w104]

set_option maxRecDepth 16000 in
set_option maxHeartbeats 8000000 in
lemma s1263_bad : bad 8 s1263 := by
  exact ns 8 s1263 (by decide) (by decide +kernel)

def s1264 : List W := [w1,w4,w28,w31,w38,w49,w59,w70,w81]

set_option maxRecDepth 16000 in
set_option maxHeartbeats 8000000 in
lemma s1264_bad : bad 9 s1264 := by
  apply np 8 s1264 [s70,s215,s237,s300,s417,s427,s557,s637,s6,s691,s834,s852,s880,s995,s1003,s1046,s1161,s663,s1185,s1186,s1193,s1198,s1202,s1208,s1222,s1223,s1224,s1239,s1240,s1241,s1256,s1257,s1258,s1259,s1260,s1261,s1262,s1263] (by decide) (by decide)
  · decide +kernel
  · simp only [List.forall_mem_cons]
    exact ⟨s70_bad,s215_bad,s237_bad,s300_bad,s417_bad,s427_bad,s557_bad,s637_bad,s6_bad,s691_bad,s834_bad,s852_bad,s880_bad,s995_bad,s1003_bad,s1046_bad,s1161_bad,s663_bad,s1185_bad,s1186_bad,s1193_bad,s1198_bad,s1202_bad,s1208_bad,s1222_bad,s1223_bad,s1224_bad,s1239_bad,s1240_bad,s1241_bad,s1256_bad,s1257_bad,s1258_bad,s1259_bad,s1260_bad,s1261_bad,s1262_bad,s1263_bad,by simp⟩

def s1265 : List W := [w1,w4,w28,w31,w38,w53,w59,w70,w81]

set_option maxRecDepth 16000 in
set_option maxHeartbeats 8000000 in
lemma s1265_bad : bad 8 s1265 := by
  exact ns 8 s1265 (by decide) (by decide +kernel)

def s1266 : List W := [w1,w4,w28,w31,w38,w49,w63,w70,w81]

set_option maxRecDepth 16000 in
set_option maxHeartbeats 8000000 in
lemma s1266_bad : bad 8 s1266 := by
  exact ns 8 s1266 (by decide) (by decide +kernel)

def s1267 : List W := [w1,w4,w28,w31,w38,w49,w59,w74,w81]

set_option maxRecDepth 16000 in
set_option maxHeartbeats 8000000 in
lemma s1267_bad : bad 8 s1267 := by
  exact ns 8 s1267 (by decide) (by decide +kernel)

def s1268 : List W := [w1,w4,w15,w28,w45,w49,w59,w70,w81]

set_option maxRecDepth 16000 in
set_option maxHeartbeats 8000000 in
lemma s1268_bad : bad 8 s1268 := by
  exact ns 8 s1268 (by decide) (by decide +kernel)

def s1269 : List W := [w1,w4,w15,w28,w38,w49,w59,w70,w87]

set_option maxRecDepth 16000 in
set_option maxHeartbeats 8000000 in
lemma s1269_bad : bad 8 s1269 := by
  exact ns 8 s1269 (by decide) (by decide +kernel)

def s1270 : List W := [w1,w4,w15,w28,w31,w49,w59,w70,w91]

set_option maxRecDepth 16000 in
set_option maxHeartbeats 8000000 in
lemma s1270_bad : bad 8 s1270 := by
  exact ns 8 s1270 (by decide) (by decide +kernel)

def s1271 : List W := [w1,w4,w15,w28,w31,w38,w49,w59,w70,w81]

set_option maxRecDepth 16000 in
set_option maxHeartbeats 8000000 in
lemma s1271_bad : bad 9 s1271 := by
  apply np 8 s1271 [s71,s301,s692,s881,s1185,s1186,s1265,s1266,s1267,s1268,s1269,s1270] (by decide) (by decide)
  · decide +kernel
  · simp only [List.forall_mem_cons]
    exact ⟨s71_bad,s301_bad,s692_bad,s881_bad,s1185_bad,s1186_bad,s1265_bad,s1266_bad,s1267_bad,s1268_bad,s1269_bad,s1270_bad,by simp⟩

def s1272 : List W := [w1,w4,w31,w38,w57,w67,w70,w81]

set_option maxRecDepth 16000 in
set_option maxHeartbeats 8000000 in
lemma s1272_bad : bad 7 s1272 := by
  exact ns 7 s1272 (by decide) (by decide +kernel)

def s1273 : List W := [w1,w4,w31,w38,w57,w59,w78,w81]

set_option maxRecDepth 16000 in
set_option maxHeartbeats 8000000 in
lemma s1273_bad : bad 7 s1273 := by
  exact ns 7 s1273 (by decide) (by decide +kernel)

def s1274 : List W := [w1,w4,w28,w45,w57,w59,w70,w81]

set_option maxRecDepth 16000 in
set_option maxHeartbeats 8000000 in
lemma s1274_bad : bad 7 s1274 := by
  exact ns 7 s1274 (by decide) (by decide +kernel)

def s1275 : List W := [w1,w4,w28,w38,w57,w59,w70,w87]

set_option maxRecDepth 16000 in
set_option maxHeartbeats 8000000 in
lemma s1275_bad : bad 7 s1275 := by
  exact ns 7 s1275 (by decide) (by decide +kernel)

def s1276 : List W := [w1,w4,w28,w31,w57,w59,w70,w91]

set_option maxRecDepth 16000 in
set_option maxHeartbeats 8000000 in
lemma s1276_bad : bad 7 s1276 := by
  exact ns 7 s1276 (by decide) (by decide +kernel)

def s1277 : List W := [w1,w4,w28,w31,w38,w57,w70,w101]

set_option maxRecDepth 16000 in
set_option maxHeartbeats 8000000 in
lemma s1277_bad : bad 7 s1277 := by
  exact ns 7 s1277 (by decide) (by decide +kernel)

def s1278 : List W := [w1,w4,w28,w31,w38,w57,w59,w104]

set_option maxRecDepth 16000 in
set_option maxHeartbeats 8000000 in
lemma s1278_bad : bad 7 s1278 := by
  exact ns 7 s1278 (by decide) (by decide +kernel)

def s1279 : List W := [w1,w4,w28,w31,w38,w57,w59,w70,w81]

set_option maxRecDepth 16000 in
set_option maxHeartbeats 8000000 in
lemma s1279_bad : bad 8 s1279 := by
  apply np 7 s1279 [s72,s302,s460,s693,s882,s1072,s1272,s1273,s1274,s1275,s1276,s1277,s1278] (by decide) (by decide)
  · decide +kernel
  · simp only [List.forall_mem_cons]
    exact ⟨s72_bad,s302_bad,s460_bad,s693_bad,s882_bad,s1072_bad,s1272_bad,s1273_bad,s1274_bad,s1275_bad,s1276_bad,s1277_bad,s1278_bad,by simp⟩

def s1280 : List W := [w1,w4,w31,w38,w58,w66,w70,w81]

set_option maxRecDepth 16000 in
set_option maxHeartbeats 8000000 in
lemma s1280_bad : bad 7 s1280 := by
  exact ns 7 s1280 (by decide) (by decide +kernel)

def s1281 : List W := [w1,w4,w31,w38,w49,w66,w78,w81]

set_option maxRecDepth 16000 in
set_option maxHeartbeats 8000000 in
lemma s1281_bad : bad 7 s1281 := by
  exact ns 7 s1281 (by decide) (by decide +kernel)

def s1282 : List W := [w1,w4,w28,w45,w49,w66,w70,w81]

set_option maxRecDepth 16000 in
set_option maxHeartbeats 8000000 in
lemma s1282_bad : bad 7 s1282 := by
  exact ns 7 s1282 (by decide) (by decide +kernel)

def s1283 : List W := [w1,w4,w28,w38,w49,w66,w70,w87]

set_option maxRecDepth 16000 in
set_option maxHeartbeats 8000000 in
lemma s1283_bad : bad 7 s1283 := by
  exact ns 7 s1283 (by decide) (by decide +kernel)

def s1284 : List W := [w1,w4,w28,w31,w49,w66,w70,w91]

set_option maxRecDepth 16000 in
set_option maxHeartbeats 8000000 in
lemma s1284_bad : bad 7 s1284 := by
  exact ns 7 s1284 (by decide) (by decide +kernel)

def s1285 : List W := [w1,w4,w28,w31,w38,w66,w70,w98]

set_option maxRecDepth 16000 in
set_option maxHeartbeats 8000000 in
lemma s1285_bad : bad 7 s1285 := by
  exact ns 7 s1285 (by decide) (by decide +kernel)

def s1286 : List W := [w1,w4,w28,w31,w38,w49,w66,w104]

set_option maxRecDepth 16000 in
set_option maxHeartbeats 8000000 in
lemma s1286_bad : bad 7 s1286 := by
  exact ns 7 s1286 (by decide) (by decide +kernel)

def s1287 : List W := [w1,w4,w28,w31,w38,w49,w66,w70,w81]

set_option maxRecDepth 16000 in
set_option maxHeartbeats 8000000 in
lemma s1287_bad : bad 8 s1287 := by
  apply np 7 s1287 [s73,s303,s694,s883,s1073,s1280,s1281,s1282,s1283,s1284,s1285,s1286] (by decide) (by decide)
  · decide +kernel
  · simp only [List.forall_mem_cons]
    exact ⟨s73_bad,s303_bad,s694_bad,s883_bad,s1073_bad,s1280_bad,s1281_bad,s1282_bad,s1283_bad,s1284_bad,s1285_bad,s1286_bad,by simp⟩

def s1288 : List W := [w1,w4,w31,w38,w58,w59,w77,w81]

set_option maxRecDepth 16000 in
set_option maxHeartbeats 8000000 in
lemma s1288_bad : bad 7 s1288 := by
  exact ns 7 s1288 (by decide) (by decide +kernel)

def s1289 : List W := [w1,w4,w31,w38,w49,w67,w77,w81]

set_option maxRecDepth 16000 in
set_option maxHeartbeats 8000000 in
lemma s1289_bad : bad 7 s1289 := by
  exact ns 7 s1289 (by decide) (by decide +kernel)

def s1290 : List W := [w1,w4,w28,w45,w49,w59,w77,w81]

set_option maxRecDepth 16000 in
set_option maxHeartbeats 8000000 in
lemma s1290_bad : bad 7 s1290 := by
  exact ns 7 s1290 (by decide) (by decide +kernel)

def s1291 : List W := [w1,w4,w28,w38,w49,w59,w77,w87]

set_option maxRecDepth 16000 in
set_option maxHeartbeats 8000000 in
lemma s1291_bad : bad 7 s1291 := by
  exact ns 7 s1291 (by decide) (by decide +kernel)

def s1292 : List W := [w1,w4,w28,w31,w49,w59,w77,w91]

set_option maxRecDepth 16000 in
set_option maxHeartbeats 8000000 in
lemma s1292_bad : bad 7 s1292 := by
  exact ns 7 s1292 (by decide) (by decide +kernel)

def s1293 : List W := [w1,w4,w28,w31,w38,w59,w77,w98]

set_option maxRecDepth 16000 in
set_option maxHeartbeats 8000000 in
lemma s1293_bad : bad 7 s1293 := by
  exact ns 7 s1293 (by decide) (by decide +kernel)

def s1294 : List W := [w1,w4,w28,w31,w38,w49,w77,w101]

set_option maxRecDepth 16000 in
set_option maxHeartbeats 8000000 in
lemma s1294_bad : bad 7 s1294 := by
  exact ns 7 s1294 (by decide) (by decide +kernel)

def s1295 : List W := [w1,w4,w28,w31,w38,w49,w59,w77,w81]

set_option maxRecDepth 16000 in
set_option maxHeartbeats 8000000 in
lemma s1295_bad : bad 8 s1295 := by
  apply np 7 s1295 [s74,s304,s461,s695,s884,s1288,s1289,s1290,s1291,s1292,s1293,s1294] (by decide) (by decide)
  · decide +kernel
  · simp only [List.forall_mem_cons]
    exact ⟨s74_bad,s304_bad,s461_bad,s695_bad,s884_bad,s1288_bad,s1289_bad,s1290_bad,s1291_bad,s1292_bad,s1293_bad,s1294_bad,by simp⟩

def s1296 : List W := [w1,w4,w21,w45,w58,w59,w70,w81]

set_option maxRecDepth 16000 in
set_option maxHeartbeats 8000000 in
lemma s1296_bad : bad 7 s1296 := by
  exact ns 7 s1296 (by decide) (by decide +kernel)

def s1297 : List W := [w1,w4,w21,w31,w38,w58,w70,w101]

set_option maxRecDepth 16000 in
set_option maxHeartbeats 8000000 in
lemma s1297_bad : bad 7 s1297 := by
  exact ns 7 s1297 (by decide) (by decide +kernel)

def s1298 : List W := [w1,w4,w21,w31,w38,w58,w59,w104]

set_option maxRecDepth 16000 in
set_option maxHeartbeats 8000000 in
lemma s1298_bad : bad 7 s1298 := by
  exact ns 7 s1298 (by decide) (by decide +kernel)

def s1299 : List W := [w1,w4,w21,w31,w38,w58,w59,w70,w81]

set_option maxRecDepth 16000 in
set_option maxHeartbeats 8000000 in
lemma s1299_bad : bad 8 s1299 := by
  apply np 7 s1299 [s75,s305,s696,s885,s1280,s1288,s1189,s1296,s1297,s1298] (by decide) (by decide)
  · decide +kernel
  · simp only [List.forall_mem_cons]
    exact ⟨s75_bad,s305_bad,s696_bad,s885_bad,s1280_bad,s1288_bad,s1189_bad,s1296_bad,s1297_bad,s1298_bad,by simp⟩

def s1300 : List W := [w1,w4,w21,w31,w38,w49,w67,w70,w81]

set_option maxRecDepth 16000 in
set_option maxHeartbeats 8000000 in
lemma s1300_bad : bad 8 s1300 := by
  exact ns 8 s1300 (by decide) (by decide +kernel)

def s1301 : List W := [w1,w4,w21,w31,w38,w49,w59,w78,w81]

set_option maxRecDepth 16000 in
set_option maxHeartbeats 8000000 in
lemma s1301_bad : bad 8 s1301 := by
  exact ns 8 s1301 (by decide) (by decide +kernel)

def s1302 : List W := [w1,w4,w21,w45,w49,w67,w70,w81]

set_option maxRecDepth 16000 in
set_option maxHeartbeats 8000000 in
lemma s1302_bad : bad 7 s1302 := by
  exact ns 7 s1302 (by decide) (by decide +kernel)

def s1303 : List W := [w1,w4,w21,w45,w49,w59,w78,w81]

set_option maxRecDepth 16000 in
set_option maxHeartbeats 8000000 in
lemma s1303_bad : bad 7 s1303 := by
  exact ns 7 s1303 (by decide) (by decide +kernel)

def s1304 : List W := [w1,w4,w21,w28,w49,w59,w70,w95]

set_option maxRecDepth 16000 in
set_option maxHeartbeats 8000000 in
lemma s1304_bad : bad 7 s1304 := by
  exact ns 7 s1304 (by decide) (by decide +kernel)

def s1305 : List W := [w1,w4,w21,w28,w45,w59,w70,w98]

set_option maxRecDepth 16000 in
set_option maxHeartbeats 8000000 in
lemma s1305_bad : bad 7 s1305 := by
  exact ns 7 s1305 (by decide) (by decide +kernel)

def s1306 : List W := [w1,w4,w21,w28,w45,w49,w70,w101]

set_option maxRecDepth 16000 in
set_option maxHeartbeats 8000000 in
lemma s1306_bad : bad 7 s1306 := by
  exact ns 7 s1306 (by decide) (by decide +kernel)

def s1307 : List W := [w1,w4,w21,w28,w45,w49,w59,w104]

set_option maxRecDepth 16000 in
set_option maxHeartbeats 8000000 in
lemma s1307_bad : bad 7 s1307 := by
  exact ns 7 s1307 (by decide) (by decide +kernel)

def s1308 : List W := [w1,w4,w21,w28,w45,w49,w59,w70,w81]

set_option maxRecDepth 16000 in
set_option maxHeartbeats 8000000 in
lemma s1308_bad : bad 8 s1308 := by
  apply np 7 s1308 [s77,s462,s698,s1074,s1274,s1282,s1290,s1207,s222,s1296,s1302,s1303,s1304,s1305,s1306,s1307] (by decide) (by decide)
  · decide +kernel
  · simp only [List.forall_mem_cons]
    exact ⟨s77_bad,s462_bad,s698_bad,s1074_bad,s1274_bad,s1282_bad,s1290_bad,s1207_bad,s222_bad,s1296_bad,s1302_bad,s1303_bad,s1304_bad,s1305_bad,s1306_bad,s1307_bad,by simp⟩

def s1309 : List W := [w1,w4,w21,w28,w38,w49,w59,w70,w87]

set_option maxRecDepth 16000 in
set_option maxHeartbeats 8000000 in
lemma s1309_bad : bad 8 s1309 := by
  apply np 7 s1309 [s307,s463,s887,s1075,s1275,s1283,s1291,s1304] (by decide) (by decide)
  · decide +kernel
  · simp only [List.forall_mem_cons]
    exact ⟨s307_bad,s463_bad,s887_bad,s1075_bad,s1275_bad,s1283_bad,s1291_bad,s1304_bad,by simp⟩

def s1310 : List W := [w1,w4,w21,w28,w31,w49,w59,w70,w91]

set_option maxRecDepth 16000 in
set_option maxHeartbeats 8000000 in
lemma s1310_bad : bad 8 s1310 := by
  apply np 7 s1310 [s78,s464,s699,s1076,s1276,s1284,s1292,s1304] (by decide) (by decide)
  · decide +kernel
  · simp only [List.forall_mem_cons]
    exact ⟨s78_bad,s464_bad,s699_bad,s1076_bad,s1276_bad,s1284_bad,s1292_bad,s1304_bad,by simp⟩

def s1311 : List W := [w1,w4,w21,w28,w31,w38,w59,w70,w98]

set_option maxRecDepth 16000 in
set_option maxHeartbeats 8000000 in
lemma s1311_bad : bad 8 s1311 := by
  exact ns 8 s1311 (by decide) (by decide +kernel)

def s1312 : List W := [w1,w4,w21,w31,w38,w49,w78,w101]

set_option maxRecDepth 16000 in
set_option maxHeartbeats 8000000 in
lemma s1312_bad : bad 7 s1312 := by
  exact ns 7 s1312 (by decide) (by decide +kernel)

def s1313 : List W := [w1,w4,w21,w28,w31,w38,w49,w70,w101]

set_option maxRecDepth 16000 in
set_option maxHeartbeats 8000000 in
lemma s1313_bad : bad 8 s1313 := by
  apply np 7 s1313 [s79,s308,s1277,s1294,s1297,s1312,s1306] (by decide) (by decide)
  · decide +kernel
  · simp only [List.forall_mem_cons]
    exact ⟨s79_bad,s308_bad,s1277_bad,s1294_bad,s1297_bad,s1312_bad,s1306_bad,by simp⟩

def s1314 : List W := [w1,w4,w21,w31,w38,w49,w67,w104]

set_option maxRecDepth 16000 in
set_option maxHeartbeats 8000000 in
lemma s1314_bad : bad 7 s1314 := by
  exact ns 7 s1314 (by decide) (by decide +kernel)

def s1315 : List W := [w1,w4,w21,w28,w31,w38,w49,w59,w104]

set_option maxRecDepth 16000 in
set_option maxHeartbeats 8000000 in
lemma s1315_bad : bad 8 s1315 := by
  apply np 7 s1315 [s700,s888,s1278,s1286,s1298,s1314,s1307] (by decide) (by decide)
  · decide +kernel
  · simp only [List.forall_mem_cons]
    exact ⟨s700_bad,s888_bad,s1278_bad,s1286_bad,s1298_bad,s1314_bad,s1307_bad,by simp⟩

def s1316 : List W := [w1,w4,w21,w28,w31,w38,w49,w59,w70,w81]

set_option maxRecDepth 16000 in
set_option maxHeartbeats 8000000 in
lemma s1316_bad : bad 9 s1316 := by
  apply np 8 s1316 [s80,s309,s465,s701,s889,s1077,s1279,s1287,s1295,s1208,s1299,s1300,s1301,s1308,s1309,s1310,s1311,s1313,s1315] (by decide) (by decide)
  · decide +kernel
  · simp only [List.forall_mem_cons]
    exact ⟨s80_bad,s309_bad,s465_bad,s701_bad,s889_bad,s1077_bad,s1279_bad,s1287_bad,s1295_bad,s1208_bad,s1299_bad,s1300_bad,s1301_bad,s1308_bad,s1309_bad,s1310_bad,s1311_bad,s1313_bad,s1315_bad,by simp⟩

def s1317 : List W := [w4,w7,w15,w21,w38,w49,w59,w70,w81]

set_option maxRecDepth 16000 in
set_option maxHeartbeats 8000000 in
lemma s1317_bad : bad 8 s1317 := by
  exact ns 8 s1317 (by decide) (by decide +kernel)

def s1318 : List W := [w1,w8,w15,w21,w38,w49,w59,w70,w81]

set_option maxRecDepth 16000 in
set_option maxHeartbeats 8000000 in
lemma s1318_bad : bad 8 s1318 := by
  exact ns 8 s1318 (by decide) (by decide +kernel)

def s1319 : List W := [w1,w4,w15,w21,w41,w49,w59,w70,w81]

set_option maxRecDepth 16000 in
set_option maxHeartbeats 8000000 in
lemma s1319_bad : bad 8 s1319 := by
  exact ns 8 s1319 (by decide) (by decide +kernel)

def s1320 : List W := [w1,w4,w15,w21,w38,w49,w59,w70,w86]

set_option maxRecDepth 16000 in
set_option maxHeartbeats 8000000 in
lemma s1320_bad : bad 8 s1320 := by
  exact ns 8 s1320 (by decide) (by decide +kernel)

def s1321 : List W := [w1,w4,w6,w9,w21,w49,w59,w70,w81]

set_option maxRecDepth 16000 in
set_option maxHeartbeats 8000000 in
lemma s1321_bad : bad 8 s1321 := by
  exact ns 8 s1321 (by decide) (by decide +kernel)

def s1322 : List W := [w1,w4,w6,w21,w38,w53,w59,w70,w81]

set_option maxRecDepth 16000 in
set_option maxHeartbeats 8000000 in
lemma s1322_bad : bad 8 s1322 := by
  exact ns 8 s1322 (by decide) (by decide +kernel)

def s1323 : List W := [w1,w4,w6,w21,w38,w49,w63,w70,w81]

set_option maxRecDepth 16000 in
set_option maxHeartbeats 8000000 in
lemma s1323_bad : bad 8 s1323 := by
  exact ns 8 s1323 (by decide) (by decide +kernel)

def s1324 : List W := [w1,w4,w6,w21,w38,w49,w59,w74,w81]

set_option maxRecDepth 16000 in
set_option maxHeartbeats 8000000 in
lemma s1324_bad : bad 8 s1324 := by
  exact ns 8 s1324 (by decide) (by decide +kernel)

def s1325 : List W := [w1,w4,w6,w15,w21,w49,w59,w70,w91]

set_option maxRecDepth 16000 in
set_option maxHeartbeats 8000000 in
lemma s1325_bad : bad 8 s1325 := by
  exact ns 8 s1325 (by decide) (by decide +kernel)

def s1326 : List W := [w1,w4,w6,w15,w21,w38,w59,w70,w98]

set_option maxRecDepth 16000 in
set_option maxHeartbeats 8000000 in
lemma s1326_bad : bad 8 s1326 := by
  exact ns 8 s1326 (by decide) (by decide +kernel)

def s1327 : List W := [w1,w4,w6,w15,w21,w38,w49,w70,w101]

set_option maxRecDepth 16000 in
set_option maxHeartbeats 8000000 in
lemma s1327_bad : bad 8 s1327 := by
  exact ns 8 s1327 (by decide) (by decide +kernel)

def s1328 : List W := [w1,w4,w6,w15,w21,w38,w49,w59,w104]

set_option maxRecDepth 16000 in
set_option maxHeartbeats 8000000 in
lemma s1328_bad : bad 8 s1328 := by
  exact ns 8 s1328 (by decide) (by decide +kernel)

def s1329 : List W := [w1,w4,w6,w15,w21,w38,w49,w59,w70,w81]

set_option maxRecDepth 16000 in
set_option maxHeartbeats 8000000 in
lemma s1329_bad : bad 9 s1329 := by
  apply np 8 s1329 [s1317,s310,s466,s1318,s890,s1078,s1319,s1320,s1185,s1321,s1322,s1323,s1324,s1325,s1326,s1327,s1328] (by decide) (by decide)
  · decide +kernel
  · simp only [List.forall_mem_cons]
    exact ⟨s1317_bad,s310_bad,s466_bad,s1318_bad,s890_bad,s1078_bad,s1319_bad,s1320_bad,s1185_bad,s1321_bad,s1322_bad,s1323_bad,s1324_bad,s1325_bad,s1326_bad,s1327_bad,s1328_bad,by simp⟩

def s1330 : List W := [w4,w10,w15,w21,w31,w49,w59,w70,w81]

set_option maxRecDepth 16000 in
set_option maxHeartbeats 8000000 in
lemma s1330_bad : bad 8 s1330 := by
  exact ns 8 s1330 (by decide) (by decide +kernel)

def s1331 : List W := [w1,w11,w15,w21,w31,w49,w59,w70,w81]

set_option maxRecDepth 16000 in
set_option maxHeartbeats 8000000 in
lemma s1331_bad : bad 8 s1331 := by
  exact ns 8 s1331 (by decide) (by decide +kernel)

def s1332 : List W := [w1,w4,w15,w21,w34,w49,w59,w70,w81]

set_option maxRecDepth 16000 in
set_option maxHeartbeats 8000000 in
lemma s1332_bad : bad 8 s1332 := by
  exact ns 8 s1332 (by decide) (by decide +kernel)

def s1333 : List W := [w1,w4,w15,w21,w31,w49,w59,w70,w90]

set_option maxRecDepth 16000 in
set_option maxHeartbeats 8000000 in
lemma s1333_bad : bad 8 s1333 := by
  exact ns 8 s1333 (by decide) (by decide +kernel)

def s1334 : List W := [w1,w4,w9,w21,w31,w53,w59,w70,w81]

set_option maxRecDepth 16000 in
set_option maxHeartbeats 8000000 in
lemma s1334_bad : bad 8 s1334 := by
  exact ns 8 s1334 (by decide) (by decide +kernel)

def s1335 : List W := [w1,w4,w9,w21,w31,w49,w63,w70,w81]

set_option maxRecDepth 16000 in
set_option maxHeartbeats 8000000 in
lemma s1335_bad : bad 8 s1335 := by
  exact ns 8 s1335 (by decide) (by decide +kernel)

def s1336 : List W := [w1,w4,w9,w21,w31,w49,w59,w74,w81]

set_option maxRecDepth 16000 in
set_option maxHeartbeats 8000000 in
lemma s1336_bad : bad 8 s1336 := by
  exact ns 8 s1336 (by decide) (by decide +kernel)

def s1337 : List W := [w1,w4,w9,w15,w21,w49,w59,w70,w87]

set_option maxRecDepth 16000 in
set_option maxHeartbeats 8000000 in
lemma s1337_bad : bad 8 s1337 := by
  exact ns 8 s1337 (by decide) (by decide +kernel)

def s1338 : List W := [w1,w4,w9,w15,w21,w31,w59,w70,w98]

set_option maxRecDepth 16000 in
set_option maxHeartbeats 8000000 in
lemma s1338_bad : bad 8 s1338 := by
  exact ns 8 s1338 (by decide) (by decide +kernel)

def s1339 : List W := [w1,w4,w9,w15,w21,w31,w49,w70,w101]

set_option maxRecDepth 16000 in
set_option maxHeartbeats 8000000 in
lemma s1339_bad : bad 8 s1339 := by
  exact ns 8 s1339 (by decide) (by decide +kernel)

def s1340 : List W := [w1,w4,w9,w15,w21,w31,w49,w59,w104]

set_option maxRecDepth 16000 in
set_option maxHeartbeats 8000000 in
lemma s1340_bad : bad 8 s1340 := by
  exact ns 8 s1340 (by decide) (by decide +kernel)

def s1341 : List W := [w1,w4,w9,w15,w21,w31,w49,w59,w70,w81]

set_option maxRecDepth 16000 in
set_option maxHeartbeats 8000000 in
lemma s1341_bad : bad 9 s1341 := by
  apply np 8 s1341 [s1330,s81,s467,s1331,s702,s1079,s1332,s1333,s1186,s1321,s1334,s1335,s1336,s1337,s1338,s1339,s1340] (by decide) (by decide)
  · decide +kernel
  · simp only [List.forall_mem_cons]
    exact ⟨s1330_bad,s81_bad,s467_bad,s1331_bad,s702_bad,s1079_bad,s1332_bad,s1333_bad,s1186_bad,s1321_bad,s1334_bad,s1335_bad,s1336_bad,s1337_bad,s1338_bad,s1339_bad,s1340_bad,by simp⟩

def s1342 : List W := [w1,w4,w31,w38,w53,w66,w77,w81]

set_option maxRecDepth 16000 in
set_option maxHeartbeats 8000000 in
lemma s1342_bad : bad 7 s1342 := by
  exact ns 7 s1342 (by decide) (by decide +kernel)

def s1343 : List W := [w1,w4,w21,w45,w53,w66,w70,w81]

set_option maxRecDepth 16000 in
set_option maxHeartbeats 8000000 in
lemma s1343_bad : bad 7 s1343 := by
  exact ns 7 s1343 (by decide) (by decide +kernel)

def s1344 : List W := [w1,w4,w21,w31,w38,w53,w66,w104]

set_option maxRecDepth 16000 in
set_option maxHeartbeats 8000000 in
lemma s1344_bad : bad 7 s1344 := by
  exact ns 7 s1344 (by decide) (by decide +kernel)

def s1345 : List W := [w1,w4,w21,w31,w38,w53,w66,w70,w81]

set_option maxRecDepth 16000 in
set_option maxHeartbeats 8000000 in
lemma s1345_bad : bad 8 s1345 := by
  apply np 7 s1345 [s85,s314,s706,s894,s1280,s1342,s1343,s1344] (by decide) (by decide)
  · decide +kernel
  · simp only [List.forall_mem_cons]
    exact ⟨s85_bad,s314_bad,s706_bad,s894_bad,s1280_bad,s1342_bad,s1343_bad,s1344_bad,by simp⟩

def s1346 : List W := [w1,w4,w21,w45,w53,w59,w77,w81]

set_option maxRecDepth 16000 in
set_option maxHeartbeats 8000000 in
lemma s1346_bad : bad 7 s1346 := by
  exact ns 7 s1346 (by decide) (by decide +kernel)

def s1347 : List W := [w1,w4,w21,w31,w38,w53,w77,w101]

set_option maxRecDepth 16000 in
set_option maxHeartbeats 8000000 in
lemma s1347_bad : bad 7 s1347 := by
  exact ns 7 s1347 (by decide) (by decide +kernel)

def s1348 : List W := [w1,w4,w21,w31,w38,w53,w59,w77,w81]

set_option maxRecDepth 16000 in
set_option maxHeartbeats 8000000 in
lemma s1348_bad : bad 8 s1348 := by
  apply np 7 s1348 [s86,s315,s707,s895,s1288,s1342,s1346,s1347] (by decide) (by decide)
  · decide +kernel
  · simp only [List.forall_mem_cons]
    exact ⟨s86_bad,s315_bad,s707_bad,s895_bad,s1288_bad,s1342_bad,s1346_bad,s1347_bad,by simp⟩

def s1349 : List W := [w4,w19,w21,w31,w38,w53,w59,w70]

set_option maxRecDepth 16000 in
set_option maxHeartbeats 8000000 in
lemma s1349_bad : bad 7 s1349 := by
  exact ns 7 s1349 (by decide) (by decide +kernel)

def s1350 : List W := [w1,w20,w21,w31,w38,w53,w59,w70]

set_option maxRecDepth 16000 in
set_option maxHeartbeats 8000000 in
lemma s1350_bad : bad 7 s1350 := by
  exact ns 7 s1350 (by decide) (by decide +kernel)

def s1351 : List W := [w1,w4,w21,w35,w38,w53,w59,w70]

set_option maxRecDepth 16000 in
set_option maxHeartbeats 8000000 in
lemma s1351_bad : bad 7 s1351 := by
  exact ns 7 s1351 (by decide) (by decide +kernel)

def s1352 : List W := [w1,w4,w21,w31,w42,w53,w59,w70]

set_option maxRecDepth 16000 in
set_option maxHeartbeats 8000000 in
lemma s1352_bad : bad 7 s1352 := by
  exact ns 7 s1352 (by decide) (by decide +kernel)

def s1353 : List W := [w1,w4,w21,w31,w38,w53,w64,w70]

set_option maxRecDepth 16000 in
set_option maxHeartbeats 8000000 in
lemma s1353_bad : bad 7 s1353 := by
  exact ns 7 s1353 (by decide) (by decide +kernel)

def s1354 : List W := [w1,w4,w21,w31,w38,w53,w59,w75]

set_option maxRecDepth 16000 in
set_option maxHeartbeats 8000000 in
lemma s1354_bad : bad 7 s1354 := by
  exact ns 7 s1354 (by decide) (by decide +kernel)

def s1355 : List W := [w1,w4,w18,w21,w45,w53,w59,w70]

set_option maxRecDepth 16000 in
set_option maxHeartbeats 8000000 in
lemma s1355_bad : bad 7 s1355 := by
  exact ns 7 s1355 (by decide) (by decide +kernel)

def s1356 : List W := [w1,w4,w18,w21,w31,w38,w53,w59,w70]

set_option maxRecDepth 16000 in
set_option maxHeartbeats 8000000 in
lemma s1356_bad : bad 8 s1356 := by
  apply np 7 s1356 [s1349,s87,s316,s1350,s708,s896,s1351,s1352,s1353,s1354,s1189,s1355] (by decide) (by decide)
  · decide +kernel
  · simp only [List.forall_mem_cons]
    exact ⟨s1349_bad,s87_bad,s316_bad,s1350_bad,s708_bad,s896_bad,s1351_bad,s1352_bad,s1353_bad,s1354_bad,s1189_bad,s1355_bad,by simp⟩

def s1357 : List W := [w4,w21,w45,w46,w53,w59,w70,w81]

set_option maxRecDepth 16000 in
set_option maxHeartbeats 8000000 in
lemma s1357_bad : bad 7 s1357 := by
  exact ns 7 s1357 (by decide) (by decide +kernel)

def s1358 : List W := [w1,w4,w21,w45,w53,w59,w70,w83]

set_option maxRecDepth 16000 in
set_option maxHeartbeats 8000000 in
lemma s1358_bad : bad 7 s1358 := by
  exact ns 7 s1358 (by decide) (by decide +kernel)

def s1359 : List W := [w1,w21,w45,w47,w53,w59,w70,w81]

set_option maxRecDepth 16000 in
set_option maxHeartbeats 8000000 in
lemma s1359_bad : bad 7 s1359 := by
  exact ns 7 s1359 (by decide) (by decide +kernel)

def s1360 : List W := [w1,w4,w21,w45,w53,w59,w70,w85]

set_option maxRecDepth 16000 in
set_option maxHeartbeats 8000000 in
lemma s1360_bad : bad 7 s1360 := by
  exact ns 7 s1360 (by decide) (by decide +kernel)

def s1361 : List W := [w1,w4,w12,w21,w53,w59,w70,w81]

set_option maxRecDepth 16000 in
set_option maxHeartbeats 8000000 in
lemma s1361_bad : bad 7 s1361 := by
  exact ns 7 s1361 (by decide) (by decide +kernel)

def s1362 : List W := [w1,w4,w21,w45,w53,w59,w70,w95]

set_option maxRecDepth 16000 in
set_option maxHeartbeats 8000000 in
lemma s1362_bad : bad 7 s1362 := by
  exact ns 7 s1362 (by decide) (by decide +kernel)

def s1363 : List W := [w1,w4,w21,w45,w53,w69,w70,w81]

set_option maxRecDepth 16000 in
set_option maxHeartbeats 8000000 in
lemma s1363_bad : bad 7 s1363 := by
  exact ns 7 s1363 (by decide) (by decide +kernel)

def s1364 : List W := [w1,w4,w21,w45,w53,w59,w80,w81]

set_option maxRecDepth 16000 in
set_option maxHeartbeats 8000000 in
lemma s1364_bad : bad 7 s1364 := by
  exact ns 7 s1364 (by decide) (by decide +kernel)

def s1365 : List W := [w1,w4,w21,w45,w53,w70,w101]

set_option maxRecDepth 16000 in
set_option maxHeartbeats 8000000 in
lemma s1365_bad : bad 7 s1365 := by
  exact ns 7 s1365 (by decide) (by decide +kernel)

def s1366 : List W := [w1,w4,w21,w45,w53,w59,w70,w101]

set_option maxRecDepth 16000 in
set_option maxHeartbeats 8000000 in
lemma s1366_bad : bad 7 s1366 := by
  exact ns 7 s1366 (by decide) (by decide +kernel)

def s1367 : List W := [w1,w4,w21,w45,w53,w70,w81,w101]

set_option maxRecDepth 16000 in
set_option maxHeartbeats 8000000 in
lemma s1367_bad : bad 7 s1367 := by
  exact ns 7 s1367 (by decide) (by decide +kernel)

def s1368 : List W := [w1,w4,w21,w45,w53,w59,w104]

set_option maxRecDepth 16000 in
set_option maxHeartbeats 8000000 in
lemma s1368_bad : bad 7 s1368 := by
  exact ns 7 s1368 (by decide) (by decide +kernel)

def s1369 : List W := [w1,w4,w21,w45,w53,w59,w70,w104]

set_option maxRecDepth 16000 in
set_option maxHeartbeats 8000000 in
lemma s1369_bad : bad 7 s1369 := by
  exact ns 7 s1369 (by decide) (by decide +kernel)

def s1370 : List W := [w1,w4,w21,w45,w53,w59,w81,w104]

set_option maxRecDepth 16000 in
set_option maxHeartbeats 8000000 in
lemma s1370_bad : bad 7 s1370 := by
  exact ns 7 s1370 (by decide) (by decide +kernel)

def s1371 : List W := [w1,w4,w21,w45,w53,w59,w70,w81]

set_option maxRecDepth 16000 in
set_option maxHeartbeats 8000000 in
lemma s1371_bad : bad 8 s1371 := by
  apply np 7 s1371 [s88,s223,s1357,s564,s640,s1358,s709,s840,s1359,s1049,s1167,s1360,s1296,s1343,s1346,s1355,s1361,s1362,s1363,s1364,s1365,s1366,s1367,s1368,s1369,s1370] (by decide) (by decide)
  · decide +kernel
  · simp only [List.forall_mem_cons]
    exact ⟨s88_bad,s223_bad,s1357_bad,s564_bad,s640_bad,s1358_bad,s709_bad,s840_bad,s1359_bad,s1049_bad,s1167_bad,s1360_bad,s1296_bad,s1343_bad,s1346_bad,s1355_bad,s1361_bad,s1362_bad,s1363_bad,s1364_bad,s1365_bad,s1366_bad,s1367_bad,s1368_bad,s1369_bad,s1370_bad,by simp⟩

def s1372 : List W := [w1,w4,w21,w31,w45,w53,w59,w70,w81]

set_option maxRecDepth 16000 in
set_option maxHeartbeats 8000000 in
lemma s1372_bad : bad 8 s1372 := by
  exact ns 8 s1372 (by decide) (by decide +kernel)

def s1373 : List W := [w1,w4,w21,w38,w45,w53,w59,w70,w81]

set_option maxRecDepth 16000 in
set_option maxHeartbeats 8000000 in
lemma s1373_bad : bad 8 s1373 := by
  exact ns 8 s1373 (by decide) (by decide +kernel)

def s1374 : List W := [w1,w4,w21,w31,w38,w53,w59,w70,w87]

set_option maxRecDepth 16000 in
set_option maxHeartbeats 8000000 in
lemma s1374_bad : bad 8 s1374 := by
  exact ns 8 s1374 (by decide) (by decide +kernel)

def s1375 : List W := [w1,w4,w21,w31,w38,w53,w59,w70,w91]

set_option maxRecDepth 16000 in
set_option maxHeartbeats 8000000 in
lemma s1375_bad : bad 8 s1375 := by
  exact ns 8 s1375 (by decide) (by decide +kernel)

def s1376 : List W := [w1,w4,w21,w31,w38,w53,w69,w70,w81]

set_option maxRecDepth 16000 in
set_option maxHeartbeats 8000000 in
lemma s1376_bad : bad 8 s1376 := by
  exact ns 8 s1376 (by decide) (by decide +kernel)

def s1377 : List W := [w1,w4,w21,w31,w38,w53,w59,w80,w81]

set_option maxRecDepth 16000 in
set_option maxHeartbeats 8000000 in
lemma s1377_bad : bad 8 s1377 := by
  exact ns 8 s1377 (by decide) (by decide +kernel)

def s1378 : List W := [w1,w4,w21,w32,w38,w53,w70,w101]

set_option maxRecDepth 16000 in
set_option maxHeartbeats 8000000 in
lemma s1378_bad : bad 7 s1378 := by
  exact ns 7 s1378 (by decide) (by decide +kernel)

def s1379 : List W := [w4,w21,w31,w32,w38,w53,w70,w101]

set_option maxRecDepth 16000 in
set_option maxHeartbeats 8000000 in
lemma s1379_bad : bad 7 s1379 := by
  exact ns 7 s1379 (by decide) (by decide +kernel)

def s1380 : List W := [w1,w4,w21,w31,w39,w53,w70,w101]

set_option maxRecDepth 16000 in
set_option maxHeartbeats 8000000 in
lemma s1380_bad : bad 7 s1380 := by
  exact ns 7 s1380 (by decide) (by decide +kernel)

def s1381 : List W := [w4,w21,w31,w38,w39,w53,w70,w101]

set_option maxRecDepth 16000 in
set_option maxHeartbeats 8000000 in
lemma s1381_bad : bad 7 s1381 := by
  exact ns 7 s1381 (by decide) (by decide +kernel)

def s1382 : List W := [w1,w4,w21,w31,w38,w53,w70,w102]

set_option maxRecDepth 16000 in
set_option maxHeartbeats 8000000 in
lemma s1382_bad : bad 7 s1382 := by
  exact ns 7 s1382 (by decide) (by decide +kernel)

def s1383 : List W := [w1,w4,w21,w33,w38,w53,w70,w101]

set_option maxRecDepth 16000 in
set_option maxHeartbeats 8000000 in
lemma s1383_bad : bad 7 s1383 := by
  exact ns 7 s1383 (by decide) (by decide +kernel)

def s1384 : List W := [w1,w4,w21,w31,w40,w53,w70,w101]

set_option maxRecDepth 16000 in
set_option maxHeartbeats 8000000 in
lemma s1384_bad : bad 7 s1384 := by
  exact ns 7 s1384 (by decide) (by decide +kernel)

def s1385 : List W := [w1,w4,w21,w31,w38,w53,w71,w101]

set_option maxRecDepth 16000 in
set_option maxHeartbeats 8000000 in
lemma s1385_bad : bad 7 s1385 := by
  exact ns 7 s1385 (by decide) (by decide +kernel)

def s1386 : List W := [w1,w4,w21,w31,w45,w53,w70,w101]

set_option maxRecDepth 16000 in
set_option maxHeartbeats 8000000 in
lemma s1386_bad : bad 7 s1386 := by
  exact ns 7 s1386 (by decide) (by decide +kernel)

def s1387 : List W := [w1,w4,w21,w38,w45,w53,w70,w101]

set_option maxRecDepth 16000 in
set_option maxHeartbeats 8000000 in
lemma s1387_bad : bad 7 s1387 := by
  exact ns 7 s1387 (by decide) (by decide +kernel)

def s1388 : List W := [w1,w4,w6,w21,w38,w53,w70,w101]

set_option maxRecDepth 16000 in
set_option maxHeartbeats 8000000 in
lemma s1388_bad : bad 7 s1388 := by
  exact ns 7 s1388 (by decide) (by decide +kernel)

def s1389 : List W := [w1,w4,w9,w21,w31,w53,w70,w101]

set_option maxRecDepth 16000 in
set_option maxHeartbeats 8000000 in
lemma s1389_bad : bad 7 s1389 := by
  exact ns 7 s1389 (by decide) (by decide +kernel)

def s1390 : List W := [w1,w4,w21,w31,w38,w53,w80,w101]

set_option maxRecDepth 16000 in
set_option maxHeartbeats 8000000 in
lemma s1390_bad : bad 7 s1390 := by
  exact ns 7 s1390 (by decide) (by decide +kernel)

def s1391 : List W := [w1,w4,w21,w31,w38,w53,w70,w101]

set_option maxRecDepth 16000 in
set_option maxHeartbeats 8000000 in
lemma s1391_bad : bad 8 s1391 := by
  apply np 7 s1391 [s97,s1378,s1379,s325,s1380,s1381,s641,s1382,s1383,s1384,s1385,s1297,s1347,s1365,s1386,s1387,s1388,s1389,s1390] (by decide) (by decide)
  · decide +kernel
  · simp only [List.forall_mem_cons]
    exact ⟨s97_bad,s1378_bad,s1379_bad,s325_bad,s1380_bad,s1381_bad,s641_bad,s1382_bad,s1383_bad,s1384_bad,s1385_bad,s1297_bad,s1347_bad,s1365_bad,s1386_bad,s1387_bad,s1388_bad,s1389_bad,s1390_bad,by simp⟩

def s1392 : List W := [w1,w4,w21,w31,w38,w53,w59,w70,w101]

set_option maxRecDepth 16000 in
set_option maxHeartbeats 8000000 in
lemma s1392_bad : bad 8 s1392 := by
  exact ns 8 s1392 (by decide) (by decide +kernel)

def s1393 : List W := [w1,w4,w21,w31,w38,w53,w70,w81,w101]

set_option maxRecDepth 16000 in
set_option maxHeartbeats 8000000 in
lemma s1393_bad : bad 8 s1393 := by
  exact ns 8 s1393 (by decide) (by decide +kernel)

def s1394 : List W := [w1,w4,w21,w32,w38,w53,w59,w104]

set_option maxRecDepth 16000 in
set_option maxHeartbeats 8000000 in
lemma s1394_bad : bad 7 s1394 := by
  exact ns 7 s1394 (by decide) (by decide +kernel)

def s1395 : List W := [w1,w4,w21,w31,w39,w53,w59,w104]

set_option maxRecDepth 16000 in
set_option maxHeartbeats 8000000 in
lemma s1395_bad : bad 7 s1395 := by
  exact ns 7 s1395 (by decide) (by decide +kernel)

def s1396 : List W := [w1,w4,w21,w31,w38,w53,w60,w104]

set_option maxRecDepth 16000 in
set_option maxHeartbeats 8000000 in
lemma s1396_bad : bad 7 s1396 := by
  exact ns 7 s1396 (by decide) (by decide +kernel)

def s1397 : List W := [w1,w4,w21,w33,w38,w53,w59,w104]

set_option maxRecDepth 16000 in
set_option maxHeartbeats 8000000 in
lemma s1397_bad : bad 7 s1397 := by
  exact ns 7 s1397 (by decide) (by decide +kernel)

def s1398 : List W := [w1,w21,w31,w33,w38,w53,w59,w104]

set_option maxRecDepth 16000 in
set_option maxHeartbeats 8000000 in
lemma s1398_bad : bad 7 s1398 := by
  exact ns 7 s1398 (by decide) (by decide +kernel)

def s1399 : List W := [w1,w4,w21,w31,w40,w53,w59,w104]

set_option maxRecDepth 16000 in
set_option maxHeartbeats 8000000 in
lemma s1399_bad : bad 7 s1399 := by
  exact ns 7 s1399 (by decide) (by decide +kernel)

def s1400 : List W := [w1,w21,w31,w38,w40,w53,w59,w104]

set_option maxRecDepth 16000 in
set_option maxHeartbeats 8000000 in
lemma s1400_bad : bad 7 s1400 := by
  exact ns 7 s1400 (by decide) (by decide +kernel)

def s1401 : List W := [w1,w4,w21,w31,w38,w53,w59,w105]

set_option maxRecDepth 16000 in
set_option maxHeartbeats 8000000 in
lemma s1401_bad : bad 7 s1401 := by
  exact ns 7 s1401 (by decide) (by decide +kernel)

def s1402 : List W := [w1,w4,w21,w31,w45,w53,w59,w104]

set_option maxRecDepth 16000 in
set_option maxHeartbeats 8000000 in
lemma s1402_bad : bad 7 s1402 := by
  exact ns 7 s1402 (by decide) (by decide +kernel)

def s1403 : List W := [w1,w4,w21,w38,w45,w53,w59,w104]

set_option maxRecDepth 16000 in
set_option maxHeartbeats 8000000 in
lemma s1403_bad : bad 7 s1403 := by
  exact ns 7 s1403 (by decide) (by decide +kernel)

def s1404 : List W := [w1,w4,w6,w21,w38,w53,w59,w104]

set_option maxRecDepth 16000 in
set_option maxHeartbeats 8000000 in
lemma s1404_bad : bad 7 s1404 := by
  exact ns 7 s1404 (by decide) (by decide +kernel)

def s1405 : List W := [w1,w4,w9,w21,w31,w53,w59,w104]

set_option maxRecDepth 16000 in
set_option maxHeartbeats 8000000 in
lemma s1405_bad : bad 7 s1405 := by
  exact ns 7 s1405 (by decide) (by decide +kernel)

def s1406 : List W := [w1,w4,w21,w31,w38,w53,w69,w104]

set_option maxRecDepth 16000 in
set_option maxHeartbeats 8000000 in
lemma s1406_bad : bad 7 s1406 := by
  exact ns 7 s1406 (by decide) (by decide +kernel)

def s1407 : List W := [w1,w4,w21,w31,w38,w53,w59,w104]

set_option maxRecDepth 16000 in
set_option maxHeartbeats 8000000 in
lemma s1407_bad : bad 8 s1407 := by
  apply np 7 s1407 [s1394,s1395,s1396,s719,s1397,s1398,s906,s1399,s1400,s1050,s1401,s1298,s1344,s1368,s1402,s1403,s1404,s1405,s1406] (by decide) (by decide)
  · decide +kernel
  · simp only [List.forall_mem_cons]
    exact ⟨s1394_bad,s1395_bad,s1396_bad,s719_bad,s1397_bad,s1398_bad,s906_bad,s1399_bad,s1400_bad,s1050_bad,s1401_bad,s1298_bad,s1344_bad,s1368_bad,s1402_bad,s1403_bad,s1404_bad,s1405_bad,s1406_bad,by simp⟩

def s1408 : List W := [w1,w4,w21,w31,w38,w53,w59,w70,w104]

set_option maxRecDepth 16000 in
set_option maxHeartbeats 8000000 in
lemma s1408_bad : bad 8 s1408 := by
  exact ns 8 s1408 (by decide) (by decide +kernel)

def s1409 : List W := [w1,w4,w21,w31,w38,w53,w59,w81,w104]

set_option maxRecDepth 16000 in
set_option maxHeartbeats 8000000 in
lemma s1409_bad : bad 8 s1409 := by
  exact ns 8 s1409 (by decide) (by decide +kernel)

def s1410 : List W := [w1,w4,w21,w31,w38,w53,w59,w70,w81]

set_option maxRecDepth 16000 in
set_option maxHeartbeats 8000000 in
lemma s1410_bad : bad 9 s1410 := by
  apply np 8 s1410 [s101,s216,s238,s329,s418,s428,s558,s642,s7,s722,s835,s853,s909,s996,s1004,s1051,s1162,s664,s1299,s1345,s1348,s1356,s1371,s1372,s1373,s1322,s1374,s1334,s1375,s1376,s1377,s1391,s1392,s1393,s1407,s1408,s1409] (by decide) (by decide)
  · decide +kernel
  · simp only [List.forall_mem_cons]
    exact ⟨s101_bad,s216_bad,s238_bad,s329_bad,s418_bad,s428_bad,s558_bad,s642_bad,s7_bad,s722_bad,s835_bad,s853_bad,s909_bad,s996_bad,s1004_bad,s1051_bad,s1162_bad,s664_bad,s1299_bad,s1345_bad,s1348_bad,s1356_bad,s1371_bad,s1372_bad,s1373_bad,s1322_bad,s1374_bad,s1334_bad,s1375_bad,s1376_bad,s1377_bad,s1391_bad,s1392_bad,s1393_bad,s1407_bad,s1408_bad,s1409_bad,by simp⟩

def s1411 : List W := [w1,w4,w21,w31,w38,w53,w63,w70,w81]

set_option maxRecDepth 16000 in
set_option maxHeartbeats 8000000 in
lemma s1411_bad : bad 8 s1411 := by
  exact ns 8 s1411 (by decide) (by decide +kernel)

def s1412 : List W := [w1,w4,w21,w31,w38,w53,w59,w74,w81]

set_option maxRecDepth 16000 in
set_option maxHeartbeats 8000000 in
lemma s1412_bad : bad 8 s1412 := by
  exact ns 8 s1412 (by decide) (by decide +kernel)

def s1413 : List W := [w1,w4,w15,w21,w45,w53,w59,w70,w81]

set_option maxRecDepth 16000 in
set_option maxHeartbeats 8000000 in
lemma s1413_bad : bad 8 s1413 := by
  exact ns 8 s1413 (by decide) (by decide +kernel)

def s1414 : List W := [w1,w4,w15,w21,w38,w53,w59,w70,w87]

set_option maxRecDepth 16000 in
set_option maxHeartbeats 8000000 in
lemma s1414_bad : bad 8 s1414 := by
  exact ns 8 s1414 (by decide) (by decide +kernel)

def s1415 : List W := [w1,w4,w15,w21,w31,w53,w59,w70,w91]

set_option maxRecDepth 16000 in
set_option maxHeartbeats 8000000 in
lemma s1415_bad : bad 8 s1415 := by
  exact ns 8 s1415 (by decide) (by decide +kernel)

def s1416 : List W := [w1,w4,w15,w21,w31,w38,w53,w70,w101]

set_option maxRecDepth 16000 in
set_option maxHeartbeats 8000000 in
lemma s1416_bad : bad 8 s1416 := by
  exact ns 8 s1416 (by decide) (by decide +kernel)

def s1417 : List W := [w1,w4,w15,w21,w31,w38,w53,w59,w104]

set_option maxRecDepth 16000 in
set_option maxHeartbeats 8000000 in
lemma s1417_bad : bad 8 s1417 := by
  exact ns 8 s1417 (by decide) (by decide +kernel)

def s1418 : List W := [w1,w4,w15,w21,w31,w38,w53,w59,w70,w81]

set_option maxRecDepth 16000 in
set_option maxHeartbeats 8000000 in
lemma s1418_bad : bad 9 s1418 := by
  apply np 8 s1418 [s102,s330,s723,s910,s1265,s1322,s1334,s1411,s1412,s1413,s1414,s1415,s1416,s1417] (by decide) (by decide)
  · decide +kernel
  · simp only [List.forall_mem_cons]
    exact ⟨s102_bad,s330_bad,s723_bad,s910_bad,s1265_bad,s1322_bad,s1334_bad,s1411_bad,s1412_bad,s1413_bad,s1414_bad,s1415_bad,s1416_bad,s1417_bad,by simp⟩

def s1419 : List W := [w1,w4,w21,w45,w53,w68,w70,w81]

set_option maxRecDepth 16000 in
set_option maxHeartbeats 8000000 in
lemma s1419_bad : bad 7 s1419 := by
  exact ns 7 s1419 (by decide) (by decide +kernel)

def s1420 : List W := [w1,w4,w21,w45,w53,w59,w79,w81]

set_option maxRecDepth 16000 in
set_option maxHeartbeats 8000000 in
lemma s1420_bad : bad 7 s1420 := by
  exact ns 7 s1420 (by decide) (by decide +kernel)

def s1421 : List W := [w1,w4,w21,w45,w53,w59,w70,w98]

set_option maxRecDepth 16000 in
set_option maxHeartbeats 8000000 in
lemma s1421_bad : bad 7 s1421 := by
  exact ns 7 s1421 (by decide) (by decide +kernel)

def s1422 : List W := [w1,w4,w21,w45,w49,w69,w70,w81]

set_option maxRecDepth 16000 in
set_option maxHeartbeats 8000000 in
lemma s1422_bad : bad 7 s1422 := by
  exact ns 7 s1422 (by decide) (by decide +kernel)

def s1423 : List W := [w1,w4,w21,w45,w49,w59,w80,w81]

set_option maxRecDepth 16000 in
set_option maxHeartbeats 8000000 in
lemma s1423_bad : bad 7 s1423 := by
  exact ns 7 s1423 (by decide) (by decide +kernel)

def s1424 : List W := [w1,w4,w21,w45,w49,w53,w70,w101]

set_option maxRecDepth 16000 in
set_option maxHeartbeats 8000000 in
lemma s1424_bad : bad 7 s1424 := by
  exact ns 7 s1424 (by decide) (by decide +kernel)

def s1425 : List W := [w1,w4,w21,w45,w49,w53,w59,w104]

set_option maxRecDepth 16000 in
set_option maxHeartbeats 8000000 in
lemma s1425_bad : bad 7 s1425 := by
  exact ns 7 s1425 (by decide) (by decide +kernel)

def s1426 : List W := [w1,w4,w21,w45,w49,w53,w59,w70,w81]

set_option maxRecDepth 16000 in
set_option maxHeartbeats 8000000 in
lemma s1426_bad : bad 8 s1426 := by
  apply np 7 s1426 [s151,s510,s772,s1119,s222,s1419,s1420,s1421,s1422,s1423,s1424,s1425] (by decide) (by decide)
  · decide +kernel
  · simp only [List.forall_mem_cons]
    exact ⟨s151_bad,s510_bad,s772_bad,s1119_bad,s222_bad,s1419_bad,s1420_bad,s1421_bad,s1422_bad,s1423_bad,s1424_bad,s1425_bad,by simp⟩

def s1427 : List W := [w1,w4,w21,w31,w38,w53,w68,w70,w81]

set_option maxRecDepth 16000 in
set_option maxHeartbeats 8000000 in
lemma s1427_bad : bad 8 s1427 := by
  exact ns 8 s1427 (by decide) (by decide +kernel)

def s1428 : List W := [w1,w4,w21,w31,w38,w53,w59,w79,w81]

set_option maxRecDepth 16000 in
set_option maxHeartbeats 8000000 in
lemma s1428_bad : bad 8 s1428 := by
  exact ns 8 s1428 (by decide) (by decide +kernel)

def s1429 : List W := [w4,w21,w32,w38,w53,w59,w70,w98]

set_option maxRecDepth 16000 in
set_option maxHeartbeats 8000000 in
lemma s1429_bad : bad 7 s1429 := by
  exact ns 7 s1429 (by decide) (by decide +kernel)

def s1430 : List W := [w4,w21,w31,w39,w53,w59,w70,w98]

set_option maxRecDepth 16000 in
set_option maxHeartbeats 8000000 in
lemma s1430_bad : bad 7 s1430 := by
  exact ns 7 s1430 (by decide) (by decide +kernel)

def s1431 : List W := [w4,w21,w31,w38,w53,w60,w70,w98]

set_option maxRecDepth 16000 in
set_option maxHeartbeats 8000000 in
lemma s1431_bad : bad 7 s1431 := by
  exact ns 7 s1431 (by decide) (by decide +kernel)

def s1432 : List W := [w1,w21,w33,w38,w53,w59,w70,w98]

set_option maxRecDepth 16000 in
set_option maxHeartbeats 8000000 in
lemma s1432_bad : bad 7 s1432 := by
  exact ns 7 s1432 (by decide) (by decide +kernel)

def s1433 : List W := [w1,w21,w31,w40,w53,w59,w70,w98]

set_option maxRecDepth 16000 in
set_option maxHeartbeats 8000000 in
lemma s1433_bad : bad 7 s1433 := by
  exact ns 7 s1433 (by decide) (by decide +kernel)

def s1434 : List W := [w1,w21,w31,w38,w53,w59,w71,w98]

set_option maxRecDepth 16000 in
set_option maxHeartbeats 8000000 in
lemma s1434_bad : bad 7 s1434 := by
  exact ns 7 s1434 (by decide) (by decide +kernel)

def s1435 : List W := [w1,w4,w21,w31,w38,w69,w70,w98]

set_option maxRecDepth 16000 in
set_option maxHeartbeats 8000000 in
lemma s1435_bad : bad 7 s1435 := by
  exact ns 7 s1435 (by decide) (by decide +kernel)

def s1436 : List W := [w1,w4,w21,w31,w38,w59,w80,w98]

set_option maxRecDepth 16000 in
set_option maxHeartbeats 8000000 in
lemma s1436_bad : bad 7 s1436 := by
  exact ns 7 s1436 (by decide) (by decide +kernel)

def s1437 : List W := [w1,w4,w21,w31,w38,w53,w70,w103]

set_option maxRecDepth 16000 in
set_option maxHeartbeats 8000000 in
lemma s1437_bad : bad 7 s1437 := by
  exact ns 7 s1437 (by decide) (by decide +kernel)

def s1438 : List W := [w1,w4,w21,w31,w38,w53,w59,w106]

set_option maxRecDepth 16000 in
set_option maxHeartbeats 8000000 in
lemma s1438_bad : bad 7 s1438 := by
  exact ns 7 s1438 (by decide) (by decide +kernel)

def s1439 : List W := [w1,w4,w21,w31,w38,w53,w59,w70,w98]

set_option maxRecDepth 16000 in
set_option maxHeartbeats 8000000 in
lemma s1439_bad : bad 8 s1439 := by
  apply np 7 s1439 [s1429,s1430,s1431,s1432,s1433,s1434,s1421,s1435,s1436,s1437,s1438] (by decide) (by decide)
  · decide +kernel
  · simp only [List.forall_mem_cons]
    exact ⟨s1429_bad,s1430_bad,s1431_bad,s1432_bad,s1433_bad,s1434_bad,s1421_bad,s1435_bad,s1436_bad,s1437_bad,s1438_bad,by simp⟩

def s1440 : List W := [w1,w4,w21,w31,w38,w69,w79,w81]

set_option maxRecDepth 16000 in
set_option maxHeartbeats 8000000 in
lemma s1440_bad : bad 7 s1440 := by
  exact ns 7 s1440 (by decide) (by decide +kernel)

def s1441 : List W := [w1,w4,w21,w31,w38,w49,w69,w104]

set_option maxRecDepth 16000 in
set_option maxHeartbeats 8000000 in
lemma s1441_bad : bad 7 s1441 := by
  exact ns 7 s1441 (by decide) (by decide +kernel)

def s1442 : List W := [w1,w4,w21,w31,w38,w49,w69,w70,w81]

set_option maxRecDepth 16000 in
set_option maxHeartbeats 8000000 in
lemma s1442_bad : bad 8 s1442 := by
  apply np 7 s1442 [s736,s922,s1422,s1440,s1435,s1441] (by decide) (by decide)
  · decide +kernel
  · simp only [List.forall_mem_cons]
    exact ⟨s736_bad,s922_bad,s1422_bad,s1440_bad,s1435_bad,s1441_bad,by simp⟩

def s1443 : List W := [w1,w4,w21,w31,w38,w68,w80,w81]

set_option maxRecDepth 16000 in
set_option maxHeartbeats 8000000 in
lemma s1443_bad : bad 7 s1443 := by
  exact ns 7 s1443 (by decide) (by decide +kernel)

def s1444 : List W := [w1,w4,w21,w31,w38,w49,w80,w101]

set_option maxRecDepth 16000 in
set_option maxHeartbeats 8000000 in
lemma s1444_bad : bad 7 s1444 := by
  exact ns 7 s1444 (by decide) (by decide +kernel)

def s1445 : List W := [w1,w4,w21,w31,w38,w49,w59,w80,w81]

set_option maxRecDepth 16000 in
set_option maxHeartbeats 8000000 in
lemma s1445_bad : bad 8 s1445 := by
  apply np 7 s1445 [s117,s344,s1423,s1443,s1436,s1444] (by decide) (by decide)
  · decide +kernel
  · simp only [List.forall_mem_cons]
    exact ⟨s117_bad,s344_bad,s1423_bad,s1443_bad,s1436_bad,s1444_bad,by simp⟩

def s1446 : List W := [w1,w4,w21,w31,w38,w49,w53,w70,w101]

set_option maxRecDepth 16000 in
set_option maxHeartbeats 8000000 in
lemma s1446_bad : bad 8 s1446 := by
  exact ns 8 s1446 (by decide) (by decide +kernel)

def s1447 : List W := [w1,w4,w21,w31,w38,w49,w53,w59,w104]

set_option maxRecDepth 16000 in
set_option maxHeartbeats 8000000 in
lemma s1447_bad : bad 8 s1447 := by
  exact ns 8 s1447 (by decide) (by decide +kernel)

def s1448 : List W := [w1,w4,w21,w31,w38,w49,w53,w59,w70,w81]

set_option maxRecDepth 16000 in
set_option maxHeartbeats 8000000 in
lemma s1448_bad : bad 9 s1448 := by
  apply np 8 s1448 [s103,s331,s468,s724,s911,s1080,s1426,s1427,s1428,s1439,s1442,s1445,s1446,s1447] (by decide) (by decide)
  · decide +kernel
  · simp only [List.forall_mem_cons]
    exact ⟨s103_bad,s331_bad,s468_bad,s724_bad,s911_bad,s1080_bad,s1426_bad,s1427_bad,s1428_bad,s1439_bad,s1442_bad,s1445_bad,s1446_bad,s1447_bad,by simp⟩

def s1449 : List W := [w1,w4,w31,w38,w57,w63,w77,w81]

set_option maxRecDepth 16000 in
set_option maxHeartbeats 8000000 in
lemma s1449_bad : bad 7 s1449 := by
  exact ns 7 s1449 (by decide) (by decide +kernel)

def s1450 : List W := [w1,w4,w18,w31,w38,w57,w63,w70]

set_option maxRecDepth 16000 in
set_option maxHeartbeats 8000000 in
lemma s1450_bad : bad 7 s1450 := by
  exact ns 7 s1450 (by decide) (by decide +kernel)

def s1451 : List W := [w1,w4,w21,w45,w57,w63,w70,w81]

set_option maxRecDepth 16000 in
set_option maxHeartbeats 8000000 in
lemma s1451_bad : bad 7 s1451 := by
  exact ns 7 s1451 (by decide) (by decide +kernel)

def s1452 : List W := [w1,w4,w21,w31,w38,w57,w63,w104]

set_option maxRecDepth 16000 in
set_option maxHeartbeats 8000000 in
lemma s1452_bad : bad 7 s1452 := by
  exact ns 7 s1452 (by decide) (by decide +kernel)

def s1453 : List W := [w1,w4,w21,w31,w38,w57,w63,w70,w81]

set_option maxRecDepth 16000 in
set_option maxHeartbeats 8000000 in
lemma s1453_bad : bad 8 s1453 := by
  apply np 7 s1453 [s727,s914,s1272,s1449,s1450,s1451,s1452] (by decide) (by decide)
  · decide +kernel
  · simp only [List.forall_mem_cons]
    exact ⟨s727_bad,s914_bad,s1272_bad,s1449_bad,s1450_bad,s1451_bad,s1452_bad,by simp⟩

def s1454 : List W := [w1,w4,w21,w31,w38,w49,w63,w77,w81]

set_option maxRecDepth 16000 in
set_option maxHeartbeats 8000000 in
lemma s1454_bad : bad 8 s1454 := by
  exact ns 8 s1454 (by decide) (by decide +kernel)

def s1455 : List W := [w4,w19,w21,w31,w38,w49,w63,w70]

set_option maxRecDepth 16000 in
set_option maxHeartbeats 8000000 in
lemma s1455_bad : bad 7 s1455 := by
  exact ns 7 s1455 (by decide) (by decide +kernel)

def s1456 : List W := [w1,w20,w21,w31,w38,w49,w63,w70]

set_option maxRecDepth 16000 in
set_option maxHeartbeats 8000000 in
lemma s1456_bad : bad 7 s1456 := by
  exact ns 7 s1456 (by decide) (by decide +kernel)

def s1457 : List W := [w1,w4,w21,w35,w38,w49,w63,w70]

set_option maxRecDepth 16000 in
set_option maxHeartbeats 8000000 in
lemma s1457_bad : bad 7 s1457 := by
  exact ns 7 s1457 (by decide) (by decide +kernel)

def s1458 : List W := [w1,w4,w21,w31,w42,w49,w63,w70]

set_option maxRecDepth 16000 in
set_option maxHeartbeats 8000000 in
lemma s1458_bad : bad 7 s1458 := by
  exact ns 7 s1458 (by decide) (by decide +kernel)

def s1459 : List W := [w1,w4,w21,w31,w38,w56,w63,w70]

set_option maxRecDepth 16000 in
set_option maxHeartbeats 8000000 in
lemma s1459_bad : bad 7 s1459 := by
  exact ns 7 s1459 (by decide) (by decide +kernel)

def s1460 : List W := [w1,w4,w21,w31,w38,w49,w63,w75]

set_option maxRecDepth 16000 in
set_option maxHeartbeats 8000000 in
lemma s1460_bad : bad 7 s1460 := by
  exact ns 7 s1460 (by decide) (by decide +kernel)

def s1461 : List W := [w1,w4,w18,w21,w45,w49,w63,w70]

set_option maxRecDepth 16000 in
set_option maxHeartbeats 8000000 in
lemma s1461_bad : bad 7 s1461 := by
  exact ns 7 s1461 (by decide) (by decide +kernel)

def s1462 : List W := [w1,w4,w18,w21,w31,w38,w49,w63,w70]

set_option maxRecDepth 16000 in
set_option maxHeartbeats 8000000 in
lemma s1462_bad : bad 8 s1462 := by
  apply np 7 s1462 [s1455,s1456,s729,s916,s1457,s1458,s1459,s1460,s1450,s1461] (by decide) (by decide)
  · decide +kernel
  · simp only [List.forall_mem_cons]
    exact ⟨s1455_bad,s1456_bad,s729_bad,s916_bad,s1457_bad,s1458_bad,s1459_bad,s1460_bad,s1450_bad,s1461_bad,by simp⟩

def s1463 : List W := [w4,w21,w45,w46,w49,w63,w70,w81]

set_option maxRecDepth 16000 in
set_option maxHeartbeats 8000000 in
lemma s1463_bad : bad 7 s1463 := by
  exact ns 7 s1463 (by decide) (by decide +kernel)

def s1464 : List W := [w1,w4,w21,w45,w49,w63,w70,w83]

set_option maxRecDepth 16000 in
set_option maxHeartbeats 8000000 in
lemma s1464_bad : bad 7 s1464 := by
  exact ns 7 s1464 (by decide) (by decide +kernel)

def s1465 : List W := [w1,w21,w45,w47,w49,w63,w70,w81]

set_option maxRecDepth 16000 in
set_option maxHeartbeats 8000000 in
lemma s1465_bad : bad 7 s1465 := by
  exact ns 7 s1465 (by decide) (by decide +kernel)

def s1466 : List W := [w1,w4,w21,w45,w49,w63,w70,w85]

set_option maxRecDepth 16000 in
set_option maxHeartbeats 8000000 in
lemma s1466_bad : bad 7 s1466 := by
  exact ns 7 s1466 (by decide) (by decide +kernel)

def s1467 : List W := [w1,w4,w21,w45,w49,w63,w77,w81]

set_option maxRecDepth 16000 in
set_option maxHeartbeats 8000000 in
lemma s1467_bad : bad 7 s1467 := by
  exact ns 7 s1467 (by decide) (by decide +kernel)

def s1468 : List W := [w1,w4,w12,w21,w49,w63,w70,w81]

set_option maxRecDepth 16000 in
set_option maxHeartbeats 8000000 in
lemma s1468_bad : bad 7 s1468 := by
  exact ns 7 s1468 (by decide) (by decide +kernel)

def s1469 : List W := [w1,w4,w21,w45,w49,w63,w70,w95]

set_option maxRecDepth 16000 in
set_option maxHeartbeats 8000000 in
lemma s1469_bad : bad 7 s1469 := by
  exact ns 7 s1469 (by decide) (by decide +kernel)

def s1470 : List W := [w1,w4,w21,w45,w49,w63,w79,w81]

set_option maxRecDepth 16000 in
set_option maxHeartbeats 8000000 in
lemma s1470_bad : bad 7 s1470 := by
  exact ns 7 s1470 (by decide) (by decide +kernel)

def s1471 : List W := [w1,w4,w21,w45,w63,w70,w98]

set_option maxRecDepth 16000 in
set_option maxHeartbeats 8000000 in
lemma s1471_bad : bad 7 s1471 := by
  exact ns 7 s1471 (by decide) (by decide +kernel)

def s1472 : List W := [w1,w4,w21,w45,w49,w63,w70,w98]

set_option maxRecDepth 16000 in
set_option maxHeartbeats 8000000 in
lemma s1472_bad : bad 7 s1472 := by
  exact ns 7 s1472 (by decide) (by decide +kernel)

def s1473 : List W := [w1,w4,w21,w45,w63,w70,w81,w98]

set_option maxRecDepth 16000 in
set_option maxHeartbeats 8000000 in
lemma s1473_bad : bad 7 s1473 := by
  exact ns 7 s1473 (by decide) (by decide +kernel)

def s1474 : List W := [w1,w4,w21,w45,w49,w63,w104]

set_option maxRecDepth 16000 in
set_option maxHeartbeats 8000000 in
lemma s1474_bad : bad 7 s1474 := by
  exact ns 7 s1474 (by decide) (by decide +kernel)

def s1475 : List W := [w1,w4,w21,w45,w49,w63,w70,w104]

set_option maxRecDepth 16000 in
set_option maxHeartbeats 8000000 in
lemma s1475_bad : bad 7 s1475 := by
  exact ns 7 s1475 (by decide) (by decide +kernel)

def s1476 : List W := [w1,w4,w21,w45,w49,w63,w81,w104]

set_option maxRecDepth 16000 in
set_option maxHeartbeats 8000000 in
lemma s1476_bad : bad 7 s1476 := by
  exact ns 7 s1476 (by decide) (by decide +kernel)

def s1477 : List W := [w1,w4,w21,w45,w49,w63,w70,w81]

set_option maxRecDepth 16000 in
set_option maxHeartbeats 8000000 in
lemma s1477_bad : bad 8 s1477 := by
  apply np 7 s1477 [s1463,s647,s1464,s730,s841,s1465,s1168,s1466,s1451,s1302,s1467,s1461,s1468,s1469,s1422,s1470,s1471,s1472,s1473,s1474,s1475,s1476] (by decide) (by decide)
  · decide +kernel
  · simp only [List.forall_mem_cons]
    exact ⟨s1463_bad,s647_bad,s1464_bad,s730_bad,s841_bad,s1465_bad,s1168_bad,s1466_bad,s1451_bad,s1302_bad,s1467_bad,s1461_bad,s1468_bad,s1469_bad,s1422_bad,s1470_bad,s1471_bad,s1472_bad,s1473_bad,s1474_bad,s1475_bad,s1476_bad,by simp⟩

def s1478 : List W := [w1,w4,w21,w31,w45,w49,w63,w70,w81]

set_option maxRecDepth 16000 in
set_option maxHeartbeats 8000000 in
lemma s1478_bad : bad 8 s1478 := by
  exact ns 8 s1478 (by decide) (by decide +kernel)

def s1479 : List W := [w1,w4,w21,w38,w45,w49,w63,w70,w81]

set_option maxRecDepth 16000 in
set_option maxHeartbeats 8000000 in
lemma s1479_bad : bad 8 s1479 := by
  exact ns 8 s1479 (by decide) (by decide +kernel)

def s1480 : List W := [w1,w4,w21,w31,w38,w49,w63,w70,w87]

set_option maxRecDepth 16000 in
set_option maxHeartbeats 8000000 in
lemma s1480_bad : bad 8 s1480 := by
  exact ns 8 s1480 (by decide) (by decide +kernel)

def s1481 : List W := [w1,w4,w21,w31,w38,w49,w63,w70,w91]

set_option maxRecDepth 16000 in
set_option maxHeartbeats 8000000 in
lemma s1481_bad : bad 8 s1481 := by
  exact ns 8 s1481 (by decide) (by decide +kernel)

def s1482 : List W := [w1,w4,w21,w31,w38,w49,w63,w79,w81]

set_option maxRecDepth 16000 in
set_option maxHeartbeats 8000000 in
lemma s1482_bad : bad 8 s1482 := by
  exact ns 8 s1482 (by decide) (by decide +kernel)

def s1483 : List W := [w1,w4,w21,w31,w38,w63,w70,w98]

set_option maxRecDepth 16000 in
set_option maxHeartbeats 8000000 in
lemma s1483_bad : bad 8 s1483 := by
  exact ns 8 s1483 (by decide) (by decide +kernel)

def s1484 : List W := [w1,w4,w21,w31,w38,w49,w63,w70,w98]

set_option maxRecDepth 16000 in
set_option maxHeartbeats 8000000 in
lemma s1484_bad : bad 8 s1484 := by
  exact ns 8 s1484 (by decide) (by decide +kernel)

def s1485 : List W := [w1,w4,w21,w31,w38,w63,w70,w81,w98]

set_option maxRecDepth 16000 in
set_option maxHeartbeats 8000000 in
lemma s1485_bad : bad 8 s1485 := by
  exact ns 8 s1485 (by decide) (by decide +kernel)

def s1486 : List W := [w1,w4,w21,w33,w38,w49,w63,w104]

set_option maxRecDepth 16000 in
set_option maxHeartbeats 8000000 in
lemma s1486_bad : bad 7 s1486 := by
  exact ns 7 s1486 (by decide) (by decide +kernel)

def s1487 : List W := [w1,w21,w31,w33,w38,w49,w63,w104]

set_option maxRecDepth 16000 in
set_option maxHeartbeats 8000000 in
lemma s1487_bad : bad 7 s1487 := by
  exact ns 7 s1487 (by decide) (by decide +kernel)

def s1488 : List W := [w1,w4,w21,w31,w40,w49,w63,w104]

set_option maxRecDepth 16000 in
set_option maxHeartbeats 8000000 in
lemma s1488_bad : bad 7 s1488 := by
  exact ns 7 s1488 (by decide) (by decide +kernel)

def s1489 : List W := [w1,w21,w31,w38,w40,w49,w63,w104]

set_option maxRecDepth 16000 in
set_option maxHeartbeats 8000000 in
lemma s1489_bad : bad 7 s1489 := by
  exact ns 7 s1489 (by decide) (by decide +kernel)

def s1490 : List W := [w1,w4,w21,w31,w38,w49,w63,w105]

set_option maxRecDepth 16000 in
set_option maxHeartbeats 8000000 in
lemma s1490_bad : bad 7 s1490 := by
  exact ns 7 s1490 (by decide) (by decide +kernel)

def s1491 : List W := [w1,w4,w21,w31,w45,w49,w63,w104]

set_option maxRecDepth 16000 in
set_option maxHeartbeats 8000000 in
lemma s1491_bad : bad 7 s1491 := by
  exact ns 7 s1491 (by decide) (by decide +kernel)

def s1492 : List W := [w1,w4,w21,w38,w45,w49,w63,w104]

set_option maxRecDepth 16000 in
set_option maxHeartbeats 8000000 in
lemma s1492_bad : bad 7 s1492 := by
  exact ns 7 s1492 (by decide) (by decide +kernel)

def s1493 : List W := [w1,w4,w6,w21,w38,w49,w63,w104]

set_option maxRecDepth 16000 in
set_option maxHeartbeats 8000000 in
lemma s1493_bad : bad 7 s1493 := by
  exact ns 7 s1493 (by decide) (by decide +kernel)

def s1494 : List W := [w1,w4,w9,w21,w31,w49,w63,w104]

set_option maxRecDepth 16000 in
set_option maxHeartbeats 8000000 in
lemma s1494_bad : bad 7 s1494 := by
  exact ns 7 s1494 (by decide) (by decide +kernel)

def s1495 : List W := [w1,w4,w21,w31,w38,w49,w63,w106]

set_option maxRecDepth 16000 in
set_option maxHeartbeats 8000000 in
lemma s1495_bad : bad 7 s1495 := by
  exact ns 7 s1495 (by decide) (by decide +kernel)

def s1496 : List W := [w1,w4,w21,w31,w38,w49,w63,w104]

set_option maxRecDepth 16000 in
set_option maxHeartbeats 8000000 in
lemma s1496_bad : bad 8 s1496 := by
  apply np 7 s1496 [s739,s1486,s1487,s925,s1488,s1489,s1490,s1452,s1314,s1474,s1491,s1492,s1493,s1494,s1441,s1495] (by decide) (by decide)
  · decide +kernel
  · simp only [List.forall_mem_cons]
    exact ⟨s739_bad,s1486_bad,s1487_bad,s925_bad,s1488_bad,s1489_bad,s1490_bad,s1452_bad,s1314_bad,s1474_bad,s1491_bad,s1492_bad,s1493_bad,s1494_bad,s1441_bad,s1495_bad,by simp⟩

def s1497 : List W := [w1,w4,w21,w31,w38,w49,w63,w70,w104]

set_option maxRecDepth 16000 in
set_option maxHeartbeats 8000000 in
lemma s1497_bad : bad 8 s1497 := by
  exact ns 8 s1497 (by decide) (by decide +kernel)

def s1498 : List W := [w1,w4,w21,w31,w38,w49,w63,w81,w104]

set_option maxRecDepth 16000 in
set_option maxHeartbeats 8000000 in
lemma s1498_bad : bad 8 s1498 := by
  exact ns 8 s1498 (by decide) (by decide +kernel)

def s1499 : List W := [w1,w4,w21,w31,w38,w49,w63,w70,w81]

set_option maxRecDepth 16000 in
set_option maxHeartbeats 8000000 in
lemma s1499_bad : bad 9 s1499 := by
  apply np 8 s1499 [s239,s429,s643,s8,s742,s836,s854,s928,s997,s1005,s1163,s665,s1453,s1300,s1454,s1462,s1477,s1478,s1479,s1323,s1480,s1335,s1481,s1442,s1482,s1483,s1484,s1485,s1496,s1497,s1498] (by decide) (by decide)
  · decide +kernel
  · simp only [List.forall_mem_cons]
    exact ⟨s239_bad,s429_bad,s643_bad,s8_bad,s742_bad,s836_bad,s854_bad,s928_bad,s997_bad,s1005_bad,s1163_bad,s665_bad,s1453_bad,s1300_bad,s1454_bad,s1462_bad,s1477_bad,s1478_bad,s1479_bad,s1323_bad,s1480_bad,s1335_bad,s1481_bad,s1442_bad,s1482_bad,s1483_bad,s1484_bad,s1485_bad,s1496_bad,s1497_bad,s1498_bad,by simp⟩

def s1500 : List W := [w1,w4,w21,w31,w38,w49,w63,w74,w81]

set_option maxRecDepth 16000 in
set_option maxHeartbeats 8000000 in
lemma s1500_bad : bad 8 s1500 := by
  exact ns 8 s1500 (by decide) (by decide +kernel)

def s1501 : List W := [w1,w4,w15,w21,w45,w49,w63,w70,w81]

set_option maxRecDepth 16000 in
set_option maxHeartbeats 8000000 in
lemma s1501_bad : bad 8 s1501 := by
  exact ns 8 s1501 (by decide) (by decide +kernel)

def s1502 : List W := [w1,w4,w15,w21,w38,w49,w63,w70,w87]

set_option maxRecDepth 16000 in
set_option maxHeartbeats 8000000 in
lemma s1502_bad : bad 8 s1502 := by
  exact ns 8 s1502 (by decide) (by decide +kernel)

def s1503 : List W := [w1,w4,w15,w21,w31,w49,w63,w70,w91]

set_option maxRecDepth 16000 in
set_option maxHeartbeats 8000000 in
lemma s1503_bad : bad 8 s1503 := by
  exact ns 8 s1503 (by decide) (by decide +kernel)

def s1504 : List W := [w1,w4,w15,w21,w31,w38,w63,w70,w98]

set_option maxRecDepth 16000 in
set_option maxHeartbeats 8000000 in
lemma s1504_bad : bad 8 s1504 := by
  exact ns 8 s1504 (by decide) (by decide +kernel)

def s1505 : List W := [w1,w4,w15,w21,w31,w38,w49,w63,w104]

set_option maxRecDepth 16000 in
set_option maxHeartbeats 8000000 in
lemma s1505_bad : bad 8 s1505 := by
  exact ns 8 s1505 (by decide) (by decide +kernel)

def s1506 : List W := [w1,w4,w15,w21,w31,w38,w49,w63,w70,w81]

set_option maxRecDepth 16000 in
set_option maxHeartbeats 8000000 in
lemma s1506_bad : bad 9 s1506 := by
  apply np 8 s1506 [s104,s332,s743,s929,s1266,s1323,s1335,s1411,s1500,s1501,s1502,s1503,s1504,s1505] (by decide) (by decide)
  · decide +kernel
  · simp only [List.forall_mem_cons]
    exact ⟨s104_bad,s332_bad,s743_bad,s929_bad,s1266_bad,s1323_bad,s1335_bad,s1411_bad,s1500_bad,s1501_bad,s1502_bad,s1503_bad,s1504_bad,s1505_bad,by simp⟩

def s1507 : List W := [w1,w4,w21,w45,w49,w59,w63,w70,w81]

set_option maxRecDepth 16000 in
set_option maxHeartbeats 8000000 in
lemma s1507_bad : bad 8 s1507 := by
  exact ns 8 s1507 (by decide) (by decide +kernel)

def s1508 : List W := [w1,w4,w21,w31,w38,w59,w63,w70,w98]

set_option maxRecDepth 16000 in
set_option maxHeartbeats 8000000 in
lemma s1508_bad : bad 8 s1508 := by
  exact ns 8 s1508 (by decide) (by decide +kernel)

def s1509 : List W := [w1,w4,w21,w31,w38,w49,w63,w70,w101]

set_option maxRecDepth 16000 in
set_option maxHeartbeats 8000000 in
lemma s1509_bad : bad 8 s1509 := by
  exact ns 8 s1509 (by decide) (by decide +kernel)

def s1510 : List W := [w1,w4,w21,w31,w38,w49,w59,w63,w104]

set_option maxRecDepth 16000 in
set_option maxHeartbeats 8000000 in
lemma s1510_bad : bad 8 s1510 := by
  exact ns 8 s1510 (by decide) (by decide +kernel)

def s1511 : List W := [w1,w4,w21,w31,w38,w49,w59,w63,w70,w81]

set_option maxRecDepth 16000 in
set_option maxHeartbeats 8000000 in
lemma s1511_bad : bad 9 s1511 := by
  apply np 8 s1511 [s579,s744,s930,s1081,s1507,s1508,s1509,s1510] (by decide) (by decide)
  · decide +kernel
  · simp only [List.forall_mem_cons]
    exact ⟨s579_bad,s744_bad,s930_bad,s1081_bad,s1507_bad,s1508_bad,s1509_bad,s1510_bad,by simp⟩

def s1512 : List W := [w1,w4,w31,w38,w57,w66,w74,w81]

set_option maxRecDepth 16000 in
set_option maxHeartbeats 8000000 in
lemma s1512_bad : bad 7 s1512 := by
  exact ns 7 s1512 (by decide) (by decide +kernel)

def s1513 : List W := [w1,w4,w18,w31,w38,w57,w59,w74]

set_option maxRecDepth 16000 in
set_option maxHeartbeats 8000000 in
lemma s1513_bad : bad 7 s1513 := by
  exact ns 7 s1513 (by decide) (by decide +kernel)

def s1514 : List W := [w1,w4,w21,w45,w57,w59,w74,w81]

set_option maxRecDepth 16000 in
set_option maxHeartbeats 8000000 in
lemma s1514_bad : bad 7 s1514 := by
  exact ns 7 s1514 (by decide) (by decide +kernel)

def s1515 : List W := [w1,w4,w21,w31,w38,w57,w74,w101]

set_option maxRecDepth 16000 in
set_option maxHeartbeats 8000000 in
lemma s1515_bad : bad 7 s1515 := by
  exact ns 7 s1515 (by decide) (by decide +kernel)

def s1516 : List W := [w1,w4,w21,w31,w38,w57,w59,w74,w81]

set_option maxRecDepth 16000 in
set_option maxHeartbeats 8000000 in
lemma s1516_bad : bad 8 s1516 := by
  apply np 7 s1516 [s107,s335,s1512,s1273,s1513,s1514,s1515] (by decide) (by decide)
  · decide +kernel
  · simp only [List.forall_mem_cons]
    exact ⟨s107_bad,s335_bad,s1512_bad,s1273_bad,s1513_bad,s1514_bad,s1515_bad,by simp⟩

def s1517 : List W := [w1,w4,w21,w31,w38,w49,w66,w74,w81]

set_option maxRecDepth 16000 in
set_option maxHeartbeats 8000000 in
lemma s1517_bad : bad 8 s1517 := by
  exact ns 8 s1517 (by decide) (by decide +kernel)

def s1518 : List W := [w4,w19,w21,w31,w38,w49,w59,w74]

set_option maxRecDepth 16000 in
set_option maxHeartbeats 8000000 in
lemma s1518_bad : bad 7 s1518 := by
  exact ns 7 s1518 (by decide) (by decide +kernel)

def s1519 : List W := [w1,w20,w21,w31,w38,w49,w59,w74]

set_option maxRecDepth 16000 in
set_option maxHeartbeats 8000000 in
lemma s1519_bad : bad 7 s1519 := by
  exact ns 7 s1519 (by decide) (by decide +kernel)

def s1520 : List W := [w1,w4,w21,w35,w38,w49,w59,w74]

set_option maxRecDepth 16000 in
set_option maxHeartbeats 8000000 in
lemma s1520_bad : bad 7 s1520 := by
  exact ns 7 s1520 (by decide) (by decide +kernel)

def s1521 : List W := [w1,w4,w21,w31,w42,w49,w59,w74]

set_option maxRecDepth 16000 in
set_option maxHeartbeats 8000000 in
lemma s1521_bad : bad 7 s1521 := by
  exact ns 7 s1521 (by decide) (by decide +kernel)

def s1522 : List W := [w1,w4,w21,w31,w38,w56,w59,w74]

set_option maxRecDepth 16000 in
set_option maxHeartbeats 8000000 in
lemma s1522_bad : bad 7 s1522 := by
  exact ns 7 s1522 (by decide) (by decide +kernel)

def s1523 : List W := [w1,w4,w21,w31,w38,w49,w64,w74]

set_option maxRecDepth 16000 in
set_option maxHeartbeats 8000000 in
lemma s1523_bad : bad 7 s1523 := by
  exact ns 7 s1523 (by decide) (by decide +kernel)

def s1524 : List W := [w1,w4,w18,w21,w45,w49,w59,w74]

set_option maxRecDepth 16000 in
set_option maxHeartbeats 8000000 in
lemma s1524_bad : bad 7 s1524 := by
  exact ns 7 s1524 (by decide) (by decide +kernel)

def s1525 : List W := [w1,w4,w18,w21,w31,w38,w49,w59,w74]

set_option maxRecDepth 16000 in
set_option maxHeartbeats 8000000 in
lemma s1525_bad : bad 8 s1525 := by
  apply np 7 s1525 [s1518,s109,s337,s1519,s1520,s1521,s1522,s1523,s1513,s1524] (by decide) (by decide)
  · decide +kernel
  · simp only [List.forall_mem_cons]
    exact ⟨s1518_bad,s109_bad,s337_bad,s1519_bad,s1520_bad,s1521_bad,s1522_bad,s1523_bad,s1513_bad,s1524_bad,by simp⟩

def s1526 : List W := [w4,w21,w45,w46,w49,w59,w74,w81]

set_option maxRecDepth 16000 in
set_option maxHeartbeats 8000000 in
lemma s1526_bad : bad 7 s1526 := by
  exact ns 7 s1526 (by decide) (by decide +kernel)

def s1527 : List W := [w1,w4,w21,w45,w49,w59,w74,w83]

set_option maxRecDepth 16000 in
set_option maxHeartbeats 8000000 in
lemma s1527_bad : bad 7 s1527 := by
  exact ns 7 s1527 (by decide) (by decide +kernel)

def s1528 : List W := [w1,w21,w45,w47,w49,w59,w74,w81]

set_option maxRecDepth 16000 in
set_option maxHeartbeats 8000000 in
lemma s1528_bad : bad 7 s1528 := by
  exact ns 7 s1528 (by decide) (by decide +kernel)

def s1529 : List W := [w1,w4,w21,w45,w49,w59,w74,w85]

set_option maxRecDepth 16000 in
set_option maxHeartbeats 8000000 in
lemma s1529_bad : bad 7 s1529 := by
  exact ns 7 s1529 (by decide) (by decide +kernel)

def s1530 : List W := [w1,w4,w21,w45,w49,w66,w74,w81]

set_option maxRecDepth 16000 in
set_option maxHeartbeats 8000000 in
lemma s1530_bad : bad 7 s1530 := by
  exact ns 7 s1530 (by decide) (by decide +kernel)

def s1531 : List W := [w1,w4,w12,w21,w49,w59,w74,w81]

set_option maxRecDepth 16000 in
set_option maxHeartbeats 8000000 in
lemma s1531_bad : bad 7 s1531 := by
  exact ns 7 s1531 (by decide) (by decide +kernel)

def s1532 : List W := [w1,w4,w21,w45,w49,w59,w74,w95]

set_option maxRecDepth 16000 in
set_option maxHeartbeats 8000000 in
lemma s1532_bad : bad 7 s1532 := by
  exact ns 7 s1532 (by decide) (by decide +kernel)

def s1533 : List W := [w1,w4,w21,w45,w49,w68,w74,w81]

set_option maxRecDepth 16000 in
set_option maxHeartbeats 8000000 in
lemma s1533_bad : bad 7 s1533 := by
  exact ns 7 s1533 (by decide) (by decide +kernel)

def s1534 : List W := [w1,w4,w21,w45,w59,w74,w98]

set_option maxRecDepth 16000 in
set_option maxHeartbeats 8000000 in
lemma s1534_bad : bad 7 s1534 := by
  exact ns 7 s1534 (by decide) (by decide +kernel)

def s1535 : List W := [w1,w4,w21,w45,w49,w59,w74,w98]

set_option maxRecDepth 16000 in
set_option maxHeartbeats 8000000 in
lemma s1535_bad : bad 7 s1535 := by
  exact ns 7 s1535 (by decide) (by decide +kernel)

def s1536 : List W := [w1,w4,w21,w45,w59,w74,w81,w98]

set_option maxRecDepth 16000 in
set_option maxHeartbeats 8000000 in
lemma s1536_bad : bad 7 s1536 := by
  exact ns 7 s1536 (by decide) (by decide +kernel)

def s1537 : List W := [w1,w4,w21,w45,w49,w74,w101]

set_option maxRecDepth 16000 in
set_option maxHeartbeats 8000000 in
lemma s1537_bad : bad 7 s1537 := by
  exact ns 7 s1537 (by decide) (by decide +kernel)

def s1538 : List W := [w1,w4,w21,w45,w49,w59,w74,w101]

set_option maxRecDepth 16000 in
set_option maxHeartbeats 8000000 in
lemma s1538_bad : bad 7 s1538 := by
  exact ns 7 s1538 (by decide) (by decide +kernel)

def s1539 : List W := [w1,w4,w21,w45,w49,w74,w81,w101]

set_option maxRecDepth 16000 in
set_option maxHeartbeats 8000000 in
lemma s1539_bad : bad 7 s1539 := by
  exact ns 7 s1539 (by decide) (by decide +kernel)

def s1540 : List W := [w1,w4,w21,w45,w49,w59,w74,w81]

set_option maxRecDepth 16000 in
set_option maxHeartbeats 8000000 in
lemma s1540_bad : bad 8 s1540 := by
  apply np 7 s1540 [s110,s224,s1526,s565,s1527,s1528,s1057,s1529,s1514,s1530,s1303,s1524,s1531,s1532,s1533,s1423,s1534,s1535,s1536,s1537,s1538,s1539] (by decide) (by decide)
  · decide +kernel
  · simp only [List.forall_mem_cons]
    exact ⟨s110_bad,s224_bad,s1526_bad,s565_bad,s1527_bad,s1528_bad,s1057_bad,s1529_bad,s1514_bad,s1530_bad,s1303_bad,s1524_bad,s1531_bad,s1532_bad,s1533_bad,s1423_bad,s1534_bad,s1535_bad,s1536_bad,s1537_bad,s1538_bad,s1539_bad,by simp⟩

def s1541 : List W := [w1,w4,w21,w31,w45,w49,w59,w74,w81]

set_option maxRecDepth 16000 in
set_option maxHeartbeats 8000000 in
lemma s1541_bad : bad 8 s1541 := by
  exact ns 8 s1541 (by decide) (by decide +kernel)

def s1542 : List W := [w1,w4,w21,w38,w45,w49,w59,w74,w81]

set_option maxRecDepth 16000 in
set_option maxHeartbeats 8000000 in
lemma s1542_bad : bad 8 s1542 := by
  exact ns 8 s1542 (by decide) (by decide +kernel)

def s1543 : List W := [w1,w4,w21,w31,w38,w49,w59,w74,w87]

set_option maxRecDepth 16000 in
set_option maxHeartbeats 8000000 in
lemma s1543_bad : bad 8 s1543 := by
  exact ns 8 s1543 (by decide) (by decide +kernel)

def s1544 : List W := [w1,w4,w21,w31,w38,w49,w59,w74,w91]

set_option maxRecDepth 16000 in
set_option maxHeartbeats 8000000 in
lemma s1544_bad : bad 8 s1544 := by
  exact ns 8 s1544 (by decide) (by decide +kernel)

def s1545 : List W := [w1,w4,w21,w31,w38,w49,w68,w74,w81]

set_option maxRecDepth 16000 in
set_option maxHeartbeats 8000000 in
lemma s1545_bad : bad 8 s1545 := by
  exact ns 8 s1545 (by decide) (by decide +kernel)

def s1546 : List W := [w1,w4,w21,w31,w38,w59,w74,w98]

set_option maxRecDepth 16000 in
set_option maxHeartbeats 8000000 in
lemma s1546_bad : bad 8 s1546 := by
  exact ns 8 s1546 (by decide) (by decide +kernel)

def s1547 : List W := [w1,w4,w21,w31,w38,w49,w59,w74,w98]

set_option maxRecDepth 16000 in
set_option maxHeartbeats 8000000 in
lemma s1547_bad : bad 8 s1547 := by
  exact ns 8 s1547 (by decide) (by decide +kernel)

def s1548 : List W := [w1,w4,w21,w31,w38,w59,w74,w81,w98]

set_option maxRecDepth 16000 in
set_option maxHeartbeats 8000000 in
lemma s1548_bad : bad 8 s1548 := by
  exact ns 8 s1548 (by decide) (by decide +kernel)

def s1549 : List W := [w1,w4,w21,w32,w38,w49,w74,w101]

set_option maxRecDepth 16000 in
set_option maxHeartbeats 8000000 in
lemma s1549_bad : bad 7 s1549 := by
  exact ns 7 s1549 (by decide) (by decide +kernel)

def s1550 : List W := [w4,w21,w31,w32,w38,w49,w74,w101]

set_option maxRecDepth 16000 in
set_option maxHeartbeats 8000000 in
lemma s1550_bad : bad 7 s1550 := by
  exact ns 7 s1550 (by decide) (by decide +kernel)

def s1551 : List W := [w1,w4,w21,w31,w39,w49,w74,w101]

set_option maxRecDepth 16000 in
set_option maxHeartbeats 8000000 in
lemma s1551_bad : bad 7 s1551 := by
  exact ns 7 s1551 (by decide) (by decide +kernel)

def s1552 : List W := [w4,w21,w31,w38,w39,w49,w74,w101]

set_option maxRecDepth 16000 in
set_option maxHeartbeats 8000000 in
lemma s1552_bad : bad 7 s1552 := by
  exact ns 7 s1552 (by decide) (by decide +kernel)

def s1553 : List W := [w1,w4,w21,w31,w38,w49,w74,w102]

set_option maxRecDepth 16000 in
set_option maxHeartbeats 8000000 in
lemma s1553_bad : bad 7 s1553 := by
  exact ns 7 s1553 (by decide) (by decide +kernel)

def s1554 : List W := [w1,w4,w21,w31,w45,w49,w74,w101]

set_option maxRecDepth 16000 in
set_option maxHeartbeats 8000000 in
lemma s1554_bad : bad 7 s1554 := by
  exact ns 7 s1554 (by decide) (by decide +kernel)

def s1555 : List W := [w1,w4,w21,w38,w45,w49,w74,w101]

set_option maxRecDepth 16000 in
set_option maxHeartbeats 8000000 in
lemma s1555_bad : bad 7 s1555 := by
  exact ns 7 s1555 (by decide) (by decide +kernel)

def s1556 : List W := [w1,w4,w6,w21,w38,w49,w74,w101]

set_option maxRecDepth 16000 in
set_option maxHeartbeats 8000000 in
lemma s1556_bad : bad 7 s1556 := by
  exact ns 7 s1556 (by decide) (by decide +kernel)

def s1557 : List W := [w1,w4,w9,w21,w31,w49,w74,w101]

set_option maxRecDepth 16000 in
set_option maxHeartbeats 8000000 in
lemma s1557_bad : bad 7 s1557 := by
  exact ns 7 s1557 (by decide) (by decide +kernel)

def s1558 : List W := [w1,w4,w21,w31,w38,w49,w74,w103]

set_option maxRecDepth 16000 in
set_option maxHeartbeats 8000000 in
lemma s1558_bad : bad 7 s1558 := by
  exact ns 7 s1558 (by decide) (by decide +kernel)

def s1559 : List W := [w1,w4,w21,w31,w38,w49,w74,w101]

set_option maxRecDepth 16000 in
set_option maxHeartbeats 8000000 in
lemma s1559_bad : bad 8 s1559 := by
  apply np 7 s1559 [s119,s1549,s1550,s346,s1551,s1552,s1553,s1515,s1312,s1537,s1554,s1555,s1556,s1557,s1444,s1558] (by decide) (by decide)
  · decide +kernel
  · simp only [List.forall_mem_cons]
    exact ⟨s119_bad,s1549_bad,s1550_bad,s346_bad,s1551_bad,s1552_bad,s1553_bad,s1515_bad,s1312_bad,s1537_bad,s1554_bad,s1555_bad,s1556_bad,s1557_bad,s1444_bad,s1558_bad,by simp⟩

def s1560 : List W := [w1,w4,w21,w31,w38,w49,w59,w74,w101]

set_option maxRecDepth 16000 in
set_option maxHeartbeats 8000000 in
lemma s1560_bad : bad 8 s1560 := by
  exact ns 8 s1560 (by decide) (by decide +kernel)

def s1561 : List W := [w1,w4,w21,w31,w38,w49,w74,w81,w101]

set_option maxRecDepth 16000 in
set_option maxHeartbeats 8000000 in
lemma s1561_bad : bad 8 s1561 := by
  exact ns 8 s1561 (by decide) (by decide +kernel)

def s1562 : List W := [w1,w4,w21,w31,w38,w49,w59,w74,w81]

set_option maxRecDepth 16000 in
set_option maxHeartbeats 8000000 in
lemma s1562_bad : bad 9 s1562 := by
  apply np 8 s1562 [s122,s217,s240,s349,s419,s430,s559,s9,s855,s1006,s1052,s666,s1516,s1517,s1301,s1525,s1540,s1541,s1542,s1324,s1543,s1336,s1544,s1545,s1445,s1546,s1547,s1548,s1559,s1560,s1561] (by decide) (by decide)
  · decide +kernel
  · simp only [List.forall_mem_cons]
    exact ⟨s122_bad,s217_bad,s240_bad,s349_bad,s419_bad,s430_bad,s559_bad,s9_bad,s855_bad,s1006_bad,s1052_bad,s666_bad,s1516_bad,s1517_bad,s1301_bad,s1525_bad,s1540_bad,s1541_bad,s1542_bad,s1324_bad,s1543_bad,s1336_bad,s1544_bad,s1545_bad,s1445_bad,s1546_bad,s1547_bad,s1548_bad,s1559_bad,s1560_bad,s1561_bad,by simp⟩

def s1563 : List W := [w1,w4,w15,w21,w45,w49,w59,w74,w81]

set_option maxRecDepth 16000 in
set_option maxHeartbeats 8000000 in
lemma s1563_bad : bad 8 s1563 := by
  exact ns 8 s1563 (by decide) (by decide +kernel)

def s1564 : List W := [w1,w4,w15,w21,w38,w49,w59,w74,w87]

set_option maxRecDepth 16000 in
set_option maxHeartbeats 8000000 in
lemma s1564_bad : bad 8 s1564 := by
  exact ns 8 s1564 (by decide) (by decide +kernel)

def s1565 : List W := [w1,w4,w15,w21,w31,w49,w59,w74,w91]

set_option maxRecDepth 16000 in
set_option maxHeartbeats 8000000 in
lemma s1565_bad : bad 8 s1565 := by
  exact ns 8 s1565 (by decide) (by decide +kernel)

def s1566 : List W := [w1,w4,w15,w21,w31,w38,w59,w74,w98]

set_option maxRecDepth 16000 in
set_option maxHeartbeats 8000000 in
lemma s1566_bad : bad 8 s1566 := by
  exact ns 8 s1566 (by decide) (by decide +kernel)

def s1567 : List W := [w1,w4,w15,w21,w31,w38,w49,w74,w101]

set_option maxRecDepth 16000 in
set_option maxHeartbeats 8000000 in
lemma s1567_bad : bad 8 s1567 := by
  exact ns 8 s1567 (by decide) (by decide +kernel)

def s1568 : List W := [w1,w4,w15,w21,w31,w38,w49,w59,w74,w81]

set_option maxRecDepth 16000 in
set_option maxHeartbeats 8000000 in
lemma s1568_bad : bad 9 s1568 := by
  apply np 8 s1568 [s123,s350,s745,s931,s1267,s1324,s1336,s1412,s1500,s1563,s1564,s1565,s1566,s1567] (by decide) (by decide)
  · decide +kernel
  · simp only [List.forall_mem_cons]
    exact ⟨s123_bad,s350_bad,s745_bad,s931_bad,s1267_bad,s1324_bad,s1336_bad,s1412_bad,s1500_bad,s1563_bad,s1564_bad,s1565_bad,s1566_bad,s1567_bad,by simp⟩

def s1569 : List W := [w1,w4,w21,w45,w49,w59,w70,w74,w81]

set_option maxRecDepth 16000 in
set_option maxHeartbeats 8000000 in
lemma s1569_bad : bad 8 s1569 := by
  exact ns 8 s1569 (by decide) (by decide +kernel)

def s1570 : List W := [w1,w4,w21,w31,w38,w59,w70,w74,w98]

set_option maxRecDepth 16000 in
set_option maxHeartbeats 8000000 in
lemma s1570_bad : bad 8 s1570 := by
  exact ns 8 s1570 (by decide) (by decide +kernel)

def s1571 : List W := [w1,w4,w21,w31,w38,w49,w70,w74,w101]

set_option maxRecDepth 16000 in
set_option maxHeartbeats 8000000 in
lemma s1571_bad : bad 8 s1571 := by
  exact ns 8 s1571 (by decide) (by decide +kernel)

def s1572 : List W := [w1,w4,w21,w31,w38,w49,w59,w74,w104]

set_option maxRecDepth 16000 in
set_option maxHeartbeats 8000000 in
lemma s1572_bad : bad 8 s1572 := by
  exact ns 8 s1572 (by decide) (by decide +kernel)

def s1573 : List W := [w1,w4,w21,w31,w38,w49,w59,w70,w74,w81]

set_option maxRecDepth 16000 in
set_option maxHeartbeats 8000000 in
lemma s1573_bad : bad 9 s1573 := by
  apply np 8 s1573 [s124,s351,s469,s1179,s1569,s1570,s1571,s1572] (by decide) (by decide)
  · decide +kernel
  · simp only [List.forall_mem_cons]
    exact ⟨s124_bad,s351_bad,s469_bad,s1179_bad,s1569_bad,s1570_bad,s1571_bad,s1572_bad,by simp⟩

def s1574 : List W := [w4,w15,w19,w31,w38,w57,w59,w70]

set_option maxRecDepth 16000 in
set_option maxHeartbeats 8000000 in
lemma s1574_bad : bad 7 s1574 := by
  exact ns 7 s1574 (by decide) (by decide +kernel)

def s1575 : List W := [w4,w15,w19,w21,w45,w49,w59,w70]

set_option maxRecDepth 16000 in
set_option maxHeartbeats 8000000 in
lemma s1575_bad : bad 7 s1575 := by
  exact ns 7 s1575 (by decide) (by decide +kernel)

def s1576 : List W := [w4,w15,w19,w21,w31,w38,w49,w59,w70]

set_option maxRecDepth 16000 in
set_option maxHeartbeats 8000000 in
lemma s1576_bad : bad 8 s1576 := by
  apply np 7 s1576 [s759,s943,s1089,s1203,s1349,s1455,s1518,s139,s365,s481,s1574,s1575] (by decide) (by decide)
  · decide +kernel
  · simp only [List.forall_mem_cons]
    exact ⟨s759_bad,s943_bad,s1089_bad,s1203_bad,s1349_bad,s1455_bad,s1518_bad,s139_bad,s365_bad,s481_bad,s1574_bad,s1575_bad,by simp⟩

def s1577 : List W := [w1,w15,w20,w31,w38,w57,w59,w70]

set_option maxRecDepth 16000 in
set_option maxHeartbeats 8000000 in
lemma s1577_bad : bad 7 s1577 := by
  exact ns 7 s1577 (by decide) (by decide +kernel)

def s1578 : List W := [w1,w15,w20,w21,w45,w49,w59,w70]

set_option maxRecDepth 16000 in
set_option maxHeartbeats 8000000 in
lemma s1578_bad : bad 7 s1578 := by
  exact ns 7 s1578 (by decide) (by decide +kernel)

def s1579 : List W := [w1,w15,w20,w21,w31,w38,w49,w59,w70]

set_option maxRecDepth 16000 in
set_option maxHeartbeats 8000000 in
lemma s1579_bad : bad 8 s1579 := by
  apply np 7 s1579 [s138,s363,s477,s1204,s1350,s1456,s1519,s760,s945,s1094,s1577,s1578] (by decide) (by decide)
  · decide +kernel
  · simp only [List.forall_mem_cons]
    exact ⟨s138_bad,s363_bad,s477_bad,s1204_bad,s1350_bad,s1456_bad,s1519_bad,s760_bad,s945_bad,s1094_bad,s1577_bad,s1578_bad,by simp⟩

def s1580 : List W := [w1,w4,w15,w35,w38,w57,w59,w70]

set_option maxRecDepth 16000 in
set_option maxHeartbeats 8000000 in
lemma s1580_bad : bad 7 s1580 := by
  exact ns 7 s1580 (by decide) (by decide +kernel)

def s1581 : List W := [w1,w4,w15,w21,w48,w49,w59,w70]

set_option maxRecDepth 16000 in
set_option maxHeartbeats 8000000 in
lemma s1581_bad : bad 7 s1581 := by
  exact ns 7 s1581 (by decide) (by decide +kernel)

def s1582 : List W := [w1,w4,w15,w21,w35,w38,w49,w59,w70]

set_option maxRecDepth 16000 in
set_option maxHeartbeats 8000000 in
lemma s1582_bad : bad 8 s1582 := by
  apply np 7 s1582 [s139,s364,s478,s760,s944,s1090,s1205,s1351,s1457,s1520,s1580,s1581] (by decide) (by decide)
  · decide +kernel
  · simp only [List.forall_mem_cons]
    exact ⟨s139_bad,s364_bad,s478_bad,s760_bad,s944_bad,s1090_bad,s1205_bad,s1351_bad,s1457_bad,s1520_bad,s1580_bad,s1581_bad,by simp⟩

def s1583 : List W := [w1,w4,w15,w31,w42,w57,w59,w70]

set_option maxRecDepth 16000 in
set_option maxHeartbeats 8000000 in
lemma s1583_bad : bad 7 s1583 := by
  exact ns 7 s1583 (by decide) (by decide +kernel)

def s1584 : List W := [w1,w4,w15,w21,w31,w42,w49,w59,w70]

set_option maxRecDepth 16000 in
set_option maxHeartbeats 8000000 in
lemma s1584_bad : bad 8 s1584 := by
  apply np 7 s1584 [s140,s365,s479,s761,s945,s1091,s1206,s1352,s1458,s1521,s1583,s1581] (by decide) (by decide)
  · decide +kernel
  · simp only [List.forall_mem_cons]
    exact ⟨s140_bad,s365_bad,s479_bad,s761_bad,s945_bad,s1091_bad,s1206_bad,s1352_bad,s1458_bad,s1521_bad,s1583_bad,s1581_bad,by simp⟩

def s1585 : List W := [w1,w4,w15,w21,w31,w38,w56,w59,w70]

set_option maxRecDepth 16000 in
set_option maxHeartbeats 8000000 in
lemma s1585_bad : bad 8 s1585 := by
  exact ns 8 s1585 (by decide) (by decide +kernel)

def s1586 : List W := [w1,w4,w15,w31,w38,w57,w64,w70]

set_option maxRecDepth 16000 in
set_option maxHeartbeats 8000000 in
lemma s1586_bad : bad 7 s1586 := by
  exact ns 7 s1586 (by decide) (by decide +kernel)

def s1587 : List W := [w1,w4,w15,w21,w45,w49,w64,w70]

set_option maxRecDepth 16000 in
set_option maxHeartbeats 8000000 in
lemma s1587_bad : bad 7 s1587 := by
  exact ns 7 s1587 (by decide) (by decide +kernel)

def s1588 : List W := [w1,w4,w15,w21,w31,w38,w49,w64,w70]

set_option maxRecDepth 16000 in
set_option maxHeartbeats 8000000 in
lemma s1588_bad : bad 8 s1588 := by
  apply np 7 s1588 [s142,s367,s481,s763,s947,s1093,s1353,s1523,s1586,s1587] (by decide) (by decide)
  · decide +kernel
  · simp only [List.forall_mem_cons]
    exact ⟨s142_bad,s367_bad,s481_bad,s763_bad,s947_bad,s1093_bad,s1353_bad,s1523_bad,s1586_bad,s1587_bad,by simp⟩

def s1589 : List W := [w1,w4,w15,w31,w38,w57,w59,w75]

set_option maxRecDepth 16000 in
set_option maxHeartbeats 8000000 in
lemma s1589_bad : bad 7 s1589 := by
  exact ns 7 s1589 (by decide) (by decide +kernel)

def s1590 : List W := [w1,w4,w15,w21,w45,w49,w59,w75]

set_option maxRecDepth 16000 in
set_option maxHeartbeats 8000000 in
lemma s1590_bad : bad 7 s1590 := by
  exact ns 7 s1590 (by decide) (by decide +kernel)

def s1591 : List W := [w1,w4,w15,w21,w31,w38,w49,w59,w75]

set_option maxRecDepth 16000 in
set_option maxHeartbeats 8000000 in
lemma s1591_bad : bad 8 s1591 := by
  apply np 7 s1591 [s143,s368,s482,s764,s948,s1094,s1354,s1460,s1589,s1590] (by decide) (by decide)
  · decide +kernel
  · simp only [List.forall_mem_cons]
    exact ⟨s143_bad,s368_bad,s482_bad,s764_bad,s948_bad,s1094_bad,s1354_bad,s1460_bad,s1589_bad,s1590_bad,by simp⟩

def s1592 : List W := [w4,w15,w19,w45,w57,w59,w70]

set_option maxRecDepth 16000 in
set_option maxHeartbeats 8000000 in
lemma s1592_bad : bad 6 s1592 := by
  exact ns 6 s1592 (by decide) (by decide +kernel)

def s1593 : List W := [w4,w15,w18,w46,w57,w59,w70]

set_option maxRecDepth 16000 in
set_option maxHeartbeats 8000000 in
lemma s1593_bad : bad 6 s1593 := by
  exact ns 6 s1593 (by decide) (by decide +kernel)

def s1594 : List W := [w4,w15,w18,w45,w57,w60,w70]

set_option maxRecDepth 16000 in
set_option maxHeartbeats 8000000 in
lemma s1594_bad : bad 6 s1594 := by
  exact ns 6 s1594 (by decide) (by decide +kernel)

def s1595 : List W := [w1,w15,w20,w45,w57,w59,w70]

set_option maxRecDepth 16000 in
set_option maxHeartbeats 8000000 in
lemma s1595_bad : bad 6 s1595 := by
  exact ns 6 s1595 (by decide) (by decide +kernel)

def s1596 : List W := [w1,w15,w18,w47,w57,w59,w70]

set_option maxRecDepth 16000 in
set_option maxHeartbeats 8000000 in
lemma s1596_bad : bad 6 s1596 := by
  exact ns 6 s1596 (by decide) (by decide +kernel)

def s1597 : List W := [w1,w15,w18,w45,w57,w59,w71]

set_option maxRecDepth 16000 in
set_option maxHeartbeats 8000000 in
lemma s1597_bad : bad 6 s1597 := by
  exact ns 6 s1597 (by decide) (by decide +kernel)

def s1598 : List W := [w1,w4,w12,w18,w57,w59,w70]

set_option maxRecDepth 16000 in
set_option maxHeartbeats 8000000 in
lemma s1598_bad : bad 6 s1598 := by
  exact ns 6 s1598 (by decide) (by decide +kernel)

def s1599 : List W := [w1,w4,w18,w45,w58,w59,w70]

set_option maxRecDepth 16000 in
set_option maxHeartbeats 8000000 in
lemma s1599_bad : bad 6 s1599 := by
  exact ns 6 s1599 (by decide) (by decide +kernel)

def s1600 : List W := [w1,w4,w18,w45,w57,w63,w70]

set_option maxRecDepth 16000 in
set_option maxHeartbeats 8000000 in
lemma s1600_bad : bad 6 s1600 := by
  exact ns 6 s1600 (by decide) (by decide +kernel)

def s1601 : List W := [w1,w4,w18,w45,w57,w59,w74]

set_option maxRecDepth 16000 in
set_option maxHeartbeats 8000000 in
lemma s1601_bad : bad 6 s1601 := by
  exact ns 6 s1601 (by decide) (by decide +kernel)

def s1602 : List W := [w1,w4,w15,w48,w57,w59,w70]

set_option maxRecDepth 16000 in
set_option maxHeartbeats 8000000 in
lemma s1602_bad : bad 6 s1602 := by
  exact ns 6 s1602 (by decide) (by decide +kernel)

def s1603 : List W := [w1,w4,w15,w45,w57,w64,w70]

set_option maxRecDepth 16000 in
set_option maxHeartbeats 8000000 in
lemma s1603_bad : bad 6 s1603 := by
  exact ns 6 s1603 (by decide) (by decide +kernel)

def s1604 : List W := [w1,w4,w15,w45,w57,w59,w75]

set_option maxRecDepth 16000 in
set_option maxHeartbeats 8000000 in
lemma s1604_bad : bad 6 s1604 := by
  exact ns 6 s1604 (by decide) (by decide +kernel)

def s1605 : List W := [w1,w4,w15,w18,w45,w57,w59,w70]

set_option maxRecDepth 16000 in
set_option maxHeartbeats 8000000 in
lemma s1605_bad : bad 7 s1605 := by
  apply np 6 s1605 [s1592,s1593,s1594,s1595,s1596,s1597,s1598,s1599,s1600,s1601,s1602,s1603,s1604] (by decide) (by decide)
  · decide +kernel
  · simp only [List.forall_mem_cons]
    exact ⟨s1592_bad,s1593_bad,s1594_bad,s1595_bad,s1596_bad,s1597_bad,s1598_bad,s1599_bad,s1600_bad,s1601_bad,s1602_bad,s1603_bad,s1604_bad,by simp⟩

def s1606 : List W := [w1,w4,w15,w18,w31,w38,w57,w59,w70]

set_option maxRecDepth 16000 in
set_option maxHeartbeats 8000000 in
lemma s1606_bad : bad 8 s1606 := by
  apply np 7 s1606 [s1574,s127,s354,s471,s1577,s748,s934,s1083,s1189,s1450,s1513,s1580,s1583,s1586,s1589,s1605] (by decide) (by decide)
  · decide +kernel
  · simp only [List.forall_mem_cons]
    exact ⟨s1574_bad,s127_bad,s354_bad,s471_bad,s1577_bad,s748_bad,s934_bad,s1083_bad,s1189_bad,s1450_bad,s1513_bad,s1580_bad,s1583_bad,s1586_bad,s1589_bad,s1605_bad,by simp⟩

def s1607 : List W := [w4,w12,w19,w21,w49,w59,w70]

set_option maxRecDepth 16000 in
set_option maxHeartbeats 8000000 in
lemma s1607_bad : bad 6 s1607 := by
  exact ns 6 s1607 (by decide) (by decide +kernel)

def s1608 : List W := [w1,w12,w20,w21,w49,w59,w70]

set_option maxRecDepth 16000 in
set_option maxHeartbeats 8000000 in
lemma s1608_bad : bad 6 s1608 := by
  exact ns 6 s1608 (by decide) (by decide +kernel)

def s1609 : List W := [w1,w4,w21,w26,w49,w59,w70]

set_option maxRecDepth 16000 in
set_option maxHeartbeats 8000000 in
lemma s1609_bad : bad 6 s1609 := by
  exact ns 6 s1609 (by decide) (by decide +kernel)

def s1610 : List W := [w1,w4,w12,w21,w56,w59,w70]

set_option maxRecDepth 16000 in
set_option maxHeartbeats 8000000 in
lemma s1610_bad : bad 6 s1610 := by
  exact ns 6 s1610 (by decide) (by decide +kernel)

def s1611 : List W := [w1,w4,w12,w21,w49,w64,w70]

set_option maxRecDepth 16000 in
set_option maxHeartbeats 8000000 in
lemma s1611_bad : bad 6 s1611 := by
  exact ns 6 s1611 (by decide) (by decide +kernel)

def s1612 : List W := [w1,w4,w12,w21,w49,w59,w75]

set_option maxRecDepth 16000 in
set_option maxHeartbeats 8000000 in
lemma s1612_bad : bad 6 s1612 := by
  exact ns 6 s1612 (by decide) (by decide +kernel)

def s1613 : List W := [w1,w4,w12,w18,w21,w49,w59,w70]

set_option maxRecDepth 16000 in
set_option maxHeartbeats 8000000 in
lemma s1613_bad : bad 7 s1613 := by
  apply np 6 s1613 [s1607,s501,s1608,s1110,s1609,s1610,s1611,s1612,s1598] (by decide) (by decide)
  · decide +kernel
  · simp only [List.forall_mem_cons]
    exact ⟨s1607_bad,s501_bad,s1608_bad,s1110_bad,s1609_bad,s1610_bad,s1611_bad,s1612_bad,s1598_bad,by simp⟩

def s1614 : List W := [w1,w4,w15,w21,w45,w56,w59,w70]

set_option maxRecDepth 16000 in
set_option maxHeartbeats 8000000 in
lemma s1614_bad : bad 7 s1614 := by
  exact ns 7 s1614 (by decide) (by decide +kernel)

def s1615 : List W := [w1,w4,w15,w18,w21,w45,w49,w59,w70]

set_option maxRecDepth 16000 in
set_option maxHeartbeats 8000000 in
lemma s1615_bad : bad 8 s1615 := by
  apply np 7 s1615 [s1575,s144,s483,s1578,s765,s1095,s1207,s1613,s1355,s1461,s1524,s1581,s1614,s1587,s1590,s1605] (by decide) (by decide)
  · decide +kernel
  · simp only [List.forall_mem_cons]
    exact ⟨s1575_bad,s144_bad,s483_bad,s1578_bad,s765_bad,s1095_bad,s1207_bad,s1613_bad,s1355_bad,s1461_bad,s1524_bad,s1581_bad,s1614_bad,s1587_bad,s1590_bad,s1605_bad,by simp⟩

def s1616 : List W := [w1,w4,w15,w18,w21,w31,w38,w49,w59,w70]

set_option maxRecDepth 16000 in
set_option maxHeartbeats 8000000 in
lemma s1616_bad : bad 9 s1616 := by
  apply np 8 s1616 [s1576,s145,s369,s484,s1579,s766,s949,s1096,s1208,s1356,s1462,s1525,s1582,s1584,s1585,s1588,s1591,s1606,s1615] (by decide) (by decide)
  · decide +kernel
  · simp only [List.forall_mem_cons]
    exact ⟨s1576_bad,s145_bad,s369_bad,s484_bad,s1579_bad,s766_bad,s949_bad,s1096_bad,s1208_bad,s1356_bad,s1462_bad,s1525_bad,s1582_bad,s1584_bad,s1585_bad,s1588_bad,s1591_bad,s1606_bad,s1615_bad,by simp⟩

def s1617 : List W := [w1,w4,w15,w38,w57,w66,w70,w87]

set_option maxRecDepth 16000 in
set_option maxHeartbeats 8000000 in
lemma s1617_bad : bad 7 s1617 := by
  exact ns 7 s1617 (by decide) (by decide +kernel)

def s1618 : List W := [w1,w4,w15,w38,w57,w59,w77,w87]

set_option maxRecDepth 16000 in
set_option maxHeartbeats 8000000 in
lemma s1618_bad : bad 7 s1618 := by
  exact ns 7 s1618 (by decide) (by decide +kernel)

def s1619 : List W := [w1,w4,w15,w21,w57,w59,w70,w95]

set_option maxRecDepth 16000 in
set_option maxHeartbeats 8000000 in
lemma s1619_bad : bad 7 s1619 := by
  exact ns 7 s1619 (by decide) (by decide +kernel)

def s1620 : List W := [w1,w4,w15,w21,w38,w57,w59,w70,w87]

set_option maxRecDepth 16000 in
set_option maxHeartbeats 8000000 in
lemma s1620_bad : bad 8 s1620 := by
  apply np 7 s1620 [s355,s473,s935,s1085,s1275,s1617,s1618,s1619] (by decide) (by decide)
  · decide +kernel
  · simp only [List.forall_mem_cons]
    exact ⟨s355_bad,s473_bad,s935_bad,s1085_bad,s1275_bad,s1617_bad,s1618_bad,s1619_bad,by simp⟩

def s1621 : List W := [w1,w4,w15,w21,w38,w49,w66,w70,w87]

set_option maxRecDepth 16000 in
set_option maxHeartbeats 8000000 in
lemma s1621_bad : bad 8 s1621 := by
  exact ns 8 s1621 (by decide) (by decide +kernel)

def s1622 : List W := [w1,w4,w15,w21,w38,w49,w59,w77,w87]

set_option maxRecDepth 16000 in
set_option maxHeartbeats 8000000 in
lemma s1622_bad : bad 8 s1622 := by
  exact ns 8 s1622 (by decide) (by decide +kernel)

def s1623 : List W := [w4,w15,w21,w49,w59,w60,w70,w95]

set_option maxRecDepth 16000 in
set_option maxHeartbeats 8000000 in
lemma s1623_bad : bad 7 s1623 := by
  exact ns 7 s1623 (by decide) (by decide +kernel)

def s1624 : List W := [w1,w15,w21,w49,w59,w70,w71,w95]

set_option maxRecDepth 16000 in
set_option maxHeartbeats 8000000 in
lemma s1624_bad : bad 7 s1624 := by
  exact ns 7 s1624 (by decide) (by decide +kernel)

def s1625 : List W := [w1,w4,w15,w28,w49,w59,w70,w95]

set_option maxRecDepth 16000 in
set_option maxHeartbeats 8000000 in
lemma s1625_bad : bad 7 s1625 := by
  exact ns 7 s1625 (by decide) (by decide +kernel)

def s1626 : List W := [w1,w4,w15,w21,w53,w59,w70,w95]

set_option maxRecDepth 16000 in
set_option maxHeartbeats 8000000 in
lemma s1626_bad : bad 7 s1626 := by
  exact ns 7 s1626 (by decide) (by decide +kernel)

def s1627 : List W := [w1,w4,w15,w21,w49,w63,w70,w95]

set_option maxRecDepth 16000 in
set_option maxHeartbeats 8000000 in
lemma s1627_bad : bad 7 s1627 := by
  exact ns 7 s1627 (by decide) (by decide +kernel)

def s1628 : List W := [w1,w4,w15,w21,w49,w59,w74,w95]

set_option maxRecDepth 16000 in
set_option maxHeartbeats 8000000 in
lemma s1628_bad : bad 7 s1628 := by
  exact ns 7 s1628 (by decide) (by decide +kernel)

def s1629 : List W := [w1,w4,w12,w21,w49,w59,w70,w95]

set_option maxRecDepth 16000 in
set_option maxHeartbeats 8000000 in
lemma s1629_bad : bad 7 s1629 := by
  exact ns 7 s1629 (by decide) (by decide +kernel)

def s1630 : List W := [w1,w4,w15,w21,w49,w66,w70,w95]

set_option maxRecDepth 16000 in
set_option maxHeartbeats 8000000 in
lemma s1630_bad : bad 7 s1630 := by
  exact ns 7 s1630 (by decide) (by decide +kernel)

def s1631 : List W := [w1,w4,w15,w21,w49,w59,w77,w95]

set_option maxRecDepth 16000 in
set_option maxHeartbeats 8000000 in
lemma s1631_bad : bad 7 s1631 := by
  exact ns 7 s1631 (by decide) (by decide +kernel)

def s1632 : List W := [w1,w4,w15,w21,w49,w68,w70,w95]

set_option maxRecDepth 16000 in
set_option maxHeartbeats 8000000 in
lemma s1632_bad : bad 7 s1632 := by
  exact ns 7 s1632 (by decide) (by decide +kernel)

def s1633 : List W := [w1,w4,w15,w21,w49,w59,w79,w95]

set_option maxRecDepth 16000 in
set_option maxHeartbeats 8000000 in
lemma s1633_bad : bad 7 s1633 := by
  exact ns 7 s1633 (by decide) (by decide +kernel)

def s1634 : List W := [w1,w4,w15,w21,w49,w59,w70,w95]

set_option maxRecDepth 16000 in
set_option maxHeartbeats 8000000 in
lemma s1634_bad : bad 8 s1634 := by
  apply np 7 s1634 [s513,s566,s1623,s648,s225,s1058,s1122,s1169,s1624,s842,s1214,s1625,s1304,s1626,s1627,s1628,s1629,s1619,s1630,s1631,s1632,s1633] (by decide) (by decide)
  · decide +kernel
  · simp only [List.forall_mem_cons]
    exact ⟨s513_bad,s566_bad,s1623_bad,s648_bad,s225_bad,s1058_bad,s1122_bad,s1169_bad,s1624_bad,s842_bad,s1214_bad,s1625_bad,s1304_bad,s1626_bad,s1627_bad,s1628_bad,s1629_bad,s1619_bad,s1630_bad,s1631_bad,s1632_bad,s1633_bad,by simp⟩

def s1635 : List W := [w1,w4,w15,w21,w38,w49,w59,w70,w95]

set_option maxRecDepth 16000 in
set_option maxHeartbeats 8000000 in
lemma s1635_bad : bad 8 s1635 := by
  exact ns 8 s1635 (by decide) (by decide +kernel)

def s1636 : List W := [w1,w4,w15,w21,w49,w59,w70,w87,w95]

set_option maxRecDepth 16000 in
set_option maxHeartbeats 8000000 in
lemma s1636_bad : bad 8 s1636 := by
  exact ns 8 s1636 (by decide) (by decide +kernel)

def s1637 : List W := [w1,w4,w15,w21,w38,w49,w68,w70,w87]

set_option maxRecDepth 16000 in
set_option maxHeartbeats 8000000 in
lemma s1637_bad : bad 8 s1637 := by
  exact ns 8 s1637 (by decide) (by decide +kernel)

def s1638 : List W := [w1,w4,w15,w21,w38,w49,w59,w79,w87]

set_option maxRecDepth 16000 in
set_option maxHeartbeats 8000000 in
lemma s1638_bad : bad 8 s1638 := by
  exact ns 8 s1638 (by decide) (by decide +kernel)

def s1639 : List W := [w1,w4,w15,w21,w38,w49,w59,w70,w87]

set_option maxRecDepth 16000 in
set_option maxHeartbeats 8000000 in
lemma s1639_bad : bad 9 s1639 := by
  apply np 8 s1639 [s382,s420,s432,s534,s571,s581,s653,s11,s962,s998,s1008,s1064,s1141,s1174,s1181,s668,s1239,s1269,s1309,s1337,s1414,s1502,s1564,s1620,s1621,s1622,s1634,s1635,s1636,s1637,s1638] (by decide) (by decide)
  · decide +kernel
  · simp only [List.forall_mem_cons]
    exact ⟨s382_bad,s420_bad,s432_bad,s534_bad,s571_bad,s581_bad,s653_bad,s11_bad,s962_bad,s998_bad,s1008_bad,s1064_bad,s1141_bad,s1174_bad,s1181_bad,s668_bad,s1239_bad,s1269_bad,s1309_bad,s1337_bad,s1414_bad,s1502_bad,s1564_bad,s1620_bad,s1621_bad,s1622_bad,s1634_bad,s1635_bad,s1636_bad,s1637_bad,s1638_bad,by simp⟩

def s1640 : List W := [w1,w4,w15,w21,w49,w59,w70,w87,w91]

set_option maxRecDepth 16000 in
set_option maxHeartbeats 8000000 in
lemma s1640_bad : bad 8 s1640 := by
  exact ns 8 s1640 (by decide) (by decide +kernel)

def s1641 : List W := [w1,w4,w15,w21,w49,w59,w70,w81,w95]

set_option maxRecDepth 16000 in
set_option maxHeartbeats 8000000 in
lemma s1641_bad : bad 8 s1641 := by
  exact ns 8 s1641 (by decide) (by decide +kernel)

def s1642 : List W := [w1,w4,w15,w21,w38,w59,w70,w87,w98]

set_option maxRecDepth 16000 in
set_option maxHeartbeats 8000000 in
lemma s1642_bad : bad 8 s1642 := by
  exact ns 8 s1642 (by decide) (by decide +kernel)

def s1643 : List W := [w1,w4,w15,w21,w38,w49,w70,w87,w101]

set_option maxRecDepth 16000 in
set_option maxHeartbeats 8000000 in
lemma s1643_bad : bad 8 s1643 := by
  exact ns 8 s1643 (by decide) (by decide +kernel)

def s1644 : List W := [w1,w4,w15,w21,w38,w49,w59,w87,w104]

set_option maxRecDepth 16000 in
set_option maxHeartbeats 8000000 in
lemma s1644_bad : bad 8 s1644 := by
  exact ns 8 s1644 (by decide) (by decide +kernel)

def s1645 : List W := [w1,w4,w15,w21,w38,w49,w59,w70,w81,w87]

set_option maxRecDepth 16000 in
set_option maxHeartbeats 8000000 in
lemma s1645_bad : bad 9 s1645 := by
  apply np 8 s1645 [s384,s536,s964,s1143,s1241,s1640,s1641,s1642,s1643,s1644] (by decide) (by decide)
  · decide +kernel
  · simp only [List.forall_mem_cons]
    exact ⟨s384_bad,s536_bad,s964_bad,s1143_bad,s1241_bad,s1640_bad,s1641_bad,s1642_bad,s1643_bad,s1644_bad,by simp⟩

def s1646 : List W := [w1,w4,w15,w21,w45,w49,w59,w70,w87]

set_option maxRecDepth 16000 in
set_option maxHeartbeats 8000000 in
lemma s1646_bad : bad 8 s1646 := by
  exact ns 8 s1646 (by decide) (by decide +kernel)

def s1647 : List W := [w1,w4,w15,w21,w31,w49,w59,w70,w95]

set_option maxRecDepth 16000 in
set_option maxHeartbeats 8000000 in
lemma s1647_bad : bad 8 s1647 := by
  exact ns 8 s1647 (by decide) (by decide +kernel)

def s1648 : List W := [w1,w4,w15,w21,w31,w38,w49,w59,w70,w87]

set_option maxRecDepth 16000 in
set_option maxHeartbeats 8000000 in
lemma s1648_bad : bad 9 s1648 := by
  apply np 8 s1648 [s242,s383,s535,s857,s963,s1142,s1240,s1374,s1480,s1543,s1646,s1647] (by decide) (by decide)
  · decide +kernel
  · simp only [List.forall_mem_cons]
    exact ⟨s242_bad,s383_bad,s535_bad,s857_bad,s963_bad,s1142_bad,s1240_bad,s1374_bad,s1480_bad,s1543_bad,s1646_bad,s1647_bad,by simp⟩

def s1649 : List W := [w1,w4,w15,w31,w57,w66,w70,w91]

set_option maxRecDepth 16000 in
set_option maxHeartbeats 8000000 in
lemma s1649_bad : bad 7 s1649 := by
  exact ns 7 s1649 (by decide) (by decide +kernel)

def s1650 : List W := [w1,w4,w15,w31,w57,w59,w77,w91]

set_option maxRecDepth 16000 in
set_option maxHeartbeats 8000000 in
lemma s1650_bad : bad 7 s1650 := by
  exact ns 7 s1650 (by decide) (by decide +kernel)

def s1651 : List W := [w1,w4,w15,w21,w31,w57,w59,w70,w91]

set_option maxRecDepth 16000 in
set_option maxHeartbeats 8000000 in
lemma s1651_bad : bad 8 s1651 := by
  apply np 7 s1651 [s129,s474,s750,s1086,s1276,s1649,s1650,s1619] (by decide) (by decide)
  · decide +kernel
  · simp only [List.forall_mem_cons]
    exact ⟨s129_bad,s474_bad,s750_bad,s1086_bad,s1276_bad,s1649_bad,s1650_bad,s1619_bad,by simp⟩

def s1652 : List W := [w1,w4,w15,w21,w31,w49,w66,w70,w91]

set_option maxRecDepth 16000 in
set_option maxHeartbeats 8000000 in
lemma s1652_bad : bad 8 s1652 := by
  exact ns 8 s1652 (by decide) (by decide +kernel)

def s1653 : List W := [w1,w4,w15,w21,w31,w49,w59,w77,w91]

set_option maxRecDepth 16000 in
set_option maxHeartbeats 8000000 in
lemma s1653_bad : bad 8 s1653 := by
  exact ns 8 s1653 (by decide) (by decide +kernel)

def s1654 : List W := [w1,w4,w15,w21,w49,w59,w70,w91,w95]

set_option maxRecDepth 16000 in
set_option maxHeartbeats 8000000 in
lemma s1654_bad : bad 8 s1654 := by
  exact ns 8 s1654 (by decide) (by decide +kernel)

def s1655 : List W := [w1,w4,w15,w21,w31,w49,w68,w70,w91]

set_option maxRecDepth 16000 in
set_option maxHeartbeats 8000000 in
lemma s1655_bad : bad 8 s1655 := by
  exact ns 8 s1655 (by decide) (by decide +kernel)

def s1656 : List W := [w1,w4,w15,w21,w31,w49,w59,w79,w91]

set_option maxRecDepth 16000 in
set_option maxHeartbeats 8000000 in
lemma s1656_bad : bad 8 s1656 := by
  exact ns 8 s1656 (by decide) (by decide +kernel)

def s1657 : List W := [w1,w4,w15,w21,w31,w49,w59,w70,w91]

set_option maxRecDepth 16000 in
set_option maxHeartbeats 8000000 in
lemma s1657_bad : bad 9 s1657 := by
  apply np 8 s1657 [s185,s230,s244,s547,s572,s582,s655,s12,s806,s847,s859,s1067,s1153,s1175,s1182,s669,s1256,s1270,s1310,s1325,s1415,s1503,s1565,s1651,s1652,s1653,s1634,s1647,s1654,s1655,s1656] (by decide) (by decide)
  · decide +kernel
  · simp only [List.forall_mem_cons]
    exact ⟨s185_bad,s230_bad,s244_bad,s547_bad,s572_bad,s582_bad,s655_bad,s12_bad,s806_bad,s847_bad,s859_bad,s1067_bad,s1153_bad,s1175_bad,s1182_bad,s669_bad,s1256_bad,s1270_bad,s1310_bad,s1325_bad,s1415_bad,s1503_bad,s1565_bad,s1651_bad,s1652_bad,s1653_bad,s1634_bad,s1647_bad,s1654_bad,s1655_bad,s1656_bad,by simp⟩

def s1658 : List W := [w1,w4,w15,w21,w31,w59,w70,w91,w98]

set_option maxRecDepth 16000 in
set_option maxHeartbeats 8000000 in
lemma s1658_bad : bad 8 s1658 := by
  exact ns 8 s1658 (by decide) (by decide +kernel)

def s1659 : List W := [w1,w4,w15,w21,w31,w49,w70,w91,w101]

set_option maxRecDepth 16000 in
set_option maxHeartbeats 8000000 in
lemma s1659_bad : bad 8 s1659 := by
  exact ns 8 s1659 (by decide) (by decide +kernel)

def s1660 : List W := [w1,w4,w15,w21,w31,w49,w59,w91,w104]

set_option maxRecDepth 16000 in
set_option maxHeartbeats 8000000 in
lemma s1660_bad : bad 8 s1660 := by
  exact ns 8 s1660 (by decide) (by decide +kernel)

def s1661 : List W := [w1,w4,w15,w21,w31,w49,w59,w70,w81,w91]

set_option maxRecDepth 16000 in
set_option maxHeartbeats 8000000 in
lemma s1661_bad : bad 9 s1661 := by
  apply np 8 s1661 [s187,s549,s808,s1155,s1258,s1640,s1641,s1658,s1659,s1660] (by decide) (by decide)
  · decide +kernel
  · simp only [List.forall_mem_cons]
    exact ⟨s187_bad,s549_bad,s808_bad,s1155_bad,s1258_bad,s1640_bad,s1641_bad,s1658_bad,s1659_bad,s1660_bad,by simp⟩

def s1662 : List W := [w1,w4,w15,w21,w45,w49,w59,w70,w91]

set_option maxRecDepth 16000 in
set_option maxHeartbeats 8000000 in
lemma s1662_bad : bad 8 s1662 := by
  exact ns 8 s1662 (by decide) (by decide +kernel)

def s1663 : List W := [w1,w4,w15,w21,w31,w38,w49,w59,w70,w91]

set_option maxRecDepth 16000 in
set_option maxHeartbeats 8000000 in
lemma s1663_bad : bad 9 s1663 := by
  apply np 8 s1663 [s186,s433,s548,s807,s1009,s1154,s1257,s1375,s1481,s1544,s1662,s1635] (by decide) (by decide)
  · decide +kernel
  · simp only [List.forall_mem_cons]
    exact ⟨s186_bad,s433_bad,s548_bad,s807_bad,s1009_bad,s1154_bad,s1257_bad,s1375_bad,s1481_bad,s1544_bad,s1662_bad,s1635_bad,by simp⟩

def s1664 : List W := [w1,w4,w15,w21,w31,w38,w66,w70,w98]

set_option maxRecDepth 16000 in
set_option maxHeartbeats 8000000 in
lemma s1664_bad : bad 8 s1664 := by
  exact ns 8 s1664 (by decide) (by decide +kernel)

def s1665 : List W := [w1,w4,w15,w21,w31,w38,w59,w77,w98]

set_option maxRecDepth 16000 in
set_option maxHeartbeats 8000000 in
lemma s1665_bad : bad 8 s1665 := by
  exact ns 8 s1665 (by decide) (by decide +kernel)

def s1666 : List W := [w1,w4,w12,w21,w59,w70,w98]

set_option maxRecDepth 16000 in
set_option maxHeartbeats 8000000 in
lemma s1666_bad : bad 7 s1666 := by
  exact ns 7 s1666 (by decide) (by decide +kernel)

def s1667 : List W := [w1,w4,w12,w15,w21,w59,w70,w98]

set_option maxRecDepth 16000 in
set_option maxHeartbeats 8000000 in
lemma s1667_bad : bad 7 s1667 := by
  exact ns 7 s1667 (by decide) (by decide +kernel)

def s1668 : List W := [w1,w4,w12,w21,w45,w59,w70,w98]

set_option maxRecDepth 16000 in
set_option maxHeartbeats 8000000 in
lemma s1668_bad : bad 7 s1668 := by
  exact ns 7 s1668 (by decide) (by decide +kernel)

def s1669 : List W := [w1,w4,w15,w21,w45,w63,w70,w98]

set_option maxRecDepth 16000 in
set_option maxHeartbeats 8000000 in
lemma s1669_bad : bad 7 s1669 := by
  exact ns 7 s1669 (by decide) (by decide +kernel)

def s1670 : List W := [w1,w4,w21,w45,w59,w63,w70,w98]

set_option maxRecDepth 16000 in
set_option maxHeartbeats 8000000 in
lemma s1670_bad : bad 7 s1670 := by
  exact ns 7 s1670 (by decide) (by decide +kernel)

def s1671 : List W := [w1,w4,w15,w21,w45,w59,w74,w98]

set_option maxRecDepth 16000 in
set_option maxHeartbeats 8000000 in
lemma s1671_bad : bad 7 s1671 := by
  exact ns 7 s1671 (by decide) (by decide +kernel)

def s1672 : List W := [w1,w4,w21,w45,w59,w70,w74,w98]

set_option maxRecDepth 16000 in
set_option maxHeartbeats 8000000 in
lemma s1672_bad : bad 7 s1672 := by
  exact ns 7 s1672 (by decide) (by decide +kernel)

def s1673 : List W := [w1,w4,w15,w21,w45,w66,w70,w98]

set_option maxRecDepth 16000 in
set_option maxHeartbeats 8000000 in
lemma s1673_bad : bad 7 s1673 := by
  exact ns 7 s1673 (by decide) (by decide +kernel)

def s1674 : List W := [w1,w4,w15,w21,w45,w59,w77,w98]

set_option maxRecDepth 16000 in
set_option maxHeartbeats 8000000 in
lemma s1674_bad : bad 7 s1674 := by
  exact ns 7 s1674 (by decide) (by decide +kernel)

def s1675 : List W := [w1,w4,w15,w21,w45,w70,w98,w103]

set_option maxRecDepth 16000 in
set_option maxHeartbeats 8000000 in
lemma s1675_bad : bad 7 s1675 := by
  exact ns 7 s1675 (by decide) (by decide +kernel)

def s1676 : List W := [w1,w4,w15,w21,w45,w59,w98,w106]

set_option maxRecDepth 16000 in
set_option maxHeartbeats 8000000 in
lemma s1676_bad : bad 7 s1676 := by
  exact ns 7 s1676 (by decide) (by decide +kernel)

def s1677 : List W := [w1,w4,w15,w21,w45,w59,w70,w98]

set_option maxRecDepth 16000 in
set_option maxHeartbeats 8000000 in
lemma s1677_bad : bad 8 s1677 := by
  apply np 7 s1677 [s226,s567,s649,s843,s1059,s1170,s1305,s1666,s1667,s1668,s1471,s1669,s1670,s1534,s1671,s1672,s1673,s1674,s1675,s1676] (by decide) (by decide)
  · decide +kernel
  · simp only [List.forall_mem_cons]
    exact ⟨s226_bad,s567_bad,s649_bad,s843_bad,s1059_bad,s1170_bad,s1305_bad,s1666_bad,s1667_bad,s1668_bad,s1471_bad,s1669_bad,s1670_bad,s1534_bad,s1671_bad,s1672_bad,s1673_bad,s1674_bad,s1675_bad,s1676_bad,by simp⟩

def s1678 : List W := [w1,w4,w15,w21,w31,w45,w59,w70,w98]

set_option maxRecDepth 16000 in
set_option maxHeartbeats 8000000 in
lemma s1678_bad : bad 8 s1678 := by
  exact ns 8 s1678 (by decide) (by decide +kernel)

def s1679 : List W := [w1,w4,w15,w21,w38,w45,w59,w70,w98]

set_option maxRecDepth 16000 in
set_option maxHeartbeats 8000000 in
lemma s1679_bad : bad 8 s1679 := by
  exact ns 8 s1679 (by decide) (by decide +kernel)

def s1680 : List W := [w1,w4,w15,w21,w31,w38,w70,w98,w103]

set_option maxRecDepth 16000 in
set_option maxHeartbeats 8000000 in
lemma s1680_bad : bad 8 s1680 := by
  exact ns 8 s1680 (by decide) (by decide +kernel)

def s1681 : List W := [w1,w4,w15,w21,w31,w38,w59,w98,w106]

set_option maxRecDepth 16000 in
set_option maxHeartbeats 8000000 in
lemma s1681_bad : bad 8 s1681 := by
  exact ns 8 s1681 (by decide) (by decide +kernel)

def s1682 : List W := [w1,w4,w15,w21,w31,w38,w59,w70,w98]

set_option maxRecDepth 16000 in
set_option maxHeartbeats 8000000 in
lemma s1682_bad : bad 9 s1682 := by
  apply np 8 s1682 [s231,s421,s573,s656,s848,s999,s1068,s1176,s1311,s1326,s1338,s1483,s1504,s1508,s1546,s1566,s1570,s1664,s1665,s1677,s1678,s1679,s1680,s1681] (by decide) (by decide)
  · decide +kernel
  · simp only [List.forall_mem_cons]
    exact ⟨s231_bad,s421_bad,s573_bad,s656_bad,s848_bad,s999_bad,s1068_bad,s1176_bad,s1311_bad,s1326_bad,s1338_bad,s1483_bad,s1504_bad,s1508_bad,s1546_bad,s1566_bad,s1570_bad,s1664_bad,s1665_bad,s1677_bad,s1678_bad,s1679_bad,s1680_bad,s1681_bad,by simp⟩

def s1683 : List W := [w1,w4,w15,w21,w31,w38,w59,w70,w81,w98]

set_option maxRecDepth 16000 in
set_option maxHeartbeats 8000000 in
lemma s1683_bad : bad 9 s1683 := by
  exact ns 9 s1683 (by decide) (by decide +kernel)

def s1684 : List W := [w1,w4,w12,w21,w49,w59,w70,w98]

set_option maxRecDepth 16000 in
set_option maxHeartbeats 8000000 in
lemma s1684_bad : bad 7 s1684 := by
  exact ns 7 s1684 (by decide) (by decide +kernel)

def s1685 : List W := [w1,w4,w15,w21,w45,w68,w70,w98]

set_option maxRecDepth 16000 in
set_option maxHeartbeats 8000000 in
lemma s1685_bad : bad 7 s1685 := by
  exact ns 7 s1685 (by decide) (by decide +kernel)

def s1686 : List W := [w1,w4,w15,w21,w45,w59,w79,w98]

set_option maxRecDepth 16000 in
set_option maxHeartbeats 8000000 in
lemma s1686_bad : bad 7 s1686 := by
  exact ns 7 s1686 (by decide) (by decide +kernel)

def s1687 : List W := [w1,w4,w15,w21,w45,w49,w70,w103]

set_option maxRecDepth 16000 in
set_option maxHeartbeats 8000000 in
lemma s1687_bad : bad 7 s1687 := by
  exact ns 7 s1687 (by decide) (by decide +kernel)

def s1688 : List W := [w1,w4,w15,w21,w45,w49,w59,w106]

set_option maxRecDepth 16000 in
set_option maxHeartbeats 8000000 in
lemma s1688_bad : bad 7 s1688 := by
  exact ns 7 s1688 (by decide) (by decide +kernel)

def s1689 : List W := [w1,w4,w15,w21,w45,w49,w59,w70,w98]

set_option maxRecDepth 16000 in
set_option maxHeartbeats 8000000 in
lemma s1689_bad : bad 8 s1689 := by
  apply np 7 s1689 [s160,s517,s781,s1126,s1684,s1421,s1472,s1535,s1685,s1686,s1687,s1688] (by decide) (by decide)
  · decide +kernel
  · simp only [List.forall_mem_cons]
    exact ⟨s160_bad,s517_bad,s781_bad,s1126_bad,s1684_bad,s1421_bad,s1472_bad,s1535_bad,s1685_bad,s1686_bad,s1687_bad,s1688_bad,by simp⟩

def s1690 : List W := [w1,w15,w21,w31,w38,w68,w71,w98]

set_option maxRecDepth 16000 in
set_option maxHeartbeats 8000000 in
lemma s1690_bad : bad 7 s1690 := by
  exact ns 7 s1690 (by decide) (by decide +kernel)

def s1691 : List W := [w1,w4,w21,w31,w38,w68,w74,w98]

set_option maxRecDepth 16000 in
set_option maxHeartbeats 8000000 in
lemma s1691_bad : bad 7 s1691 := by
  exact ns 7 s1691 (by decide) (by decide +kernel)

def s1692 : List W := [w1,w4,w15,w21,w31,w38,w68,w106]

set_option maxRecDepth 16000 in
set_option maxHeartbeats 8000000 in
lemma s1692_bad : bad 7 s1692 := by
  exact ns 7 s1692 (by decide) (by decide +kernel)

def s1693 : List W := [w1,w4,w15,w21,w31,w38,w68,w70,w98]

set_option maxRecDepth 16000 in
set_option maxHeartbeats 8000000 in
lemma s1693_bad : bad 8 s1693 := by
  apply np 7 s1693 [s190,s393,s811,s973,s1690,s1435,s1691,s1685,s1692] (by decide) (by decide)
  · decide +kernel
  · simp only [List.forall_mem_cons]
    exact ⟨s190_bad,s393_bad,s811_bad,s973_bad,s1690_bad,s1435_bad,s1691_bad,s1685_bad,s1692_bad,by simp⟩

def s1694 : List W := [w4,w15,w21,w31,w38,w60,w79,w98]

set_option maxRecDepth 16000 in
set_option maxHeartbeats 8000000 in
lemma s1694_bad : bad 7 s1694 := by
  exact ns 7 s1694 (by decide) (by decide +kernel)

def s1695 : List W := [w1,w4,w21,w31,w38,w63,w79,w98]

set_option maxRecDepth 16000 in
set_option maxHeartbeats 8000000 in
lemma s1695_bad : bad 7 s1695 := by
  exact ns 7 s1695 (by decide) (by decide +kernel)

def s1696 : List W := [w1,w4,w15,w21,w31,w38,w79,w103]

set_option maxRecDepth 16000 in
set_option maxHeartbeats 8000000 in
lemma s1696_bad : bad 7 s1696 := by
  exact ns 7 s1696 (by decide) (by decide +kernel)

def s1697 : List W := [w1,w4,w15,w21,w31,w38,w59,w79,w98]

set_option maxRecDepth 16000 in
set_option maxHeartbeats 8000000 in
lemma s1697_bad : bad 8 s1697 := by
  apply np 7 s1697 [s194,s397,s1694,s815,s977,s1695,s1436,s1686,s1696] (by decide) (by decide)
  · decide +kernel
  · simp only [List.forall_mem_cons]
    exact ⟨s194_bad,s397_bad,s1694_bad,s815_bad,s977_bad,s1695_bad,s1436_bad,s1686_bad,s1696_bad,by simp⟩

def s1698 : List W := [w1,w4,w15,w21,w31,w38,w49,w70,w103]

set_option maxRecDepth 16000 in
set_option maxHeartbeats 8000000 in
lemma s1698_bad : bad 8 s1698 := by
  apply np 7 s1698 [s191,s394,s1437,s1558,s1687,s1696] (by decide) (by decide)
  · decide +kernel
  · simp only [List.forall_mem_cons]
    exact ⟨s191_bad,s394_bad,s1437_bad,s1558_bad,s1687_bad,s1696_bad,by simp⟩

def s1699 : List W := [w1,w4,w15,w21,w31,w38,w49,w59,w106]

set_option maxRecDepth 16000 in
set_option maxHeartbeats 8000000 in
lemma s1699_bad : bad 8 s1699 := by
  apply np 7 s1699 [s816,s978,s1438,s1495,s1688,s1692] (by decide) (by decide)
  · decide +kernel
  · simp only [List.forall_mem_cons]
    exact ⟨s816_bad,s978_bad,s1438_bad,s1495_bad,s1688_bad,s1692_bad,by simp⟩

def s1700 : List W := [w1,w4,w15,w21,w31,w38,w49,w59,w70,w98]

set_option maxRecDepth 16000 in
set_option maxHeartbeats 8000000 in
lemma s1700_bad : bad 9 s1700 := by
  apply np 8 s1700 [s197,s400,s551,s818,s980,s1157,s1439,s1484,s1547,s1689,s1693,s1697,s1698,s1699] (by decide) (by decide)
  · decide +kernel
  · simp only [List.forall_mem_cons]
    exact ⟨s197_bad,s400_bad,s551_bad,s818_bad,s980_bad,s1157_bad,s1439_bad,s1484_bad,s1547_bad,s1689_bad,s1693_bad,s1697_bad,s1698_bad,s1699_bad,by simp⟩

def s1701 : List W := [w1,w4,w15,w31,w38,w57,w77,w101]

set_option maxRecDepth 16000 in
set_option maxHeartbeats 8000000 in
lemma s1701_bad : bad 7 s1701 := by
  exact ns 7 s1701 (by decide) (by decide +kernel)

def s1702 : List W := [w1,w4,w15,w21,w45,w57,w70,w101]

set_option maxRecDepth 16000 in
set_option maxHeartbeats 8000000 in
lemma s1702_bad : bad 7 s1702 := by
  exact ns 7 s1702 (by decide) (by decide +kernel)

def s1703 : List W := [w1,w4,w15,w21,w31,w38,w57,w70,w101]

set_option maxRecDepth 16000 in
set_option maxHeartbeats 8000000 in
lemma s1703_bad : bad 8 s1703 := by
  apply np 7 s1703 [s130,s356,s1277,s1297,s1515,s1701,s1702] (by decide) (by decide)
  · decide +kernel
  · simp only [List.forall_mem_cons]
    exact ⟨s130_bad,s356_bad,s1277_bad,s1297_bad,s1515_bad,s1701_bad,s1702_bad,by simp⟩

def s1704 : List W := [w1,w4,w15,w21,w45,w49,w77,w101]

set_option maxRecDepth 16000 in
set_option maxHeartbeats 8000000 in
lemma s1704_bad : bad 7 s1704 := by
  exact ns 7 s1704 (by decide) (by decide +kernel)

def s1705 : List W := [w1,w4,w15,w21,w31,w38,w49,w77,w101]

set_option maxRecDepth 16000 in
set_option maxHeartbeats 8000000 in
lemma s1705_bad : bad 8 s1705 := by
  apply np 7 s1705 [s136,s361,s1294,s1347,s1312,s1701,s1704] (by decide) (by decide)
  · decide +kernel
  · simp only [List.forall_mem_cons]
    exact ⟨s136_bad,s361_bad,s1294_bad,s1347_bad,s1312_bad,s1701_bad,s1704_bad,by simp⟩

def s1706 : List W := [w4,w15,w21,w45,w46,w49,w70,w101]

set_option maxRecDepth 16000 in
set_option maxHeartbeats 8000000 in
lemma s1706_bad : bad 7 s1706 := by
  exact ns 7 s1706 (by decide) (by decide +kernel)

def s1707 : List W := [w1,w4,w12,w21,w49,w70,w101]

set_option maxRecDepth 16000 in
set_option maxHeartbeats 8000000 in
lemma s1707_bad : bad 7 s1707 := by
  exact ns 7 s1707 (by decide) (by decide +kernel)

def s1708 : List W := [w1,w4,w12,w15,w21,w49,w70,w101]

set_option maxRecDepth 16000 in
set_option maxHeartbeats 8000000 in
lemma s1708_bad : bad 7 s1708 := by
  exact ns 7 s1708 (by decide) (by decide +kernel)

def s1709 : List W := [w1,w4,w12,w21,w45,w49,w70,w101]

set_option maxRecDepth 16000 in
set_option maxHeartbeats 8000000 in
lemma s1709_bad : bad 7 s1709 := by
  exact ns 7 s1709 (by decide) (by decide +kernel)

def s1710 : List W := [w1,w4,w15,w21,w45,w53,w70,w101]

set_option maxRecDepth 16000 in
set_option maxHeartbeats 8000000 in
lemma s1710_bad : bad 7 s1710 := by
  exact ns 7 s1710 (by decide) (by decide +kernel)

def s1711 : List W := [w1,w4,w15,w21,w45,w49,w74,w101]

set_option maxRecDepth 16000 in
set_option maxHeartbeats 8000000 in
lemma s1711_bad : bad 7 s1711 := by
  exact ns 7 s1711 (by decide) (by decide +kernel)

def s1712 : List W := [w1,w4,w21,w45,w49,w70,w74,w101]

set_option maxRecDepth 16000 in
set_option maxHeartbeats 8000000 in
lemma s1712_bad : bad 7 s1712 := by
  exact ns 7 s1712 (by decide) (by decide +kernel)

def s1713 : List W := [w1,w4,w15,w21,w45,w49,w79,w101]

set_option maxRecDepth 16000 in
set_option maxHeartbeats 8000000 in
lemma s1713_bad : bad 7 s1713 := by
  exact ns 7 s1713 (by decide) (by decide +kernel)

def s1714 : List W := [w1,w4,w15,w21,w45,w49,w70,w101]

set_option maxRecDepth 16000 in
set_option maxHeartbeats 8000000 in
lemma s1714_bad : bad 8 s1714 := by
  apply np 7 s1714 [s161,s227,s1706,s650,s568,s844,s1171,s1306,s1707,s1708,s1709,s1365,s1710,s1424,s1537,s1711,s1712,s1702,s1704,s1713,s1687] (by decide) (by decide)
  · decide +kernel
  · simp only [List.forall_mem_cons]
    exact ⟨s161_bad,s227_bad,s1706_bad,s650_bad,s568_bad,s844_bad,s1171_bad,s1306_bad,s1707_bad,s1708_bad,s1709_bad,s1365_bad,s1710_bad,s1424_bad,s1537_bad,s1711_bad,s1712_bad,s1702_bad,s1704_bad,s1713_bad,s1687_bad,by simp⟩

def s1715 : List W := [w1,w4,w15,w21,w31,w45,w49,w70,w101]

set_option maxRecDepth 16000 in
set_option maxHeartbeats 8000000 in
lemma s1715_bad : bad 8 s1715 := by
  exact ns 8 s1715 (by decide) (by decide +kernel)

def s1716 : List W := [w1,w4,w15,w21,w38,w45,w49,w70,w101]

set_option maxRecDepth 16000 in
set_option maxHeartbeats 8000000 in
lemma s1716_bad : bad 8 s1716 := by
  exact ns 8 s1716 (by decide) (by decide +kernel)

def s1717 : List W := [w1,w4,w15,w21,w31,w38,w49,w79,w101]

set_option maxRecDepth 16000 in
set_option maxHeartbeats 8000000 in
lemma s1717_bad : bad 8 s1717 := by
  exact ns 8 s1717 (by decide) (by decide +kernel)

def s1718 : List W := [w1,w4,w15,w21,w31,w38,w49,w70,w101]

set_option maxRecDepth 16000 in
set_option maxHeartbeats 8000000 in
lemma s1718_bad : bad 9 s1718 := by
  apply np 8 s1718 [s206,s232,s245,s409,s422,s434,s658,s13,s849,s1000,s1177,s1313,s1327,s1339,s1391,s1416,s1446,s1559,s1567,s1571,s1703,s1705,s1714,s1715,s1716,s1717,s1698] (by decide) (by decide)
  · decide +kernel
  · simp only [List.forall_mem_cons]
    exact ⟨s206_bad,s232_bad,s245_bad,s409_bad,s422_bad,s434_bad,s658_bad,s13_bad,s849_bad,s1000_bad,s1177_bad,s1313_bad,s1327_bad,s1339_bad,s1391_bad,s1416_bad,s1446_bad,s1559_bad,s1567_bad,s1571_bad,s1703_bad,s1705_bad,s1714_bad,s1715_bad,s1716_bad,s1717_bad,s1698_bad,by simp⟩

def s1719 : List W := [w1,w4,w15,w21,w45,w49,w70,w81,w101]

set_option maxRecDepth 16000 in
set_option maxHeartbeats 8000000 in
lemma s1719_bad : bad 8 s1719 := by
  exact ns 8 s1719 (by decide) (by decide +kernel)

def s1720 : List W := [w1,w4,w15,w21,w31,w38,w70,w98,w101]

set_option maxRecDepth 16000 in
set_option maxHeartbeats 8000000 in
lemma s1720_bad : bad 8 s1720 := by
  exact ns 8 s1720 (by decide) (by decide +kernel)

def s1721 : List W := [w1,w4,w15,w21,w31,w38,w49,w101,w104]

set_option maxRecDepth 16000 in
set_option maxHeartbeats 8000000 in
lemma s1721_bad : bad 8 s1721 := by
  exact ns 8 s1721 (by decide) (by decide +kernel)

def s1722 : List W := [w1,w4,w15,w21,w31,w38,w49,w70,w81,w101]

set_option maxRecDepth 16000 in
set_option maxHeartbeats 8000000 in
lemma s1722_bad : bad 9 s1722 := by
  apply np 8 s1722 [s208,s411,s1262,s1393,s1561,s1719,s1643,s1659,s1720,s1721] (by decide) (by decide)
  · decide +kernel
  · simp only [List.forall_mem_cons]
    exact ⟨s208_bad,s411_bad,s1262_bad,s1393_bad,s1561_bad,s1719_bad,s1643_bad,s1659_bad,s1720_bad,s1721_bad,by simp⟩

def s1723 : List W := [w1,w4,w15,w21,w45,w49,w59,w70,w101]

set_option maxRecDepth 16000 in
set_option maxHeartbeats 8000000 in
lemma s1723_bad : bad 8 s1723 := by
  exact ns 8 s1723 (by decide) (by decide +kernel)

def s1724 : List W := [w1,w4,w15,w21,w31,w38,w49,w59,w70,w101]

set_option maxRecDepth 16000 in
set_option maxHeartbeats 8000000 in
lemma s1724_bad : bad 9 s1724 := by
  apply np 8 s1724 [s207,s410,s583,s819,s981,s1158,s1392,s1509,s1560,s1723] (by decide) (by decide)
  · decide +kernel
  · simp only [List.forall_mem_cons]
    exact ⟨s207_bad,s410_bad,s583_bad,s819_bad,s981_bad,s1158_bad,s1392_bad,s1509_bad,s1560_bad,s1723_bad,by simp⟩

def s1725 : List W := [w1,w4,w15,w31,w38,w57,w66,w104]

set_option maxRecDepth 16000 in
set_option maxHeartbeats 8000000 in
lemma s1725_bad : bad 7 s1725 := by
  exact ns 7 s1725 (by decide) (by decide +kernel)

def s1726 : List W := [w1,w4,w15,w21,w45,w57,w59,w104]

set_option maxRecDepth 16000 in
set_option maxHeartbeats 8000000 in
lemma s1726_bad : bad 7 s1726 := by
  exact ns 7 s1726 (by decide) (by decide +kernel)

def s1727 : List W := [w1,w4,w15,w21,w31,w38,w57,w59,w104]

set_option maxRecDepth 16000 in
set_option maxHeartbeats 8000000 in
lemma s1727_bad : bad 8 s1727 := by
  apply np 7 s1727 [s751,s936,s1278,s1298,s1452,s1725,s1726] (by decide) (by decide)
  · decide +kernel
  · simp only [List.forall_mem_cons]
    exact ⟨s751_bad,s936_bad,s1278_bad,s1298_bad,s1452_bad,s1725_bad,s1726_bad,by simp⟩

def s1728 : List W := [w1,w4,w15,w21,w45,w49,w66,w104]

set_option maxRecDepth 16000 in
set_option maxHeartbeats 8000000 in
lemma s1728_bad : bad 7 s1728 := by
  exact ns 7 s1728 (by decide) (by decide +kernel)

def s1729 : List W := [w1,w4,w15,w21,w31,w38,w49,w66,w104]

set_option maxRecDepth 16000 in
set_option maxHeartbeats 8000000 in
lemma s1729_bad : bad 8 s1729 := by
  apply np 7 s1729 [s756,s940,s1286,s1344,s1314,s1725,s1728] (by decide) (by decide)
  · decide +kernel
  · simp only [List.forall_mem_cons]
    exact ⟨s756_bad,s940_bad,s1286_bad,s1344_bad,s1314_bad,s1725_bad,s1728_bad,by simp⟩

def s1730 : List W := [w1,w15,w21,w45,w47,w49,w59,w104]

set_option maxRecDepth 16000 in
set_option maxHeartbeats 8000000 in
lemma s1730_bad : bad 7 s1730 := by
  exact ns 7 s1730 (by decide) (by decide +kernel)

def s1731 : List W := [w1,w4,w12,w21,w49,w59,w104]

set_option maxRecDepth 16000 in
set_option maxHeartbeats 8000000 in
lemma s1731_bad : bad 7 s1731 := by
  exact ns 7 s1731 (by decide) (by decide +kernel)

def s1732 : List W := [w1,w4,w12,w15,w21,w49,w59,w104]

set_option maxRecDepth 16000 in
set_option maxHeartbeats 8000000 in
lemma s1732_bad : bad 7 s1732 := by
  exact ns 7 s1732 (by decide) (by decide +kernel)

def s1733 : List W := [w1,w4,w12,w21,w45,w49,w59,w104]

set_option maxRecDepth 16000 in
set_option maxHeartbeats 8000000 in
lemma s1733_bad : bad 7 s1733 := by
  exact ns 7 s1733 (by decide) (by decide +kernel)

def s1734 : List W := [w1,w4,w15,w21,w45,w53,w59,w104]

set_option maxRecDepth 16000 in
set_option maxHeartbeats 8000000 in
lemma s1734_bad : bad 7 s1734 := by
  exact ns 7 s1734 (by decide) (by decide +kernel)

def s1735 : List W := [w1,w4,w15,w21,w45,w49,w63,w104]

set_option maxRecDepth 16000 in
set_option maxHeartbeats 8000000 in
lemma s1735_bad : bad 7 s1735 := by
  exact ns 7 s1735 (by decide) (by decide +kernel)

def s1736 : List W := [w1,w4,w21,w45,w49,w59,w63,w104]

set_option maxRecDepth 16000 in
set_option maxHeartbeats 8000000 in
lemma s1736_bad : bad 7 s1736 := by
  exact ns 7 s1736 (by decide) (by decide +kernel)

def s1737 : List W := [w1,w4,w15,w21,w45,w49,w68,w104]

set_option maxRecDepth 16000 in
set_option maxHeartbeats 8000000 in
lemma s1737_bad : bad 7 s1737 := by
  exact ns 7 s1737 (by decide) (by decide +kernel)

def s1738 : List W := [w1,w4,w15,w21,w45,w49,w59,w104]

set_option maxRecDepth 16000 in
set_option maxHeartbeats 8000000 in
lemma s1738_bad : bad 8 s1738 := by
  apply np 7 s1738 [s228,s569,s783,s845,s1730,s1060,s1172,s1307,s1731,s1732,s1733,s1368,s1734,s1425,s1474,s1735,s1736,s1726,s1728,s1737,s1688] (by decide) (by decide)
  · decide +kernel
  · simp only [List.forall_mem_cons]
    exact ⟨s228_bad,s569_bad,s783_bad,s845_bad,s1730_bad,s1060_bad,s1172_bad,s1307_bad,s1731_bad,s1732_bad,s1733_bad,s1368_bad,s1734_bad,s1425_bad,s1474_bad,s1735_bad,s1736_bad,s1726_bad,s1728_bad,s1737_bad,s1688_bad,by simp⟩

def s1739 : List W := [w1,w4,w15,w21,w31,w45,w49,w59,w104]

set_option maxRecDepth 16000 in
set_option maxHeartbeats 8000000 in
lemma s1739_bad : bad 8 s1739 := by
  exact ns 8 s1739 (by decide) (by decide +kernel)

def s1740 : List W := [w1,w4,w15,w21,w38,w45,w49,w59,w104]

set_option maxRecDepth 16000 in
set_option maxHeartbeats 8000000 in
lemma s1740_bad : bad 8 s1740 := by
  exact ns 8 s1740 (by decide) (by decide +kernel)

def s1741 : List W := [w1,w4,w15,w21,w31,w38,w49,w68,w104]

set_option maxRecDepth 16000 in
set_option maxHeartbeats 8000000 in
lemma s1741_bad : bad 8 s1741 := by
  exact ns 8 s1741 (by decide) (by decide +kernel)

def s1742 : List W := [w1,w4,w15,w21,w31,w38,w49,w59,w104]

set_option maxRecDepth 16000 in
set_option maxHeartbeats 8000000 in
lemma s1742_bad : bad 9 s1742 := by
  apply np 8 s1742 [s233,s423,s574,s828,s850,s860,s990,s1001,s1010,s1070,s670,s1315,s1328,s1340,s1407,s1417,s1447,s1496,s1505,s1510,s1727,s1729,s1738,s1739,s1740,s1741,s1699] (by decide) (by decide)
  · decide +kernel
  · simp only [List.forall_mem_cons]
    exact ⟨s233_bad,s423_bad,s574_bad,s828_bad,s850_bad,s860_bad,s990_bad,s1001_bad,s1010_bad,s1070_bad,s670_bad,s1315_bad,s1328_bad,s1340_bad,s1407_bad,s1417_bad,s1447_bad,s1496_bad,s1505_bad,s1510_bad,s1727_bad,s1729_bad,s1738_bad,s1739_bad,s1740_bad,s1741_bad,s1699_bad,by simp⟩

def s1743 : List W := [w1,w4,w15,w21,w45,w49,w59,w81,w104]

set_option maxRecDepth 16000 in
set_option maxHeartbeats 8000000 in
lemma s1743_bad : bad 8 s1743 := by
  exact ns 8 s1743 (by decide) (by decide +kernel)

def s1744 : List W := [w1,w4,w15,w21,w31,w38,w59,w98,w104]

set_option maxRecDepth 16000 in
set_option maxHeartbeats 8000000 in
lemma s1744_bad : bad 8 s1744 := by
  exact ns 8 s1744 (by decide) (by decide +kernel)

def s1745 : List W := [w1,w4,w15,w21,w31,w38,w49,w59,w81,w104]

set_option maxRecDepth 16000 in
set_option maxHeartbeats 8000000 in
lemma s1745_bad : bad 9 s1745 := by
  apply np 8 s1745 [s830,s992,s1263,s1409,s1498,s1743,s1644,s1660,s1744,s1721] (by decide) (by decide)
  · decide +kernel
  · simp only [List.forall_mem_cons]
    exact ⟨s830_bad,s992_bad,s1263_bad,s1409_bad,s1498_bad,s1743_bad,s1644_bad,s1660_bad,s1744_bad,s1721_bad,by simp⟩

def s1746 : List W := [w1,w4,w15,w21,w45,w49,w59,w70,w104]

set_option maxRecDepth 16000 in
set_option maxHeartbeats 8000000 in
lemma s1746_bad : bad 8 s1746 := by
  exact ns 8 s1746 (by decide) (by decide +kernel)

def s1747 : List W := [w1,w4,w15,w21,w31,w38,w49,w59,w70,w104]

set_option maxRecDepth 16000 in
set_option maxHeartbeats 8000000 in
lemma s1747_bad : bad 9 s1747 := by
  apply np 8 s1747 [s209,s412,s554,s829,s991,s1183,s1408,s1497,s1572,s1746] (by decide) (by decide)
  · decide +kernel
  · simp only [List.forall_mem_cons]
    exact ⟨s209_bad,s412_bad,s554_bad,s829_bad,s991_bad,s1183_bad,s1408_bad,s1497_bad,s1572_bad,s1746_bad,by simp⟩

def s1748 : List W := [w1,w4,w15,w45,w57,w66,w70,w81]

set_option maxRecDepth 16000 in
set_option maxHeartbeats 8000000 in
lemma s1748_bad : bad 7 s1748 := by
  exact ns 7 s1748 (by decide) (by decide +kernel)

def s1749 : List W := [w1,w4,w15,w31,w38,w57,w66,w70,w81]

set_option maxRecDepth 16000 in
set_option maxHeartbeats 8000000 in
lemma s1749_bad : bad 8 s1749 := by
  apply np 7 s1749 [s125,s352,s746,s932,s1082,s1280,s1272,s1512,s1748,s1617,s1649,s1725] (by decide) (by decide)
  · decide +kernel
  · simp only [List.forall_mem_cons]
    exact ⟨s125_bad,s352_bad,s746_bad,s932_bad,s1082_bad,s1280_bad,s1272_bad,s1512_bad,s1748_bad,s1617_bad,s1649_bad,s1725_bad,by simp⟩

def s1750 : List W := [w1,w4,w15,w45,w57,w59,w77,w81]

set_option maxRecDepth 16000 in
set_option maxHeartbeats 8000000 in
lemma s1750_bad : bad 7 s1750 := by
  exact ns 7 s1750 (by decide) (by decide +kernel)

def s1751 : List W := [w1,w4,w15,w31,w38,w57,w59,w77,w81]

set_option maxRecDepth 16000 in
set_option maxHeartbeats 8000000 in
lemma s1751_bad : bad 8 s1751 := by
  apply np 7 s1751 [s126,s353,s470,s747,s933,s1288,s1449,s1273,s1750,s1618,s1650,s1701] (by decide) (by decide)
  · decide +kernel
  · simp only [List.forall_mem_cons]
    exact ⟨s126_bad,s353_bad,s470_bad,s747_bad,s933_bad,s1288_bad,s1449_bad,s1273_bad,s1750_bad,s1618_bad,s1650_bad,s1701_bad,by simp⟩

def s1752 : List W := [w1,w4,w12,w21,w57,w59,w70,w81]

set_option maxRecDepth 16000 in
set_option maxHeartbeats 8000000 in
lemma s1752_bad : bad 7 s1752 := by
  exact ns 7 s1752 (by decide) (by decide +kernel)

def s1753 : List W := [w1,w4,w15,w21,w45,w57,w59,w70,w81]

set_option maxRecDepth 16000 in
set_option maxHeartbeats 8000000 in
lemma s1753_bad : bad 8 s1753 := by
  apply np 7 s1753 [s128,s472,s749,s1084,s1274,s1752,s1296,s1451,s1514,s1748,s1750,s1605,s1619,s1702,s1726] (by decide) (by decide)
  · decide +kernel
  · simp only [List.forall_mem_cons]
    exact ⟨s128_bad,s472_bad,s749_bad,s1084_bad,s1274_bad,s1752_bad,s1296_bad,s1451_bad,s1514_bad,s1748_bad,s1750_bad,s1605_bad,s1619_bad,s1702_bad,s1726_bad,by simp⟩

def s1754 : List W := [w1,w4,w15,w21,w31,w38,w57,w59,w70,w81]

set_option maxRecDepth 16000 in
set_option maxHeartbeats 8000000 in
lemma s1754_bad : bad 9 s1754 := by
  apply np 8 s1754 [s131,s357,s475,s752,s937,s1087,s1279,s1299,s1453,s1516,s1749,s1751,s1606,s1753,s1620,s1651,s1703,s1727] (by decide) (by decide)
  · decide +kernel
  · simp only [List.forall_mem_cons]
    exact ⟨s131_bad,s357_bad,s475_bad,s752_bad,s937_bad,s1087_bad,s1279_bad,s1299_bad,s1453_bad,s1516_bad,s1749_bad,s1751_bad,s1606_bad,s1753_bad,s1620_bad,s1651_bad,s1703_bad,s1727_bad,by simp⟩

def s1755 : List W := [w1,w4,w15,w45,w49,w66,w77,w81]

set_option maxRecDepth 16000 in
set_option maxHeartbeats 8000000 in
lemma s1755_bad : bad 7 s1755 := by
  exact ns 7 s1755 (by decide) (by decide +kernel)

def s1756 : List W := [w1,w4,w15,w38,w49,w66,w77,w87]

set_option maxRecDepth 16000 in
set_option maxHeartbeats 8000000 in
lemma s1756_bad : bad 7 s1756 := by
  exact ns 7 s1756 (by decide) (by decide +kernel)

def s1757 : List W := [w1,w4,w15,w31,w49,w66,w77,w91]

set_option maxRecDepth 16000 in
set_option maxHeartbeats 8000000 in
lemma s1757_bad : bad 7 s1757 := by
  exact ns 7 s1757 (by decide) (by decide +kernel)

def s1758 : List W := [w1,w4,w15,w31,w38,w66,w77,w98]

set_option maxRecDepth 16000 in
set_option maxHeartbeats 8000000 in
lemma s1758_bad : bad 7 s1758 := by
  exact ns 7 s1758 (by decide) (by decide +kernel)

def s1759 : List W := [w1,w4,w15,w31,w38,w49,w66,w77,w81]

set_option maxRecDepth 16000 in
set_option maxHeartbeats 8000000 in
lemma s1759_bad : bad 8 s1759 := by
  apply np 7 s1759 [s133,s359,s753,s938,s1342,s1289,s1281,s1755,s1756,s1757,s1758] (by decide) (by decide)
  · decide +kernel
  · simp only [List.forall_mem_cons]
    exact ⟨s133_bad,s359_bad,s753_bad,s938_bad,s1342_bad,s1289_bad,s1281_bad,s1755_bad,s1756_bad,s1757_bad,s1758_bad,by simp⟩

def s1760 : List W := [w1,w4,w12,w21,w49,w66,w70,w81]

set_option maxRecDepth 16000 in
set_option maxHeartbeats 8000000 in
lemma s1760_bad : bad 7 s1760 := by
  exact ns 7 s1760 (by decide) (by decide +kernel)

def s1761 : List W := [w1,w4,w15,w21,w45,w49,w66,w70,w81]

set_option maxRecDepth 16000 in
set_option maxHeartbeats 8000000 in
lemma s1761_bad : bad 8 s1761 := by
  apply np 7 s1761 [s155,s754,s1121,s1282,s1760,s1343,s1302,s1530,s1748,s1755,s1630,s1673,s1728] (by decide) (by decide)
  · decide +kernel
  · simp only [List.forall_mem_cons]
    exact ⟨s155_bad,s754_bad,s1121_bad,s1282_bad,s1760_bad,s1343_bad,s1302_bad,s1530_bad,s1748_bad,s1755_bad,s1630_bad,s1673_bad,s1728_bad,by simp⟩

def s1762 : List W := [w1,w4,w15,w21,w31,w38,w49,w66,w70,w81]

set_option maxRecDepth 16000 in
set_option maxHeartbeats 8000000 in
lemma s1762_bad : bad 9 s1762 := by
  apply np 8 s1762 [s132,s358,s757,s941,s1088,s1287,s1345,s1300,s1517,s1749,s1759,s1761,s1621,s1652,s1664,s1729] (by decide) (by decide)
  · decide +kernel
  · simp only [List.forall_mem_cons]
    exact ⟨s132_bad,s358_bad,s757_bad,s941_bad,s1088_bad,s1287_bad,s1345_bad,s1300_bad,s1517_bad,s1749_bad,s1759_bad,s1761_bad,s1621_bad,s1652_bad,s1664_bad,s1729_bad,by simp⟩

def s1763 : List W := [w1,w4,w12,w21,w49,w59,w77,w81]

set_option maxRecDepth 16000 in
set_option maxHeartbeats 8000000 in
lemma s1763_bad : bad 7 s1763 := by
  exact ns 7 s1763 (by decide) (by decide +kernel)

def s1764 : List W := [w1,w4,w15,w21,w45,w49,w59,w77,w81]

set_option maxRecDepth 16000 in
set_option maxHeartbeats 8000000 in
lemma s1764_bad : bad 8 s1764 := by
  apply np 7 s1764 [s134,s512,s776,s1290,s1763,s1346,s1467,s1303,s1750,s1755,s1631,s1674,s1704] (by decide) (by decide)
  · decide +kernel
  · simp only [List.forall_mem_cons]
    exact ⟨s134_bad,s512_bad,s776_bad,s1290_bad,s1763_bad,s1346_bad,s1467_bad,s1303_bad,s1750_bad,s1755_bad,s1631_bad,s1674_bad,s1704_bad,by simp⟩

def s1765 : List W := [w1,w4,w15,w21,w31,w38,w49,w59,w77,w81]

set_option maxRecDepth 16000 in
set_option maxHeartbeats 8000000 in
lemma s1765_bad : bad 9 s1765 := by
  apply np 8 s1765 [s137,s362,s476,s758,s942,s1295,s1348,s1454,s1301,s1751,s1759,s1764,s1622,s1653,s1665,s1705] (by decide) (by decide)
  · decide +kernel
  · simp only [List.forall_mem_cons]
    exact ⟨s137_bad,s362_bad,s476_bad,s758_bad,s942_bad,s1295_bad,s1348_bad,s1454_bad,s1301_bad,s1751_bad,s1759_bad,s1764_bad,s1622_bad,s1653_bad,s1665_bad,s1705_bad,by simp⟩

def s1766 : List W := [w4,w15,w21,w45,w46,w49,w59,w70,w81]

set_option maxRecDepth 16000 in
set_option maxHeartbeats 8000000 in
lemma s1766_bad : bad 8 s1766 := by
  exact ns 8 s1766 (by decide) (by decide +kernel)

def s1767 : List W := [w1,w15,w21,w45,w47,w49,w59,w70,w81]

set_option maxRecDepth 16000 in
set_option maxHeartbeats 8000000 in
lemma s1767_bad : bad 8 s1767 := by
  exact ns 8 s1767 (by decide) (by decide +kernel)

def s1768 : List W := [w4,w12,w13,w21,w49,w59,w70,w81]

set_option maxRecDepth 16000 in
set_option maxHeartbeats 8000000 in
lemma s1768_bad : bad 7 s1768 := by
  exact ns 7 s1768 (by decide) (by decide +kernel)

def s1769 : List W := [w4,w12,w21,w49,w59,w60,w70,w81]

set_option maxRecDepth 16000 in
set_option maxHeartbeats 8000000 in
lemma s1769_bad : bad 7 s1769 := by
  exact ns 7 s1769 (by decide) (by decide +kernel)

def s1770 : List W := [w1,w4,w12,w21,w49,w59,w70,w83]

set_option maxRecDepth 16000 in
set_option maxHeartbeats 8000000 in
lemma s1770_bad : bad 7 s1770 := by
  exact ns 7 s1770 (by decide) (by decide +kernel)

def s1771 : List W := [w1,w12,w14,w21,w49,w59,w70,w81]

set_option maxRecDepth 16000 in
set_option maxHeartbeats 8000000 in
lemma s1771_bad : bad 7 s1771 := by
  exact ns 7 s1771 (by decide) (by decide +kernel)

def s1772 : List W := [w1,w12,w21,w49,w59,w70,w71,w81]

set_option maxRecDepth 16000 in
set_option maxHeartbeats 8000000 in
lemma s1772_bad : bad 7 s1772 := by
  exact ns 7 s1772 (by decide) (by decide +kernel)

def s1773 : List W := [w1,w4,w12,w21,w49,w59,w70,w85]

set_option maxRecDepth 16000 in
set_option maxHeartbeats 8000000 in
lemma s1773_bad : bad 7 s1773 := by
  exact ns 7 s1773 (by decide) (by decide +kernel)

def s1774 : List W := [w1,w4,w12,w27,w49,w59,w70,w81]

set_option maxRecDepth 16000 in
set_option maxHeartbeats 8000000 in
lemma s1774_bad : bad 7 s1774 := by
  exact ns 7 s1774 (by decide) (by decide +kernel)

def s1775 : List W := [w1,w4,w12,w21,w52,w59,w70,w81]

set_option maxRecDepth 16000 in
set_option maxHeartbeats 8000000 in
lemma s1775_bad : bad 7 s1775 := by
  exact ns 7 s1775 (by decide) (by decide +kernel)

def s1776 : List W := [w1,w4,w12,w21,w49,w61,w70,w81]

set_option maxRecDepth 16000 in
set_option maxHeartbeats 8000000 in
lemma s1776_bad : bad 7 s1776 := by
  exact ns 7 s1776 (by decide) (by decide +kernel)

def s1777 : List W := [w1,w4,w12,w21,w49,w59,w72,w81]

set_option maxRecDepth 16000 in
set_option maxHeartbeats 8000000 in
lemma s1777_bad : bad 7 s1777 := by
  exact ns 7 s1777 (by decide) (by decide +kernel)

def s1778 : List W := [w1,w4,w12,w21,w49,w59,w70,w94]

set_option maxRecDepth 16000 in
set_option maxHeartbeats 8000000 in
lemma s1778_bad : bad 7 s1778 := by
  exact ns 7 s1778 (by decide) (by decide +kernel)

def s1779 : List W := [w1,w4,w12,w21,w49,w68,w70,w81]

set_option maxRecDepth 16000 in
set_option maxHeartbeats 8000000 in
lemma s1779_bad : bad 7 s1779 := by
  exact ns 7 s1779 (by decide) (by decide +kernel)

def s1780 : List W := [w1,w4,w12,w21,w49,w59,w79,w81]

set_option maxRecDepth 16000 in
set_option maxHeartbeats 8000000 in
lemma s1780_bad : bad 7 s1780 := by
  exact ns 7 s1780 (by decide) (by decide +kernel)

def s1781 : List W := [w1,w4,w12,w21,w59,w70,w81,w98]

set_option maxRecDepth 16000 in
set_option maxHeartbeats 8000000 in
lemma s1781_bad : bad 7 s1781 := by
  exact ns 7 s1781 (by decide) (by decide +kernel)

def s1782 : List W := [w1,w4,w12,w21,w49,w59,w70,w101]

set_option maxRecDepth 16000 in
set_option maxHeartbeats 8000000 in
lemma s1782_bad : bad 7 s1782 := by
  exact ns 7 s1782 (by decide) (by decide +kernel)

def s1783 : List W := [w1,w4,w12,w21,w49,w70,w81,w101]

set_option maxRecDepth 16000 in
set_option maxHeartbeats 8000000 in
lemma s1783_bad : bad 7 s1783 := by
  exact ns 7 s1783 (by decide) (by decide +kernel)

def s1784 : List W := [w1,w4,w12,w21,w49,w59,w70,w104]

set_option maxRecDepth 16000 in
set_option maxHeartbeats 8000000 in
lemma s1784_bad : bad 7 s1784 := by
  exact ns 7 s1784 (by decide) (by decide +kernel)

def s1785 : List W := [w1,w4,w12,w21,w49,w59,w81,w104]

set_option maxRecDepth 16000 in
set_option maxHeartbeats 8000000 in
lemma s1785_bad : bad 7 s1785 := by
  exact ns 7 s1785 (by decide) (by decide +kernel)

def s1786 : List W := [w1,w4,w12,w21,w49,w59,w70,w81]

set_option maxRecDepth 16000 in
set_option maxHeartbeats 8000000 in
lemma s1786_bad : bad 8 s1786 := by
  apply np 7 s1786 [s1768,s507,s563,s1769,s646,s1770,s1771,s1056,s1116,s1166,s1772,s1773,s1774,s1775,s1776,s1777,s1778,s1752,s1760,s1763,s1613,s1779,s1780,s1666,s1684,s1781,s1707,s1782,s1783,s1731,s1784,s1785] (by decide) (by decide)
  · decide +kernel
  · simp only [List.forall_mem_cons]
    exact ⟨s1768_bad,s507_bad,s563_bad,s1769_bad,s646_bad,s1770_bad,s1771_bad,s1056_bad,s1116_bad,s1166_bad,s1772_bad,s1773_bad,s1774_bad,s1775_bad,s1776_bad,s1777_bad,s1778_bad,s1752_bad,s1760_bad,s1763_bad,s1613_bad,s1779_bad,s1780_bad,s1666_bad,s1684_bad,s1781_bad,s1707_bad,s1782_bad,s1783_bad,s1731_bad,s1784_bad,s1785_bad,by simp⟩

def s1787 : List W := [w4,w13,w15,w21,w49,w59,w70,w81]

set_option maxRecDepth 16000 in
set_option maxHeartbeats 8000000 in
lemma s1787_bad : bad 7 s1787 := by
  exact ns 7 s1787 (by decide) (by decide +kernel)

def s1788 : List W := [w1,w14,w15,w21,w49,w59,w70,w81]

set_option maxRecDepth 16000 in
set_option maxHeartbeats 8000000 in
lemma s1788_bad : bad 7 s1788 := by
  exact ns 7 s1788 (by decide) (by decide +kernel)

def s1789 : List W := [w1,w4,w15,w21,w49,w59,w70,w94]

set_option maxRecDepth 16000 in
set_option maxHeartbeats 8000000 in
lemma s1789_bad : bad 7 s1789 := by
  exact ns 7 s1789 (by decide) (by decide +kernel)

def s1790 : List W := [w1,w4,w12,w15,w21,w49,w59,w70,w81]

set_option maxRecDepth 16000 in
set_option maxHeartbeats 8000000 in
lemma s1790_bad : bad 8 s1790 := by
  apply np 7 s1790 [s1787,s508,s1788,s1117,s1789,s1213,s1361,s1468,s1531,s1667,s1708,s1732] (by decide) (by decide)
  · decide +kernel
  · simp only [List.forall_mem_cons]
    exact ⟨s1787_bad,s508_bad,s1788_bad,s1117_bad,s1789_bad,s1213_bad,s1361_bad,s1468_bad,s1531_bad,s1667_bad,s1708_bad,s1732_bad,by simp⟩

def s1791 : List W := [w1,w4,w27,w45,w49,w59,w70,w81]

set_option maxRecDepth 16000 in
set_option maxHeartbeats 8000000 in
lemma s1791_bad : bad 7 s1791 := by
  exact ns 7 s1791 (by decide) (by decide +kernel)

def s1792 : List W := [w1,w4,w21,w45,w52,w59,w70,w81]

set_option maxRecDepth 16000 in
set_option maxHeartbeats 8000000 in
lemma s1792_bad : bad 7 s1792 := by
  exact ns 7 s1792 (by decide) (by decide +kernel)

def s1793 : List W := [w1,w4,w21,w45,w49,w61,w70,w81]

set_option maxRecDepth 16000 in
set_option maxHeartbeats 8000000 in
lemma s1793_bad : bad 7 s1793 := by
  exact ns 7 s1793 (by decide) (by decide +kernel)

def s1794 : List W := [w1,w4,w21,w45,w49,w59,w72,w81]

set_option maxRecDepth 16000 in
set_option maxHeartbeats 8000000 in
lemma s1794_bad : bad 7 s1794 := by
  exact ns 7 s1794 (by decide) (by decide +kernel)

def s1795 : List W := [w1,w4,w12,w21,w45,w49,w59,w70,w81]

set_option maxRecDepth 16000 in
set_option maxHeartbeats 8000000 in
lemma s1795_bad : bad 8 s1795 := by
  apply np 7 s1795 [s149,s509,s770,s1118,s1791,s1792,s1793,s1794,s1629,s1668,s1709,s1733] (by decide) (by decide)
  · decide +kernel
  · simp only [List.forall_mem_cons]
    exact ⟨s149_bad,s509_bad,s770_bad,s1118_bad,s1791_bad,s1792_bad,s1793_bad,s1794_bad,s1629_bad,s1668_bad,s1709_bad,s1733_bad,by simp⟩

def s1796 : List W := [w1,w4,w15,w21,w45,w49,w59,w70,w95]

set_option maxRecDepth 16000 in
set_option maxHeartbeats 8000000 in
lemma s1796_bad : bad 8 s1796 := by
  exact ns 8 s1796 (by decide) (by decide +kernel)

def s1797 : List W := [w1,w4,w15,w21,w45,w68,w79,w81]

set_option maxRecDepth 16000 in
set_option maxHeartbeats 8000000 in
lemma s1797_bad : bad 7 s1797 := by
  exact ns 7 s1797 (by decide) (by decide +kernel)

def s1798 : List W := [w1,w4,w15,w21,w45,w49,w68,w70,w81]

set_option maxRecDepth 16000 in
set_option maxHeartbeats 8000000 in
lemma s1798_bad : bad 8 s1798 := by
  apply np 7 s1798 [s158,s779,s1125,s1217,s1779,s1419,s1422,s1533,s1632,s1797,s1685,s1687,s1737] (by decide) (by decide)
  · decide +kernel
  · simp only [List.forall_mem_cons]
    exact ⟨s158_bad,s779_bad,s1125_bad,s1217_bad,s1779_bad,s1419_bad,s1422_bad,s1533_bad,s1632_bad,s1797_bad,s1685_bad,s1687_bad,s1737_bad,by simp⟩

def s1799 : List W := [w1,w4,w15,w21,w45,w49,w59,w79,w81]

set_option maxRecDepth 16000 in
set_option maxHeartbeats 8000000 in
lemma s1799_bad : bad 8 s1799 := by
  apply np 7 s1799 [s159,s516,s780,s1218,s1780,s1420,s1470,s1423,s1633,s1797,s1686,s1713,s1688] (by decide) (by decide)
  · decide +kernel
  · simp only [List.forall_mem_cons]
    exact ⟨s159_bad,s516_bad,s780_bad,s1218_bad,s1780_bad,s1420_bad,s1470_bad,s1423_bad,s1633_bad,s1797_bad,s1686_bad,s1713_bad,s1688_bad,by simp⟩

def s1800 : List W := [w1,w4,w15,w21,w45,w59,w70,w81,w98]

set_option maxRecDepth 16000 in
set_option maxHeartbeats 8000000 in
lemma s1800_bad : bad 8 s1800 := by
  exact ns 8 s1800 (by decide) (by decide +kernel)

def s1801 : List W := [w1,w4,w15,w21,w45,w49,w59,w70,w81]

set_option maxRecDepth 16000 in
set_option maxHeartbeats 8000000 in
lemma s1801_bad : bad 9 s1801 := by
  apply np 8 s1801 [s165,s229,s1766,s521,s570,s580,s651,s10,s786,s846,s1767,s1061,s1129,s1173,s1180,s667,s1222,s1268,s1308,s1786,s1790,s1795,s1371,s1413,s1426,s1477,s1501,s1507,s1540,s1563,s1569,s1753,s1761,s1764,s1615,s1634,s1796,s1641,s1798,s1799,s1677,s1689,s1800,s1714,s1723,s1719,s1738,s1746,s1743] (by decide) (by decide)
  · decide +kernel
  · simp only [List.forall_mem_cons]
    exact ⟨s165_bad,s229_bad,s1766_bad,s521_bad,s570_bad,s580_bad,s651_bad,s10_bad,s786_bad,s846_bad,s1767_bad,s1061_bad,s1129_bad,s1173_bad,s1180_bad,s667_bad,s1222_bad,s1268_bad,s1308_bad,s1786_bad,s1790_bad,s1795_bad,s1371_bad,s1413_bad,s1426_bad,s1477_bad,s1501_bad,s1507_bad,s1540_bad,s1563_bad,s1569_bad,s1753_bad,s1761_bad,s1764_bad,s1615_bad,s1634_bad,s1796_bad,s1641_bad,s1798_bad,s1799_bad,s1677_bad,s1689_bad,s1800_bad,s1714_bad,s1723_bad,s1719_bad,s1738_bad,s1746_bad,s1743_bad,by simp⟩

def s1802 : List W := [w1,w4,w12,w21,w31,w49,w59,w70,w81]

set_option maxRecDepth 16000 in
set_option maxHeartbeats 8000000 in
lemma s1802_bad : bad 8 s1802 := by
  exact ns 8 s1802 (by decide) (by decide +kernel)

def s1803 : List W := [w1,w4,w15,w21,w31,w45,w49,w59,w70,w81]

set_option maxRecDepth 16000 in
set_option maxHeartbeats 8000000 in
lemma s1803_bad : bad 9 s1803 := by
  apply np 8 s1803 [s241,s243,s522,s856,s858,s1130,s1223,s1802,s1372,s1478,s1541,s1646,s1647,s1678,s1715,s1739] (by decide) (by decide)
  · decide +kernel
  · simp only [List.forall_mem_cons]
    exact ⟨s241_bad,s243_bad,s522_bad,s856_bad,s858_bad,s1130_bad,s1223_bad,s1802_bad,s1372_bad,s1478_bad,s1541_bad,s1646_bad,s1647_bad,s1678_bad,s1715_bad,s1739_bad,by simp⟩

def s1804 : List W := [w1,w4,w12,w21,w38,w49,w59,w70,w81]

set_option maxRecDepth 16000 in
set_option maxHeartbeats 8000000 in
lemma s1804_bad : bad 8 s1804 := by
  exact ns 8 s1804 (by decide) (by decide +kernel)

def s1805 : List W := [w1,w4,w15,w21,w38,w45,w49,w59,w70,w81]

set_option maxRecDepth 16000 in
set_option maxHeartbeats 8000000 in
lemma s1805_bad : bad 9 s1805 := by
  apply np 8 s1805 [s431,s167,s523,s1007,s788,s1131,s1224,s1804,s1373,s1479,s1542,s1662,s1635,s1679,s1716,s1740] (by decide) (by decide)
  · decide +kernel
  · simp only [List.forall_mem_cons]
    exact ⟨s431_bad,s167_bad,s523_bad,s1007_bad,s788_bad,s1131_bad,s1224_bad,s1804_bad,s1373_bad,s1479_bad,s1542_bad,s1662_bad,s1635_bad,s1679_bad,s1716_bad,s1740_bad,by simp⟩

def s1806 : List W := [w1,w4,w28,w31,w38,w68,w79,w81]

set_option maxRecDepth 16000 in
set_option maxHeartbeats 8000000 in
lemma s1806_bad : bad 7 s1806 := by
  exact ns 7 s1806 (by decide) (by decide +kernel)

def s1807 : List W := [w1,w4,w15,w21,w38,w68,w79,w87]

set_option maxRecDepth 16000 in
set_option maxHeartbeats 8000000 in
lemma s1807_bad : bad 7 s1807 := by
  exact ns 7 s1807 (by decide) (by decide +kernel)

def s1808 : List W := [w1,w4,w15,w21,w31,w68,w79,w91]

set_option maxRecDepth 16000 in
set_option maxHeartbeats 8000000 in
lemma s1808_bad : bad 7 s1808 := by
  exact ns 7 s1808 (by decide) (by decide +kernel)

def s1809 : List W := [w1,w4,w15,w21,w31,w38,w68,w79,w81]

set_option maxRecDepth 16000 in
set_option maxHeartbeats 8000000 in
lemma s1809_bad : bad 8 s1809 := by
  apply np 7 s1809 [s189,s392,s810,s972,s1806,s1440,s1443,s1797,s1807,s1808,s1696,s1692] (by decide) (by decide)
  · decide +kernel
  · simp only [List.forall_mem_cons]
    exact ⟨s189_bad,s392_bad,s810_bad,s972_bad,s1806_bad,s1440_bad,s1443_bad,s1797_bad,s1807_bad,s1808_bad,s1696_bad,s1692_bad,by simp⟩

def s1810 : List W := [w1,w4,w15,w21,w31,w38,w49,w68,w70,w81]

set_option maxRecDepth 16000 in
set_option maxHeartbeats 8000000 in
lemma s1810_bad : bad 9 s1810 := by
  apply np 8 s1810 [s192,s395,s813,s975,s1156,s1259,s1427,s1442,s1545,s1798,s1637,s1655,s1809,s1693,s1698,s1741] (by decide) (by decide)
  · decide +kernel
  · simp only [List.forall_mem_cons]
    exact ⟨s192_bad,s395_bad,s813_bad,s975_bad,s1156_bad,s1259_bad,s1427_bad,s1442_bad,s1545_bad,s1798_bad,s1637_bad,s1655_bad,s1809_bad,s1693_bad,s1698_bad,s1741_bad,by simp⟩

def s1811 : List W := [w1,w4,w15,w21,w31,w38,w49,w59,w79,w81]

set_option maxRecDepth 16000 in
set_option maxHeartbeats 8000000 in
lemma s1811_bad : bad 9 s1811 := by
  apply np 8 s1811 [s196,s399,s550,s817,s979,s1260,s1428,s1482,s1445,s1799,s1638,s1656,s1809,s1697,s1717,s1699] (by decide) (by decide)
  · decide +kernel
  · simp only [List.forall_mem_cons]
    exact ⟨s196_bad,s399_bad,s550_bad,s817_bad,s979_bad,s1260_bad,s1428_bad,s1482_bad,s1445_bad,s1799_bad,s1638_bad,s1656_bad,s1809_bad,s1697_bad,s1717_bad,s1699_bad,by simp⟩

def s1812 : List W := [w1,w4,w15,w81,w21,w31,w38,w49,w59,w70]

set_option maxRecDepth 16000 in
set_option maxHeartbeats 8000000 in
lemma s1812_bad : bad 10 s1812 := by
  apply np 9 s1812 [s14,s210,s234,s246,s413,s424,s435,s555,s575,s584,s659,s671,s831,s851,s861,s993,s1002,s1011,s1071,s1160,s1178,s1184,s1264,s1271,s1316,s1329,s1341,s1410,s1418,s1448,s1499,s1506,s1511,s1562,s1568,s1573,s1616,s1639,s1645,s1648,s1657,s1661,s1663,s1682,s1683,s1700,s1718,s1722,s1724,s1742,s1745,s1747,s1754,s1762,s1765,s1801,s1803,s1805,s1810,s1811] (by decide) (by decide)
  · decide +kernel
  · simp only [List.forall_mem_cons]
    exact ⟨s14_bad,s210_bad,s234_bad,s246_bad,s413_bad,s424_bad,s435_bad,s555_bad,s575_bad,s584_bad,s659_bad,s671_bad,s831_bad,s851_bad,s861_bad,s993_bad,s1002_bad,s1011_bad,s1071_bad,s1160_bad,s1178_bad,s1184_bad,s1264_bad,s1271_bad,s1316_bad,s1329_bad,s1341_bad,s1410_bad,s1418_bad,s1448_bad,s1499_bad,s1506_bad,s1511_bad,s1562_bad,s1568_bad,s1573_bad,s1616_bad,s1639_bad,s1645_bad,s1648_bad,s1657_bad,s1661_bad,s1663_bad,s1682_bad,s1683_bad,s1700_bad,s1718_bad,s1722_bad,s1724_bad,s1742_bad,s1745_bad,s1747_bad,s1754_bad,s1762_bad,s1765_bad,s1801_bad,s1803_bad,s1805_bad,s1810_bad,s1811_bad,by simp⟩

lemma initial_not_live : ¬ Bound54212Live.live basicOps goal 10 inputs.toFinset := s1812_bad

end Bound54212Check

namespace Bound54212Check

def cutP : List (Fin 270) := [6, 51, 90, 126, 0, 96, 111, 15, 78, 30]

def cutQ : List (Fin 270) := [141, 186, 225, 261, 135, 231, 246, 150, 213, 165]

set_option maxRecDepth 10000 in
set_option synthInstance.maxSize 1000 in
lemma unique_cuts : ∀ i : Fin 10,
    separates (cutP.get i) (cutQ.get i) goal = true ∧
    ∀ j : Fin 10,
      separates (cutP.get i) (cutQ.get i) (inputs.get j) = true →
      inputs.get j = inputs.get i := by
  intro i
  fin_cases i <;> constructor
  all_goals first | decide | (intro j; fin_cases j <;> decide)

lemma full_inputs {s : Finset W} {k : ℕ} (hs : s ⊆ inputs.toFinset)
    (hl : Bound54212Live.live basicOps goal k s) : s = inputs.toFinset := by
  apply Finset.Subset.antisymm hs
  intro w hw
  obtain ⟨i, hi⟩ := List.mem_iff_get.mp (List.mem_toFinset.mp hw)
  change Fin 10 at i
  obtain ⟨v, hv, hd⟩ := Bound54212Live.live_separates
    (fun v => separates (cutP.get i) (cutQ.get i) v = true)
    (unique_cuts i).1 (ops_separates (cutP.get i) (cutQ.get i)) hl
  obtain ⟨j, hj⟩ := List.mem_iff_get.mp (List.mem_toFinset.mp (hs hv))
  change Fin 10 at j
  have eq : v = w := by
    rw [← hj, ← hi]
    exact (unique_cuts i).2 j (by simpa [hj] using hd)
  exact eq ▸ hv

def positiveRows : List (Fin 24) := [0, 3, 5, 6, 9, 10, 13, 14, 18]

def negativeRows : List (Fin 24) := [1, 2, 4, 7, 8, 11, 12, 15, 16, 17, 19, 20, 21, 22, 23]

def promiseRow (k : Fin 270) : Fin 24 :=
  if k.val < 135 then positiveRows.getD (k.val / 15) 0
  else negativeRows.getD ((k.val - 135) % 15) 0

set_option maxRecDepth 10000 in
set_option synthInstance.maxSize 1000 in
lemma promise_inputs : ∀ k : Fin 270,
    inputs.map (bit k) =
      PEqualNP.Represents.oneEach
        (⟨(promiseRow k).val / 6, by omega⟩ : Fin 4)
        (⟨(promiseRow k).val % 6, by omega⟩ : Fin 6) := by
  decide

set_option maxRecDepth 10000 in
set_option synthInstance.maxSize 1000 in
lemma promise_goal : ∀ k : Fin 270,
    bit k goal = (288361 : ℕ).testBit
      (6 * ((promiseRow k).val / 6) + (promiseRow k).val % 6) := by
  decide

lemma build_mono {k l : ℕ} {s : Finset W} (hkl : k ≤ l)
    (h : Bound54212Live.build basicOps goal k s) :
    Bound54212Live.build basicOps goal l s := by
  induction hkl with
  | refl => exact h
  | step _ ih => exact Or.inl ih

end Bound54212Check

lemma Bound54212Check.lower_of_certificate
    (hfinite : ¬ Bound54212Live.live Bound54212Check.basicOps Bound54212Check.goal
      10 Bound54212Check.inputs.toFinset) :
    ¬ PEqualNP.Represents.RepSizeAtMost
      (fun (u : Fin 4) (v : Fin 6) => (288361 : ℕ).testBit (6 * u.val + v.val)) 10 := by
  intro h
  obtain ⟨C, hg, hs, he⟩ := h
  have hc := Bound54212Check.get_build C hg (fun k => by
    rw [Bound54212Check.promise_inputs]
    exact (he _ _).trans (Bound54212Check.promise_goal k).symm)
  have hb := Bound54212Check.build_mono hs hc
  obtain ⟨s, hsub, hl⟩ := Bound54212Live.compress hb
  rw [Bound54212Check.full_inputs hsub hl] at hl
  exact hfinite hl


lemma Bound54212Check.upper_eleven :
    PEqualNP.Represents.RepSizeAtMost
      (fun (u : Fin 4) (v : Fin 6) => (288361 : ℕ).testBit (6 * u.val + v.val)) 11 := by
  refine ⟨⟨[
    ⟨.or, [4, 7]⟩,
    ⟨.or, [10, 9]⟩,
    ⟨.and, [0, 11]⟩,
    ⟨.or, [10, 8]⟩,
    ⟨.and, [1, 13]⟩,
    ⟨.or, [5, 6]⟩,
    ⟨.and, [2, 15]⟩,
    ⟨.and, [3, 4]⟩,
    ⟨.or, [12, 14]⟩,
    ⟨.or, [18, 16]⟩,
    ⟨.or, [19, 17]⟩], 20⟩, ?_, ?_, ?_⟩
  · simp [PEqualNP.MetaComplexity.Monotone2]
  · decide
  · decide +kernel

end PEqualNP.Outside.L_meta_54212_aux

open PEqualNP.Outside.L_meta_54212_aux

theorem PEqualNP.Outside.L_meta_54212 :
    ¬ PEqualNP.Represents.RepSizeAtMost
      (fun (u : Fin 4) (v : Fin 6) => (288361 : ℕ).testBit (6 * u.val + v.val)) 10 := by
  exact Bound54212Check.lower_of_certificate Bound54212Check.initial_not_live
